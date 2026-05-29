// -*- mode: quint -*-
//
// Checkpoint durability contract for Turso's MVCC engine.
//
// An executable statement of how checkpoints + recovery MUST behave: checkable
// on its own with Quint and replayed against the real engine by the MBT adapter
// (core/mvcc/database/tests.rs::test_mbt_checkpoint_traces_match_spec, fed by
// mbt_gen.py).
//
// We model the *durable* artifacts (what survives a crash) and the events that
// move data between them:
//   - committed : transactions that returned success to the user
//   - db        : rows materialized in the DB file
//   - wal       : rows in committed (fsynced) WAL frames
//   - logFrames : rows in the logical log (fsynced commit records, uncheckpointed)
//   - boundary  : persistent_tx_ts_max (txs <= boundary are checkpointed)
//
// The checkpoint is modeled as a multi-phase, NON-BLOCKING process: a `commit`
// may interleave at ANY phase (the whole point of the off-lock checkpoint). A
// checkpoint captures a snapshot of the log frames at start and only backfills /
// truncates THAT snapshot; commits that land above it must survive untouched.
// This is the Passive checkpoint (no WAL reset); Full/Restart/Truncate modes add
// a WAL-truncate-last phase and are a separate extension.
//
// THE CONTRACT (invariant `recoverySafe`, checked at EVERY reachable state — i.e.
// "a crash right here recovers correctly"): recovery reconstructs exactly the set
// of committed transactions — no loss, no duplication.
//
// (Earlier revisions modeled a torn-log-header "brick" gated on a `keepPageZero`
// fix. That bug was an artifact of a non-atomic CrashIO truncate model; a real
// `ftruncate` is crash-atomic, so the header is never left torn. This model
// assumes atomic truncation and drops the brick machinery.)
//
// `backfillBeforeTruncate` toggles the ordering to show the invariant has teeth:
//   - true  (real ordering): the snapshot is durable in WAL+DB before the log is
//     truncated -> `recoverySafe` HOLDS.
//   - false (unsafe ordering): the log is truncated before the snapshot is
//     durable elsewhere -> recovery loses it -> `recoverySafe` is VIOLATED and
//     Quint produces the counterexample.
//
// Check it:
//   quint typecheck checkpoint.qnt
//   quint test      checkpoint.qnt
//   quint run       checkpoint.qnt --invariant=recoverySafe --max-samples=200000
// Flip `backfillBeforeTruncate` to false and re-run to see the data-loss trace.

module checkpoint {
  // A committed operation on a key, tagged by its commit timestamp `ts`.
  // `del = true` is a tombstone (DELETE); otherwise it writes `val`. Modeling
  // per-key writes/updates/deletes (not just additions of distinct rows) is what
  // exercises the engine's multi-version checkpoint logic — wrong-version
  // materialization, lost/resurrected deletes, tombstone-vs-boundary.
  type Op = { ts: int, key: int, value: int, del: bool }

  // The keys txns operate on. A small set lets a key be written, updated, and
  // deleted within a trace.
  pure val dbKeys = Set(1, 2, 3)

  // --- durable on-disk state (sets of committed ops a crash leaves behind) ---
  var committed: Set[Op]
  var db: Set[Op]
  var wal: Set[Op]
  var logFrames: Set[Op]
  var boundary: int
  var nextTs: int

  // --- in-progress checkpoint ---
  // ckptPhase: "idle" | "started" | "walFilled" | "dbBackfilled"
  var ckptPhase: str
  var ckptSnapshot: Set[Op] // log ops THIS checkpoint will backfill + truncate
  var ckptBoundary: int     // boundary THIS checkpoint will publish
  // The mode of the in-flight checkpoint: "passive" | "full" | "restart" |
  // "truncate" ("" when idle). Only "passive" is non-blocking; the others block
  // writers for the whole checkpoint, so a commit can interleave a "passive"
  // checkpoint's prepare phase but not the others'. The mode also drives WAL
  // handling in the engine (Restart/Truncate reset/zero the WAL); that is the
  // adapter's concern — the model just generates the mode and the interleaving it
  // permits, and the adapter replays each mode against the real checkpoint.
  var ckptMode: str

  pure val backfillBeforeTruncate = true

  // Resolve a set of ops to the live (key, value) contents: for each key, the op
  // with the highest ts wins (ts is unique per commit); a tombstone => the key is
  // absent. This is "latest version per key", the contents recovery must rebuild.
  pure def resolve(ops: Set[Op]): Set[(int, int)] =
    dbKeys.fold(Set(), (acc, k) => {
      val ko = ops.filter(o => o.key == k)
      if (ko.size() == 0) acc
      else {
        val maxTs = ko.fold(0, (m, o) => if (o.ts > m) o.ts else m)
        // exactly one op has maxTs; fold the singleton to apply it
        ko.filter(o => o.ts == maxTs)
          .fold(acc, (a, o) => if (o.del) a else a.union(Set((k, o.value))))
      }
    })

  // Recovery reconstructs the live contents from the union of all durable
  // artifacts (latest version per key wins across them).
  pure def recovered(d: Set[Op], w: Set[Op], l: Set[Op]): Set[(int, int)] =
    resolve(d.union(w).union(l))

  action init = all {
    committed' = Set(),
    db' = Set(),
    wal' = Set(),
    logFrames' = Set(),
    boundary' = 0,
    nextTs' = 1,
    ckptPhase' = "idle",
    ckptSnapshot' = Set(),
    ckptBoundary' = 0,
    ckptMode' = "",
  }

  // A transaction commits a write or a delete on a (nondeterministically chosen)
  // key at ts = nextTs: the op is appended to the (fsynced) logical log and
  // reported committed. Allowed while NO checkpoint runs ("idle") and during a
  // PASSIVE checkpoint's unlocked prepare phase ("started") — the off-lock window
  // where the engine still accepts writers. Full/Restart/Truncate block writers
  // for the whole checkpoint, so no commit interleaves them.
  action commit = {
    nondet k = dbKeys.oneOf()
    nondet isDelete = Set(false, true).oneOf()
    val op = { ts: nextTs, key: k, value: nextTs, del: isDelete }
    all {
    ckptPhase == "idle" or (ckptPhase == "started" and ckptMode == "passive"),
    committed' = committed.union(Set(op)),
    logFrames' = logFrames.union(Set(op)),
    nextTs' = nextTs + 1,
    db' = db,
    wal' = wal,
    boundary' = boundary,
    ckptPhase' = ckptPhase,
    ckptSnapshot' = ckptSnapshot,
    ckptBoundary' = ckptBoundary,
    ckptMode' = ckptMode,
    }
  }

  // Begin a checkpoint in one of the four modes (chosen nondeterministically):
  // snapshot the current log frames + the boundary it will publish. One
  // checkpoint at a time.
  action checkpointStart = {
    nondet m = Set("passive", "full", "restart", "truncate").oneOf()
    all {
      ckptPhase == "idle",
      logFrames != Set(),
      ckptPhase' = "started",
      ckptMode' = m,
      ckptSnapshot' = logFrames,
      ckptBoundary' = nextTs - 1,
      committed' = committed,
      db' = db,
      wal' = wal,
      logFrames' = logFrames,
      boundary' = boundary,
      nextTs' = nextTs,
    }
  }

  // Phase 1: write + fsync the snapshot's commit frames into the WAL.
  action checkpointFillWal = all {
    ckptPhase == "started",
    ckptPhase' = "walFilled",
    wal' = wal.union(ckptSnapshot),
    committed' = committed,
    db' = db,
    logFrames' = logFrames,
    boundary' = boundary,
    nextTs' = nextTs,
    ckptSnapshot' = ckptSnapshot,
    ckptBoundary' = ckptBoundary,
    ckptMode' = ckptMode,
  }

  // Phase 2: backfill the snapshot into the DB file + fsync it.
  action checkpointBackfillDb = all {
    ckptPhase == "walFilled",
    ckptPhase' = "dbBackfilled",
    db' = db.union(ckptSnapshot),
    committed' = committed,
    wal' = wal,
    logFrames' = logFrames,
    boundary' = boundary,
    nextTs' = nextTs,
    ckptSnapshot' = ckptSnapshot,
    ckptBoundary' = ckptBoundary,
    ckptMode' = ckptMode,
  }

  // Phase 3 (final): truncate the logical log, removing ONLY this checkpoint's
  // snapshot (concurrent commits above it stay), and publish the boundary. With
  // the correct ordering the snapshot is already durable in WAL+DB; the unsafe
  // toggle lets this fire before the snapshot is durable elsewhere -> recovery
  // loses it.
  action checkpointTruncateLog = all {
    ckptPhase == "dbBackfilled" or (not(backfillBeforeTruncate) and ckptPhase != "idle"),
    ckptPhase' = "idle",
    logFrames' = logFrames.exclude(ckptSnapshot),
    boundary' = ckptBoundary,
    ckptSnapshot' = Set(),
    ckptBoundary' = 0,
    ckptMode' = "",
    committed' = committed,
    db' = db,
    wal' = wal,
    nextTs' = nextTs,
  }

  action step = any {
    commit,
    checkpointStart,
    checkpointFillWal,
    checkpointBackfillDb,
    checkpointTruncateLog,
  }

  // === THE CONTRACT ===
  // Checked at every reachable state = "a crash at this exact point recovers
  // correctly": recovery reconstructs exactly the committed live contents
  // (latest value per key, deletes honored) — no lost write, stale version, or
  // resurrected delete.
  val recoverySafe =
    recovered(db, wal, logFrames) == resolve(committed)

  // Example smoke trace (`quint test`): a checkpoint (mode chosen
  // nondeterministically) recovers safely. The richer coverage — every mode,
  // commits interleaved into a passive checkpoint, crashes at every point — comes
  // from `quint run --invariant=recoverySafe` and the MBT adapter that replays
  // generated traces against the real engine.
  run sequentialCheckpointTest =
    init
      .then(commit)
      .then(checkpointStart)
      .then(checkpointFillWal)
      .then(checkpointBackfillDb)
      .then(checkpointTruncateLog)
      .expect(recoverySafe)
}
