// -*- mode: quint -*-
//
// Checkpoint durability contract for Turso's MVCC engine.
//
// This is Phase 1 of the model-based-testing effort: a precise, executable
// statement of how checkpoints/recovery MUST behave, checkable on its own with
// Quint. Phase 2 would replay Quint-generated traces against the real engine
// via CrashIO + the yield/IO-fault injection API (the adapter), asserting the
// implementation matches this spec.
//
// We model the *durable* artifacts (what survives a crash) and the events that
// move data between them:
//   - committed : transactions that returned success to the user
//   - db        : rows materialized in the DB file
//   - wal       : rows in committed (fsynced) WAL frames
//   - logFrames : rows in the logical log (fsynced commit records, uncheckpointed)
//   - boundary  : persistent_tx_ts_max (txs <= boundary are checkpointed)
//   - headerValid : is the on-disk logical-log header readable?
//
// THE CONTRACT (invariant `recoverySafe`): from any reachable durable state,
// recovery must succeed (never fail closed / "brick") AND reconstruct exactly
// the set of committed transactions — no loss, no extra.
//
// `keepPageZero` toggles the write-side fix:
//   - false (pre-fix baseline): a crash during log truncation can leave the log
//     header torn while the WAL still holds committed frames; recovery reads the
//     torn header as invalid and fails closed -> `recoverySafe` is VIOLATED.
//   - true  (fix: truncate to the header size, never removing page 0): the
//     header stays valid across the crash -> the invariant HOLDS.
//
// Check it:
//   quint typecheck checkpoint.qnt
//   quint test      checkpoint.qnt
//   quint run       checkpoint.qnt --invariant=recoverySafe --max-samples=200000
// Flip `keepPageZero` to false and re-run to see Quint produce the bug trace.

module checkpoint {
  type Tx = int

  // --- durable on-disk state (what a crash leaves behind) ---
  var committed: Set[Tx]
  var db: Set[Tx]
  var wal: Set[Tx]
  var logFrames: Set[Tx]
  var boundary: Tx
  var headerValid: bool
  var nextTs: Tx

  // The write-side fix toggle. Flip to false to reproduce the pre-existing
  // torn-log-header recovery brick at the model level.
  pure val keepPageZero = true

  // What recovery reconstructs from the durable artifacts. Sets dedup, so this
  // models "no loss" (coverage) and "no duplication" together; the `boundary`
  // is the implementation's mechanism for the latter on ordered logs.
  pure def recovered(d: Set[Tx], w: Set[Tx], l: Set[Tx]): Set[Tx] =
    d.union(w).union(l)

  // Recovery fails closed iff the log header is torn while the WAL holds
  // committed frames (maybe_complete_interrupted_checkpoint's Invalid branch).
  pure def bricks(hv: bool, w: Set[Tx]): bool =
    not(hv) and w != Set()

  action init = all {
    committed' = Set(),
    db' = Set(),
    wal' = Set(),
    logFrames' = Set(),
    boundary' = 0,
    headerValid' = true,
    nextTs' = 1,
  }

  // A new transaction commits: its record is appended to the logical log and
  // fsynced (durable), and it is reported committed. Appending writes/keeps a
  // valid header.
  action commit = all {
    committed' = committed.union(Set(nextTs)),
    logFrames' = logFrames.union(Set(nextTs)),
    headerValid' = true,
    nextTs' = nextTs + 1,
    db' = db,
    wal' = wal,
    boundary' = boundary,
  }

  // A checkpoint completes cleanly: log txs backfilled into WAL + DB, boundary
  // advanced to cover them, log truncated and header rewritten valid.
  action checkpointComplete = all {
    logFrames != Set(),
    wal' = wal.union(logFrames),
    db' = db.union(logFrames),
    boundary' = nextTs - 1,
    logFrames' = Set(),
    headerValid' = true,
    committed' = committed,
    nextTs' = nextTs,
  }

  // A crash DURING the checkpoint's log truncation. WAL-last ordering: the WAL
  // commit frames and the boundary are fsynced BEFORE the log is truncated, so
  // no committed tx is lost. The crash interrupts the header (re)write:
  //   keepPageZero=true  -> page 0 kept -> header stays valid.
  //   keepPageZero=false -> page 0 zeroed/torn -> header invalid (the bug).
  action crashDuringTruncation = all {
    logFrames != Set(),
    wal' = wal.union(logFrames),
    db' = db.union(logFrames),
    boundary' = nextTs - 1,
    logFrames' = Set(),
    headerValid' = keepPageZero,
    committed' = committed,
    nextTs' = nextTs,
  }

  action step = any {
    commit,
    checkpointComplete,
    crashDuringTruncation,
  }

  // === THE CONTRACT ===
  // Every reachable durable state must be recoverable: no brick, and recovery
  // reconstructs exactly the committed set.
  val recoverySafe =
    not(bricks(headerValid, wal)) and recovered(db, wal, logFrames) == committed

  // Component invariants (for clearer failure attribution).
  val noBrick = not(bricks(headerValid, wal))
  val noLossNoDup = recovered(db, wal, logFrames) == committed

  // Example traces (run with `quint test`). These pass iff keepPageZero=true.
  run commitThenCrashDuringCheckpointTest =
    init
      .then(commit)
      .then(commit)
      .then(crashDuringTruncation)
      .expect(recoverySafe)

  run commitCheckpointCommitCrashTest =
    init
      .then(commit)
      .then(checkpointComplete)
      .then(commit)
      .then(crashDuringTruncation)
      .expect(recoverySafe)
}
