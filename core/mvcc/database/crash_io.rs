//! `CrashIO` — a deterministic, crash-fidelity in-memory IO backend for tests.
//!
//! Unlike `MemoryIO` (where every write is instantly durable) this backend
//! models *fsync-gated* durability: a write only becomes durable when the file
//! is `sync`ed. `crash(loss_probability, rng)` then simulates a power-loss
//! event — each page written since its last `sync` is independently **lost**
//! with probability `loss_probability`, otherwise it survives.
//!
//! Why probabilistic (not "always lose un-fsynced")? Real hardware sometimes
//! retains un-fsynced data. Modeling that surfaces a distinct bug class:
//! recovery that double-applies data which happens to exist in *two* durable
//! places (e.g. a checkpoint's WAL frame survived AND the logical log frame it
//! was derived from survived) → duplicated rows. A strict "always lose"
//! model (`loss_probability = 1.0`) only catches data-loss bugs; `< 1.0`
//! catches duplication bugs too.
//!
//! Determinism: pass a seeded RNG to `crash()`; a failing `(seed, loss_p,
//! point)` triple reproduces exactly.

use crate::io::clock::{DefaultClock, MonotonicInstant, WallClockInstant};
use crate::io::{Buffer, Clock, Completion, File, FileId, FileSyncType, OpenFlags, IO};
use crate::sync::Mutex;
use crate::Result;
use rand::Rng;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::sync::Arc;

const PAGE_SIZE: usize = 4096;
type Page = Box<[u8; PAGE_SIZE]>;

fn zero_page() -> Page {
    Box::new([0u8; PAGE_SIZE])
}

#[derive(Default)]
struct CrashFileInner {
    /// Current visible contents (what reads observe).
    live: BTreeMap<usize, Page>,
    /// Contents as of the last successful `sync` — the floor a crash reverts to.
    durable: BTreeMap<usize, Page>,
    /// Page numbers whose `live` content differs from `durable` (written or
    /// removed since the last `sync`). These are the pages at risk on a crash.
    dirty: HashSet<usize>,
    live_size: u64,
    durable_size: u64,
}

pub struct CrashFile {
    #[allow(dead_code)]
    path: String,
    inner: Mutex<CrashFileInner>,
}

impl CrashFile {
    /// Apply a simulated crash: each dirty page independently survives with
    /// probability `1 - loss_probability`; the file size change since the last
    /// sync survives with the same independent coin. Everything resolves to a
    /// new durable floor (the post-crash on-disk image). Returns how many
    /// un-fsynced pages were lost vs retained, so callers can prove a crash
    /// actually bit (a test that never drops anything is vacuous).
    fn apply_crash(&self, loss_probability: f64, rng: &mut impl Rng) -> CrashStats {
        let mut inner = self.inner.lock();
        let dirty: Vec<usize> = inner.dirty.iter().copied().collect();
        let mut result = inner.durable.clone();
        let mut stats = CrashStats::default();
        for page_no in dirty {
            if rng.random_bool(loss_probability) {
                // Lost: keep the durable (pre-write) version, already in `result`.
                stats.pages_lost += 1;
                continue;
            }
            // Survived: adopt the live version (or the removal, for a truncate).
            stats.pages_retained += 1;
            match inner.live.get(&page_no) {
                Some(page) => {
                    result.insert(page_no, page.clone());
                }
                None => {
                    result.remove(&page_no);
                }
            }
        }
        let size = if rng.random_bool(loss_probability) {
            inner.durable_size
        } else {
            inner.live_size
        };
        inner.live = result.clone();
        inner.durable = result;
        inner.live_size = size;
        inner.durable_size = size;
        inner.dirty.clear();
        stats
    }
}

/// How many un-fsynced pages a `crash()` lost vs retained, summed across files.
#[derive(Default, Debug, Clone, Copy)]
pub struct CrashStats {
    pub pages_lost: usize,
    pub pages_retained: usize,
}

impl CrashStats {
    fn add(&mut self, other: CrashStats) {
        self.pages_lost += other.pages_lost;
        self.pages_retained += other.pages_retained;
    }
}

impl File for CrashFile {
    fn lock_file(&self, _exclusive: bool) -> Result<()> {
        Ok(())
    }
    fn unlock_file(&self) -> Result<()> {
        Ok(())
    }

    fn pread(&self, pos: u64, c: Completion) -> Result<Completion> {
        let r = c.as_read();
        let buf_len = r.buf().len() as u64;
        if buf_len == 0 {
            c.complete(0);
            return Ok(c);
        }
        let inner = self.inner.lock();
        let file_size = inner.live_size;
        if pos >= file_size {
            c.complete(0);
            return Ok(c);
        }
        let read_len = buf_len.min(file_size - pos);
        {
            let read_buf = r.buf();
            let mut offset = pos as usize;
            let mut remaining = read_len as usize;
            let mut buf_offset = 0;
            while remaining > 0 {
                let page_no = offset / PAGE_SIZE;
                let page_offset = offset % PAGE_SIZE;
                let bytes = remaining.min(PAGE_SIZE - page_offset);
                match inner.live.get(&page_no) {
                    Some(page) => read_buf.as_mut_slice()[buf_offset..buf_offset + bytes]
                        .copy_from_slice(&page[page_offset..page_offset + bytes]),
                    None => read_buf.as_mut_slice()[buf_offset..buf_offset + bytes].fill(0),
                }
                offset += bytes;
                buf_offset += bytes;
                remaining -= bytes;
            }
        }
        c.complete(read_len as i32);
        Ok(c)
    }

    fn pwrite(&self, pos: u64, buffer: Arc<Buffer>, c: Completion) -> Result<Completion> {
        let buf_len = buffer.len();
        if buf_len == 0 {
            c.complete(0);
            return Ok(c);
        }
        let mut inner = self.inner.lock();
        let mut offset = pos as usize;
        let mut remaining = buf_len;
        let mut buf_offset = 0;
        let data = buffer.as_slice();
        while remaining > 0 {
            let page_no = offset / PAGE_SIZE;
            let page_offset = offset % PAGE_SIZE;
            let bytes = remaining.min(PAGE_SIZE - page_offset);
            {
                let page = inner.live.entry(page_no).or_insert_with(zero_page);
                page[page_offset..page_offset + bytes]
                    .copy_from_slice(&data[buf_offset..buf_offset + bytes]);
            }
            inner.dirty.insert(page_no);
            offset += bytes;
            buf_offset += bytes;
            remaining -= bytes;
        }
        let new_size = core::cmp::max(pos + buf_len as u64, inner.live_size);
        inner.live_size = new_size;
        c.complete(buf_len as i32);
        Ok(c)
    }

    fn sync(&self, c: Completion, _sync_type: FileSyncType) -> Result<Completion> {
        let mut inner = self.inner.lock();
        inner.durable = inner.live.clone();
        inner.durable_size = inner.live_size;
        inner.dirty.clear();
        c.complete(0);
        Ok(c)
    }

    fn truncate(&self, len: u64, c: Completion) -> Result<Completion> {
        let mut inner = self.inner.lock();
        if len < inner.live_size {
            let removed: Vec<usize> = inner
                .live
                .keys()
                .copied()
                .filter(|&k| k * PAGE_SIZE >= len as usize)
                .collect();
            for k in removed {
                inner.live.remove(&k);
                inner.dirty.insert(k);
            }
        }
        inner.live_size = len;
        c.complete(0);
        Ok(c)
    }

    fn size(&self) -> Result<u64> {
        Ok(self.inner.lock().live_size)
    }
}

pub struct CrashIO {
    files: Arc<Mutex<HashMap<String, Arc<CrashFile>>>>,
}

impl CrashIO {
    #[allow(clippy::arc_with_non_send_sync)]
    pub fn new() -> Self {
        Self {
            files: Arc::new(Mutex::new(HashMap::default())),
        }
    }

    /// Simulate a power-loss crash across every open file. Each page written
    /// since its last `sync` is independently lost with `loss_probability`.
    /// Returns the total pages lost vs retained across all files.
    pub fn crash(&self, loss_probability: f64, rng: &mut impl Rng) -> CrashStats {
        let files = self.files.lock();
        let mut total = CrashStats::default();
        for file in files.values() {
            total.add(file.apply_crash(loss_probability, rng));
        }
        total
    }
}

impl Default for CrashIO {
    fn default() -> Self {
        Self::new()
    }
}

impl Clock for CrashIO {
    fn current_time_monotonic(&self) -> MonotonicInstant {
        DefaultClock.current_time_monotonic()
    }
    fn current_time_wall_clock(&self) -> WallClockInstant {
        DefaultClock.current_time_wall_clock()
    }
}

impl IO for CrashIO {
    fn open_file(&self, path: &str, flags: OpenFlags, _direct: bool) -> Result<Arc<dyn File>> {
        let mut files = self.files.lock();
        if !files.contains_key(path) && !flags.contains(OpenFlags::Create) {
            return Err(crate::error::CompletionError::IOError(
                std::io::ErrorKind::NotFound,
                "open",
            )
            .into());
        }
        if !files.contains_key(path) {
            files.insert(
                path.to_string(),
                Arc::new(CrashFile {
                    path: path.to_string(),
                    inner: Mutex::new(CrashFileInner::default()),
                }),
            );
        }
        let file = files.get(path).ok_or_else(|| {
            crate::LimboError::InternalError("file should exist after insert".to_string())
        })?;
        Ok(file.clone())
    }

    fn remove_file(&self, path: &str) -> Result<()> {
        self.files.lock().remove(path);
        Ok(())
    }

    fn file_id(&self, _path: &str) -> Result<FileId> {
        // Returning Err makes `Database::open` skip the global DATABASE_MANAGER
        // entirely (it only consults the registry `if let Ok(file_id)`), so each
        // CrashIO-backed open is fresh and isolated: no cross-test key collision
        // with the shared registry, no `Opening`-sentinel races under parallel
        // tests, and a reopen after `crash()` always re-bootstraps (runs
        // recovery) instead of handing back a cached Database. This is exactly
        // what the crash fuzzer needs.
        Err(crate::LimboError::InternalError(
            "CrashIO is test-only and intentionally bypasses the database registry".to_string(),
        ))
    }

    fn supports_shared_wal_coordination(&self) -> bool {
        false
    }
}

#[cfg(test)]
mod crash_io_unit_tests {
    use super::*;
    use crate::io::Completion;
    use rand::rngs::StdRng;
    use rand::SeedableRng;

    fn write(file: &Arc<dyn File>, pos: u64, byte: u8) {
        let buf = Arc::new(Buffer::new_temporary(PAGE_SIZE));
        buf.as_mut_slice().fill(byte);
        let c = Completion::new_write(|_| {});
        let _ = file.pwrite(pos, buf, c).unwrap();
    }

    fn sync(file: &Arc<dyn File>) {
        let c = Completion::new_sync(|_| {});
        let _ = file.sync(c, FileSyncType::Fsync).unwrap();
    }

    fn read_first_byte(file: &Arc<dyn File>, pos: u64) -> u8 {
        let buf = Arc::new(Buffer::new_temporary(PAGE_SIZE));
        let read_buf = buf.clone();
        let c = Completion::new_read(buf, move |_| None);
        let c = file.pread(pos, c).unwrap();
        let _ = c;
        read_buf.as_slice()[0]
    }

    #[test]
    fn synced_data_always_survives_crash() {
        let io = CrashIO::new();
        let f = io.open_file("/t", OpenFlags::Create, false).unwrap();
        write(&f, 0, 0xAA);
        sync(&f);
        // p=1.0 would drop *un-fsynced* data, but page 0 was synced.
        let mut rng = StdRng::seed_from_u64(1);
        io.crash(1.0, &mut rng);
        assert_eq!(read_first_byte(&f, 0), 0xAA);
    }

    #[test]
    fn unsynced_data_always_lost_at_p1() {
        let io = CrashIO::new();
        let f = io.open_file("/t", OpenFlags::Create, false).unwrap();
        write(&f, 0, 0xAA);
        sync(&f);
        write(&f, 0, 0xBB); // un-fsynced overwrite
        let mut rng = StdRng::seed_from_u64(2);
        io.crash(1.0, &mut rng);
        assert_eq!(read_first_byte(&f, 0), 0xAA, "un-fsynced overwrite must be lost at p=1.0");
    }

    #[test]
    fn unsynced_data_always_kept_at_p0() {
        let io = CrashIO::new();
        let f = io.open_file("/t", OpenFlags::Create, false).unwrap();
        write(&f, 0, 0xAA);
        sync(&f);
        write(&f, 0, 0xBB);
        let mut rng = StdRng::seed_from_u64(3);
        io.crash(0.0, &mut rng);
        assert_eq!(read_first_byte(&f, 0), 0xBB, "un-fsynced overwrite must survive at p=0.0");
    }

    #[test]
    fn probabilistic_loss_is_mixed() {
        // Across many independent un-fsynced pages at p=0.5, some survive and
        // some are lost — proving the coin is actually per-page.
        let io = CrashIO::new();
        let f = io.open_file("/t", OpenFlags::Create, false).unwrap();
        let n_pages = 200u64;
        for i in 0..n_pages {
            write(&f, i * PAGE_SIZE as u64, 0x11);
        }
        sync(&f);
        for i in 0..n_pages {
            write(&f, i * PAGE_SIZE as u64, 0x22); // un-fsynced overwrites
        }
        let mut rng = StdRng::seed_from_u64(4);
        io.crash(0.5, &mut rng);
        let mut survived = 0u64;
        let mut lost = 0u64;
        for i in 0..n_pages {
            match read_first_byte(&f, i * PAGE_SIZE as u64) {
                0x22 => survived += 1,
                0x11 => lost += 1,
                other => panic!("unexpected byte {other:#x}"),
            }
        }
        assert!(survived > 0 && lost > 0, "expected a mix: survived={survived} lost={lost}");
        assert_eq!(survived + lost, n_pages);
    }
}
