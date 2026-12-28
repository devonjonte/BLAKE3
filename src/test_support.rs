//! The tests' helpers that both crates' tests use: this crate's unit
//! tests (as `crate::test`'s own) and the thread crate's, which compiles
//! this file as its `crate::test`. Every path here is one both crates
//! have.

/// Dropped, it releases a thread a test holds on its channel (`recv`): so
/// a fault in the test fails it at once where it would strand the held
/// thread, and the test with it, until the clock.
#[allow(dead_code)] // The thread crate's tests hold threads with it.
pub(crate) struct Released(pub(crate) std::sync::mpsc::Sender<()>);
impl Drop for Released {
    fn drop(&mut self) {
        let _ = self.0.send(());
    }
}

/// `bytes` copied into whole blocks, zero after them: a message as the
/// throughput calls take one.
pub(crate) fn message(bytes: &[u8]) -> std::vec::Vec<crate::throughput::Block> {
    let mut blocks = std::vec![crate::throughput::Block::ZERO; bytes.len().div_ceil(crate::BLOCK_LEN).max(1)];
    crate::throughput::Block::bytes_mut(&mut blocks)[..bytes.len()].copy_from_slice(bytes);
    blocks
}

/// Each of `items` copied into blocks (`message`).
pub(crate) fn messages(items: &[&[u8]]) -> std::vec::Vec<std::vec::Vec<crate::throughput::Block>> {
    items.iter().map(|i| message(i)).collect()
}

/// `owned`'s messages (from `message`) as `hash_each`'s zero-padded [`Blocks`]
/// items with `items`' lengths.
pub(crate) fn items<'a>(owned: &'a [std::vec::Vec<crate::throughput::Block>], items: &[&[u8]]) -> std::vec::Vec<crate::throughput::Blocks<'a>> {
    owned.iter().zip(items).map(|(b, i)| crate::throughput::Blocks::from_zero_padded(&b[..], i.len()).expect("test message is zero-padded")).collect()
}

/// `bytes` (whole blocks) copied into blocks, as the batch calls take them.
pub(crate) fn blocks(bytes: &[u8]) -> std::vec::Vec<crate::throughput::Block> {
    assert_eq!(bytes.len() % crate::BLOCK_LEN, 0, "whole blocks");
    let mut blocks = std::vec![crate::throughput::Block::ZERO; bytes.len() / crate::BLOCK_LEN];
    crate::throughput::Block::bytes_mut(&mut blocks).copy_from_slice(bytes);
    blocks
}

// Golden, the fixed values' check, shared with the integration tests.
#[path = "../tests/common/golden.rs"]
mod golden;
#[allow(unused_imports)]
pub(crate) use golden::{Golden, from_hex};

pub fn paint_test_input(buf: &mut [u8]) {
    for (i, b) in buf.iter_mut().enumerate() {
        *b = (i % 251) as u8;
    }
}

/// Buffers between inaccessible pages, for the tests that place inputs
/// and outputs flush against one (each crate's guard-page tests).
#[allow(dead_code)]
pub(crate) mod guard {
    /// `len` bytes with an inaccessible page before and after them, the
    /// bytes flush against the page after (`at_end`) or before.
    pub(crate) struct Guarded {
        base: *mut u8,
        total: usize,
        start: usize,
        len: usize,
    }

    impl Guarded {
        #[cfg(unix)]
        pub(crate) fn new(len: usize, at_end: bool) -> Self {
            let page = usize::try_from(unsafe { libc::sysconf(libc::_SC_PAGESIZE) }).expect("positive page size");
            assert!(page > 0, "positive page size");
            let body = len.div_ceil(page).max(1).checked_mul(page).expect("guarded body size overflow");
            let total = body.checked_add(page.checked_mul(2).expect("guard pages overflow")).expect("guarded mapping size overflow");
            let base = unsafe { libc::mmap(core::ptr::null_mut(), total, libc::PROT_READ | libc::PROT_WRITE, libc::MAP_PRIVATE | libc::MAP_ANONYMOUS, -1, 0) };
            assert_ne!(base, libc::MAP_FAILED, "mmap");
            let base = base as *mut u8;
            unsafe {
                assert_eq!(libc::mprotect(base as *mut _, page, libc::PROT_NONE), 0);
                assert_eq!(libc::mprotect(base.add(page + body) as *mut _, page, libc::PROT_NONE), 0);
            }
            let start = if at_end { page + body - len } else { page };
            Guarded { base, total, start, len }
        }

        #[cfg(target_os = "windows")]
        pub(crate) fn new(len: usize, at_end: bool) -> Self {
            use core::ffi::c_void;
            const MEM_COMMIT_RESERVE: u32 = 0x3000;
            const PAGE_NOACCESS: u32 = 0x01;
            const PAGE_READWRITE: u32 = 0x04;
            #[link(name = "kernel32")]
            unsafe extern "system" {
                fn VirtualAlloc(addr: *mut c_void, size: usize, alloc_type: u32, protect: u32) -> *mut c_void;
                fn VirtualProtect(addr: *mut c_void, size: usize, new_protect: u32, old_protect: *mut u32) -> i32;
            }
            let page = 4096usize;
            let body = len.div_ceil(page).max(1).checked_mul(page).expect("guarded body size overflow");
            let total = body.checked_add(page.checked_mul(2).expect("guard pages overflow")).expect("guarded mapping size overflow");
            // Sound: anonymous private virtual reservation of `total` page-aligned bytes.
            let base = unsafe { VirtualAlloc(core::ptr::null_mut(), total, MEM_COMMIT_RESERVE, PAGE_READWRITE) };
            assert!(!base.is_null(), "VirtualAlloc");
            let base = base.cast::<u8>();
            let mut old: u32 = 0;
            // Sound: `base` and `base.add(page + body)` are page-aligned guard pages inside `total`.
            unsafe {
                assert_ne!(VirtualProtect(base.cast(), page, PAGE_NOACCESS, &raw mut old), 0);
                assert_ne!(VirtualProtect(base.add(page + body).cast(), page, PAGE_NOACCESS, &raw mut old), 0);
            }
            let start = if at_end { page + body - len } else { page };
            Guarded { base, total, start, len }
        }

        pub(crate) fn as_bytes(&self) -> &[u8] {
            unsafe { core::slice::from_raw_parts(self.base.add(self.start), self.len) }
        }

        pub(crate) fn bytes(&mut self) -> &mut [u8] {
            unsafe { core::slice::from_raw_parts_mut(self.base.add(self.start), self.len) }
        }

        /// Borrow the guarded body as `len / OUT_LEN` digest slots, tied to
        /// `&mut self` so the reference cannot outlive the mapping.
        pub(crate) fn digests(&mut self) -> &mut [[u8; crate::OUT_LEN]] {
            assert_eq!(self.len % crate::OUT_LEN, 0, "guarded digest buffer must be a multiple of OUT_LEN");
            self.bytes().as_chunks_mut::<{ crate::OUT_LEN }>().0
        }

        /// Freeze the guarded body as `PROT_READ` and consume the writable
        /// owner so no mutable slice can ever be obtained from read-only pages.
        pub(crate) fn read_only(self) -> ReadOnlyGuarded {
            #[cfg(unix)]
            {
                let page = usize::try_from(unsafe { libc::sysconf(libc::_SC_PAGESIZE) }).expect("positive page size");
                assert_eq!(unsafe { libc::mprotect(self.base.add(page).cast(), self.total - 2 * page, libc::PROT_READ) }, 0);
            }
            #[cfg(target_os = "windows")]
            {
                use core::ffi::c_void;
                const PAGE_READONLY: u32 = 0x02;
                #[link(name = "kernel32")]
                unsafe extern "system" {
                    fn VirtualProtect(addr: *mut c_void, size: usize, new_protect: u32, old_protect: *mut u32) -> i32;
                }
                let page = 4096usize;
                let mut old: u32 = 0;
                // Sound: freezes the mapped body `[page..total - page)` to read-only.
                assert_ne!(unsafe { VirtualProtect(self.base.add(page).cast(), self.total - 2 * page, PAGE_READONLY, &raw mut old) }, 0);
            }
            ReadOnlyGuarded(self)
        }
    }

    /// A [`Guarded`] mapping whose body has been frozen to `PROT_READ`.
    /// Only shared views (`as_bytes`) are available.
    pub(crate) struct ReadOnlyGuarded(Guarded);

    impl ReadOnlyGuarded {
        pub(crate) fn as_bytes(&self) -> &[u8] {
            self.0.as_bytes()
        }

        /// Raw pointer to the read-only body, for typed struct tables that may
        /// contain padding bytes and must not be viewed as `&[u8]`.
        pub(crate) fn as_ptr(&self) -> *const u8 {
            // Sound: `self.0.start` lies inside the mapped region.
            unsafe { self.0.base.add(self.0.start) }
        }
    }

    impl Drop for Guarded {
        fn drop(&mut self) {
            #[cfg(unix)]
            unsafe {
                libc::munmap(self.base as *mut _, self.total);
            }
            #[cfg(target_os = "windows")]
            {
                use core::ffi::c_void;
                const MEM_RELEASE: u32 = 0x8000;
                #[link(name = "kernel32")]
                unsafe extern "system" {
                    fn VirtualFree(addr: *mut c_void, size: usize, free_type: u32) -> i32;
                }
                // Sound: `self.base` was returned by `VirtualAlloc` with `MEM_RESERVE`.
                unsafe {
                    let _ = VirtualFree(self.base.cast(), 0, MEM_RELEASE);
                }
            }
        }
    }

    pub(crate) fn filled(len: usize, at_end: bool) -> Guarded {
        let mut g = Guarded::new(len, at_end);
        crate::test::paint_test_input(g.bytes());
        g
    }

    /// Guarded storage for `count` 32-byte digests flush against a guard page;
    /// call `.digests()` on the returned owner to borrow `&mut [[u8; OUT_LEN]]`.
    pub(crate) fn digests(count: usize, at_end: bool) -> Guarded {
        Guarded::new(count.checked_mul(crate::OUT_LEN).expect("guarded digests size overflow"), at_end)
    }
}
