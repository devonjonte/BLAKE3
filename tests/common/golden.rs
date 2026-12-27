//! A sweep's expected outputs, fixed in the source as their 64-bit FNV-1a fold.
//! Shared by the library's unit tests (`src/test_support.rs`) and integration
//! tests (`mod common;`).

pub struct Golden {
    name: &'static str,
    hash: u64,
}

impl Golden {
    pub fn new(name: &'static str) -> Golden {
        Golden { name, hash: 0xcbf2_9ce4_8422_2325 }
    }

    pub fn add(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.hash = (self.hash ^ u64::from(b)).wrapping_mul(0x0000_0100_0000_01b3);
        }
    }

    pub fn check(self, want: u64) {
        assert_eq!(self.hash, want, "{}: output fold differed from fixed golden vector (got {:#018x})", self.name, self.hash);
    }
}
