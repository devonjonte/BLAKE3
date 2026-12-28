//! A sweep's expected outputs, fixed in the source as their 64-bit FNV-1a fold.
//! Shared by the library's unit tests (`src/test_support.rs`) and integration
//! tests (`mod common;`).

#[allow(dead_code)]
pub struct Golden {
    name: &'static str,
    hash: u64,
}

#[allow(dead_code)]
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

/// Decode a 64-character ASCII hexadecimal digest for test vectors.
#[allow(dead_code)]
pub fn from_hex(hex: &str) -> [u8; 32] {
    let bytes = hex.as_bytes();
    assert_eq!(bytes.len(), 64, "test hex digest must be 64 characters");
    let nibble = |b: u8| match b {
        b'0'..=b'9' => b - b'0',
        b'a'..=b'f' => b - b'a' + 10,
        b'A'..=b'F' => b - b'A' + 10,
        other => panic!("invalid test hex byte: {other:#04x}"),
    };
    let mut out = [0u8; 32];
    for i in 0..32 {
        out[i] = (nibble(bytes[2 * i]) << 4) | nibble(bytes[2 * i + 1]);
    }
    out
}
