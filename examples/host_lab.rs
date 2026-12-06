use blake3_servil_core::Mode;
use blake3_servil_core::throughput::TreeHasher;
use std::time::Instant;

fn median_ns(iters: usize, mut f: impl FnMut()) -> f64 {
    for _ in 0..3 {
        f();
    }
    let mut vals = Vec::with_capacity(9);
    for _ in 0..9 {
        let t0 = Instant::now();
        for _ in 0..iters {
            f();
        }
        vals.push(t0.elapsed().as_nanos() as f64 / iters as f64);
    }
    vals.sort_by(|a, b| a.partial_cmp(b).unwrap());
    vals[4]
}

fn ref_fors_soa_16x10(
    key: &[u8; 32],
    fors_soa: &[u8; 2_816],
    leaf_pfx: &[u8; 12],
    node_pfx: &[u8; 12],
    indices: &[u16; 16],
) -> [[u8; 16]; 16] {
    let mut roots = [[0u8; 16]; 16];
    for (r, &x_r) in indices.iter().enumerate() {
        let x = usize::from(x_r);
        let g = ((r as u32) << 10) | u32::from(x_r);
        let mut b32 = [0u8; 32];
        b32[..12].copy_from_slice(leaf_pfx);
        b32[12..16].copy_from_slice(&g.to_le_bytes());
        b32[16..32].copy_from_slice(&fors_soa[r * 16..(r + 1) * 16]);
        let mut h_node = [0u8; 16];
        h_node.copy_from_slice(&blake3::keyed_hash(key, &b32).as_bytes()[..16]);
        for h in 0..10u8 {
            let mut b48 = [0u8; 48];
            let mut pfx = *node_pfx;
            pfx[3] = h;
            let u = ((r << 10) | x) >> (usize::from(h) + 1);
            let sib = &fors_soa[(usize::from(h) + 1) * 256 + r * 16..(usize::from(h) + 1) * 256 + (r + 1) * 16];
            b48[..12].copy_from_slice(&pfx);
            b48[12..16].copy_from_slice(&(u as u32).to_le_bytes());
            if ((x >> h) & 1) == 0 {
                b48[16..32].copy_from_slice(&h_node);
                b48[32..48].copy_from_slice(sib);
            } else {
                b48[16..32].copy_from_slice(sib);
                b48[32..48].copy_from_slice(&h_node);
            }
            h_node.copy_from_slice(&blake3::keyed_hash(key, &b48).as_bytes()[..16]);
        }
        roots[r] = h_node;
    }
    roots
}

fn main() {
    blake3_servil_core::initialize();
    let key = [0x42u8; 32];
    let bulk = TreeHasher::new(Mode::Keyed(&key));
    let core = TreeHasher::new(Mode::Keyed(&key)).on_this_core();

    // 1. Bit-exact checks for counter_w4 (all output sizes), packed{16,32,48}, pairs16, fors_soa_16x10!
    let tmpl = [0x11u8, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88, 0x99, 0xAA, 0xBB, 0xCC, 0, 0, 0, 0];
    for cw in 0..4usize {
        for n in [19usize, 38, 57, 512] {
            let mut out32 = vec![[0u8; 32]; n];
            bulk.hash_counter_range(&tmpl, cw, 100, &mut out32);
            for (i, got) in out32.iter().enumerate() {
                let mut m = tmpl;
                m[4 * cw..4 * cw + 4].copy_from_slice(&(100u32 + i as u32).to_le_bytes());
                assert_eq!(*got, *blake3::keyed_hash(&key, &m).as_bytes(), "counter_w4 32B cw={cw} i={i}");
            }
            let mut out16 = vec![[0u8; 16]; n];
            bulk.hash_counter_range_trunc16(&tmpl, cw, 100, &mut out16);
            for (i, got) in out16.iter().enumerate() {
                let mut m = tmpl;
                m[4 * cw..4 * cw + 4].copy_from_slice(&(100u32 + i as u32).to_le_bytes());
                assert_eq!(*got, blake3::keyed_hash(&key, &m).as_bytes()[..16], "counter_w4 16B cw={cw} i={i}");
            }
        }
    }
    println!("PASS counter_w4 19-lane bit-exact");

    for len in [16usize, 32, 48] {
        let n = 57usize;
        let inp: Vec<u8> = (0..n * len).map(|i| (i.wrapping_mul(37) ^ (i >> 3)) as u8).collect();
        let mut out32 = vec![[0u8; 32]; n];
        let mut out16 = vec![[0u8; 16]; n];
        match len {
            16 => {
                let slice: &[[u8; 16]] = inp.as_chunks::<16>().0;
                bulk.hash_many(slice, &mut out32);
                bulk.hash_many_trunc16(slice, &mut out16);
            }
            32 => {
                let slice: &[[u8; 32]] = inp.as_chunks::<32>().0;
                bulk.hash_many(slice, &mut out32);
                bulk.hash_many_trunc16(slice, &mut out16);
            }
            48 => {
                let slice: &[[u8; 48]] = inp.as_chunks::<48>().0;
                bulk.hash_many(slice, &mut out32);
                bulk.hash_many_trunc16(slice, &mut out16);
            }
            _ => unreachable!(),
        }
        for i in 0..n {
            let want = blake3::keyed_hash(&key, &inp[i * len..(i + 1) * len]);
            assert_eq!(out32[i], *want.as_bytes(), "packed{len} 32B i={i}");
            assert_eq!(out16[i], want.as_bytes()[..16], "packed{len} 16B i={i}");
        }
    }
    println!("PASS packed16/32/48 19-lane bit-exact");

    {
        let pfx = [1u8, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12];
        let n = 57usize;
        let ch: Vec<[u8; 16]> = (0..2 * n).map(|i| [i as u8; 16]).collect();
        let mut out = vec![[0u8; 16]; n];
        bulk.hash_pairs_16_trunc16(&pfx, 77, &ch, &mut out);
        for i in 0..n {
            let mut m = [0u8; 48];
            m[..12].copy_from_slice(&pfx);
            m[12..16].copy_from_slice(&(77u32 + i as u32).to_le_bytes());
            m[16..32].copy_from_slice(&ch[2 * i]);
            m[32..48].copy_from_slice(&ch[2 * i + 1]);
            assert_eq!(out[i], blake3::keyed_hash(&key, &m).as_bytes()[..16], "pairs16 i={i}");
        }
    }
    println!("PASS pairs16 19-lane bit-exact");

    let mut fors_soa = [0u8; 2_816];
    for (i, b) in fors_soa.iter_mut().enumerate() {
        *b = (i.wrapping_mul(131) ^ 0x5A) as u8;
    }
    let leaf_pfx = [0x06, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8];
    let node_pfx = [0x09, 0xFF, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8];
    let indices: [u16; 16] = [0, 1, 7, 42, 127, 255, 511, 512, 513, 600, 777, 888, 900, 1000, 1022, 1023];
    let want_roots = ref_fors_soa_16x10(&key, &fors_soa, &leaf_pfx, &node_pfx, &indices);
    let mut got_roots = [[0u8; 16]; 16];
    bulk.hash_fors_soa_16x10_trunc16(&fors_soa, &leaf_pfx, &node_pfx, &indices, &mut got_roots);
    assert_eq!(got_roots, want_roots, "fors_soa_16x10 SME2 mismatch");
    let mut got_core = [[0u8; 16]; 16];
    core.hash_fors_soa_16x10_trunc16(&fors_soa, &leaf_pfx, &node_pfx, &indices, &mut got_core);
    assert_eq!(got_core, want_roots, "fors_soa_16x10 on_core mismatch");
    println!("PASS fors_soa_16x10 bit-exact (SME2 & on_core)");

    // 2. Real silicon throughput measurements!
    let mut out_c = vec![[0u8; 32]; 512];
    let ns_c = median_ns(200, || bulk.hash_counter_range(&tmpl, 3, 0, &mut out_c));
    println!("counter_w4 (512 x 32B): {:.2} us ({:.2} ns/comp)", ns_c / 1e3, ns_c / 512.0);

    let in16 = vec![[0x33u8; 16]; 576];
    let mut out16_32 = vec![[0u8; 32]; 576];
    let ns_p16 = median_ns(200, || bulk.hash_many(in16.as_slice(), &mut out16_32));
    println!("packed16 (576 x 32B):   {:.2} us ({:.2} ns/comp)", ns_p16 / 1e3, ns_p16 / 576.0);

    let in32 = vec![[0x44u8; 32]; 1024];
    let mut out32_16 = vec![[0u8; 16]; 1024];
    let ns_p32 = median_ns(200, || bulk.hash_many_trunc16(in32.as_slice(), &mut out32_16));
    println!("packed32 (1024 x 16B):  {:.2} us ({:.2} ns/comp)", ns_p32 / 1e3, ns_p32 / 1024.0);

    let in48 = vec![[0x55u8; 48]; 576];
    let mut out48_16 = vec![[0u8; 16]; 576];
    let ns_p48 = median_ns(200, || bulk.hash_many_trunc16(in48.as_slice(), &mut out48_16));
    println!("packed48 (576 x 16B):   {:.2} us ({:.2} ns/comp)", ns_p48 / 1e3, ns_p48 / 576.0);

    let ch16 = vec![[0x66u8; 16]; 1024];
    let mut out_pr = vec![[0u8; 16]; 512];
    let ns_pr = median_ns(200, || bulk.hash_pairs_16_trunc16(&leaf_pfx, 0, &ch16, &mut out_pr));
    println!("pairs16 (512 x 16B):    {:.2} us ({:.2} ns/comp)", ns_pr / 1e3, ns_pr / 512.0);

    let ns_fors_sme = median_ns(500, || bulk.hash_fors_soa_16x10_trunc16(&fors_soa, &leaf_pfx, &node_pfx, &indices, &mut got_roots));
    let ns_fors_core = median_ns(500, || core.hash_fors_soa_16x10_trunc16(&fors_soa, &leaf_pfx, &node_pfx, &indices, &mut got_core));
    println!("fors_soa_16x10 SME2:    {:.2} us ({:.2} ns/comp)", ns_fors_sme / 1e3, ns_fors_sme / 176.0);
    println!("fors_soa_16x10 on_core: {:.2} us ({:.2} ns/comp)", ns_fors_core / 1e3, ns_fors_core / 176.0);

    // WOTS_OTK L=48 on_core (5 layers): 48->24->12->6->3->2->1
    let eps = [[0x77u8; 16]; 48];
    let mut ba = [[0u8; 16]; 24];
    let mut bb = [[0u8; 16]; 12];
    let ns_otk48 = median_ns(500, || {
        let mut p = node_pfx;
        for _ in 0..5 {
            p[3] = 0; core.hash_pairs_16_trunc16(&p, 0, &eps, &mut ba);
            p[3] = 1; core.hash_pairs_16_trunc16(&p, 0, &ba, &mut bb);
            p[3] = 2; core.hash_pairs_16_trunc16(&p, 0, &bb, &mut ba[..6]);
            p[3] = 3; core.hash_pairs_16_trunc16(&p, 0, &ba[..6], &mut bb[..3]);
            let _ = core.hash_merkle_path_16(&p, 4, 0, &bb[0], &bb[1..3]);
        }
    });
    println!("5x WOTS_OTK L=48 core:  {:.2} us ({:.2} ns/comp)", ns_otk48 / 1e3, ns_otk48 / 235.0);

    // HC8 varlen 48 chains, sum = 108 (5 layers)!
    let init48 = [[0x88u8; 32]; 48];
    let steps48: [u32; 48] = [
        7,6,5,5,5,4,4,4,4,4,3,3,3,3,3,3,
        3,3,3,2,2,2,2,2,2,2,2,2,2,2,1,1,
        1,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,
    ];
    assert_eq!(steps48.iter().sum::<u32>(), 108);
    let mut out48 = [[0u8; 16]; 48];
    let ns_hc8 = median_ns(500, || {
        for _ in 0..5 {
            core.hash_chains_varlen_32_trunc16(&init48, &steps48, &mut out48);
        }
    });
    println!("5x HC8 varlen L=48 S=108: {:.2} us ({:.2} ns/comp)", ns_hc8 / 1e3, ns_hc8 / 540.0);
}
