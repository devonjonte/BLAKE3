use std::hint::black_box;
use std::time::Instant;

use blake3_servil_core::Mode;
use blake3_servil_core::throughput::TreeHasher;

#[cfg(target_arch = "aarch64")]
unsafe extern "C" {
    fn blake3_servil_sme2_chain32_varlen_trunc16(
        init: *const u8,
        steps: *const u32,
        order: *const usize,
        n: u64,
        key: *const u32,
        rflags: u32,
        out: *mut u8,
    ) -> u64;
    fn blake3_servil_neon_p11_chain32_varlen_trunc16(
        init: *const u8,
        steps: *const u32,
        order: *const usize,
        n: u64,
        key: *const u32,
        rflags: u32,
        out: *mut u8,
    );
    fn blake3_servil_sme2_packed32(input: *const u8, key: *const u32, flags: u32, out: *mut u8, groups: u64) -> u64;
    fn blake3_servil_sme2_packed48(input: *const u8, key: *const u32, flags: u32, out: *mut u8, groups: u64) -> u64;
    fn blake3_servil_sme2_pairs16_trunc16(
        children: *const u8,
        prefix: *const u32,
        key: *const u32,
        start_and_flags: u64,
        out: *mut u8,
        groups: u64,
    ) -> u64;
    fn blake3_servil_sme2_chain32_trunc16(init: *const u8, key: *const u32, flags: u32, steps: u32, out: *mut u8, groups: u64) -> u64;
    fn blake3_servil_neon_p11_chain32_trunc16(init: *const u8, groups: u64, key: *const u32, flags: u32, out: *mut u8, steps: u32);
}

fn bench_ns<F: FnMut()>(iters: usize, mut f: F) -> f64 {
    for _ in 0..(iters / 10).max(5) {
        f();
    }
    let mut samples = [0.0f64; 9];
    for s in &mut samples {
        let t0 = Instant::now();
        for _ in 0..iters {
            f();
        }
        *s = t0.elapsed().as_nanos() as f64 / iters as f64;
    }
    samples.sort_by(|a, b| a.total_cmp(b));
    samples[4]
}

fn main() {
    blake3_servil_core::initialize();
    let key = [0x5au8; 32];
    let key_words: [u32; 8] = core::array::from_fn(|i| u32::from_le_bytes(key[4 * i..4 * i + 4].try_into().unwrap()));
    let bulk = TreeHasher::new(Mode::Keyed(&key));
    let core = TreeHasher::new(Mode::Keyed(&key)).on_this_core();
    let rflags: u32 = 0x10 | 0x01 | 0x02 | 0x08; // KEYED_HASH | CHUNK_START | CHUNK_END | ROOT
    let pfx12 = [0x09u8, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8];
    let pfx3: [u32; 3] = core::array::from_fn(|i| u32::from_le_bytes(pfx12[4 * i..4 * i + 4].try_into().unwrap()));

    println!("=============================================================");
    println!("  PART 1: BLINCS-128-0x5B VERIFY (1,233 comp) PHASE BREAKDOWN");
    println!("=============================================================");

    // 5 realistic HC16 WOTS digit vectors (len=36, sum=169, 0..=15)
    let digit_sets: [[u32; 36]; 5] = [
        [14, 12, 11, 10, 9, 9, 8, 8, 7, 7, 6, 6, 6, 5, 5, 5, 4, 4, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 0, 0, 0],
        [15, 14, 11, 9, 9, 8, 7, 7, 7, 6, 6, 5, 5, 5, 5, 4, 4, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 0, 0, 0, 0, 0],
        [12, 11, 10, 10, 9, 8, 8, 7, 7, 7, 6, 6, 6, 5, 5, 5, 4, 4, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 0, 0, 0, 0],
        [15, 13, 12, 10, 9, 8, 8, 7, 6, 6, 6, 5, 5, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 0, 0, 0, 0],
        [13, 12, 11, 11, 9, 8, 8, 7, 7, 6, 6, 6, 5, 5, 5, 4, 4, 4, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 0, 0, 0],
    ];
    for ds in &digit_sets {
        assert_eq!(ds.iter().sum::<u32>(), 169);
    }

    let mut init32 = [[0x33u8; 32]; 36];
    for (i, slot) in init32.iter_mut().enumerate() {
        slot[12..16].copy_from_slice(&0u32.to_le_bytes());
        slot[3] = i as u8;
    }
    let mut out16_36 = [[0u8; 16]; 36];

    // 1a. WOTS varlen (5 layers x 36 chains, sum=169)
    let wots_oncore_5 = bench_ns(400, || {
        for ds in &digit_sets {
            core.hash_chains_varlen_32_trunc16(black_box(&init32), black_box(ds), black_box(&mut out16_36));
        }
    });
    println!("WOTS 5x36 varlen (845 comp) OnCore (NEON p11)      : {:7.1} ns ({:5.2} ns/comp)", wots_oncore_5, wots_oncore_5 / 845.0);

    #[cfg(target_arch = "aarch64")]
    {
        let wots_sme2_5 = bench_ns(400, || {
            for ds in &digit_sets {
                unsafe {
                    blake3_servil_sme2_chain32_varlen_trunc16(
                        black_box(init32.as_ptr().cast()),
                        black_box(ds.as_ptr()),
                        core::ptr::null(),
                        36,
                        key_words.as_ptr(),
                        rflags,
                        black_box(out16_36.as_mut_ptr().cast()),
                    );
                }
            }
        });
        println!("WOTS 5x36 varlen (845 comp) DIRECT SME2-18         : {:7.1} ns ({:5.2} ns/comp) [{:+.1}%]", wots_sme2_5, wots_sme2_5 / 845.0, (wots_sme2_5 / wots_oncore_5 - 1.0) * 100.0);

        // Also test direct SME2-18 on UNSORTED / pre-sorted order
        let orders: [[usize; 36]; 5] = core::array::from_fn(|_| core::array::from_fn(|i| i));
        let wots_sme2_ord_5 = bench_ns(400, || {
            for (ds, ord) in digit_sets.iter().zip(orders.iter()) {
                let nz = ds.iter().filter(|&&s| s > 0).count();
                unsafe {
                    blake3_servil_sme2_chain32_varlen_trunc16(
                        black_box(init32.as_ptr().cast()),
                        black_box(ds.as_ptr()),
                        black_box(ord.as_ptr()),
                        nz as u64,
                        key_words.as_ptr(),
                        rflags,
                        black_box(out16_36.as_mut_ptr().cast()),
                    );
                }
            }
        });
        println!("WOTS 5x36 varlen (845 comp) DIRECT SME2-18 pre-ord : {:7.1} ns ({:5.2} ns/comp) [{:+.1}%]", wots_sme2_ord_5, wots_sme2_ord_5 / 845.0, (wots_sme2_ord_5 / wots_oncore_5 - 1.0) * 100.0);

        let wots_neon_ord_5 = bench_ns(400, || {
            for (ds, ord) in digit_sets.iter().zip(orders.iter()) {
                let nz = ds.iter().filter(|&&s| s > 0).count();
                unsafe {
                    blake3_servil_neon_p11_chain32_varlen_trunc16(
                        black_box(init32.as_ptr().cast()),
                        black_box(ds.as_ptr()),
                        black_box(ord.as_ptr()),
                        nz as u64,
                        key_words.as_ptr(),
                        rflags,
                        black_box(out16_36.as_mut_ptr().cast()),
                    );
                }
            }
        });
        println!("WOTS 5x36 varlen (845 comp) DIRECT NEON-11 pre-ord : {:7.1} ns ({:5.2} ns/comp) [{:+.1}%]", wots_neon_ord_5, wots_neon_ord_5 / 845.0, (wots_neon_ord_5 / wots_oncore_5 - 1.0) * 100.0);

        // Test splitting longest k chains into scalar + rest in SME2-18 (sequential estimate + overlap potential!)
        let mut scalar_1_step = 0.0;
        let single_in = [init32[0]];
        let single_steps = [15u32];
        let mut single_out = [[0u8; 16]; 1];
        let sc15 = bench_ns(4000, || {
            core.hash_chains_varlen_32_trunc16(black_box(&single_in), black_box(&single_steps), black_box(&mut single_out));
        });
        scalar_1_step = sc15 / 15.0;
        println!("Single scalar chain (15 steps)                     : {:7.1} ns ({:5.2} ns/step)", sc15, scalar_1_step);

        // Measure SME2-18 on ONLY the shorter tail chains (dropping top k=4, 6, 8 longest!)
        for k in [2usize, 4, 6, 8] {
            let t_sme = bench_ns(400, || {
                for (ds, ord) in digit_sets.iter().zip(orders.iter()) {
                    let nz = ds.iter().filter(|&&s| s > 0).count();
                    let rem = nz.saturating_sub(k);
                    unsafe {
                        blake3_servil_sme2_chain32_varlen_trunc16(
                            black_box(init32.as_ptr().cast()),
                            black_box(ds.as_ptr()),
                            black_box(ord[k..].as_ptr()),
                            rem as u64,
                            key_words.as_ptr(),
                            rflags,
                            black_box(out16_36.as_mut_ptr().cast()),
                        );
                    }
                }
            });
            let dropped_work: u32 = digit_sets.iter().map(|ds| ds[..k].iter().sum::<u32>()).sum();
            println!("  SME2-18 on chains [{}..nz] (drop {} comp/5lyrs)   : {:7.1} ns (5-layer total)", k, dropped_work, t_sme);
        }
    }

    // 1b. FORS Verify: 1x packed32(12) + 12x packed48(12) + h_commit(6 + 3 + 2)
    let b32_12 = [[0x44u8; 32]; 12];
    let b48_12 = [[0x55u8; 48]; 12];
    let mut cur12 = [[0u8; 16]; 12];
    let mut b32_16 = [[0x44u8; 32]; 16];
    let mut b48_16 = [[0x55u8; 48]; 16];
    let mut out16_16 = [[0u8; 16]; 16];
    b32_16[..12].copy_from_slice(&b32_12);
    b48_16[..12].copy_from_slice(&b48_12);

    let fors_oncore = bench_ns(1000, || {
        core.hash_many_trunc16(black_box(b32_12.as_slice()), black_box(&mut cur12));
        for _ in 0..12 {
            core.hash_many_trunc16(black_box(b48_12.as_slice()), black_box(&mut cur12));
        }
    });
    println!("FORS 12x13 (156 comp) OnCore (NEON 11+1)           : {:7.1} ns ({:5.2} ns/comp)", fors_oncore, fors_oncore / 156.0);

    #[cfg(target_arch = "aarch64")]
    {
        let fors_sme2 = bench_ns(1000, || unsafe {
            blake3_servil_sme2_packed32(black_box(b32_16.as_ptr().cast()), key_words.as_ptr(), rflags | 0x100, black_box(out16_16.as_mut_ptr().cast()), 1);
            for _ in 0..12 {
                blake3_servil_sme2_packed48(black_box(b48_16.as_ptr().cast()), key_words.as_ptr(), rflags | 0x100, black_box(out16_16.as_mut_ptr().cast()), 1);
            }
        });
        println!("FORS 12x13 (156 comp) DIRECT SME2 (16-lane)        : {:7.1} ns ({:5.2} ns/comp) [{:+.1}%]", fors_sme2, fors_sme2 / 156.0, (fors_sme2 / fors_oncore - 1.0) * 100.0);
    }

    // 1c. 5x WOTS_OTK fold (18 -> 9 -> 4 -> 2 -> 2)
    let ep36 = [[0x66u8; 16]; 36];
    let mut ba = [[0u8; 16]; 18];
    let mut bb = [[0u8; 16]; 9];
    let otk_oncore = bench_ns(1000, || {
        for _ in 0..5 {
            core.hash_pairs_16_trunc16(&pfx12, 0, black_box(&ep36), black_box(&mut ba));
            core.hash_pairs_16_trunc16(&pfx12, 0, black_box(&ba), black_box(&mut bb));
            core.hash_pairs_16_trunc16(&pfx12, 0, black_box(&bb[..8]), black_box(&mut ba[..4]));
            core.hash_pairs_16_trunc16(&pfx12, 0, black_box(&ba[..4]), black_box(&mut bb[..2]));
            let r = core.hash_merkle_path_16(&pfx12, 4, 0, &bb[0], &bb[1..3]);
            black_box(r);
        }
    });
    println!("WOTS_OTK 5x35 (175 comp) OnCore                    : {:7.1} ns ({:5.2} ns/comp)", otk_oncore, otk_oncore / 175.0);

    let otk_bulk = bench_ns(1000, || {
        for _ in 0..5 {
            bulk.hash_pairs_16_trunc16(&pfx12, 0, black_box(&ep36), black_box(&mut ba));
            bulk.hash_pairs_16_trunc16(&pfx12, 0, black_box(&ba), black_box(&mut bb));
            bulk.hash_pairs_16_trunc16(&pfx12, 0, black_box(&bb[..8]), black_box(&mut ba[..4]));
            bulk.hash_pairs_16_trunc16(&pfx12, 0, black_box(&ba[..4]), black_box(&mut bb[..2]));
            let r = bulk.hash_merkle_path_16(&pfx12, 4, 0, &bb[0], &bb[1..3]);
            black_box(r);
        }
    });
    println!("WOTS_OTK 5x35 (175 comp) Bulk                      : {:7.1} ns ({:5.2} ns/comp) [{:+.1}%]", otk_bulk, otk_bulk / 175.0, (otk_bulk / otk_oncore - 1.0) * 100.0);

    // 1d. 5x HT Merkle paths (4x7 + 14 = 42 serial comp) + h_commit (11 comp)
    let sib14 = [[0x77u8; 16]; 14];
    let mpath_5 = bench_ns(2000, || {
        let mut node = [0x11u8; 16];
        for _ in 0..4 {
            node = core.hash_merkle_path_16(&pfx12, 0, 42, &node, black_box(&sib14[..7]));
        }
        node = core.hash_merkle_path_16(&pfx12, 0, 1234, &node, black_box(&sib14));
        black_box(node);
    });
    println!("HT Merkle paths 4x7+14 (42 serial comp)            : {:7.1} ns ({:5.2} ns/comp)", mpath_5, mpath_5 / 42.0);

    let hcom = bench_ns(2000, || {
        core.hash_pairs_16_trunc16(&pfx12, 0, black_box(&cur12), black_box(&mut ba[..6]));
        core.hash_pairs_16_trunc16(&pfx12, 0, black_box(&ba[..6]), black_box(&mut bb[..3]));
        let r = core.hash_merkle_path_16(&pfx12, 2, 0, &bb[0], &bb[1..3]);
        black_box(r);
    });
    println!("h_commit (11 comp)                                 : {:7.1} ns ({:5.2} ns/comp)", hcom, hcom / 11.0);

    println!();
    println!("=============================================================");
    println!("  PART 2: BLINCS-128-0x5B SIGN (429,227 comp) PHASE BREAKDOWN");
    println!("=============================================================");

    // 2a. FORS PRF_PAIR (12 x 2048 = 24,576 comp)
    let tmpl16 = [0x12u8; 16];
    let mut pairs_2048 = vec![[0u8; 32]; 2048];
    let t_fors_prf = bench_ns(30, || {
        for r in 0..12 {
            bulk.hash_counter_range(&tmpl16, 3, (r * 2048) as u32, black_box(&mut pairs_2048));
        }
    });
    println!("FORS PRF_PAIR     ( 24,576 comp, counter_range)    : {:7.1} us ({:5.2} ns/comp)", t_fors_prf / 1e3, t_fors_prf / 24576.0);

    // 2b. FORS b32 packing + FORS_LEAF (12 x 4096 = 49,152 comp)
    let mut b32_4096 = vec![[0u8; 32]; 4096];
    let mut cur_4096 = vec![[0u8; 16]; 4096];
    let t_fors_pack = bench_ns(30, || {
        for r in 0..12 {
            let base_g = r * 4096;
            for (p, pair_bytes) in pairs_2048.iter().enumerate() {
                let local0 = 2 * p;
                let g0 = (base_g + local0) as u32;
                let dst0 = &mut b32_4096[local0];
                dst0[..12].copy_from_slice(&pfx12);
                dst0[12..16].copy_from_slice(&g0.to_le_bytes());
                dst0[16..32].copy_from_slice(&pair_bytes[..16]);
                let dst1 = &mut b32_4096[local0 + 1];
                dst1[..12].copy_from_slice(&pfx12);
                dst1[12..16].copy_from_slice(&(g0 + 1).to_le_bytes());
                dst1[16..32].copy_from_slice(&pair_bytes[16..]);
            }
            black_box(&b32_4096);
        }
    });
    let t_fors_leaf = bench_ns(30, || {
        for _ in 0..12 {
            bulk.hash_many_trunc16(black_box(b32_4096.as_slice()), black_box(&mut cur_4096));
        }
    });
    println!("FORS b32 Rust pack (12 x 4096 copies)              : {:7.1} us", t_fors_pack / 1e3);
    println!("FORS FORS_LEAF    ( 49,152 comp, packed32 SME2-16) : {:7.1} us ({:5.2} ns/comp)", t_fors_leaf / 1e3, t_fors_leaf / 49152.0);

    // 2c. FORS Merkle NODE (12 x 4095 = 49,140 comp)
    let mut next_2048 = vec![[0u8; 16]; 2048];
    let t_fors_tree = bench_ns(30, || {
        for _ in 0..12 {
            let mut w = 4096usize;
            let mut in_cur = true;
            for _ in 0..6 {
                let p = w / 2;
                if in_cur {
                    bulk.hash_pairs_16_trunc16(&pfx12, 0, black_box(&cur_4096[..w]), black_box(&mut next_2048[..p]));
                } else {
                    bulk.hash_pairs_16_trunc16(&pfx12, 0, black_box(&next_2048[..w]), black_box(&mut cur_4096[..p]));
                }
                in_cur = !in_cur;
                w = p;
            }
        }
        // upper 6..12 across 12 trees: 384 -> 192 -> 96 -> 48 -> 24 -> 12
        for &p in &[384usize, 192, 96] {
            bulk.hash_pairs_16_trunc16(&pfx12, 0, black_box(&cur_4096[..2 * p]), black_box(&mut next_2048[..p]));
        }
        for &p in &[48usize, 24, 12] {
            core.hash_pairs_16_trunc16(&pfx12, 0, black_box(&cur_4096[..2 * p]), black_box(&mut next_2048[..p]));
        }
    });
    println!("FORS Merkle NODE  ( 49,140 comp, pairs16 SME2-16)  : {:7.1} us ({:5.2} ns/comp)", t_fors_tree / 1e3, t_fors_tree / 49140.0);

    // 2d. Lower-HT PRF_PAIR (4 tiles x 2,304 = 9,216 comp, packed16)
    let prf16 = vec![[0x22u8; 16]; 2304];
    let mut prf_out = vec![[0u8; 32]; 2304];
    let t_ht_prf = bench_ns(30, || {
        for _ in 0..4 {
            bulk.hash_many(black_box(prf16.as_slice()), black_box(&mut prf_out));
        }
    });
    println!("HT PRF_PAIR       (  9,216 comp, packed16 SME2-16) : {:7.1} us ({:5.2} ns/comp)", t_ht_prf / 1e3, t_ht_prf / 9216.0);

    // 2e. Lower-HT WOTS 15-step chains (4 tiles x 4,608 x 15 = 276,480 comp)
    let mut chain_in = vec![[0x33u8; 32]; 4608];
    for c in &mut chain_in {
        c[12..16].copy_from_slice(&0u32.to_le_bytes());
    }
    let mut states = vec![[0u8; 16]; 4608];
    let t_ht_chains_sme2 = bench_ns(20, || {
        for _ in 0..4 {
            bulk.hash_chains_32_trunc16(black_box(&chain_in), 15, black_box(&mut states));
        }
    });
    let t_ht_chains_neon = bench_ns(20, || {
        for _ in 0..4 {
            core.hash_chains_32_trunc16(black_box(&chain_in), 15, black_box(&mut states));
        }
    });
    println!("HT WOTS chains    (276,480 comp, Bulk SME2-19)     : {:7.1} us ({:5.2} ns/comp)", t_ht_chains_sme2 / 1e3, t_ht_chains_sme2 / 276480.0);
    println!("HT WOTS chains    (276,480 comp, OnCore NEON-11)   : {:7.1} us ({:5.2} ns/comp)", t_ht_chains_neon / 1e3, t_ht_chains_neon / 276480.0);

    // 2f. Lower-HT WOTS_OTK (4 tiles x 128 x 35 = 17,920 comp, packed48)
    let msgs48 = vec![[0x44u8; 48]; 128 * 18];
    let mut otk_out = vec![[0u8; 16]; 128 * 18];
    let t_ht_otk = bench_ns(30, || {
        for _ in 0..4 {
            for &cnt in &[128 * 18, 128 * 9, 128 * 4, 128 * 2, 128, 128] {
                bulk.hash_many_trunc16(black_box(&msgs48[..cnt]), black_box(&mut otk_out[..cnt]));
            }
        }
    });
    println!("HT WOTS_OTK       ( 17,920 comp, packed48 SME2-16) : {:7.1} us ({:5.2} ns/comp)", t_ht_otk / 1e3, t_ht_otk / 17920.0);

    let sum_sign_us = (t_fors_prf + t_fors_pack + t_fors_leaf + t_fors_tree + t_ht_prf + t_ht_chains_sme2 + t_ht_otk) / 1e3;
    println!("-------------------------------------------------------------");
    println!("SUM of measured Sign pieces (excl. HT packing/ver) : {:7.1} us ({:.3} ms)", sum_sign_us, sum_sign_us / 1e3);

    #[cfg(target_arch = "aarch64")]
    {
        // Also compare pairs16 SME2-16 directly (4096 pairs) vs NEON-11
        let t_pairs_sme2 = bench_ns(200, || unsafe {
            blake3_servil_sme2_pairs16_trunc16(
                black_box(cur_4096.as_ptr().cast()),
                pfx3.as_ptr(),
                key_words.as_ptr(),
                (rflags as u64) << 32,
                black_box(next_2048.as_mut_ptr().cast()),
                128,
            );
        });
        let t_pairs_neon = bench_ns(200, || {
            core.hash_pairs_16_trunc16(&pfx12, 0, black_box(&cur_4096), black_box(&mut next_2048));
        });
        println!("Raw pairs16 (2048 pairs) SME2-16 vs NEON-11        : {:.2} vs {:.2} ns/pair", t_pairs_sme2 / 2048.0, t_pairs_neon / 2048.0);
        let t_ch_sme2 = bench_ns(200, || unsafe {
            blake3_servil_sme2_chain32_trunc16(
                black_box(chain_in.as_ptr().cast()),
                key_words.as_ptr(),
                rflags,
                15,
                black_box(states.as_mut_ptr().cast()),
                242,
            );
        });
        let t_ch_neon = bench_ns(200, || unsafe {
            blake3_servil_neon_p11_chain32_trunc16(
                black_box(chain_in.as_ptr().cast()),
                418,
                key_words.as_ptr(),
                rflags,
                black_box(states.as_mut_ptr().cast()),
                15,
            );
        });
        println!("Raw chain32 (steps=15)   SME2-19 vs NEON-11        : {:.2} vs {:.2} ns/comp", t_ch_sme2 / (242.0 * 19.0 * 15.0), t_ch_neon / (418.0 * 11.0 * 15.0));
    }
}
