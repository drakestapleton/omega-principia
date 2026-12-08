# Independent From-Scratch $A(32, 12, 15)$ Construction Experiment (Pure Seeded `OM-2`)

Independent binary constant-weight code experiment for $A(32, 12, 15)$ (length $n = 32$, minimum Hamming distance $d \ge 12$, constant Hamming weight $w = 15$), implemented 100% from scratch in Pure Seeded `OM-2` (compiled via `~/omega-mv/seed/out/omc`, zero C/GCC/CUDA, zero external codeword lists, patches, or seeds).

## Live Public Benchmark (Brouwer's Table)

- Source: <https://aeb.win.tue.nl/codes/Andw.html>
- Checked before run (`2026-12-06T15:46:23Z`, `Last-Modified: Sun, 06 Dec 2026 10:58:03 GMT`) and re-checked after the GB10 GPU & balanced-structure phase (`2026-12-06T23:43:08Z`, HTTP `200`, `Last-Modified: Sun, 06 Dec 2026 17:29:09 GMT`).
- Public lower bound: **`A(32, 12, 15) >= 646`** (`a32.12.15.646H`, credit `Doe`: Curtis Doering, email 2026-12-05; LP upper bound `2511^L`).
- Experimental targets: `647+` (new public lower bound) and `651` ($21 \times 31$ full $Z_{31}$-orbit target).
- **Honest status:** Best independently verified witness achieved is **`M = 643`** (3 codewords below the live `646` record). **No new public lower bound is claimed.**

## Chronological Progression (All Independently Verified)

| Stage / Construction | Best `M` | Pairs Checked | Exact `min_dist` | Hardware | Witness & SHA-256 |
|---|---:|---:|---:|---|---|
| Full-orbit $Z_{31}$ + fixed bit (`K = 18`, mixed Class A/B) | 558 | 155,403 | 12 | DGX Spark (20-core Grace ARM64) | `witnesses/a32_12_15_full_orbit_558.txt` (`b4d13b0a...`) |
| `Gold_x3` `[32, 11, 12]` coset (`572`) + full-hypercube symmetry break & augmenting DFS | 634 | 200,661 | 12 | DGX Spark | `witnesses/a32_12_15_aug_634_w17.txt` (`e31936cc...`) |
| `Kasami_x7` (`e7_o099`) `572` coset + LNS + augmenting DFS | 640 | 204,480 | 12 | DGX Spark | `witnesses/a32_12_15_kasami_640_best.txt` (`b40866c1...`) |
| 528-coset dual-universe $U_{528}$ MIS (`Welch_x11 e11_o098`, `17.74 s`) | 641 | 205,120 | 12 | DGX Spark | `witnesses/a32_12_15_welch_641_best.txt` (`a63187d7...`) |
| $U_{528}$ MIS (`Kasami_x7 e7_o084`, `4.55 s` & 5 `Welch_x11` orbits) | 642 | 205,761 | 12 | DGX Spark | `witnesses/a32_12_15_kasami_o084_642.txt` (`8920ac6e...`), `witnesses/a32_12_15_welch_o074_642.txt` (`2fb2b163...`) |
| **$U_{528}$ Exact `t1+t2+t3` Depth-8 Augmenting DFS (`Welch_x11 e11_o056`, `swap_k = 4`, `232.35 s`)** | **643** | **206,403** | **12** | **DGX Spark** | **`witnesses/a32_12_15_welch_o056_643_best.txt` (`2fef405f...`)** |

## Structural Findings

1. **$1,984\times$ Dual-Universe Reduction ($U_{528}$):** Every `[32, 11, 12]` AB code (`Gold_x3`, `Kasami_x7`, `Welch_x11`) is self-orthogonal ($C_{11} \subset C_{11}^\perp$) with 528 doubly-even `min_wt >= 8` cosets ($U_{528}$, `285,139` weight-15 words, `1.14 MB` L2-resident). All 496 singly-even cosets of $C_{11}^\perp$ have `min_wt = 6` and contributed `0` `tight <= 3` words around `M = 643`.
2. **Exact Full-Hypercube Shell Closure ($U_{528} \cup P(W_{16})$):** Around `M = 643`, `563` words lie in `core572` (`bit 2 = 0`) and `80` external words lie on `bit 2 = 1`. Exhaustive scanning of all $\binom{32}{15} = 565,722,720$ weight-15 words found `1,452` `d <= 3` words: `1,234` in $U_{528}$ plus `218` out-of-$U_{528}$ words—100% (`218/218`) of which lie in the `17,732`-word 1-bit deletion set $P(W_{16})$ of the `1,144`-word weight-16 coset $W_{16}$.
3. **Analytic Core Marginalization ($B$-Space):** For any mutually compatible `bit_fix = 1` subset $I_B$, $M(I_B) = 572 + |I_B| - |N_{\text{core}}(I_B)|$ eliminates the `core572` gravity well and compresses the search to `36,255` (`deg_core <= 2`) / `82,075` (`deg_core <= 3`) words (`cwc32_bspace_opt.om`, `cwc32_bspace_v2.om`).
4. **Exhaustive Verification of Convergence at `M = 643`:** Converged at `M = 643` across `cwc32_dual528_d1.om` (`150k+` depth-8 DFS iters), `cwc32_dual528_titan.om` (`3,500+` giant `K=8..44` cavity melts), `cwc32_dual528_titan_p16.om` (`1,500+` melts over $U_{528} \cup P(W_{16})$), `cwc32_bspace_v2.om` (`6M+` iterations + high-drift `drift = 12, 18, 25` `max_dc = 3` sweeps across `NB = 82,075` finding distinct `563 + 80`, `559 + 84`, and `558 + 85` packings at `M = 643` + exhaustive `224/224` Kasami/Welch orbit sweep + 4 non-$RM(1,5)$ `[32, 11, 12]` codes), and `cwc32_gls_tunnel.om` (`280M+` full-hypercube free-space dislocation steps reaching `min_E = 1` on `M = 644` across 4 workers without closing `E = 1 -> 0`).

## Phase 2: Live 48-SM Blackwell GB10 GPU (`HMMA.16816`) & Balanced Non-Coset Exploration

To test whether escaping the lopsided `core572` (`563` on `bit 2 = 0`, `80` on `bit 2 = 1`) crystal could push past `643` into `647+`, we built and ran six additional 100% Pure Seeded `OM-2` solvers on DGX Spark (both 48-SM Blackwell GB10 silicon via `omega-vfio-compute-32g-v6` / `gb10-vfio-guard` and Grace ARM64):

| Experiment / Pure-`OM-2` Solver | Hardware & Scope | Key Metric / Result | Diagnostic Finding |
|---|---|---|---|
| **Live 48-SM GB10 `HMMA.16816.F32.BF16` Free-Space Annealer** (`cwc32_gb10_hmma_anneal.om`, `2,944 B` SM121 SASS, `workload_kind=gemm`, `gemm_shape=2048x672x32`, `payload_bytes=5505024`, `1.376M` exact distances/launch, `~1.22–1.28 ms`/launch) | DGX Spark GB10 `FULL_WORKLOAD_GPU_PASS`, `GB10_LIVE_PARITY diffs=0`, `fault=0x00000000`, `NVIDIA_MODS=0`, `XID_DELTA=0` (`7,000` live launches = `9.63B` distances) | **2A (`M = 644` cage-slide + coupled `E = 1 -> 0`):** `min_E = 1` (`207,046` pairs, `b2_ones = 80..81`)<br>**2B (`BALANCED M = 647`):** `min_E = 4,073` (`b2_ones = 300`)<br>**2C (`Melt200 M = 643 -> 644`):** `min_E = 2,119` (`b2_ones = 288`) | Exact BF16 $\pm 1$ inner product matches CPU bit-for-bit (`0/256` diffs). Unguided free-space / heavy-melt 2-bit swaps freeze into an amorphous glass (`E ~ 2,119–4,073`), while `M = 644` sustains `min_E = 1` without cracking `E = 1 -> 0`. |
| **Unanchored Multi-Bit Deletion $P(W_{16})$ MIS** (`cwc32_pw16_mis.om`, `1,144 × 16 = 18,304` words) | DGX Spark Grace | `M = 572` (`107 ms`) | Phase-transitions spontaneously from balanced `M ~ 200` onto a single deleted coordinate (`572`), confirming single-bit deletion as the global $P(W_{16})$ attractor. |
| **100% Coordinate-Balanced `RM(2, 5) + v_5` Odd Cosets** (`cwc32_rm25_cosets.om`, `cwc32_rm25_deep.om`, `min_wt = 5`, `17,252` words, `bit_cnt in [8072, 8100]`, `avg_deg = 188`) | DGX Spark Grace | Unseeded `M = 540` (`1.66 s`); seeded balanced `Gold_x3` `M = 555` (`0.64 s`); `Z_{31}` cubic cosets `M = 372` (`e = 3, 5`) / `217` (`e = 11`) | Lower conflict degree (`188` vs `291` for `min_wt = 1`), but single-coset MIS remains bounded by its embedded balanced `~556`-word `C_{11}` subcode. |
| **Balanced Mid-Size Orbit Groups** (`cwc32_balanced_orbits.om`: `Z_{16}`, `Z_{15}`, `Z_2^4`, `Z_8`, `Z_2^3`) | DGX Spark Grace | `Z_{16}`: `224` (`14×16`), `Z_{15}`: `210` (`14×15`), `Z_8`: `208` (`26×8`), `Z_2^3`: `200`, `Z_2^4`: `192` | Unstructured random orbits lack linear-code distance repulsion (`d = 2, 4, 6, 10` collisions). |
| **Exact König Bipartite MIS `(0\|\|C_0) ∪ (1\|\|π(C_1))`** (`cwc32_konig_bipartite.om`, `|C_0| = 572`, `|C_1| = 510`, exact Kuhn augmenting paths + 31-bit permutation annealing) | DGX Spark Grace | `M = 573` (`572 + 1`, across all 6 `Gold`/`Kasami`/`Welch` pairs) | Unaligned single-coset `W_{14}` (`510` words) saturates the bipartite matching against `core572`. |

## Phase 3: Frobenius `Z_5` Orbits, Positive-Gain Core-Kill Packages, `GR(4,4)` / `C_9` Scans & `40×` On-GPU Reduction Kernel

| Experiment / Pure-`OM-2` Solver | Hardware & Scope | Key Metric / Result | Diagnostic Finding |
|---|---|---|---|
| **Frobenius `Z_5` (`x -> x^2`) Orbit Solver inside `U_{528} ∪ P(W_{16})`** (`cwc32_z5_u528.om`, `64/64` `Z_5`-invariant Kasami+Welch cosets + `10-for-15` augmenting chains) | DGX Spark Grace | **`M = 642`** (`128 × 5 + 2`, `0.492 s` on `Kasami_x7 s0=0x26521069`; 4 distinct `Kasami_x7` basins at `642`)<br>Witness: `witnesses/a32_12_15_kasami_z5_642.txt` (`205,761` pairs, `min_dist=12`, SHA-256 `485bee65...`) | 100% Frobenius-5 symmetric packing found in `< 0.5 s` (`1` orbit shy of `647`); breaking `Z_5` symmetry with `B`-space `v2` & depth-8 DFS stayed at `642`. |
| **Positive-Gain Core-Kill Package WMWS Solver** (`cwc32_core_cluster.om`, `cwc32_pkg_solver.om`) | DGX Spark Grace | `Kasami_x7 e7_o084`: **`112` `5`-cliques (`+4` net)**, `1,710` `4`-cliques (`+3`), `7,635` `3`-cliques (`+2`) -> `M = 642` (zero `dc2` words)<br>`Welch_x11 e11_o056`: `20` `5`-cliques, `1,150` `4`-cliques -> `M = 642` (zero `dc2` words) | Atomic positive-gain core-kill evictions (`pkg_blkw < pkg_g`) match `642` without `dc2`, confirming `M = 643` (`dc0=65, dc1=13, dc2=2`) sits at the `U_{528}` ceiling. |
| **Exhaustive `224/224` Kasami+Welch `B`-Space `v2` Sweep + 14-Worker Deep Assault** (`ab32_all_coset_orbits.om`, `cwc32_bspace_v2.om`, `cwc32_dual528_aug.om`) | DGX Spark Grace (14 workers, `80k` `B`-space + depth-8 DFS) | Top cold-sprint orbits: `e11_o098` (`641`), `e7_o008` (`640`), `e7_o112` (`639 -> 640`), `e7_o081` (`639`); best overall `e11_o056` (`643`) | Every inequivalent `572`-word coset orbit of `Kasami_x7` and `Welch_x11` has now been solved in `B`-space `v2`; global maximum stays at `643`. |
| **`GR(4,4)` `Z_4`-Linear Codes, All `15` Binary Cyclic `[32,11,d]` Pairs & Exhaustive `C_9` Coset-Clique Scan** (`cwc32_z4_and_se11.om`, `cwc32_c9_nonlinear.om`) | DGX Spark Grace | `GR(4,4)` `QRM(1,4)` = `(32, 1024, 12)` (`max_w15=290`); all `12` `d=12` cyclic pairs & all `114` `C_9`-switched `[32,11,12]` codes share `A_{12}=496, A_{14}=0, A_{16}=1054` (`max_clique_K=4`, `2,048` words) | Rules out `5 × 512 = 2,560` nonlinear extensions and singly-even `[32,11,12]` codes over the tested `C_9` subcodes. |
| **`40×`-Faster On-GPU Conflict-Counting SM121 `HMMA.16816` Engine** (`cwc32_gb10_hmma_fast.om`, `2,688 B` SM121 SASS, `R0..R61` fix, `@!P0 IADD3` on-GPU reduction, `128 KiB` single-chunk download vs `5.5 MB`) | DGX Spark GB10 `FULL_WORKLOAD_GPU_PASS`, `GB10_FAST_PARITY diffs=0`, `XID_DELTA=0`, `NVIDIA_MODS=0` (`3,280` live launches, `6.43 s`) | `best_M = 643` (`80` rounds over `U_{528} ∪ P(W_{16})`) | Closes prior `NOT_RUN` after fixing `SHIFT_C/LIM_C` from illegal `R62/R63` to `R7/R13 <= R61`; bit-exact `168×` smaller PCIe/SHM transfer. |
| **Full-APU `W^X` `execpure` + Dual-`(C, E)` `HMMA.16816` Fusion Collider & Balanced-Melting `k`-Cavity MIS / Coupled `E = 1` Collider** (`cwc32_gb10_execpure_fusion.om`, `cwc32_gb10_cavity_mis.om`, `3,456 B` SM121 SASS, `R0..R61`, `218` `nvdisasm` insns, `0` errors) | DGX Spark GB10 `FULL_WORKLOAD_GPU_PASS`, `c_diffs=0 e_diffs=0`, `PID_PRE=PID_POST=306143`, `POST_TEST_VEC_RC=0`, `XID_DELTA=0`, `NVIDIA_MODS=0` (`160,000+` live launches, `60–130 µs`/launch) | **`M = 700`:** `1k`-launch 3-seed mean `491.3` (`E = 521.3`) vs GPU-rand `513.3` (`E = 543.3`); `3k`-launch deep `E = 478` (`460` conf, `mode 1`) vs `E = 479` (`452` conf, `mode 0`, `ov12 = 0`)<br>**`M = 647`:** `E = 22` vs `24`<br>**`M = 643` cavity melt:** `min_b: 80 -> 82`, `Φ: 52,233,952 -> 51,283,680` (`witnesses/a32_12_15_gb10_melted_643.txt`, `44a10ca1...`, `INDEPENDENT_VERIFY_PASS`)<br>**`M = 644` `e1chain` / `e1coupled`:** `2` conf (`E = 5`); `e1coupled` `18,130` launches confirms local jamming (`e1_pool = 0` at `ov = 10`, `slides = 0`) | Bit-space IEEE-754 `0x41200000..0x41700000` `(E<<8)\|C` SASS reduction unlocks `1.44M`-pair exact `(C, E)` scoring in `~90 µs`, sets a new `M = 700` anti-collapse energy floor (`E = 478`), melts `Welch 643` balance at `E = 0`, and quantifies local jamming at `M = 643`. See `PATTERN_SEP_RECEIPT.md`. |
| **Balanced-From-Scratch `U_{528}(s_bal)` (`min_b >= 200`) & 8×-Move 16-Replica Parallel Tempering GB10 Collider** (`cwc32_gb10_bal_pt.om`, `omega-inspector CLEAN`, `max_regs=12`, `spill_regs=0`) | DGX Spark GB10 `FULL_WORKLOAD_GPU_PASS`, `c_diffs=0 e_diffs=0`, `PID_PRE=PID_POST=306143`, `POST_TEST_VEC_RC=0`, `XID_DELTA=0`, `NVIDIA_MODS=0` (`115,820` live launches; `278,800+` cumulative) | **True balanced `U_{528}(s_bal)`:** **`M = 590`** (`min_b = 269, max_b = 283`, `E = 0`, `INDEPENDENT_VERIFY_PASS`, `2.7 s`, `witnesses/a32_12_15_gb10_balanced_590.txt`, `25ee617e...`, `+35` vs `RM(2,5)`)<br>**Balanced `16`-replica PT:** `M = 644` **`E = 540`** (`C = 435`, `min_b = 295`); `M = 647` **`E = 594`** (`C = 525`, `min_b = 296`, `6.86×` lower than prior `E = 4,073` balanced glass); Welch-melting PT `hot_minb: 81 -> 267` | Proves `min_b >= 200` balanced `U_{528}` climbs to `590` and 16-replica PT crushes balanced `M = 647` energy by `6.86×`, while mapping the `E ~ 540` balanced glass basin; zero-conflict $A(32,12,15)$ remains `M = 643`. |
| **Non-$C_{11}$ Algebraic / Group-Orbit & 48-SM GB10 Multi-Coset Cavity-MIS Collider (`QR_32`, `DC_32`, `G_24 × H_8`)** (`cwc32_gb10_nonc11_orbit.om`, `omega-inspector CLEAN`, `reg_over=0`, `CWC32_NONC11_SELFTEST PASS`) | DGX Spark GB10 `FULL_WORKLOAD_GPU_PASS`, `c_diffs=0 e_diffs=0`, `PID_PRE=PID_POST=70751`, `POST_TEST_VEC_RC=0`, `XID_DELTA=0`, `NVIDIA_MODS=0` (`70,160` live launches; `349,000+` cumulative) | **`QR_32` (`\widehat{QR}_{31}` `[32,16,8]`, $\text{Aut}=PSL_2(31)$):** `Z_5` orbit `431`; pure `v_5` `500`; lifted **`M = 501`** (`min_b = 228, max_b = 243`, `INDEPENDENT_VERIFY_PASS`, `witnesses/a32_12_15_gb10_qr32_501.txt`, `92377eae...`)<br>**`DC_32` (`pat=607`, pure `16×16` double-circulant `[32,16,8]`):** pure `v_5` **`M = 452`** (`min_b = 205, max_b = 220`, `INDEPENDENT_VERIFY_PASS`, `witnesses/a32_12_15_gb10_dc32_452.txt`, `b9779003...`)<br>**Golay `G_24 × H_8` 14-color:** `M = 266` | Proves `0` fixed-point-free `Z_{16}`/`Z_8`-invariant odd cosets exist in `QR_32`/`DC_32`, and reveals strict Type II `[32,16,8]` packing hierarchy **`RM(2,5)` (`540/555`) > `QR_32` (`501`) > `DC_32` (`452`)** despite identical Assmus–Mattson 3-design `W_8` histograms `(26970, 138880, 26040)`; zero-conflict $A(32,12,15)$ remains `M = 643` (balanced `590`). |

## Credits & Seed Generation

- Credits the established cyclic-orbit ($Z_{31}$ + fixed coordinate) method and `[32, 11, 12]` Almost Bent (`Gold`, `Kasami`, `Welch`) coset-extension / symmetry-breaking techniques (Brouwer–Shearer–Sloane–Smith 1990).
- Seeds are generated strictly from scratch via deterministic SplitMix64 PRNG seeds and first-principles $\mathbb{F}_{32}$ trace polynomials (`Tr(a x) + Tr(b x^e)`, $e \in \{3, 7, 11\}$) inside pure `.om` sources.

## Exact DGX Spark Replay & Verification Commands

```bash
cd ~/workspace/omega-principia/experiments/cwc_z31_independent
mkdir -p bin

# 1. Compile standalone independent verifier and verify best witnesses
~/omega-mv/seed/out/omc < verify_witness_independent.om > bin/verify_witness_independent && chmod +x bin/verify_witness_independent
./bin/verify_witness_independent witnesses/a32_12_15_full_orbit_558.txt
./bin/verify_witness_independent witnesses/a32_12_15_welch_o056_643_best.txt
sha256sum witnesses/a32_12_15_full_orbit_558.txt witnesses/a32_12_15_welch_o056_643_best.txt

# 2. Compile & replay dual-universe U528 + augmenting DFS (M=643) and B-space v2 solvers
~/omega-mv/seed/out/omc < cwc32_dual528_aug.om > bin/cwc32_dual528_aug && chmod +x bin/cwc32_dual528_aug
~/omega-mv/seed/out/omc < cwc32_dual528_titan_p16.om > bin/cwc32_dual528_titan_p16 && chmod +x bin/cwc32_dual528_titan_p16
~/omega-mv/seed/out/omc < cwc32_bspace_v2.om > bin/cwc32_bspace_v2 && chmod +x bin/cwc32_bspace_v2
./bin/cwc32_bspace_v2 11 witnesses/a32_12_15_welch_o056_643_best.txt 3 930202 25000 18 /tmp/replay_643.txt
./bin/verify_witness_independent /tmp/replay_643.txt

# 3. Compile & replay 48-SM Blackwell GB10 HMMA.16816 annealer (selftest + live guarded burst)
~/omega-mv/seed/out/omc < cwc32_gb10_hmma_anneal.om > bin/cwc32_gb10_hmma_anneal && chmod +x bin/cwc32_gb10_hmma_anneal
./bin/cwc32_gb10_hmma_anneal selftest
# After checking ~/handoffs/BOARD.md and posting CLAIM:
~/.local/bin/gb10-vfio-guard -- ./bin/cwc32_gb10_hmma_anneal gpu witnesses/a32_12_15_welch_o056_643_best.txt 644 2000 920101 3 /tmp/gb10_best.txt 0

# 4. Compile & replay Phase 2 & Phase 3 solvers
~/omega-mv/seed/out/omc < cwc32_pw16_mis.om > bin/cwc32_pw16_mis && chmod +x bin/cwc32_pw16_mis
~/omega-mv/seed/out/omc < cwc32_rm25_cosets.om > bin/cwc32_rm25_cosets && chmod +x bin/cwc32_rm25_cosets
~/omega-mv/seed/out/omc < cwc32_rm25_deep.om > bin/cwc32_rm25_deep && chmod +x bin/cwc32_rm25_deep
~/omega-mv/seed/out/omc < cwc32_balanced_orbits.om > bin/cwc32_balanced_orbits && chmod +x bin/cwc32_balanced_orbits
~/omega-mv/seed/out/omc < cwc32_konig_bipartite.om > bin/cwc32_konig_bipartite && chmod +x bin/cwc32_konig_bipartite
~/omega-mv/seed/out/omc < cwc32_z5_u528.om > bin/cwc32_z5_u528 && chmod +x bin/cwc32_z5_u528
~/omega-mv/seed/out/omc < cwc32_pkg_solver.om > bin/cwc32_pkg_solver && chmod +x bin/cwc32_pkg_solver
~/omega-mv/seed/out/omc < cwc32_z4_and_se11.om > bin/cwc32_z4_and_se11 && chmod +x bin/cwc32_z4_and_se11
~/omega-mv/seed/out/omc < cwc32_c9_nonlinear.om > bin/cwc32_c9_nonlinear && chmod +x bin/cwc32_c9_nonlinear
~/omega-mv/seed/out/omc < cwc32_gb10_hmma_fast.om > bin/cwc32_gb10_hmma_fast && chmod +x bin/cwc32_gb10_hmma_fast
./bin/cwc32_gb10_hmma_fast selftest
./bin/verify_witness_independent witnesses/a32_12_15_kasami_z5_642.txt
```
