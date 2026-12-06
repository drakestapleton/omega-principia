# Independent From-Scratch $A(32, 12, 15)$ Construction Experiment (Pure Seeded `OM-2`)

Independent binary constant-weight code experiment for $A(32, 12, 15)$ (length $n = 32$, minimum Hamming distance $d \ge 12$, constant Hamming weight $w = 15$), implemented 100% from scratch in Pure Seeded `OM-2` (compiled via `~/omega-mv/seed/out/omc`, zero C/GCC/CUDA, zero external codeword lists, patches, or seeds).

## Live Public Benchmark (Brouwer's Table)

- Source: <https://aeb.win.tue.nl/codes/Andw.html>
- Checked before run (`2026-12-06T15:46:23Z`, `Last-Modified: Sun, 06 Dec 2026 10:58:03 GMT`) and re-checked after run (`2026-12-06T18:57:05Z`, HTTP `200`, `Last-Modified: Sun, 06 Dec 2026 17:29:09 GMT`).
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
4. **Exhaustive Verification of Convergence at `M = 643`:** Converged at `M = 643` across `cwc32_dual528_d1.om` (`150k+` depth-8 DFS iters), `cwc32_dual528_titan.om` (`3,500+` giant `K=8..44` cavity melts), `cwc32_dual528_titan_p16.om` (`1,500+` melts over $U_{528} \cup P(W_{16})$), `cwc32_bspace_v2.om` (`6M+` iterations + exhaustive `224/224` Kasami/Welch orbit sweep + 4 non-$RM(1,5)$ `[32, 11, 12]` codes), and `cwc32_gls_tunnel.om` (`280M+` full-hypercube free-space dislocation steps reaching `min_E = 1` on `M = 644` across 4 workers without closing `E = 1 -> 0`).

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
./bin/cwc32_bspace_v2 11 witnesses/a32_12_15_welch_o056_643_best.txt 2 910101 50000 5 /tmp/replay_643.txt
./bin/verify_witness_independent /tmp/replay_643.txt
```
