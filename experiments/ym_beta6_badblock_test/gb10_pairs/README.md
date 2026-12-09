# 4D $SU(3)$ Wilson $\beta = 6.0$ Bad-Block Touching-Correlation & Cluster Test ($L = 8, 12, 16$)

**Author:** M. Drake Stapleton (ORCID `0009-0002-6890-7111`; sole human author, AI tooling disclosed via provenance notes).  
**License:** `Apache-2.0 WITH LLVM-exception`.  
**Compute Scope:** Live 48-SM Blackwell GB10 (`SM121`) over Linux `vfio-pci` + ARM SMMUv3 in 100% pure seeded `OM-2` (`XID_DELTA=0`, `NVIDIA_MODS=0`, `POST_TEST_VEC_RC=0`, zero C/GCC/CUDA/Python/`nvidia.ko`).

---

## What This Unlocks

In Paper #577's reflection-positivity renormalization-group bound, a referee raised a sharp physical question: when a $2^4$ block fails the defect threshold $D_p = 1 - \frac{1}{3}\operatorname{Re}\operatorname{Tr} U_p \ge 1.25$ at physical $\beta = 6.0$, do adjacent bad blocks cluster along shared links on their touching interface like cracks propagating across neighboring concrete slabs, or do `>90%` of joint bad-block events happen independently inside separate block interiors? And does switching from the canonical disjoint $96$-plaquette block $B_b^{96}$ to its even site-reflection-invariant closed $216$-plaquette cell $B_b^{\text{cell}}$ inflate correlations only because touching cells overlap on the shared $2^3$ wall?

Across **`56,000` independent configurations** and **`61,696,000` block samples** generated live on DGX Spark's 48-SM GB10 GPU at $\beta = 6.0$ across **$L = 8, 12, 16$** (with $B_b^{96}$ and $B_b^{\text{cell}}$ evaluated simultaneously on every configuration), the test delivers a decisive, volume-converged answer:

1. **Canonical disjoint $96$-plaquette blocks $B_b^{96}$ clear EVERY Paper #573 / #577 threshold ($c, c^2, c^3, c^4$) by `2.2×–16.7×` across all volumes ($L = 8, 12, 16$):**
   - At $L = 16$ ($M = 4,096$ blocks, `8,000` configs, `32.77M` block samples):
     - Single-block rate: $P_1(16) = \mathbf{0.015195 \pm 0.000025}$ (**`0.4522×` target `c = 0.033605232`** — `2.21×` below threshold).
     - Face-adjacent pairs ($d_1 = 1$): $P_{2,\text{face}}(16) = \mathbf{0.0002504 \pm 0.0000013}$ (**`0.2218×` `c^2 = 0.001129312`** — **`4.51×` below target**, $R_{\text{face}} = \mathbf{1.0847 \pm 0.0059}$).
     - Edge ($d_1 = 2, L_\infty = 1$), diagonal ($L_\infty = 1$), and distant ($L_\infty \ge 2$) pairs drop monotonically to exact independence: $R_{\text{edge}} = 1.0121 \pm 0.0049$, $R_{\text{diag}} = 1.0038 \pm 0.0021$, $R_{\text{dist}} = 0.9997 \pm 0.0002$.
     - Connected 3-block clusters: $C_{3,\text{connected}}(16) = \mathbf{4.337\times 10^{-6} \pm 0.104\times 10^{-6}}$ (**`0.1143×` `c^3 = 3.795078e-5`** — `8.75×` below target).
     - 4-block $2\times 2$ square clusters: $C_{4,2\times 2}(16) = \mathbf{7.6\times 10^{-8} \pm 2.0\times 10^{-8}}$ (**`0.0598×` `c^4 = 1.275345e-6`** — `16.7×` below target).
2. **`91.3%` of joint face-adjacent bad-block events occur strictly in separate interiors (`zero` shared links or vertices):**
   - Across `61,100` joint face-adjacent $B_b^{96}$ events (`7,643` on $L=8$, `20,631` on $L=12$, `32,826` on $L=16$), the touching-boundary vs interior fractions are scale-invariant:
     - At $L = 16$ (`ANY_BAD_PAIR`): **`91.28% ± 0.16%`** (`29,965 / 32,826`) have zero shared link or vertex between bad plaquettes across the interface, **`4.76% ± 0.10%`** share a link (`1,564`, vs `1.04%` independent baseline), and **`3.95% ± 0.13%`** share a vertex only (`1,297`). `MAX_DEFECT_PAIR` matches closely (`91.42% ± 0.16%` strictly separated).
3. **Closed $216$-plaquette reflection cells $B_b^{\text{cell}}$ isolate the exact wall-overlap mechanism:**
   - $B_b^{\text{cell}}$ restores exact even site-reflection invariance (`0` leaks vs `6,144` leaks for $B_b^{96}$ on $L=8$), contains $B_b^{96} \subset B_b^{\text{cell}}$, and hits $P_1(16) = 0.033756 \pm 0.000054$ (`1.0045× c`, `+2.8σ` above $c$ in the $L \ge 12$ volume limit, compared with `0.9645× c` on $L=8$).
   - Because touching $[2b_\mu, 2b_\mu+2]$ cells share plaquettes on the $x_\mu = 2b_\mu + 2$ interface wall, adjacent cell pairs show $R_{\text{face}}(16) = \mathbf{5.719 \pm 0.009}$ (`5.77× c^2`), $R_{\text{edge}}(16) = 1.533 \pm 0.003$, $R_{C_3} = 23.30 \pm 0.08$, and $R_{C_4} = 545.5 \pm 2.6$, whereas non-overlapping diagonal ($R_{\text{diag}} = 1.0051 \pm 0.0018$) and distant ($R_{\text{dist}} = 0.9998 \pm 0.0004$) cells show zero genuine long-range correlation.

---

## 1. Block Definitions & Independent Geometric Null Checks

For block index $b = (b_0,b_1,b_2,b_3) \in \{0,\dots,L/2-1\}^4$ ($M = (L/2)^4$ blocks) on a periodic 4D torus $\Lambda_L$ at $L \in \{8, 12, 16\}$ and $\delta = 1.25$:

| Geometry | Plaquettes / Block | Total Coverage | Even Site-Reflection Invariance ($L=8$) | `self-test` Independent Touching Baseline ($9,216$ pairs across face $e_0$) |
|---|---:|---:|---|---|
| **$B_b^{96}$ (Canonical $2^4$ Disjoint)** | `96` (`6×2×2×2×2`) | Partition (`overlap=0`, `uncovered=0`) | Fails (`6,144` plaquettes leak) | `96` share link (`1.04%`), `381` touch vertex/link (`4.13%`), `8,835` separated (`95.87%`), `0` off-interface violations |
| **$B_b^{\text{cell}}$ (Closed Reflection Cell)** | `216` (`6×2×2×3×3`) | Closed cubes $[2b_\mu, 2b_\mu+2]$ ($B_b^{96} \subset B_b^{\text{cell}}$) | **Exact (`0` leaks across all 4 axes)** | Adjacent faces share the $2^3$ interface plane; edge neighbors share transverse boundary lines; diagonal & distant disjoint |

---

## 2. Pre-Production `8^4` CPU FP64 vs. Live 48-SM GB10 Gate (`raw_logs/gate8_cpu_vs_gpu.log`)

Before launching production chains, [su3_badblock_cpu_ref8.om](src/su3_badblock_cpu_ref8.om) generated a deterministic fixed $8^4$ gauge configuration (`gen-ref8`), and [su3_badblock_gb10_vfio.om](src/su3_badblock_gb10_vfio.om) ran `--gpu-gate8` on Spark's live 48-SM GB10 VFIO v6 GPU:

- `GPU_GATE8 pva=0x0000001006840000`
- `GATE8_P3`: GPU `0.4447657957` vs CPU FP64 `0.4447657801` (`abs_diff = 1.56e-8`)
- `GATE8_MAX_DP`: GPU `1.4208096266` vs CPU FP64 `1.4208096598` (`max_plaq_abs_diff = 2.187e-7` across all `24,576` plaquettes)
- `GATE8_BAD_MASKS`: `n_bad_gpu = 115`, `n_bad_cpu = 115`, **`b96_mismatch = 0`**, **`bcell_mismatch = 0`**
- `GATE8_INVARIANTS`: `gpu_dp_gi = 1.192e-7`, `unit8_max = 6.821e-7`, `hb_b600_8x4_p3 = 0.5921670351`
- Verdict: `GPU_GATE8_PASS` (`lattice_shape=8^4x4_links`, `payload_bytes=1179648`)

---

## 3. Ensemble Health, Thermalization & Madras–Sokal Autocorrelation Audit

Every run used $\beta = 6.0000$, `nTherm = 150`, `nSep = 3`, `nOr = 2` (`2` OR + `1` HB sweeps/step) across `16` independent chains (`8` HOT + `8` COLD alternating seeds):

| $L$ | Blocks $M$ | Chains ($H/C$) | Configs | Block Samples | Bad Plaq ($D \ge 1.25$) | `P3_spatial` (`HOT/COLD z`) | `P4_full` | Therm `\|z\|<=3` (`max\|z\|`) | `tau_int(P3 / B96 / Bcell)` | `max_unit_err` | Total GPU Time |
|---:|---:|---:|---:|---:|---:|---|---|---|---|---:|---:|
| **`8`** | `256` | `16` (`8/8`) | `32,000` | `8,192,000` | `122,763` | `0.594249 ± 0.000013` (`0.3813`) | `0.594251 ± 0.000013` | `16/16` (`1.5053`) | `0.6886 / 0.5168 / 0.5229` | `7.90e-7` | `118.67 s` (`118672857` us) |
| **`12`** | `1,296` | `16` (`8/8`) | `16,000` | `20,736,000` | `319,027` | `0.593706 ± 0.000012` (`0.5229`) | `0.593703 ± 0.000011` | `16/16` (`1.9105`) | `0.6807 / 0.5197 / 0.5098` | `7.88e-7` | `142.82 s` (`142816574` us) |
| **`16`** | `4,096` | `16` (`8/8`) | `8,000` | `32,768,000` | `504,391` | `0.593691 ± 0.000009` (`0.2407`) | `0.593683 ± 0.000009` | `16/16` (`2.0533`) | `0.7021 / 0.5524 / 0.5321` | `8.35e-7` | `207.40 s` (`207395995` us) |

---

## 4. Complete Measurements: $B_b^{96}$ vs. $B_b^{\text{cell}}$ Across $L = 8, 12, 16$

Targets (`c = 4573/136080`): `c = 0.033605232`, `c^2 = 0.001129312`, `c^3 = 0.000037951` (`3.795078e-5`), `c^4 = 0.000001275` (`1.275345e-6`). Chain-level jackknife standard errors (`K = 16` chains) and correlation ratios $R = O / P_1^k$ reported verbatim from `raw_logs/analyze_L{8,12,16}_{mac,spark}.txt`:

### A. Canonical $96$-Plaquette Disjoint Blocks $B_b^{96}$ (`ratio_to_tgt` / `R_corr`)

| Observable | Target | $L = 8$ (`val ± SE` / `tgt×` / `R`) | $L = 12$ (`val ± SE` / `tgt×` / `R`) | $L = 16$ (`val ± SE` / `tgt×` / `R`) |
|---|---:|---|---|---|
| **`P1`** | `0.033605232` | `0.014756 ± 0.000030` (`0.4391×`) | `0.015187 ± 0.000028` (`0.4519×`) | **`0.015195 ± 0.000025` (`0.4522×`)** |
| **`P2_face_d1`** ($4M$) | `0.001129312` | `0.0002332 ± 0.0000030` (`0.2065×`, `R=1.0713±0.0122`) | `0.0002487 ± 0.0000024` (`0.2203×`, `R=1.0785±0.0089`) | **`0.0002504 ± 0.0000013` (`0.2218×`, `R=1.0847±0.0059`)** |
| **`P2_edge_d2`** ($12M$) | `0.001129312` | `0.0002214 ± 0.0000012` (`0.1961×`, `R=1.0170±0.0055`) | `0.0002328 ± 0.0000014` (`0.2062×`, `R=1.0094±0.0047`) | `0.0002337 ± 0.0000015` (`0.2069×`, `R=1.0121±0.0049`) |
| **`P2_diag_d34`** ($24M$) | `0.001129312` | `0.0002178 ± 0.0000014` (`0.1929×`, `R=1.0004±0.0060`) | `0.0002312 ± 0.0000009` (`0.2048×`, `R=1.0025±0.0030`) | `0.0002318 ± 0.0000008` (`0.2052×`, `R=1.0038±0.0021`) |
| `P2_diag_d3` ($16M$) | `0.001129312` | `0.0002173 ± 0.0000015` (`0.1925×`, `R=0.9982±0.0066`) | `0.0002317 ± 0.0000012` (`0.2051×`, `R=1.0044±0.0042`) | `0.0002314 ± 0.0000010` (`0.2049×`, `R=1.0021±0.0029`) |
| `P2_diag_d4` ($8M$) | `0.001129312` | `0.0002188 ± 0.0000020` (`0.1937×`, `R=1.0048±0.0091`) | `0.0002304 ± 0.0000009` (`0.2040×`, `R=0.9988±0.0041`) | `0.0002325 ± 0.0000010` (`0.2059×`, `R=1.0071±0.0040`) |
| **`P2_dist_inf2`** | `0.001129312` | `0.0002170 ± 0.0000012` (`0.1921×`, `R=0.9965±0.0026`) | `0.0002306 ± 0.0000008` (`0.2042×`, `R=1.0000±0.0005`) | **`0.0002308 ± 0.0000008` (`0.2044×`, `R=0.9997±0.0002`)** |
| **`C3_straight`** ($4M$) | `3.7951e-5` | `5.005e-6 ± 4.17e-7` (`0.1319×`, `R=1.558±0.129`) | `4.569e-6 ± 2.92e-7` (`0.1204×`, `R=1.305±0.085`) | `3.983e-6 ± 1.73e-7` (`0.1049×`, `R=1.135±0.049`) |
| **`C3_L_shape`** ($24M$) | `3.7951e-5` | `5.483e-6 ± 2.36e-7` (`0.1445×`, `R=1.707±0.073`) | `4.429e-6 ± 1.01e-7` (`0.1167×`, `R=1.264±0.026`) | `4.396e-6 ± 1.12e-7` (`0.1158×`, `R=1.253±0.031`) |
| **`C3_connected`** ($28M$) | `3.7951e-5` | `5.415e-6 ± 2.32e-7` (`0.1427×`, `R=1.685±0.071`) | `4.449e-6 ± 9.0e-8` (`0.1172×`, `R=1.270±0.024`) | **`4.337e-6 ± 1.04e-7` (`0.1143×`, `R=1.236±0.029`)** |
| **`C4_2x2_sq`** ($6M$) | `1.2753e-6` | `1.63e-7 ± 6.6e-8` (`0.1276×`, `R=3.43±1.41`) | `5.6e-8 ± 2.0e-8` (`0.0441×`, `R=1.06±0.38`) | **`7.6e-8 ± 2.0e-8` (`0.0598×`, `R=1.43±0.38`)** |

All $B_b^{96}$ `HOT` vs `COLD` $|z|$ values lie within `[-1.25, +2.56]` across all 33 checks (`L=8, 12, 16`).

### B. Closed $216$-Plaquette Reflection Cells $B_b^{\text{cell}}$

| Observable | Target | $L = 8$ (`val ± SE` / `tgt×` / `R`) | $L = 12$ (`val ± SE` / `tgt×` / `R`) | $L = 16$ (`val ± SE` / `tgt×` / `R`) |
|---|---:|---|---|---|
| **`P1`** | `0.033605232` | `0.032412 ± 0.000087` (`0.9645×`) | `0.033711 ± 0.000071` (`1.0032×`) | `0.033756 ± 0.000054` (`1.0045×`) |
| **`P2_face_d1`** | `0.001129312` | `0.0061654 ± 0.0000248` (`5.459×`, `R=5.869±0.011`) | `0.0065014 ± 0.0000206` (`5.757×`, `R=5.721±0.009`) | `0.0065161 ± 0.0000110` (`5.770×`, `R=5.719±0.009`) |
| **`P2_edge_d2`** | `0.001129312` | `0.0016300 ± 0.0000089` (`1.443×`, `R=1.552±0.003`) | `0.0017422 ± 0.0000080` (`1.543×`, `R=1.533±0.003`) | `0.0017468 ± 0.0000051` (`1.547×`, `R=1.533±0.003`) |
| **`P2_diag_d34`** | `0.001129312` | `0.0010575 ± 0.0000063` (`0.936×`, `R=1.007±0.004`) | `0.0011394 ± 0.0000051` (`1.009×`, `R=1.003±0.002`) | `0.0011452 ± 0.0000044` (`1.014×`, `R=1.005±0.002`) |
| **`P2_dist_inf2`** | `0.001129312` | `0.0010488 ± 0.0000062` (`0.929×`, `R=0.998±0.003`) | `0.0011375 ± 0.0000046` (`1.007×`, `R=1.001±0.001`) | `0.0011393 ± 0.0000037` (`1.009×`, `R=1.000±0.000`) |
| **`C3_connected`** | `3.7951e-5` | `9.665e-4 ± 1.03e-5` (`25.47×`, `R=28.39±0.30`) | `9.133e-4 ± 4.5e-6` (`24.06×`, `R=23.84±0.08`) | `8.961e-4 ± 2.2e-6` (`23.61×`, `R=23.30±0.08`) |
| **`C4_2x2_sq`** | `1.2753e-6` | `7.157e-4 ± 5.5e-6` (`561.2×`, `R=648.5±5.5`) | `7.148e-4 ± 3.2e-6` (`560.5×`, `R=553.5±3.0`) | `7.083e-4 ± 1.6e-6` (`555.3×`, `R=545.5±2.6`) |

### C. Touching-Boundary vs. Interior Decomposition on Joint Face-Adjacent $B_b^{96}$ Events

On every joint face-adjacent bad-block event `(B_b^{96}, B_{b+e_\mu}^{96})`, [su3_badblock_analyze.om](src/su3_badblock_analyze.om) decomposes link-sharing vs vertex-only vs strict separation for BOTH the max-defect plaquettes (`MAX_DEFECT_PAIR`) and ALL $D \ge 1.25$ plaquette pairs across the two blocks (`ANY_BAD_PAIR`):

| $L$ | Joint Events | Mode | Share Link | Vertex Only | Total Touching (`Link+Vert`) | Strictly Separated (`Zero Shared`) |
|---:|---:|---|---|---|---|---|
| **`8`** | `7,643` | `MAX_DEFECT_PAIR` | `373` (`4.88% ± 0.22%`) | `269` (`3.52% ± 0.16%`) | `642` (`8.40% ± 0.30%`) | **`7,001` (`91.60% ± 0.30%`)** |
| **`8`** | `7,643` | `ANY_BAD_PAIR` | `381` (`4.99% ± 0.22%`) | `274` (`3.59% ± 0.17%`) | `655` (`8.57% ± 0.31%`) | **`6,988` (`91.43% ± 0.31%`)** |
| **`12`** | `20,631` | `MAX_DEFECT_PAIR` | `961` (`4.66% ± 0.14%`) | `791` (`3.83% ± 0.14%`) | `1,752` (`8.49% ± 0.22%`) | **`18,879` (`91.51% ± 0.22%`)** |
| **`12`** | `20,631` | `ANY_BAD_PAIR` | `983` (`4.76% ± 0.14%`) | `800` (`3.88% ± 0.14%`) | `1,783` (`8.64% ± 0.22%`) | **`18,848` (`91.36% ± 0.22%`)** |
| **`16`** | `32,826` | `MAX_DEFECT_PAIR` | `1,526` (`4.65% ± 0.10%`) | `1,289` (`3.93% ± 0.13%`) | `2,815` (`8.58% ± 0.16%`) | **`30,011` (`91.42% ± 0.16%`)** |
| **`16`** | `32,826` | `ANY_BAD_PAIR` | `1,564` (`4.76% ± 0.10%`) | `1,297` (`3.95% ± 0.13%`) | `2,861` (`8.72% ± 0.16%`) | **`29,965` (`91.28% ± 0.16%`)** |

---

## 5. Live 48-SM GB10 GPU Telemetry & Pure `OM-2` / SM121 Audits

### GPU Silicon Telemetry (`src/su3_badblock_gb10_vfio.om` via VFIO v6)
- scope: FULL_WORKLOAD_GPU_PASS
- workload_kind: full_workload
- domain: lattice_qcd
- lattice_shape: 8^4_12^4_16^4x4_links
- payload_bytes: 18874368
- pre_production_gate: GPU_GATE8_PASS (8^4 identical field: P3 abs=1.56e-8, max_plaq_abs_diff=2.187e-7, b96_mismatch=0, bcell_mismatch=0, gpu_dp_gi=1.192e-7, unit8_max=6.821e-7)
- total_configurations: 56000 (L=8 16x2000 + L=12 16x1000 + L=16 16x500; 8 HOT / 8 COLD per volume)
- XID_DELTA=0
- nvidia_mods: 0
- post_test_vec_rc: 0
- dmesg_total_lines: 1777
- vfio_daemon_pid: 201107 (PID_PRE=201107, PID_POST=201107; BOARD.md CLAIM 2026-12-09T15:37:52Z -> RELEASE 2026-12-09T16:11:23Z, total_wall=2017s)

### Pure Seeded `OM-2` Audit & SM121 `nvdisasm` Verification
- `src/su3_badblock_cpu_ref8.om`: `omega-inspector --strict` -> `rc=0 CLEAN` (`functions=112`, `max_regs=18`, `param_over6=0`).
- `src/su3_badblock_gb10_vfio.om`: `omega-inspector --strict` -> `rc=0 CLEAN` (`functions=182`, `max_regs=17`, `param_over6=0`). Emitted SM121 kernels (`k0_copy_f32` `512`-byte, `k1_staple` `13952`-byte, `k2_cm_hb` `13184`-byte, `k3_cm_or` `7936`-byte, `k4_plaq_defects` `7168`-byte) verified with `nvdisasm -b SM121` (`0` invalid opcodes, `raw_logs/nvdisasm_sm121.txt`).
- `src/su3_badblock_analyze.om`: `omega-inspector --strict` -> `rc=0 CLEAN` (`functions=82`, `max_regs=20`, `param_over6=0`).
- Cross-platform MacBook (`a64macos`) == Spark (`aarch64`) parity: `PARITY_5_OF_5=EXACT_0_DIFF` across `cpu_ref8_selftest`, `analyze_selftest`, `analyze_L8`, `analyze_L12`, and `analyze_L16`.

---

## 6. Standalone Lean 4 Formalization (`../../../proofs/Su3Beta6BadBlockLaw.lean`)

Zero Mathlib dependencies; verified with `-DwarningAsError=true` on both macOS ARM64 (`Lean 4.32.2`, `raw_logs/lean_mac.txt`) and DGX Spark AArch64 (`Lean 4.36.0`, `raw_logs/lean_spark.txt`):

- **Lean 4 Audit Metadata:**
  - `sorry_count: 0`
  - `native_decide_count: 0`
  - `warnings: 0` (`lean -DwarningAsError=true`)
  - `#print axioms: [propext, Classical.choice, Quot.sound]` (`[]` on `6` declarations, `[propext]` on `1`, `[propext, Quot.sound]` on `2` (`6` on Mac), `[propext, Classical.choice, Quot.sound]` on `7` (`3` on Mac))
  - `theorems_audited: 16` (`9` core theorems + `7` broken-model negative controls):
    1. `thm_01_b96_subset_bcell` (inclusion $B_b^{96} \subset B_b^{\text{cell}}$ universally for all $L, b, p$)
    2. `thm_02_b96_disjoint_and_partition` (pairwise disjointness & full torus partition of $B_b^{96}$ universally for $L = 2K$)
    3. `thm_03_bcell_exact_even_reflection_invariance` (universal even site-reflection invariance of $B_b^{\text{cell}}$ across all 4 axes & all even planes $x_\alpha = 2m$)
    4. `thm_04_exact_cardinalities_and_pair_cluster_counts` (`|B_b^96|=96`, `|B_b^cell|=216`, $96M = 6L^4$, pair partition $4M + 12M + 24M + M(M-81)/2 = M(M-1)/2$, clusters $28M$ & $6M$ for $K \ge 3$)
    5. `thm_05_touching_interface_uniqueness` (every shared vertex/link between $B_b^{96}$ and $B_{b+e_0}^{96}$ lies on $x_0 = (2b_0 + 2) \bmod L$ for $K \ge 3$)
    6. `thm_06_exact_targets_over_ordered_field` (exact rational bounds on $c = 4573/136080, c^2, c^3, c^4$ over any `OrderedField F`)
    7. `thm_07_ratio_lt_one_iff` ($R = P_2 / P_1^2 < 1 \iff P_2 < P_1^2$ for $P_1 > 0$)
    8. `thm_08_concrete_L4_L8_L12_L16_block_counts` (`|B_b^96|=96`, `|B_b^cell|=216` across $L = 4, 8, 12, 16$)
    9. `count4D_factor_b96` (exact 4D nested-sum factorization equivalence for torus plaquette counting)
  - `broken_model_controls: 7/7` refuted:
    1. `neg_ctrl_01_b96_fails_even_site_reflection` ($B_b^{96}$ leaks under even site-reflection while $B_b^{\text{cell}}$ stays closed)
    2. `neg_ctrl_02_wrong_cell_cardinalities_refuted` (`486` / `324` / `144` / `96` refuted against exact `216`)
    3. `neg_ctrl_03_wrong_pair_multiplicities_refuted` (`8M` / `24M` ordered-pair double counting refuted against $M(M-1)/2$)
    4. `neg_ctrl_04_L2_degenerates_bcell_from_216_to_96` ($L = 2$ wraparound collapses cell cardinality)
    5. `neg_ctrl_05_L4_breaks_unique_touching_interface` ($L = 4$ creates dual wraparound interfaces at $x_0 = 2$ and $x_0 = 0$)
    6. `neg_ctrl_06_spanning_plaq_at_2b_plus_2_escapes_cell` (including outer $2b+2$ spanning slice exits closed cell into $B_{b+e_0}^{96}$)
    7. `neg_ctrl_07_wrong_targets_refuted` (refutes Paper #576 root against $c$, false bound $c < 0.0336$, and $0.002258 < c^2$)

---

## 7. Local Replay & Manifest Verification

```sh
sh experiments/ym_beta6_badblock_test/gb10_pairs/verify_all.sh
```
