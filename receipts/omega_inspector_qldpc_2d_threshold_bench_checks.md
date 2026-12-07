# Omega Inspector & Audit Receipt: Circuit-Level Fault-Tolerance Thresholds ($24.65\times 10^6$ Stim + BP+OSD-CS7 Shots) & 97-Theorem Lean 4 Proofs for Thickness-2 2D Bivariate-Bicycle qLDPC Codes (`qldpc_2d_threshold_bench` v1.0.0)

- **Date:** 2026-12-07
- **Author:** M. Drake Stapleton (`AIEN`, ORCID `0009-0002-6890-7111`) — solo human author (`I`/`my`/`me`; AI tooling disclosed in manuscript provenance)
- **Live Zenodo Record (Paper #493):** [doi:10.5281/zenodo.24948572](https://zenodo.org/records/24948572) (Concept `10.5281/zenodo.24948571`, verified HTTP `200`, `16` uploaded files incl. per-record `SHA256SUMS.txt`)
- **Prior Reference Paper:** [doi:10.5281/zenodo.24754077](https://zenodo.org/records/24754077) (verified HTTP `200`)
- **Scope Status:** `CPU_HOST_VERIFIED` · `STIM_MONTE_CARLO_BPOSD_PASS` (20-core NVIDIA DGX Spark Grace CPU; zero GPU touch; physical quantum hardware `NOT_RUN`)
- **Capsule:** `paper/qldpc_2d_threshold_bench.omp` (`672 B`)
  - `omh08_x0`: `0x1f9be0dc8b161652`
  - `root_digest`: `0xe46192949980c522`
  - `live_css_digest`: `0x69cd50e33f6857e2`
  - **3-Node Bit-Exact SHA-256 (`MacBook a64macos == Spark aarch64 == Pi 5 hub aarch64`):** `5c2db9c5c35f261519974c2060592bc2d234bb1f44d5b0017ecdc6b88b0ebb52`
  - **3-Node Bit-Exact Witness Stdout SHA-256:** `e9e6cc8fdac8e10116758f4b22d192545da6b4fb0322ca0e9087092be678eb22`
  - `omega-inspector verify-capsule`: `rc=0`, `verdict=PASS`
  - 1-bit tamper test: `omega-inspector verify-capsule` rejected byte-40 flip (`rc=65`, `verdict=FAIL`); fail-closed publisher `PUB_TAMPER_RC=61` (`0` bytes emitted on payload byte 120)
  - PDF compile (`tectonic`): `3` pages, `108 KiB` (`d26852f787bca8e0...`), `OVERFULL_HBOX: 0`, solo-author voice `0` plural-first-person hits, `0` private host paths

## 1. Pure Seeded `OM-2` Static Hazard Audit (`omega-inspector scan --strict`)

| Source File | SHA-256 (prefix) | Functions | Max Regs | `reg_over` | `spill_regs` | Verdict |
|---|---|---:|---:|---:|---:|---|
| `experiments/qldpc_2d_threshold_bench/qldpc_verify_export.om` | `2730b766...` | 113 | 11 | 0 | 0 | `CLEAN` (`rc=0`) |
| `experiments/qldpc_2d_threshold_bench/qldpc_orbit_search.om` | `8c0d7e54...` | 41 | 10 | 0 | 0 | `CLEAN` (`rc=0`) |
| `src/omsci_qldpc_2d_threshold_bench.om` | `f85e5697...` | 43 | 11 | 0 | 0 | `CLEAN` (`rc=0`) |
| `src/omsci_qldpc_2d_threshold_bench_publish.om` | `4cee9f66...` | 16 | 14 | 0 | 0 | `CLEAN` (`rc=0`) |

## 2. Independent Cross-Architecture Bit-Exact Parity

- **3-Node Capsule & Witness Parity (`MacBook a64macos == DGX Spark Grace aarch64 == Raspberry Pi 5 hub aarch64`):**
  - `paper/qldpc_2d_threshold_bench.omp` (`672 B`): `5c2db9c5c35f261519974c2060592bc2d234bb1f44d5b0017ecdc6b88b0ebb52` (bit-exact across all 3 nodes).
  - Live OM-2 CSS orthogonality check across all `7/7` BB codes (`BB(15x6)`, `BB(18x6)`, `BB(12x9)`, `BB(12x6)` Gross, `BB(6x6)`, `BB(15x9)*`, `BB(21x6)*`) + `7/7` 1-bit flip controls (`css_bad=3`) + `6/6` capsule tamper guards (`rc=61..66`): stdout SHA-256 `e9e6cc8fdac8e10116758f4b22d192545da6b4fb0322ca0e9087092be678eb22` (bit-exact across all 3 nodes).
- **2-Node Fail-Closed Publisher Parity (`MacBook a64macos == DGX Spark Grace aarch64`):**
  - `paper/qldpc_2d_threshold_bench.tex`: `2d3d8a8cf656597fd2fe1d1bfad0912e2dd67a1a76c69ffafbcda9ed8b383686`
  - `paper/qldpc_2d_threshold_bench.zenodo.json`: `862fc642b8e23e3d865568280dc910a37d6fc51c8b54868330ad88184512a3c2`
  - `paper/qldpc_2d_threshold_bench.cff`: `204b62cf1d573b574548ff5732bfcc1286ce0f1ac17c63d8ac3b16c3371f0800`
- **2-Node Verifier/Exporter Parity (`experiments/qldpc_2d_threshold_bench/`, commit `9e05c809`):**
  - `qldpc_verify_export.om` Mode-0 stdout SHA-256 `8a8a93b8a2f1f5861219e24fe121264630d1cbd723c509dc7edf4064d8442c64`, FNV-64 `0x751662a23eedb704`, **32/32 exported `.mtx`/`.tsv`/noiseless `.stim` files bit-identical** across MacBook and Spark.
  - `qldpc_orbit_search.om` stdout SHA-256 `bb3041a4cfd83e38ed77dcc50621083b34c63163df3428d43776c1c91777388c` bit-identical across MacBook and Spark.

## 3. Formal Verification Floor (Standalone Zero-Mathlib Lean 4)

- **File:** `proofs/QLdpc2DThresholdLaw.lean` (`3,397` lines, SHA-256 `de4242f3496cafb5a56aaddda4af5a72255bcbb9322c6c42a199c40f3bf15060`)
- **Theorems & Hygiene:** `97` public theorems (`7` broken-model negative controls `neg_ctrl_1..neg_ctrl_7`), `0 sorry`, `0 native_decide`, `0` warnings across all three toolchains:
  - MacBook Lean `4.32.2`: `rc=0`, `27` explicit `#print axioms` (`1 [] / 1 [propext] / 11 [propext, Quot.sound] / 14 [propext, Classical.choice, Quot.sound]`)
  - MacBook Lean `4.36.0`: `rc=0`, identical `27` explicit `#print axioms` (`1 [] / 1 [propext] / 11 [propext, Quot.sound] / 14 [propext, Classical.choice, Quot.sound]`)
  - DGX Spark Lean `4.36.0`: `rc=0`, identical `27` explicit `#print axioms` (`1 [] / 1 [propext] / 11 [propext, Quot.sound] / 14 [propext, Classical.choice, Quot.sound]`)
  - Exhaustive `#print axioms` across all `97/97` declarations audited independently (`bad_axioms=0`).
- `#print axioms`: `[propext, Classical.choice, Quot.sound]`
- `broken_model_controls`: `14/14` total refuted/caught (`7/7` Lean 4 `REFUTED_AS_EXPECTED`: `neg_ctrl_1_non_commuting_blocks_break_css`, `neg_ctrl_2_single_check_corruption_anticommutes`, `neg_ctrl_3_single_pauli_error_triggers_syndrome`, `neg_ctrl_4_stabilizer_row_is_trivial_not_logical`, `neg_ctrl_5_inflated_k10_refuted_for_bb15x6`, `neg_ctrl_6_weight7_violates_thickness2_deg3`, `neg_ctrl_7_non_abelian_d3_fails_4cycle`; `4/4` pure-OM-2 `CAUGHT_PASS`: `NEG_CTRL_1_CSS_FLIP`, `NEG_CTRL_2_BAD_CNOT_SCHED` (`x_to_z_leak=810`), `NEG_CTRL_3_BAD_LOGICAL`, `NEG_CTRL_4_BAD_BIPLANAR`; `3/3` Stim `PASS`: `NEG_CTRL_A_SINGLE_X_PAULI`, `NEG_CTRL_B_SINGLE_Z_PAULI`, `NEG_CTRL_C_BAD_SCHED` (`4,474` noiseless flips/100 shots)).

## 4. Circuit-Level Monte Carlo Receipts (`CPU_HOST_VERIFIED`, 24,649,000 Shots)

- **Raw Verified CSVs (`experiments/qldpc_2d_threshold_bench/results/`):**
  - `bb_bposd_bench.csv` (`687b1ac6d6866a9257a42ded74635190694eba337cd72eb436fe679003cd1cf8`): `45` rows, `1,403,000` BB Z-memory serial dynamic Min-Sum BP+OSD-CS7 shots (`2,250.4 s` wall time on 20-core Spark Grace).
  - `bb_xmem_check.csv` (`1408126e164e97a66fcdaab400355988f80f21092b1b19f37ffea1e48b220113`): `8` rows, `86,000` BB X-memory symmetry shots (`348.1 s` wall time).
  - `surface_code_bench.csv` (`80cf79e1660ae05492502fed8b2dd01fc5be28dab3c2da9b8f8065702196cf06`): `99` rows, `23,160,000` rotated surface-code ($d \in \{5..17\}$) PyMatching MWPM shots (`146.5 s` wall time).
  - `summary_metrics.json` (`44e4691aca9449855fa7270b6501b576b6c74016485d07f65bdc89a93e2a8718`) & `RECEIPT.md` (`bed74b3031f5cce64870405ac3df5584cb7822e74164da71d0fa3a50de22006b`).
- **Key Verified Highlights:**
  - Bravyi Gross `[[144,12,12]]` reproduces *Nature* 2024: `p_th = 0.741%` (`q/cyc`), `0/120k` at `p = 1e-3`, `1.22e-6` (`14/80k`) at `p = 2e-3`, `10.26x` cont. / `14.04x` odd-SC savings.
  - At `p = 2e-3`, all 3 novel codes beat Gross in $p_L^{\text{q/cyc}}$: `BB(15x6)` `3.91e-7` (`3.11x` lower, `6.26x`/`7.49x` savings), `BB(18x6)` `5.21e-7` (`2.33x` lower, `7.58x`/`9.36x` savings), `BB(12x9)` `5.95e-7` (`2.04x` lower, `4.97x`/`6.24x` savings).
  - At `p = 3e-3` and `p = 4e-3`, isotropic `BB(12x9)` (`aod_span = 3`, steepest slope $\alpha = 9.27$) reaches `3.72e-6` (`4.61x` below Gross, `7.39x`/`8.31x` savings) and `2.01e-5` (`7.09x` below Gross, `8.09x` cont. / `8.31x` odd-SC savings — exceeding its static `7.26x` ratio).

## 5. Honest Scope & Non-Claims

- All Monte Carlo simulation runs are `CPU_HOST_VERIFIED` on 20-core DGX Spark Grace CPU with zero GPU execution; physical quantum hardware remains `NOT_RUN`.
- Novel code distances (`16`, `12`, `14`, and bonus `18`, `16`) remain 10,000-round `QDistRnd` upper bounds $d \le d_{\text{wit}}$; exhaustive $\binom{180}{15}$ branch-and-bound was not executed.
- `BB(15x6)` circuit-level hook-limited savings (`5.49x–6.42x` continuous / `7.49x` odd-SC at `p = 2e-3..4e-3`) vs static `11.38x` are reported transparently.
- External `stim 1.16.0`, `ldpc 2.4.1`, and `pymatching 2.4.0` serve strictly as the industry-standard circuit-level simulation and decoding harness; all first-party verification, export, orbit search, and `OMSC01` sealing/publishing code is 100% pure seeded `OM-2` (zero C, zero GCC, zero libc, zero CUDA, zero Wolfram).

```yaml
audit_metadata:
  stem: qldpc_2d_threshold_bench
  scope: CPU_HOST_VERIFIED
  lean4:
    file: proofs/QLdpc2DThresholdLaw.lean
    version: "4.36.0"
    theorems: 97
    sorry_count: 0
    native_decide_count: 0
    axioms: [propext, Classical.choice, Quot.sound]
    broken_model_controls:
      - neg_ctrl_1_non_commuting_blocks_break_css
      - neg_ctrl_2_single_check_corruption_anticommutes
      - neg_ctrl_3_single_pauli_error_triggers_syndrome
      - neg_ctrl_4_stabilizer_row_is_trivial_not_logical
      - neg_ctrl_5_inflated_k10_refuted_for_bb15x6
      - neg_ctrl_6_weight7_violates_thickness2_deg3
      - neg_ctrl_7_non_abelian_d3_fails_4cycle
  monte_carlo:
    verdict: STIM_MONTE_CARLO_BPOSD_PASS
    total_shots: 24649000
    bb_zmem_shots: 1403000
    bb_xmem_shots: 86000
    surface_code_shots: 23160000
    gpu_used: false
    physical_quantum_hardware: NOT_RUN
```
