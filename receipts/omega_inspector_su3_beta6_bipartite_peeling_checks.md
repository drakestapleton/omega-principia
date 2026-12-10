---
audit_metadata:
  paper_number: 580
  paper_stem: su3_beta6_bipartite_peeling
  audit_floor: "2026-11-28"
  status: LIVE
  zenodo_doi: "10.5281/zenodo.25029941"
  zenodo_url: "https://zenodo.org/records/25029941"
  hardware_scope: CPU_ONLY
  lean_file: proofs/Su3Beta6BipartitePeelingLaw.lean
  lean_verified: true
  lean_declarations: 21
  sorry_count: 0
  native_decide_count: 0
  axioms: [propext, Classical.choice, Quot.sound]
  broken_model_controls:
    - neg_ctrl_01_odd_torus_B3_non_bipartite
    - neg_ctrl_02_smaller_class_first_breaks_bound
    - neg_ctrl_03_c1_27_c2_43_fails_573
    - neg_ctrl_04_uniform_single_step_fails_closing
    - neg_ctrl_05_wrong_halfspace_counts
    - neg_ctrl_06_odd_face_neighbors_freeze_72_plaquettes
    - neg_ctrl_07_uncompensated_phase2_35_fails_c
    - neg_ctrl_08_endpoint_does_not_entail_intermediate_subset
  omc_target_audit:
    witness: CLEAN
    publisher: CLEAN
  capsule_sha256: 79c2579447716485ea7adf430701588177ead338e2b90e034d8abccad9771103
  omh08_x0: "0xc76f851dd058e8b8"
  root_digest: "0xffb23c5731ab7519"
---

# Omega Inspector & Audit Receipt — Paper #580 (`su3_beta6_bipartite_peeling`)

- **Date:** 2026-12-10
- **Live Zenodo DOI:** `10.5281/zenodo.25029941` (Concept `10.5281/zenodo.25029940`, https://zenodo.org/records/25029941, HTTP `200 OK`)
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`, sole human author; AI tooling disclosed via provenance notes; external technical audit gratefully credited for: (a) the `4.29%`/`4.25%` closing-step discovery ruling out uniform single-step `<= 3.36%` peeling on periodic tori, (b) the independent `2.19%`/`2.22%` and `3.22%`/`3.26%` checkerboard measurements, (c) the complete-phase TI ratio strategy, and (d) the exact `85`/`518` literal lexicographic half-space count correction)
- **License:** `Apache-2.0 WITH LLVM-exception` (code & proofs); `CC-BY-4.0` (manuscript)
- **Cited Predecessor DOIs (HTTP `200 OK`):**
  - Wave 9 Dual-Cliff Canyon Closure (Paper #573): `10.5281/zenodo.25010186` (https://zenodo.org/records/25010186)
  - Degree-40 Chebyshev Majorant & Even-Torus Chessboard Obstruction (Paper #576): `10.5281/zenodo.25013133` (https://zenodo.org/records/25013133)
  - Direct Bad-Block Touching Correlations & All-Block Dual-TI (Paper #578): `10.5281/zenodo.25020138` (https://zenodo.org/records/25020138)
  - Conditional Peeling Law, Exact Weyl-Haar 64-Step Extension & Frozen-Exterior Counterexamples (Paper #579): `10.5281/zenodo.25027935` (https://zenodo.org/records/25027935)

## 1. Pure Seeded OM-2 Witness & S9 Publisher Audit

- **Witness:** `src/omsci_su3_beta6_bipartite_peeling.om` (`omega-inspector scan --strict --json`: `rc=0 CLEAN`, `functions=77`, `edges=158`, `max_regs=16`, `param_over6=0`)
- **Literal-Capsule Gate (`literal_audit_gate.txt`):** `src/omsci_literal_audit_gate.om`: `AUDIT_PASS`, `audited_fns=51`, `live_checked=28`, `fixed_pass_text=0`, `lit_only_stage=0`, `lit_tautology_if=0`, `dyn_odec_prints=21`, `no_dyn_report=0`, `no_live_compute=0`
- **Publisher (`S9 PUBLISH`):** `src/omsci_su3_beta6_bipartite_peeling_publish.om` (`omega-inspector scan --strict --json`: `rc=0 CLEAN`, `functions=20`, `edges=32`, `max_regs=11`, `spill_regs=0`, `param_over6=0`)
- **Verbatim Unified Live Bundle:** `experiments/ym_beta6_bipartite_peeling/raw_logs/su3_beta6_bipartite_peeling_live_bundle.txt` (`268,169` bytes, `1,019` lines, FIPS 180-4 SHA-256 `c3cf2a1f363c66458b37d735ee52465350fa4aa634bde30dbd0c0e1f86bbd727`)
- **8/8 Adversarial Mutation Suite (`mutation_tests.txt`):** `MUTATION_TESTS_PASS=8/8` (`M1` valid perturbation shifts stdout & capsule `cb407c52...`, `M2`..`M8` all trap `rc=108`)

## 2. 3-Node Bit-Exact `OMSC01` Capsule Parity & Fail-Closed Tamper

- **MacBook (`a64macos`):** `paper/su3_beta6_bipartite_peeling.omp` (`672`-byte container, SHA-256 `79c2579447716485ea7adf430701588177ead338e2b90e034d8abccad9771103`, `verify-capsule rc=0`, `omh08_x0=0xc76f851dd058e8b8`, `root_digest=0xffb23c5731ab7519`)
- **DGX Spark (`aarch64` Linux CPU):** byte-identical `79c2579447716485ea7adf430701588177ead338e2b90e034d8abccad9771103`, `VERI_PASS`, 1-bit tamper `rc=61`
- **Raspberry Pi 5 `hub` (`aarch64` Linux):** byte-identical `79c2579447716485ea7adf430701588177ead338e2b90e034d8abccad9771103`, `VERI_PASS`, 1-bit tamper `rc=61`
- **`x86linux` cross-compile check:** `omc target x86linux` emits valid `373,326`-byte statically linked ELF 64-bit x86-64 binary (`SHA-256 6d1cf06dc5afad9d9b5aad6e90ae9cbf365290b60d68a131492911d283228ee8`); `.github/workflows/omp-witness-x86.yml` updated to `15/15` CI literal gate
- **Publisher tamper test:** 1-bit byte-64 tamper exits `rc=61` emitting `0` bytes (`paper/su3_beta6_bipartite_peeling.{tex,pdf,zenodo.json,cff}` emit cleanly with `OVERFULL_HBOX=0`, `MISSING_CHAR=0`, `0` plural pronouns)

## 3. Complete-Phase Dual-TI 3-Way Closure & 16-Ensemble Conditional Probes (`CPU_ONLY`)

- **Complete-Phase Dual-TI & 3-Way Closure (`bipartite_ti/`, `CPU_ONLY`, `0%` GPU, `412` Spark Grace CPU runs, `unit_errs=0`, `viol_errs=0`, MacBook == Spark `0`-byte diff on `summary_ti.txt` & `witness_ti.json`):**
  - `L=4`: `p_even_wall=0.015120 ± 0.000180` (`p_beta=0.017408`, `z_dual=-1.19σ`), `p_all_wall=0.021005 ± 0.000193` (`p_beta=0.021139`, `z_dual=-0.11σ`), direct `p_odd|even=0.028437 ± 0.000332` vs ratio `0.029181 ± 0.000639` (`z_closure=-1.041σ`, PASS).
  - `L=8`: `p_even_wall=0.018074 ± 0.000105` (`0.538 c`, `p_beta=0.016334`, `z_dual=+1.85σ`), `p_all_wall=0.025854 ± 0.000114` (`0.769 c`, `p_beta=0.025244`, `z_dual=+0.87σ`), direct `p_odd|even=0.037532 ± 0.000213` (`1.117 c`) vs ratio `0.036983 ± 0.000391` (`z_closure=+1.229σ`, PASS), phase geometric mean `sqrt(p_even * p_odd|even) = 0.026045 = 0.775 c < c`, hysteresis `|z_hyst| <= 0.87`.
- **16-Ensemble Conditional Peeling Probes (`cond_probes/`, `CPU_ONLY`, `0%` GPU, `148` Spark Grace CPU runs, `total_viol=0`, `max_unit_err=0.000000000`, `probe_bad_sum=4111`, `max_erg_abs_z=2.348 <= 2.35 < 3.0`, `tau_int <= 0.79`, MacBook == Spark `0`-byte diff on `summary_probes.txt` & `witness_probes.json`):**
  - Phase 1 (`EVEN12`, `EVEN_HALF`, `EVEN_ALL`) and literal `HALFSPACE_SOFT` (`85`/`518`) all PASS `< c` (`0.033605232`) at both `L=8` and `L=12`; `ODD_FIRST` `M/2`-translation-averaged passes (`0.032270 ± 0.000137` at `L=8`, `0.032100 ± 0.000089` at `L=12`).
  - Phase 2 (`ODD_HALF`, `ALL20`, closing-step `ALL_M1 = 0.046597 / 0.046500` = `1.387 c / 1.384 c`) exceed `c`, confirming the external audit.
  - Endpoint geometric mean `sqrt(EVEN_ALL * ALL_M1)`: `L=8: 0.031621 ± 0.001055` (`0.941 c`), `L=12: 0.031619 ± 0.001889` (`0.941 c`) — both PASS `< c`.

## 4. Lean 4 Formal Verification (`#print axioms`, `0 sorry`, `0 native_decide`) & Negative Controls

- `proofs/Su3Beta6BipartitePeelingLaw.lean` (`2,620` lines, `SHA-256 0cc012d3a1bc9526f3c1479c1c9eaf2b75a22483fddd9adb998d7edc6ef5c9c8`):
  - Verified with `lean -DwarningAsError=true` (`exit 0`, `0` errors, `0` warnings) on Apple Silicon MacBook (`lean_mac.txt`, `28.07s`) and DGX Spark (`lean_spark.txt`, `27.11s`).
  - `21/21` `#print axioms` declarations (`13` theorems + `8` broken-model controls), `0 sorry`, `0 native_decide`, strictly standard core axioms (`[propext, Classical.choice, Quot.sound]`).

| Control ID | Broken-Model / Adversarial Claim Refuted | Source Module | Verdict |
|---|---|---|---|
| `neg_ctrl_01_odd_torus_B3_non_bipartite` | Odd block-torus $B=3$ claimed to admit parity bipartition | `Su3Beta6BipartitePeelingLaw.lean` | `REFUTED` |
| `neg_ctrl_02_smaller_class_first_breaks_bound` | Peeling smaller parity class first claimed to preserve $\Pr(T)^2 \le (c_1 c_2)^{\|T\|}$ | `Su3Beta6BipartitePeelingLaw.lean` | `REFUTED` |
| `neg_ctrl_03_c1_27_c2_43_fails_573` | Pair $(c_1=0.027, c_2=0.043)$ claimed to satisfy $c_1 c_2 < c^2$ | `Su3Beta6BipartitePeelingLaw.lean` | `REFUTED` |
| `neg_ctrl_04_uniform_single_step_fails_closing` | Uniform single-step bound $\le c$ claimed compatible with $4.29\%$ closing rate | `Su3Beta6BipartitePeelingLaw.lean` | `REFUTED` |
| `neg_ctrl_05_wrong_halfspace_counts` | `EVEN_ALL` count $M/2 - 1$ ($127$/$647$) claimed equal to literal lex half-space count ($85$/$518$) | `Su3Beta6BipartitePeelingLaw.lean` | `REFUTED` |
| `neg_ctrl_06_odd_face_neighbors_freeze_72_plaquettes` | Mixed-parity face neighbors claimed to leave owned plaquettes unfrozen (`72/96` frozen) | `Su3Beta6BipartitePeelingLaw.lean` | `REFUTED` |
| `neg_ctrl_07_uncompensated_phase2_35_fails_c` | Uncompensated Phase 2 rate $0.035$ claimed below Paper #573 target $c$ | `Su3Beta6BipartitePeelingLaw.lean` | `REFUTED` |
| `neg_ctrl_08_endpoint_does_not_entail_intermediate_subset` | Endpoint-only bounds (`EVEN_ALL`, `ALL_M1`) claimed to logically entail arbitrary intermediate-subset bounds | `Su3Beta6BipartitePeelingLaw.lean` | `REFUTED` |

- **Honest Open / `NOT_RUN` Scope:** Rigorous analytic uniformity over arbitrary first-color subsets $S_1 \subset T_1 \setminus \{b\}$ and partially filled second-color subsets $S_2 \subset T_1 \cup (T_2 \setminus \{b\})$ (`OPEN`), volumes $L > 12$ (`NOT_RUN`), and the Clay Millennium $a \to 0$ continuum mass gap (`OPEN`) are explicitly marked non-claimed.
