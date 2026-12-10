---
audit_metadata:
  paper_number: 579
  paper_stem: su3_beta6_conditional_peeling
  audit_floor: "2026-11-28"
  status: LIVE
  zenodo_doi: "10.5281/zenodo.25027935"
  zenodo_url: "https://zenodo.org/records/25027935"
  hardware_scope: CPU_ONLY
  lean_file: proofs/Su3Beta6ConditionalPeelingLaw.lean
  lean_verified: true
  lean_declarations: 23
  sorry_count: 0
  native_decide_count: 0
  axioms: [propext, Classical.choice, Quot.sound]
  broken_model_controls:
    - neg_ctrl_01_forward_lex_freezes_45_plaquettes
    - neg_ctrl_02_torus_seam_freezes_72_plaquettes
    - neg_ctrl_03_q_one_third_breaks_3q_lt_one
    - neg_ctrl_04_constant_center_field_is_pure_gauge
    - neg_ctrl_05_c_star_ge_c_breaks_573_target
    - neg_ctrl_06_wrong_step_order_exceeds_3_plaquettes
    - neg_ctrl_07_corrupted_chebyshev_coeff_breaks_3q_lt_one
    - neg_ctrl_08_reflected_96_cells_not_disjoint
  omc_target_audit:
    witness: CLEAN
    publisher: CLEAN
  capsule_sha256: 13a119eb709ae092ac5a2d570d7072a9aa2677a1f3c4bcc7dbd57a3c4860b241
  omh08_x0: "0x86271ce25a468202"
  root_digest: "0x00c748fac4fd38cb"
---

# Omega Inspector & Audit Receipt — Paper #579 (`su3_beta6_conditional_peeling`)

- **Date:** 2026-12-09
- **Live Zenodo DOI:** `10.5281/zenodo.25027935` (Concept `10.5281/zenodo.25027934`, https://zenodo.org/records/25027935, HTTP `200 OK`)
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`, sole human author; AI tooling disclosed via provenance notes; external technical audit gratefully credited for prompting the `#578` reflection clarification `OS-96` $\to$ `DISJOINT-96`, closed-cell boundary counterexample, periodic torus seam count `72/96`, and `64`-step simultaneous extension strategy)
- **License:** `Apache-2.0 WITH LLVM-exception` (code & proofs); `CC-BY-4.0` (manuscript)
- **Cited Predecessor DOIs (HTTP `200 OK`):**
  - Wave 9 Dual-Cliff Canyon Closure (Paper #573): `10.5281/zenodo.25010186` (https://zenodo.org/records/25010186)
  - Degree-40 Chebyshev Majorant & Even-Torus Chessboard Obstruction (Paper #576): `10.5281/zenodo.25013133` (https://zenodo.org/records/25013133)
  - Direct Bad-Block Touching Correlations & All-Block Dual-TI (Paper #578): `10.5281/zenodo.25020138` (https://zenodo.org/records/25020138)

## 1. Pure Seeded OM-2 Witness & S9 Publisher Audit

- **Witness:** `src/omsci_su3_beta6_conditional_peeling.om` (`omega-inspector scan --strict --json`: `rc=0 CLEAN`, `functions=79`, `edges=168`, `max_regs=15`, `spill_regs=0`, `param_over6=0`)
- **Literal-Capsule Gate (`literal_audit_gate.txt`):** `src/omsci_literal_audit_gate.om`: `AUDIT_PASS`, `audited_fns=53`, `live_checked=29`, `fixed_pass_text=0`, `lit_only_stage=0`, `lit_tautology_if=0`, `dyn_odec_prints=20`, `no_dyn_report=0`, `no_live_compute=0`
- **Publisher (`S9 PUBLISH`):** `src/omsci_su3_beta6_conditional_peeling_publish.om` (`omega-inspector scan --strict --json`: `rc=0 CLEAN`, `functions=20`, `edges=32`, `max_regs=11`, `spill_regs=0`, `param_over6=0`)
- **Verbatim Unified Live Bundle:** `experiments/ym_beta6_conditional_peeling/raw_logs/su3_beta6_conditional_peeling_live_bundle.txt` (`279,387` bytes, `1,687` lines, FIPS 180-4 SHA-256 `1567b3b4c3e82de724204d7b0fdc713e571571693f0af89e7d2aa1615079263d`)
- **8/8 Adversarial Mutation Suite (`mutation_tests.txt`):** `MUTATION_TESTS_PASS=8/8` (`M1` valid perturbation shifts stdout & capsule `4c6d87f7...`, `M2`..`M8` all trap `rc=108`)

## 2. 3-Node Bit-Exact `OMSC01` Capsule Parity & Fail-Closed Tamper

- **MacBook (`a64macos`):** `paper/su3_beta6_conditional_peeling.omp` (`672`-byte container, SHA-256 `13a119eb709ae092ac5a2d570d7072a9aa2677a1f3c4bcc7dbd57a3c4860b241`, `verify-capsule rc=0`, `omh08_x0=0x86271ce25a468202`, `root_digest=0x00c748fac4fd38cb`)
- **DGX Spark (`aarch64` Linux CPU):** byte-identical `13a119eb709ae092ac5a2d570d7072a9aa2677a1f3c4bcc7dbd57a3c4860b241`, `VERI_PASS`, 1-bit tamper `rc=61`
- **Raspberry Pi 5 `hub` (`aarch64` Linux):** byte-identical `13a119eb709ae092ac5a2d570d7072a9aa2677a1f3c4bcc7dbd57a3c4860b241`, `VERI_PASS`, 1-bit tamper `rc=61`
- **`x86linux` cross-compile check:** `omc target x86linux` emits valid `418,381`-byte statically linked ELF 64-bit x86-64 binary; `.github/workflows/omp-witness-x86.yml` updated to `14/14` CI literal gate
- **Publisher tamper test:** 1-bit byte-64 tamper exits `rc=61` emitting `0` bytes (`paper/su3_beta6_conditional_peeling.{tex,pdf,zenodo.json,cff}` emit cleanly with `OVERFULL_HBOX=0`, `MISSING_CHAR=0`, `0` plural pronouns)

## 3. Exact Weyl-Haar Certificate, Archive Replay & Direct Simulation (`CPU_ONLY`)

- **Exact Weyl-Haar 64-Step Certificate (`su3_weyl_haar_cert.om`, zero floats, MacBook == Spark `0` diff):**
  - Exact `44/45`-digit rational $q = 3311353794951619064614534395030734807572878171 / 14780882941434592331608321020638329760100000000 = 0.224029498648490620 \in (0.224029, 0.224030)$, certifying $3q < 673/1000 < 1$, $1 - 3q > 3279/10000$, and 64-step Haar survival floor $> 2.08 \times 10^{-16}$.
  - Decreasing-sum 64-step peeling order completes all `96` owned plaquettes at $\le 3$/step with exact histogram `{0:16, 1:16, 2:16, 3:16}`, `24/48/24` link-share split, `20` link-sharing blocks (`10` lex-gt, `10` lex-lt), and exact periodic torus seam freeze `72/96` (`24` interior) for all $B \in \{2,3,4,6,8\}$.
- **Archive 48-Chain Replay (`su3_archive_peeling_replay.om`, `61,696,000` block samples, MacBook == Spark `0` diff):**
  - Double site-reflection ($x_2=0, x_3=0$) 4-cell square failure rates: `498.01x` ($L=8$), `522.62x` ($L=12$), `514.52x` ($L=16$) above $c^4$ (`95.99%`–`96.96%` shared plaquettes).
  - Canonical disjoint $B_b^{96}$ archive conditional counts stay far below $c = 4573/136080 = 0.033605232$: `6,644/376,413` (`1.7651% ± 0.0239%`) on `ge2_of_8_faces`, `PAST k=1..4` (`1.6370%`, `1.7423%`, `2.1786%`, `0/2`), `FUT k=1..4` (`1.6370%`, `1.8013%`, `2.0385%`, `0/1`).
- **Direct Conditional Peeling & Frozen-Exterior Suite (`CPU_ONLY`, `0%` GPU, `473` Spark Grace CPU runs, `total_viol=0`, `max_unit_err=0.000000000`, `sc_bad_sum=5317`, `fe_bad_sum=393049`):**
  - **All `12/12` `(L, S)` soft-conditioned peeling ensembles PASS** $\Pr < c$ with ergodicity $|z| \le 1.98 < 3.0$:
    - `FUT-4` (Primary reverse-lex): `L=8: 0.019156 ± 0.001055 (0.570 c)`, `L=12: 0.020833 ± 0.001394 (0.620 c)`
    - `PAST-4` (Forward-lex): `L=8: 0.020688 ± 0.000701 (0.616 c)`, `L=12: 0.021146 ± 0.001564 (0.629 c)`
    - `FUT-10`: `L=8: 0.023313 ± 0.000965 (0.694 c)`, `L=12: 0.023854 ± 0.001651 (0.710 c)`
    - `PAST-10`: `L=8: 0.021656 ± 0.000705 (0.644 c)`, `L=12: 0.021146 ± 0.001306 (0.629 c)`
    - `ALL-8` (torus closing): `L=8: 0.028094 ± 0.000909 (0.836 c)`, `L=12: 0.027813 ± 0.001601 (0.828 c)`
    - `FREE`: `L=8: 0.015250 ± 0.000701 (0.454 c)`, `L=12: 0.011875 ± 0.001225 (0.353 c)`
  - **Frozen-exterior suite (`CAVITY_64` & `HALFSPACE_LGT`, `L=8, 12`, `own=0`):**
    - `COLD` (`0.0075%`–`0.1042%`) and `WILSON_TYP` (`1.2413%`–`1.4250%`, `0.369`–`0.424 c`) PASS `< c`.
    - `HAAR_HOT` (`40.45%`–`50.77%`), `Z3_FACE_FLUX` (`56.83%`–`76.43%`, `24` boundary faces $D=1.5$), and `Z3_CONST_FLUX` (`65.05%`–`87.90%`, `100%` frozen plaquettes $D=1.5$) FAIL $c$ (disproving any uniform worst-case frozen-link Dobrushin ceiling at $\beta=6.0$) while remaining strictly $< 1$ (confirming the 64-step extension theorem).
    - `TORUS_SEAM_CTRL` (`L=8`, `COLD`) confirms exact `72/96` frozen owned plaquettes and $\Pr = 1.000000$ (`1000/1000`).

## 4. Lean 4 Formal Verification (`#print axioms`, `0 sorry`, `0 native_decide`) & Negative Controls

- `proofs/Su3Beta6ConditionalPeelingLaw.lean` (`1,968` lines, `SHA-256 6fcbdc2cab345507cd298c524172156802ff8b4dc9fe7e052a30e23711ebbcaa`):
  - Verified with `lean -DwarningAsError=true` (`exit 0`, `0` errors, `0` warnings) on Apple Silicon MacBook (`lean_mac.txt`) and DGX Spark (`lean_spark.txt`).
  - `23/23` `#print axioms` declarations (`15` theorems + `8` broken-model controls), `0 sorry`, `0 native_decide`, strictly standard core axioms (`[propext, Classical.choice, Quot.sound]`).

| Control ID | Broken-Model / Adversarial Claim Refuted | Source Module | Verdict |
|---|---|---|---|
| `neg_ctrl_01_forward_lex_freezes_45_plaquettes` | Forward-lex conditioning claimed to leave owned plaquettes unfrozen (`45` frozen) | `Su3Beta6ConditionalPeelingLaw.lean` | `REFUTED` |
| `neg_ctrl_02_torus_seam_freezes_72_plaquettes` | Periodic torus seam claimed to leave owned plaquettes unfrozen (`72/96` frozen) | `Su3Beta6ConditionalPeelingLaw.lean` | `REFUTED` |
| `neg_ctrl_03_q_one_third_breaks_3q_lt_one` | Marginal bound $q = 1/3$ claimed to satisfy $3q < 1$ | `Su3Beta6ConditionalPeelingLaw.lean` | `REFUTED` |
| `neg_ctrl_04_constant_center_field_is_pure_gauge` | Constant center-valued link field claimed to create non-zero plaquette defects | `Su3Beta6ConditionalPeelingLaw.lean` | `REFUTED` |
| `neg_ctrl_05_c_star_ge_c_breaks_573_target` | Conditional ceiling $c^* \ge c$ claimed to clear Paper #573 target | `Su3Beta6ConditionalPeelingLaw.lean` | `REFUTED` |
| `neg_ctrl_06_wrong_step_order_exceeds_3_plaquettes` | Increasing-sum link order claimed to complete $\le 3$ plaquettes/step (`6` completed, $6q > 1$) | `Su3Beta6ConditionalPeelingLaw.lean` | `REFUTED` |
| `neg_ctrl_07_corrupted_chebyshev_coeff_breaks_3q_lt_one` | Perturbing $c_0$ by $+0.15$ claimed to preserve $3q < 1$ | `Su3Beta6ConditionalPeelingLaw.lean` | `REFUTED` |
| `neg_ctrl_08_reflected_96_cells_not_disjoint` | Double site-reflected $B_0^{96}$ cells claimed disjoint (`4` shared ridge plaquettes) | `Su3Beta6ConditionalPeelingLaw.lean` | `REFUTED` |

- **Honest Open / `NOT_RUN` Scope:** Extending local conditioned bounds to arbitrary earlier cluster geometries (OPEN), $L > 12$ direct conditional peeling (`NOT_RUN`), and the Clay Millennium $a \to 0$ continuum mass gap (OPEN) are explicitly marked non-claimed.
