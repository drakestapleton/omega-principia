# SU(3) Yang–Mills / mass-gap programme: audit report

- **Date:** 2026-12-08
- **Audited source:** `drakestapleton/omega-principia` at `491df164ab4a2274e609d1b75028549e35b43b48`. The clone was shallow (51 commits), so history older than that window was not inspected.
- **Scope:**
  - 430 Omega programs in `src/` whose names match `su3|yang|mass_gap|balaban|clay|osterwalder|glueball|polyakov`;
  - 196 Lean files in `proofs/` (141 top-level files plus `proofs/su3_*` and `proofs/yang_su3_mathlib`);
  - the matching papers and receipts.
- **Method:** static analysis, compilation with both published compilers, execution, mutation tests (negative controls), physics checks against independent literature values, Lean builds, and two independent reviews. The reviews are in `reviews/` and their key claims were re-checked; the corrections are listed in §7.

## 1. Verdict

| Question | Answer | Status |
|---|---|---|
| Does the repo prove the Clay Yang–Mills existence-and-mass-gap problem? | **No.** No Lean file states it unconditionally. The papers' own scope notices say it is open. | EXERCISED |
| Is there genuine lattice Monte Carlo code? | **Yes.** `src/su3_glueball_corr.om` builds, passes its self-test, and reproduces literature Wilson plaquettes at β = 5.7, 6.0, 6.2. | EXERCISED |
| Do the capsule witnesses (`omsci_su3_*`, `omsci_yang_mills_*`, `su3_*_fit`) verify physics? | **No.** 36 of the 83 staged capsules have at least one stage made only of literal comparisons. A mutation test shows the glueball capsule passes with wrong physics values. | EXERCISED |
| Are capsule numbers traceable to recorded engine runs? | **No**, for every capsule audited (7 targets plus all 36 with literal-only stages). Some other engine runs are logged (e.g. `receipts/su3_balaban_12op_L16_spark.txt`). | EXERCISED |
| Do the Lean "mass-gap" theorems concern Yang–Mills? | **Mostly no.** 137 files are core Lean with no reals, measures or SU(3). Their headline results are arithmetic on literals. The Mathlib files contain real finite-lattice mathematics but only reach strong coupling (β ≤ 0.467); the continuum bridge takes the hard steps as hypotheses. | EXERCISED |
| Can a third party rebuild everything from the repo? | **No.** The pinned x86_64 `omc` cannot build 60 programs, including the core RG engines. All 55 `proofs/su3_*` / `yang_su3_mathlib` files import 9 modules that are absent from the repo. | EXERCISED |

## 2. Environment (verified)

- Linux x86_64 container, 4 cores, 15 GiB RAM, no GPU. The 5 GB10/VFIO programs are NOT_RUN.
- Compilers, from `https://interplane.io/omega/downloads/`:
  - x86_64: omega-mv `bb1f6ccb669716f0171518dcd31f13bfa5d3866d`, `omc` sha256 `3a37688c7bdf1b0a06d5f60a0f162fbec7df21e7910067a5407786e84a3005d9`.
  - aarch64: omega-mv `3086ed3ca1061b2625a48d175cd5ac990e783655`, `omc` sha256 `34d611ca0415eab1728d3234911d90e74af17ba9ab0c581d559f48274d7ca6d3`, run under `qemu-aarch64-static`.
  - Each archive matched its published `.sha256`. The manifests come from the same server and the repo pins neither hash, so the match shows integrity, not authenticity.
- Lean: `leanprover/lean4:v4.36.0` (commit `611c117b`), with the Mathlib v4.36.0 cache. These are the versions the repo pins. Paper #533 cites Lean 4.32.0.
- All hashes: `data/hashes_of_tools_and_binaries.txt`.

## 3. Omega programs

### 3.1 Inventory (`tools/om_classify.py` → `data/inventory.json`)

| Class | Files | Meaning |
|---|---|---|
| A simulation engine | 18 | f64 lattice arrays plus heatbath, overrelaxation or RNG |
| B reads input | 173 | Mostly `_publish` verifiers that read the 672-byte capsule from stdin and check it, not physics |
| C constant-check capsule | 12 | At least half of all predicates are literal-only, and the file prints PASS texts |
| D capsule, mixed | 139 | Capsule structure with some computed checks |
| E other compute | 88 | Algebraic or enumerative programs, tables, emitters |

### 3.2 Literal-only stages (`tools/stages.py` → `data/stage_literal_analysis.json`)

- 83 programs define `run_stage*` functions.
- **36** of them contain at least one stage in which every `if` compares only numeric literals, e.g. `src/omsci_su3_glueball_mass_canyon.om:306-347`, `src/omsci_su3_balaban_2step_rg16.om:270-288`.
- Such a stage reaches the same verdict on every run. Its PASS is fixed when the source is written.

### 3.3 Negative control: glueball capsule (`negative_controls/`)

| Variant | Edit to `src/omsci_su3_glueball_mass_canyon.om` | Result |
|---|---|---|
| original | — | `PASS`, prints `dip=2.221 reb6000=2.949` |
| M1 | internal β = 5.70 scalar value 2221 → 1500 | **`PASS`**, and still prints `dip=2.221` |
| M2 | continuum value 2949 → 9000 | **`PASS`** |
| M3 | 2221 → 2500 (breaks the capsule's own bound) | `FAIL rc=26` |

The capsule detects edits to its own constants. It cannot detect wrong physics, and its printed values are fixed text that do not depend on the checked values.

### 3.4 Compilation (`data/compile_*.tsv`)

- **x86_64 `omc` `bb1f6ccb`:** builds 370 of 430. Of the 60 failures, 59 are `error 12` (register-pool overflow, already recorded in `RECEIPT.md:82`), including 18 `su3_balaban_*` and GB10 engines. The 60th is `error 3`.
- **aarch64 `omc` `3086ed3`:** builds **59 of those 60**. The remaining file, `su3_uv_floor_emit_ng_ir.om`, is a fragment meant to be concatenated with omega-mv `ir.om`.
- **Consequence:** the published x86_64 compiler is behind the aarch64 one. The engine results cannot be reproduced on x86_64 with the published toolchain.

### 3.5 Capsule execution (`data/capsule_run_x86_64.tsv`)

- 78 of 83 exit 0.
- 5 `*_sm121_1pflop` programs fail with `cannot open /tmp/omega_vfio_kern.shm`. They need GB10 VFIO and are NOT_RUN.

### 3.6 Physics checks on the real engine (`runs/`)

Run: `su3_glueball_corr 8 <β×1000> 100 100 1 1 0 <seed>` (binary sha256 `6dfede60…6896`). Each run took about 5.6 minutes on one core.

| β | Measured spatial plaquette | Literature, Wilson SU(3)\* | Δ |
|---|---|---|---|
| 5.7 | 0.548115 | ≈ 0.5492 | −0.20% |
| 6.0 | 0.594347 | ≈ 0.5937 | +0.11% |
| 6.2 | 0.613953 | ≈ 0.6136 | +0.06% |

\*The literature values are quoted from memory and were not re-fetched in this session. The repo's own L = 16 receipt `receipts/su3_balaban_12op_L16_spark.txt` gives P3 = 0.549193 at β = 5.70, which agrees with them.

The plaquette moves with β to the expected values. This is a genuine falsifiable check, unlike §3.3.

Two caveats:
- The engine prints `status=PASS` even when every 0⁺⁺ channel is `NOISE` (`runs/tiny.txt`), so its PASS means "the run completed".
- The 0⁺⁺ effective masses from these short runs are short-distance upper bounds with large errors. They are not mass measurements.

## 4. Provenance of capsule numbers (`reviews/capsule_provenance_review.md`)

- **No raw run recorded.** For all 7 target capsules and all 36 with literal-only stages, the repo contains no engine log, seed, nTherm/nMeas/nSep, engine-binary hash or output hash. Grade: **NONE**.
- **Engine output never appears outside the engines.** The engines' output markers (`GLUEBALL_SUMMARY`, `META mode=rg16`, `SU3_GLUEBALL_CORR_DONE`) appear nowhere in the repo outside their own source. Re-checked.
- **Numbers are typed in three places that agree with each other:** the capsule integers, the `src/*_fit.om` "analyzers" (which print hardcoded tables), and the paper text. The receipts' 3-node bit-exact stdout hashes certify that these programs reproduce typed-in numbers, not measurements.
- **Internal inconsistency:** the glueball capsule seals 6,600 configurations (`src/omsci_su3_glueball_mass_canyon.om:388`), but the fit's note says 6,400 (`src/su3_glueball_mass_fit.om:119`). Re-checked.
- **Physics red flags (reviewer, from comparison with literature; not re-checked here):**
  - glueball boxes of about 0.68–0.93 fm, presented as continuum results;
  - four different a²σ values at β = 6.0, versus about 0.047 in the literature;
  - "spatial string tension" taken from short-distance Creutz ratios;
  - monotonicity claimed on points about 0.2σ apart;
  - significances incompatible with the stated statistics.

## 5. Lean proofs (`reviews/lean_proofs_review.md`)

### Hygiene

- 0 `sorry`, 0 `admit` tactics, 0 `axiom`, 0 `native_decide` across all 938 `proofs/**/*.lean` files.

### What the core-Lean files prove

- 137 files import only core Lean. Of their 4,359 theorems, 2,992 are closed statements about literals.
- Example, re-checked: `proofs/YangMillsSu3MassGapLaw.lean:414`, `su3_glueball_mass_gap_positive : 0 < 4 * su3StringTensionScaled30 75 5 ∧ …`, proved by `decide`.
  - Rebuilt here: passes in 0.9 s and depends on no axioms (`runs/lean_YangMillsSu3MassGapLaw_v4.36.0.txt`).

### The continuum bridge (Module #55)

`proofs/yang_su3_mathlib/SU3ContinuumOSMassGapBridge.lean:314`, `continuum_opNorm_scaling_implies_relativistic_mass_gap`, takes as **hypotheses**:
- a Wightman theory `T` satisfying W0–W2;
- convergence of lattice transfer correlators to `T`'s Euclidean correlators;
- survival of the gap in physical units (`hScale`).

Re-checked. It is a conditional lemma whose hypotheses are the open problem itself.

### Genuine Mathlib mathematics

- SU(3) as a Mathlib subgroup, simplicity of su(3), Haar measure, the finite-torus Wilson action and the transfer operator.
- The strongest gap results are strong-coupling gaps for β ≤ 0.451 and 0.467 (`SU3OperatorGapBridge.lean:496`, `:509`). That regime has been known since the 1970s and is far from the continuum limit.

### Buildability

- All 55 subdirectory files import 9 modules that are absent from the repo and its available history, including `OpenAiYmBridge`, which defines `WightmanTheory` and `HasRelativisticMassGap`. Re-checked.
- **Status: NOT_BUILDABLE from this repo.**

### Build results (`data/lean_build_results.tsv`)

- Core-Lean files: 135 of 137 pass. 1 was killed for lack of memory and 1 timed out; both are inconclusive.
- Mathlib-only files: 6 of 7 pass. `SU3StarCell56D.lean` fails with heartbeat timeouts at lines 862 and 924.

## 6. Recommendations (PROPOSED, not implemented)

1. **Make capsules consume engine output.** Each capsule stage should read the engine's raw output plus its command line, seed, and binary/output hashes, and recompute the number it seals. Printed values must come from computed values, never from fixed `text` strings. Add mutation negative controls like §3.3 to every capsule's gate.
2. **Commit raw logs.** For every published number, add the engine log, the exact command, the `omc` hash and the binary hash to `receipts/`.
3. **Unify the compilers.** Publish x86_64 and aarch64 `omc` from the same omega-mv commit, and pin their hashes inside the repo, not only on the download server.
4. **Restore the missing Lean modules** (`OpenAiYmBridge` and the 8 others), add a lakefile and toolchain for `proofs/su3_*` and `yang_su3_mathlib`, and run them in CI. Reconcile the 4.32.0 / 4.36.0 discrepancy.
5. **Rename by content.** Arithmetic-on-literals theorems should not carry names like `*_mass_gap_positive`. Label each Lean result as "finite lattice", "strong coupling" or "conditional on H₁…Hₙ".
6. **Re-measure glueball and string-tension claims** with boxes of at least 1.5 fm, enough statistics, and published error analysis before treating them as physics results.
7. **Separate run status from measurement status.** Engine `status=PASS` should mean "completed". Report whether a mass was actually extracted as a separate field.

## 7. Corrections to reviewer reports (found during re-checking)

- The provenance reviewer wrote that `2.949(298)` "appears in no file". It does appear, as a quoted claim, in `paper/su3_glueball_mass_canyon.tex`, `README.md`, `RECEIPT.md` and others. It appears in no raw engine output, which is the accurate statement.
- My first classifier counted the 4-byte stdin command word (`CAPS`) as external input. This was fixed before the published inventory was generated.

## 8. Not run

- **GB10 / `sm_121` / VFIO programs:** NOT_RUN (no GPU here).
- **aarch64 engine binaries:** compiled under qemu but not executed.
- **Lean files depending on the missing modules:** NOT_BUILDABLE.
- **Full re-measurement of glueball masses and string tension:** NOT_RUN (needs Spark-scale compute).
