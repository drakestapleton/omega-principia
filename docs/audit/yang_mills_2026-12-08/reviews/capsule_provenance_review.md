# Data-Provenance Audit: SU(3) Yang–Mills Capsule Witnesses

- Repo: `drakestapleton/omega-principia`, branch `claude/awesome-rubin-bsyoth`, HEAD `491df164ab4a2274e609d1b75028549e35b43b48` (read-only audit; nothing in the repo was edited, committed or pushed).
- Question: is each hardcoded number in the capsule physics stages traceable to a recorded engine run, and how strong is that provenance?
- Grades: **STRONG** = raw log, command line and hashes all in the repo, and the numbers match. **PARTIAL** = some log or claim exists, but the command or hash is missing, or the numbers don't match. **NONE** = no recorded run found. **N/A-MC** = the capsule makes no Monte Carlo claim of its own; it does exact or analytic arithmetic.

## 1. Summary

| Capsule | Grade | What exists | What is missing | Key evidence |
|---|---|---|---|---|
| `src/omsci_su3_glueball_mass_canyon.om` | **NONE** | An engine (`src/su3_glueball_mass_canyon.om`). A "fit" analyzer (`src/su3_glueball_mass_fit.om`) that hardcodes the same effective masses as f64 literals. A summary receipt `.md`. | Raw engine output, command lines (L, beta, nTherm, nMeas, nSep, seed), output hashes, engine-binary hash, run hardware/time. The quoted errors (298), (553) and "plateau 0.7935" appear in no artifact. | `src/su3_glueball_mass_fit.om:106-163,166-200`; capsule `:306-388`; commit `4e3326e` (engine, fit, capsule and paper added together, no logs) |
| `src/omsci_su3_polyakov_deconfinement.om` | **NONE** | An engine (`src/su3_polyakov_deconfinement.om`) with scan/merge modes and a dump-file option. A fit (`src/su3_polyakov_scaling_fit.om`) that hardcodes chi_L, B_L and C_3. | The "53 raw ensembles / 9 FS merges / 66,600 configs": no dumps, logs, command lines, seeds or hashes. beta_c values come with no reweighting output. | fit `:270-341`; capsule `run_stage1/2`; receipt `receipts/omega_inspector_su3_polyakov_deconfinement_canyon_checks.md` §4; commit `50c11f2` (no logs) |
| `src/omsci_su3_vortex_string_tension.om` | **NONE** | A fitter (`src/su3_vortex_sigma_fit.om`) that hardcodes the F_vortex(A) ± err data. The engine `src/su3_thooft_z3_vortex.om` comes from Paper #389. | No Snake-BAR logs, commands, seeds, nSub/nLocal values or hashes. One data point is the round placeholder-like `9.821000 ± 0.920000`. | fit `:426-544` (`:489,494`); capsule `check_b620_mono`, `check_stack_and_scaling`; commit `83ad030` (no engine or logs) |
| `src/omsci_su3_balaban_2step_rg16.om` | **NONE** | An engine (`src/su3_balaban_2step_rg16.om`). A fit (`src/su3_balaban_2step_rg16_fit.om`) with a hardcoded 6×10 integer table. | Logs, commands and seeds for the "144 configs × 4 schemes". Stage-2 pairs 6483/6276 and 10708/10494 appear in **no other artifact** (not even the fit or the receipt). | fit `:119-144`, `:32-34`; capsule `run_stage1/2` |
| `src/omsci_su3_balaban_3step_rec15_unified_capstone.om` | **NONE** | An engine (`src/su3_balaban_3step_rec15_unified_capstone.om`). A "fit" that does no fitting at all: every check compares two literals. | Logs, commands and seeds for the "7 ensembles / 168 configs". The headline "21/21 steps" is the typed constant `put eng_res 3 21`. | fit `chk_21of21_rec15`, `chk_inventory`; capsule `run_stage1/2` |
| `src/omsci_yang_mills_su3_glueball_l2_fp.om` | **N/A-MC** (inputs untraced) | A real computation: live closed-surface DFS (stage 0) and an A_2 walk plus Möbius solver (stage 1). | The stage-1 H-series coefficients and the stage-2 rate constants (e.g. 438360000, 893240000, 634347173) are hardcoded with no derivation file. Paper says "no statistical Monte Carlo". | capsule `:596-643`, `:799-833`, `:931-1059`; `paper/yang_mills_su3_glueball_l2_fp.tex:43` |
| `src/omsci_yang_mills_su3_string_tension_sharp_fp.om` | **N/A-MC** for its own stages; **NONE** for the MC cross-check in the title | Exact-series stages. The stage-2 string-tension "assembly" adds typed integer pieces and checks the sum. | The "matches live MC to 0.12σ" values (7.943±0.140, 6.330±0.032, 4.378±0.221) come from Paper #352. Its capsule hardcodes them (`src/omsci_yang_mills_su3_sub50_canyon.om:750-762`), and no `su3_glueball_corr.om` output exists anywhere in the repo. | capsule `run_stage2_string_tension_u9_and_pade`; `paper/yang_mills_su3_string_tension_sharp_fp.tex:6,40,76-79` |
| **Systematic sweep: 36 tautological capsules + 5 above** (§4) | **NONE for all 41** | — | No raw data file co-locates their distinctive (≥5-significant-digit) literals. Positive controls are detected (8–24 co-located literals). | §4 table |

**Bottom line.** None of the audited SU(3) capsules has a recorded engine run in the repo. Each paper's numbers live in three hand-maintained places: the capsule integer literals, the `*_fit.om` f64/int literals, and the `.tex`/receipt prose. These agree with each other (§3), but none is derived from a log. The repo's receipts hash the source files, the capsule and the fit analyzer's stdout. Since the fit only re-prints its own literals, those hashes attest to the typed numbers, not to any measurement. No receipt or paper gives an RNG seed, nTherm, nMeas or nSep (grep of all five `.tex` files: the only "seed" hits are the language name "Pure Seeded Omega").

## 2. Per-capsule details

### 2.1 `omsci_su3_glueball_mass_canyon.om` (Paper #418, Zenodo 24889636): NONE

**Literals in the physics stages** (capsule lines; the claims are from the `note`/`text` lines):

| Line | Literal check | Claimed meaning | Fit-file source (`su3_glueball_mass_fit.om`) |
|---|---|---|---|
| 308 | `le 13902 13669` | m_eff(0,1) > m_eff(1,2), 0++, β=5.50 L=8 | `gGM0_01[0]=1.390198`, `gGM0_12[0]=1.366869` (:120-121) |
| 311 | `le 10158 9377` | same, β=5.70 | :124-125 |
| 314 | `le 9424 7097` | same, β=5.85 L=10 | :132-133 |
| 317 | `le 9887 7078` | same, β=6.00 | :136-137 |
| 320 | `le 11888 7078` | m_2++ > m_0++, β=6.00 | `gGM2_12[4]=1.188833` (:139) |
| 324 | `ge 2221 2400` | m0++(1,2)/√σ₃ = 2.221 at β=5.70 ("dip") | 0.937707/√0.1782 = 2.2213 |
| 327 | `(2949−2221)·1000 ≤ 327·2221` | "+32.7% rebound" to 2.949 at β=6.00 | 0.707818/√0.0576 = 2.9492 → +32.78% |
| 330 | `le 4953 4900` | m2++/√σ = 4.953 | 1.188833/0.24 = 4.9535 |
| 334 | `ge 142 200` | "femto squeeze" L/√(8t₀)=1.42 at β=6.20 | 10/√(8·6.2) = 1.420 (t₀/a² typed as 6.200000, :163) |
| 337, 340 | `le 8088 7078`, `le 1680 1364` | 0++ inversion; m2/m0 ratio drop | :140-143 |
| 356 | `288448 ≤ 18·15187` | Polyakov jump 19.0× | `gSLabs` 0.015187 → 0.288448 (:176,179) |
| 360, 363 | `86505 ≤ 102·841`; `86505·1000 ≤ 2952·29300` | "103σ", "2.952× zero-T" | `gSChi3[3]=0.086505 ± 0.000841` (:187), σ₃(6.2)=0.0293 |
| 367-376 | 20444<21801<22124<22157, 22157·1000 vs 984·22500 | 9/4 Casimir 98.5% | χ8/χ3 = 0.681244/0.333220 … 0.191672/0.086505 |
| 380-383 | 1397>1285>1176 | √σ_s/T running | 4·√χ3 |
| 343-346, 386-388 | `put eng_res … 2221, 2949, 4953, 142, 86505, 22157, 6600` | sealed "engine results" | typed constants |

**Provenance search.**
- **Engine:** `src/su3_glueball_mass_canyon.om` (SHA-256 `6593cf88…`, matches the receipt). Its usage line says `glueball <L> <beta_m> <nTh> <nM> <nSep> <seed>` (`:9,73`). It would print `META mode=glueball …`, `GEVP ch=A1++ …`, `GLUEBALL_SUMMARY …`, `SPATIAL_CREUTZ R= …` (`:82-121`). **None of these strings occurs in any file in the repo except the engine source** (`grep -rl 'GLUEBALL_SUMMARY|META mode=glueball|META mode=spatial-sigma|SPATIAL_CREUTZ R='`).
- **Fit analyzer:** `src/su3_glueball_mass_fit.om:106-200` hardcodes every input: 24 effective masses and 32 finite-T values. It computes only ratios. Its receipt stdout hash `371b5ace…` (`receipts/omega_inspector_su3_glueball_mass_canyon_checks.md:22`) hashes a program that re-prints these literals.
- **σ₃, r₀ and t₀ normalisations** are typed in from other papers (#401, #407; fit `:144-163`), not measured on the same ensembles.
- **Git:** `git log --all -S'1.390198'` and `-S'0.015187'` both give only `4e3326e` (main) and `80fab30` (squashed root of HEAD). Commit `4e3326e` adds the engine, fit, capsule, Lean file, paper and receipt in one go, with no log or data file (`git show --stat 4e3326e`). No deleted SU(3) data files exist anywhere in history.
- **Receipts:** `receipts/omega_inspector_su3_glueball_mass_canyon_checks.md` §4 restates the numbers. It gives no command, seed, sweep count or output hash. `RECEIPT.md:1310` says the Zenodo record contains a `REPRODUCE.md`, but no such file exists in the repo for this paper. `scripts/REPRODUCE_TEMPLATE.md` covers only capsule/Lean replay; it has no tier for MC raw data.
- **Hardware:** the only claim is "10 live DGX Spark Grace ensembles" in prose. There are no run timestamps or wall-times.

**Consistency.**
- Capsule ⇄ fit ⇄ tex ⇄ receipt agree numerically (every ratio above recomputes to the printed digits). All the σ counts check out: 0.333220/0.004889=68.2, 0.122033/0.001453=84.0, 0.103169/0.001346=76.6, 0.086505/0.000841=102.9.
- **Config-count mismatch:** the capsule seals `cfgs=6600` (`:37`, `:388`) and the tex/receipt say "6,600 zero-T configurations". But the fit's own note says "ALL SIX … zero-T Glueball GEVP ensembles COMPLETE (6,400 total cfgs w/ finite-T)" (`su3_glueball_mass_fit.om:119`).
- **Untraceable values:** the uncertainties 2.949**(298)** and 4.953**(553)**, and "plateauing at 0.7935 at Δt=2" (`paper/su3_glueball_mass_canyon.tex:13,50`), appear in no fit, capsule or log. The fit file holds no glueball errors at all.
- "2.221 matching Paper #412's 16⁴ β=5.54 2.218(87)" compares different couplings (5.70 vs 5.54) and volumes. That is not a like-for-like match.
- Coverage gap: the receipt says "All 6 zero-T runs satisfy m_eff(0,1)>m_eff(1,2) and m_2++>m_0++". The capsule checks 4 of 6 for 0++ and m₂>m₀ only at β=6.00.

**Physics red flags.**
1. **Femto-universe boxes.** At 10⁴, β=6.00 the box is about 0.93 fm (a≈0.093 fm); at β=6.20 it is about 0.68 fm (L/√(8t₀)=1.42, L/r₀=1.355). Glueball masses are strongly volume-distorted below about 1.5 fm (torelon/toron states). Yet β=6.00, with L/√(8t₀)=1.99 (also <1 fm), is presented as the "continuum rebound" where ratios "lock onto universal continuum ratios". m₂/m₀=1.680 is well above the continuum value of about 1.4–1.5.
2. Masses come from Δt=1→2 cosh effective masses at a≈0.07–0.25 fm, far from a plateau, with no plateau fit.
3. Normalising by σ₃ from a different paper and ensemble makes m/√σ partly a cross-paper artefact. The programme's own a²σ(β=6.0) values disagree: see §5.1.
4. **"Deconfined spatial string tension".** The engine's Creutz ratios use loops with R≤5, T≤3 on a 10³ spatial volume (`su3_glueball_mass_canyon.om:16 MAX_RT=5`, `:2048-2060`). At β=6.2 that is ≤0.2–0.35 fm, where the Coulomb term dominates. The "2.95× zero-T surge" and the near-exact 9/4 adjoint/fundamental ratio (the one-gluon-exchange Casimir factor) are what short-distance perturbative physics gives. They are not evidence of an "unbroken" magnetic string.
5. The 6,600 configs are spread over 6 ensembles (about 1,100 each). The jackknife uses 20 blocks. No autocorrelation analysis is reported.

### 2.2 `omsci_su3_polyakov_deconfinement.om` (Paper #400, Zenodo 24884758): NONE

Note: `stages.json` did not flag this capsule as tautological, because the literals are first assigned to variables (`bc4 = ulong 5694950`). Every comparison is still literal-vs-literal.

**Literals in the physics stages:**
- **Stage 1:** β_c(N_t=2,3,4,6) = 5098400, 5537375, 5694950, 5898560 (×10⁶). Agreement with Boyd et al.: 5692500 and 5894100. χ_L,max at N_t=4 on N_s=6/8/10: 722973 / 1245451 / 2458693. N_t=3: 3552508 / 6694348. N_t=2: 3534584 / 21629722. Claimed ratios: "Nt=4 χ(10)/χ(8)=1.9741 in (1.94,2.00)", "Nt=3 1.8844", "Nt=2 χ(10) > 6·χ(6)".
- **Stage 2:** B_L confined 223529, 323305, 273098, 282633; B_L deconfined 662497. C₃ pairs (999007,141908), (998136,46340), (989188,68818), (982637,97648). Parisi: bare=795507, Parisi=734595, target 666667 ("cuts deviation >47%"). T_c/√σ: 609938 (N_t=4), 618984 (N_t=6) vs 629000 (Boyd).

**Provenance search.**
- The engine `src/su3_polyakov_deconfinement.om` supports `scan <Nt> <Ns> <beta_m> <nTherm> <nMeas> <nSep> <seed> [dump_path]` and `merge` (`:8-9,60`). No dump file, list file or `META mode=` output exists in the repo.
- The fit `src/su3_polyakov_scaling_fit.om:270-341` hardcodes every value (with ± errors).
- The receipt (§4) claims "53 raw ensembles / 9 multi-histogram Ferrenberg–Swendsen merges (66,600 total reweighted configurations)" and `β_c(Nt=4)=5.694950 ± 0.000262`. That ±0.000262 is not in the fit or the capsule. None of the 53 ensembles is listed with its parameters.
- Git: `-S'5.694950'` gives only `50c11f2` and `80fab30`. `git show --stat 50c11f2` lists source, paper and receipt files only.

**Consistency.**
- The capsule, fit and receipt agree. The B_L-jump σ values recompute: (0.661593−0.323305)/0.01163 = 29.1σ; (0.647082−0.273098)/0.04270 = 8.76σ. These match "8.8..29.1σ".
- T_c/√σ: `1/(4·√0.168)=0.6099` and `1/(6·√0.0725)=0.6190`. The σ inputs are not measured here. The fit notes (`:351-352`) say a²σ(5.695) ≈ 0.168 ("Cornell ~") and a log-linear interpolation of 0.088 (β=5.85) and 0.052 (β=6.00). These disagree with the glueball fit's 0.0966 and 0.0576 at the same couplings (§5.1).

**Physics red flags.**
1. N_t=2 and N_t=3 transitions (β≈5.10, 5.54) lie in the strong-coupling/bulk-crossover region. They are lattice-artifact dominated, not finite-T QCD physics.
2. The spatial volumes are tiny: N_s/N_t = 1.5–2.5, and N_t=6 is on 12³ only. A "first-order N_s³ divergence" claimed from N_s ∈ {6,8,10} is not a credible finite-size-scaling study.
3. N_t=2: χ(10)/χ(6) = 6.12. Pure first-order volume scaling predicts (10/6)³ = 4.63. Super-volume growth points to sampling or tunnelling problems, not a cleaner signal.
4. About 1,250 configs per ensemble (66,600/53) at a first-order transition with N_s=10 means very few tunnelling events. β_c quoted to ±0.000262 (6 digits) is implausibly precise for that.

### 2.3 `omsci_su3_vortex_string_tension.om` (Paper #395, Zenodo 24883683): NONE

**Literals.**
- **Stage 1** equal-perimeter z-tests: `check_z2_gt 3398027 250493 246747 93` (β=5.85), `3652987 263012 257225 98` (6.00), `4955217 282244 276561 157` (6.20). Combined 93+98+157 = 348 > 18² ("18.69σ"). Also `7969370 254773 253907 484`, and short-circle `857893 > 428362`.
- **Stage 2** `check_b620_mono`: 7305223 > 2730517 > 1741005 > 563438 > 493719 > 438864, plus the 4×4→12×12 drop. `check_stack_and_scaling`: 2624544, 6348532, 9821000 ("2.41<r6<2.42, 3.74<r8<3.75"); 1294399/2526391; σ ratio 57006/86293 vs 2-loop 637064.

**Provenance search.** All of these come from `src/su3_vortex_sigma_fit.om:426-544`, which hardcodes them as f64. The fitter's equal-perimeter dF = F(3×9) − F(6×6) reproduces the capsule's integers: 3.375664 − (−0.022363) = 3.398027, and similarly for 3.652987 and 4.955217. The engine `src/su3_thooft_z3_vortex.om` (modes `snake`, `betaint`, `direct`; `:52`) has no output anywhere in the repo. Commit `83ad030` adds no engine and no logs. `7.305223` and `3.375664` occur only in the fitter and the Lean file.

**Consistency / red flags.**
1. The 8×8 transverse-stack point is `9.821000 ± 0.920000` (`su3_vortex_sigma_fit.om:489,494`). It is round to the thousandth and has a round error, unlike every other 6-significant-digit datum. It looks hand-entered. "Linear extensivity" is claimed from ratios 2.42 and 3.74 against area ratios 2.25 and 4.00. The 5×5 ratio is 1.95 against 2.25, which is 13% off; the capsule simply brackets it (1.95, 1.96).
2. "7/7 strictly monotone collapse" at β=6.20 uses F values 0.563, 0.494, 0.439 with errors about 0.26–0.30. The steps are 0.2σ, so monotonicity carries no statistical content. Several "area-law" points are consistent with zero: 0.061±0.254, 0.107±0.306, −0.506±0.300, −0.008±0.297.
3. σ_vortex(β=6.00) = 0.086293 a⁻². The same programme uses a²σ(6.00) = 0.0576 (glueball fit), 0.0513 (Balaban 2-step) and 0.052 (Polyakov fit). The literature value is ≈0.047. The receipt nonetheless reports a "2-loop scaling match".
4. The paper reports n_sub=2 Snake-BAR on lattices up to 12² × 4². No sweep counts, seeds or autocorrelation information are given.

### 2.4 `omsci_su3_balaban_2step_rg16.om` (Wave 23): NONE

**Literals.** Stage 1: `8307 > 2·4130` (χ₂ bal8 doubles, "2.01×"), `789<1000`, `931<1000` (Coulomb ratios at β=20, 8), `7779 > 7000`. Sealed `eng_res` 8307, 7779, **7659**, 789. Stage 2: `6127>3149` (r₈ fraction at β=6.2), `6483>6276`, `10708>10494`, `13196>12781`. Sealed 6127, 6276, 10027008.

**Provenance search.**
- The fit `src/su3_balaban_2step_rg16_fit.om:119-144` is a hardcoded 6×(5+4+2) integer table. 7659 appears only in a text string (`:32`).
- **6483, 6276, 10708 and 10494 appear in no file except the capsule and its Lean twin** (`proofs/SU3BalabanTwoStepRG16Law.lean`). They are not in the fit, the receipt or the tex. 13196/12781 appear only as prose in the receipt ("12.78 → 13.20").
- The engine `src/su3_balaban_2step_rg16.om` would print `META mode=rg16 L0=16 L1=8 L2=4 beta=…` (`:60`). No such output exists.
- "10,027,008 blocked edges, 100% σ_min>0" (`:37`): 10027008 = 144 × 4 × (8⁴·4 + 4⁴·4). That is an edge count computed from the parameters, not a measurement of σ_min.

**Consistency / red flags.**
- The receipt quotes 0.8307**(949)**. That error is not in any artifact. With it, the "2.01×" ratio is 2.01 ± 0.23.
- "16σa₀² = 16×0.0513 = 0.821" uses a²σ(6.0) = 0.0513, a fourth programme-internal value (§5.1).
- 144 configs / 6 couplings = **24 configs per β** on 16⁴. Thermalization and nSep are undisclosed.

### 2.5 `omsci_su3_balaban_3step_rec15_unified_capstone.om` (Wave 29): NONE

**Literals.** Stage 1: 12 pairwise `le` checks on β_k sequences (e.g. 5750>5207, 4091>1356, 20002>18823, 18125>16355). Stage 2: 9902>9500, 3141>2952>2733, 166587 > 50·3325 ("50× safer Cardano"), |26204−26196|·1000 < 26196 ("0.03% Creutz"). Sealed `eng_res 3 = 21` ("21/21 positive flows"), `eng_res 8 = 12` ("12 milestones").

**Provenance search.**
- The "analyzer" `src/su3_balaban_3step_rec15_unified_capstone_fit.om` contains **no data processing**. `chk_21of21_rec15` is 21 literal-vs-literal comparisons. `chk_inventory` checks `9+2+1==12`, `8+2+1==11` and `7·3==21`. The geometry check `7·24·5·(16384+1024+64) == 14676480` is arithmetic on run parameters.
- `5.207`, `4.091`, `18.823`, `18.125` and `16.6587` appear nowhere in the repo except as integers in these two files.
- The nearest real log is `experiments/ym_1pflop_canyon_gpu/logs/fft_v2/fft_b6000_r1.txt:2,18,33,48` (a GPU bundle, `hypHK_rec15`, β₀=6.00, **nConf=1**). It gives bSD 5.646 → 5.414 → 3.490 against the capsule's 5.658 → 5.325 → 4.130 for β₀=6.00. It is a different engine and run, so it is **not** the source, and it does not reproduce the claimed values.

**Consistency / red flags.** 168 configs / 7 ensembles = 24 per ensemble. "21/21" is asserted by literal. "100% Cardano non-singularity across 14,676,480 edges" is a parameter product, not a recorded count.

### 2.6 `omsci_yang_mills_su3_glueball_l2_fp.om` (Paper #349): N/A-MC; inputs untraced

- Stage 0 does real work: a 4D closed-surface DFS (`enum_surface_a`) produces hit counts 1/44/50 and 2799/5 (`:596-643`). Stage 1 runs a live A_2 walk plus a 64-bit Möbius/log solver (`:873-905`). These are deterministic exact computations, not MC.
- **Hardcoded inputs with no derivation artifact:**
  - the H₀₊₊/H₂₊₊/H₁₊₋ coefficient tables (`:799-833`, e.g. 132021, 102195, 1329, 609, 521127);
  - the stage-2 rate constants (`438360000`, `893240000`, `893500000`, `685161029`, `316025642`, `634347173`, `854570000`, `:931-1059`);
  - the 5-op box parameters (`24840000`, `29570000`, `50010`, `30010`).
  The tracer finds none of them in any data file.
- The paper itself states "no statistical Monte Carlo" (`paper/yang_mills_su3_glueball_l2_fp.tex:43`), so the MC-provenance grade is not applicable. The analytic inputs have **NONE** provenance.

### 2.7 `omsci_yang_mills_su3_string_tension_sharp_fp.om`: N/A-MC (own stages) / NONE (cited MC)

- Stage 2 "live exact integer 9-family assembly" types each family's contribution as an integer literal (e.g. `add … long 150 long 132 long 48 …`), then checks the typed sum against the expected −1131 and −1955. That is tautological with respect to the enumeration it claims. The Padé coefficients (`65020`, `845837`, …) are also typed in. The m₀²/σ descent uses series values (11094, 7926, 6288, 4272), not MC.
- **The MC claim in the title** ("Matching Live Monte Carlo to 0.12σ") rests on 7.943±0.140, 6.330±0.032 and 4.378±0.221 (`tex:76-79`). These come from Paper #352, whose capsule hardcodes `7.942628 ± 0.139721`, `6.330037 ± 0.032133` and `4.377731 ± 0.220680` (`src/omsci_yang_mills_su3_sub50_canyon.om:750-762`). The engine `src/su3_glueball_corr.om` would print `META L= … nMeas=…` and `PT_PLAQ` rows (`:52-64`). No such output exists in the repo.
- **Signal-to-noise red flag (Paper #352 data cited here).** a m₀₊₊ = 7.94 at β=2.0 on 8⁴ with **1,200 measurements** (`paper/yang_mills_su3_sub50_canyon.tex:74`), and "7.20σ" significance. At t=1 the normalised zero-momentum correlator is e^{−7.94} ≈ 3.6×10⁻⁴. Its statistical noise is about 1/√(N_meas·N_t) ≈ 1/√9600 ≈ 0.010, so S/N ≈ 0.035. Reaching 7.2σ (and δm = 0.14) needs about (7.2·e^{7.94})² ≈ 4×10⁸ effective samples, roughly 4×10⁴ times more than claimed. This needs the raw correlator output before it can be believed.

## 3. Cross-artifact consistency (what does agree)

- Receipt SHA-256 values for sources, capsule and tex match the files at HEAD. Checked: `su3_glueball_mass_canyon.om` `6593cf88…`, `su3_glueball_mass_fit.om` `99d0ca99…`, capsule `20b48d15…`, `.omp` `f9c8d14b…`, `su3_balaban_2step_rg16*.om` (`fc6a4678…`, `5dabb18f…`, `cb8c7c47…`), 3-step (`0c0790fd…`, `b628512c…`, `32f1fa1f…`), `su3_vortex_sigma_fit.om` `f950179a…`.
- The 40 relevant `SHA256SUMS.txt` lines for these papers' `paper/*` artifacts all verify (`sha256sum -c`: 40/40 OK). `SHA256SUMS.txt` covers outputs (tex/pdf/omp/json/cff) only: no engine logs and no engine binaries.
- Capsule ⇄ fit ⇄ tex ⇄ receipt numbers agree wherever they overlap (recomputed above). **The integrity chain is sound. It certifies typed-in numbers, not measurements.**

## 4. Systematic sweep (all `tautological_stages` capsules + targets)

**Method.**
- Extract every integer literal (≥3 significant digits) from the non-infrastructure functions of each capsule.
- Render each as N/10^k for k=0..6, matching truncations and roundings of longer decimals in logs.
- Look up those renderings in a token index of every data file (`.txt .log .tsv .csv .out .json`) under `receipts/**` and the YM-related `experiments/` dirs (`ym_*`, `yang_mills_*`, `physics_1pflop_gauge*`, `frontier_8h*`, `holon*`): 337 files. `.md` receipts and non-capsule `src/*.om` are indexed separately.
- A real source log should **co-locate many distinctive (≥5-significant-digit) literals in one file**.

**Positive controls** (capsules known to have logs) are detected clearly:
- `omsci_su3_canyon_wave4_sub20_ir1096`: 24 co-located literals;
- `omsci_su3_gb10_sustained_1pflop_canyon_w1`: 11;
- `omsci_su3_gb10_wave2_509pflops_fft_atlas`: 8.

Every audited capsule scores ≤2 (≤5 of 158 for `mm_osrp_gap_m3`), which is noise level.

Columns: n = distinct literals; n5 = literals with ≥5 significant digits; n5_hit = n5 literals with any raw-file hit; top5 = largest number of n5 literals found in a single raw file. `NONE*` = too few ≥5-digit literals for the automated test to discriminate, but the manual/greps found no log either.

| Capsule | n | n5 | n5_hit | top5 | best file | Grade |
|---|---|---|---|---|---|---|
| `omsci_su3_balaban_2op_symanzik_mayer_rg16` | 26 | 18 | 2 | 1 | experiments/frontier_8h_quantum/receipts/w1_gb10_cert_verbatim.txt | NONE |
| `omsci_su3_balaban_2step_hyp_rg16` | 26 | 2 | 0 | 0 | - | NONE* |
| `omsci_su3_balaban_2step_percolation_rec_kb` | 40 | 15 | 4 | 1 | experiments/frontier_8h_quantum/receipts/w1_gb10_cert_verbatim.txt | NONE |
| `omsci_su3_balaban_2step_rg16` | 27 | 6 | 4 | 1 | experiments/ym_1pflop_canyon_gpu/BOARD_wave1.txt | NONE |
| `omsci_su3_balaban_3op_lw_mayer_rg16` | 35 | 24 | 7 | 2 | experiments/ym_1pflop_canyon_gpu/logs/fft_v2/fft_b10000_r1.txt | NONE |
| `omsci_su3_balaban_3step_rec15_unified_capstone` | 43 | 14 | 4 | 2 | receipts/gb10_paperj/gb10_v6_eq16_b6000_cold_600.txt | NONE |
| `omsci_su3_balaban_3step_scalekb_rg16` | 33 | 10 | 4 | 1 | experiments/frontier_8h_quantum/receipts/w1_gb10_cert_verbatim.txt | NONE |
| `omsci_su3_balaban_8path_k1_beta6` | 19 | 7 | 4 | 1 | experiments/ym_1pflop_canyon_gpu/logs/fft_v2/fft_b480000_r1.txt | NONE |
| `omsci_su3_balaban_fatlink_beta6` | 20 | 2 | 1 | 1 | receipts/bsd_deep_10min.txt | NONE* |
| `omsci_su3_balaban_fft_cov_quartic_rg16` | 43 | 23 | 1 | 1 | receipts/gb10_knabe/su3_knabe_exact_pw.txt | NONE |
| `omsci_su3_balaban_fft_quartic_cross_rg16` | 47 | 27 | 2 | 1 | experiments/ym_1pflop_canyon_gpu/logs/batch1/gpu16_b480000_r1_c0.txt | NONE |
| `omsci_su3_balaban_hyp_q4_beta6` | 23 | 4 | 1 | 1 | receipts/gevp16/agg_L16_ape_b5700.txt | NONE* |
| `omsci_su3_balaban_mayer_polymer_activity_rg16` | 35 | 27 | 2 | 2 | experiments/ym_1pflop_canyon_gpu/logs/batch1/gpu16_b93000_r1_c0.txt | NONE |
| `omsci_su3_balaban_nonlocal_cov_mayer_rg16` | 29 | 15 | 1 | 1 | experiments/ym_1pflop_canyon_gpu/logs/gb10_nvfp4_hmma.txt | NONE |
| `omsci_su3_balaban_polymer_percolation` | 24 | 9 | 4 | 2 | experiments/ym_1pflop_canyon_gpu/logs/batch1/gpu16_b480000_r1_c0.txt | NONE |
| `omsci_su3_beta1_cluster_breakthrough_06990` | 60 | 19 | 2 | 1 | receipts/su3_phase2_gevp24_b620_120cfg.txt | NONE |
| `omsci_su3_beta1_cluster_v2_08345` | 67 | 21 | 7 | 2 | experiments/ym_1pflop_canyon_gpu/logs/fft_v2/fft_b24000_r1.txt | NONE |
| `omsci_su3_beta1_cluster_v3_10070` | 81 | 28 | 5 | 2 | experiments/ym_1pflop_canyon_gpu/logs/fft_v2/fft_b48000_r1.txt | NONE |
| `omsci_su3_eos_trace_anomaly` | 26 | 0 | 0 | 0 | - | NONE* |
| `omsci_su3_fisher_zeros` | 52 | 27 | 1 | 1 | receipts/su3_phase2_gevp24_b620_120cfg.txt | NONE |
| `omsci_su3_flux_tube_string_widening` | 51 | 23 | 3 | 1 | experiments/ym_1pflop_canyon_gpu/logs/batch1/gpu16_b93000_r1_c2.txt | NONE |
| `omsci_su3_glueball_mass_canyon` | 38 | 13 | 7 | 2 | receipts/su3_balaban_12op_L32_spark.txt | NONE |
| `omsci_su3_instanton_bps_flow` | 34 | 14 | 0 | 0 | - | NONE |
| `omsci_su3_kstring_casimir_nality` | 37 | 19 | 4 | 1 | experiments/ym_1pflop_canyon_gpu/logs/fft_v2/fft_b1035_r1.txt | NONE |
| `omsci_su3_landau_ghost_taylor_coupling` | 21 | 4 | 1 | 1 | receipts/su3_wave2_gevp16_b585_400cfg.txt | NONE* |
| `omsci_su3_landau_gluon_positivity` | 57 | 42 | 3 | 2 | experiments/ym_1pflop_canyon_gpu/logs/fft_v2/fft_b480000_r1.txt | NONE |
| `omsci_su3_mcrg_step_scaling_flow` | 30 | 20 | 0 | 0 | - | NONE |
| `omsci_su3_middle_canyon_unified_synthesis` | 21 | 0 | 0 | 0 | - | NONE* |
| `omsci_su3_mm_osrp_gap_m3` | 484 | 158 | 40 | 5 | receipts/su3_balaban_12op_L16_spark.txt (5/158 = noise) | NONE |
| `omsci_su3_polyakov_debye_free_energy` | 21 | 1 | 0 | 0 | - | NONE* |
| `omsci_su3_static_potential_casimir` | 52 | 41 | 5 | 1 | receipts/su3_phase2_gevp24_b640_120cfg.txt | NONE |
| `omsci_su3_thermal_fisher_first_order` | 41 | 23 | 3 | 2 | receipts/su3_phase2_gevp24_b600_120cfg.txt | NONE |
| `omsci_su3_true_joint_kyfan_block_ds_0672` | 40 | 5 | 4 | 1 | receipts/abc_frey_szpiro_bsd_20core_run.txt | NONE |
| `omsci_yang_mills_su3_exact_floor_blocked_rp` | 27 | 11 | 1 | 1 | receipts/su3_balaban_12op_L32_spark.txt | NONE |
| `omsci_yang_mills_su3_sub30_canyon_nonrp_polyakov` | 37 | 21 | 1 | 1 | receipts/su3_phase2_gevp24_b600_120cfg.txt | NONE |
| `omsci_yang_mills_su3_sub35_canyon_spectrum` | 46 | 29 | 0 | 0 | - | NONE |
| `omsci_su3_polyakov_deconfinement` | 38 | 31 | 1 | 1 | experiments/ym_1pflop_canyon_gpu/logs/fft_v2/fft_b10000_r1.txt | NONE |
| `omsci_su3_vortex_string_tension` | 53 | 37 | 0 | 0 | - | NONE |
| `omsci_yang_mills_su3_glueball_l2_fp` | 58 | 22 | 0 | 0 | - | NONE (N/A-MC) |
| `omsci_yang_mills_su3_string_tension_sharp_fp` | 114 | 40 | 4 | 1 | experiments/ym_1pflop_canyon_gpu/logs/fft_v2/fft_b1035_r1.txt | NONE (N/A-MC) |
| `omsci_yang_mills_su3_sub50_canyon` | 35 | 18 | 0 | 0 | - | NONE |
| *control* `omsci_su3_gb10_sustained_1pflop_canyon_w1` | 32 | 21 | 14 | 11 | experiments/ym_1pflop_canyon_gpu/logs/gb10_sustained_wave1.txt | source log found |
| *control* `omsci_su3_canyon_wave4_sub20_ir1096` | 91 | 63 | 48 | 24 | experiments/ym_canyon_wave4/su3_uv_floor_wave4_joint_closure.txt | source log found |
| *control* `omsci_su3_gb10_wave2_509pflops_fft_atlas` | 33 | 21 | 13 | 8 | experiments/ym_1pflop_canyon_gpu/logs/gb10_sustained_wave2.txt | source log found |

For the 4-digit-only capsules (`NONE*`), the best-matching files are generic large logs (`receipts/su3_balaban_12op_L32_spark.txt`, `…L16_spark.txt`). The matched literals there are coincidental short values plus the capsule-infrastructure constants 672/1023/511. Example: eos_trace_anomaly matched `195, 489, 555, 672, 1023…`.

For contrast with the targets, the logs that do exist (`receipts/su3_wave2_gevp16_*`, `receipts/gevp16/agg_*`, `experiments/ym_1pflop_canyon_gpu/logs/*`, `experiments/ym_canyon_wave4/*`) are themselves aggregated `META_AGG` / summary outputs. They also have no command lines or seeds; `ym_canyon_wave4` and `ym_1pflop_canyon_gpu` do carry `SHA256SUMS.txt`. At best those would rate PARTIAL. They were not graded in depth here.

## 5. Physics red flags (cross-cutting)

1. **Inconsistent a²σ at β=6.00 within one programme:**
   - 0.0576 (glueball fit `su3_glueball_mass_fit.om:149`, "Paper #401");
   - 0.052 (Polyakov fit note `su3_polyakov_scaling_fit.om:352`);
   - 0.0513 (Balaban 2-step, receipt §5 "16×0.0513");
   - 0.086293 (vortex σ, `omsci_su3_vortex_string_tension.om` `eng_res 5`).
   
   The standard literature value is ≈0.047. At β=5.85 it is 0.0966 (glueball) vs 0.088 (Polyakov). Every dimensionless ratio built on these (m/√σ, T_c/√σ, the 2-loop scaling "match") inherits a 10–80% ambiguity.
2. **Femto-universe volumes are presented as continuum results** (glueball at 0.68–0.93 fm boxes, §2.1).
3. **Tiny volumes and low statistics:**
   - 24 configs per β (Balaban 2-step and 3-step);
   - about 1,100 per glueball ensemble on 8⁴/10⁴;
   - about 1,250 per Polyakov ensemble at a first-order transition with N_s ≤ 10, and N_t=6 on 12³.
4. **Implausible significance:** 7.2σ for a m₀₊₊ = 7.94 from 1,200 measurements (§2.7) needs about 4×10⁸.
5. **Monotonicity/"strict" claims on points within 0.2σ of each other** (vortex β=6.20 collapse). "Exact" or "100%" claims computed as parameter products (edge counts) rather than measured.
6. **Small-loop Creutz ratios** (R≤5, T≤3) are labelled "deconfined spatial string tension". The 2.95× surge and near-exact 9/4 Casimir ratio are what Coulomb-dominated short-distance physics gives.
7. **Hand-entry fingerprints:**
   - `9.821000 ± 0.920000` (vortex);
   - `t₀/a² = 6.200000` at β=6.20 and `r₀/a = 4.000000` at β=5.85 (glueball fit `:153-154,163`), versus the literature r₀/a(5.85) ≈ 4.07;
   - capsule `cfgs=6600` vs fit note "6,400".

## 6. Method and commands

- Read capsules, fits, engines, receipts and tex with `grep -n`/`awk '/^fn run_stage/,/^end/'`. Recomputed the ratios and σ by hand from the fit literals.
- Number search (all forms): `grep -rl --exclude-dir=.git -F '<n>' .` for 2.221, 2.949, 4.953, 0.7078, 0.8088, 13902, 13669, 86505, 122033, 103169, 22157, 0.2884, 0.0152, 15187, 5.694950, 1245451, 2458693, 609938, 795507, 734595, 21629722, 7.305223, 3.375664, 2.624544, 9.821000, 7659, 6483, 6276, 10708, 10494, 13196, 12781, 16.355, 5.207, 4.091, 166587, 7.943, 6.330, 4.378, etc.
- Engine output signatures: `grep -rl -E 'GLUEBALL_SUMMARY|META mode=glueball|META mode=spatial-sigma|SPATIAL_CREUTZ R=|META mode=rg16|mode=rg3_rec15_cap|META mode=(scan|merge|snake|betaint|direct)|PT_PLAQ'`. The only hits are the engine sources themselves (and `PT_PLAQ` in the sub50 capsule notes).
- Git:
  - `git log --all -S'1.390198'`, `-S'0.015187'`, `-S'7.305223'`, `-S'5.694950'`, `-S'18823'`;
  - `git show --stat 4e3326e 50c11f2 83ad030 80fab30`;
  - `git log --all --diff-filter=D --name-only | grep -i su3…` (no deleted data files);
  - `git log --all --format='%h %s' | grep -i -E 'raw log|logs|seed|reproduc'` (no hits);
  - `git log --all --name-only | grep -E '\.(txt|out|log|tsv|csv|dat|json)$' | grep -i su3…`.
  - **Caveat:** both `main` and HEAD are shallow (50 commits; HEAD's root `80fab30` is a squash containing all of these papers). Older history is unavailable, but the per-paper commits on `main` are inside the window and add no logs.
- Integrity: `sha256sum` of the sources/capsules against the receipt values (all match). `sha256sum -c` on the 40 relevant `SHA256SUMS.txt` lines (40/40 OK).
- Automated tracer (§4):
  - scripts `tools/trace_literals.py` (run with `ALLFN=1`) and `tools/summarize_trace.py`;
  - outputs `data/literal_trace_all.json.gz` and `data/literal_trace_summary.json`.
- Not checked: the Zenodo deposits' `REPRODUCE.md` files (no network fetch). Their template (`scripts/REPRODUCE_TEMPLATE.md`) covers capsule/Lean replay only, and its "hardware measurement" tier is explicitly not re-executed.
