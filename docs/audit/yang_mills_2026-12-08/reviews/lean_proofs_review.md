# Lean audit: SU(3) Yang–Mills / mass-gap files in omega-principia

- Repo: `drakestapleton/omega-principia`, branch `claude/awesome-rubin-bsyoth`, HEAD `491df164ab4a2274e609d1b75028549e35b43b48`. Read-only audit: nothing in the repo was edited, committed or pushed.
- Scope: 196 `.lean` files. 141 are top-level `proofs/*.lean` files whose names match `SU3|YangMills|Balaban|MassGap|Clay|Osterwalder|Glueball|Polyakov|Continuum`. 55 are in the YM subdirectories `proofs/su3_measure/`, `su3_adjoint_rp_boundary/`, `su3_large_field_peierls/`, `su3_sharp_5op_bridge/`, `su3_temporal_gauge_gap/`, `su3_widened_temporal_gap/` and `yang_su3_mathlib/`.
- Toolchain declared in the repo: `leanprover/lean4:v4.36.0` (`proofs/AndwNineCwcRecords/lean-toolchain`, `proofs/MatmulUniversalLB/lean-toolchain`). The only lakefile is `proofs/MatmulUniversalLB/lakefile.toml`, which pins Mathlib `rev = "v4.36.0"` (manifest rev `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`). **No lakefile, lean-toolchain or package covers any Yang–Mills file.** Paper #533 (`paper/su3_continuum_os_mass_gap_bridge.tex:50`) says the module was checked with "Lean 4.32.0 + Mathlib". That does not match the repo's v4.36.0 pin.

## 1. Summary

| Question | Answer |
|---|---|
| Is the Clay problem (existence of 4D quantum YM satisfying Wightman/OS axioms, with mass gap Δ>0) stated **and proved** anywhere? | **No.** Every theorem whose conclusion is `HasRelativisticMassGap` takes as a **hypothesis** a Wightman theory `T`, or a `Hierarchy` with `Reconstructed`, plus hypotheses that are the hard part: convergence of lattice correlators to `T`'s spectral Laplace transforms, survival of the physical scale, or `UniformSpectralDecay`. None constructs a continuum measure or a Wightman theory. |
| Is there an existence theorem for a YM measure / OS theory on R^4? | **No.** No file defines a continuum YM measure, Schwinger functions on R^4, or OS axioms on such functions. `WightmanTheory`, `HasRelativisticMassGap`, `Hierarchy`, `Reconstructed`, `UniformSpectralDecay` and others come from `OpenAiYmBridge`, a module **absent from the repo and from its git history**, so their definitions cannot be inspected. |
| `sorry` / `admit` / `axiom` | **0 / 0 / 0** in all 196 YM files. Repo-wide over 938 `proofs/**/*.lean` files there are 0 `sorry`, 0 `axiom` declarations and 0 `native_decide`. The 3 `admit` hits are all a variable named `admit` in `SubstrateIntelligenceEmpirical.lean:108-110`, not the tactic. `sorry` appears 677 times, but only in comments, e.g. "0 sorry". |
| Do the 137 core-Lean (no-import) YM files contain YM mathematics? | **No.** They use only `Nat`/`Int`/`Rat` (no ℝ, no measures, no Hilbert spaces, no SU(3) group). Of their 4,359 theorems, 2,992 have no binders (closed propositions about literals), and about 2,515 of those are closed by `decide`/`norm_num`/`rfl`/`omega`. The rest are elementary lemmas about user-defined toy formulas. Headline "mass gap", "string tension", "reflection positivity" and "OS" theorems there are arithmetic or list-sum lemmas (quotes in §3). |
| Is there genuine mathematics? | **Yes, but only on a finite lattice and conditional.** About 60 files (55 YM-subdirectory files plus the Mathlib-importing `SU3StarCell56D*.lean`) build real Mathlib objects: SU(3) as a subgroup of U(3), the Lie algebra su(3) with a simplicity proof, normalized Haar measure, the 4D Wilson action on an `L^3 × N` torus, the transfer operator on `L²(Haar^links)`, Knabe-type operator criteria, and abstract polymer-model cluster bounds. Strong-coupling lattice gap statements (β ≤ 0.451/0.467) are claimed unconditionally. The [0, 1.056] "Wave 1" bound and all continuum/Clay statements are conditional on assumed hypotheses. |
| Buildable from this repo? | **Partly.** All 55 YM-subdirectory files are **not buildable**: they transitively import `PublicWilson`, `PhaseFourBridge`, `PlaquettePositiveKernel`, `PlaquetteKernelTrace`, `PlaquetteKernelCycle`, `WilsonPolymerBridge`, `DobrushinShlosman`, `OpenAiYmBridge` and `SU3BalabanMultiScaleIteratedClosure`, none of which exists in the repo or its git history. That includes Module #55 `SU3ContinuumOSMassGapBridge.lean`. I installed Lean v4.36.0 and the Mathlib v4.36.0 cache and compiled every buildable YM file (results in §6). |

**Bottom line:** nothing here states-and-proves the Clay Yang–Mills existence-and-mass-gap problem, or any unconditional continuum result toward it. The closest items are:

1. Finite-volume, strong-coupling (β ≲ 0.47) lattice transfer-matrix gap theorems. These are a classical regime (Osterwalder–Seiler 1978), and here they cannot be compiled because dependencies are missing.
2. Conditional "bridge" theorems. They show that if a continuum Wightman theory exists, the lattice correlators converge to it, and the lattice gap survives in physical units, then the continuum theory has a gap. That is a short, standard real-analysis argument, and the hypotheses contain the entire open problem.

The authors' own files say as much. `neg_ctrl_08_*` and the paper's "Exact Two Remaining Open Clay Seams" section state that the continuum limit and β ∈ (1.056, 18) remain **OPEN**.

## 2. Module #55 (commit 52b83cf): what it actually proves

`git show 52b83cf --stat` adds `proofs/SU3ContinuumOSMassGapCompanion.lean` (163 lines) and `proofs/yang_su3_mathlib/SU3ContinuumOSMassGapBridge.lean` (648 lines), together with a paper, receipts and `.om` files. The receipt `experiments/ym_overnight_w4_continuum/module55_axioms_verified.txt` is only text. It cannot be reproduced here, because the Bridge imports `OpenAiYmBridge` (`SU3ContinuumOSMassGapBridge.lean:40`), which is not in the repo.

### 2a. `proofs/yang_su3_mathlib/SU3ContinuumOSMassGapBridge.lean` (Mathlib + missing modules; NOT_BUILDABLE)

**Theorem 4, the "TRUE a_j→0 continuum bridge"** (`SU3ContinuumOSMassGapBridge.lean:314-329`):
```lean
theorem continuum_opNorm_scaling_implies_relativistic_mass_gap
    {H : HilbertSpace} {Labels : FieldLabels}
    (T : WightmanTheory H Labels) (hW0 : T.W0) (hW1 : T.W1) (hW2 : T.W2)
    {Δ : ℝ} (hΔ : 0 < Δ)
    (L : ℕ → ℕ+) (β : ℕ → ℝ) (hβ : ∀ j, 0 < β j)
    (a q : ℕ → ℝ) (ha : ∀ j, 0 < a j) (hq0 : ∀ j, 0 < q j)
    (hop : ∀ j, ‖excitedTransfer (L j) (β j) (hβ j)‖ ≤ q j)
    (hScale : ∀ δ : ℝ, 0 < δ → δ < Δ → ∀ᶠ j in atTop, δ ≤ (-Real.log (q j)) / a j)
    (hWords : ∀ w : List (Labels.carrier × TestFunction),
      ∃ (M : ℝ) (t : ℕ → ℝ) (k : ℕ → ℕ → ℕ) (z : ∀ _m j, SliceHilbert (L j)),
        0 ≤ M ∧ Tendsto t atTop atTop ∧
        (∀ m j, z m j ∈ excitedSpace (ground (L j) (β j) (hβ j)) ∧ ‖z m j‖ ≤ M) ∧
        (∀ m, Tendsto (fun j => (k m j : ℝ) * a j) atTop (𝓝 (t m))) ∧
        (∀ m, Tendsto (fun j => ⟪z m j, ((normalizedHilbert (L j) (β j)) ^ (k m j)) (z m j)⟫_ℝ)
          atTop (𝓝 (∫ p, Real.exp (-t m * YangMills.time p) ∂(T.energyMomentum.diagonal (centeredFieldWord T w)))))) :
    HasRelativisticMassGap T Δ
```
Classification: **(b) hypothesis-assumes-the-hard-part**, with a correct but short (c)-style real-analysis proof.

- The Wightman theory `T`, satisfying W0–W2, is an **input**.
- `hWords` **assumes** that lattice transfer correlators converge to `T`'s spectral Laplace transforms for every field word.
- `hScale` **assumes** that the lattice gap survives in physical units (`liminf (-log q_j)/a_j ≥ Δ`).
- Existence of such a `T`, the convergence, and scale survival together *are* the Clay problem.
- The proof (lines 330-364) is: bound `q^k ≤ exp(-δ k a)`, pass to the limit with `le_of_tendsto_of_tendsto`, then apply the imported `sparse_decay_kills_energy_strip`.

**Theorem 6, the "UNIFIED CLAY MILLENNIUM DUAL-CLIFF MASTER REDUCTION"** (`:483-509`):
```lean
theorem su3_clay_millennium_unified_dual_cliff_master_reduction
    {C : WilsonFamily su3GaugeGroup} (T : Hierarchy C)
    (hRec : T.Reconstructed)
    (hExt : CharacterExtensional T)
    (hUfbi : UniformPhaseInsensitivity T)
    {Λ Δ : ℝ} (hΛ : 0 < Λ) (hΔ : 0 < Δ)
    ... (hop ...) (hScale ...) (hWords ...) :
    su3GaugeGroup.IsSimple ∧
    (6478 / 1000000 : ℝ) ≤ 4 * (864236 / 1000000 : ℝ) + 2 * (1 - 225233 / 1000000 : ℝ) - 5 ∧
    Tendsto (su3AsymptoticSpacing Λ) atTop (𝓝 0) ∧
    (Subsingleton T.Character ∧ T.phaseMeasure = Measure.dirac T.selected) ∧
    HasRelativisticMassGap T.theory Δ
```
Classification: it is a conjunction of five previously proved items.

- Conjunct 2, the advertised "IR Unconditional Operator-Norm … Wave 1" pillar, is **pure rational arithmetic on literals (a)**: `6478/10^6 ≤ 4·0.864236 + 2·(1−0.225233) − 5`. It says nothing about any operator.
- Conjunct 3 is a limit of an explicit real function (c, elementary).
- Conjunct 4 comes from the hypothesis `hUfbi` via an imported lemma.
- Conjunct 5 is Theorem 4 above (b).
- Conjunct 1 is `su3_isSimple` (c, genuine Lie algebra fact).

**Theorem 2, "Wave 1 certified [0, 1.0560]"** (`:158-178`) takes these as **hypotheses**:
```lean
    (hsp_lo : (864236 / 1000000 : ℝ) ≤ γ_sp)
    (hρ_hi : ρ ≤ (225233 / 1000000 : ℝ))
    (hsp_gap : ∀ (N : ℕ) (t : Fin (N + 1)) (f : SpFace L) (x : Lp ℝ 2 (cylLaw L N β)),
      γ_sp * ⟪x, cylBlockHam L N β (cylSpFaceBlock t f) x⟫_ℝ ≤
        ‖cylBlockHam L N β (cylSpFaceBlock t f) x‖ ^ 2)
    (htmp_corr : ∀ (N : ℕ) (t : Fin N) (s : SpEdge L) (x : Lp ℝ 2 (cylLaw L N β)), ...)
```
- The local spectral gap `γ_sp ≥ 0.864236` and the correlation bound `ρ ≤ 0.225233` for the actual lattice operators at β are **assumed, not proved**. The docstrings attribute them to "live DGX Spark … certified bounds" (`SU3PlaquetteCubeKnabeBridge.lean:2215-2222`).
- The paper (`.tex:17`, `:83`) still calls this an "unconditional IR operator-norm transfer-matrix contraction certified up to β=1.0560". The Lean statement does not support that word: the operator conclusion is (c)-conditional.
- The cited "certificate" `su3_certified_temporal_plaq4_margin_at_1056` (`SU3PlaquetteCubeKnabeBridge.lean:2226-2231`) is closed by `norm_num` on literals alone (a):
```lean
theorem su3_certified_temporal_plaq4_margin_at_1056 :
    (5 < 4 * (864236 / 1000000 : ℝ) + 2 * (1 - 225233 / 1000000 : ℝ) ∧
     (6478 / 1000000 : ℝ) ≤ 4 * (864236 / 1000000 : ℝ) + 2 * (1 - 225233 / 1000000 : ℝ) - 5) ∧ ... := by
  norm_num
```

The other theorems in the Bridge:
- **Theorem 1A/1B** (`:95`, `:140`): if `‖excitedTransfer‖ ≤ q` then `⟪z,T^d z⟫ ≤ ‖z‖²q^d` and the spectral measure vanishes below `-log q`. This is (c), a correct elementary operator lemma on the finite lattice Hilbert space, with the operator-norm bound as a hypothesis.
- **Theorem 3A** `hasEnergyGap_of_forall_lt` (`:255`): a countable-union measure-zero argument, (c) elementary.
- **Theorem 5A** `su3_asymptotic_freedom_bare_spacing_tendsto_zero` (`:387`): `(Λ (6b₀/β)^{51/121} e^{β/(12b₀)})⁻¹ → 0`. This is (c) elementary analysis of an explicit two-loop formula. It is not a statement about the lattice theory's actual correlation length.
- **Theorem 5B** (`:416`): inequalities along a scalar recursion `su3TwoLoopIterBeta`, (c) elementary.
- **neg_ctrl_01..08** (`:516-625`): elementary limits and literals. `neg_ctrl_08` (`:620`) is `norm_num` on `1.056 < 6 < 18`.

### 2b. `proofs/SU3ContinuumOSMassGapCompanion.lean` (core Lean; BUILD PASS)
All 16 theorems are (a) Nat/Int literal arithmetic or trivial Nat lemmas. Examples:
- `:18-24` `thm_01_su3_twoloop_universal_exponent_51_121 : 102 * 1 = 2 * 51 ∧ 11 * 11 = 121 ∧ 3 * 11 = 33 ∧ 12 * 11 = 4 * 33 ∧ 72 * 102 = 16 * 459 := by decide`
- `:28-31` `thm_02_wave1_10560_spectral_edge_lower_bound : 4 * 864236 + 2 * (1000000 - 225233) - 5 * 1000000 = 6478 ∧ 6478 * 10000000 > 425 * (56 * 2718282 + 6478) := by decide`
- `:87-89` `thm_08_module55_audit_tallies : 18 + 16 = 34 ∧ 8 + 8 = 16 ∧ 10 + 8 = 18 ∧ 8 + 8 = 16 := by decide`. This tallies the paper's own theorem counts.
- `:55-56` `thm_05_discrete_power_monotonicity (q r : Nat) (h : q ≤ r) (k : Nat) : q ^ k ≤ r ^ k`. This is generic Nat monotonicity, described in its docstring as "Discrete-time Euclidean step approximation".

## 3. The three named core-Lean "Law" files

### `proofs/YangMillsSu3MassGapLaw.lean` (630 lines, core Lean, 40 theorems, BUILD: see §6)
The header claims it "unconditionally prove[s] … 4D lattice reflection positivity, the Osterwalder-Schrader transfer-matrix spectral gap … positive glueball mass gap Delta_SU3 > 9.3 > 0" (lines 13-18). The header also says the continuum problem "remains the open Clay Millennium Problem" (lines 19-20).

- **"Glueball mass gap" is Nat subtraction of two literals.** `:403-404`:
```lean
def su3StringTensionScaled30 (negLnU_x30 kpRem_x30 : Nat) : Nat :=
  negLnU_x30 - kpRem_x30
```
  `:414-416`:
```lean
theorem su3_glueball_mass_gap_positive :
    0 < 4 * su3StringTensionScaled30 75 5 ∧ 279 < 4 * su3StringTensionScaled30 75 5 := by
  decide
```
  Class (a): `0 < 4*(75-5)`. `su3_wilson_string_tension_positive` (`:408`) is the same: `0 < 75 - 5 ∧ 69 < 75 - 5`.
- **"Unconditional 4D SU(3) lattice reflection positivity"** (`:289-302`) is a sum of w·x² with w ≥ 0. Class (b)/(trivial):
```lean
def osInner (modes : List (Rat × Rat)) : Rat :=
  listSum (modes.map (fun p => p.1 * (p.2 * p.2)))
theorem su3_lattice_reflection_positivity (modes : List (Rat × Rat))
    (hw : ∀ p ∈ modes, 0 ≤ p.1) :
    0 ≤ osInner modes
```
- **"OS transfer-matrix spectral gap"** `su3_os_exponential_decay_implies_spectral_gap` (`:315`). For a finite list of rationals: if `Σ c_i λ_i^t ≤ C q^t` for all t with c_i ≥ 0, λ_i ≥ 0, then λ_0 ≤ q. This is a correct elementary lemma about rational sequences (c-elementary). No transfer matrix, Hilbert space or YM measure is involved.
- **Kotecký–Preiss "closures"** `su3_kp_opt_closure_u_008/_00875` (`:390-398`) are `decide` on Nat literals (a).
- **Weyl dimension and Casimir theorems** (`:194-250`) are correct closed-form identities for the formulas `su3Dim`/`su3Casimir3` defined at `:181-186`. They are (a)/(c-trivial) and say nothing about YM dynamics.
- **Lorentz/hyperboloid lemmas** (`:457-541`) are integer-vector algebra. `su3_lorentz_invariant_strip_gap_excludes_boosted` (`:530`) is hypothesis-restating (b): its conclusion `projZero p` follows directly from the assumed `hStripZero`, `hInv` and `hBoostIn`.

### `proofs/YangMillsMultiScaleRgTransferLaw.lean` (691 lines, core Lean, 45 theorems)
- The "RG decimation" is `rgDecimate (k+1) u := rPow (rgDecimate k u) 4` (`:200-202`). The theorems are facts about u^(4^k) for rational u (c-elementary): `rg_decimate_eq_pow_four_pow`, `_lt_one`, `_strictly_decreasing` (`:205-248`).
- The "KP basin entry" theorems are literal arithmetic (a). `:278` is `rg_su3_crossover_k2_enters_kp_basin : (65 : Nat) ^ 16 * 10000 < 11 * (100 ^ 16) ∧ kpSumLt 1182 1000 11 10000 1 6`.
- "Blocked transfer gap persistence" (`:314-411`): `blockSpectrum b spec := spec.map (fun m => (m.1, rPow m.2 b))`, followed by list-sum lemmas (c-elementary, toy model).
- "Center-vortex free energy" `vortexFreeEnergyLower (A delta : Nat) : Nat := A * delta` (`:440`). Its positivity theorem `:444` is `0 < A*delta` from `0<A`, `0<delta` (b).
- `ir_5op_open_ball_contraction` (`:469`) is a bound on a defined integer polynomial over a box (a/c-trivial).

### `proofs/YangMillsUvAsymptoticFreedomLaw.lean` (388 lines, core Lean, 31 theorems)
- `b0Num N Nf := 11*N - 2*Nf` and `b1Num N Nf := 34*N^3 - (13*N^2 - 3)*Nf` (`:27-32`). The theorems are integer facts about these textbook perturbative coefficients (a/c-trivial), e.g. `pure_ym_beta1_su2_su3 : b1Num 2 0 = 272 ∧ b1Num 3 0 = 918 ∧ …` (`:60`).
- "Balaban large-field Peierls suppression" is `peierlsDenom6 x := 6 + 6x + 3x² + x³` (`:131-132`), with `balaban_peierls_suppression_at_12 : 6 * 1000 < 3 * peierlsDenom6 12` (`:144`), which is (a).
- "Star-cell UV cliff closure at β = 12" is `(161 + 4 * 25 : Nat) * 4 < 96 * 12` (`:150`), which is (a).
- No β-function of any actual lattice or continuum theory is derived. The coefficients are hard-coded.

### Other core-Lean files (134 more): pattern
They follow the same template: `thm_NN_*` or `pos_NN_*` arithmetic on literals (often numbers described as "live DGX Spark / GB10" Monte-Carlo outputs), plus `neg_ctrl_NN_*`. Examples:
- `SU3Balaban2StepPercolationRecKBLaw.lean:194-200` `thm_09_live_two_level_0pp_glueball_mass_gap_positivity : (227139 : Int) > 99352 ∧ (99352 : Int) > 0 ∧ … := by decide`
- `SU3BalabanAveragedBlockSpinCompanion.lean:62` `pos_08_yang_suite_cumulative_totals : (22 + 1 = 23) ∧ (57864 + 1107 = 58971) ∧ …`. This counts the suite's own theorems.
- `SU3BalabanAveragedBlockSpinCompanion.lean:112` `neg_ctrl_08_fixed_a_not_clay_continuum : ¬ (∃ a : Nat, a ≥ 1 ∧ a = 0)`.
- `SU3Balaban2OpSymanzikMayerLaw.lean:260` `neg_ctrl_12_finite_2op_not_continuum_mass_gap : ¬ (16 < 16)`.
- `SU3Balaban2StepHypRG16Law.lean:222` `neg_ctrl_12_2step_hyp_rg_does_not_prove_clay_gap : ∃ (rad2 steps rL2 deltaCont : Int), rad2 = 3 ∧ steps = 2 ∧ rL2 > 9500 ∧ deltaCont = 0`.

None of these 137 files can define SU(3), a gauge field, Haar measure, a Hilbert space or a Hamiltonian, because core Lean has no ℝ, measure theory or functional analysis. All "physics" lives in names and docstrings. The 137 files total 4,359 theorems: 2,992 closed literal statements and 1,367 with binders (generic `Rat`/`Int`/`Nat` lemmas).

## 4. Mathlib-based files (genuine objects, finite lattice, conditional)

Genuine definitions (real mathematics, not constants), all in files that cannot be built from this repo:
- `su3_measure/FundamentalSU3.lean:31` `su3Subgroup : Subgroup (UnitaryRepresentation 2)` with carrier `{u | u.val.det = 1}`.
- `:49` `su3LieAlgebra` (traceless skew-Hermitian).
- `:182` `su3GaugeGroup : GaugeGroup`. The type `GaugeGroup` comes from the missing `PublicWilson`.
- `:617` `theorem su3_isSimple : su3GaugeGroup.IsSimple`. This is a genuine explicit-ideal proof (c).
- `su3Haar : Measure G3 := Measure.haarMeasure ⊤` with an `IsProbabilityMeasure` instance.
- `su3_measure/SU3PlaquetteTransfer.lean:23-143`: `Space L := Fin 3 → ZMod L`, `Slice L := Space L × Fin 3 → G3`, `normalizedTrace`, plaquettes, Wilson `action`, transfer `kernel`, and `sliceLaw L := Measure.pi (fun _ => su3Haar)`. This is a genuine finite-volume 4D Wilson lattice gauge theory on `L^3 ×` periodic time.
- `su3_measure/SU3PlaquetteHilbert.lean:23` `SliceHilbert L := Lp ℝ 2 (sliceLaw L)`. `:75` `hilbertTransfer` is the transfer operator as a CLM on L². `:251` `structure SU3WilsonVacuum`.
- `su3_measure/SU3PlaquetteVacuum.lean:354` `latticeEnergyMeasure` is the spectral measure of a vector for the lattice transfer operator.
- `yang_su3_mathlib/SU3OperatorGapBridge.lean:233` `excitedTransfer L β hβ` (Q T Q).
- `su3_temporal_gauge_gap/SU3TemporalGaugeGap.lean:225` `cylLaw L N β : Measure (CylConfig L N)`.

What is genuinely claimed, class (c): lattice, finite volume, strong coupling.
- `yang_su3_mathlib/SU3OperatorGapBridge.lean:496-499`:
```lean
theorem su3_w1_tight_operator_norm_gap_at_0451 {L : ℕ+} (hL : 1 < L.val)
    {β : ℝ} (hβ : 0 < β) (hβmax : β ≤ 451 / 1000) :
    (∀ v ∈ excitedSpace (ground L β hβ), ‖normalizedHilbert L β v‖ ≤ su3RowW1Tight β * ‖v‖) ∧
      ‖excitedTransfer L β hβ‖ ≤ su3RowW1Tight β ∧ su3RowW1Tight β < 1
```
  - `:509` is the same statement for β ≤ 0.467 and `L ≥ 3`.
  - `su3_measure/SU3LoopDensityAndGap.lean:1086` `su3_unconditional_spectral_mass_gap_at_0165` covers β ≤ 0.165.
  - These are uniform-in-L transfer-matrix gap bounds for the Wilson action at strong coupling. They have no visible gap hypotheses: (c), nontrivial if the dependency chain checks.
  - The strong-coupling mass gap is a classical, known regime (Osterwalder–Seiler 1978), and β ≤ 0.47 here is far from the physical/continuum regime.
  - **These could not be compiled.** They depend on the absent `PublicWilson`, `PhaseFourBridge`, `PlaquetteKernelTrace` and the other missing modules.
- Abstract operator lemmas: `knabe_pair_criterion` (`SU3OperatorGapBridge.lean:700`), `knabe_block_criterion` (`:835`), and `su3_heatBath_gap_implies_operator_norm_mass_gap` (`:3949`). The last one *assumes* `hgap` (a uniform heat-bath gap for all N).
- Abstract polymer/cluster lemmas: `SU3BalabanSub20FPClosure.lean:214` `indepPolyWeighted_le_prod_clique_sum` and `:256` `one_clique_fp_nonvanishing_at_half`. These are statements about an arbitrary `PolymerModel` whose activity bounds are hypotheses (`hw : ∀ γ ∈ U, ‖M.w γ‖ ≤ su3BdryNGActivity β`, `:601`). They are not derived from the YM measure or from an actual Balaban RG map. The "UV closures at β ≥ 18/33/41" are scalar fixed-point inequalities along the scalar recursion `su3TwoLoopIterBeta`.
- `SU3StarCell56D*.lean`: real polynomial and matrix inequalities (e.g. `su3_traceless_quartic_identity`, `SU3StarCell56D.lean`; `k2222_heron_c4_quartic_7_over_40`, `SU3StarCell56DSharp.lean:360`). These are (c)-elementary and say nothing about the YM measure.
- `SU3MakeenkoMigdalCerts.lean` / `SU3MakeenkoMigdalM3Certs.lean`: integer SOS/Cholesky certificate checking. This is (c)-arithmetic certificate verification; any link to the actual YM loop equations lives in non-buildable modules.

Other conditional "Clay" theorems, all class (b):
- `su3_sharp_5op_bridge/SU3BlockingAndContinuumBridge.lean:721-733` `su3_part1_conditional_mass_gap_over_openai_ym`. It takes `(hDec : UniformSpectralDecay T.theory Δ)` as a hypothesis and concludes `HasEnergyGap T.theory Δ ∧ HasRelativisticMassGap T.theory Δ`. The gap is assumed, in the form of uniform spectral decay.
- `SU3BlockingAndContinuumBridge.lean:689` `su3_blockedWilson_gap_of_loop_limits`. It assumes `T : WightmanTheory` and `hlimit` (convergence of blocked loop sums to `T`'s spectral data).
- `yang_su3_mathlib/SU3BalabanMultiStepInduct.lean:~2110-2164`. It assumes an abstract RG structure `R` together with `hInit`, `hAnalytic`, `hLand`, `hEffMass` and `hScale`, plus, for the Clay conjunct, a `Hierarchy T` with `Reconstructed`, etc., and correlator convergence.

## 5. Axioms

- **No `axiom` declarations** in any YM file, or in any `proofs/**/*.lean` (938 files). Also 0 `opaque`, 0 `@[implemented_by]`, 0 `unsafe`, 0 `native_decide` and 0 `sorry` in YM files.
- `#print axioms` output from the compiled core-Lean files shows only `[]`, `[propext]`, `[propext, Quot.sound]`, or `[propext, Classical.choice, Quot.sound]` (sample in §6).
- **Physics enters through hypotheses and missing modules, not through `axiom`.**
  - The existence of a continuum theory is a binder `(T : WightmanTheory H Labels)` or `(T : Hierarchy C) (hRec : T.Reconstructed)`.
  - Convergence and decay assumptions are explicit hypotheses (`hWords`, `hScale`, `hlimit`, `hDec : UniformSpectralDecay`, `hUfbi`, `hAnalytic`, `hsp_gap`, `htmp_corr`).
  - The structures `WightmanTheory`, `Hierarchy`, `HasRelativisticMassGap` and the lemmas `energy_gap_implies_relativistic_mass_gap`, `sparse_decay_kills_energy_strip`, `part1_conditional_mass_gap_over_openai_ym` and `ufbi_collapses_character_space` come from `OpenAiYmBridge`, which is **not in the repository or its git history**. Whether that module contains `axiom`s, `sorry`s, or structure fields that encode the conclusion cannot be checked. The receipt `module55_axioms_verified.txt` asserts standard axioms only, but it is unverifiable text here.

## 6. Build status

The repo has no Lean toolchain installed. These are the exact commands I ran:

```
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o elan-init.sh   # -> "downloaded", 9823 bytes
sh elan-init.sh -y --default-toolchain none                                                    # ok
elan toolchain install leanprover/lean4:v4.36.0                                                # 17 s
lean --version  ->  Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)
```

**Core-Lean files (137):** run from `./proofs`, four in parallel, 900 s timeout each:
`timeout 900 ~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean <file>`
- **135 PASS** (exit 0, no errors), including `SU3ContinuumOSMassGapCompanion.lean` (2 s), `YangMillsSu3MassGapLaw.lean` (2 s), `YangMillsMultiScaleRgTransferLaw.lean` (3 s) and `YangMillsUvAsymptoticFreedomLaw.lean` (1 s).
- `SU3MakeenkoMigdalGapM4Law.lean` was killed (exit 137, out of memory) after 598 s while other jobs ran in parallel. Inconclusive.
- `SU3MakeenkoMigdalGapM6Law.lean` hit the 900 s timeout (exit 124). Inconclusive.
- `#print axioms` output across all the compiled core-Lean logs: 2,097 "does not depend on any axioms", 253 `[propext]`, 324 `[propext, Quot.sound]`, the rest `[propext, Classical.choice, Quot.sound]`. No `sorryAx` and no `Lean.ofReduceBool`.

**Mathlib-only files:** I made a scratch project `a scratch lake project (mathlib v4.36.0)` (lakefile requiring mathlib `rev = "v4.36.0"`). `lake update` downloaded the cache: "Downloaded 9117 file(s) … Decompressed 9117 file(s)" in 1 m 46 s. Then `lake env lean <file>`:
- `SU3StarCell56DSharp.lean` PASS (22 s).
- `SU3StarCell56DCubic.lean` PASS (9 s).
- `SU3StarCell56DExactFloor.lean` PASS (8 s).
- `SU3StarCell56DQuadratic.lean` PASS (7 s).
- `yang_su3_mathlib/SU3MakeenkoMigdalCerts.lean` PASS (41 s).
- `yang_su3_mathlib/SU3MakeenkoMigdalM3Certs.lean` PASS (221 s).
- **`SU3StarCell56D.lean` FAIL** with 6 errors:
  `SU3StarCell56D.lean:862:20: error: (deterministic) timeout at 'whnf', maximum number of heartbeats (200000) has been reached`
  The same error repeats at `:865`, `:862:48`, `:924`, `:935` and `:924:48`. Because of this, `#print axioms` reports **`sorryAx`** for `chi2_56_exact_poisson_survival_deriv` and `chi2_56_truncated_first_moment_deriv`. The file does not check under the repo's pinned toolchain (v4.36.0) and Mathlib v4.36.0.

**Mathlib + local-module files (55, all YM subdirectories): NOT_BUILDABLE.** They import modules that exist nowhere in the repo or its git history: `PublicWilson`, `PhaseFourBridge`, `PlaquettePositiveKernel`, `PlaquetteKernelTrace`, `PlaquetteKernelCycle`, `WilsonPolymerBridge`, `DobrushinShlosman`, `OpenAiYmBridge` and `SU3BalabanMultiScaleIteratedClosure`. I checked with `find . -name <M>.lean` and `git log --all -- '*<M>*'`; both are empty. This set includes Module #55 `SU3ContinuumOSMassGapBridge.lean` and every theorem that mentions `HasRelativisticMassGap`. Their correctness, and their axiom footprint, cannot be confirmed from this repository.

Logs are in `runs/lean_build_logs/`, and the results table is `data/lean_build_results.tsv`.

## 7. Repo-wide counts (comments stripped)

| Scope | files | theorems/lemmas | `sorry` | `admit` (tactic) | `axiom` decls | `native_decide` | `opaque` | `implemented_by` | `unsafe` |
|---|---|---|---|---|---|---|---|---|---|
| `proofs/*.lean` (top level) | 696 | 24,288 | 0 | 0 (3 hits are a variable named `admit`) | 0 | 0 | 0 | 0 | 0 |
| `proofs/**/*.lean` (recursive) | 938 | 92,192 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| YM files in scope | 196 | 8,181 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |

- In the YM files: `decide` 7,334 tokens, `norm_num` 5,527, `set_option maxHeartbeats` 247 (concentrated in `yang_su3_mathlib/`, e.g. `SU3BalabanSub100UVCollapse.lean` has 65).
- **List of axioms in Yang–Mills files: none.**

## 8. Per-file table

Column notes:
- "closed-literal thms" counts theorems whose statement has no binders, i.e. a closed proposition.
- "Class" is the dominant classification, (a)–(d) as defined in the task. No file contains a (d) result about the actual continuum YM measure.
- Build values: PASS/FAIL come from the runs in §6. NOT_BUILDABLE means missing imports.

| File | Lines | Imports | sorry | admit | axiom | native_decide | decide | opaque | implemented_by | unsafe | maxHeartbeats | thms | closed-literal thms (no binders) | Class | Build |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| `SU3AdjointRPCompanion.lean` | 158 | none (core Lean) | 0 | 0 | 0 | 0 | 6 | 0 | 0 | 0 | 0 | 11 | 6 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (1s) |
| `SU3Balaban12OpRemainderLaw.lean` | 607 | none (core Lean) | 0 | 0 | 0 | 0 | 35 | 0 | 0 | 0 | 1 | 18 | 18 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (8s) |
| `SU3Balaban2OpSymanzikMayerLaw.lean` | 286 | none (core Lean) | 0 | 0 | 0 | 0 | 98 | 0 | 0 | 0 | 0 | 24 | 22 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (2s) |
| `SU3Balaban2StepHypRG16Law.lean` | 249 | none (core Lean) | 0 | 0 | 0 | 0 | 24 | 0 | 0 | 0 | 0 | 22 | 19 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (1s) |
| `SU3Balaban2StepPercolationRecKBLaw.lean` | 239 | none (core Lean) | 0 | 0 | 0 | 0 | 20 | 0 | 0 | 0 | 0 | 22 | 20 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (1s) |
| `SU3Balaban3OpLWMayerLaw.lean` | 307 | none (core Lean) | 0 | 0 | 0 | 0 | 129 | 0 | 0 | 0 | 0 | 24 | 22 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (5s) |
| `SU3Balaban3StepRec15UnifiedCapstoneLaw.lean` | 260 | none (core Lean) | 0 | 0 | 0 | 0 | 21 | 0 | 0 | 0 | 0 | 22 | 20 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (1s) |
| `SU3Balaban3StepScaleKBRG16Law.lean` | 283 | none (core Lean) | 0 | 0 | 0 | 0 | 20 | 0 | 0 | 0 | 0 | 22 | 20 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (1s) |
| `SU3Balaban8PathK1Beta6Law.lean` | 313 | none (core Lean) | 0 | 0 | 0 | 0 | 19 | 0 | 0 | 0 | 0 | 24 | 20 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (2s) |
| `SU3BalabanAveragedBlockSpinCompanion.lean` | 136 | none (core Lean) | 0 | 0 | 0 | 0 | 16 | 0 | 0 | 0 | 0 | 16 | 16 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (1s) |
| `SU3BalabanBackgroundGaussianCompanion.lean` | 139 | none (core Lean) | 0 | 0 | 0 | 0 | 16 | 0 | 0 | 0 | 0 | 16 | 16 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (3s) |
| `SU3BalabanBipartiteKPHaarUVCollapseLaw.lean` | 357 | none (core Lean) | 0 | 0 | 0 | 0 | 25 | 0 | 0 | 0 | 0 | 20 | 19 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (3s) |
| `SU3BalabanBlockStepCompanion.lean` | 184 | none (core Lean) | 0 | 0 | 0 | 0 | 12 | 0 | 0 | 0 | 0 | 14 | 14 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (2s) |
| `SU3BalabanBlockedMeasureLinkCompanion.lean` | 198 | none (core Lean) | 0 | 0 | 0 | 0 | 10 | 0 | 0 | 0 | 0 | 16 | 10 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (2s) |
| `SU3BalabanFFTCovQuarticLaw.lean` | 492 | none (core Lean) | 0 | 0 | 0 | 0 | 29 | 0 | 0 | 0 | 0 | 29 | 22 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (3s) |
| `SU3BalabanFFTQuarticCrossLaw.lean` | 353 | none (core Lean) | 0 | 0 | 0 | 0 | 11 | 0 | 0 | 0 | 0 | 24 | 10 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (2s) |
| `SU3BalabanFatlinkBeta6Law.lean` | 239 | none (core Lean) | 0 | 0 | 0 | 0 | 21 | 0 | 0 | 0 | 0 | 22 | 19 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (2s) |
| `SU3BalabanHaarJacobianCompanion.lean` | 131 | none (core Lean) | 0 | 0 | 0 | 0 | 17 | 0 | 0 | 0 | 0 | 16 | 16 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (1s) |
| `SU3BalabanHypQ4Beta6Law.lean` | 255 | none (core Lean) | 0 | 0 | 0 | 0 | 23 | 0 | 0 | 0 | 0 | 22 | 20 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (1s) |
| `SU3BalabanMayerPolymerActivityLaw.lean` | 436 | none (core Lean) | 0 | 0 | 0 | 0 | 95 | 0 | 0 | 0 | 0 | 28 | 22 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (3s) |
| `SU3BalabanMultiStepInductCompanion.lean` | 177 | none (core Lean) | 0 | 0 | 0 | 0 | 15 | 0 | 0 | 0 | 0 | 16 | 15 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (1s) |
| `SU3BalabanMultiStepSymanzikMayerCompanion.lean` | 185 | none (core Lean) | 0 | 0 | 0 | 0 | 36 | 0 | 0 | 0 | 0 | 19 | 15 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (3s) |
| `SU3BalabanNonGaussianQuarticBridgeCompanion.lean` | 165 | none (core Lean) | 0 | 0 | 0 | 0 | 16 | 0 | 0 | 0 | 0 | 16 | 16 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (2s) |
| `SU3BalabanNonlinearEdgeMayerFactorCompanion.lean` | 131 | none (core Lean) | 0 | 0 | 0 | 0 | 15 | 0 | 0 | 0 | 0 | 16 | 15 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (1s) |
| `SU3BalabanNonlocalCovMayerLaw.lean` | 278 | none (core Lean) | 0 | 0 | 0 | 0 | 97 | 0 | 0 | 0 | 0 | 24 | 22 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (3s) |
| `SU3BalabanNonlocalCovSaddleMayerCompanion.lean` | 168 | none (core Lean) | 0 | 0 | 0 | 0 | 13 | 0 | 0 | 0 | 0 | 16 | 12 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (1s) |
| `SU3BalabanParityUVCollapseCompanion.lean` | 165 | none (core Lean) | 0 | 0 | 0 | 0 | 18 | 0 | 0 | 0 | 0 | 16 | 16 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (1s) |
| `SU3BalabanPolymerLocalizedLFClusterCompanion.lean` | 139 | none (core Lean) | 0 | 0 | 0 | 0 | 15 | 0 | 0 | 0 | 0 | 16 | 14 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (2s) |
| `SU3BalabanPolymerPercolationLaw.lean` | 240 | none (core Lean) | 0 | 0 | 0 | 0 | 20 | 0 | 0 | 0 | 0 | 22 | 19 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (1s) |
| `SU3BalabanPolymerReblockCompanion.lean` | 157 | none (core Lean) | 0 | 0 | 0 | 0 | 21 | 0 | 0 | 0 | 0 | 16 | 16 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (1s) |
| `SU3BalabanSaddleDetBoundaryMayerCompanion.lean` | 161 | none (core Lean) | 0 | 0 | 0 | 0 | 17 | 0 | 0 | 0 | 0 | 16 | 16 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (2s) |
| `SU3BalabanSharpLiePeierlsCompanion.lean` | 177 | none (core Lean) | 0 | 0 | 0 | 0 | 16 | 0 | 0 | 0 | 0 | 16 | 16 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (1s) |
| `SU3BalabanSharpUVCollapseCompanion.lean` | 150 | none (core Lean) | 0 | 0 | 0 | 0 | 18 | 0 | 0 | 0 | 0 | 16 | 16 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (1s) |
| `SU3BalabanSmallFieldBridgeDischargeCompanion.lean` | 130 | none (core Lean) | 0 | 0 | 0 | 0 | 13 | 0 | 0 | 0 | 0 | 16 | 14 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (0s) |
| `SU3BalabanSub100UVCollapseCompanion.lean` | 182 | none (core Lean) | 0 | 0 | 0 | 0 | 21 | 0 | 0 | 0 | 0 | 16 | 16 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (3s) |
| `SU3BalabanSub10kUVCollapseCompanion.lean` | 168 | none (core Lean) | 0 | 0 | 0 | 0 | 19 | 0 | 0 | 0 | 0 | 16 | 16 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (1s) |
| `SU3BalabanSub1kUVCollapseCompanion.lean` | 172 | none (core Lean) | 0 | 0 | 0 | 0 | 20 | 0 | 0 | 0 | 0 | 16 | 16 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (2s) |
| `SU3BalabanSub20FPCompanion.lean` | 188 | none (core Lean) | 0 | 0 | 0 | 0 | 15 | 0 | 0 | 0 | 0 | 14 | 12 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (2s) |
| `SU3BalabanSub250UVCollapseCompanion.lean` | 185 | none (core Lean) | 0 | 0 | 0 | 0 | 20 | 0 | 0 | 0 | 0 | 16 | 16 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (2s) |
| `SU3BalabanTwoLoopUVBridgeCompanion.lean` | 156 | none (core Lean) | 0 | 0 | 0 | 0 | 17 | 0 | 0 | 0 | 0 | 16 | 16 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (0s) |
| `SU3BalabanTwoStepRG16Law.lean` | 243 | none (core Lean) | 0 | 0 | 0 | 0 | 20 | 0 | 0 | 0 | 0 | 22 | 19 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (1s) |
| `SU3BalabanUnconditionalChromaticPeierlsCompanion.lean` | 159 | none (core Lean) | 0 | 0 | 0 | 0 | 13 | 0 | 0 | 0 | 0 | 16 | 16 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (2s) |
| `SU3BalabanVolumeUniformMayerReexpansionCompanion.lean` | 138 | none (core Lean) | 0 | 0 | 0 | 0 | 16 | 0 | 0 | 0 | 0 | 16 | 13 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (2s) |
| `SU3BalabanZotherPeierlsCoupled4ChUVLaw.lean` | 302 | none (core Lean) | 0 | 0 | 0 | 0 | 21 | 0 | 0 | 0 | 0 | 20 | 20 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (2s) |
| `SU3Beta1ClusterBreakthroughLaw.lean` | 1603 | none (core Lean) | 0 | 0 | 0 | 0 | 57 | 0 | 0 | 0 | 0 | 38 | 34 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (149s) |
| `SU3Beta1ClusterV2Law.lean` | 2324 | none (core Lean) | 0 | 0 | 0 | 0 | 114 | 0 | 0 | 0 | 1 | 61 | 57 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (462s) |
| `SU3Beta1ClusterV3Law.lean` | 3011 | none (core Lean) | 0 | 0 | 0 | 0 | 130 | 0 | 0 | 0 | 1 | 75 | 71 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (536s) |
| `SU3BlockDS0467Companion.lean` | 195 | none (core Lean) | 0 | 0 | 0 | 0 | 16 | 0 | 0 | 0 | 0 | 16 | 16 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (3s) |
| `SU3CanyonWave4UnifiedLaw.lean` | 1801 | none (core Lean) | 0 | 0 | 0 | 0 | 105 | 0 | 0 | 0 | 0 | 65 | 35 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (74s) |
| `SU3CanyonWave5UnifiedLaw.lean` | 1404 | none (core Lean) | 0 | 0 | 0 | 0 | 95 | 0 | 0 | 0 | 0 | 40 | 24 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (44s) |
| `SU3CasimirW1GapCompanion.lean` | 159 | none (core Lean) | 0 | 0 | 0 | 0 | 14 | 0 | 0 | 0 | 0 | 14 | 14 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (3s) |
| `SU3CasimirW1TightGapCompanion.lean` | 182 | none (core Lean) | 0 | 0 | 0 | 0 | 16 | 0 | 0 | 0 | 0 | 16 | 16 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (2s) |
| `SU3ContinuumOSMassGapCompanion.lean` | 163 | none (core Lean) | 0 | 0 | 0 | 0 | 8 | 0 | 0 | 0 | 0 | 16 | 7 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (2s) |
| `SU3DirectMaximalCenterProjectionLaw.lean` | 339 | none (core Lean) | 0 | 0 | 0 | 0 | 21 | 0 | 0 | 0 | 0 | 23 | 18 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (4s) |
| `SU3Dressed56DAndMultiSiteBarrierLaw.lean` | 1010 | none (core Lean) | 0 | 0 | 0 | 0 | 64 | 0 | 0 | 0 | 0 | 20 | 18 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (167s) |
| `SU3EquationOfStateTraceAnomalyLaw.lean` | 268 | none (core Lean) | 0 | 0 | 0 | 0 | 20 | 0 | 0 | 0 | 0 | 22 | 19 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (2s) |
| `SU3FactorizedBalabanRGStepLaw.lean` | 915 | none (core Lean) | 0 | 0 | 0 | 0 | 30 | 0 | 0 | 0 | 1 | 24 | 24 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (287s) |
| `SU3FisherZeroAnalyticityLaw.lean` | 599 | none (core Lean) | 0 | 0 | 0 | 0 | 22 | 0 | 0 | 0 | 1 | 26 | 15 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (4s) |
| `SU3FluxTubeStringWideningLaw.lean` | 403 | none (core Lean) | 0 | 0 | 0 | 0 | 18 | 0 | 0 | 0 | 0 | 28 | 18 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (1s) |
| `SU3FundAdjFisherDetachmentLaw.lean` | 549 | none (core Lean) | 0 | 0 | 0 | 0 | 24 | 0 | 0 | 0 | 0 | 24 | 17 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (3s) |
| `SU3GB10Sustained1PflopCanyonW1Law.lean` | 192 | none (core Lean) | 0 | 0 | 0 | 0 | 20 | 0 | 0 | 0 | 0 | 20 | 20 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (2s) |
| `SU3GB10Wave2Atlas509PflopLaw.lean` | 204 | none (core Lean) | 0 | 0 | 0 | 0 | 19 | 0 | 0 | 0 | 0 | 20 | 20 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (2s) |
| `SU3Gb10Ape2StepBal8RgLaw.lean` | 366 | none (core Lean) | 0 | 0 | 0 | 0 | 27 | 0 | 0 | 0 | 0 | 28 | 27 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (3s) |
| `SU3Gb10Balaban8PathK1Law.lean` | 398 | none (core Lean) | 0 | 0 | 0 | 0 | 26 | 0 | 0 | 0 | 0 | 27 | 26 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (4s) |
| `SU3Gb10EquilSymanzik2OpRg16Law.lean` | 640 | none (core Lean) | 0 | 0 | 0 | 0 | 34 | 0 | 0 | 0 | 0 | 34 | 34 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (4s) |
| `SU3Gb10FullLat16MillionMatMulLaw.lean` | 281 | none (core Lean) | 0 | 0 | 0 | 0 | 26 | 0 | 0 | 0 | 0 | 25 | 22 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (5s) |
| `SU3Gb10GroupClosureAndCrossoverApeLaw.lean` | 355 | none (core Lean) | 0 | 0 | 0 | 0 | 25 | 0 | 0 | 0 | 0 | 26 | 25 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (1s) |
| `SU3Gb10Hyp3StepRgAndB222DsLaw.lean` | 452 | none (core Lean) | 0 | 0 | 0 | 0 | 33 | 0 | 0 | 0 | 0 | 32 | 30 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (3s) |
| `SU3Gb10KnabeGibbsCounterexampleLaw.lean` | 404 | none (core Lean) | 0 | 0 | 0 | 0 | 28 | 0 | 0 | 0 | 0 | 30 | 28 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (1s) |
| `SU3Gb10Lat24Hyp3StepRec15Law.lean` | 699 | none (core Lean) | 0 | 0 | 0 | 0 | 34 | 0 | 0 | 0 | 0 | 34 | 34 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (4s) |
| `SU3Gb10StochasticHypLw6Rg16Law.lean` | 669 | none (core Lean) | 0 | 0 | 0 | 0 | 34 | 0 | 0 | 0 | 0 | 34 | 34 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (3s) |
| `SU3GlueballMassCanyonLaw.lean` | 402 | none (core Lean) | 0 | 0 | 0 | 0 | 18 | 0 | 0 | 0 | 0 | 23 | 18 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (2s) |
| `SU3IRGapPlaq4V3Law.lean` | 1158 | none (core Lean) | 0 | 0 | 0 | 0 | 77 | 0 | 0 | 0 | 0 | 34 | 16 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (13s) |
| `SU3InstantonBPSBoundLaw.lean` | 299 | none (core Lean) | 0 | 0 | 0 | 0 | 20 | 0 | 0 | 0 | 0 | 23 | 20 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (1s) |
| `SU3KStringCasimirNalityLaw.lean` | 500 | none (core Lean) | 0 | 0 | 0 | 0 | 35 | 0 | 0 | 0 | 0 | 23 | 19 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (2s) |
| `SU3KnabeZeroFieldFalsificationLaw.lean` | 969 | none (core Lean) | 0 | 0 | 0 | 0 | 23 | 0 | 0 | 0 | 0 | 46 | 19 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (2s) |
| `SU3LandauGhostTaylorCouplingLaw.lean` | 292 | none (core Lean) | 0 | 0 | 0 | 0 | 19 | 0 | 0 | 0 | 0 | 23 | 19 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (1s) |
| `SU3LandauGluonPositivityLaw.lean` | 484 | none (core Lean) | 0 | 0 | 0 | 0 | 17 | 0 | 0 | 0 | 0 | 27 | 16 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (4s) |
| `SU3LargeFieldPeierlsCompanion.lean` | 145 | none (core Lean) | 0 | 0 | 0 | 0 | 8 | 0 | 0 | 0 | 0 | 12 | 12 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (1s) |
| `SU3MCRGStepScalingFlowLaw.lean` | 355 | none (core Lean) | 0 | 0 | 0 | 0 | 19 | 0 | 0 | 0 | 0 | 22 | 18 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (1s) |
| `SU3MakeenkoMigdalBootstrapLaw.lean` | 2641 | none (core Lean) | 0 | 0 | 0 | 0 | 75 | 0 | 0 | 0 | 1 | 80 | 23 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (89s) |
| `SU3MakeenkoMigdalGapM2Law.lean` | 4035 | none (core Lean) | 0 | 0 | 0 | 0 | 123 | 0 | 0 | 0 | 1 | 88 | 21 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (211s) |
| `SU3MakeenkoMigdalGapM3Law.lean` | 2016 | none (core Lean) | 0 | 0 | 0 | 0 | 334 | 0 | 0 | 0 | 1 | 88 | 20 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (224s) |
| `SU3MakeenkoMigdalGapM4Law.lean` | 2708 | none (core Lean) | 0 | 0 | 0 | 0 | 83 | 0 | 0 | 0 | 1 | 102 | 44 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | KILLED (rc=137, OOM under 4-way parallel load, 598s) – inconclusive |
| `SU3MakeenkoMigdalGapM5Law.lean` | 2483 | none (core Lean) | 0 | 0 | 0 | 0 | 68 | 0 | 0 | 0 | 1 | 101 | 44 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (655s) |
| `SU3MakeenkoMigdalGapM6Law.lean` | 5426 | none (core Lean) | 0 | 0 | 0 | 0 | 468 | 0 | 0 | 0 | 1 | 584 | 324 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | TIMEOUT at 900s – inconclusive |
| `SU3MakeenkoMigdalM3Companion.lean` | 183 | none (core Lean) | 0 | 0 | 0 | 0 | 15 | 0 | 0 | 0 | 0 | 16 | 16 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (1s) |
| `SU3MakeenkoMigdalMathlibCompanion.lean` | 142 | none (core Lean) | 0 | 0 | 0 | 0 | 15 | 0 | 0 | 0 | 0 | 16 | 16 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (0s) |
| `SU3MaximalAbelianMonopoleLaw.lean` | 822 | none (core Lean) | 0 | 0 | 0 | 0 | 21 | 0 | 0 | 0 | 0 | 32 | 20 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (5s) |
| `SU3MeasureGapCompanion.lean` | 131 | none (core Lean) | 0 | 0 | 0 | 0 | 7 | 0 | 0 | 0 | 0 | 10 | 7 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (1s) |
| `SU3MiddleCanyonBenchmarkLaw.lean` | 422 | none (core Lean) | 0 | 0 | 0 | 0 | 21 | 0 | 0 | 0 | 0 | 26 | 23 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (1s) |
| `SU3MiddleCanyonUnifiedSynthesisLaw.lean` | 337 | none (core Lean) | 0 | 0 | 0 | 0 | 21 | 0 | 0 | 0 | 0 | 22 | 21 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (1s) |
| `SU3Milestone1DCompanion.lean` | 151 | none (core Lean) | 0 | 0 | 0 | 0 | 9 | 0 | 0 | 0 | 0 | 12 | 9 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (1s) |
| `SU3NonzeroPolymerHandoffCompanion.lean` | 130 | none (core Lean) | 0 | 0 | 0 | 0 | 16 | 0 | 0 | 0 | 0 | 16 | 16 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (1s) |
| `SU3OperatorGapBridgeCompanion.lean` | 194 | none (core Lean) | 0 | 0 | 0 | 0 | 16 | 0 | 0 | 0 | 0 | 16 | 16 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (0s) |
| `SU3Plaquette4KnabeGapLaw.lean` | 572 | none (core Lean) | 0 | 0 | 0 | 0 | 33 | 0 | 0 | 0 | 0 | 34 | 21 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (2s) |
| `SU3Plaquette4UniformLbV2Law.lean` | 1132 | none (core Lean) | 0 | 0 | 0 | 0 | 55 | 0 | 0 | 0 | 0 | 38 | 21 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (6s) |
| `SU3Plaquette4UniformLowerBoundLaw.lean` | 848 | none (core Lean) | 0 | 0 | 0 | 0 | 45 | 0 | 0 | 0 | 0 | 31 | 17 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (3s) |
| `SU3PlaquetteCubeKnabeCompanion.lean` | 193 | none (core Lean) | 0 | 0 | 0 | 0 | 15 | 0 | 0 | 0 | 0 | 14 | 14 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (1s) |
| `SU3PolyakovDebyeFreeEnergyLaw.lean` | 295 | none (core Lean) | 0 | 0 | 0 | 0 | 17 | 0 | 0 | 0 | 0 | 23 | 18 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (1s) |
| `SU3PolyakovDeconfinementLaw.lean` | 406 | none (core Lean) | 0 | 0 | 0 | 0 | 21 | 0 | 0 | 0 | 0 | 22 | 19 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (1s) |
| `SU3PortfolioUnificationLaw.lean` | 252 | none (core Lean) | 0 | 0 | 0 | 0 | 70 | 0 | 0 | 0 | 0 | 26 | 26 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (1s) |
| `SU3StarCell56D.lean` | 1082 | Mathlib only | 0 | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 33 | 6 | (c) elementary real/matrix inequalities or SOS certificate arithmetic; no YM measure | FAIL: 6 errors, deterministic heartbeat timeouts L862/L924 (39s) |
| `SU3StarCell56DCubic.lean` | 401 | Mathlib only | 0 | 0 | 0 | 0 | 9 | 0 | 0 | 0 | 0 | 16 | 8 | (c) elementary real/matrix inequalities or SOS certificate arithmetic; no YM measure | PASS (9s) |
| `SU3StarCell56DCubicCompanion.lean` | 220 | none (core Lean) | 0 | 0 | 0 | 0 | 17 | 0 | 0 | 0 | 0 | 11 | 11 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (4s) |
| `SU3StarCell56DExactFloor.lean` | 245 | Mathlib only | 0 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 12 | 9 | (c) elementary real/matrix inequalities or SOS certificate arithmetic; no YM measure | PASS (8s) |
| `SU3StarCell56DExactFloorCompanion.lean` | 161 | none (core Lean) | 0 | 0 | 0 | 0 | 9 | 0 | 0 | 0 | 0 | 9 | 9 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (6s) |
| `SU3StarCell56DQuadratic.lean` | 384 | Mathlib only | 0 | 0 | 0 | 0 | 7 | 0 | 0 | 0 | 0 | 15 | 8 | (c) elementary real/matrix inequalities or SOS certificate arithmetic; no YM measure | PASS (7s) |
| `SU3StarCell56DQuadraticCompanion.lean` | 272 | none (core Lean) | 0 | 0 | 0 | 0 | 12 | 0 | 0 | 0 | 0 | 12 | 12 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (11s) |
| `SU3StarCell56DSharp.lean` | 620 | Mathlib only | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 16 | 4 | (c) elementary real/matrix inequalities or SOS certificate arithmetic; no YM measure | PASS (22s) |
| `SU3StarCell56DSharpCompanion.lean` | 235 | none (core Lean) | 0 | 0 | 0 | 0 | 7 | 0 | 0 | 0 | 0 | 14 | 7 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (4s) |
| `SU3StaticPotentialCasimirLaw.lean` | 339 | none (core Lean) | 0 | 0 | 0 | 0 | 23 | 0 | 0 | 0 | 0 | 23 | 20 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (1s) |
| `SU3Sub2xZ2SSub3p4xL1FPCanyonLaw.lean` | 742 | none (core Lean) | 0 | 0 | 0 | 0 | 29 | 0 | 0 | 0 | 0 | 26 | 26 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (12s) |
| `SU3Sub3xZ2SSub4p5xL1FPCanyonLaw.lean` | 964 | none (core Lean) | 0 | 0 | 0 | 0 | 27 | 0 | 0 | 0 | 0 | 24 | 24 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (26s) |
| `SU3THooftVortexStringTensionLaw.lean` | 352 | none (core Lean) | 0 | 0 | 0 | 0 | 24 | 0 | 0 | 0 | 0 | 23 | 18 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (2s) |
| `SU3THooftZ3VortexLaw.lean` | 749 | none (core Lean) | 0 | 0 | 0 | 0 | 23 | 0 | 0 | 0 | 1 | 37 | 19 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (3s) |
| `SU3TemporalGaugeCompanion.lean` | 239 | none (core Lean) | 0 | 0 | 0 | 0 | 11 | 0 | 0 | 0 | 0 | 11 | 10 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (3s) |
| `SU3ThermalFisherFirstOrderLaw.lean` | 319 | none (core Lean) | 0 | 0 | 0 | 0 | 23 | 0 | 0 | 0 | 0 | 23 | 18 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (1s) |
| `SU3TrueJointBlockDSLaw.lean` | 1585 | none (core Lean) | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 111 | 19 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (4s) |
| `SU3TrueJointKyFanBlockDSLaw.lean` | 1939 | none (core Lean) | 0 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 120 | 20 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (6s) |
| `SU3TwoEigenspaceHaarFPDressed56DLaw.lean` | 969 | none (core Lean) | 0 | 0 | 0 | 0 | 34 | 0 | 0 | 0 | 0 | 23 | 22 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (10s) |
| `SU3WidenedTemporalGapCompanion.lean` | 169 | none (core Lean) | 0 | 0 | 0 | 0 | 12 | 0 | 0 | 0 | 0 | 12 | 12 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (3s) |
| `SU3WilsonFlowTopologyLaw.lean` | 322 | none (core Lean) | 0 | 0 | 0 | 0 | 20 | 0 | 0 | 0 | 0 | 24 | 19 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (1s) |
| `YangMillsBpstInstantonLaw.lean` | 479 | none (core Lean) | 0 | 0 | 0 | 0 | 11 | 0 | 0 | 0 | 0 | 31 | 8 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (3s) |
| `YangMillsClosedSurfaceCanyonLaw.lean` | 617 | none (core Lean) | 0 | 0 | 0 | 0 | 32 | 0 | 0 | 0 | 0 | 44 | 23 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (2s) |
| `YangMillsCrossoverCanyonLaw.lean` | 656 | none (core Lean) | 0 | 0 | 0 | 0 | 24 | 0 | 0 | 0 | 0 | 41 | 14 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (3s) |
| `YangMillsMultiScaleRgTransferLaw.lean` | 691 | none (core Lean) | 0 | 0 | 0 | 0 | 16 | 0 | 0 | 0 | 0 | 45 | 9 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (3s) |
| `YangMillsSu2AuditAndSu3ParetoFrontierLaw.lean` | 806 | none (core Lean) | 0 | 0 | 0 | 0 | 20 | 0 | 0 | 0 | 0 | 21 | 21 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (9s) |
| `YangMillsSu3AdjointFrontierAndBypassBallsLaw.lean` | 1152 | none (core Lean) | 0 | 0 | 0 | 0 | 25 | 0 | 0 | 0 | 1 | 25 | 25 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (37s) |
| `YangMillsSu3ClosedSurfaceLaw.lean` | 642 | none (core Lean) | 0 | 0 | 0 | 0 | 34 | 0 | 0 | 0 | 0 | 45 | 24 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (2s) |
| `YangMillsSu3Gb101PflopClosure24GeVpLaw.lean` | 698 | none (core Lean) | 0 | 0 | 0 | 0 | 30 | 0 | 0 | 0 | 1 | 28 | 21 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (4s) |
| `YangMillsSu3Gb10Sm121ScalingLaw.lean` | 387 | none (core Lean) | 0 | 0 | 0 | 0 | 13 | 0 | 0 | 0 | 0 | 19 | 16 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (2s) |
| `YangMillsSu3GlueballSeriesAndL2ClusterLaw.lean` | 1246 | none (core Lean) | 0 | 0 | 0 | 0 | 34 | 0 | 0 | 0 | 0 | 37 | 28 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (24s) |
| `YangMillsSu3HighStats12OpGeVpScalingLaw.lean` | 673 | none (core Lean) | 0 | 0 | 0 | 0 | 30 | 0 | 0 | 0 | 1 | 25 | 19 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (3s) |
| `YangMillsSu3JointH1LeafFreeCanyonLaw.lean` | 1009 | none (core Lean) | 0 | 0 | 0 | 0 | 25 | 0 | 0 | 0 | 0 | 22 | 22 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (46s) |
| `YangMillsSu3MassGapLaw.lean` | 630 | none (core Lean) | 0 | 0 | 0 | 0 | 21 | 0 | 0 | 0 | 0 | 40 | 14 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (2s) |
| `YangMillsSu3StringTensionAndSharpClusterLaw.lean` | 1211 | none (core Lean) | 0 | 0 | 0 | 0 | 28 | 0 | 0 | 0 | 0 | 28 | 28 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (214s) |
| `YangMillsSu3SurfaceAuditAndClusterLaw.lean` | 948 | none (core Lean) | 0 | 0 | 0 | 0 | 36 | 0 | 0 | 0 | 0 | 45 | 28 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (7s) |
| `YangMillsSu3Z3AdjointAnd5OpParetoLaw.lean` | 939 | none (core Lean) | 0 | 0 | 0 | 0 | 20 | 0 | 0 | 0 | 1 | 20 | 20 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (79s) |
| `YangMillsSu3Z3SeamKraftSub10CanyonLaw.lean` | 717 | none (core Lean) | 0 | 0 | 0 | 0 | 22 | 0 | 0 | 0 | 0 | 20 | 20 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (36s) |
| `YangMillsSu3Z3TrialitySub20CanyonLaw.lean` | 747 | none (core Lean) | 0 | 0 | 0 | 0 | 22 | 0 | 0 | 0 | 0 | 20 | 20 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (14s) |
| `YangMillsUvAsymptoticFreedomLaw.lean` | 388 | none (core Lean) | 0 | 0 | 0 | 0 | 20 | 0 | 0 | 0 | 0 | 31 | 17 | (a) dominant; rest (b)/elementary Nat/Int/Rat lemmas; no YM objects | PASS (1s) |
| `su3_adjoint_rp_boundary/SU3AdjointReflectionPositivity.lean` | 2845 | Mathlib + MISSING local modules | 0 | 0 | 0 | 0 | 29 | 0 | 0 | 0 | 0 | 52 | 9 | (c) finite-lattice / abstract operator & polymer lemmas, many conditional; (b) for continuum/Clay statements | NOT_BUILDABLE (imports absent from repo) |
| `su3_adjoint_rp_boundary/SU3ThreeOpTransferGap.lean` | 2277 | Mathlib + MISSING local modules | 0 | 0 | 0 | 0 | 12 | 0 | 0 | 0 | 10 | 85 | 1 | (c) finite-lattice / abstract operator & polymer lemmas, many conditional; (b) for continuum/Clay statements | NOT_BUILDABLE (imports absent from repo) |
| `su3_large_field_peierls/SU3LargeFieldPeierls.lean` | 3350 | Mathlib + MISSING local modules | 0 | 0 | 0 | 0 | 24 | 0 | 0 | 0 | 1 | 76 | 2 | (c) finite-lattice / abstract operator & polymer lemmas, many conditional; (b) for continuum/Clay statements | NOT_BUILDABLE (imports absent from repo) |
| `su3_measure/FundamentalSU3.lean` | 770 | Mathlib + MISSING local modules | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 48 | 27 | (c) finite-lattice / abstract operator & polymer lemmas, many conditional; (b) for continuum/Clay statements | NOT_BUILDABLE (imports absent from repo) |
| `su3_measure/SU3HaarWeingarten.lean` | 581 | Mathlib + MISSING local modules | 0 | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 29 | 7 | (c) finite-lattice / abstract operator & polymer lemmas, many conditional; (b) for continuum/Clay statements | NOT_BUILDABLE (imports absent from repo) |
| `su3_measure/SU3LoopDensityAndGap.lean` | 1150 | Mathlib + MISSING local modules | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 23 | 1 | (c) finite-lattice / abstract operator & polymer lemmas, many conditional; (b) for continuum/Clay statements | NOT_BUILDABLE (imports absent from repo) |
| `su3_measure/SU3PlaquetteHilbert.lean` | 316 | Mathlib + MISSING local modules | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 15 | 0 | (c) finite-lattice / abstract operator & polymer lemmas, many conditional; (b) for continuum/Clay statements | NOT_BUILDABLE (imports absent from repo) |
| `su3_measure/SU3PlaquettePositivity.lean` | 287 | Mathlib + MISSING local modules | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 13 | 1 | (c) finite-lattice / abstract operator & polymer lemmas, many conditional; (b) for continuum/Clay statements | NOT_BUILDABLE (imports absent from repo) |
| `su3_measure/SU3PlaquetteTransfer.lean` | 530 | Mathlib + MISSING local modules | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 | 36 | 4 | (c) finite-lattice / abstract operator & polymer lemmas, many conditional; (b) for continuum/Clay statements | NOT_BUILDABLE (imports absent from repo) |
| `su3_measure/SU3PlaquetteVacuum.lean` | 571 | Mathlib + MISSING local modules | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 6 | 27 | 0 | (c) finite-lattice / abstract operator & polymer lemmas, many conditional; (b) for continuum/Clay statements | NOT_BUILDABLE (imports absent from repo) |
| `su3_measure/SU3StrongCouplingClustering.lean` | 2272 | Mathlib + MISSING local modules | 0 | 0 | 0 | 0 | 14 | 0 | 0 | 0 | 0 | 77 | 3 | (c) finite-lattice / abstract operator & polymer lemmas, many conditional; (b) for continuum/Clay statements | NOT_BUILDABLE (imports absent from repo) |
| `su3_sharp_5op_bridge/SU3BlockingAndContinuumBridge.lean` | 804 | Mathlib + MISSING local modules | 0 | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 1 | 41 | 1 | (c) finite-lattice / abstract operator & polymer lemmas, many conditional; (b) for continuum/Clay statements | NOT_BUILDABLE (imports absent from repo) |
| `su3_sharp_5op_bridge/SU3MultiLoopOpenBall.lean` | 3209 | Mathlib + MISSING local modules | 0 | 0 | 0 | 0 | 63 | 0 | 0 | 0 | 4 | 88 | 5 | (c) finite-lattice / abstract operator & polymer lemmas, many conditional; (b) for continuum/Clay statements | NOT_BUILDABLE (imports absent from repo) |
| `su3_sharp_5op_bridge/SU3SharpClusteringGap.lean` | 4272 | Mathlib + MISSING local modules | 0 | 0 | 0 | 0 | 22 | 0 | 0 | 0 | 4 | 84 | 6 | (c) finite-lattice / abstract operator & polymer lemmas, many conditional; (b) for continuum/Clay statements | NOT_BUILDABLE (imports absent from repo) |
| `su3_temporal_gauge_gap/SU3TemporalGaugeGap.lean` | 3558 | Mathlib + MISSING local modules | 0 | 0 | 0 | 0 | 7 | 0 | 0 | 0 | 9 | 100 | 3 | (c) finite-lattice / abstract operator & polymer lemmas, many conditional; (b) for continuum/Clay statements | NOT_BUILDABLE (imports absent from repo) |
| `su3_widened_temporal_gap/SU3WidenedTemporalGap.lean` | 4295 | Mathlib + MISSING local modules | 0 | 0 | 0 | 0 | 12 | 0 | 0 | 0 | 5 | 70 | 10 | (c) finite-lattice / abstract operator & polymer lemmas, many conditional; (b) for continuum/Clay statements | NOT_BUILDABLE (imports absent from repo) |
| `yang_su3_mathlib/SU3BalabanAveragedBlockSpin.lean` | 1107 | Mathlib + MISSING local modules | 0 | 0 | 0 | 0 | 12 | 0 | 0 | 0 | 0 | 35 | 4 | (c) finite-lattice / abstract operator & polymer lemmas, many conditional; (b) for continuum/Clay statements | NOT_BUILDABLE (imports absent from repo) |
| `yang_su3_mathlib/SU3BalabanBackgroundGaussian.lean` | 2339 | Mathlib + MISSING local modules | 0 | 0 | 0 | 0 | 17 | 0 | 0 | 0 | 0 | 75 | 7 | (c) finite-lattice / abstract operator & polymer lemmas, many conditional; (b) for continuum/Clay statements | NOT_BUILDABLE (imports absent from repo) |
| `yang_su3_mathlib/SU3BalabanBlockStep.lean` | 2286 | Mathlib + MISSING local modules | 0 | 0 | 0 | 0 | 248 | 0 | 0 | 0 | 0 | 90 | 11 | (c) finite-lattice / abstract operator & polymer lemmas, many conditional; (b) for continuum/Clay statements | NOT_BUILDABLE (imports absent from repo) |
| `yang_su3_mathlib/SU3BalabanBlockedMeasureLink.lean` | 2037 | Mathlib + MISSING local modules | 0 | 0 | 0 | 0 | 7 | 0 | 0 | 0 | 1 | 45 | 3 | (c) finite-lattice / abstract operator & polymer lemmas, many conditional; (b) for continuum/Clay statements | NOT_BUILDABLE (imports absent from repo) |
| `yang_su3_mathlib/SU3BalabanHaarJacobian.lean` | 2417 | Mathlib + MISSING local modules | 0 | 0 | 0 | 0 | 15 | 0 | 0 | 0 | 0 | 63 | 11 | (c) finite-lattice / abstract operator & polymer lemmas, many conditional; (b) for continuum/Clay statements | NOT_BUILDABLE (imports absent from repo) |
| `yang_su3_mathlib/SU3BalabanMultiStepInduct.lean` | 2636 | Mathlib + MISSING local modules | 0 | 0 | 0 | 0 | 71 | 0 | 0 | 0 | 0 | 105 | 3 | (c) finite-lattice / abstract operator & polymer lemmas, many conditional; (b) for continuum/Clay statements | NOT_BUILDABLE (imports absent from repo) |
| `yang_su3_mathlib/SU3BalabanMultiStepSymanzikMayer.lean` | 1742 | Mathlib + MISSING local modules | 0 | 0 | 0 | 0 | 29 | 0 | 0 | 0 | 0 | 44 | 6 | (c) finite-lattice / abstract operator & polymer lemmas, many conditional; (b) for continuum/Clay statements | NOT_BUILDABLE (imports absent from repo) |
| `yang_su3_mathlib/SU3BalabanNonGaussianQuarticBridge.lean` | 1123 | Mathlib + MISSING local modules | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 21 | 6 | (c) finite-lattice / abstract operator & polymer lemmas, many conditional; (b) for continuum/Clay statements | NOT_BUILDABLE (imports absent from repo) |
| `yang_su3_mathlib/SU3BalabanNonlinearEdgeMayerFactor.lean` | 3223 | Mathlib + MISSING local modules | 0 | 0 | 0 | 0 | 10 | 0 | 0 | 0 | 1 | 46 | 7 | (c) finite-lattice / abstract operator & polymer lemmas, many conditional; (b) for continuum/Clay statements | NOT_BUILDABLE (imports absent from repo) |
| `yang_su3_mathlib/SU3BalabanNonlocalCovSaddleMayer.lean` | 1203 | Mathlib + MISSING local modules | 0 | 0 | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 22 | 4 | (c) finite-lattice / abstract operator & polymer lemmas, many conditional; (b) for continuum/Clay statements | NOT_BUILDABLE (imports absent from repo) |
| `yang_su3_mathlib/SU3BalabanParityUVCollapse.lean` | 2213 | Mathlib + MISSING local modules | 0 | 0 | 0 | 0 | 8 | 0 | 0 | 0 | 0 | 31 | 4 | (c) finite-lattice / abstract operator & polymer lemmas, many conditional; (b) for continuum/Clay statements | NOT_BUILDABLE (imports absent from repo) |
| `yang_su3_mathlib/SU3BalabanPolymerLocalizedLFCluster.lean` | 2653 | Mathlib + MISSING local modules | 0 | 0 | 0 | 0 | 2 | 0 | 0 | 0 | 3 | 30 | 8 | (c) finite-lattice / abstract operator & polymer lemmas, many conditional; (b) for continuum/Clay statements | NOT_BUILDABLE (imports absent from repo) |
| `yang_su3_mathlib/SU3BalabanPolymerReblock.lean` | 1158 | Mathlib + MISSING local modules | 0 | 0 | 0 | 0 | 6 | 0 | 0 | 0 | 0 | 23 | 6 | (c) finite-lattice / abstract operator & polymer lemmas, many conditional; (b) for continuum/Clay statements | NOT_BUILDABLE (imports absent from repo) |
| `yang_su3_mathlib/SU3BalabanSaddleDetBoundaryMayer.lean` | 2103 | Mathlib + MISSING local modules | 0 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 50 | 8 | (c) finite-lattice / abstract operator & polymer lemmas, many conditional; (b) for continuum/Clay statements | NOT_BUILDABLE (imports absent from repo) |
| `yang_su3_mathlib/SU3BalabanSharpLiePeierls.lean` | 3274 | Mathlib + MISSING local modules | 0 | 0 | 0 | 0 | 77 | 0 | 0 | 0 | 2 | 76 | 21 | (c) finite-lattice / abstract operator & polymer lemmas, many conditional; (b) for continuum/Clay statements | NOT_BUILDABLE (imports absent from repo) |
| `yang_su3_mathlib/SU3BalabanSharpUVCollapse.lean` | 2931 | Mathlib + MISSING local modules | 0 | 0 | 0 | 0 | 33 | 0 | 0 | 0 | 4 | 33 | 12 | (c) finite-lattice / abstract operator & polymer lemmas, many conditional; (b) for continuum/Clay statements | NOT_BUILDABLE (imports absent from repo) |
| `yang_su3_mathlib/SU3BalabanSmallFieldBridgeDischarge.lean` | 1867 | Mathlib + MISSING local modules | 0 | 0 | 0 | 0 | 12 | 0 | 0 | 0 | 1 | 27 | 5 | (c) finite-lattice / abstract operator & polymer lemmas, many conditional; (b) for continuum/Clay statements | NOT_BUILDABLE (imports absent from repo) |
| `yang_su3_mathlib/SU3BalabanSub100UVCollapse.lean` | 10856 | Mathlib + MISSING local modules | 0 | 0 | 0 | 0 | 222 | 0 | 0 | 0 | 65 | 195 | 98 | (c) finite-lattice / abstract operator & polymer lemmas, many conditional; (b) for continuum/Clay statements | NOT_BUILDABLE (imports absent from repo) |
| `yang_su3_mathlib/SU3BalabanSub10kUVCollapse.lean` | 4383 | Mathlib + MISSING local modules | 0 | 0 | 0 | 0 | 39 | 0 | 0 | 0 | 20 | 75 | 32 | (c) finite-lattice / abstract operator & polymer lemmas, many conditional; (b) for continuum/Clay statements | NOT_BUILDABLE (imports absent from repo) |
| `yang_su3_mathlib/SU3BalabanSub1kUVCollapse.lean` | 5994 | Mathlib + MISSING local modules | 0 | 0 | 0 | 0 | 39 | 0 | 0 | 0 | 22 | 81 | 31 | (c) finite-lattice / abstract operator & polymer lemmas, many conditional; (b) for continuum/Clay statements | NOT_BUILDABLE (imports absent from repo) |
| `yang_su3_mathlib/SU3BalabanSub20FPClosure.lean` | 985 | Mathlib + MISSING local modules | 0 | 0 | 0 | 0 | 5 | 0 | 0 | 0 | 0 | 24 | 9 | (c) finite-lattice / abstract operator & polymer lemmas, many conditional; (b) for continuum/Clay statements | NOT_BUILDABLE (imports absent from repo) |
| `yang_su3_mathlib/SU3BalabanSub250UVCollapse.lean` | 6484 | Mathlib + MISSING local modules | 0 | 0 | 0 | 0 | 259 | 0 | 0 | 0 | 14 | 194 | 118 | (c) finite-lattice / abstract operator & polymer lemmas, many conditional; (b) for continuum/Clay statements | NOT_BUILDABLE (imports absent from repo) |
| `yang_su3_mathlib/SU3BalabanTwoLoopUVBridge.lean` | 2344 | Mathlib + MISSING local modules | 0 | 0 | 0 | 0 | 11 | 0 | 0 | 0 | 5 | 38 | 15 | (c) finite-lattice / abstract operator & polymer lemmas, many conditional; (b) for continuum/Clay statements | NOT_BUILDABLE (imports absent from repo) |
| `yang_su3_mathlib/SU3BalabanUnconditionalChromaticPeierls.lean` | 2464 | Mathlib + MISSING local modules | 0 | 0 | 0 | 0 | 5 | 0 | 0 | 0 | 0 | 44 | 6 | (c) finite-lattice / abstract operator & polymer lemmas, many conditional; (b) for continuum/Clay statements | NOT_BUILDABLE (imports absent from repo) |
| `yang_su3_mathlib/SU3BalabanVolumeUniformMayerReexpansion.lean` | 3303 | Mathlib + MISSING local modules | 0 | 0 | 0 | 0 | 5 | 0 | 0 | 0 | 2 | 52 | 6 | (c) finite-lattice / abstract operator & polymer lemmas, many conditional; (b) for continuum/Clay statements | NOT_BUILDABLE (imports absent from repo) |
| `yang_su3_mathlib/SU3BlockDSW1Gap.lean` | 6452 | Mathlib + MISSING local modules | 0 | 0 | 0 | 0 | 68 | 0 | 0 | 0 | 8 | 140 | 15 | (c) finite-lattice / abstract operator & polymer lemmas, many conditional; (b) for continuum/Clay statements | NOT_BUILDABLE (imports absent from repo) |
| `yang_su3_mathlib/SU3CasimirW1TightGap.lean` | 12211 | Mathlib + MISSING local modules | 0 | 0 | 0 | 0 | 70 | 0 | 0 | 0 | 14 | 273 | 46 | (c) finite-lattice / abstract operator & polymer lemmas, many conditional; (b) for continuum/Clay statements | NOT_BUILDABLE (imports absent from repo) |
| `yang_su3_mathlib/SU3ContinuumOSMassGapBridge.lean` | 648 | Mathlib + MISSING local modules | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 27 | 2 | (c) finite-lattice / abstract operator & polymer lemmas, many conditional; (b) for continuum/Clay statements | NOT_BUILDABLE (imports absent from repo) |
| `yang_su3_mathlib/SU3MakeenkoMigdalCerts.lean` | 2040 | Mathlib only | 0 | 0 | 0 | 0 | 48 | 0 | 0 | 0 | 1 | 71 | 9 | (c) elementary real/matrix inequalities or SOS certificate arithmetic; no YM measure | PASS (41s) |
| `yang_su3_mathlib/SU3MakeenkoMigdalM3Certs.lean` | 1673 | Mathlib only | 0 | 0 | 0 | 0 | 432 | 0 | 0 | 0 | 1 | 108 | 6 | (c) elementary real/matrix inequalities or SOS certificate arithmetic; no YM measure | PASS (221s) |
| `yang_su3_mathlib/SU3MakeenkoMigdalM3Core.lean` | 5439 | Mathlib + MISSING local modules | 0 | 0 | 0 | 0 | 83 | 0 | 0 | 0 | 1 | 88 | 9 | (c) finite-lattice / abstract operator & polymer lemmas, many conditional; (b) for continuum/Clay statements | NOT_BUILDABLE (imports absent from repo) |
| `yang_su3_mathlib/SU3MakeenkoMigdalM3Depth2.lean` | 4944 | Mathlib + MISSING local modules | 0 | 0 | 0 | 0 | 79 | 0 | 0 | 0 | 1 | 104 | 21 | (c) finite-lattice / abstract operator & polymer lemmas, many conditional; (b) for continuum/Clay statements | NOT_BUILDABLE (imports absent from repo) |
| `yang_su3_mathlib/SU3MakeenkoMigdalM3Mathlib.lean` | 2489 | Mathlib + MISSING local modules | 0 | 0 | 0 | 0 | 196 | 0 | 0 | 0 | 1 | 45 | 14 | (c) finite-lattice / abstract operator & polymer lemmas, many conditional; (b) for continuum/Clay statements | NOT_BUILDABLE (imports absent from repo) |
| `yang_su3_mathlib/SU3MakeenkoMigdalMathlib.lean` | 7207 | Mathlib + MISSING local modules | 0 | 0 | 0 | 0 | 236 | 0 | 0 | 0 | 7 | 181 | 14 | (c) finite-lattice / abstract operator & polymer lemmas, many conditional; (b) for continuum/Clay statements | NOT_BUILDABLE (imports absent from repo) |
| `yang_su3_mathlib/SU3NonzeroPolymerHandoff.lean` | 2323 | Mathlib + MISSING local modules | 0 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 1 | 37 | 5 | (c) finite-lattice / abstract operator & polymer lemmas, many conditional; (b) for continuum/Clay statements | NOT_BUILDABLE (imports absent from repo) |
| `yang_su3_mathlib/SU3OperatorGapBridge.lean` | 4396 | Mathlib + MISSING local modules | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 4 | 118 | 3 | (c) finite-lattice / abstract operator & polymer lemmas, many conditional; (b) for continuum/Clay statements | NOT_BUILDABLE (imports absent from repo) |
| `yang_su3_mathlib/SU3PlaquetteCubeKnabeBridge.lean` | 2354 | Mathlib + MISSING local modules | 0 | 0 | 0 | 0 | 25 | 0 | 0 | 0 | 1 | 49 | 9 | (c) finite-lattice / abstract operator & polymer lemmas, many conditional; (b) for continuum/Clay statements | NOT_BUILDABLE (imports absent from repo) |
| `yang_su3_mathlib/SU3PolymerOrW1Gap.lean` | 4031 | Mathlib + MISSING local modules | 0 | 0 | 0 | 0 | 12 | 0 | 0 | 0 | 6 | 106 | 10 | (c) finite-lattice / abstract operator & polymer lemmas, many conditional; (b) for continuum/Clay statements | NOT_BUILDABLE (imports absent from repo) |

## 9. Conclusion

1. **The Clay problem is not proved.** No file constructs a continuum Yang–Mills measure or Wightman/OS theory on R^4 for SU(3) or any compact simple G. No theorem concludes `HasRelativisticMassGap` (or any mass gap) for a theory the file itself constructs.
   - The flagship Module #55 theorem (`SU3ContinuumOSMassGapBridge.lean:314`) and the "Clay Millennium master reduction" (`:483`) take the continuum theory, correlator convergence and physical-scale survival as hypotheses (class b).
   - The master theorem's "IR pillar" conjunct is a rational inequality between literals (class a).
2. **No genuine intermediate continuum result.** Nothing here gives a uniform-in-spacing lattice gap, a constructed continuum limit, OS positivity of limiting Schwinger functions, or a Balaban-type RG bound derived from the YM measure.
   - The "Balaban/UV closure" results are about abstract polymer models with *assumed* activity bounds, plus scalar recursions.
   - The "Wave 1 [0, 1.056]" lattice gap is conditional on the assumed numeric local-gap hypotheses `hsp_gap`/`htmp_corr`. The paper's word "unconditional" for it is not supported by the Lean statement.
3. **What is genuine (class c):**
   - A Mathlib formalization of finite-volume 4D SU(3) Wilson lattice gauge theory: the SU(3) subgroup, su(3) simplicity, Haar measure, transfer operator on L².
   - Abstract Knabe and cluster-expansion lemmas.
   - Claimed strong-coupling (β ≤ 0.451/0.467) uniform-in-L transfer-matrix gap theorems (`SU3OperatorGapBridge.lean:496`, `:509`). This is a classical, known regime, far from the continuum limit.
   - Crucially, none of these can be compiled from this repository, because nine imported modules are missing.
4. **The 137 core-Lean "Law"/"Companion" files are not evidence about Yang–Mills.** They compile (135 of 137 checked PASS), but what they verify is literal arithmetic and elementary lemmas about toy formulas whose names borrow physics vocabulary. Examples: "glueball mass gap" = `0 < 4*(75-5)`; "reflection positivity" = Σ w·x² ≥ 0.
5. **Hygiene:** there are no `sorry`, `axiom`, `native_decide`, `opaque`, `implemented_by` or `unsafe` anywhere in `proofs/`. One Mathlib file (`SU3StarCell56D.lean`) fails to build under the pinned toolchain. The paper cites Lean 4.32.0, but the repo pins v4.36.0. The files themselves concede the problem is open (e.g. `neg_ctrl_08_*`, and the header comments of `YangMillsSu3MassGapLaw.lean:19-20`, `YangMillsMultiScaleRgTransferLaw.lean:18-20` and `YangMillsUvAsymptoticFreedomLaw.lean:17-19`).
