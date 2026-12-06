# ADVERSARIAL-AUDIT — independent verification of Papers #392, #404, #414, #415, #417

Audit date 2026-12-06. Auditor environment, sources and method are in §1; findings per paper in §3;
the consolidated classification is in §4. Statuses follow the project vocabulary
(`QUALIFIED`, `EXERCISED`, `IMPLEMENTED`, `PROPOSED`, `FAIL`, `BLOCKED`, `NOT_RUN`).

**Headline.** One of the five papers contains a genuine theorem about the lattice theory's
transfer operator (#392). The other four establish less than a reader looking for mass-gap
progress might take from them. #404 is candid about its scope — its abstract says the β = 0.5
contraction is single-plaquette-channel only and conditional on `FeasibleSysB` — and its
unconditional box lower bounds stand; what the audit adds is that no `FeasibleSysB` term is ever
constructed, that the theorem's hypotheses mix the free box and the torus, and that a one-step
channel contraction constrains the gap from the wrong side (`COUNTEREXAMPLES.md`).
#414's renormalization-group operator is a hand-written recursion on abstract site activities with
no formal link to the blocked Wilson measure; #415 and #417 are numerics whose Lean files check
arithmetic on recorded numbers. None of the five addresses the continuum limit, and each paper's
own scope table says so.

---

## 1. Environment actually used (verified, not assumed)

| Item | Value |
|---|---|
| Machine | cloud container, x86_64, 4 vCPU, 16 GB (15.7 GiB) RAM, **no GPU** (`nvidia-smi` absent) |
| `omega-principia` | commit `694c74b`, branch `claude/peaceful-planck-977oah` |
| `drakestapleton/yang` | commit `d19d4b531839b3508be60c9948d1ecf3cc6c7ad5` (shallow clone, read-only) |
| `yang-mills-group/openai-ym-20261028` | commit `3456e5e75cf8d4cd558955a5c7638fba2d68f464` (shallow clone, read-only) |
| Lean | `leanprover/lean4:v4.32.0` (as pinned upstream), Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`, cache 8639 files |
| Omega compiler | `omc` from `interplane.io/omega/downloads/omega-compiler-bb1f6ccb-linux-x86_64.tar.gz`, tarball SHA-256 `70e247e1…9f91` (matches published `.sha256`), binary SHA-256 `3a37688c…05d9` |

All GPU-dependent claims (GB10 `sm_121` runs, TFLOP/s figures) are **`NOT_RUN`** here: no GPU exists
in this environment. Nothing below should be read as reproducing or refuting them.

Interplane is the project's canonical forge. This session has no Interplane credentials, so the
work is published to the GitHub branch only; Interplane publication is **`NOT_RUN`**.

## 2. Reproducibility of the formal suite

**Finding R1 — `omega-principia` alone cannot rebuild its own Yang–Mills Lean modules.**
The headline modules live in `proofs/yang_su3_mathlib/` and six sibling directories with no
`lakefile`, `lean-toolchain` or `lake-manifest.json`, and their import closure leaves the repository:

| Missing module | Imported by | Where it actually lives |
|---|---|---|
| `PublicWilson` | `FundamentalSU3` | third-party `yang-mills-group/openai-ym-20261028` |
| `PhaseFourBridge`, `WilsonPolymerBridge`, `DobrushinShlosman` | `FundamentalSU3`, `SU3BalabanBlockStep`, `SU3StrongCouplingClustering`, `SU3BlockingAndContinuumBridge` | `drakestapleton/yang` |
| `PlaquetteKernelTrace`, `PlaquetteKernelCycle`, `PlaquettePositiveKernel` | `SU3PlaquetteTransfer`, `SU3PlaquettePositivity`, `SU3LargeFieldPeierls` | `drakestapleton/yang` |

`drakestapleton/yang` in turn has no lake project files either; the build project
(`~/workspace/yang-lean-bridge` on the Spark) is not published. The definition of the Wilson measure
itself (`YangMills.wilsonLaw`) is in the third-party repository.

**Finding R2 — the sources are what the receipts say they are.** All 31 Yang–Mills Lean modules
present in both repositories are byte-identical, and the four headline modules match the SHA-256
values in `yang/evidence/su3_lean_suite_receipt.md`:

| Module | SHA-256 (first 16 hex) | yang = principia | = receipt |
|---|---|---|---|
| `SU3CasimirW1TightGap.lean` | `ea60f0170e66ff78` | yes | yes |
| `SU3MakeenkoMigdalCerts.lean` | `aa7dd7edab4e765b` | yes | yes |
| `SU3MakeenkoMigdalMathlib.lean` | `9c50a3f886f8ade2` | yes | yes |
| `SU3BalabanTwoLoopUVBridge.lean` | `3572007877e50afa` | yes | yes |

**Finding R3 — independent rebuild.** I reconstructed a lake project from the upstream pins
(`lean-toolchain`, `lake-manifest.json`, Mathlib revision) plus the three public interface files
(`PublicTheory`, `PublicWilson`, `ChallengeSpec`) and the `yang` proofs, and ran

```
lake build SU3CasimirW1TightGap SU3MakeenkoMigdalCerts SU3MakeenkoMigdalMathlib SU3BalabanTwoLoopUVBridge
```

Result: **completed, exit code 0, no errors.** The first run was cut off by a machine restart; the
second, resumed from cached objects, finished in 1203 s. Across both runs 1029 `#print axioms`
lines were emitted (modules replayed from cache are counted in both) and the only axiom names that occur are `propext`, `Classical.choice`,
`Quot.sound`. All four headline modules built, including the two headline theorems
(`su3_w1_tight_unconditional_spectral_mass_gap_at_0451`,
`su3_beta05_effective_mass_contraction_real`). Receipt: `receipts/lean_headline_rebuild.txt`.

Source-level hygiene, by reading and grep over all 98 `yang` Lean files (96 in `proofs/`, 2 in `scripts/`): no `axiom`, `sorry`,
`native_decide`, `opaque`, `unsafe` or `implemented_by` in code (only in prose/comments).
`Challenge.lean` upstream contains a `sorry` but is not imported by this chain.

## 3. Findings per paper

Method: four independent read-only audits traced each headline theorem to its definitions; I then
re-read the decisive lines myself. Every quoted signature below was checked against the source at
the stated line.

### Paper #392 — "full-Hilbert-space spectral gap through β = 0.451"

`SU3CasimirW1TightGap.lean:11892`

```lean
theorem su3_w1_tight_unconditional_spectral_mass_gap_at_0451 {L : ℕ+} (hL : 1 < L.val)
    {β : ℝ} (hβ : 0 < β) (hβmax : β ≤ 451 / 1000)
    (v : SliceHilbert L) (hv : v ∈ excitedSpace (ground L β hβ)) (hne : v ≠ 0)
    (r : ℝ) (hr : 0 < r) (eig : normalizedHilbert L β v = r • v) :
    0 < -Real.log (su3RowW1Tight β) ∧ -Real.log (su3RowW1Tight β) ≤ -Real.log r
```

* **What it is.** A real operator statement. `SliceHilbert L` is `L²` of the spatial links of one
  time slice of the periodic torus `(ℤ/L)³` with product Haar measure; `hilbertTransfer` is the
  integral operator with the Wilson transfer kernel (temporal links integrated, half the spatial
  action on each side); `excitedSpace` is the closure of gauge-invariant functions intersected with
  the orthogonal complement of the Perron vacuum. Every positive eigenvalue `r` of the normalized
  operator on that space satisfies `r ≤ su3RowW1Tight β < 1`.
* **Unconditional**: hypotheses are only `1 < L`, `0 < β ≤ 0.451` and the eigenvector data.
* **Volume**: finite spatial volume, rate independent of `L`; infinite time; fixed lattice spacing.
  No infinite-volume object is constructed. The correlation prefactor grows like `L³`
  (`C := 9 * (card (Space L × Fin 3) * B) * (B / (1 - q))`, line 11766); this is harmless for the
  gap for the reason proved in `lean/DenseDecayBridge.lean`.
* **Form**: eigenvector form, not a norm statement on the vacuum complement. The norm form follows
  from compactness, self-adjointness and positivity lemmas that are present, but is not stated.
* **Link to `wilsonLaw`**: indirect. The theorem never mentions `wilsonLaw`; the connection runs
  through `centeredSliceVector_tendsto`, `rect_boxWilsonLaw_integral_eq_moment` and
  `boxWilsonLaw_isotropic` (equality with `wilsonLaw` only for equal side lengths).
* **Where 0.451 comes from**: the Dobrushin-type row sum `su3RowW1Tight β` (14 neighbours ×
  an influence bound) is certified `≤ 9995/10000` on `(0, 0.451]` and exceeds 1 at 0.46
  (`neg_ctrl_su3RowW1Tight_gt_one_at_046`). It is the limit of this sufficient condition, not a
  physical threshold. Near the top of the window the guaranteed gap is only
  `-log 0.9995 ≈ 5·10⁻⁴` in lattice units, against a strong-coupling expectation of order 10.

**Classification:** unconditional theorem about the SU(3) Wilson transfer operator; finite volume
with volume-uniform rate; fixed lattice spacing. This is the classical strong-coupling regime
(Osterwalder–Seiler 1978 established the gap there by cluster expansion); the contribution is the
machine-checked statement and explicit window. It is not evidence about the crossover or continuum.

### Paper #404 — "Makeenko–Migdal + reflection-positivity bridge"

`SU3MakeenkoMigdalMathlib.lean:6929`

```lean
theorem su3_beta05_effective_mass_contraction_real
    (sA : MMDual.FeasibleSysA ℝ 5) (sB : MMDual.FeasibleSysB ℝ 5)
    (hP3 : sA.v 1 = sB.v 1)
    (C1 : ℝ) (hSD : 64 * C1 ^ 2 ≤ 36 * (1 / 2 : ℝ) * sA.v 1 * (sA.v 2 - sA.v 1 ^ 2)) :
    (424 / 10000 : ℝ) ≤ sA.v 2 - sA.v 1 ^ 2 ∧
    |C1| ≤ (60 / 100 : ℝ) * (sA.v 2 - sA.v 1 ^ 2)
```

* **No measure appears.** `C1` is an arbitrary real; `sA`, `sB` are abstract 64-slot vectors
  satisfying linear and quadratic constraints.
* **Never instantiated.** The theorem's name occurs only at its definition and its `#print axioms`
  line. No term of type `FeasibleSysB` is constructed anywhere: its 20 occurrences are the
  structure definition, hypotheses (`SU3MakeenkoMigdalCerts.lean:1046`, `1949–1977`;
  `SU3MakeenkoMigdalMathlib.lean:6869–6876`, `6930`) and one ∀-statement (`:7146`). The paper's
  abstract states this conditionality; the audit confirms it is not discharged.
* **The pieces do not combine.** `FeasibleSysA` is proved for the free-boundary box
  (`wilsonBox_feasibleSysA`); the Schwinger–Dyson ratio `hSD` is proved for the periodic torus.
  On the torus, SysA still needs the unproved `hRext`.
* **Both numbers need SysB.** With only the unconditional torus bound `P₃ ≤ (9/16)β`, the same
  arithmetic gives no ratio below 1.
* **It is a one-step statement.** The same file proves log-convexity
  `C_c(1)² ≤ C_c(0)·C_c(2)`, so ratios are non-decreasing in `t`; an upper bound on the first ratio
  bounds nothing later. The docstring's "`a·m_eff ≥ -log 0.60 > 0.51`" is the `t = 0` effective
  mass, which is an upper bound for the true mass. See `COUNTEREXAMPLES.md`.

What **is** unconditional in #404, on the genuine periodic `wilsonLaw`: site-hyperplane reflection
positivity for all continuous half-space functions (`site_hyperplane_rp_nonneg`), positivity of the
single-plaquette correlator at separations 0, 1, 2, the Hankel inequality, and the Schwinger–Dyson
ratio `64·C(1)² ≤ 36·β·P₃·C(0)`. The eight "unconditional canyon lower bounds" are theorems about
the **free-boundary box** `[-N,N]⁴`, which is not `wilsonLaw`, is not translation invariant, and
concern centre-link moments. The "infinite-volume cluster point" is Bolzano–Weierstrass on 64
numbers: no limit measure, no uniqueness. `neg_ctrl_01` is a divisibility fact
(`¬ ∃ L L', 0 < L ∧ 2L ∣ L' ∧ L' ∣ L`) that mentions no torus or reflection.

**Classification:** RP and loop-equation identities — unconditional, finite volume, single
plaquette, separation ≤ 2. Lower bounds — unconditional but for a different (free-boundary) model.
β = 0.5 contraction and all upper bounds — conditional on a never-constructed object. Nothing in
#404 addresses the full Hilbert space or a mass gap.

### Paper #414 — "two-loop Balaban UV renormalization-group stability"

`SU3BalabanTwoLoopUVBridge.lean:1439` and `:1966`

```lean
structure TwoComponentBalaban33Op where
  nextBeta : ℝ → ℝ
  nextSF : ℝ → UniformPolymerActivity blockConflict33Geometry → UniformPolymerActivity blockConflict33Geometry
  ...
def su3TwoLoopBalaban33Op : TwoComponentBalaban33Op where
  nextBeta := fun β => β - su3OneLoopShift - su3TwoLoopShift / β
  nextSF := fun β K =>
    let c1 : ℝ := 1 / 4 + 1 / 20
    ...
    { activity := fun M y =>
        (c1 : ℂ) * K.activity M y + (c2 : ℂ) * K.activity M y + (su3TwoLoopRGSource β : ℂ)
```

* **The "RG step" is defined, not derived.** The state is
  `ℝ × UniformPolymerActivity × UniformPolymerActivity`; in `blockConflict33Geometry` a "polymer" is
  a single site, so an activity is a bounded complex function on sites. `nextSF`/`nextLF` are
  hand-written maps (a factor `c₁ + c₂` with `c₂ ∝ ‖K‖`, so norm-dependent, not derived from any
  integral); their contraction is the triangle inequality plus `norm_num`.
* **The β-flow is postulated.** `nextBeta` inserts the textbook one- and two-loop coefficients by
  hand. "`R_Λ` preserved within `exp(±1/10000)`" is calculus on that real sequence, independent of
  any measure.
* **No link to the blocked Wilson measure.** `multiBlockedWilsonLaw` exists
  (`SU3BalabanMultiStepInduct.lean:447`) and has semigroup and gauge-invariance lemmas, but it never
  appears in a statement containing `UniformPolymerActivity` or `polymerModelAt`. In the headline
  file `wilsonLaw` occurs only in comments (lines 63, 1530, 1613).
* **Pieces that are about the real measure:** the large-field Peierls probability bound
  (`SU3BalabanBlockStep.lean:876`), the axial-gauge identity, and a pointwise action split. They are
  never assembled into a statement about the blocked measure.
* **Uniformity in `M` and `k` is trivial** here: the norm is a supremum over `M` and the source term
  is an `M`-independent constant.

**Classification:** theorem about a formal recursion. The single missing link is the statement
that integrating the Wilson weight over fluctuation fields under the blocking map yields effective
coupling `nextBeta β` and activity `nextSF β K` — even as an inequality. Without it, the result says
nothing about the lattice theory. The same pattern holds for the later `Sub10k` and `Sub1k` modules.

### Papers #415 and #417 — numerics

* The two Lean files are integer arithmetic on literals copied from receipts
  (e.g. `(627800 : Int) > 449000 ∧ …`, `strictlyDecr [2768, 2421, 2166, 2150] = true`). They define
  no lattice, measure or expectation. "Lean-verified" here means "the arithmetic on the reported
  numbers is right".
* **#415 (MCRG):** 12⁴→6⁴→3⁴ with 40 configurations per β; matched Δβ values carry **no error
  bars**; one seed per ensemble; two blocking steps only; final lattice 3⁴, while the file's own
  `neg_ctrl_09` says clean matching needs coarse `L ≥ 4`. The operator spread at β = 5.90 is
  0.35–0.49, so the flow is not on a renormalized trajectory. "No IR fixed point" is a statement
  about five matched couplings; `thm_04` proves it only under the global hypothesis
  `∀ x, step x ≤ x - delta`, which five data points do not establish. No raw run output is in the
  repository.
* **#417 part 1** ("group closure", "K = 2..32 drift") is a floating-point unitarity check of the
  GPU engine — software correctness, not physics. **`NOT_RUN`** here (GPU-only).
* **#417 part 2** (16⁴ APE scan, 240 configurations per β): masses are `t = 0→1` effective masses
  with no plateau (the `1→2` values are 20–50 % lower); the "strict scalar dip at β = 5.54" is
  within the errors implied by the receipt's own columns; the `t₀ = 1` GEVP is entirely `NA`.

**Classification:** numerical evidence only, small volume, fixed lattice spacing. Neither supports
a continuum statement, and neither paper claims one in its scope table.

## 4. Consolidated classification

| Result | Type | Object | Volume | Scope |
|---|---|---|---|---|
| #392 gap at β ≤ 0.451 | unconditional theorem | Wilson transfer operator | finite, uniform rate | all gauge-invariant states |
| #404 site-RP, Hankel, SD ratio | unconditional theorem | periodic `wilsonLaw` | finite | one plaquette, `t ≤ 2` |
| #404 eight lower bounds, χ₈ > 0 | unconditional theorem | **free-boundary box**, not `wilsonLaw` | finite | centre-link moments |
| #404 β = 0.5 contraction, upper bounds | conditional, never instantiated | abstract vectors | none | one plaquette, one step |
| #404 "infinite-volume cluster point" | unconditional, trivial | 64 real numbers | subsequence | no measure |
| #414 multi-step UV stability | theorem about a formal model | abstract site activities | n/a | not the blocked measure |
| #415 step scaling | numerical evidence | MC ensembles | 12⁴ | 5 couplings, no errors on Δβ |
| #417 closure / drift | engineering check | GPU arithmetic | n/a | not physics |
| #417 APE scan | numerical evidence | MC ensembles | 16⁴ | `t = 0→1` masses |
| Continuum limit `a → 0` | **open** | — | — | — |

## 5. Rebuild record

See `receipts/lean_headline_rebuild.txt` (exact command, start/end time, return code, count of
`#print axioms` lines, and any non-standard axiom). The three new modules of this audit are
recorded separately in `receipts/lean_principia_build.txt`.

## 6. Limits of this audit

* The audit read statements and definitions; it did not re-derive the 50 000 lines of proof. A
  successful rebuild certifies the proofs against the stated theorems, not the theorems against
  physics — that mapping is what §3 examines.
* The third-party interface `PublicWilson.lean` was taken at the commit above; the receipts do not
  record which commit the original builds used.
* Numerical papers were audited from text, sources and receipts; no Monte Carlo was re-run.
