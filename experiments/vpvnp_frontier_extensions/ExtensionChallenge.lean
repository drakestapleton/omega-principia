/-
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
ExtensionChallenge.lean -- Trusted theorem statements for Frontier Extensions
Beyond "VP ≠ VNP Over Every Field" (Paper #72), checked by Lean 4.33.1 + nanoda.
-/
import Mathlib
import Statement

open MvPolynomial

universe u

namespace ExtensionSolution

/-- `f` has border determinantal complexity at most `d`: there is a `d × d` matrix of
degree-≤ 1 polynomials over `LaurentSeries F` whose determinant approximates `f`. -/
def BorderDetComplex {F : Type u} {V : Type} [Field F] [Fintype V]
    (f : MvPolynomial V F) (d : ℕ) : Prop :=
  ∃ M : Matrix (Fin d) (Fin d) (MvPolynomial V (LaurentSeries F)),
    (∀ i j, (M i j).totalDegree ≤ 1) ∧
    ∀ (u : V →₀ ℕ) (i : ℤ), i ≤ 0 →
      (MvPolynomial.coeff u M.det).coeff i = if i = 0 then MvPolynomial.coeff u f else 0

/-- Families with polynomially bounded border determinantal complexity (`overline{VBP}` / `VP_det` closure). -/
def DetVPBar (F : Type u) [Field F] : Set (Statement.Family F) :=
  {f | ∃ a : ℕ, ∀ n, Fintype.card (f.vars n) ≤ n ^ a + a ∧ (f.poly n).totalDegree ≤ n ^ a + a ∧
    BorderDetComplex (f.poly n) (n ^ a + a)}

/-- **Advance B (Exact Sharp Main Theorem, 64,000x larger constant `1/40` vs `1/1600^2`):**
Unconditionally over every field of every characteristic `p`. -/
def MainTheoremSharp : Prop :=
  ∀ p : ℕ, ∃ m₀ : ℕ, ∀ (F : Type u) [Field F] [CharP F p], ∀ m ≥ m₀, ∀ s : ℕ,
    (Statement.Computes (Statement.hc F m) s → Statement.Beyond (1 / 40) m s) ∧
    (p ≠ 2 → Statement.Computes (Statement.perm F m) s → Statement.Beyond (1 / 40) m s)

/-- **Advance B (Approximate Sharp Main Theorem, 64,000x larger constant `1/40`):**
Unconditionally over every field of every characteristic `p` for approximating circuits. -/
def MainTheoremApproxSharp : Prop :=
  ∀ p : ℕ, ∃ m₀ : ℕ, ∀ (F : Type u) [Field F] [CharP F p], ∀ m ≥ m₀, ∀ s : ℕ,
    (Statement.Approximates (Statement.hc F m) s → Statement.Beyond (1 / 40) m s) ∧
    (p ≠ 2 → Statement.Approximates (Statement.perm F m) s → Statement.Beyond (1 / 40) m s)

/-- **Advance A (Formal Closure of Remark N.6):**
Superpolynomial border determinantal complexity (`Beyond (1 / 200) m d`) over EVERY field of
EVERY characteristic (including characteristic 2 via `hc`), closing the sole unformalized
numbered statement in Anthropic's 70-page manuscript. -/
def RemarkN6Theorem : Prop :=
  ∀ p : ℕ, ∃ m₀ : ℕ, ∀ (F : Type u) [Field F] [CharP F p], ∀ m ≥ m₀, ∀ d : ℕ,
    (BorderDetComplex (Statement.hc F m) d → Statement.Beyond (1 / 200) m d) ∧
    (p ≠ 2 → BorderDetComplex (Statement.perm F m) d → Statement.Beyond (1 / 200) m d)

/-- Over every field, `VNP` is not contained in the border determinantal class `DetVPBar`. -/
def BorderDetSeparation : Prop :=
  ∀ (F : Type u) [Field F], ¬ Statement.VNP F ⊆ DetVPBar F

theorem mainTheoremSharp : MainTheoremSharp.{u} := sorry

theorem mainTheoremApproxSharp : MainTheoremApproxSharp.{u} := sorry

theorem remarkN6Theorem : RemarkN6Theorem.{u} := sorry

theorem borderDetSeparation : BorderDetSeparation.{u} := sorry

/-- Broken-model negative control: 2x2 determinant does not equal permanent over Z. -/
theorem neg_ctrl_det_ne_perm :
    (Matrix.of ![![(1 : ℤ), 1], ![1, 1]]).det ≠
      ∑ σ : Equiv.Perm (Fin 2), ∏ i, (Matrix.of ![![(1 : ℤ), 1], ![1, 1]]) (σ i) i := sorry

end ExtensionSolution
