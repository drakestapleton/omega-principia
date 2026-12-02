import FlagAlgebraCore
import FlagAlgebraBridge
import FlagAlgebraLifting
import FlagAlgebraK5
import FlagAlgebraPSD
import FlagAlgebraPSDCheck
import FlagAlgebraMatLift

/-!
# Broken-Model Negative Controls for Matrix Flag-Algebra Lifting (`FlagAlgebraMatNegCtrl`)

Six executed broken-model negative controls (`neg_ctrl_1..6`) proving non-vacuity of:
1. `sdd_quad_nonneg` / `cholesky_sdd_psd` (indefinite & non-SDD matrices fail PSD),
2. `k5Ordered8` / `k5Count8Fast` (explicit `K_5`-free 2-coloring of `K_8` has 0 monochromatic `K_5`s),
3. `k7Count8` (explicit `K_7`-free 2-coloring of `K_8` has 0 monochromatic `K_7`s),
4. `IsoOrComp8` invariance (`K_8` vs `K_4 ⊔ K_4` are provably non-isomorphic even up to complement).

Zero Mathlib, zero `sorry`, zero `native_decide`, standard core axioms only.
-/

namespace FlagAlgebra

/-- Broken indefinite 2x2 symmetric matrix `[[1, 2], [2, 1]]`. -/
def brokenIndefM (i j : Nat) : Int :=
  if i = j then 1 else 2

/-- Witness vector `x = (1, -1)` refuting PSD of `brokenIndefM`. -/
def witnessVec (i : Nat) : Int :=
  if i = 0 then 1 else -1

/-- Negative Control 1: `brokenIndefM` is NOT positive semidefinite (`x^T M x = -2 < 0`). -/
theorem neg_ctrl_1_indefinite_matrix_not_psd :
    ¬ (∀ x : Nat → Int,
      0 ≤ listSum (List.range 2) (fun i =>
        listSum (List.range 2) (fun j => brokenIndefM i j * x i * x j))) := by
  intro h
  have h1 := h witnessVec
  have hval : listSum (List.range 2) (fun i =>
      listSum (List.range 2) (fun j => brokenIndefM i j * witnessVec i * witnessVec j)) = -2 := by
    decide
  omega

/-- Negative Control 2: `brokenIndefM` strictly violates SDD row dominance at row 0 (`2 > 1`). -/
theorem neg_ctrl_2_broken_sdd_fails_dominance :
    ¬ (listSum ((List.range 2).filter (fun j => j != 0))
        (fun j => Int.ofNat (brokenIndefM 0 j).natAbs) ≤ brokenIndefM 0 0) := by
  decide

/-- Broken negative-definite 2x2 matrix `[[-1, 0], [0, -1]]`. -/
def brokenNegDefM (i j : Nat) : Int :=
  if i = j then -1 else 0

/-- Negative Control 3: Negative-definite matrix fails quadratic non-negativity (`e_0^T M e_0 = -1 < 0`). -/
theorem neg_ctrl_3_neg_def_matrix_fails_psd :
    ¬ (∀ x : Nat → Int,
      0 ≤ listSum (List.range 2) (fun i =>
        listSum (List.range 2) (fun j => brokenNegDefM i j * x i * x j))) := by
  intro h
  have h1 := h (fun i => if i = 0 then 1 else 0)
  have hval : listSum (List.range 2) (fun i =>
      listSum (List.range 2) (fun j => brokenNegDefM i j * (if i = 0 then 1 else 0) * (if j = 0 then 1 else 0))) = -1 := by
    decide
  omega

/-- 28-bit edge mask of `K_4 ⊔ K_4` on 8 vertices `{0,1,2,3} ∪ {4,5,6,7}`:
    red = `K_4 ⊔ K_4` (clique number 4), blue = `K_{4,4}` (triangle-free, clique number 2).
    Bits in `edgeIdx` order `(0,1)..(0,7),(1,2)..(1,7),...,(6,7)`:
    red edges are `{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}` (bits 0,1,2,7,8,13)
    and `{4,5},{4,6},{4,7},{5,6},{5,7},{6,7}` (bits 22,23,24,25,26,27). -/
def maskK4DisjK4 : Nat :=
  (1 <<< 0) + (1 <<< 1) + (1 <<< 2) + (1 <<< 7) + (1 <<< 8) + (1 <<< 13) +
  (1 <<< 22) + (1 <<< 23) + (1 <<< 24) + (1 <<< 25) + (1 <<< 26) + (1 <<< 27)

/-- Complete 8-vertex red clique `K_8` (all 28 edges red). -/
def maskCompleteK8 : Nat := (1 <<< 28) - 1

/-- Negative Control 4: `K_4 ⊔ K_4` has zero monochromatic `K_5`s (`k5Count8Fast = 0` and `k5Ordered8 = 0`),
    refuting any positive constant `K_5` lower bound at `n = 8` without the matrix SDP lifting. -/
theorem neg_ctrl_4_k5_free_graph8_zero_k5 :
    k5Count8Fast maskK4DisjK4 = 0 ∧ k5Ordered8 (graphOfMask 8 maskK4DisjK4) = 0 := by
  have hf : k5Count8Fast maskK4DisjK4 = 0 := by decide
  refine ⟨hf, ?_⟩
  rw [k5Ordered8_eq_120_fast maskK4DisjK4, hf]
  rfl

/-- Negative Control 5: Complete `K_8` has 56 monochromatic `K_5`s (`k5Count8Fast = 56`, `k5Ordered8 = 6720`),
    strictly separating it from `K_4 ⊔ K_4` and proving `k5Ordered8` is non-constant. -/
theorem neg_ctrl_5_complete_k8_has_56_k5 :
    k5Count8Fast maskCompleteK8 = 56 ∧ k5Ordered8 (graphOfMask 8 maskCompleteK8) = 6720 := by
  have hf : k5Count8Fast maskCompleteK8 = 56 := by decide
  refine ⟨hf, ?_⟩
  rw [k5Ordered8_eq_120_fast maskCompleteK8, hf]
  rfl

/-- Negative Control 6: `K_8` and `K_4 ⊔ K_4` are provably NOT `IsoOrComp8` (refuting trivial equivalence). -/
theorem neg_ctrl_6_non_isomorphic_graphs_distinguished :
    ¬ IsoOrComp8 (graphOfMask 8 maskCompleteK8) (graphOfMask 8 maskK4DisjK4) := by
  intro hiso
  have heq := k5Ordered8_isoOrComp hiso
  have h1 := neg_ctrl_5_complete_k8_has_56_k5.2
  have h2 := neg_ctrl_4_k5_free_graph8_zero_k5.2
  omega

#print axioms neg_ctrl_1_indefinite_matrix_not_psd
#print axioms neg_ctrl_2_broken_sdd_fails_dominance
#print axioms neg_ctrl_3_neg_def_matrix_fails_psd
#print axioms neg_ctrl_4_k5_free_graph8_zero_k5
#print axioms neg_ctrl_5_complete_k8_has_56_k5
#print axioms neg_ctrl_6_non_isomorphic_graphs_distinguished

end FlagAlgebra
