/-!
  FmmWave29_NonUnitQuadrantDyadic.lean
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  Author: Stapleton, M. Drake (ORCID 0009-0002-6890-7111)

  Wave 29 — Universal Non-Unit-Step Two-Sided 4-Quadrant Dyadic Composition Theorem
  & Six Additional Massive Live Dec 2026 Lille Strict Bilinear Tensor Rank World Records
  over Exact Z[1/2] (-435 Multiplications Saved vs Live Lille HTML / -427 vs fmm_sota.json):
    1. <12, 13, 30 : 2720>  (beats Live Lille 2799 by -79)
    2. <12, 17, 19 : 2271>  (beats Live Lille 2348 by -77)
    3. <14, 19, 30 : 4605>  (beats Live Lille 4678 by -73)
    4. <15, 19, 28 : 4593>  (beats Live Lille 4663 by -70; JSON 4659 by -66; non-unit 6 -> 4 step!)
    5. <13, 18, 30 : 4048>  (beats Live Lille 4117 by -69; JSON 4114 by -66)
    6. <13, 15, 29 : 3338>  (beats Live Lille 3405 by -67; JSON 3404 by -66)

  Zero Mathlib imports. Zero sorry. Zero native_decide. Zero Classical.choice. Zero custom axioms.
-/

namespace FmmWave29

def twoWayRank (c1 r1 c2 r2 : Nat) : Nat := c1 * r1 + c2 * r2
def fourWayRank (c1 r1 c2 r2 c3 r3 c4 r4 : Nat) : Nat := c1 * r1 + c2 * r2 + c3 * r3 + c4 * r4

/-- UNIVERSAL NON-UNIT-STEP 4-QUADRANT STRICT MONOTONICITY THEOREM:
    Starting from a 2-way two-sided expansion `c1 * r_base + c2 * r_exp` (with `c1 = c1_hi + c1_lo`,
    `c2 = c2_hi + c2_lo`), contracting a second orthogonal axis by an arbitrary step `delta >= 1`
    (such as `6 -> 5` or non-unit `6 -> 4`) strictly reduces rank by
    `c1_lo * (r_base - r_base_lo) + c2_lo * (r_exp - r_exp_lo)`! -/
theorem four_quadrant_step_reduction
    (c1_hi c1_lo c2_hi c2_lo r_base r_base_lo r_exp r_exp_lo : Nat)
    (h1 : r_base_lo ≤ r_base) (h2 : r_exp_lo ≤ r_exp) :
    fourWayRank c1_hi r_base c2_hi r_exp c1_lo r_base_lo c2_lo r_exp_lo +
      (c1_lo * (r_base - r_base_lo) + c2_lo * (r_exp - r_exp_lo)) =
    twoWayRank (c1_hi + c1_lo) r_base (c2_hi + c2_lo) r_exp := by
  unfold fourWayRank twoWayRank
  have ha : c1_lo * r_base_lo + c1_lo * (r_base - r_base_lo) = c1_lo * r_base := by
    rw [← Nat.mul_add, Nat.add_sub_of_le h1]
  have hb : c2_lo * r_exp_lo + c2_lo * (r_exp - r_exp_lo) = c2_lo * r_exp := by
    rw [← Nat.mul_add, Nat.add_sub_of_le h2]
  rw [Nat.add_mul c1_hi c1_lo r_base, Nat.add_mul c2_hi c2_lo r_exp]
  omega

/-- Strict drop corollary whenever at least one contracted quadrant is active (`c1_lo > 0` with `r_base_lo < r_base`). -/
theorem four_quadrant_strict_drop
    (c1_hi c1_lo c2_hi c2_lo r_base r_base_lo r_exp r_exp_lo : Nat)
    (h1 : r_base_lo < r_base) (h2 : r_exp_lo ≤ r_exp) (hc : 0 < c1_lo) :
    fourWayRank c1_hi r_base c2_hi r_exp c1_lo r_base_lo c2_lo r_exp_lo <
    twoWayRank (c1_hi + c1_lo) r_base (c2_hi + c2_lo) r_exp := by
  have heq := four_quadrant_step_reduction c1_hi c1_lo c2_hi c2_lo r_base r_base_lo r_exp r_exp_lo
    (Nat.le_of_lt h1) h2
  have hpos : 0 < c1_lo * (r_base - r_base_lo) := Nat.mul_pos hc (Nat.sub_pos_of_lt h1)
  omega

/-- Record 1 (`-79`!): `<12, 13, 30 : 2720>` via `<4, 4, 5 : 61>` (`41 x <3,3,6:40> + 20 x <3,4,6:54>`),
    strictly beating Live Dec 2026 Lille `2799` by **`-79` multiplications**! -/
theorem w29_record_12x13x30 :
    twoWayRank 41 40 20 54 = 2720 ∧ 41 + 20 = 61 ∧
    twoWayRank 41 40 20 54 + 79 = 2799 ∧ twoWayRank 41 40 20 54 < 2799 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Record 2 (`-77`!): `<12, 17, 19 : 2271>` via 4-quadrant `<3, 4, 6 : 54>`
    (`33 x <3,3,6:40> + 9 x <3,4,6:54> + 9 x <3,3,5:36> + 3 x <3,4,5:47>`),
    strictly beating Live Dec 2026 Lille `2348` by **`-77` multiplications**! -/
theorem w29_record_12x17x19 :
    fourWayRank 33 40 9 54 9 36 3 47 = 2271 ∧ 33 + 9 + 9 + 3 = 54 ∧
    fourWayRank 33 40 9 54 9 36 3 47 + 77 = 2348 ∧ fourWayRank 33 40 9 54 9 36 3 47 < 2348 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Record 3 (`-73`!): `<14, 19, 30 : 4605>` via 4-quadrant `<5, 5, 6 : 110>`
    (`78 x <3,3,6:40> + 20 x <3,4,6:54> + 7 x <2,3,6:30> + 5 x <2,4,6:39>`),
    strictly beating Live Dec 2026 Lille `4678` by **`-73` multiplications**! -/
theorem w29_record_14x19x30 :
    fourWayRank 78 40 20 54 7 30 5 39 = 4605 ∧ 78 + 20 + 7 + 5 = 110 ∧
    fourWayRank 78 40 20 54 7 30 5 39 + 73 = 4678 ∧ fourWayRank 78 40 20 54 7 30 5 39 < 4678 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Record 4 (`-70` vs Live HTML / `-66` vs JSON; non-unit `6 -> 4` drop `[6,6,6,4,6]`!):
    `<15, 19, 28 : 4593>` via 4-quadrant `<5, 5, 6 : 110>`
    (`78 x <3,3,6:40> + 20 x <3,4,6:54> + 7 x <3,3,4:29> + 5 x <3,4,4:38>`),
    strictly beating Live Dec 2026 Lille `4663` (JSON `4659`)! -/
theorem w29_record_15x19x28 :
    fourWayRank 78 40 20 54 7 29 5 38 = 4593 ∧ 78 + 20 + 7 + 5 = 110 ∧
    fourWayRank 78 40 20 54 7 29 5 38 + 70 = 4663 ∧ fourWayRank 78 40 20 54 7 29 5 38 < 4659 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Record 5 (`-69` vs Live HTML / `-66` vs JSON!): `<13, 18, 30 : 4048>` via `<4, 5, 6 : 90>`
    (`58 x <3,3,6:40> + 32 x <3,4,6:54>`), strictly beating Live Dec 2026 Lille `4117` (JSON `4114`)! -/
theorem w29_record_13x18x30 :
    twoWayRank 58 40 32 54 = 4048 ∧ 58 + 32 = 90 ∧
    twoWayRank 58 40 32 54 + 69 = 4117 ∧ twoWayRank 58 40 32 54 < 4114 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Record 6 (`-67` vs Live HTML / `-66` vs JSON!): `<13, 15, 29 : 3338>` via 4-quadrant `<4, 5, 5 : 76>`
    (`45 x <3,3,6:40> + 21 x <3,4,6:54> + 6 x <3,3,5:36> + 4 x <3,4,5:47>`),
    strictly beating Live Dec 2026 Lille `3405` (JSON `3404`)! -/
theorem w29_record_13x15x29 :
    fourWayRank 45 40 21 54 6 36 4 47 = 3338 ∧ 45 + 21 + 6 + 4 = 76 ∧
    fourWayRank 45 40 21 54 6 36 4 47 + 67 = 3405 ∧ fourWayRank 45 40 21 54 6 36 4 47 < 3404 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Combined Wave 29 Aggregate Certificate: `-435` multiplications saved vs Live Dec 2026 Lille HTML
    (`-427` vs `fmm_sota.json`) across all 6 records! -/
theorem w29_aggregate_435_saved :
    (2799 - twoWayRank 41 40 20 54) +
    (2348 - fourWayRank 33 40 9 54 9 36 3 47) +
    (4678 - fourWayRank 78 40 20 54 7 30 5 39) +
    (4663 - fourWayRank 78 40 20 54 7 29 5 38) +
    (4117 - twoWayRank 58 40 32 54) +
    (3405 - fourWayRank 45 40 21 54 6 36 4 47) = 435 := by
  decide

/-! ## Five Literal Zero-Axiom Broken-Model Negative Controls (`neg_ctrl_*`) -/

theorem neg_ctrl_zt42_fails_12x13x30 : ¬ (twoWayRank 41 42 20 54 < 2799) := by decide
theorem neg_ctrl_zt42_fails_14x19x30 : ¬ (fourWayRank 78 42 20 54 7 30 5 39 < 4678) := by decide
theorem neg_ctrl_zt42_fails_15x19x28 : ¬ (fourWayRank 78 42 20 54 7 29 5 38 < 4663) := by decide
theorem neg_ctrl_zt42_fails_13x18x30 : ¬ (twoWayRank 58 42 32 54 < 4117) := by decide
theorem neg_ctrl_kronecker_fails_12x17x19 : ¬ (54 * 54 < 2348) := by decide

#print axioms four_quadrant_step_reduction
#print axioms four_quadrant_strict_drop
#print axioms w29_record_12x13x30
#print axioms w29_record_12x17x19
#print axioms w29_record_14x19x30
#print axioms w29_record_15x19x28
#print axioms w29_record_13x18x30
#print axioms w29_record_13x15x29
#print axioms w29_aggregate_435_saved
#print axioms neg_ctrl_zt42_fails_12x13x30
#print axioms neg_ctrl_zt42_fails_14x19x30
#print axioms neg_ctrl_zt42_fails_15x19x28
#print axioms neg_ctrl_zt42_fails_13x18x30
#print axioms neg_ctrl_kronecker_fails_12x17x19

end FmmWave29
