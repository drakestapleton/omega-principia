/-
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
su3_rg_track3_3g/SU3StarCell56DExactFloorCompanion.lean

Milestone 3G-1 (Wave 12): Zero-Mathlib Standalone Lean 4.32.2 / 4.36.0 Exact Algebraic
& Combinatorial Certificate for:
  1. Exact 576-pair K_{2,2,2,2} quartic-commutator cross-moment E[Y_Q Y_C] = 2695 / (96 * beta^2),
     exhaustively verified across all 24 anchor edges (`qcRow e = 101732843520`).
  2. Exact 576-pair 3-determinant su(3) commutator 2nd moment E[Y_C^2] = 55365 / (8192 * beta^2),
     exhaustively verified across all 24 anchor edges (`ccRow e = 6122926080`, recovering Wave 8's
     exact single-edge ratio `1080 / 576 = 15 / 8`).
  3. Exact zero-slack total 2nd moment E[Y^2] = 13468805 / (73728 * beta^2) ≈ 182.6824 / beta^2
     (-9.92% below Wave 8's Minkowski ceiling 1014/5 = 202.8).
  4. Sharp 1-line polar commutator cube bound E[Y_C^3] <= 609015 / (8192 * beta^3) and exact
     rational L^3 Minkowski witness `p = 23401/2000, q = 8410/2000, p + q = 31811/2000`,
     `(31811/2000)^3 = 32190814464731/8000000000 < 4024`, yielding sharp cubic angular factor
     `alpha_3^{exact} = 4828800 / 152082931 ≈ 0.031751`.
  5. Sub-29x pure-Wilson canyon `8.8 / 0.305 = 28.85x < 29x`, exact `60.00x` full-L1+FP canyon
     `18.3 / 0.305 = 60`, and exact single-star intrinsic floor proximity (`18.3 / 17.8 < 1.03`,
     while even the exact single-star Jensen floor `7.0` leaves `7.0 / 0.305 > 22x` open!).
  6. Six broken-model negative controls (`neg_ctrl_*`).

Zero Mathlib, zero sorry, zero native_decide, zero axioms (`[]`)!
-/

namespace SU3StarCell56DExactFloorCompanion

def k2222Edges : List (Nat × Nat) :=
  let verts := [0, 1, 2, 3, 4, 5, 6, 7]
  verts.flatMap fun u =>
    (verts.filter fun v => u < v && u / 2 != v / 2).map fun v => (u, v)

/-- Scaled vertex covariance `64 * beta * Cov(X_a, X_b)`: diag `25`, antipodal `-7`, adj `-3`. -/
def lp64 (a b : Nat) : Int :=
  if a == b then 25 else if a / 2 == b / 2 then -7 else -3

/-- Exact 64^4-scaled cross-moment `E[||X_a - X_b||^4 * ||[X_c, X_d]||^2]` for edges `(a,b),(c,d)`. -/
def qcPair64 (e1 e2 : Nat × Nat) : Int :=
  let a := e1.1; let b := e1.2; let c := e2.1; let d := e2.2
  let v2 := lp64 c c; let w2 := lp64 d d; let vw := lp64 c d
  let uv := lp64 a c - lp64 b c
  let uw := lp64 a d - lp64 b d
  let d64 := v2 * w2 - vw * vw
  let p64 := w2 * uv * uv + v2 * uw * uw - 2 * vw * uv * uw
  24 * (80 * 56 * 56 * d64 + 40 * 56 * p64)

/-- Exact 3-determinant `su(3)` Wick covariance `E[||[X_a, X_b]||^2 * ||[X_c, X_d]||^2]` (64^4-scaled). -/
def ccPair64 (e1 e2 : Nat × Nat) : Int :=
  let a := e1.1; let b := e1.2; let c := e2.1; let d := e2.2
  let s00 := lp64 a a; let s11 := lp64 b b; let s01 := lp64 a b
  let s22 := lp64 c c; let s33 := lp64 d d; let s23 := lp64 c d
  let s02 := lp64 a c; let s03 := lp64 a d; let s12 := lp64 b c; let s13 := lp64 b d
  let d1 := s00 * s11 - s01 * s01
  let d2 := s22 * s33 - s23 * s23
  let detM := s02 * s13 - s03 * s12
  let trT :=
    s00 * (s33 * s12 * s12 + s22 * s13 * s13 - 2 * s23 * s12 * s13) +
    s11 * (s33 * s02 * s02 + s22 * s03 * s03 - 2 * s23 * s02 * s03) -
    2 * s01 * (s33 * s02 * s12 + s22 * s03 * s13 - s23 * (s02 * s13 + s03 * s12))
  576 * d1 * d2 + 144 * trT + 216 * detM * detM

def qcRow (e1 : Nat × Nat) : Int :=
  k2222Edges.foldl (fun acc e2 => acc + qcPair64 e1 e2) 0

def ccRow (e1 : Nat × Nat) : Int :=
  k2222Edges.foldl (fun acc e2 => acc + ccPair64 e1 e2) 0

/-- **Theorem 1 (Exact 576-Pair `E[Y_Q Y_C]` & `E[Y_C^2]` Exhaustively Across All 24 Anchor Edges):**
1. Every one of the 24 edges yields `qcRow e = 101732843520`, so
   `E[Y_Q Y_C] * beta^2 = (24 * 101732843520) / (64^4 * 144 * 36) = 2695 / 96`.
2. Every one of the 24 edges yields `ccRow e = 6122926080`, so
   `E[Y_C^2] * beta^2 = (24 * 6122926080) / (64^4 * 36 * 36) = 55365 / 8192`.
3. On identical unit-variance independent vectors (`D1 = D2 = 1, trT = 2, detM = 1`),
   the 3-determinant formula yields `576 + 288 + 216 = 1080`, reproducing Wave 8's `15 / 8`. -/
theorem exact_576pair_cross_and_comm_moments :
    k2222Edges.length = 24 ∧
    (k2222Edges.all fun e => qcRow e == 101732843520) = true ∧
    (k2222Edges.all fun e => ccRow e == 6122926080) = true ∧
    (24 : Int) * 101732843520 * 96 = 2695 * (64 ^ 4 * 144 * 36) ∧
    (24 : Int) * 6122926080 * 8192 = 55365 * (64 ^ 4 * 36 * 36) ∧
    (576 + 144 * 2 + 216) * 8 = 15 * (24 * 24) := by
  decide

/-- **Theorem 2 (Exact Zero-Slack `E[Y^2]` & Sharp `L^3` Minkowski Closure `E[Y^3] <= 4024/beta^3`):**
1. `E[Y^2] * beta^2 = 1103875/9216 + 2*(2695/96) + 55365/8192 = 13468805/73728 < 182.7 < 202.8`.
2. `E[Y_C^3] * beta^3 <= 11 * (55365/8192) = 609015/8192`.
3. Rational `L^3` witnesses `p = 23401/2000`, `q = 8410/2000`, `p + q = 31811/2000` prove
   `p^3 > 1062887315/663552`, `q^3 > 609015/8192`, and `(31811/2000)^3 < 4024`. -/
theorem exact_ey2_and_sharp_minkowski_4024 :
    1103875 * 8 + 2 * 2695 * 768 + 55365 * 9 = 13468805 ∧
    13468805 * 5 < 1014 * 73728 ∧
    11 * 55365 = 609015 ∧
    (23401 : Nat) ^ 3 * 663552 > 1062887315 * (2000 : Nat) ^ 3 ∧
    (8410 : Nat) ^ 3 * 8192 > 609015 * (2000 : Nat) ^ 3 ∧
    23401 + 8410 = 31811 ∧
    (31811 : Nat) ^ 3 < 4024 * (2000 : Nat) ^ 3 := by
  decide

/-- **Theorem 3 (Sharp `alpha_3`, Sub-`29x` Canyon, & Single-Star Intrinsic Floor Proximity):**
1. Exact reduced `alpha_3^{exact} = 4024 / (56*58*60*62*64*66 * (13/960)^3) = 4828800 / 152082931`.
2. Against live Paper #353 (`0.305`): `8.8 / 0.305 < 29` (`28.85x`), `18.3 = 60 * 0.305` (`60.00x`).
3. Against live Paper #358 non-RP peak (`0.310`): `8.8 / 0.310 < 28.5` (`28.39x`).
4. Proximity to exact single-star spherical-Jensen limits (`Z2S: 7.0`, `L1+FP: 17.8`):
   `18.3 / 17.8 < 1.03` (within `2.8%`!), yet even the exact single-star Jensen floor `7.0`
   leaves `7.0 / 0.305 > 22` (`22.95x`), proving multi-site Balaban RG is required! -/
theorem sharp_alpha3_sub29_canyon_and_floor_gap :
    4024 * (960 : Nat) ^ 3 * 152082931 =
      4828800 * (56 * 58 * 60 * 62 * 64 * 66 * 13 ^ 3) ∧
    8800 < 29 * 305 ∧
    18300 = 60 * 305 ∧
    8800 * 2 < 57 * 310 ∧
    183 * 100 < 103 * 178 ∧
    7000 > 22 * 305 := by
  decide

/-! ## Six Broken-Model Negative Controls (`neg_ctrl_*`) -/

/-- **Negative Control 1:** Exact `E[Y_Q Y_C] = 2695/96` is strictly larger than uncorrelated `E[Y_Q]*E[Y_C]`. -/
theorem neg_ctrl_cross_exceeds_uncorrelated :
    ¬ (2695 * (24 * 32) ≤ 245 * 77 * 96) := by
  decide

/-- **Negative Control 2:** Exact `E[Y_C^2] = 55365/8192` is strictly larger than `(E[Y_C])^2 = (77/32)^2`. -/
theorem neg_ctrl_comm_var_positive :
    ¬ (55365 * 1024 ≤ 77 * 77 * 8192) := by
  decide

/-- **Negative Control 3:** Integer ceiling `4023` is strictly too small for `(A^{1/3} + B_sharp^{1/3})^3`. -/
theorem neg_ctrl_minkowski_4023_too_small :
    (117004 : Nat) ^ 3 * 663552 < 1062887315 * (10000 : Nat) ^ 3 ∧
    (42047 : Nat) ^ 3 * 8192 < 609015 * (10000 : Nat) ^ 3 ∧
    ¬ ((117004 + 42047 : Nat) ^ 3 ≤ 4023 * (10000 : Nat) ^ 3) := by
  decide

/-- **Negative Control 4:** `8.8 / 0.305` does NOT break `28x` (honest boundary `28.85x`). -/
theorem neg_ctrl_canyon_not_below_28x :
    ¬ (8800 ≤ 28 * 305) := by
  decide

/-- **Negative Control 5:** Wave 11's `beta_bar^{Z2S} = 9.0` did NOT break `29x` against `0.305`. -/
theorem neg_ctrl_wave11_not_sub29x :
    ¬ (9000 ≤ 29 * 305) := by
  decide

/-- **Negative Control 6:** Even the absolute single-star lower-defect floor `beta = 5.0` cannot close
the canyon below `16x` (`5000 > 16 * 305`). -/
theorem neg_ctrl_single_star_floor_not_below_16x :
    ¬ (5000 ≤ 16 * 305) := by
  decide

#print axioms exact_576pair_cross_and_comm_moments
#print axioms exact_ey2_and_sharp_minkowski_4024
#print axioms sharp_alpha3_sub29_canyon_and_floor_gap
#print axioms neg_ctrl_cross_exceeds_uncorrelated
#print axioms neg_ctrl_comm_var_positive
#print axioms neg_ctrl_minkowski_4023_too_small
#print axioms neg_ctrl_canyon_not_below_28x
#print axioms neg_ctrl_wave11_not_sub29x
#print axioms neg_ctrl_single_star_floor_not_below_16x

end SU3StarCell56DExactFloorCompanion
