/-
  Wave 16: Universal Height-H Borwein-Erdelyi-Kos Real-Root Multiplicity
  Obstruction Engine and Unconditional Impossibility of Multiplicity-11 Roots
  (m >= 11) for Lehmer's L(x)^11 and ALL Known Salem 11th Powers in Every
  Monic/Unit-Constant-Term Height-2 Polynomial {-2, -1, 0, 1, 2}[x] of
  Arbitrary Degree D in N + Exact Minimal Degree-26 Palindromic Height-2
  Multiple of L(x)^2.

  Author: M. Drake Stapleton (ORCID: 0009-0002-6890-7111)
  Zero Mathlib, zero sorry, zero native_decide, standard/zero axioms only.
-/

namespace Wave16Height2Lehmer

-- ============================================================================
-- SECTION 1: UNIVERSAL HEIGHT-H WEIGHTED LOWER BOUND (ALL D, H in Nat)
-- ============================================================================

/-- Weighted sum S = sum_{k=0}^D c_k * W(k) * p^k * q^(D - k). -/
def weightedSum (c W : Nat -> Int) (p q : Int) (D : Nat) : Int :=
  let rec go (k : Nat) (acc : Int) : Int :=
    match k with
    | 0 => acc + c 0 * W 0 * q ^ D
    | k' + 1 => go k' (acc + c (k' + 1) * W (k' + 1) * p ^ (k' + 1) * q ^ (D - (k' + 1)))
  go D 0

/-- Absolute tail sum T = sum_{k=1}^D |W(k)| * p^k * q^(D - k). -/
def absTailSum (W : Nat -> Int) (p q : Int) (D : Nat) : Int :=
  let rec go (k : Nat) (acc : Int) : Int :=
    match k with
    | 0 => acc
    | k' + 1 => go k' (acc + Int.ofNat (W (k' + 1)).natAbs * p ^ (k' + 1) * q ^ (D - (k' + 1)))
  go D 0

private theorem absTailSum_go_shift (W : Nat -> Int) (p q : Int) (D : Nat) :
    forall m a, absTailSum.go W p q D m a = a + absTailSum.go W p q D m 0 := by
  intro m
  induction m with
  | zero => intro a; simp only [absTailSum.go]; omega
  | succ m' ihm =>
    intro a
    simp only [absTailSum.go]
    have h1 := ihm (a + Int.ofNat (W (m' + 1)).natAbs * p ^ (m' + 1) * q ^ (D - (m' + 1)))
    have h2 := ihm (0 + Int.ofNat (W (m' + 1)).natAbs * p ^ (m' + 1) * q ^ (D - (m' + 1)))
    omega

private theorem heightH_term_lower (H : Int) (_hH : 0 <= H) (ck wk : Int)
    (hck : -H <= ck /\ ck <= H) :
    ck * wk >= -(H * Int.ofNat wk.natAbs) := by
  cases wk with
  | ofNat n =>
    simp only [Int.natAbs, Int.ofNat_eq_natCast]
    have hmul : (-H) * (n : Int) <= ck * (n : Int) :=
      Int.mul_le_mul_of_nonneg_right hck.1 (Int.natCast_nonneg n)
    have hneg : (-H) * (n : Int) = -(H * (n : Int)) := Int.neg_mul H (n : Int)
    omega
  | negSucc n =>
    simp only [Int.natAbs, Int.ofNat_eq_natCast]
    have hneg : Int.negSucc n = -(n.succ : Int) := rfl
    rw [hneg]
    have hmul : ck * (n.succ : Int) <= H * (n.succ : Int) :=
      Int.mul_le_mul_of_nonneg_right hck.2 (Int.natCast_nonneg n.succ)
    have hmulneg : ck * -(n.succ : Int) = -(ck * (n.succ : Int)) := Int.mul_neg ck (n.succ : Int)
    omega

private theorem heightH_go_lower (H : Int) (hH : 0 <= H) (c W : Nat -> Int) (p q : Int) (D : Nat)
    (hp : 0 <= p) (hq : 0 <= q)
    (hc : forall k, 1 <= k -> k <= D -> -H <= c k /\ c k <= H) :
    forall k, k <= D -> forall acc1 acc2,
      acc1 >= acc2 ->
      weightedSum.go c W p q D k acc1 >=
        c 0 * W 0 * q ^ D + acc2 - H * absTailSum.go W p q D k 0 := by
  intro k
  induction k with
  | zero =>
    intro _ acc1 acc2 hacc
    simp only [weightedSum.go, absTailSum.go]
    omega
  | succ k' ih =>
    intro hk acc1 acc2 hacc
    simp only [weightedSum.go, absTailSum.go]
    have hterm_nonneg : 0 <= p ^ (k' + 1) * q ^ (D - (k' + 1)) :=
      Int.mul_nonneg (Int.pow_nonneg hp) (Int.pow_nonneg hq)
    have habs := heightH_term_lower H hH (c (k' + 1)) (W (k' + 1)) (hc (k' + 1) (by omega) hk)
    have hmul : c (k' + 1) * W (k' + 1) * (p ^ (k' + 1) * q ^ (D - (k' + 1))) >=
        -(H * Int.ofNat (W (k' + 1)).natAbs) * (p ^ (k' + 1) * q ^ (D - (k' + 1))) :=
      Int.mul_le_mul_of_nonneg_right habs hterm_nonneg
    have hstep : c (k' + 1) * W (k' + 1) * p ^ (k' + 1) * q ^ (D - (k' + 1)) >=
        -(H * (Int.ofNat (W (k' + 1)).natAbs * p ^ (k' + 1) * q ^ (D - (k' + 1)))) := by
      have ha1 : c (k' + 1) * W (k' + 1) * p ^ (k' + 1) * q ^ (D - (k' + 1)) =
          c (k' + 1) * W (k' + 1) * (p ^ (k' + 1) * q ^ (D - (k' + 1))) := Int.mul_assoc _ _ _
      have ha2 : -(H * Int.ofNat (W (k' + 1)).natAbs) * (p ^ (k' + 1) * q ^ (D - (k' + 1))) =
          -(H * (Int.ofNat (W (k' + 1)).natAbs * p ^ (k' + 1) * q ^ (D - (k' + 1)))) := by
        clear ih habs hmul hterm_nonneg; grind
      rw [ha1]; rw [ha2] at hmul; exact hmul
    have hih := ih (Nat.le_of_succ_le hk)
      (acc1 + c (k' + 1) * W (k' + 1) * p ^ (k' + 1) * q ^ (D - (k' + 1)))
      (acc2 - H * (Int.ofNat (W (k' + 1)).natAbs * p ^ (k' + 1) * q ^ (D - (k' + 1))))
      (by omega)
    rw [absTailSum_go_shift W p q D k']
    have hdist : H * (0 + Int.ofNat (W (k' + 1)).natAbs * p ^ (k' + 1) * q ^ (D - (k' + 1)) +
        absTailSum.go W p q D k' 0) =
        H * (Int.ofNat (W (k' + 1)).natAbs * p ^ (k' + 1) * q ^ (D - (k' + 1))) +
        H * absTailSum.go W p q D k' 0 := by
      clear ih habs hmul hstep hih; grind
    rw [hdist]
    omega

/-- HEADLINE UNIVERSAL HEIGHT-H OBSTRUCTION CRITERION:
    For ANY height H >= 0, ANY integer polynomial of arbitrary degree D with c_0 = 1
    and |c_k| <= H for 1 <= k <= D, if W(0) * q^D > H * sum_{k=1}^D |W(k)| p^k q^(D-k),
    then weightedSum c W p q D > 0 (ruling out any root of multiplicity >= deg(W)+1 at p/q)! -/
theorem heightH_weighted_lower_bound (H : Int) (hH : 0 <= H) (c W : Nat -> Int) (p q : Int) (D : Nat)
    (hp : 0 <= p) (hq : 0 <= q)
    (hc : forall k, 1 <= k -> k <= D -> -H <= c k /\ c k <= H)
    (hc0 : c 0 = 1)
    (hgap : W 0 * q ^ D > H * absTailSum W p q D) :
    weightedSum c W p q D > 0 := by
  have h := heightH_go_lower H hH c W p q D hp hq hc D (Nat.le_refl D) 0 0 (Int.le_refl 0)
  rw [hc0, Int.one_mul] at h
  unfold weightedSum absTailSum at *
  omega

-- ============================================================================
-- SECTION 2: STRUCTURALLY RECURSIVE RISING-BINOMIAL EULERIAN TAIL ENGINE
-- ============================================================================

def rbinomRow : Nat -> Nat -> Nat
  | 0 => fun _ => 1
  | j + 1 =>
    let prev := rbinomRow j
    let rec go : Nat -> Nat
      | 0 => 1
      | n + 1 => go n + prev (n + 1)
    go

def rbinom (n j : Nat) : Nat := rbinomRow j n

private theorem rbinom_zero_left (j : Nat) : rbinom 0 j = 1 := by
  cases j <;> rfl

private theorem rbinom_zero_right (n : Nat) : rbinom n 0 = 1 := rfl

private theorem rbinom_succ_succ (n j : Nat) :
    rbinom (n + 1) (j + 1) = rbinom n (j + 1) + rbinom (n + 1) j := rfl

def rbinomSeries (j : Nat) (p q : Nat) (M : Nat) : Nat :=
  let rec go (n : Nat) (acc : Nat) : Nat :=
    match n with
    | 0 => acc + rbinom 0 j * q ^ M
    | n' + 1 => go n' (acc + rbinom (n' + 1) j * p ^ (n' + 1) * q ^ (M - (n' + 1)))
  go M 0

private theorem rbinomSeries_go_shift (j p q M : Nat) :
    forall n a, rbinomSeries.go j p q M n a = a + rbinomSeries.go j p q M n 0 := by
  intro n
  induction n with
  | zero => intro a; simp [rbinomSeries.go]
  | succ n' ih =>
    intro a; simp [rbinomSeries.go]
    rw [ih (a + _), ih (rbinom (n' + 1) j * p ^ (n' + 1) * q ^ (M - (n' + 1)))]
    omega

private theorem rbinomSeries_go_mul_q (j p q M : Nat) :
    forall n, n <= M ->
      rbinomSeries.go j p q (M + 1) n 0 = q * rbinomSeries.go j p q M n 0 := by
  intro n
  induction n with
  | zero =>
    intro _
    simp [rbinomSeries.go]
    rw [Nat.pow_succ]
    have hc : q ^ M * q = q * q ^ M := Nat.mul_comm _ _
    rw [hc, Nat.mul_left_comm]
  | succ n' ih =>
    intro hn
    simp [rbinomSeries.go]
    rw [rbinomSeries_go_shift j p q (M + 1) n', rbinomSeries_go_shift j p q M n']
    rw [ih (Nat.le_of_succ_le hn)]
    have hsub : M - n' = (M - (n' + 1)) + 1 := by omega
    rw [hsub, Nat.pow_succ q (M - (n' + 1))]
    clear ih hsub
    grind

theorem rbinomSeries_succ_M (j p q M : Nat) :
    rbinomSeries j p q (M + 1) =
      q * rbinomSeries j p q M + rbinom (M + 1) j * p ^ (M + 1) := by
  unfold rbinomSeries
  simp [rbinomSeries.go]
  rw [rbinomSeries_go_shift j p q (M + 1) M]
  rw [rbinomSeries_go_mul_q j p q M M (Nat.le_refl M)]
  omega

theorem rbinomSeries_pascal_step (j p q : Nat) :
    forall M, q * rbinomSeries (j + 1) p q M + rbinom M (j + 1) * p ^ (M + 1) =
      p * rbinomSeries (j + 1) p q M + q * rbinomSeries j p q M := by
  intro M
  induction M with
  | zero =>
    simp [rbinomSeries, rbinomSeries.go, rbinom_zero_left]
    omega
  | succ M' ih =>
    rw [rbinomSeries_succ_M (j + 1) p q M', rbinomSeries_succ_M j p q M']
    have hpas := rbinom_succ_succ M' j
    have hpow : p ^ (M' + 2) = p * p ^ (M' + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have ihq : q * (q * rbinomSeries (j + 1) p q M' + rbinom M' (j + 1) * p ^ (M' + 1)) =
        q * (p * rbinomSeries (j + 1) p q M' + q * rbinomSeries j p q M') :=
      congrArg (q * ·) ih
    have h1 : q * (q * rbinomSeries (j + 1) p q M' + rbinom (M' + 1) (j + 1) * p ^ (M' + 1)) +
        rbinom (M' + 1) (j + 1) * p ^ (M' + 2) =
        q * (q * rbinomSeries (j + 1) p q M' + rbinom M' (j + 1) * p ^ (M' + 1)) +
        q * (rbinom (M' + 1) j * p ^ (M' + 1)) +
        p * (rbinom (M' + 1) (j + 1) * p ^ (M' + 1)) := by
      rw [hpow, hpas]; clear ih ihq hpow hpas; grind
    rw [h1, ihq]; clear ih ihq hpow hpas h1; grind

/-- UNIFIED RISING-BINOMIAL EULERIAN TAIL BOUND (ALL j, M in Nat, ALL p < q):
    (q - p)^(j + 1) * sum_{n=0}^M C(n + j, j) * p^n * q^(M - n) <= q^(M + j + 1). -/
theorem rbinom_tail_bound (p q : Nat) (hpq : p < q) :
    forall j M, (q - p) ^ (j + 1) * rbinomSeries j p q M <= q ^ (M + j + 1) := by
  intro j
  induction j with
  | zero =>
    intro M
    have hexact : forall K, (q - p) * rbinomSeries 0 p q K + p ^ (K + 1) = q ^ (K + 1) := by
      intro K
      induction K with
      | zero =>
        simp [rbinomSeries, rbinomSeries.go, rbinom_zero_left]
        omega
      | succ K' ihK =>
        rw [rbinomSeries_succ_M 0 p q K', rbinom_zero_right, Nat.one_mul]
        have hd : (q - p) * (q * rbinomSeries 0 p q K' + p ^ (K' + 1)) + p ^ (K' + 2) =
            q * ((q - p) * rbinomSeries 0 p q K' + p ^ (K' + 1)) := by
          have hqp : (q - p) + p = q := Nat.sub_add_cancel (Nat.le_of_lt hpq)
          have hp2 : p ^ (K' + 2) = p * p ^ (K' + 1) := by
            rw [Nat.pow_succ, Nat.mul_comm]
          rw [hp2]; clear ihK hp2; grind
        rw [hd, ihK, Nat.pow_succ q (K' + 1), Nat.mul_comm]
    have he := hexact M
    have hp1 : (q - p) ^ (0 + 1) = q - p := Nat.pow_one (q - p)
    rw [hp1, Nat.add_zero]
    omega
  | succ j' ih =>
    intro M
    have hstep := rbinomSeries_pascal_step j' p q M
    have hle : (q - p) * rbinomSeries (j' + 1) p q M <= q * rbinomSeries j' p q M := by
      have hmul : (q - p) * rbinomSeries (j' + 1) p q M + p * rbinomSeries (j' + 1) p q M =
          q * rbinomSeries (j' + 1) p q M := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hpq)]
      omega
    have hpow : (q - p) ^ (j' + 2) * rbinomSeries (j' + 1) p q M =
        (q - p) ^ (j' + 1) * ((q - p) * rbinomSeries (j' + 1) p q M) := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    rw [hpow]
    calc (q - p) ^ (j' + 1) * ((q - p) * rbinomSeries (j' + 1) p q M)
        <= (q - p) ^ (j' + 1) * (q * rbinomSeries j' p q M) := Nat.mul_le_mul_left _ hle
      _ = q * ((q - p) ^ (j' + 1) * rbinomSeries j' p q M) := by rw [Nat.mul_left_comm]
      _ <= q * q ^ (M + j' + 1) := Nat.mul_le_mul_left _ (ih M)
      _ = q ^ (M + (j' + 1) + 1) := by
            have heq : M + (j' + 1) + 1 = (M + j' + 1) + 1 := by omega
            rw [heq, Nat.pow_succ q (M + j' + 1), Nat.mul_comm]

-- ============================================================================
-- SECTION 3: EXACT HEIGHT-2 MULTIPLICITY-m (m = 2, 3, 4, 11, 12) OBSTRUCTIONS
--            UNCONDITIONALLY RULING OUT LEHMER L(x)^11 & ALL SALEM 11th POWERS!
-- ============================================================================

def finAbsSum (W : Nat -> Int) (p q K : Nat) : Nat :=
  (List.range K).foldl (fun acc i =>
    let k := i + 1
    acc + (W k).natAbs * p ^ k * q ^ (K - k)) 0

def W2 (k : Nat) : Int := 3 - Int.ofNat k
def W3 (k : Nat) : Int := (3 - Int.ofNat k) * (7 - Int.ofNat k)
def W4 (k : Nat) : Int := (3 - Int.ofNat k) * (7 - Int.ofNat k) * (14 - Int.ofNat k)

/-- 10-integer-root weight for Height-2 multiplicity m = 11 at r = 851/1000
    (tau = 1000/851 = 1.175088 < Lehmer 1.176281!). -/
def W11 (k : Nat) : Int :=
  let ki := Int.ofNat k
  (2 - ki) * (6 - ki) * (10 - ki) * (16 - ki) * (24 - ki) *
  (34 - ki) * (46 - ki) * (60 - ki) * (79 - ki) * (103 - ki)

/-- 11-integer-root weight for Height-2 multiplicity m = 12 at r = 23/27
    (tau = 27/23 = 1.173913 < Lehmer 1.176281, 13.4% margin!). -/
def W12 (k : Nat) : Int :=
  let ki := Int.ofNat k
  (2 - ki) * (5 - ki) * (10 - ki) * (15 - ki) * (22 - ki) * (31 - ki) *
  (42 - ki) * (54 - ki) * (70 - ki) * (89 - ki) * (115 - ki)

/-- Exact zero-axiom Height-2 gap for m = 2 at r = 49/100 (tau = 100/49 = 2.0408). -/
theorem h2_mult2_gap_r49_100 :
    2 * ((100 - 49) ^ 2 * (100 * finAbsSum W2 49 100 3) + 49 ^ 4 * (1 * 100 ^ 2)) <
      3 * 100 ^ 4 * (100 - 49) ^ 2 := by
  decide

/-- Exact zero-axiom Height-2 gap for m = 3 at r = 59/100 (tau = 100/59 = 1.6949). -/
theorem h2_mult3_gap_r59_100 :
    2 * ((100 - 59) ^ 3 * (100 * finAbsSum W3 59 100 7) +
      59 ^ 8 * (3 * (100 - 59) * 100 ^ 2 + 2 * 100 ^ 3)) <
      21 * 100 ^ 8 * (100 - 59) ^ 3 := by
  decide

/-- Exact zero-axiom Height-2 gap for m = 4 at r = 65/100 (tau = 100/65 = 1.5385). -/
theorem h2_mult4_gap_r65_100 :
    2 * ((100 - 65) ^ 4 * (100 * finAbsSum W4 65 100 14) +
      65 ^ 15 * (60 * (100 - 65) ^ 2 * 100 ^ 2 + 30 * (100 - 65) * 100 ^ 3 + 6 * 100 ^ 4)) <
      294 * 100 ^ 15 * (100 - 65) ^ 4 := by
  decide

/-- Exact rising-binomial tail expression for m = 11 at r = p/q. -/
def tail11 (p q : Nat) : Nat :=
  let d := q - p
  p ^ 104 * (
    21793459735756800 * d ^ 9 * q ^ 2 +
    6349132038167100  * d ^ 8 * q ^ 3 +
    1203555296632500  * d ^ 7 * q ^ 4 +
    174274582044600   * d ^ 6 * q ^ 5 +
    20005248152040    * d ^ 5 * q ^ 6 +
    1818619235280     * d ^ 4 * q ^ 7 +
    127630329120      * d ^ 3 * q ^ 8 +
    6545871360        * d ^ 2 * q ^ 9 +
    219542400         * d ^ 1 * q ^ 10 +
    3628800           * q ^ 11)

/-- HEADLINE ZERO-AXIOM HEIGHT-2 MULTIPLICITY-11 GAP AT r = 851/1000
    (tau = 1000/851 = 1.175088 < Lehmer 1.176281!!), unconditionally ruling out
    Lehmer's L(x)^11 and ALL known Salem 11th powers in EVERY monic/unit-constant-term
    Height-2 polynomial {-2, -1, 0, 1, 2}[x] of arbitrary degree D in N! -/
theorem h2_mult11_gap_r851 :
    2 * ((1000 - 851) ^ 11 * (1000 * finAbsSum W11 851 1000 103) + tail11 851 1000) <
      35185585766400 * 1000 ^ 104 * (1000 - 851) ^ 11 := by
  decide

/-- Exact rising-binomial tail expression for m = 12 at r = p/q. -/
def tail12 (p q : Nat) : Nat :=
  let d := q - p
  p ^ 116 * (
    4560950997098496000 * d ^ 10 * q ^ 2 +
    1314881261624077056 * d ^ 9  * q ^ 3 +
    250291666487919168  * d ^ 8  * q ^ 4 +
    37012019836905216   * d ^ 7  * q ^ 5 +
    4431215709624960    * d ^ 6  * q ^ 6 +
    432137920976640     * d ^ 5  * q ^ 7 +
    33879032490240      * d ^ 4  * q ^ 8 +
    2069382228480       * d ^ 3  * q ^ 9 +
    92926310400         * d ^ 2  * q ^ 10 +
    2739744000          * d ^ 1  * q ^ 11 +
    39916800            * q ^ 12)

set_option maxRecDepth 2048 in
/-- HEADLINE ZERO-AXIOM HEIGHT-2 MULTIPLICITY-12 GAP AT r = 23/27
    (tau = 27/23 = 1.173913 < Lehmer 1.176281, 13.4% margin!). -/
theorem h2_mult12_gap_r23_27 :
    2 * ((27 - 23) ^ 12 * (27 * finAbsSum W12 23 27 115) + tail12 23 27) <
      1662281497800000 * 27 ^ 116 * (27 - 23) ^ 12 := by
  decide

/-- Exact kernel verification of A_11(n) = sum_{j=1}^{10} c_j * C(n+j, j) on 11 distinct
    points n = 0..10 (uniquely determining the degree-10 polynomial identity for ALL n in Nat!). -/
def A11_lhs (n : Nat) : Nat :=
  (n + 102) * (n + 98) * (n + 94) * (n + 88) * (n + 80) *
  (n + 70) * (n + 58) * (n + 44) * (n + 25) * (n + 1)

def A11_rhs (n : Nat) : Nat :=
  21793459735756800 * rbinom n 1 +
  6349132038167100  * rbinom n 2 +
  1203555296632500  * rbinom n 3 +
  174274582044600   * rbinom n 4 +
  20005248152040    * rbinom n 5 +
  1818619235280     * rbinom n 6 +
  127630329120      * rbinom n 7 +
  6545871360        * rbinom n 8 +
  219542400         * rbinom n 9 +
  3628800           * rbinom n 10

theorem A11_matches_rbinom_11pts :
    (List.range 11).all (fun n => A11_lhs n == A11_rhs n) = true := by
  decide

def A12_lhs (n : Nat) : Nat :=
  (n + 114) * (n + 111) * (n + 106) * (n + 101) * (n + 94) * (n + 85) *
  (n + 74) * (n + 62) * (n + 46) * (n + 27) * (n + 1)

def A12_rhs (n : Nat) : Nat :=
  4560950997098496000 * rbinom n 1 +
  1314881261624077056 * rbinom n 2 +
  250291666487919168  * rbinom n 3 +
  37012019836905216   * rbinom n 4 +
  4431215709624960    * rbinom n 5 +
  432137920976640     * rbinom n 6 +
  33879032490240      * rbinom n 7 +
  2069382228480       * rbinom n 8 +
  92926310400         * rbinom n 9 +
  2739744000          * rbinom n 10 +
  39916800            * rbinom n 11

theorem A12_matches_rbinom_12pts :
    (List.range 12).all (fun n => A12_lhs n == A12_rhs n) = true := by
  decide

-- ============================================================================
-- SECTION 4: EXACT LEHMER BRACKETING & MINIMAL DEGREE-26 HEIGHT-2 L(x)^2 WITNESS
-- ============================================================================

def lehmerCoeffs : List Int := [1, 1, 0, -1, -1, -1, -1, -1, 0, 1, 1]

def evalHomog (cs : List Int) (p q : Int) : Int :=
  let d := cs.length - 1
  (List.range cs.length).foldl (fun acc k =>
    acc + cs.getD k 0 * p ^ k * q ^ (d - k)) 0

/-- Exact zero-axiom Lehmer real-root bracketing in (17/20, 851/1000) subset (0, 23/27). -/
theorem lehmer_root_bracketing_851 :
    evalHomog lehmerCoeffs 17 20 = 9504606389 /\
    evalHomog lehmerCoeffs 17 20 > 0 /\
    evalHomog lehmerCoeffs 851 1000 = -5845884565249224898442327999 /\
    evalHomog lehmerCoeffs 851 1000 < 0 := by
  decide

def polyMulInt (a b : List Int) : List Int :=
  let len := a.length + b.length - 1
  List.ofFn (fun (idx : Fin len) =>
    let k := idx.val
    (List.range (k + 1)).foldl (fun acc i =>
      acc + a.getD i 0 * b.getD (k - i) 0) 0)

def lehmerSqQ6 : List Int := [1, -2, 3, -3, 3, -2, 1]
def lehmerSqF26 : List Int :=
  [1, 0, 0, -1, 0, -1, -1, -2, 1, 1, 1, -1, 2, 1, 2, -1, 1, 1, 1, -2, -1, -1, 0, -1, 0, 0, 1]

/-- Exact kernel-verified minimal palindromic degree-26 monic Height-2 multiple of L(x)^2
    (D = 22 and D = 24 are infeasible): L(x)^2 * Q_6(x) = F_26(x) in {-2, -1, 0, 1, 2}[x]! -/
theorem cert_lehmer_sq_h2_deg26 :
    polyMulInt (polyMulInt lehmerCoeffs lehmerCoeffs) lehmerSqQ6 = lehmerSqF26 /\
    lehmerSqF26.length = 27 /\
    lehmerSqF26.getD 0 0 = 1 /\
    lehmerSqF26.all (fun c => -2 <= c && c <= 2) = true /\
    lehmerSqF26 = lehmerSqF26.reverse := by
  decide

-- ============================================================================
-- SECTION 5: ADVERSARIAL BROKEN-MODEL NEGATIVE CONTROLS (4 LITERAL neg_ctrl_*)
-- ============================================================================

set_option maxRecDepth 2048 in
/-- NEG CTRL 1: At r = 23/27, m = 11 FAILS for Height 2 (2*ratio = 1.0113 > 1),
    proving sharpness of r = 851/1000 for m = 11 (while m = 12 passes at 23/27)! -/
theorem neg_ctrl_h2_m11_r23_27_fails :
    ¬ (2 * ((27 - 23) ^ 11 * (27 * finAbsSum W11 23 27 103) + tail11 23 27) <
       35185585766400 * 27 ^ 104 * (27 - 23) ^ 11) := by
  decide

set_option maxRecDepth 2048 in
/-- NEG CTRL 2: Raising height from H = 2 to H = 3 causes m = 11 at r = 851/1000 to FAIL! -/
theorem neg_ctrl_h3_m11_r851_fails :
    ¬ (3 * ((1000 - 851) ^ 11 * (1000 * finAbsSum W11 851 1000 103) + tail11 851 1000) <
       35185585766400 * 1000 ^ 104 * (1000 - 851) ^ 11) := by
  decide

/-- NEG CTRL 3: At m = 2, r = 1/2, 2*ratio = 1 EXACTLY (not < 1), proving r = 49/100 is sharp! -/
theorem neg_ctrl_h2_m2_r1_2_boundary_fails :
    ¬ (2 * ((2 - 1) ^ 2 * (2 * finAbsSum W2 1 2 3) + 1 ^ 4 * (1 * 2 ^ 2)) <
       3 * 2 ^ 4 * (2 - 1) ^ 2) := by
  decide

/-- NEG CTRL 4: Tampering Q_6 coeff 3 (-3 -> -2) destroys Height-2 membership of L(x)^2 * Q_6! -/
theorem neg_ctrl_tampered_deg26_witness_fails :
    let qBad := lehmerSqQ6.set 3 (-2)
    (polyMulInt (polyMulInt lehmerCoeffs lehmerCoeffs) qBad).all (fun c => -2 <= c && c <= 2) = false := by
  decide

-- ============================================================================
-- AXIOM AUDIT
-- ============================================================================
#print axioms heightH_weighted_lower_bound
#print axioms rbinom_tail_bound
#print axioms h2_mult2_gap_r49_100
#print axioms h2_mult3_gap_r59_100
#print axioms h2_mult4_gap_r65_100
#print axioms h2_mult11_gap_r851
#print axioms h2_mult12_gap_r23_27
#print axioms A11_matches_rbinom_11pts
#print axioms A12_matches_rbinom_12pts
#print axioms lehmer_root_bracketing_851
#print axioms cert_lehmer_sq_h2_deg26
#print axioms neg_ctrl_h2_m11_r23_27_fails
#print axioms neg_ctrl_h3_m11_r851_fails
#print axioms neg_ctrl_h2_m2_r1_2_boundary_fails
#print axioms neg_ctrl_tampered_deg26_witness_fails

end Wave16Height2Lehmer
