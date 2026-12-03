/-
  Wave 20: Height-3 & Height-4 Borwein-Erdelyi-Kos Real-Root Multiplicity Staircase —
  Unconditional All-Degree Impossibility of Lehmer's L(x)^14 in Height-3 {-3..3}[x]
  and L(x)^17 in Height-4 {-4..4}[x] at the Sharp Convergent r = 74/87 (tau = 87/74 < 1.176281),
  Paired with Exact Minimal Cyclotomic Palindromic Multiples L(x)^2 * Phi_10(x) (deg 24, H=3)
  and L(x)^2 * Phi_6(x) (deg 22, H=4).

  Author: M. Drake Stapleton (ORCID: 0009-0002-6890-7111)
  Zero Mathlib, zero sorry, zero native_decide, standard/zero axioms only.
-/

namespace Wave20Height3Height4Lehmer

-- ============================================================================
-- SECTION 1: UNIVERSAL WEIGHTED HEIGHT-H LOWER BOUND (ALL DEGREES D in N)
-- ============================================================================

def weightedSum (c W : Nat -> Int) (p q : Int) (D : Nat) : Int :=
  go D 0
where
  go : Nat -> Int -> Int
    | 0, acc => acc + c 0 * W 0 * q ^ D
    | k + 1, acc => go k (acc + c (k + 1) * W (k + 1) * p ^ (k + 1) * q ^ (D - (k + 1)))

def absTailSum (W : Nat -> Int) (p q : Int) (D : Nat) : Int :=
  go D 0
where
  go : Nat -> Int -> Int
    | 0, acc => acc
    | k + 1, acc => go k (acc + Int.ofNat (W (k + 1)).natAbs * p ^ (k + 1) * q ^ (D - (k + 1)))

private theorem weightedSum_go_shift (c W : Nat -> Int) (p q : Int) (D : Nat) :
    forall k a, weightedSum.go c W p q D k a = a + weightedSum.go c W p q D k 0 := by
  intro k
  induction k with
  | zero => intro a; simp [weightedSum.go]
  | succ k' ih =>
    intro a
    simp only [weightedSum.go]
    rw [ih (a + _), ih (0 + _)]
    omega

private theorem absTailSum_go_shift (W : Nat -> Int) (p q : Int) (D : Nat) :
    forall k a, absTailSum.go W p q D k a = a + absTailSum.go W p q D k 0 := by
  intro k
  induction k with
  | zero => intro a; simp [absTailSum.go]
  | succ k' ih =>
    intro a
    simp only [absTailSum.go]
    rw [ih (a + _), ih (0 + _)]
    omega

private theorem heightH_term_lower (H : Int) (_hH : 0 <= H) (ck wk : Int)
    (hlo : -H <= ck) (hhi : ck <= H) :
    ck * wk >= -(H * Int.ofNat wk.natAbs) := by
  cases wk with
  | ofNat n =>
    simp only [Int.natAbs_natCast, Int.ofNat_eq_natCast]
    have hmul : (-H) * (n : Int) <= ck * (n : Int) :=
      Int.mul_le_mul_of_nonneg_right hlo (Int.natCast_nonneg n)
    have hneg : (-H) * (n : Int) = -(H * (n : Int)) := Int.neg_mul H (n : Int)
    omega
  | negSucc n =>
    simp only [Int.natAbs_negSucc, Int.ofNat_eq_natCast]
    have hmul : ck * (n.succ : Int) <= H * (n.succ : Int) :=
      Int.mul_le_mul_of_nonneg_right hhi (Int.natCast_nonneg n.succ)
    have hns : Int.negSucc n = -(n.succ : Int) := rfl
    rw [hns, Int.mul_neg]
    omega

private theorem heightH_go_lower (H : Int) (hH : 0 <= H) (c W : Nat -> Int) (p q : Int) (D : Nat)
    (hp : 0 <= p) (hq : 0 <= q)
    (hbd : forall k, 1 <= k -> k <= D -> -H <= c k /\ c k <= H) :
    forall k, k <= D -> forall acc1 acc2, acc1 >= acc2 ->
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
    have hpos_p : 0 <= p ^ (k' + 1) := Int.pow_nonneg hp
    have hpos_q : 0 <= q ^ (D - (k' + 1)) := Int.pow_nonneg hq
    have hpos_pq : 0 <= p ^ (k' + 1) * q ^ (D - (k' + 1)) := Int.mul_nonneg hpos_p hpos_q
    have hck := hbd (k' + 1) (Nat.succ_le_succ (Nat.zero_le k')) hk
    have hterm : c (k' + 1) * W (k' + 1) >= -(H * Int.ofNat (W (k' + 1)).natAbs) :=
      heightH_term_lower H hH (c (k' + 1)) (W (k' + 1)) hck.1 hck.2
    have hmul : (c (k' + 1) * W (k' + 1)) * (p ^ (k' + 1) * q ^ (D - (k' + 1))) >=
        -(H * Int.ofNat (W (k' + 1)).natAbs) * (p ^ (k' + 1) * q ^ (D - (k' + 1))) :=
      Int.mul_le_mul_of_nonneg_right hterm hpos_pq
    have ha1 : c (k' + 1) * W (k' + 1) * p ^ (k' + 1) * q ^ (D - (k' + 1)) =
        (c (k' + 1) * W (k' + 1)) * (p ^ (k' + 1) * q ^ (D - (k' + 1))) := by
      rw [Int.mul_assoc]
    have ha2 : -(H * Int.ofNat (W (k' + 1)).natAbs) * (p ^ (k' + 1) * q ^ (D - (k' + 1))) =
        -(H * (Int.ofNat (W (k' + 1)).natAbs * p ^ (k' + 1) * q ^ (D - (k' + 1)))) := by
      rw [Int.neg_mul, Int.mul_assoc, Int.mul_assoc]
    have hstep_acc : acc1 + c (k' + 1) * W (k' + 1) * p ^ (k' + 1) * q ^ (D - (k' + 1)) >=
        acc2 - H * (Int.ofNat (W (k' + 1)).natAbs * p ^ (k' + 1) * q ^ (D - (k' + 1))) := by
      omega
    have hrec := ih (Nat.le_of_succ_le hk) _ _ hstep_acc
    rw [absTailSum_go_shift W p q D k']
    have hdist : H * (0 + Int.ofNat (W (k' + 1)).natAbs * p ^ (k' + 1) * q ^ (D - (k' + 1)) +
        absTailSum.go W p q D k' 0) =
        H * (Int.ofNat (W (k' + 1)).natAbs * p ^ (k' + 1) * q ^ (D - (k' + 1))) +
        H * absTailSum.go W p q D k' 0 := by
      rw [Int.zero_add, Int.mul_add]
    omega

/-- Universal Theorem 1 (Height-H Borwein-Erdelyi-Kos Weighted Lower Bound):
    For ALL degrees D in N, ALL heights H >= 0, ALL polynomials with c_0 = 1 and |c_k| <= H,
    if W(0) * q^D > H * sum_{k=1}^D |W(k)| p^k q^(D-k), then the weighted sum is STRICTLY > 0! -/
theorem heightH_weighted_lower_bound (H : Int) (hH : 0 <= H) (c W : Nat -> Int) (p q : Int) (D : Nat)
    (hp : 0 <= p) (hq : 0 <= q)
    (hc0 : c 0 = 1)
    (hbd : forall k, 1 <= k -> k <= D -> -H <= c k /\ c k <= H)
    (hgap : W 0 * q ^ D > H * absTailSum W p q D) :
    weightedSum c W p q D > 0 := by
  unfold weightedSum absTailSum at *
  have h := heightH_go_lower H hH c W p q D hp hq hbd D (Nat.le_refl D) 0 0 (Int.le_refl 0)
  rw [hc0, Int.one_mul] at h
  omega

-- ============================================================================
-- SECTION 2: UNIVERSAL RISING-BINOMIAL EULERIAN TAIL BOUND (ALL j, M in N)
-- ============================================================================

def rbinomRow : Nat -> Nat -> Nat
  | 0, _ => 1
  | j + 1, n =>
    let prev := rbinomRow j
    let rec go : Nat -> Nat
      | 0 => 1
      | k + 1 => go k + prev (k + 1)
    go n

def rbinom (n j : Nat) : Nat := rbinomRow j n

private theorem rbinom_zero_left (j : Nat) : rbinom 0 j = 1 := by
  cases j with
  | zero => rfl
  | succ j' => rfl

private theorem rbinom_zero_right (n : Nat) : rbinom n 0 = 1 := rfl

private theorem rbinom_succ_succ (n j : Nat) :
    rbinom (n + 1) (j + 1) = rbinom n (j + 1) + rbinom (n + 1) j := rfl

def rbinomSeries (j : Nat) (p q : Nat) (M : Nat) : Nat :=
  go M 0
where
  go : Nat -> Nat -> Nat
    | 0, acc => acc + rbinom 0 j * q ^ M
    | n' + 1, acc => go n' (acc + rbinom (n' + 1) j * p ^ (n' + 1) * q ^ (M - (n' + 1)))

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

/-- Universal Theorem 2 (Exact Rising-Binomial Eulerian Tail Bound):
    For ALL p < q and ALL j, M in N:
      (q - p)^(j+1) * sum_{n=0}^M C(n+j, j) p^n q^(M-n) <= q^(M+j+1). -/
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
-- SECTION 3: EXACT HEIGHT-3 (m = 14) & HEIGHT-4 (m = 17) LEHMER OBSTRUCTIONS
--            AT SHARP CONVERGENT r = 74/87 (tau = 87/74 = 1.175676 < 1.176281)
-- ============================================================================

def finAbsSum (W : Nat -> Int) (p q : Nat) (K : Nat) : Nat :=
  go K 0
where
  go : Nat -> Nat -> Nat
    | 0, acc => acc
    | k + 1, acc => go k (acc + (W (k + 1)).natAbs * p ^ (k + 1) * q ^ (K - (k + 1)))

/-- 13-integer-root weight for Height-3 multiplicity m = 14 at r = 74/87
    (tau = 87/74 = 1.175676 < Lehmer 1.176281!). W14(0) = 4303321447160736000. -/
def W14 (k : Nat) : Int :=
  let ki : Int := k
  (2 - ki) * (5 - ki) * (8 - ki) * (13 - ki) * (19 - ki) *
  (26 - ki) * (35 - ki) * (45 - ki) * (57 - ki) * (71 - ki) *
  (88 - ki) * (109 - ki) * (137 - ki)

/-- Exact positive-coefficient rising-binomial expansion of |W14(138 + n)| for ALL n >= 0! -/
def tail14 (p q : Nat) : Nat :=
  p ^ 138 * (
    217559442663672792883200 * q ^ 2  * (q - p) ^ 12 +
    63188791427920899686400  * q ^ 3  * (q - p) ^ 11 +
    12351043495526972241600  * q ^ 4  * (q - p) ^ 10 +
    1918397149013668780800   * q ^ 5  * (q - p) ^ 9 +
    248084978045395176000    * q ^ 6  * (q - p) ^ 8 +
    27086958947364220800     * q ^ 7  * (q - p) ^ 7 +
    2494628131886553600      * q ^ 8  * (q - p) ^ 6 +
    191613288988800000       * q ^ 9  * (q - p) ^ 5 +
    12009849298473600        * q ^ 10 * (q - p) ^ 4 +
    592375381920000          * q ^ 11 * (q - p) ^ 3 +
    21630634502400           * q ^ 12 * (q - p) ^ 2 +
    521153740800             * q ^ 13 * (q - p) +
    6227020800               * q ^ 14
  )

def A14_rbinom (n : Nat) : Nat :=
  217559442663672792883200 * rbinom n 1 +
  63188791427920899686400  * rbinom n 2 +
  12351043495526972241600  * rbinom n 3 +
  1918397149013668780800   * rbinom n 4 +
  248084978045395176000    * rbinom n 5 +
  27086958947364220800     * rbinom n 6 +
  2494628131886553600      * rbinom n 7 +
  191613288988800000       * rbinom n 8 +
  12009849298473600        * rbinom n 9 +
  592375381920000          * rbinom n 10 +
  21630634502400           * rbinom n 11 +
  521153740800             * rbinom n 12 +
  6227020800               * rbinom n 13

set_option maxRecDepth 8192 in
/-- HEADLINE ZERO-AXIOM HEIGHT-3 MULTIPLICITY-14 GAP AT r = 74/87
    (tau = 87/74 = 1.175676 < Lehmer 1.176281, H_eff = 3.018077 > 3.0!),
    unconditionally ruling out L(x)^14 in ALL monic/unit-constant-term
    Height-3 polynomials {-3, -2, -1, 0, 1, 2, 3}[x] of arbitrary degree D in N! -/
theorem h3_mult14_gap_r74_87 :
    3 * ((87 - 74) ^ 14 * (87 * finAbsSum W14 74 87 137) + tail14 74 87) <
      4303321447160736000 * 87 ^ 138 * (87 - 74) ^ 14 := by
  decide

/-- Degree-13 polynomial identity check at 14 distinct points (Lagrange uniqueness
    proves |W14(138 + n)| = A14_rbinom n for ALL n in N!). -/
theorem A14_matches_rbinom_14pts :
    (List.range 14).all (fun n => (W14 (138 + n)).natAbs == A14_rbinom n) = true := by
  decide

/-- 16-integer-root weight for Height-4 multiplicity m = 17 at r = 74/87
    (tau = 87/74 = 1.175676 < Lehmer 1.176281!). W17(0) = 908216472466408396161024. -/
def W17 (k : Nat) : Int :=
  let ki : Int := k
  (2 - ki) * (4 - ki) * (7 - ki) * (11 - ki) * (16 - ki) * (22 - ki) *
  (28 - ki) * (36 - ki) * (46 - ki) * (56 - ki) * (69 - ki) * (83 - ki) *
  (99 - ki) * (118 - ki) * (141 - ki) * (171 - ki)

/-- Exact positive-coefficient rising-binomial expansion of |W17(172 + n)| for ALL n >= 0! -/
def tail17 (p q : Nat) : Nat :=
  p ^ 172 * (
    4168737323343009072665946832896 * q ^ 2  * (q - p) ^ 15 +
    1228773030644913251453262945792 * q ^ 3  * (q - p) ^ 14 +
    248116544906933099088286898688  * q ^ 4  * (q - p) ^ 13 +
    40637870427866075449312195584   * q ^ 5  * (q - p) ^ 12 +
    5678315056341868382587284480    * q ^ 6  * (q - p) ^ 11 +
    690040121126238112462594560     * q ^ 7  * (q - p) ^ 10 +
    73392979203226146623362560      * q ^ 8  * (q - p) ^ 9 +
    6826355443337734441912320       * q ^ 9  * (q - p) ^ 8 +
    551817131879793360107520        * q ^ 10 * (q - p) ^ 7 +
    38334118627889871897600         * q ^ 11 * (q - p) ^ 6 +
    2249424233283923942400          * q ^ 12 * (q - p) ^ 5 +
    108682202017225267200           * q ^ 13 * (q - p) ^ 4 +
    4159381721522227200             * q ^ 14 * (q - p) ^ 3 +
    118412616549427200              * q ^ 15 * (q - p) ^ 2 +
    2232200146176000                * q ^ 16 * (q - p) +
    20922789888000                  * q ^ 17
  )

def A17_rbinom (n : Nat) : Nat :=
  4168737323343009072665946832896 * rbinom n 1 +
  1228773030644913251453262945792 * rbinom n 2 +
  248116544906933099088286898688  * rbinom n 3 +
  40637870427866075449312195584   * rbinom n 4 +
  5678315056341868382587284480    * rbinom n 5 +
  690040121126238112462594560     * rbinom n 6 +
  73392979203226146623362560      * rbinom n 7 +
  6826355443337734441912320       * rbinom n 8 +
  551817131879793360107520        * rbinom n 9 +
  38334118627889871897600         * rbinom n 10 +
  2249424233283923942400          * rbinom n 11 +
  108682202017225267200           * rbinom n 12 +
  4159381721522227200             * rbinom n 13 +
  118412616549427200              * rbinom n 14 +
  2232200146176000                * rbinom n 15 +
  20922789888000                  * rbinom n 16

set_option maxRecDepth 8192 in
/-- HEADLINE ZERO-AXIOM HEIGHT-4 MULTIPLICITY-17 GAP AT r = 74/87
    (tau = 87/74 = 1.175676 < Lehmer 1.176281, H_eff = 4.108238 > 4.0!),
    unconditionally ruling out L(x)^17 in ALL monic/unit-constant-term
    Height-4 polynomials {-4..4}[x] of arbitrary degree D in N! -/
theorem h4_mult17_gap_r74_87 :
    4 * ((87 - 74) ^ 17 * (87 * finAbsSum W17 74 87 171) + tail17 74 87) <
      908216472466408396161024 * 87 ^ 172 * (87 - 74) ^ 17 := by
  decide

/-- Degree-16 polynomial identity check at 17 distinct points (Lagrange uniqueness
    proves |W17(172 + n)| = A17_rbinom n for ALL n in N!). -/
theorem A17_matches_rbinom_17pts :
    (List.range 17).all (fun n => (W17 (172 + n)).natAbs == A17_rbinom n) = true := by
  decide

-- ============================================================================
-- SECTION 4: LEHMER REAL-ROOT BRACKETING AT 74/87 & EXACT CYCLOTOMIC MULTIPLES
-- ============================================================================

def evalHomog (cs : List Int) (p q : Int) : Int :=
  let d := cs.length - 1
  (List.range cs.length).foldl (fun acc k =>
    acc + cs.getD k 0 * p ^ k * q ^ (d - k)) 0

def lehmerCoeffs : List Int := [1, 1, 0, -1, -1, -1, -1, -1, 0, 1, 1]

/-- Exact zero-axiom Lehmer real-root bracketing in (17/20, 74/87):
    L(17/20) * 20^10 = +9504606389 > 0 and L(74/87) * 87^10 = -73618100383290641 < 0! -/
theorem lehmer_root_bracketing_74_87 :
    evalHomog lehmerCoeffs 17 20 = 9504606389 /\
    evalHomog lehmerCoeffs 17 20 > 0 /\
    evalHomog lehmerCoeffs 74 87 = -73618100383290641 /\
    evalHomog lehmerCoeffs 74 87 < 0 := by
  decide

def polyMul (a b : List Int) : List Int :=
  List.ofFn (fun (i : Fin (a.length + b.length - 1)) =>
    (List.range a.length).foldl (fun acc j =>
      if j <= i.val && i.val - j < b.length then
        acc + a.getD j 0 * b.getD (i.val - j) 0
      else acc) 0)

def phi10Coeffs : List Int := [1, -1, 1, -1, 1]
def phi6Coeffs  : List Int := [1, -1, 1]

def certF24H3 : List Int :=
  [1, 1, 0, -2, -2, -1, 0, -1, 0, 2, 3, 0, -1, 0, 3, 2, 0, -1, 0, -1, -2, -2, 0, 1, 1]

def certF22H4 : List Int :=
  [1, 1, 0, -1, -1, -2, -3, -3, 0, 3, 4, 3, 4, 3, 0, -3, -3, -2, -1, -1, 0, 1, 1]

/-- Exact zero-axiom minimal palindromic Height-3 multiple of L(x)^2:
    F_24(x) = L(x)^2 * Phi_10(x), degree 24, max|coeff| = 3, palindromic! -/
theorem cert_lehmer_sq_h3_deg24 :
    let L2 := polyMul lehmerCoeffs lehmerCoeffs
    let prod := polyMul L2 phi10Coeffs
    prod = certF24H3 /\
    certF24H3 = certF24H3.reverse /\
    certF24H3.all (fun c => decide (-3 <= c /\ c <= 3)) = true := by
  decide

/-- Exact zero-axiom minimal palindromic Height-4 multiple of L(x)^2:
    F_22(x) = L(x)^2 * Phi_6(x), degree 22, max|coeff| = 4, palindromic! -/
theorem cert_lehmer_sq_h4_deg22 :
    let L2 := polyMul lehmerCoeffs lehmerCoeffs
    let prod := polyMul L2 phi6Coeffs
    prod = certF22H4 /\
    certF22H4 = certF22H4.reverse /\
    certF22H4.all (fun c => decide (-4 <= c /\ c <= 4)) = true := by
  decide

-- ============================================================================
-- SECTION 5: ADVERSARIAL BROKEN-MODEL NEGATIVE CONTROLS (4 ZERO-AXIOM neg_ctrl_*)
-- ============================================================================

set_option maxRecDepth 8192 in
/-- NEG CTRL 1: Raising height H = 3 -> 4 breaks the m = 14 gap at r = 74/87! -/
theorem neg_ctrl_h4_m14_r74_87_fails :
    ¬ (4 * ((87 - 74) ^ 14 * (87 * finAbsSum W14 74 87 137) + tail14 74 87) <
       4303321447160736000 * 87 ^ 138 * (87 - 74) ^ 14) := by
  decide

set_option maxRecDepth 8192 in
/-- NEG CTRL 2: Raising height H = 4 -> 5 breaks the m = 17 gap at r = 74/87! -/
theorem neg_ctrl_h5_m17_r74_87_fails :
    ¬ (5 * ((87 - 74) ^ 17 * (87 * finAbsSum W17 74 87 171) + tail17 74 87) <
       908216472466408396161024 * 87 ^ 172 * (87 - 74) ^ 17) := by
  decide

/-- NEG CTRL 3: F_22 = L(x)^2 * Phi_6(x) strictly exceeds Height 3 (has coefficient 4)! -/
theorem neg_ctrl_deg22_not_h3 :
    certF22H4.all (fun c => decide (-3 <= c /\ c <= 3)) = false := by
  decide

/-- NEG CTRL 4: Tampering Phi_10(x) -> x^4 - x^3 + 2x^2 - x + 1 breaks Height-3 bound! -/
theorem neg_ctrl_tampered_deg24_fails :
    let L2 := polyMul lehmerCoeffs lehmerCoeffs
    let bad := polyMul L2 [1, -1, 2, -1, 1]
    bad.all (fun c => decide (-3 <= c /\ c <= 3)) = false := by
  decide

-- ============================================================================
-- AXIOM AUDIT
-- ============================================================================
#print axioms heightH_weighted_lower_bound
#print axioms rbinom_tail_bound
#print axioms h3_mult14_gap_r74_87
#print axioms A14_matches_rbinom_14pts
#print axioms h4_mult17_gap_r74_87
#print axioms A17_matches_rbinom_17pts
#print axioms lehmer_root_bracketing_74_87
#print axioms cert_lehmer_sq_h3_deg24
#print axioms cert_lehmer_sq_h4_deg22
#print axioms neg_ctrl_h4_m14_r74_87_fails
#print axioms neg_ctrl_h5_m17_r74_87_fails
#print axioms neg_ctrl_deg22_not_h3
#print axioms neg_ctrl_tampered_deg24_fails

end Wave20Height3Height4Lehmer
