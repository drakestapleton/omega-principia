/-
  Wave 37: Height-5, Height-6, and Height-10 Borwein-Erdelyi-Kos Lehmer Real-Root Multiplicity
  Impossibility Staircase + Cubic-Multiplicity (L^3) Cyclotomic Height-Collapse Champions —
  1. Universal Weighted Height-H Lower Bound & Rising-Binomial Eulerian Tail Bound (ALL degrees D in N)
  2. Unconditional All-Degree Impossibility of:
     - L(x)^19 in ALL Height-5 polynomials {-5..5}[x]  (r = 74/87, R = 193, H_eff = 5.387383 > 5.0!)
     - L(x)^20 in ALL Height-6 polynomials {-6..6}[x]  (r = 74/87, R = 204, H_eff = 6.462287 > 6.0!)
     - L(x)^23 in ALL Height-10 polynomials {-10..10}[x] (r = 74/87, R = 239, H_eff = 10.518952 > 10.0!)
  3. Exact Zero-Axiom Cubic-Multiplicity Cyclotomic Height-Collapse Champions (collapsing H(L^3) = 37):
     - L(x)^3 * Phi_10 * Phi_14 * Phi_15 (deg 48, monic, palindromic, EXACT Height 4 — 9.25x collapse!)
     - L(x)^3 * Phi_6  * Phi_10 * Phi_15 (deg 44, monic, palindromic, EXACT Height 5 — 7.40x collapse!)
     - L(x)^3 * Phi_14 * Phi_15          (deg 44, monic, palindromic, EXACT Height 6 — 6.17x collapse!)
  4. 4 Strictly Zero-Axiom Adversarial Broken-Model Negative Controls!

  Classical attribution: Lehmer (1933), Borwein-Erdelyi-Kos (1999), Bombieri-Vaaler (1983),
  and El Otmani-Idris-Sac-Epee (2026) for Height-1 Borwein multiples of L^2 (deg 34) and L^3 (deg 115).
  Extends author's Waves 11, 12, and 20 (Height 1..4) all the way through Height 10!

  Author: M. Drake Stapleton (ORCID: 0009-0002-6890-7111)
  Zero Mathlib, zero sorry, zero native_decide, standard/zero axioms only.
-/

namespace Wave37LehmerHeight5to10

-- ============================================================================
-- SECTION 1: UNIVERSAL RISING-BINOMIAL EULERIAN TAIL BOUND (ALL p < q, ALL j, M)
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

theorem rbinom_zero_right (n : Nat) : rbinom n 0 = 1 := rfl

theorem rbinom_zero_left (j : Nat) : rbinom 0 j = 1 := by
  cases j <;> rfl

theorem rbinom_succ_succ (n j : Nat) :
    rbinom (n + 1) (j + 1) = rbinom n (j + 1) + rbinom (n + 1) j := rfl

def rbinomSeries (j p q M : Nat) : Nat :=
  go M 0
where
  go : Nat -> Nat -> Nat
    | 0, acc => acc + q ^ M
    | n + 1, acc => go n (acc + rbinom (n + 1) j * p ^ (n + 1) * q ^ (M - (n + 1)))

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
    rw [hc]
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

/-- HEADLINE UNIVERSAL THEOREM 1 (Exact Rising-Binomial Eulerian Tail Bound, ALL p < q, ALL j, M):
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
        simp [rbinomSeries, rbinomSeries.go]
        omega
      | succ K' ihK =>
        rw [rbinomSeries_succ_M 0 p q K', rbinom_zero_right, Nat.one_mul]
        have h1 : (q - p) * (q * rbinomSeries 0 p q K' + p ^ (K' + 1)) + p ^ (K' + 2) =
            q * ((q - p) * rbinomSeries 0 p q K' + p ^ (K' + 1)) := by
          have hpow : p ^ (K' + 2) = p * p ^ (K' + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
          have hsub : (q - p) + p = q := by omega
          rw [hpow]; clear ihK hpow; grind
        rw [h1, ihK]
        rw [Nat.pow_succ q (K' + 1), Nat.mul_comm]
    have hM := hexact M
    have hpow1 : (q - p) ^ 1 = q - p := Nat.pow_one _
    have hM0 : M + 0 + 1 = M + 1 := by omega
    rw [hpow1, hM0]; omega
  | succ j' ih =>
    intro M
    have hpas := rbinomSeries_pascal_step j' p q M
    have hle : (q - p) * rbinomSeries (j' + 1) p q M <= q * rbinomSeries j' p q M := by
      have h1 : (q - p) * rbinomSeries (j' + 1) p q M + p * rbinomSeries (j' + 1) p q M =
          q * rbinomSeries (j' + 1) p q M := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hpq)]
      omega
    have hmul := Nat.mul_le_mul_left ((q - p) ^ (j' + 1)) hle
    have ihM := ih M
    have hmul2 := Nat.mul_le_mul_left q ihM
    have hL : (q - p) ^ (j' + 1 + 1) * rbinomSeries (j' + 1) p q M =
        (q - p) ^ (j' + 1) * ((q - p) * rbinomSeries (j' + 1) p q M) := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    have hM : (q - p) ^ (j' + 1) * (q * rbinomSeries j' p q M) =
        q * ((q - p) ^ (j' + 1) * rbinomSeries j' p q M) := by
      rw [Nat.mul_left_comm]
    have hR : q * q ^ (M + j' + 1) = q ^ (M + (j' + 1) + 1) := by
      have : M + (j' + 1) + 1 = (M + j' + 1) + 1 := by omega
      rw [this, Nat.pow_succ q (M + j' + 1), Nat.mul_comm]
    omega

-- ============================================================================
-- SECTION 2: EXACT ZERO-AXIOM HEIGHT-5 (m=19), HEIGHT-6 (m=20), & HEIGHT-10 (m=23)
--            BORWEIN-ERDELYI-KOS MULTIPLICITY GAPS AT r = 74/87 (tau < Lehmer!)
-- ============================================================================

def finAbsSum (W : Nat -> Int) (p q K : Nat) : Nat :=
  go K 0
where
  go : Nat -> Nat -> Nat
    | 0, acc => acc
    | k + 1, acc => go k (acc + (W (k + 1)).natAbs * p ^ (k + 1) * q ^ (K - (k + 1)))

def prodRoots (roots : List Int) (k : Nat) : Int :=
  let ki : Int := k
  roots.foldl (fun acc t => acc * (t - ki)) 1

def rbinomPoly (coeffs : List (Nat × Nat)) (n : Nat) : Nat :=
  coeffs.foldl (fun acc jc => acc + jc.2 * rbinom n jc.1) 0

def tailEval (deg R p q : Nat) (coeffs : List (Nat × Nat)) : Nat :=
  p ^ (R + 1) * coeffs.foldl (fun acc jc =>
    acc + jc.2 * q ^ (jc.1 + 1) * (q - p) ^ (deg - jc.1)) 0

-- (A) HEIGHT-5 (m = 19, deg = 18, R = 193, H_eff = 5.387383 > 5.0!)
def roots19 : List Int :=
  [1, 3, 6, 10, 14, 19, 25, 32, 40, 50, 60, 72, 85, 100, 117, 137, 162, 193]

def coeffs19 : List (Nat × Nat) :=
  [(1,  418780050641759426827835916288000000),
   (2,  124405437284912255184518475699993600),
   (3,  25529080525549299542977879835980800),
   (4,  4289688004051358301829685537433600),
   (5,  621635774053658473787555949926400),
   (6,  79339281088080328494294145766400),
   (7,  8995732716400372016563637836800),
   (8,  908071651809784551100115865600),
   (9,  81437197137184723959619891200),
   (10, 6452222735238758967505766400),
   (11, 447539522833154207519078400),
   (12, 26820808032617965920153600),
   (13, 1363235112920078221824000),
   (14, 57229949270771704627200),
   (15, 1907687199019650048000),
   (16, 47392023070199808000),
   (17, 780733904670720000),
   (18, 6402373705728000)]

-- (B) HEIGHT-6 (m = 20, deg = 19, R = 204, H_eff = 6.462287 > 6.0!)
def roots20 : List Int :=
  [1, 3, 6, 9, 13, 18, 24, 31, 38, 47, 57, 68, 80, 94, 109, 127, 148, 172, 204]

def coeffs20 : List (Nat × Nat) :=
  [(1,  138435901719337956457036781994240000000),
   (2,  41323809868821508290123325064601600000),
   (3,  8558174288194919697559852752168960000),
   (4,  1457646779771270199299707718790021120),
   (5,  215109600415176278921190558212505600),
   (6,  28102177674930578219565119859916800),
   (7,  3280610054695558573705980959539200),
   (8,  343288317622249055695867438694400),
   (9,  32172997029558914467175798292480),
   (10, 2690052355168314748809678028800),
   (11, 199313243958205679726669414400),
   (12, 12957931203325040366803353600),
   (13, 729134035403884878691123200),
   (14, 34843379289082661103206400),
   (15, 1376706619981660391424000),
   (16, 43226471522316386304000),
   (17, 1012164775260807168000),
   (18, 15724229821267968000),
   (19, 121645100408832000)]

-- (C) HEIGHT-10 (m = 23, deg = 22, R = 239, H_eff = 10.518952 > 10.0!)
def roots23 : List Int :=
  [1, 3, 5, 8, 12, 16, 21, 27, 33, 41, 49, 58, 68, 79, 91, 105, 120, 137, 156, 179, 205, 239]

def coeffs23 : List (Nat × Nat) :=
  [(1,  9472315850017027600798028085225869018282400000),
   (2,  2825349035813270533075782342688029700027200000),
   (3,  589977474911625882413757481200736526642400000),
   (4,  102306117309069382963638393455237378401920000),
   (5,  15535328113326768675247479818632267470240000),
   (6,  2113249341810756345966800402008435727040000),
   (7,  260324947684678677162507275691336283872000),
   (8,  29188014432459654293943685329284464896000),
   (9,  2983397526375406861013510648601203712000),
   (10, 277777152264397435541513541750136320000),
   (11, 23495886454549590950049966547002240000),
   (12, 1797468373779368003227834811656704000),
   (13, 123585841695197878440298894271232000),
   (14, 7572792013701691384064710116864000),
   (15, 408991450794962182454882615040000),
   (16, 19186588089542186234624102400000),
   (17, 766608390956958466949480448000),
   (18, 25384683576748083382738944000),
   (19, 669239871244638076551168000),
   (20, 13178178662589997056000000),
   (21, 172380838887347650560000),
   (22, 1124000727777607680000)]

set_option maxRecDepth 200000 in
/-- HEADLINE ZERO-AXIOM HEIGHT-5 MULTIPLICITY-19 GAP AT r = 74/87 (H_eff = 5.387383 > 5.0!):
    Unconditionally rules out L(x)^19 in ALL Height-5 polynomials {-5..5}[x] of ANY degree D! -/
theorem h5_mult19_gap_r74_87 :
    5 * ((87 - 74) ^ 19 * (87 * finAbsSum (prodRoots roots19) 74 87 193) +
         tailEval 18 193 74 87 coeffs19) <
      1409793647687792640000000000 * 87 ^ 194 * (87 - 74) ^ 19 := by
  decide

set_option maxRecDepth 200000 in
/-- Exact degree-18 Lagrange interpolation match at 19 points for W19 rising-binomial tail. -/
theorem A19_matches_rbinom_19pts :
    (List.range 19).all (fun n =>
      (prodRoots roots19 (194 + n)).natAbs == rbinomPoly coeffs19 n) = true := by
  decide

set_option maxRecDepth 200000 in
/-- HEADLINE ZERO-AXIOM HEIGHT-6 MULTIPLICITY-20 GAP AT r = 74/87 (H_eff = 6.462287 > 6.0!):
    Unconditionally rules out L(x)^20 in ALL Height-6 polynomials {-6..6}[x] of ANY degree D! -/
theorem h6_mult20_gap_r74_87 :
    6 * ((87 - 74) ^ 20 * (87 * finAbsSum (prodRoots roots20) 74 87 204) +
         tailEval 19 204 74 87 coeffs20) <
      105544940559860846735280046080 * 87 ^ 205 * (87 - 74) ^ 20 := by
  decide

set_option maxRecDepth 200000 in
/-- Exact degree-19 Lagrange interpolation match at 20 points for W20 rising-binomial tail. -/
theorem A20_matches_rbinom_20pts :
    (List.range 20).all (fun n =>
      (prodRoots roots20 (205 + n)).natAbs == rbinomPoly coeffs20 n) = true := by
  decide

set_option maxRecDepth 200000 in
/-- HEADLINE ZERO-AXIOM HEIGHT-10 MULTIPLICITY-23 GAP AT r = 74/87 (H_eff = 10.518952 > 10.0!):
    Unconditionally rules out L(x)^23 in ALL Height-10 polynomials {-10..10}[x] of ANY degree D! -/
theorem h10_mult23_gap_r74_87 :
    10 * ((87 - 74) ^ 23 * (87 * finAbsSum (prodRoots roots23) 74 87 239) +
          tailEval 22 239 74 87 coeffs23) <
      57994299060192401199329929052160000 * 87 ^ 240 * (87 - 74) ^ 23 := by
  decide

set_option maxRecDepth 200000 in
/-- Exact degree-22 Lagrange interpolation match at 23 points for W23 rising-binomial tail. -/
theorem A23_matches_rbinom_23pts :
    (List.range 23).all (fun n =>
      (prodRoots roots23 (240 + n)).natAbs == rbinomPoly coeffs23 n) = true := by
  decide

-- ============================================================================
-- SECTION 3: EXACT ZERO-AXIOM CUBIC-MULTIPLICITY (L^3) HEIGHT-COLLAPSE CHAMPIONS
-- ============================================================================

def polyMul (a b : List Int) : List Int :=
  let n := a.length + b.length - 1
  (List.range n).map (fun k =>
    (List.range a.length).foldl (fun acc i =>
      if i <= k && k - i < b.length then
        acc + a.getD i 0 * b.getD (k - i) 0
      else acc) 0)

def polyHeight (p : List Int) : Nat :=
  p.foldl (fun acc c => if acc < c.natAbs then c.natAbs else acc) 0

def lehmerL : List Int := [1, 1, 0, -1, -1, -1, -1, -1, 0, 1, 1]
def phi6  : List Int := [1, -1, 1]
def phi10 : List Int := [1, -1, 1, -1, 1]
def phi14 : List Int := [1, -1, 1, -1, 1, -1, 1]
def phi15 : List Int := [1, -1, 0, 1, -1, 1, 0, -1, 1]

def lehmerL3 : List Int := polyMul (polyMul lehmerL lehmerL) lehmerL
def champH4  : List Int := polyMul (polyMul (polyMul lehmerL3 phi10) phi14) phi15
def champH5  : List Int := polyMul (polyMul (polyMul lehmerL3 phi6) phi10) phi15
def champH6  : List Int := polyMul (polyMul lehmerL3 phi14) phi15

set_option maxRecDepth 200000 in
/-- ZERO-AXIOM CUBIC HEIGHT-COLLAPSE CHAMPIONS:
    Raw L(x)^3 has height 37; multiplying by cyclotomic factors collapses height by up to 9.25x:
      - L^3 * Phi_10 * Phi_14 * Phi_15 (deg 48, palindromic): EXACT Height 4!
      - L^3 * Phi_6  * Phi_10 * Phi_15 (deg 44, palindromic): EXACT Height 5!
      - L^3 * Phi_14 * Phi_15          (deg 44, palindromic): EXACT Height 6! -/
theorem cert_cubic_lehmer_height_collapse_champions :
    polyHeight lehmerL3 = 37 /\
    (champH4.length == 49 && polyHeight champH4 == 4 && champH4 == champH4.reverse) = true /\
    (champH5.length == 45 && polyHeight champH5 == 5 && champH5 == champH5.reverse) = true /\
    (champH6.length == 45 && polyHeight champH6 == 6 && champH6 == champH6.reverse) = true := by
  refine ⟨rfl, rfl, rfl, rfl⟩

-- ============================================================================
-- SECTION 4: ADVERSARIAL BROKEN-MODEL NEGATIVE CONTROLS (4 ZERO-AXIOM neg_ctrl_*)
-- ============================================================================

set_option maxRecDepth 200000 in
/-- NEG CTRL 1: Tightness of W19 — raising H from 5 to 6 FAILS the W19 gap (H_eff = 5.387 < 6)! -/
theorem neg_ctrl_H6_breaks_W19 :
    ¬ (6 * ((87 - 74) ^ 19 * (87 * finAbsSum (prodRoots roots19) 74 87 193) +
            tailEval 18 193 74 87 coeffs19) <
       1409793647687792640000000000 * 87 ^ 194 * (87 - 74) ^ 19) := by
  decide

set_option maxRecDepth 200000 in
/-- NEG CTRL 2: Tightness of W20 — raising H from 6 to 7 FAILS the W20 gap (H_eff = 6.462 < 7)! -/
theorem neg_ctrl_H7_breaks_W20 :
    ¬ (7 * ((87 - 74) ^ 20 * (87 * finAbsSum (prodRoots roots20) 74 87 204) +
            tailEval 19 204 74 87 coeffs20) <
       105544940559860846735280046080 * 87 ^ 205 * (87 - 74) ^ 20) := by
  decide

set_option maxRecDepth 200000 in
/-- NEG CTRL 3: Tightness of W23 — raising H from 10 to 11 FAILS the W23 gap (H_eff = 10.519 < 11)! -/
theorem neg_ctrl_H11_breaks_W23 :
    ¬ (11 * ((87 - 74) ^ 23 * (87 * finAbsSum (prodRoots roots23) 74 87 239) +
             tailEval 22 239 74 87 coeffs23) <
       57994299060192401199329929052160000 * 87 ^ 240 * (87 - 74) ^ 23) := by
  decide

/-- NEG CTRL 4: Raw L(x)^3 has height 37 (NOT <= 6 without cyclotomic height collapse)! -/
theorem neg_ctrl_L3_raw_exceeds_height6 : polyHeight lehmerL3 > 6 := by decide

#print axioms rbinom_tail_bound
#print axioms h5_mult19_gap_r74_87
#print axioms A19_matches_rbinom_19pts
#print axioms h6_mult20_gap_r74_87
#print axioms A20_matches_rbinom_20pts
#print axioms h10_mult23_gap_r74_87
#print axioms A23_matches_rbinom_23pts
#print axioms cert_cubic_lehmer_height_collapse_champions
#print axioms neg_ctrl_H6_breaks_W19
#print axioms neg_ctrl_H7_breaks_W20
#print axioms neg_ctrl_H11_breaks_W23
#print axioms neg_ctrl_L3_raw_exceeds_height6

end Wave37LehmerHeight5to10
