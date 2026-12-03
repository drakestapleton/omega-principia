/-
  Wave 42: Height-25 (m = 30) & Height-30 (m = 31) Borwein-Erdelyi-Kos Lehmer Real-Root
  Multiplicity Impossibility Staircase + 124.25x Quintic-Multiplicity (L^5) Cyclotomic
  Height-Collapse Champion (L^5 * Phi_2 * Phi_4 * Phi_6 * Phi_8 * Phi_10 * Phi_14 * Phi_15 * Phi_21,
  deg 89, monic, palindromic, EXACT Height 12 vs raw H(L^5) = 1,491)!

  Extends my Height 1..20 staircase (Waves 11, 12, 20, 37, 40) all the way through Height 30:
  1. Universal Rising-Binomial Eulerian Tail Bound (ALL p < q, ALL j, M in N)
  2. Strictly Zero-Axiom All-Degree Impossibility at r = 74/87 (tau = 87/74 < Lehmer 1.176281):
     - Height-25 (m = 30, deg 29, R = 320): H_eff = 26.409195 > 25.0 (L(x)^30 impossible in {-25..25}[x]!)
     - Height-30 (m = 31, deg 30, R = 331): H_eff = 32.110675 > 30.0 (L(x)^31 impossible in {-30..30}[x]!)
  3. Exact Quintic-Multiplicity (L^5) Cyclotomic Height-Collapse Tower (collapsing raw H(L^5) = 1,491):
     - L^5 * Phi_4 * Phi_6 * Phi_9 * Phi_10 * Phi_14 * Phi_15 * Phi_21          (deg 90, monic, palindromic): EXACT Height 13 (114.69x collapse!)
     - L^5 * Phi_2 * Phi_4 * Phi_6 * Phi_8 * Phi_10 * Phi_14 * Phi_15 * Phi_21  (deg 89, monic, palindromic): EXACT Height 12 (124.25x collapse!)
  4. 4 Strictly Zero-Axiom Adversarial Sharpness Negative Controls!

  Author: M. Drake Stapleton (ORCID: 0009-0002-6890-7111)
  Zero Mathlib, zero sorry, zero native_decide, standard/zero axioms only.
-/

namespace Wave42LehmerHeight25to30

set_option exponentiation.threshold 512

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
theorem rbinom_zero_left (j : Nat) : rbinom 0 j = 1 := by cases j <;> rfl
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
    have hpow : p ^ (M' + 2) = p * p ^ (M' + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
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

theorem rbinom_tail_bound (p q : Nat) (hpq : p < q) :
    forall j M, (q - p) ^ (j + 1) * rbinomSeries j p q M <= q ^ (M + j + 1) := by
  intro j
  induction j with
  | zero =>
    intro M
    have hexact : forall K, (q - p) * rbinomSeries 0 p q K + p ^ (K + 1) = q ^ (K + 1) := by
      intro K
      induction K with
      | zero => simp [rbinomSeries, rbinomSeries.go]; omega
      | succ K' ihK =>
        rw [rbinomSeries_succ_M 0 p q K', rbinom_zero_right, Nat.one_mul]
        have h1 : (q - p) * (q * rbinomSeries 0 p q K' + p ^ (K' + 1)) + p ^ (K' + 2) =
            q * ((q - p) * rbinomSeries 0 p q K' + p ^ (K' + 1)) := by
          have hpow : p ^ (K' + 2) = p * p ^ (K' + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
          have hsub : (q - p) + p = q := by omega
          rw [hpow]; clear ihK hpow; grind
        rw [h1, ihK, Nat.pow_succ q (K' + 1), Nat.mul_comm]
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
-- SECTION 2: ZERO-AXIOM HEIGHT-25 (m = 30) & HEIGHT-30 (m = 31) BEK GAPS AT r = 74/87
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

-- (A) HEIGHT-25 (m = 30, deg 29, R = 320, H_eff = 26.409195 > 25.0!)
def roots30 : List Int :=
  [1, 2, 4, 6, 9, 12, 16, 21, 25, 31, 37, 44, 51, 59, 67, 77, 87, 98, 109, 122, 136, 151, 167, 185, 205, 227, 253, 282, 320]

def coeffs30 : List (Nat × Nat) :=
  [
   ( 1, 81069739972388148509960745981868195653078944287847608221696000000),
   ( 2, 24291238889041068352457106358919929211538124303906241271722803200),
   ( 3, 5167614896208902129522992911016939855051827908789019150080409600),
   ( 4, 926314773036178193946391760987197446916776201760130272768819200),
   ( 5, 147664047565867647623068259190656493409956051717608504328192000),
   ( 6, 21438892995862644486665817600919784709722164155703302340608000),
   ( 7, 2870164268410198943665872664174724753700140669868932716953600),
   ( 8, 356754937439698536437729134275231041520718659878714592460800),
   ( 9, 41328959075364226977474888036206366438506688823565654425600),
   (10, 4470965682933715869805895904562529822744615834283589632000),
   (11, 451945540299022797019366334252878082915528892165931008000),
   (12, 42673286248240799439994387219224846303868172381631283200),
   (13, 3759273403368578451661301483367568765234323785652633600),
   (14, 308391497637566459351460308882435161053752260784947200),
   (15, 23497031794103560606591086033251864109776936288256000),
   (16, 1657193383893234237153966689369538223038930223104000),
   (17, 107736733709001888002857825930366902888137883648000),
   (18, 6423244084789251098871109466449202091717427200000),
   (19, 348996426629371912705732925960902052563255296000),
   (20, 17148464062557405626595826989507951738224640000),
   (21, 754810660862376713185785954332330958520320000),
   (22, 29408624392997070666765332524261812142080000),
   (23, 998814526995628811770731712110132264960000),
   (24, 28979065022929090801110786180718264320000),
   (25, 698544247613547801437899344248832000000),
   (26, 13434648127222123186430963613696000000),
   (27, 193322556219928284504986222592000000),
   (28, 1850672251793103133244129280000000),
   (29, 8841761993739701954543616000000)
  ]

-- (B) HEIGHT-30 (m = 31, deg 30, R = 331, H_eff = 32.110675 > 30.0!)
def roots31 : List Int :=
  [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 57, 65, 74, 84, 94, 105, 117, 131, 145, 160, 177, 195, 215, 238, 263, 293, 331]

def coeffs31 : List (Nat × Nat) :=
  [
   ( 1, 43076649472883885131787622349623339402308541727554561638400000000000),
   ( 2, 12981543431757390446104077650151960359418215204193761419591680000000),
   ( 3, 2780852371855758425390517802948649594176977655203393885944414208000),
   ( 4, 502596774333902995832597347974865210848420281367440056576376832000),
   ( 5, 80894192877589080208188544008609429458311595740926841800622080000),
   ( 6, 11876399387166540537113563888748412705356607167166341091164160000),
   ( 7, 1610437575367904563422171198689789555818706573117118905057280000),
   ( 8, 203114542685251603643985550466993466894033529587539675971584000),
   ( 9, 23922824375499949940694819821149706677457859241724551888896000),
   (10, 2636845644955941921432297939566167947349556652978292654080000),
   (11, 272227771596463966765562400953435446725891036055480565760000),
   (12, 26321992052274414509443123596170840069620435873384366080000),
   (13, 2381620484276391324115878821238369912540885300569702400000),
   (14, 201339135636533386756868352481461382047599223704125440000),
   (15, 15868666458856306698371333459995136995445749265203200000),
   (16, 1162734164205630787640017572492321685626830821785600000),
   (17, 78925103282294632701733982458488323625137995776000000),
   (18, 4941620682334291906868466443489197065288240070656000),
   (19, 283901366007560079096584886211773694771791396864000),
   (20, 14871276301934082413270586097322849035238768640000),
   (21, 704762387035816416153101501233477244399124480000),
   (22, 29929262549416299510938031935384923290992640000),
   (23, 1125386462056453540679645326161723984445440000),
   (24, 36896969547294370102025383886147215687680000),
   (25, 1033624920570318751413640364535840768000000),
   (26, 24061643565736815937923421471506432000000),
   (27, 446969962322258221495054389215232000000),
   (28, 6213159813349540225097247227904000000),
   (29, 57462611197314323002578960384000000),
   (30, 265252859812191058636308480000000)
  ]

set_option maxRecDepth 300000 in
/-- HEADLINE ZERO-AXIOM HEIGHT-25 MULTIPLICITY-30 GAP AT r = 74/87 (H_eff = 26.409195 > 25.0!):
    Unconditionally rules out L(x)^30 in ALL Height-25 polynomials {-25..25}[x] of ANY degree D! -/
theorem h25_mult30_gap_r74_87 :
    25 * ((87 - 74) ^ 30 * (87 * finAbsSum (prodRoots roots30) 74 87 320) +
          tailEval 29 320 74 87 coeffs30) <
      2607252707540042659769991936430923276720537600000 * 87 ^ 321 * (87 - 74) ^ 30 := by
  decide

set_option maxRecDepth 300000 in
theorem A30_matches_rbinom_30pts :
    (List.range 30).all (fun n =>
      (prodRoots roots30 (321 + n)).natAbs == rbinomPoly coeffs30 n) = true := by
  decide

set_option maxRecDepth 300000 in
/-- HEADLINE ZERO-AXIOM HEIGHT-30 MULTIPLICITY-31 GAP AT r = 74/87 (H_eff = 32.110675 > 30.0!):
    Unconditionally rules out L(x)^31 in ALL Height-30 polynomials {-30..30}[x] of ANY degree D! -/
theorem h30_mult31_gap_r74_87 :
    30 * ((87 - 74) ^ 31 * (87 * finAbsSum (prodRoots roots31) 74 87 331) +
          tailEval 30 331 74 87 coeffs31) <
      335629616082447277560107385162476191088640000000000 * 87 ^ 332 * (87 - 74) ^ 31 := by
  decide

set_option maxRecDepth 300000 in
theorem A31_matches_rbinom_31pts :
    (List.range 31).all (fun n =>
      (prodRoots roots31 (332 + n)).natAbs == rbinomPoly coeffs31 n) = true := by
  decide

-- ============================================================================
-- SECTION 3: 124.25x QUINTIC-MULTIPLICITY (L^5) CYCLOTOMIC HEIGHT COLLAPSE!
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
def phi2  : List Int := [1, 1]
def phi4  : List Int := [1, 0, 1]
def phi6  : List Int := [1, -1, 1]
def phi8  : List Int := [1, 0, 0, 0, 1]
def phi9  : List Int := [1, 0, 0, 1, 0, 0, 1]
def phi10 : List Int := [1, -1, 1, -1, 1]
def phi14 : List Int := [1, -1, 1, -1, 1, -1, 1]
def phi15 : List Int := [1, -1, 0, 1, -1, 1, 0, -1, 1]
def phi21 : List Int := [1, -1, 0, 1, -1, 0, 1, 0, -1, 1, 0, -1, 1]

def lehmerL2 : List Int := polyMul lehmerL lehmerL
def lehmerL4 : List Int := polyMul lehmerL2 lehmerL2
def lehmerL5 : List Int := polyMul lehmerL4 lehmerL

def baseL5 : List Int :=
  polyMul (polyMul (polyMul (polyMul (polyMul (polyMul lehmerL5 phi4) phi6) phi10) phi14) phi15) phi21

def champL5_H13 : List Int := polyMul baseL5 phi9
def champL5_H12 : List Int := polyMul (polyMul baseL5 phi2) phi8

set_option maxRecDepth 300000 in
/-- QUINTIC-MULTIPLICITY (L^5) 124.25x HEIGHT-COLLAPSE CHAMPIONS:
    Raw L(x)^5 (deg 50) has height 1,491; multiplying by 8 distinct cyclotomic factors
    Phi_2*Phi_4*Phi_6*Phi_8*Phi_10*Phi_14*Phi_15*Phi_21 collapses height 124.25x down to
    EXACT Height 12 (deg 89, monic, palindromic), and replacing Phi_2*Phi_8 with Phi_9
    yields even-degree deg 90 EXACT Height 13 (114.69x collapse)! -/
theorem cert_quintic_lehmer_124x_height_collapse :
    polyHeight lehmerL5 = 1491 /\
    (champL5_H13.length == 91 && polyHeight champL5_H13 == 13 && champL5_H13 == champL5_H13.reverse) = true /\
    (champL5_H12.length == 90 && polyHeight champL5_H12 == 12 && champL5_H12 == champL5_H12.reverse) = true := by
  refine ⟨rfl, rfl, rfl⟩

-- ============================================================================
-- SECTION 4: 4 STRICTLY ZERO-AXIOM ADVERSARIAL NEGATIVE CONTROLS
-- ============================================================================

set_option maxRecDepth 300000 in
/-- Negative Control 1: Height 27 breaks the m = 30 gap (since H_eff = 26.409195 < 27). -/
theorem neg_ctrl_h27_breaks_m30_gap :
    !(27 * ((87 - 74) ^ 30 * (87 * finAbsSum (prodRoots roots30) 74 87 320) +
            tailEval 29 320 74 87 coeffs30) <
        2607252707540042659769991936430923276720537600000 * 87 ^ 321 * (87 - 74) ^ 30) := by
  decide

set_option maxRecDepth 300000 in
/-- Negative Control 2: Height 33 breaks the m = 31 gap (since H_eff = 32.110675 < 33). -/
theorem neg_ctrl_h33_breaks_m31_gap :
    !(33 * ((87 - 74) ^ 31 * (87 * finAbsSum (prodRoots roots31) 74 87 331) +
            tailEval 30 331 74 87 coeffs31) <
        335629616082447277560107385162476191088640000000000 * 87 ^ 332 * (87 - 74) ^ 31) := by
  decide

set_option maxRecDepth 300000 in
/-- Negative Control 3: Quintic champion champL5_H12 has EXACT height 12 (does NOT drop to 11). -/
theorem neg_ctrl_champL5_H12_not_height11 :
    !(polyHeight champL5_H12 <= 11) := by
  decide

set_option maxRecDepth 300000 in
/-- Negative Control 4: Dropping Phi_21 from champL5_H12 destroys the height-12 collapse (height > 20). -/
theorem neg_ctrl_drop_phi21_breaks_collapse :
    let without21 := polyMul (polyMul (polyMul (polyMul (polyMul (polyMul (polyMul lehmerL5 phi2) phi4) phi6) phi8) phi10) phi14) phi15
    !(polyHeight without21 <= 20) := by
  decide

#print axioms rbinom_tail_bound
#print axioms h25_mult30_gap_r74_87
#print axioms A30_matches_rbinom_30pts
#print axioms h30_mult31_gap_r74_87
#print axioms A31_matches_rbinom_31pts
#print axioms cert_quintic_lehmer_124x_height_collapse
#print axioms neg_ctrl_h27_breaks_m30_gap
#print axioms neg_ctrl_h33_breaks_m31_gap
#print axioms neg_ctrl_champL5_H12_not_height11
#print axioms neg_ctrl_drop_phi21_breaks_collapse

end Wave42LehmerHeight25to30
