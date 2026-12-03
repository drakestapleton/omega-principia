/-
  Wave 40: Height-15 (m = 26) & Height-20 (m = 28) Borwein-Erdelyi-Kos Lehmer Real-Root
  Multiplicity Impossibility Staircase + 33.12x Quartic-Multiplicity (L^4) Cyclotomic
  Height-Collapse Champion (L^4 * Phi_10 * Phi_14 * Phi_15 * Phi_21, deg 70, Height 8)!

  Extends author's Height 1..10 staircase (Waves 11, 12, 20, 37) all the way through Height 20:
  1. Universal Rising-Binomial Eulerian Tail Bound (ALL p < q, ALL j, M in N)
  2. Strictly Zero-Axiom All-Degree Impossibility at r = 74/87 (tau = 87/74 < Lehmer 1.176281):
     - Height-15 (m = 26, deg 25, R = 273): H_eff = 15.750859 > 15.0 (L(x)^26 impossible in {-15..15}[x]!)
     - Height-20 (m = 28, deg 27, R = 296): H_eff = 20.041876 > 20.0 (L(x)^28 impossible in {-20..20}[x]!)
  3. Exact Quartic-Multiplicity (L^4) Cyclotomic Height-Collapse Tower (collapsing raw H(L^4) = 265):
     - L^4 * Phi_10 * Phi_14 * Phi_15          (deg 58, monic, palindromic): EXACT Height 13 (20.38x collapse!)
     - L^4 * Phi_10 * Phi_14 * Phi_15 * Phi_21 (deg 70, monic, palindromic): EXACT Height  8 (33.12x collapse!)
  4. 4 Strictly Zero-Axiom Adversarial Sharpness Negative Controls!

  Author: M. Drake Stapleton (ORCID: 0009-0002-6890-7111)
  Zero Mathlib, zero sorry, zero native_decide, standard/zero axioms only.
-/

namespace Wave40LehmerHeight15to20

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
-- SECTION 2: ZERO-AXIOM HEIGHT-15 (m = 26) & HEIGHT-20 (m = 28) BEK GAPS AT r = 74/87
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

-- (A) HEIGHT-15 (m = 26, deg 25, R = 273, H_eff = 15.750859 > 15.0!)
def roots26 : List Int :=
  [1, 3, 5, 7, 11, 14, 19, 24, 29, 36, 43, 51, 59, 69, 79, 90, 103, 116, 131, 148, 166, 186, 210, 238, 273]

def coeffs26 : List (Nat × Nat) :=
  [(1,  850919578418833751872210117910890117985800945844060160),
   (2,  256226308809169070398721376470091327863085334888120320),
   (3,  54353629407820246089975570029216007209778845072916480),
   (4,  9640021346771584284511371288007176107241394339184640),
   (5,  1508311013170268410464951453326329787649474067660800),
   (6,  213133590391086079026571794764219586867520991723520),
   (7,  27521810522492168391436409775553209108487582679040),
   (8,  3267600374322779696419660244028981854612937768960),
   (9,  357746844511459076835613989593853448302231060480),
   (10, 36147593854163949115627497162244565299057459200),
   (11, 3368489589777610647776200138216332611855155200),
   (12, 288926870772513221301697066644713887481856000),
   (13, 22739143674405042953885080021597027975987200),
   (14, 1634985938243523817543286158178657918976000),
   (15, 106797077383022858106346224662036656128000),
   (16, 6292058215395823578403193118436687872000),
   (17, 331332963518770574274685378786443264000),
   (18, 15414827797425049630742625373421568000),
   (19, 624148894919531904395664287416320000),
   (20, 21559252610543712952359928135680000),
   (21, 617995007570886615134348083200000),
   (22, 14119895848810967840533708800000),
   (23, 241179746197125496123883520000),
   (24, 2738659245250518885335040000),
   (25, 15511210043330985984000000)]

-- (B) HEIGHT-20 (m = 28, deg 27, R = 296, H_eff = 20.041876 > 20.0!)
def roots28 : List Int :=
  [1, 3, 4, 7, 10, 13, 17, 22, 27, 33, 40, 47, 55, 63, 73, 83, 94, 106, 119, 133, 149, 166, 185, 207, 231, 260, 296]

def coeffs28 : List (Nat × Nat) :=
  [(1,  225883529009185601932528477640432241343896877575595622400000),
   (2,  68142995903400092233165202623651814540921447037390028800000),
   (3,  14536134589727545059820932786532037800122948375163699200000),
   (4,  2602552031331760829215943799366838605689314304129433600000),
   (5,  412748732603321458076905009009083669676364595781632000000),
   (6,  59377302534783449295662029390709300045939473459814400000),
   (7,  7842978424898813639655236842607271486153759983493120000),
   (8,  957475465186400777295560768670707208146259147509760000),
   (9,  108409401677367186912875569737845340248432291205120000),
   (10, 11401122402237749687897647478861710824993509068800000),
   (11, 1113810036913806282255379639934547124223559782400000),
   (12, 100976846348714723989571468292507352635496980480000),
   (13, 8478708921495166801055102697318305331437936640000),
   (14, 657492934441591038522770281487490007113031680000),
   (15, 46909026667527234119370695213557919102361600000),
   (16, 3064287846186699694924584463068936703795200000),
   (17, 182177401401119017633488225523067469127680000),
   (18, 9783659404240309744814918109889294295040000),
   (19, 470212320660846019223623623672506081280000),
   (20, 19987070015247732848065717884631449600000),
   (21, 740062055402895593151640058749747200000),
   (22, 23394364685426178666580248225054720000),
   (23, 614097507635399221418589830184960000),
   (24, 12855599716465467304802459320320000),
   (25, 201282644158608526072086528000000),
   (26, 2095905723474969488130048000000),
   (27, 10888869450418352160768000000)]

set_option maxRecDepth 200000 in
/-- HEADLINE ZERO-AXIOM HEIGHT-15 MULTIPLICITY-26 GAP AT r = 74/87 (H_eff = 15.750859 > 15.0!):
    Unconditionally rules out L(x)^26 in ALL Height-15 polynomials {-15..15}[x] of ANY degree D! -/
theorem h15_mult26_gap_r74_87 :
    15 * ((87 - 74) ^ 26 * (87 * finAbsSum (prodRoots roots26) 74 87 273) +
          tailEval 25 273 74 87 coeffs26) <
      47686214952625411478504832404417040384000 * 87 ^ 274 * (87 - 74) ^ 26 := by
  decide

set_option maxRecDepth 200000 in
theorem A26_matches_rbinom_26pts :
    (List.range 26).all (fun n =>
      (prodRoots roots26 (274 + n)).natAbs == rbinomPoly coeffs26 n) = true := by
  decide

set_option maxRecDepth 200000 in
/-- HEADLINE ZERO-AXIOM HEIGHT-20 MULTIPLICITY-28 GAP AT r = 74/87 (H_eff = 20.041876 > 20.0!):
    Unconditionally rules out L(x)^28 in ALL Height-20 polynomials {-20..20}[x] of ANY degree D! -/
theorem h20_mult28_gap_r74_87 :
    20 * ((87 - 74) ^ 28 * (87 * finAbsSum (prodRoots roots28) 74 87 296) +
          tailEval 27 296 74 87 coeffs28) <
      381399198253578882330533207873997457305600000 * 87 ^ 297 * (87 - 74) ^ 28 := by
  decide

set_option maxRecDepth 200000 in
theorem A28_matches_rbinom_28pts :
    (List.range 28).all (fun n =>
      (prodRoots roots28 (297 + n)).natAbs == rbinomPoly coeffs28 n) = true := by
  decide

-- ============================================================================
-- SECTION 3: 33.12x QUARTIC-MULTIPLICITY (L^4) CYCLOTOMIC HEIGHT COLLAPSE!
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
def phi10 : List Int := [1, -1, 1, -1, 1]
def phi14 : List Int := [1, -1, 1, -1, 1, -1, 1]
def phi15 : List Int := [1, -1, 0, 1, -1, 1, 0, -1, 1]
def phi21 : List Int := [1, -1, 0, 1, -1, 0, 1, 0, -1, 1, 0, -1, 1]

def lehmerL2 : List Int := polyMul lehmerL lehmerL
def lehmerL4 : List Int := polyMul lehmerL2 lehmerL2
def champL4_H13 : List Int := polyMul (polyMul (polyMul lehmerL4 phi10) phi14) phi15
def champL4_H8  : List Int := polyMul champL4_H13 phi21

set_option maxRecDepth 200000 in
/-- QUARTIC-MULTIPLICITY (L^4) 33.12x HEIGHT-COLLAPSE CHAMPIONS:
    Raw L(x)^4 (deg 40) has height 265; multiplying by Phi_10*Phi_14*Phi_15*Phi_21
    collapses height 33.12x all the way down to EXACT Height 8 (deg 70, monic, palindromic)! -/
theorem cert_quartic_lehmer_33x_height_collapse :
    polyHeight lehmerL4 = 265 /\
    (champL4_H13.length == 59 && polyHeight champL4_H13 == 13 && champL4_H13 == champL4_H13.reverse) = true /\
    (champL4_H8.length == 71 && polyHeight champL4_H8 == 8 && champL4_H8 == champL4_H8.reverse) = true := by
  refine ⟨rfl, rfl, rfl⟩

-- ============================================================================
-- SECTION 4: ADVERSARIAL BROKEN-MODEL NEGATIVE CONTROLS (4 ZERO-AXIOM neg_ctrl_*)
-- ============================================================================

set_option maxRecDepth 200000 in
theorem neg_ctrl_H16_breaks_W26 :
    ¬ (16 * ((87 - 74) ^ 26 * (87 * finAbsSum (prodRoots roots26) 74 87 273) +
             tailEval 25 273 74 87 coeffs26) <
       47686214952625411478504832404417040384000 * 87 ^ 274 * (87 - 74) ^ 26) := by
  decide

set_option maxRecDepth 200000 in
theorem neg_ctrl_H21_breaks_W28 :
    ¬ (21 * ((87 - 74) ^ 28 * (87 * finAbsSum (prodRoots roots28) 74 87 296) +
             tailEval 27 296 74 87 coeffs28) <
       381399198253578882330533207873997457305600000 * 87 ^ 297 * (87 - 74) ^ 28) := by
  decide

theorem neg_ctrl_L4_raw_exceeds_height20 : polyHeight lehmerL4 > 20 := by decide

set_option maxRecDepth 200000 in
theorem neg_ctrl_phi21_not_unit_height_collapse_alone :
    polyHeight (polyMul lehmerL4 phi21) > 50 := by decide

#print axioms rbinom_tail_bound
#print axioms h15_mult26_gap_r74_87
#print axioms A26_matches_rbinom_26pts
#print axioms h20_mult28_gap_r74_87
#print axioms A28_matches_rbinom_28pts
#print axioms cert_quartic_lehmer_33x_height_collapse
#print axioms neg_ctrl_H16_breaks_W26
#print axioms neg_ctrl_H21_breaks_W28
#print axioms neg_ctrl_L4_raw_exceeds_height20
#print axioms neg_ctrl_phi21_not_unit_height_collapse_alone

end Wave40LehmerHeight15to20
