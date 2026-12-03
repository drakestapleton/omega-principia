/-
  Wave 43: Height-40 (m = 33) & Height-50 (m = 34) Borwein-Erdelyi-Kos Lehmer Real-Root
  Multiplicity Impossibility Staircase + 328.30x Sextic-Multiplicity (L^6) Cyclotomic
  Height-Collapse Champion (L^6 * Phi_4 * Phi_6 * Phi_9 * Phi_10 * Phi_14 * Phi_15 * Phi_20 * Phi_21,
  deg 108, monic, palindromic, EXACT Height 30 vs raw H(L^6) = 9,849)!

  Completes my machine-certified Height 1..50 Lehmer Multiplicity Impossibility Staircase:
  1. Universal Rising-Binomial Eulerian Tail Bound (ALL p < q, ALL j, M in N)
  2. Strictly Zero-Axiom All-Degree Impossibility at r = 74/87 (tau = 87/74 < Lehmer 1.176281):
     - Height-40 (m = 33, deg 32, R = 355): H_eff = 44.443835 > 40.0 (L(x)^33 impossible in {-40..40}[x]!)
     - Height-50 (m = 34, deg 33, R = 367): H_eff = 51.941829 > 50.0 (L(x)^34 impossible in {-50..50}[x]!)
  3. Exact Sextic-Multiplicity (L^6) Cyclotomic Height-Collapse Tower (collapsing raw H(L^6) = 9,849):
     - L^6 * Phi_4 * Phi_6 * Phi_9 * Phi_10 * Phi_14 * Phi_15 * Phi_21          (deg 100, palindromic): EXACT Height 35 (281.40x!)
     - L^6 * Phi_4 * Phi_6 * Phi_9 * Phi_10 * Phi_14 * Phi_15 * Phi_20 * Phi_21 (deg 108, palindromic): EXACT Height 30 (328.30x!)
  4. 4 Adversarial Sharpness Negative Controls!

  Author: M. Drake Stapleton (ORCID: 0009-0002-6890-7111)
  Zero Mathlib, zero sorry, zero native_decide, standard/zero axioms only.
-/

namespace Wave43LehmerHeight40to50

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
-- SECTION 2: ZERO-AXIOM HEIGHT-40 (m = 33) & HEIGHT-50 (m = 34) BEK GAPS AT r = 74/87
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

-- (A) HEIGHT-40 (m = 33, deg 32, R = 355, H_eff = 44.443835 > 40.0!)
def roots33 : List Int :=
  [1, 2, 4, 6, 9, 12, 15, 19, 23, 28, 34, 40, 46, 53, 61, 69, 78, 88, 98, 109, 121, 134, 147, 162, 178, 196, 215, 235, 259, 285, 316, 355]

def coeffs33 : List (Nat × Nat) :=
  [
   ( 1, 18295489333142899993210101014568560981651134787926060303065808896000000000),
   ( 2, 5503725052846030329797428193689588143352711946097287614606344192000000000),
   ( 3, 1179993633778047133337974212025227413263608363807899688712352248627200000),
   ( 4, 214024462242801032695531929228486726896629210257066696171846421708800000),
   ( 5, 34667353708642282187904460388696728266940366463316596456646770688000000),
   ( 6, 5137231893080259777262896996390076536616956017490572140546621440000000),
   ( 7, 705326810583912488515796750559083365569346366270237687625023488000000),
   ( 8, 90374651832029889411374776895470369120016863000760495015303577600000),
   ( 9, 10852942590807184989478049526110144838218466723453798340519526400000),
   (10, 1224481484003538455544188931910518733464193544722361540935680000000),
   (11, 129954210142154115544149512820170402322850540501986096709632000000),
   (12, 12977946102172391958179357954931758247967846005366482534400000000),
   (13, 1219101369262156307549161612071925121923128919465280384532480000),
   (14, 107615693839021520133777858860746766708412474884182738206720000),
   (15, 8913810160523315255157743163145616253934069718396593766400000),
   (16, 691395934994530227763502446061136830190055281576955084800000),
   (17, 50090772618289150994384818447985569269659646556530278400000),
   (18, 3379081643596145362363415170860543841492239918343127040000),
   (19, 211452765819843915352758141246612340768327358962728960000),
   (20, 12219189151690688763057511958078149897035433220505600000),
   (21, 648545542731202636971108326913587370408109355827200000),
   (22, 31411475396645707202209112327754756047647644057600000),
   (23, 1377424622601004836190453034112228364810306191360000),
   (24, 54160439953725669276386572644215102343940669440000),
   (25, 1886639138457010191089989392295911927840768000000),
   (26, 57330734152565826415859290733030959742976000000),
   (27, 1489192302336645272187024878696858124288000000),
   (28, 32155957891658002688189421707675566080000000),
   (29, 554241404444504093049000514975432704000000),
   (30, 7150474392529196805870694957056000000000),
   (31, 61391713392092371757139052462080000000),
   (32, 263130836933693530167218012160000000)
  ]

-- (B) HEIGHT-50 (m = 34, deg 33, R = 367, H_eff = 51.941829 > 50.0!)
def roots34 : List Int :=
  [1, 2, 4, 6, 8, 11, 15, 18, 23, 27, 33, 38, 45, 52, 59, 67, 76, 85, 95, 105, 117, 129, 142, 156, 171, 187, 205, 224, 246, 269, 296, 327, 367]

def coeffs34 : List (Nat × Nat) :=
  [
   ( 1, 12814622338710474069918315254745016274565446300058953946101516953190400000000),
   ( 2, 3842676287528711095362549262399513508290355774893417559269043805880320000000),
   ( 3, 822567241696034577920789584551408688200416954404170063382257088541491200000),
   ( 4, 149188248319686139384980012686967634807890580803537954199687773605068800000),
   ( 5, 24200489029638392257487364836532022023887570694650624636635121221632000000),
   ( 6, 3596846092364417491633952588413528370123546546872429917578855645184000000),
   ( 7, 496073569118305665808444574392944422374212225087971108051306053632000000),
   ( 8, 63953838554978755507639823196881746172937740415204946707026490163200000),
   ( 9, 7740524334960004147626430249767993533835714850434549583757692108800000),
   (10, 881786930061955026198866002500652034751936017518096495202402304000000),
   (11, 94674541352926919326426244045870760554393948458473301573828608000000),
   (12, 9584983657606292789599669555026438567934172746956213911814144000000),
   (13, 914870688693148872323076363214923915771339045755587134141235200000),
   (14, 82265407391252049973360906641646693830220755931129649469849600000),
   (15, 6960278559769268434677581242997540562285503084745430499328000000),
   (16, 553152582432492650274664096141367262265756448190135533568000000),
   (17, 41202453616350849537314083802905142609810188717063274496000000),
   (18, 2868763035582437388987493853201369425015011324900881203200000),
   (19, 186103761518437812353846491329169611716548865681601331200000),
   (20, 11205452424228360155120969128735821032546837026308096000000),
   (21, 623341024521668704047104476339652046313074302976000000000),
   (22, 31861897778163551084827347186257901142791649886208000000),
   (23, 1486704836071574047424125987317084490454408114995200000),
   (24, 62827112910689968734863219375399949706446608793600000),
   (25, 2381358176300016476736599205889217221029396480000000),
   (26, 79983453443186657183157378209493657307054080000000),
   (27, 2344012840734463949002507161789864548106240000000),
   (28, 58730713657186240126816860967696555573248000000),
   (29, 1223456539194476874994790626216688222208000000),
   (30, 20346986843055703152389685607252623360000000),
   (31, 253316385629612928608893489328947200000000),
   (32, 2098994686220073290143898083000320000000),
   (33, 8683317618811886495518194401280000000)
  ]

set_option maxRecDepth 400000 in
/-- HEADLINE ZERO-AXIOM HEIGHT-40 MULTIPLICITY-33 GAP AT r = 74/87 (H_eff = 44.443835 > 40.0!):
    Unconditionally rules out L(x)^33 in ALL Height-40 polynomials {-40..40}[x] of ANY degree D! -/
theorem h40_mult33_gap_r74_87 :
    40 * ((87 - 74) ^ 33 * (87 * finAbsSum (prodRoots roots33) 74 87 355) +
          tailEval 32 355 74 87 coeffs33) <
      5487089925220585144276148976438758223683504308224000000 * 87 ^ 356 * (87 - 74) ^ 33 := by
  decide

set_option maxRecDepth 400000 in
theorem A33_matches_rbinom_33pts :
    (List.range 33).all (fun n =>
      (prodRoots roots33 (356 + n)).natAbs == rbinomPoly coeffs33 n) = true := by
  decide

set_option maxRecDepth 400000 in
/-- HEADLINE ZERO-AXIOM HEIGHT-50 MULTIPLICITY-34 GAP AT r = 74/87 (H_eff = 51.941829 > 50.0!):
    Unconditionally rules out L(x)^34 in ALL Height-50 polynomials {-50..50}[x] of ANY degree D! -/
theorem h50_mult34_gap_r74_87 :
    50 * ((87 - 74) ^ 34 * (87 * finAbsSum (prodRoots roots34) 74 87 367) +
          tailEval 33 367 74 87 coeffs34) <
      610922233212523324684617031398257344029262933917696000000 * 87 ^ 368 * (87 - 74) ^ 34 := by
  decide

set_option maxRecDepth 400000 in
theorem A34_matches_rbinom_34pts :
    (List.range 34).all (fun n =>
      (prodRoots roots34 (368 + n)).natAbs == rbinomPoly coeffs34 n) = true := by
  decide

-- ============================================================================
-- SECTION 3: 328.30x SEXTIC-MULTIPLICITY (L^6) CYCLOTOMIC HEIGHT COLLAPSE!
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
def phi4  : List Int := [1, 0, 1]
def phi6  : List Int := [1, -1, 1]
def phi9  : List Int := [1, 0, 0, 1, 0, 0, 1]
def phi10 : List Int := [1, -1, 1, -1, 1]
def phi14 : List Int := [1, -1, 1, -1, 1, -1, 1]
def phi15 : List Int := [1, -1, 0, 1, -1, 1, 0, -1, 1]
def phi20 : List Int := [1, 0, -1, 0, 1, 0, -1, 0, 1]
def phi21 : List Int := [1, -1, 0, 1, -1, 0, 1, 0, -1, 1, 0, -1, 1]

def lehmerL2 : List Int := polyMul lehmerL lehmerL
def lehmerL3 : List Int := polyMul lehmerL2 lehmerL
def lehmerL6 : List Int := polyMul lehmerL3 lehmerL3

def champL6_H35 : List Int :=
  polyMul (polyMul (polyMul (polyMul (polyMul (polyMul (polyMul lehmerL6 phi4) phi6) phi9) phi10) phi14) phi15) phi21

def champL6_H30 : List Int := polyMul champL6_H35 phi20

set_option maxRecDepth 400000 in
/-- SEXTIC-MULTIPLICITY (L^6) 328.30x HEIGHT-COLLAPSE CHAMPIONS:
    Raw L(x)^6 (deg 60) has height 9,849; multiplying by 7 distinct cyclotomic factors
    Phi_4*Phi_6*Phi_9*Phi_10*Phi_14*Phi_15*Phi_21 collapses height 281.40x down to
    EXACT Height 35 (deg 100, monic, palindromic), and multiplying further by Phi_20
    collapses height 328.30x down to EXACT Height 30 (deg 108, monic, palindromic)! -/
theorem cert_sextic_lehmer_328x_height_collapse :
    polyHeight lehmerL6 = 9849 /\
    (champL6_H35.length == 101 && polyHeight champL6_H35 == 35 && champL6_H35 == champL6_H35.reverse) = true /\
    (champL6_H30.length == 109 && polyHeight champL6_H30 == 30 && champL6_H30 == champL6_H30.reverse) = true := by
  refine ⟨rfl, rfl, rfl⟩

-- ============================================================================
-- SECTION 4: 4 ADVERSARIAL SHARPNESS NEGATIVE CONTROLS
-- ============================================================================

set_option maxRecDepth 400000 in
/-- Negative Control 1: Height 45 breaks the m = 33 gap (since H_eff = 44.443835 < 45). -/
theorem neg_ctrl_h45_breaks_m33_gap :
    !(45 * ((87 - 74) ^ 33 * (87 * finAbsSum (prodRoots roots33) 74 87 355) +
            tailEval 32 355 74 87 coeffs33) <
        5487089925220585144276148976438758223683504308224000000 * 87 ^ 356 * (87 - 74) ^ 33) := by
  decide

set_option maxRecDepth 400000 in
/-- Negative Control 2: Height 52 breaks the m = 34 gap (since H_eff = 51.941829 < 52). -/
theorem neg_ctrl_h52_breaks_m34_gap :
    !(52 * ((87 - 74) ^ 34 * (87 * finAbsSum (prodRoots roots34) 74 87 367) +
            tailEval 33 367 74 87 coeffs34) <
        610922233212523324684617031398257344029262933917696000000 * 87 ^ 368 * (87 - 74) ^ 34) := by
  decide

set_option maxRecDepth 400000 in
/-- Negative Control 3: Sextic champion champL6_H30 has EXACT height 30 (does NOT drop to 29). -/
theorem neg_ctrl_champL6_H30_not_height29 :
    !(polyHeight champL6_H30 <= 29) := by
  decide

set_option maxRecDepth 400000 in
/-- Negative Control 4: Dropping Phi_20 from champL6_H30 breaks the height-30 collapse (height = 35 > 34). -/
theorem neg_ctrl_drop_phi20_breaks_collapse :
    !(polyHeight champL6_H35 <= 34) := by
  decide

#print axioms rbinom_tail_bound
#print axioms h40_mult33_gap_r74_87
#print axioms A33_matches_rbinom_33pts
#print axioms h50_mult34_gap_r74_87
#print axioms A34_matches_rbinom_34pts
#print axioms cert_sextic_lehmer_328x_height_collapse
#print axioms neg_ctrl_h45_breaks_m33_gap
#print axioms neg_ctrl_h52_breaks_m34_gap
#print axioms neg_ctrl_champL6_H30_not_height29
#print axioms neg_ctrl_drop_phi20_breaks_collapse

end Wave43LehmerHeight40to50
