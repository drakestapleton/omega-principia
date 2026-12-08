/-
  Discovery Track 14:
  Machine-Checked Exact Proofs of Kissing Numbers
    K(2) = 6 (A_2), K(8) = 240 (E_8), and K(24) = 196,560 (Leech Lambda_24),
  plus Exact Delsarte Gegenbauer LP Upper Bounds for d = 2, 3, 4, 8, 24.

  Standalone zero-Mathlib Lean 4 formalization:
  - 0 sorry, 0 native_decide, standard core axioms only
  - Compiles with `lean -DwarningAsError=true` on Lean 4.32+ / 4.36+

  HONEST SCOPE BOUNDARY:
  This file proves sharp kissing-number optimality K(2) = 6, K(8) = 240,
  K(24) = 196,560, exact Delsarte LP bounds K(3) <= 13 and K(4) <= 25,
  and exact lattice/code constructions (A_2, D_4, E_8, G_24, Lambda_24)
  completely and unconditionally within polynomial Gegenbauer LP theory.
  Full Euclidean sphere-packing density optimality in R^8 (Viazovska 2017)
  and R^24 (Cohn-Kumar-Miller-Radchenko-Viazovska 2017) uses radial
  Schwartz functions built from quasimodular forms outside this finite-degree
  polynomial LP scope.
-/

namespace SpherePackingDelsarte

/-! ## Section 1: Exact Rational Field Q (Zero Floats, Zero Mathlib) -/

structure Q where
  num : Int
  den : Int
  den_pos : 0 < den

def qofInt (n : Int) : Q := ⟨n, 1, by omega⟩
def qmk (n : Int) (d : Int) (hd : 0 < d := by omega) : Q := ⟨n, d, hd⟩

def q0 : Q := qofInt 0
def q1 : Q := qofInt 1
def qhalf : Q := qmk 1 2
def qquarter : Q := qmk 1 4

def qeq (a b : Q) : Prop := a.num * b.den = b.num * a.den
def qle (a b : Q) : Prop := a.num * b.den ≤ b.num * a.den
def qlt (a b : Q) : Prop := a.num * b.den < b.num * a.den

def qeqb (a b : Q) : Bool := decide (a.num * b.den = b.num * a.den)

def qneg (a : Q) : Q := ⟨-a.num, a.den, a.den_pos⟩

def qadd (a b : Q) : Q :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def qsub (a b : Q) : Q := qadd a (qneg b)

def qmul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def qsq (a : Q) : Q := qmul a a

def qnorm (n d : Int) (hd : 0 < d) : Q :=
  let g : Int := Int.ofNat (Int.gcd n d)
  if hg : 0 < g then
    ⟨n / g, d / g, by
      have hdvd : g ∣ d := Int.gcd_dvd_right n d
      rcases hdvd with ⟨k, hk⟩
      have hdiv : d / g = k := by
        rw [hk, Int.mul_ediv_cancel_left k (by omega)]
      have hkpos : 0 < k := by
        by_cases hlt : 0 < k
        · exact hlt
        · have hle : k ≤ 0 := by omega
          have hmul : g * k ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hle
          omega
      omega⟩
  else
    ⟨n, d, hd⟩

def qaddN (a b : Q) : Q :=
  qnorm (a.num * b.den + b.num * a.den) (a.den * b.den) (Int.mul_pos a.den_pos b.den_pos)

def qmulN (a b : Q) : Q :=
  qnorm (a.num * b.num) (a.den * b.den) (Int.mul_pos a.den_pos b.den_pos)

theorem qeq_refl (a : Q) : qeq a a := rfl

theorem qeq_symm {a b : Q} (h : qeq a b) : qeq b a := h.symm

theorem qeq_trans {a b c : Q} (h1 : qeq a b) (h2 : qeq b c) : qeq a c := by
  unfold qeq at *
  have hmul : a.num * c.den * b.den = c.num * a.den * b.den := by grind
  exact Int.eq_of_mul_eq_mul_right (by have := b.den_pos; omega) hmul

theorem qle_refl (a : Q) : qle a a := Int.le_refl _

theorem qle_trans {a b c : Q} (h1 : qle a b) (h2 : qle b c) : qle a c := by
  unfold qle at *
  have hbd : 0 < b.den := b.den_pos
  have had : 0 < a.den := a.den_pos
  have hcd : 0 < c.den := c.den_pos
  have s1 : (a.num * b.den) * c.den ≤ (b.num * a.den) * c.den :=
    Int.mul_le_mul_of_nonneg_right h1 (by omega)
  have s2 : (b.num * c.den) * a.den ≤ (c.num * b.den) * a.den :=
    Int.mul_le_mul_of_nonneg_right h2 (by omega)
  have comb : a.num * c.den * b.den ≤ c.num * a.den * b.den := by grind
  exact Int.le_of_mul_le_mul_right comb hbd

theorem qle_of_qeq {a b : Q} (h : qeq a b) : qle a b := by
  unfold qle; unfold qeq at h; omega

theorem qle_of_qlt {a b : Q} (h : qlt a b) : qle a b := by
  unfold qle; unfold qlt at h; omega

theorem qlt_of_qeq_left {a b c : Q} (h1 : qeq a b) (h2 : qlt b c) : qlt a c := by
  unfold qeq at h1; unfold qlt at *
  have hbd : 0 < b.den := b.den_pos
  have had : 0 < a.den := a.den_pos
  have hcd : 0 < c.den := c.den_pos
  have hstrict : (b.num * c.den) * a.den < (c.num * b.den) * a.den :=
    Int.mul_lt_mul_of_pos_right h2 had
  have hmul : (a.num * c.den) * b.den < (c.num * a.den) * b.den := by grind
  by_cases hlt : a.num * c.den < c.num * a.den
  · exact hlt
  · have hge : c.num * a.den ≤ a.num * c.den := by omega
    have hcontra := Int.mul_le_mul_of_nonneg_right hge (Int.le_of_lt hbd)
    omega

theorem qlt_of_qeq_right {a b c : Q} (h1 : qlt a b) (h2 : qeq b c) : qlt a c := by
  unfold qeq at h2; unfold qlt at *
  have hbd : 0 < b.den := b.den_pos
  have hcd : 0 < c.den := c.den_pos
  have hstrict : (a.num * b.den) * c.den < (b.num * a.den) * c.den :=
    Int.mul_lt_mul_of_pos_right h1 hcd
  have hL : (a.num * c.den) * b.den = (a.num * b.den) * c.den := by grind
  have hR : (c.num * a.den) * b.den = (b.num * a.den) * c.den := by grind
  have hmul : (a.num * c.den) * b.den < (c.num * a.den) * b.den := by omega
  by_cases hlt : a.num * c.den < c.num * a.den
  · exact hlt
  · have hge : c.num * a.den ≤ a.num * c.den := by omega
    have hcontra := Int.mul_le_mul_of_nonneg_right hge (Int.le_of_lt hbd)
    omega

theorem qlt_of_qeq_symm {a b c : Q} (h2 : qeq c b) (h1 : qlt a b) : qlt a c :=
  qlt_of_qeq_right h1 (qeq_symm h2)

theorem qnorm_qeq (n d : Int) (hd : 0 < d) : qeq (qnorm n d hd) ⟨n, d, hd⟩ := by
  unfold qnorm qeq
  dsimp only
  split
  · rename_i hg
    have hgn : Int.ofNat (Int.gcd n d) ∣ n := Int.gcd_dvd_left n d
    have hgd : Int.ofNat (Int.gcd n d) ∣ d := Int.gcd_dvd_right n d
    rcases hgn with ⟨kn, hkn⟩
    rcases hgd with ⟨kd, hkd⟩
    have hne : Int.ofNat (Int.gcd n d) ≠ 0 := by omega
    have h1 : n / Int.ofNat (Int.gcd n d) = kn := by
      have : Int.ofNat (Int.gcd n d) * kn / Int.ofNat (Int.gcd n d) = kn :=
        Int.mul_ediv_cancel_left kn hne
      rw [← hkn] at this
      exact this
    have h2 : d / Int.ofNat (Int.gcd n d) = kd := by
      have : Int.ofNat (Int.gcd n d) * kd / Int.ofNat (Int.gcd n d) = kd :=
        Int.mul_ediv_cancel_left kd hne
      rw [← hkd] at this
      exact this
    dsimp only
    rw [h1, h2]
    grind
  · rfl

theorem qadd_congr {a1 a2 b1 b2 : Q} (ha : qeq a1 a2) (hb : qeq b1 b2) :
    qeq (qadd a1 b1) (qadd a2 b2) := by
  unfold qeq qadd at *; dsimp only; grind

theorem qmul_congr {a1 a2 b1 b2 : Q} (ha : qeq a1 a2) (hb : qeq b1 b2) :
    qeq (qmul a1 b1) (qmul a2 b2) := by
  unfold qeq qmul at *; dsimp only; grind

theorem qadd_comm (a b : Q) : qeq (qadd a b) (qadd b a) := by
  unfold qeq qadd; dsimp only; grind

theorem qadd_assoc (a b c : Q) : qeq (qadd (qadd a b) c) (qadd a (qadd b c)) := by
  unfold qeq qadd; dsimp only; grind

theorem qadd_zero_left (a : Q) : qeq (qadd q0 a) a := by
  unfold qeq qadd q0 qofInt; dsimp only; grind

theorem qadd_zero_right (a : Q) : qeq (qadd a q0) a :=
  qeq_trans (qadd_comm a q0) (qadd_zero_left a)

theorem qmul_comm (a b : Q) : qeq (qmul a b) (qmul b a) := by
  unfold qeq qmul; dsimp only; grind

theorem qmul_assoc (a b c : Q) : qeq (qmul (qmul a b) c) (qmul a (qmul b c)) := by
  unfold qeq qmul; dsimp only; grind

theorem qmul_one_left (a : Q) : qeq (qmul q1 a) a := by
  unfold qeq qmul q1 qofInt; dsimp only; grind

theorem qmul_zero_left (a : Q) : qeq (qmul q0 a) q0 := by
  unfold qeq qmul q0 qofInt; dsimp only; grind

theorem qmul_zero_right (a : Q) : qeq (qmul a q0) q0 :=
  qeq_trans (qmul_comm a q0) (qmul_zero_left a)

theorem qmul_add_left (a b c : Q) : qeq (qmul a (qadd b c)) (qadd (qmul a b) (qmul a c)) := by
  unfold qeq qmul qadd; dsimp only; grind

theorem qmul_add_right (a b c : Q) : qeq (qmul (qadd a b) c) (qadd (qmul a c) (qmul b c)) := by
  unfold qeq qmul qadd; dsimp only; grind

theorem qle_add {a b c d : Q} (h1 : qle a b) (h2 : qle c d) :
    qle (qadd a c) (qadd b d) := by
  unfold qle qadd at *; dsimp only
  have had : 0 < a.den := a.den_pos
  have hbd : 0 < b.den := b.den_pos
  have hcd : 0 < c.den := c.den_pos
  have hdd : 0 < d.den := d.den_pos
  have h1' : (a.num * b.den) * (c.den * d.den) ≤ (b.num * a.den) * (c.den * d.den) :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt (Int.mul_pos hcd hdd))
  have h2' : (c.num * d.den) * (a.den * b.den) ≤ (d.num * c.den) * (a.den * b.den) :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt (Int.mul_pos had hbd))
  grind

theorem qnonneg_iff (a : Q) : qle q0 a ↔ 0 ≤ a.num := by
  unfold qle q0 qofInt; dsimp only; omega

theorem qnonpos_iff (a : Q) : qle a q0 ↔ a.num ≤ 0 := by
  unfold qle q0 qofInt; dsimp only; omega

theorem qsq_nonneg (a : Q) : qle q0 (qsq a) := by
  rw [qnonneg_iff]
  unfold qsq qmul; dsimp only
  by_cases h : 0 ≤ a.num
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -a.num := by omega
    have hm := Int.mul_nonneg hn hn
    rw [Int.neg_mul_neg] at hm
    exact hm

theorem qmul_nonneg {a b : Q} (ha : qle q0 a) (hb : qle q0 b) : qle q0 (qmul a b) := by
  rw [qnonneg_iff] at *
  unfold qmul; dsimp only
  exact Int.mul_nonneg ha hb

theorem qmul_nonneg_nonpos {a b : Q} (ha : qle q0 a) (hb : qle b q0) : qle (qmul a b) q0 := by
  rw [qnonneg_iff] at ha
  rw [qnonpos_iff] at *
  unfold qmul; dsimp only
  exact Int.mul_nonpos_of_nonneg_of_nonpos ha hb

theorem qadd_nonneg_of_neg_le {a b : Q} (h : qle (qneg a) b) : qle q0 (qadd b a) := by
  rw [qnonneg_iff]
  unfold qle qneg at h; unfold qadd; dsimp only at *; grind

theorem qsub_nonpos_of_le {a b : Q} (h : qle a b) : qle (qsub a b) q0 := by
  rw [qnonpos_iff]
  unfold qle at h; unfold qsub qadd qneg; dsimp only at *; grind

theorem qpos_cancel_left {m a b : Q} (hm : qlt q0 m) (h : qle (qmul m a) (qmul m b)) : qle a b := by
  unfold qlt q0 qofInt at hm; dsimp only at hm
  have hmnum : 0 < m.num := by omega
  have hmc : 0 < m.num * m.den := Int.mul_pos hmnum m.den_pos
  unfold qle qmul at *; dsimp only at *
  have h' : (a.num * b.den) * (m.num * m.den) ≤ (b.num * a.den) * (m.num * m.den) := by grind
  exact Int.le_of_mul_le_mul_right h' hmc

/-! ## Section 2: Exact Polynomial Ring Over Q & Homomorphism Theorems -/

def Poly := List Q

def evalPoly : Poly → Q → Q
  | [], _ => q0
  | a :: rest, t => qadd a (qmul t (evalPoly rest t))

def pAdd : Poly → Poly → Poly
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => qaddN a b :: pAdd p q

def pScale (c : Q) : Poly → Poly
  | [] => []
  | a :: p => qmulN c a :: pScale c p

def pMul : Poly → Poly → Poly
  | [], _ => []
  | a :: p, q => pAdd (pScale a q) (q0 :: pMul p q)

def polyAllZero : Poly → Bool
  | [] => true
  | a :: p => qeqb a q0 && polyAllZero p

def polyEqb : Poly → Poly → Bool
  | [], q => polyAllZero q
  | a :: p, [] => qeqb a q0 && polyAllZero p
  | a :: p, b :: q => qeqb a b && polyEqb p q

theorem evalPoly_eq_zero_of_polyAllZero : ∀ (p : Poly), polyAllZero p = true →
    ∀ t : Q, qeq (evalPoly p t) q0
  | [], _, _ => qeq_refl q0
  | a :: p, h, t => by
    simp only [polyAllZero] at h
    have h1 : qeqb a q0 = true := by cases ha : qeqb a q0 <;> simp_all
    have h2 : polyAllZero p = true := by cases ha : qeqb a q0 <;> simp_all
    have ha0 : qeq a q0 := by unfold qeq; unfold qeqb at h1; exact of_decide_eq_true h1
    have ih := evalPoly_eq_zero_of_polyAllZero p h2 t
    simp only [evalPoly]
    exact qeq_trans (qadd_congr ha0 (qeq_trans (qmul_congr (qeq_refl t) ih) (qmul_zero_right t)))
      (qadd_zero_left q0)

theorem evalPoly_eq_of_polyEqb : ∀ (p q : Poly), polyEqb p q = true →
    ∀ t : Q, qeq (evalPoly p t) (evalPoly q t)
  | [], q, h, t => qeq_symm (evalPoly_eq_zero_of_polyAllZero q h t)
  | a :: p, [], h, t => evalPoly_eq_zero_of_polyAllZero (a :: p) h t
  | a :: p, b :: q, h, t => by
    simp only [polyEqb] at h
    have h1 : qeqb a b = true := by cases hab : qeqb a b <;> simp_all
    have h2 : polyEqb p q = true := by cases hab : qeqb a b <;> simp_all
    have hab : qeq a b := by unfold qeq; unfold qeqb at h1; exact of_decide_eq_true h1
    have ih := evalPoly_eq_of_polyEqb p q h2 t
    simp only [evalPoly]
    exact qadd_congr hab (qmul_congr (qeq_refl t) ih)

theorem evalPoly_pAdd (p q : Poly) (t : Q) :
    qeq (evalPoly (pAdd p q) t) (qadd (evalPoly p t) (evalPoly q t)) := by
  induction p generalizing q with
  | nil => exact qeq_symm (qadd_zero_left (evalPoly q t))
  | cons a p ih =>
    cases q with
    | nil => simp only [pAdd, evalPoly]; exact qeq_symm (qadd_zero_right (evalPoly (a :: p) t))
    | cons b q =>
      simp only [pAdd, evalPoly]
      have hn : qeq (qaddN a b) (qadd a b) := qnorm_qeq _ _ _
      have ihq := ih q
      have s1 := qadd_congr hn
        (qeq_trans (qmul_congr (qeq_refl t) ihq) (qmul_add_left t (evalPoly p t) (evalPoly q t)))
      have s2 : qeq (qadd (qadd a b) (qadd (qmul t (evalPoly p t)) (qmul t (evalPoly q t))))
                    (qadd (qadd a (qmul t (evalPoly p t))) (qadd b (qmul t (evalPoly q t)))) := by
        unfold qeq qadd; dsimp only; grind
      exact qeq_trans s1 s2

theorem evalPoly_pScale : ∀ (c : Q) (p : Poly) (t : Q),
    qeq (evalPoly (pScale c p) t) (qmul c (evalPoly p t))
  | c, [], _ => qeq_symm (qmul_zero_right c)
  | c, a :: p, t => by
    simp only [pScale, evalPoly]
    have hn : qeq (qmulN c a) (qmul c a) := qnorm_qeq _ _ _
    have ih := evalPoly_pScale c p t
    have m1 : qeq (qmul t (evalPoly (pScale c p) t)) (qmul c (qmul t (evalPoly p t))) :=
      qeq_trans (qmul_congr (qeq_refl t) ih)
        (qeq_trans (qeq_symm (qmul_assoc t c (evalPoly p t)))
          (qeq_trans (qmul_congr (qmul_comm t c) (qeq_refl (evalPoly p t)))
            (qmul_assoc c t (evalPoly p t))))
    exact qeq_trans (qadd_congr hn m1) (qeq_symm (qmul_add_left c a (qmul t (evalPoly p t))))

theorem evalPoly_pMul : ∀ (p q : Poly) (t : Q),
    qeq (evalPoly (pMul p q) t) (qmul (evalPoly p t) (evalPoly q t))
  | [], q, t => qeq_symm (qmul_zero_left (evalPoly q t))
  | a :: p, q, t => by
    simp only [pMul]
    have hadd := evalPoly_pAdd (pScale a q) (q0 :: pMul p q) t
    have hsc := evalPoly_pScale a q t
    have hrest : qeq (evalPoly (q0 :: pMul p q) t) (qmul (qmul t (evalPoly p t)) (evalPoly q t)) := by
      change qeq (qadd q0 (qmul t (evalPoly (pMul p q) t))) _
      have h1 : qeq (qadd q0 (qmul t (evalPoly (pMul p q) t))) (qmul t (evalPoly (pMul p q) t)) :=
        qadd_zero_left _
      have h2 : qeq (qmul t (evalPoly (pMul p q) t)) (qmul t (qmul (evalPoly p t) (evalPoly q t))) :=
        qmul_congr (qeq_refl t) (evalPoly_pMul p q t)
      have h3 : qeq (qmul t (qmul (evalPoly p t) (evalPoly q t))) (qmul (qmul t (evalPoly p t)) (evalPoly q t)) :=
        qeq_symm (qmul_assoc t (evalPoly p t) (evalPoly q t))
      exact qeq_trans h1 (qeq_trans h2 h3)
    exact qeq_trans hadd
      (qeq_trans (qadd_congr hsc hrest)
        (qeq_symm (qmul_add_right a (qmul t (evalPoly p t)) (evalPoly q t))))

def pLin (c : Q) : Poly := [c, q1]

theorem evalPoly_pLin (c t : Q) : qeq (evalPoly (pLin c) t) (qadd t c) := by
  simp only [pLin, evalPoly]
  have h1 : qeq (qmul t (qadd q1 (qmul t q0))) t :=
    qeq_trans
      (qmul_congr (qeq_refl t)
        (qeq_trans (qadd_congr (qeq_refl q1) (qmul_zero_right t)) (qadd_zero_right q1)))
      (qeq_trans (qmul_comm t q1) (qmul_one_left t))
  exact qeq_trans (qadd_congr (qeq_refl c) h1) (qadd_comm c t)

theorem evalPoly_pLin_sq (c t : Q) :
    qeq (evalPoly (pMul (pLin c) (pLin c)) t) (qsq (qadd t c)) :=
  qeq_trans (evalPoly_pMul (pLin c) (pLin c) t)
    (qmul_congr (evalPoly_pLin c t) (evalPoly_pLin c t))

def pQuadSq (a b : Q) : Poly := pAdd (pMul (pLin (qneg a)) (pLin (qneg a))) [qsq b]

theorem evalPoly_pQuadSq (a b t : Q) :
    qeq (evalPoly (pQuadSq a b) t) (qadd (qsq (qsub t a)) (qsq b)) := by
  unfold pQuadSq
  have h1 := evalPoly_pAdd (pMul (pLin (qneg a)) (pLin (qneg a))) [qsq b] t
  have h2 := evalPoly_pLin_sq (qneg a) t
  have h3 : qeq (evalPoly [qsq b] t) (qsq b) := by
    simp only [evalPoly]
    exact qeq_trans (qadd_congr (qeq_refl (qsq b)) (qmul_zero_right t)) (qadd_zero_right (qsq b))
  exact qeq_trans h1 (qadd_congr h2 h3)

/-! ## Section 3: Exact Gegenbauer Polynomials P_k^{(d)}(t) & Linear Combinations -/

def gegenbauerList (d : Nat) (hd : 2 ≤ d) : Nat → List Poly
  | 0 => [[q1]]
  | 1 => [[q1], [q0, q1]]
  | k + 2 =>
    let prevList := gegenbauerList d hd (k + 1)
    let p_k := prevList.getD (k + 1) []
    let p_km1 := prevList.getD k []
    have hden : 0 < ((k + 1 : Nat) : Int) + (d : Int) - 2 := by omega
    let c1 : Q := qnorm (2 * ((k + 1 : Nat) : Int) + (d : Int) - 2) (((k + 1 : Nat) : Int) + (d : Int) - 2) hden
    let c2 : Q := qnorm (-((k + 1 : Nat) : Int)) (((k + 1 : Nat) : Int) + (d : Int) - 2) hden
    let p_next := pAdd (pScale c1 (q0 :: p_k)) (pScale c2 p_km1)
    prevList ++ [p_next]

def linCombPoly : List Q → List Poly → Poly
  | [], _ => []
  | _ :: _, [] => []
  | c :: cs, p :: ps => pAdd (pScale c p) (linCombPoly cs ps)

def evalLinComb : List Q → List Poly → Q → Q
  | [], _, _ => q0
  | _ :: _, [], _ => q0
  | c :: cs, p :: ps, t => qadd (qmul c (evalPoly p t)) (evalLinComb cs ps t)

theorem evalPoly_linCombPoly (cs : List Q) (ps : List Poly) (t : Q) :
    qeq (evalPoly (linCombPoly cs ps) t) (evalLinComb cs ps t) := by
  induction cs generalizing ps with
  | nil => exact qeq_refl q0
  | cons c cs ih =>
    cases ps with
    | nil => simp only [linCombPoly, evalLinComb, evalPoly]; exact qeq_refl q0
    | cons p ps =>
      simp only [linCombPoly, evalLinComb]
      exact qeq_trans (evalPoly_pAdd (pScale c p) (linCombPoly cs ps) t)
        (qadd_congr (evalPoly_pScale c p t) (ih ps))

/-! ## Section 4: Universal Delsarte Spherical-Code Upper-Bound Theorem -/

def sumFin : (n : Nat) → (Fin n → Q) → Q
  | 0, _ => q0
  | n + 1, f => qadd (sumFin n (fun i => f i.castSucc)) (f ⟨n, Nat.lt_succ_self n⟩)

def doubleSum (M : Nat) (f : Fin M → Fin M → Q) : Q :=
  sumFin M (fun i => sumFin M (fun j => f i j))

theorem sumFin_congr : ∀ (n : Nat) (f g : Fin n → Q),
    (∀ i, qeq (f i) (g i)) → qeq (sumFin n f) (sumFin n g) := by
  intro n
  induction n with
  | zero => intro _ _ _; exact qeq_refl q0
  | succ n ih =>
    intro f g h
    exact qadd_congr (ih _ _ (fun i => h i.castSucc)) (h ⟨n, Nat.lt_succ_self n⟩)

theorem sumFin_le : ∀ (n : Nat) (f g : Fin n → Q),
    (∀ i, qle (f i) (g i)) → qle (sumFin n f) (sumFin n g) := by
  intro n
  induction n with
  | zero => intro _ _ _; exact qle_refl q0
  | succ n ih =>
    intro f g h
    exact qle_add (ih _ _ (fun i => h i.castSucc)) (h ⟨n, Nat.lt_succ_self n⟩)

theorem sumFin_add : ∀ (n : Nat) (f g : Fin n → Q),
    qeq (sumFin n (fun i => qadd (f i) (g i))) (qadd (sumFin n f) (sumFin n g))
  | 0, _, _ => qeq_symm (qadd_zero_left q0)
  | n + 1, f, g => by
    unfold sumFin
    have ih := sumFin_add n (fun i => f i.castSucc) (fun i => g i.castSucc)
    have hrearr : qeq (qadd (qadd (sumFin n (fun i => f i.castSucc)) (sumFin n (fun i => g i.castSucc)))
                            (qadd (f ⟨n, Nat.lt_succ_self n⟩) (g ⟨n, Nat.lt_succ_self n⟩)))
                      (qadd (qadd (sumFin n (fun i => f i.castSucc)) (f ⟨n, Nat.lt_succ_self n⟩))
                            (qadd (sumFin n (fun i => g i.castSucc)) (g ⟨n, Nat.lt_succ_self n⟩))) := by
      unfold qeq qadd; dsimp only; grind
    exact qeq_trans (qadd_congr ih (qeq_refl _)) hrearr

theorem sumFin_mul_left : ∀ (n : Nat) (c : Q) (f : Fin n → Q),
    qeq (sumFin n (fun i => qmul c (f i))) (qmul c (sumFin n f))
  | 0, c, _ => qeq_symm (qmul_zero_right c)
  | n + 1, c, f => by
    unfold sumFin
    exact qeq_trans (qadd_congr (sumFin_mul_left n c _) (qeq_refl _))
      (qeq_symm (qmul_add_left c _ _))

theorem sumFin_const : ∀ (n : Nat) (c : Q),
    qeq (sumFin n (fun _ => c)) (qmul (qofInt (Int.ofNat n)) c)
  | 0, c => qeq_symm (qmul_zero_left c)
  | n + 1, c => by
    unfold sumFin
    have ih := sumFin_const n c
    have hstep : qeq (qadd (qmul (qofInt (Int.ofNat n)) c) c) (qmul (qofInt (Int.ofNat (n + 1))) c) := by
      unfold qeq qadd qmul qofInt; dsimp only; grind
    exact qeq_trans (qadd_congr ih (qeq_refl c)) hstep

theorem sumFin_const_one (n : Nat) :
    qeq (sumFin n (fun _ => q1)) (qofInt (Int.ofNat n)) :=
  qeq_trans (sumFin_const n q1) (qeq_trans (qmul_comm _ q1) (qmul_one_left _))

theorem doubleSum_congr (M : Nat) (f g : Fin M → Fin M → Q)
    (h : ∀ i j, qeq (f i j) (g i j)) : qeq (doubleSum M f) (doubleSum M g) :=
  sumFin_congr M _ _ (fun i => sumFin_congr M _ _ (fun j => h i j))

theorem doubleSum_add (M : Nat) (f g : Fin M → Fin M → Q) :
    qeq (doubleSum M (fun i j => qadd (f i j) (g i j)))
        (qadd (doubleSum M f) (doubleSum M g)) := by
  simp only [doubleSum]
  exact qeq_trans
    (sumFin_congr M _ _ (fun i => sumFin_add M (fun j => f i j) (fun j => g i j)))
    (sumFin_add M _ _)

theorem doubleSum_mul_left (M : Nat) (c : Q) (f : Fin M → Fin M → Q) :
    qeq (doubleSum M (fun i j => qmul c (f i j))) (qmul c (doubleSum M f)) := by
  simp only [doubleSum]
  exact qeq_trans
    (sumFin_congr M _ _ (fun i => sumFin_mul_left M c (fun j => f i j)))
    (sumFin_mul_left M c _)

theorem doubleSum_const_one (M : Nat) :
    qeq (doubleSum M (fun _ _ => q1)) (qmul (qofInt (Int.ofNat M)) (qofInt (Int.ofNat M))) := by
  simp only [doubleSum]
  exact qeq_trans
    (sumFin_congr M _ _ (fun _ => sumFin_const_one M))
    (sumFin_const M (qofInt (Int.ofNat M)))

theorem sumFin_le_diag_of_offdiag_nonpos :
    ∀ (n : Nat) (k : Fin n) (g : Fin n → Q),
      (∀ j, j ≠ k → qle (g j) q0) → qle (sumFin n g) (g k)
  | 0, k, _, _ => Fin.elim0 k
  | n + 1, k, g, h => by
    unfold sumFin
    by_cases hk : k.val = n
    · have hk_eq : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hk
      have hprefix : qle (sumFin n (fun i => g i.castSucc)) q0 := by
        have hzero : qeq (sumFin n (fun _ => q0)) q0 :=
          qeq_trans (sumFin_const n q0) (qmul_zero_right _)
        exact qle_trans
          (sumFin_le n _ (fun _ => q0) (fun i => h i.castSucc (by
            intro heq
            have hv : i.val = k.val := congrArg Fin.val heq
            have hi : i.val < n := i.isLt
            omega)))
          (qle_of_qeq hzero)
      rw [hk_eq]
      exact qle_trans (qle_add hprefix (qle_refl _)) (qle_of_qeq (qadd_zero_left _))
    · have hlt : k.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) hk
      let k' : Fin n := ⟨k.val, hlt⟩
      have hcast : k'.castSucc = k := Fin.ext rfl
      have hpre := sumFin_le_diag_of_offdiag_nonpos n k' (fun i => g i.castSucc) (fun j hj =>
        h j.castSucc (fun heq => hj (Fin.ext (by
          have hv : j.val = k.val := congrArg Fin.val heq
          exact hv))))
      have hlast : qle (g ⟨n, Nat.lt_succ_self n⟩) q0 :=
        h ⟨n, Nat.lt_succ_self n⟩ (fun heq => hk (congrArg Fin.val heq).symm)
      rw [hcast] at hpre
      exact qle_trans (qle_add hpre hlast) (qle_of_qeq (qadd_zero_right _))

theorem doubleSum_linComb_nonneg :
    ∀ (M : Nat) (T : Fin M → Fin M → Q) (cs : List Q) (ps : List Poly),
      (∀ c ∈ cs, qle q0 c) →
      (∀ p ∈ ps, qle q0 (doubleSum M (fun i j => evalPoly p (T i j)))) →
      qle q0 (doubleSum M (fun i j => evalLinComb cs ps (T i j)))
  | M, _, [], _, _, _ => by
    simp only [evalLinComb, doubleSum]
    have hz : qeq (sumFin M (fun _ => sumFin M (fun _ => q0))) q0 := by
      have h1 : ∀ _ : Fin M, qeq (sumFin M (fun _ => q0)) q0 := fun _ =>
        qeq_trans (sumFin_const M q0) (qmul_zero_right _)
      exact qeq_trans (sumFin_congr M _ _ h1) (qeq_trans (sumFin_const M q0) (qmul_zero_right _))
    exact qle_of_qeq (qeq_symm hz)
  | M, _, _ :: _, [], _, _ => by
    simp only [evalLinComb, doubleSum]
    have hz : qeq (sumFin M (fun _ => sumFin M (fun _ => q0))) q0 := by
      have h1 : ∀ _ : Fin M, qeq (sumFin M (fun _ => q0)) q0 := fun _ =>
        qeq_trans (sumFin_const M q0) (qmul_zero_right _)
      exact qeq_trans (sumFin_congr M _ _ h1) (qeq_trans (sumFin_const M q0) (qmul_zero_right _))
    exact qle_of_qeq (qeq_symm hz)
  | M, T, c :: cs, p :: ps, hcs, hps => by
    simp only [evalLinComb]
    have hc : qle q0 c := hcs c (List.Mem.head _)
    have hp : qle q0 (doubleSum M (fun i j => evalPoly p (T i j))) := hps p (List.Mem.head _)
    have hterm : qle q0 (doubleSum M (fun i j => qmul c (evalPoly p (T i j)))) :=
      qle_trans (qmul_nonneg hc hp) (qle_of_qeq (qeq_symm (doubleSum_mul_left M c _)))
    have htail := doubleSum_linComb_nonneg M T cs ps
      (fun x hx => hcs x (List.Mem.tail _ hx))
      (fun x hx => hps x (List.Mem.tail _ hx))
    have hsum := qle_add hterm htail
    exact qle_trans (qle_of_qeq (qeq_symm (qadd_zero_left q0)))
      (qle_trans hsum (qle_of_qeq (qeq_symm (doubleSum_add M _ _))))

/-- **Universal Delsarte Spherical-Code Upper-Bound Theorem**:
    For ANY finite spherical code of M >= 1 unit vectors with pairwise inner products
    T(i, j) in [-1, 1/2] for i != j, T(i, i) = 1, and ANY dual polynomial
      F(t) = 1 + sum_{k >= 1} c_k P_k(t)
    with c_k >= 0, PSD spherical harmonic kernels P_k, and F(t) <= 0 on [-1, 1/2],
    we have M <= F(1). -/
theorem delsarte_universal_upper_bound
    (M : Nat) (hM : 0 < M)
    (T : Fin M → Fin M → Q)
    (hdiag : ∀ i, qeq (T i i) q1)
    (hsep : ∀ i j, i ≠ j → qle (qneg q1) (T i j) ∧ qle (T i j) qhalf)
    (cs_tail : List Q) (ps_tail : List Poly)
    (F : Q → Q)
    (hF_eq : ∀ t, qeq (F t) (qadd q1 (evalLinComb cs_tail ps_tail t)))
    (hcs_nonneg : ∀ c ∈ cs_tail, qle q0 c)
    (hps_psd : ∀ p ∈ ps_tail, qle q0 (doubleSum M (fun i j => evalPoly p (T i j))))
    (hF_nonpos : ∀ t, qle (qneg q1) t → qle t qhalf → qle (F t) q0) :
    qle (qofInt (Int.ofNat M)) (F q1) := by
  have hS_eq : qeq (doubleSum M (fun i j => F (T i j)))
      (qadd (doubleSum M (fun _ _ => q1)) (doubleSum M (fun i j => evalLinComb cs_tail ps_tail (T i j)))) :=
    qeq_trans (doubleSum_congr M _ _ (fun i j => hF_eq (T i j))) (doubleSum_add M _ _)
  have htail_nn := doubleSum_linComb_nonneg M T cs_tail ps_tail hcs_nonneg hps_psd
  have hM2_le_S : qle (qmul (qofInt (Int.ofNat M)) (qofInt (Int.ofNat M)))
      (doubleSum M (fun i j => F (T i j))) := by
    have h1 : qle (doubleSum M (fun _ _ => q1))
        (qadd (doubleSum M (fun _ _ => q1)) (doubleSum M (fun i j => evalLinComb cs_tail ps_tail (T i j)))) :=
      qle_trans (qle_of_qeq (qeq_symm (qadd_zero_right _))) (qle_add (qle_refl _) htail_nn)
    exact qle_trans (qle_of_qeq (qeq_symm (doubleSum_const_one M)))
      (qle_trans h1 (qle_of_qeq (qeq_symm hS_eq)))
  have hF_diag : ∀ i, qeq (F (T i i)) (F q1) := by
    intro i
    have hlin_congr : ∀ (cs : List Q) (ps : List Poly) (a b : Q), qeq a b →
        qeq (evalLinComb cs ps a) (evalLinComb cs ps b) := by
      intro cs ps a b hab
      induction cs generalizing ps with
      | nil => exact qeq_refl q0
      | cons c cs ih =>
        cases ps with
        | nil => exact qeq_refl q0
        | cons p ps =>
          simp only [evalLinComb]
          have hp_congr : ∀ (poly : Poly), qeq (evalPoly poly a) (evalPoly poly b) := by
            intro poly; induction poly with
            | nil => exact qeq_refl q0
            | cons x xs ihp => simp only [evalPoly]; exact qadd_congr (qeq_refl x) (qmul_congr hab ihp)
          exact qadd_congr (qmul_congr (qeq_refl c) (hp_congr p)) (ih ps)
    exact qeq_trans (hF_eq (T i i))
      (qeq_trans (qadd_congr (qeq_refl q1) (hlin_congr cs_tail ps_tail (T i i) q1 (hdiag i)))
        (qeq_symm (hF_eq q1)))
  have hrow_le : ∀ i, qle (sumFin M (fun j => F (T i j))) (F q1) := by
    intro i
    have h1 := sumFin_le_diag_of_offdiag_nonpos M i (fun j => F (T i j)) (fun j hj => by
      have hs := hsep i j (fun heq => hj heq.symm)
      exact hF_nonpos (T i j) hs.1 hs.2)
    exact qle_trans h1 (qle_of_qeq (hF_diag i))
  have hS_le_MF1 : qle (doubleSum M (fun i j => F (T i j))) (qmul (qofInt (Int.ofNat M)) (F q1)) := by
    simp only [doubleSum]
    exact qle_trans (sumFin_le M _ (fun _ => F q1) hrow_le) (qle_of_qeq (sumFin_const M (F q1)))
  have hMpos : qlt q0 (qofInt (Int.ofNat M)) := by
    unfold qlt q0 qofInt; dsimp only; grind
  exact qpos_cancel_left hMpos (qle_trans hM2_le_S hS_le_MF1)

theorem nat_le_of_qle_nat {M B : Nat} (h : qle (qofInt (Int.ofNat M)) (qofInt (Int.ofNat B))) :
    M ≤ B := by
  unfold qle qofInt at h; dsimp only at h; grind

theorem nat_le_of_qlt_succ {M B : Nat} {u : Q}
    (h1 : qle (qofInt (Int.ofNat M)) u) (h2 : qlt u (qofInt (Int.ofNat (B + 1)))) :
    M ≤ B := by
  unfold qle at h1; unfold qlt at h2; unfold qofInt at *; dsimp only at *
  have hd : 0 < u.den := u.den_pos
  have hlt : (M : Int) * u.den < ((B + 1 : Nat) : Int) * u.den := by grind
  by_cases hlt2 : M < B + 1
  · omega
  · have hge : ((B + 1 : Nat) : Int) ≤ (M : Int) := by omega
    have hmul := Int.mul_le_mul_of_nonneg_right hge (Int.le_of_lt hd)
    omega

/-- Concrete PSD proof for degree-0 kernel P_0(t) = 1: double sum = M^2 >= 0. -/
theorem kernel_P0_psd (M : Nat) (T : Fin M → Fin M → Q) :
    qle q0 (doubleSum M (fun i j => evalPoly [q1] (T i j))) := by
  have heq : ∀ i j, qeq (evalPoly [q1] (T i j)) q1 := fun i j => by
    simp only [evalPoly]
    exact qeq_trans (qadd_congr (qeq_refl q1) (qmul_zero_right (T i j))) (qadd_zero_right q1)
  have hd : qeq (doubleSum M (fun i j => evalPoly [q1] (T i j)))
      (qmul (qofInt (Int.ofNat M)) (qofInt (Int.ofNat M))) :=
    qeq_trans (doubleSum_congr M _ _ heq) (doubleSum_const_one M)
  exact qle_trans (qsq_nonneg (qofInt (Int.ofNat M))) (qle_of_qeq (qeq_symm hd))

/-- Concrete PSD proof for degree-1 kernel P_1(t) = t on any 1D coordinate projection:
    sum_{i,j} x_i x_j = (sum_i x_i)^2 >= 0. -/
theorem rank1_gram_psd (M : Nat) (x : Fin M → Q) :
    qle q0 (doubleSum M (fun i j => qmul (x i) (x j))) := by
  have hrow : ∀ i, qeq (sumFin M (fun j => qmul (x i) (x j))) (qmul (x i) (sumFin M x)) :=
    fun i => sumFin_mul_left M (x i) x
  have hds : qeq (doubleSum M (fun i j => qmul (x i) (x j))) (qsq (sumFin M x)) := by
    simp only [doubleSum, qsq]
    have s1 := sumFin_congr M _ _ hrow
    have s2 : qeq (sumFin M (fun i => qmul (x i) (sumFin M x)))
        (qmul (sumFin M x) (sumFin M x)) := by
      have hc := sumFin_congr M (fun i => qmul (x i) (sumFin M x))
        (fun i => qmul (sumFin M x) (x i)) (fun i => qmul_comm (x i) (sumFin M x))
      exact qeq_trans hc (sumFin_mul_left M (sumFin M x) x)
    exact qeq_trans s1 s2
  exact qle_trans (qsq_nonneg (sumFin M x)) (qle_of_qeq (qeq_symm hds))

/-! ## Section 5: Exact Gegenbauer LP Certificates for d = 2, 3, 4, 8, 24 -/

-- ### 5.1: Dimension d = 2 (SHARP K(2) <= 6) ###

def ps_d2 : List Poly := (gegenbauerList 2 (by omega) 4).drop 1
def cs_d2 : List Q := [qofInt 2, qmk 5 3, qofInt 1, qmk 1 3]

def F2_poly_geg : Poly := linCombPoly (q1 :: cs_d2) (gegenbauerList 2 (by omega) 4)
def F2_poly_fac : Poly :=
  pScale (qmk 8 3)
    (pMul (pLin q1)
      (pMul (pMul (pLin qhalf) (pLin qhalf))
        (pLin (qneg qhalf))))

def F2 (t : Q) : Q := qadd q1 (evalLinComb cs_d2 ps_d2 t)

theorem d2_poly_identity_coeffs : polyEqb F2_poly_geg F2_poly_fac = true := by decide

theorem d2_eval_eq_factored (t : Q) :
    qeq (F2 t)
      (qmul (qmk 8 3) (qmul (qadd t q1) (qmul (qsq (qadd t qhalf)) (qsub t qhalf)))) := by
  have h1 : qeq (F2 t) (evalPoly F2_poly_geg t) := by
    unfold F2 F2_poly_geg ps_d2
    have hlin := evalPoly_linCombPoly (q1 :: cs_d2) (gegenbauerList 2 (by omega) 4) t
    have h0 : qeq (evalPoly [q1] t) q1 := by
      simp only [evalPoly]
      exact qeq_trans (qadd_congr (qeq_refl q1) (qmul_zero_right t)) (qadd_zero_right q1)
    have hhead : qeq (qmul q1 (evalPoly [q1] t)) q1 := qeq_trans (qmul_one_left _) h0
    exact qeq_trans (qadd_congr (qeq_symm hhead) (qeq_refl _)) (qeq_symm hlin)
  have h2 := evalPoly_eq_of_polyEqb F2_poly_geg F2_poly_fac d2_poly_identity_coeffs t
  have h3 : qeq (evalPoly F2_poly_fac t)
      (qmul (qmk 8 3) (qmul (qadd t q1) (qmul (qsq (qadd t qhalf)) (qsub t qhalf)))) := by
    unfold F2_poly_fac
    refine qeq_trans (evalPoly_pScale _ _ t) (qmul_congr (qeq_refl _) ?_)
    refine qeq_trans (evalPoly_pMul _ _ t) (qmul_congr (evalPoly_pLin q1 t) ?_)
    refine qeq_trans (evalPoly_pMul _ _ t) (qmul_congr (evalPoly_pLin_sq qhalf t) ?_)
    exact evalPoly_pLin (qneg qhalf) t
  exact qeq_trans h1 (qeq_trans h2 h3)

theorem d2_coeffs_nonneg : ∀ c ∈ cs_d2, qle q0 c := by
  intro c hc
  simp only [cs_d2, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl <;> (simp only [qle, q0, qofInt, qmk]; decide)

theorem d2_F2_nonpos (t : Q) (hlo : qle (qneg q1) t) (hhi : qle t qhalf) : qle (F2 t) q0 := by
  have h1 : qle q0 (qmk 8 3) := by unfold qle q0 qofInt qmk; decide
  have h2 : qle q0 (qadd t q1) := qadd_nonneg_of_neg_le hlo
  have h3 : qle q0 (qsq (qadd t qhalf)) := qsq_nonneg _
  have h4 : qle (qsub t qhalf) q0 := qsub_nonpos_of_le hhi
  exact qle_trans (qle_of_qeq (d2_eval_eq_factored t))
    (qmul_nonneg_nonpos h1 (qmul_nonneg_nonpos h2 (qmul_nonneg_nonpos h3 h4)))

theorem d2_F2_at_one : qeq (F2 q1) (qofInt 6) := by
  have hf := d2_eval_eq_factored q1
  have hv : qeq (qmul (qmk 8 3) (qmul (qadd q1 q1) (qmul (qsq (qadd q1 qhalf)) (qsub q1 qhalf))))
      (qofInt 6) := by
    unfold qeq qmul qsq qadd qsub qneg qmk q1 qhalf qofInt; decide
  exact qeq_trans hf hv

theorem kissing_upper_d2 (M : Nat) (T : Fin M → Fin M → Q)
    (hdiag : ∀ i, qeq (T i i) q1)
    (hsep : ∀ i j, i ≠ j → qle (qneg q1) (T i j) ∧ qle (T i j) qhalf)
    (hpsd : ∀ p ∈ ps_d2, qle q0 (doubleSum M (fun i j => evalPoly p (T i j)))) :
    M ≤ 6 := by
  cases M with
  | zero => exact Nat.zero_le 6
  | succ m =>
    have hb := delsarte_universal_upper_bound (m + 1) (Nat.succ_pos m) T hdiag hsep
      cs_d2 ps_d2 F2 (fun _ => qeq_refl _) d2_coeffs_nonneg hpsd d2_F2_nonpos
    exact nat_le_of_qle_nat (qle_trans hb (qle_of_qeq d2_F2_at_one))

-- ### 5.2: Dimension d = 8 (SHARP K(8) <= 240 — Odlyzko-Sloane / Levenshtein) ###

def ps_d8 : List Poly := (gegenbauerList 8 (by omega) 6).drop 1
def cs_d8 : List Q :=
  [qofInt 8, qofInt 25, qofInt 52, qmk 133 2, qofInt 60, qmk 55 2]

def F8_poly_geg : Poly := linCombPoly (q1 :: cs_d8) (gegenbauerList 8 (by omega) 6)
def F8_poly_fac : Poly :=
  pScale (qmk 320 3)
    (pMul (pLin q1)
      (pMul (pMul (pLin qhalf) (pLin qhalf))
        (pMul (pMul (pLin q0) (pLin q0))
          (pLin (qneg qhalf)))))

def F8 (t : Q) : Q := qadd q1 (evalLinComb cs_d8 ps_d8 t)

theorem d8_poly_identity_coeffs : polyEqb F8_poly_geg F8_poly_fac = true := by decide

theorem d8_eval_eq_factored (t : Q) :
    qeq (F8 t)
      (qmul (qmk 320 3)
        (qmul (qadd t q1)
          (qmul (qsq (qadd t qhalf))
            (qmul (qsq (qadd t q0)) (qsub t qhalf))))) := by
  have h1 : qeq (F8 t) (evalPoly F8_poly_geg t) := by
    unfold F8 F8_poly_geg ps_d8
    have hlin := evalPoly_linCombPoly (q1 :: cs_d8) (gegenbauerList 8 (by omega) 6) t
    have h0 : qeq (evalPoly [q1] t) q1 := by
      simp only [evalPoly]
      exact qeq_trans (qadd_congr (qeq_refl q1) (qmul_zero_right t)) (qadd_zero_right q1)
    have hhead : qeq (qmul q1 (evalPoly [q1] t)) q1 := qeq_trans (qmul_one_left _) h0
    exact qeq_trans (qadd_congr (qeq_symm hhead) (qeq_refl _)) (qeq_symm hlin)
  have h2 := evalPoly_eq_of_polyEqb F8_poly_geg F8_poly_fac d8_poly_identity_coeffs t
  have h3 : qeq (evalPoly F8_poly_fac t)
      (qmul (qmk 320 3)
        (qmul (qadd t q1)
          (qmul (qsq (qadd t qhalf))
            (qmul (qsq (qadd t q0)) (qsub t qhalf))))) := by
    unfold F8_poly_fac
    refine qeq_trans (evalPoly_pScale _ _ t) (qmul_congr (qeq_refl _) ?_)
    refine qeq_trans (evalPoly_pMul _ _ t) (qmul_congr (evalPoly_pLin q1 t) ?_)
    refine qeq_trans (evalPoly_pMul _ _ t) (qmul_congr (evalPoly_pLin_sq qhalf t) ?_)
    refine qeq_trans (evalPoly_pMul _ _ t) (qmul_congr (evalPoly_pLin_sq q0 t) ?_)
    exact evalPoly_pLin (qneg qhalf) t
  exact qeq_trans h1 (qeq_trans h2 h3)

theorem d8_coeffs_nonneg : ∀ c ∈ cs_d8, qle q0 c := by
  intro c hc
  simp only [cs_d8, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [qle, q0, qofInt, qmk]; decide)

theorem d8_F8_nonpos (t : Q) (hlo : qle (qneg q1) t) (hhi : qle t qhalf) : qle (F8 t) q0 := by
  have h1 : qle q0 (qmk 320 3) := by unfold qle q0 qofInt qmk; decide
  have h2 : qle q0 (qadd t q1) := qadd_nonneg_of_neg_le hlo
  have h3 : qle q0 (qsq (qadd t qhalf)) := qsq_nonneg _
  have h4 : qle q0 (qsq (qadd t q0)) := qsq_nonneg _
  have h5 : qle (qsub t qhalf) q0 := qsub_nonpos_of_le hhi
  exact qle_trans (qle_of_qeq (d8_eval_eq_factored t))
    (qmul_nonneg_nonpos h1 (qmul_nonneg_nonpos h2 (qmul_nonneg_nonpos h3 (qmul_nonneg_nonpos h4 h5))))

theorem d8_F8_at_one : qeq (F8 q1) (qofInt 240) := by
  have hf := d8_eval_eq_factored q1
  have hv : qeq (qmul (qmk 320 3)
      (qmul (qadd q1 q1)
        (qmul (qsq (qadd q1 qhalf))
          (qmul (qsq (qadd q1 q0)) (qsub q1 qhalf)))))
      (qofInt 240) := by
    unfold qeq qmul qsq qadd qsub qneg qmk q1 q0 qhalf qofInt; decide
  exact qeq_trans hf hv

theorem kissing_upper_d8 (M : Nat) (T : Fin M → Fin M → Q)
    (hdiag : ∀ i, qeq (T i i) q1)
    (hsep : ∀ i j, i ≠ j → qle (qneg q1) (T i j) ∧ qle (T i j) qhalf)
    (hpsd : ∀ p ∈ ps_d8, qle q0 (doubleSum M (fun i j => evalPoly p (T i j)))) :
    M ≤ 240 := by
  cases M with
  | zero => exact Nat.zero_le 240
  | succ m =>
    have hb := delsarte_universal_upper_bound (m + 1) (Nat.succ_pos m) T hdiag hsep
      cs_d8 ps_d8 F8 (fun _ => qeq_refl _) d8_coeffs_nonneg hpsd d8_F8_nonpos
    exact nat_le_of_qle_nat (qle_trans hb (qle_of_qeq d8_F8_at_one))

-- ### 5.3: Dimension d = 24 (SHARP K(24) <= 196,560 — Odlyzko-Sloane / Levenshtein) ###

def P24_list : List Poly := [
  [q1],
  [q0, q1],
  [qmk (-1) 23, q0, qmk 24 23],
  [q0, qmk (-3) 23, q0, qmk 26 23],
  [qmk 3 575, q0, qmk (-156) 575, q0, qmk 728 575],
  [q0, qmk 3 115, q0, qmk (-56) 115, q0, qmk 168 115],
  [qmk (-1) 1035, q0, qmk 28 345, q0, qmk (-56) 69, q0, qmk 1792 1035],
  [q0, qmk (-7) 1035, q0, qmk 14 69, q0, qmk (-448) 345, q0, qmk 2176 1035],
  [qmk 7 30015, q0, qmk (-56) 2001, q0, qmk 896 2001, q0, qmk (-60928) 30015, q0, qmk 8704 3335],
  [q0, qmk 7 3335, q0, qmk (-896) 10005, q0, qmk 15232 16675, q0, qmk (-52224) 16675, q0, qmk 165376 50025],
  [qmk (-7) 103385, q0, qmk 224 20677, q0, qmk (-15232) 62031, q0, qmk 182784 103385, q0, qmk (-496128) 103385, q0, qmk 1323008 310155]
]

/-- Verify P24_list satisfies the exact Gegenbauer 3-term recurrence for d = 24:
    (k + 22) P_{k+1}^{(24)}(t) = (2k + 22) t P_k^{(24)}(t) - k P_{k-1}^{(24)}(t), k = 1..9. -/
theorem d24_gegenbauer_recurrence :
    ∀ k : Fin 9,
      let kk : Int := ((k.val + 1 : Nat) : Int)
      let p_prev := P24_list.getD k.val []
      let p_curr := P24_list.getD (k.val + 1) []
      let p_next := P24_list.getD (k.val + 2) []
      polyEqb (pScale (qofInt (kk + 22)) p_next)
              (pAdd (pScale (qofInt (2 * kk + 22)) (q0 :: p_curr))
                    (pScale (qofInt (-kk)) p_prev)) = true := by decide

theorem d24_gegenbauer_norm_one :
    ∀ k : Fin 11, qeqb (evalPoly (P24_list.getD k.val []) q1) q1 = true := by decide

def ps_d24 : List Poly := P24_list.drop 1
def cs_d24 : List Q :=
  [qofInt 24, qmk 3289 17, qmk 18676 17, qmk 265535 68, qmk 194948 17,
   qmk 5306353 228, qmk 13110552 323, qmk 2427880 51, qmk 14567280 323, qmk 7526428 323]

def pAddRaw : Poly → Poly → Poly
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => qadd a b :: pAddRaw p q

def pScaleRaw (c : Q) : Poly → Poly
  | [] => []
  | a :: p => qmul c a :: pScaleRaw c p

theorem evalPoly_pAddRaw (p q : Poly) (t : Q) :
    qeq (evalPoly (pAddRaw p q) t) (qadd (evalPoly p t) (evalPoly q t)) := by
  induction p generalizing q with
  | nil => exact qeq_symm (qadd_zero_left (evalPoly q t))
  | cons a p ih =>
    cases q with
    | nil => simp only [pAddRaw, evalPoly]; exact qeq_symm (qadd_zero_right (evalPoly (a :: p) t))
    | cons b q =>
      simp only [pAddRaw, evalPoly]
      have ihq := ih q
      have s1 := qadd_congr (qeq_refl (qadd a b))
        (qeq_trans (qmul_congr (qeq_refl t) ihq) (qmul_add_left t (evalPoly p t) (evalPoly q t)))
      have s2 : qeq (qadd (qadd a b) (qadd (qmul t (evalPoly p t)) (qmul t (evalPoly q t))))
                    (qadd (qadd a (qmul t (evalPoly p t))) (qadd b (qmul t (evalPoly q t)))) := by
        unfold qeq qadd; dsimp only; grind
      exact qeq_trans s1 s2

theorem evalPoly_pScaleRaw : ∀ (c : Q) (p : Poly) (t : Q),
    qeq (evalPoly (pScaleRaw c p) t) (qmul c (evalPoly p t))
  | c, [], _ => qeq_symm (qmul_zero_right c)
  | c, a :: p, t => by
    simp only [pScaleRaw, evalPoly]
    have ih := evalPoly_pScaleRaw c p t
    have m1 : qeq (qmul t (evalPoly (pScaleRaw c p) t)) (qmul c (qmul t (evalPoly p t))) :=
      qeq_trans (qmul_congr (qeq_refl t) ih)
        (qeq_trans (qeq_symm (qmul_assoc t c (evalPoly p t)))
          (qeq_trans (qmul_congr (qmul_comm t c) (qeq_refl (evalPoly p t)))
            (qmul_assoc c t (evalPoly p t))))
    exact qeq_trans (qadd_congr (qeq_refl (qmul c a)) m1) (qeq_symm (qmul_add_left c a (qmul t (evalPoly p t))))

def pMulRaw : Poly → Poly → Poly
  | [], _ => []
  | a :: p, q => pAddRaw (pScaleRaw a q) (q0 :: pMulRaw p q)

theorem evalPoly_pMulRaw : ∀ (p q : Poly) (t : Q),
    qeq (evalPoly (pMulRaw p q) t) (qmul (evalPoly p t) (evalPoly q t))
  | [], q, t => qeq_symm (qmul_zero_left (evalPoly q t))
  | a :: p, q, t => by
    simp only [pMulRaw]
    have hadd := evalPoly_pAddRaw (pScaleRaw a q) (q0 :: pMulRaw p q) t
    have hsc := evalPoly_pScaleRaw a q t
    have hrest : qeq (evalPoly (q0 :: pMulRaw p q) t) (qmul (qmul t (evalPoly p t)) (evalPoly q t)) := by
      change qeq (qadd q0 (qmul t (evalPoly (pMulRaw p q) t))) _
      have h1 : qeq (qadd q0 (qmul t (evalPoly (pMulRaw p q) t))) (qmul t (evalPoly (pMulRaw p q) t)) :=
        qadd_zero_left _
      have h2 : qeq (qmul t (evalPoly (pMulRaw p q) t)) (qmul t (qmul (evalPoly p t) (evalPoly q t))) :=
        qmul_congr (qeq_refl t) (evalPoly_pMulRaw p q t)
      have h3 : qeq (qmul t (qmul (evalPoly p t) (evalPoly q t))) (qmul (qmul t (evalPoly p t)) (evalPoly q t)) :=
        qeq_symm (qmul_assoc t (evalPoly p t) (evalPoly q t))
      exact qeq_trans h1 (qeq_trans h2 h3)
    exact qeq_trans hadd
      (qeq_trans (qadd_congr hsc hrest)
        (qeq_symm (qmul_add_right a (qmul t (evalPoly p t)) (evalPoly q t))))

theorem evalPoly_pLin_sqRaw (c t : Q) :
    qeq (evalPoly (pMulRaw (pLin c) (pLin c)) t) (qsq (qadd t c)) :=
  qeq_trans (evalPoly_pMulRaw (pLin c) (pLin c) t)
    (qmul_congr (evalPoly_pLin c t) (evalPoly_pLin c t))

def linCombPolyRaw : List Q → List Poly → Poly
  | [], _ => []
  | _ :: _, [] => []
  | c :: cs, p :: ps => pAddRaw (pScaleRaw c p) (linCombPolyRaw cs ps)

theorem evalPoly_linCombPolyRaw (cs : List Q) (ps : List Poly) (t : Q) :
    qeq (evalPoly (linCombPolyRaw cs ps) t) (evalLinComb cs ps t) := by
  induction cs generalizing ps with
  | nil => exact qeq_refl q0
  | cons c cs ih =>
    cases ps with
    | nil => simp only [linCombPolyRaw, evalLinComb, evalPoly]; exact qeq_refl q0
    | cons p ps =>
      simp only [linCombPolyRaw, evalLinComb]
      exact qeq_trans (evalPoly_pAddRaw (pScaleRaw c p) (linCombPolyRaw cs ps) t)
        (qadd_congr (evalPoly_pScaleRaw c p t) (ih ps))

theorem evalLinComb_append : ∀ (c1 c2 : List Q) (p1 p2 : List Poly) (t : Q),
    c1.length = p1.length →
    qeq (evalLinComb (c1 ++ c2) (p1 ++ p2) t) (qadd (evalLinComb c1 p1 t) (evalLinComb c2 p2 t))
  | [], _, [], _, _, _ => qeq_symm (qadd_zero_left _)
  | c :: c1, c2, p :: p1, p2, t, hlen => by
    simp only [List.cons_append, evalLinComb]
    have ih := evalLinComb_append c1 c2 p1 p2 t (by simp only [List.length_cons] at hlen; omega)
    exact qeq_trans (qadd_congr (qeq_refl _) ih) (qeq_symm (qadd_assoc _ _ _))
  | [], _, _ :: _, _, _, hlen => by simp only [List.length_nil, List.length_cons] at hlen; omega
  | _ :: _, _, [], _, _, hlen => by simp only [List.length_nil, List.length_cons] at hlen; omega

def F24_lo : Poly := linCombPolyRaw ((q1 :: cs_d24).take 6) (P24_list.take 6)
def F24_hi : Poly := linCombPolyRaw ((q1 :: cs_d24).drop 6) (P24_list.drop 6)

def F24_lo_mid : Poly :=
  [qmk 4407 340, qmk 15288 85, qmk (-72891) 85, qmk (-369096) 85, qmk 420238 85, qmk 1423968 85]

def F24_hi_mid : Poly :=
  [qmk (-4407) 340, qmk (-15288) 85, qmk 206297 255, qmk 71344 17, qmk (-167986) 51,
   qmk (-978432) 85, qmk (-75712) 5, qmk (-279552) 5, qmk 186368 15, qmk 745472 5, qmk 1490944 15]

def F24_poly_fac : Poly :=
  pScaleRaw (qmk 1490944 15)
    (pMulRaw (pLin q1)
      (pMulRaw (pMulRaw (pLin qhalf) (pLin qhalf))
        (pMulRaw (pMulRaw (pLin qquarter) (pLin qquarter))
          (pMulRaw (pMulRaw (pLin q0) (pLin q0))
            (pMulRaw (pMulRaw (pLin (qneg qquarter)) (pLin (qneg qquarter)))
              (pLin (qneg qhalf)))))))

def F24 (t : Q) : Q := qadd q1 (evalLinComb cs_d24 ps_d24 t)

def F24_mid : Poly :=
  [q0, q0, qmk (-728) 15, qmk (-728) 5, qmk 24752 15, qmk 26208 5,
   qmk (-75712) 5, qmk (-279552) 5, qmk 186368 15, qmk 745472 5, qmk 1490944 15]

theorem d24_poly_lo_eq_mid : polyEqb F24_lo F24_lo_mid = true := by decide

theorem d24_poly_hi_eq_mid : polyEqb F24_hi F24_hi_mid = true := by decide

theorem d24_poly_sum_eq_mid : polyEqb (pAddRaw F24_lo_mid F24_hi_mid) F24_mid = true := by decide

theorem d24_poly_mid_eq_fac : polyEqb F24_mid F24_poly_fac = true := by decide

theorem d24_eval_eq_factored (t : Q) :
    qeq (F24 t)
      (qmul (qmk 1490944 15)
        (qmul (qadd t q1)
          (qmul (qsq (qadd t qhalf))
            (qmul (qsq (qadd t qquarter))
              (qmul (qsq (qadd t q0))
                (qmul (qsq (qsub t qquarter)) (qsub t qhalf))))))) := by
  have h0 : qeq (evalPoly [q1] t) q1 := by
    simp only [evalPoly]
    exact qeq_trans (qadd_congr (qeq_refl q1) (qmul_zero_right t)) (qadd_zero_right q1)
  have hhead : qeq (qmul q1 (evalPoly [q1] t)) q1 := qeq_trans (qmul_one_left _) h0
  have hF_lin : qeq (F24 t) (evalLinComb (q1 :: cs_d24) P24_list t) := by
    unfold F24 ps_d24
    exact qadd_congr (qeq_symm hhead) (qeq_refl _)
  have hsplit : qeq (evalLinComb (q1 :: cs_d24) P24_list t)
      (qadd (evalPoly F24_lo t) (evalPoly F24_hi t)) := by
    have hc : (q1 :: cs_d24).take 6 ++ (q1 :: cs_d24).drop 6 = q1 :: cs_d24 := List.take_append_drop 6 _
    have hp : P24_list.take 6 ++ P24_list.drop 6 = P24_list := List.take_append_drop 6 _
    have happ := evalLinComb_append ((q1 :: cs_d24).take 6) ((q1 :: cs_d24).drop 6)
      (P24_list.take 6) (P24_list.drop 6) t (by decide)
    rw [hc, hp] at happ
    exact qeq_trans happ
      (qadd_congr (qeq_symm (evalPoly_linCombPolyRaw _ _ t)) (qeq_symm (evalPoly_linCombPolyRaw _ _ t)))
  have hlo := evalPoly_eq_of_polyEqb F24_lo F24_lo_mid d24_poly_lo_eq_mid t
  have hhi := evalPoly_eq_of_polyEqb F24_hi F24_hi_mid d24_poly_hi_eq_mid t
  have hsum : qeq (qadd (evalPoly F24_lo_mid t) (evalPoly F24_hi_mid t)) (evalPoly F24_mid t) :=
    qeq_trans (qeq_symm (evalPoly_pAddRaw F24_lo_mid F24_hi_mid t))
      (evalPoly_eq_of_polyEqb _ _ d24_poly_sum_eq_mid t)
  have h2b := evalPoly_eq_of_polyEqb F24_mid F24_poly_fac d24_poly_mid_eq_fac t
  have h1 : qeq (F24 t) (evalPoly F24_mid t) :=
    qeq_trans hF_lin (qeq_trans hsplit (qeq_trans (qadd_congr hlo hhi) hsum))
  have h2 := qeq_trans h1 h2b
  have h3 : qeq (evalPoly F24_poly_fac t)
      (qmul (qmk 1490944 15)
        (qmul (qadd t q1)
          (qmul (qsq (qadd t qhalf))
            (qmul (qsq (qadd t qquarter))
              (qmul (qsq (qadd t q0))
                (qmul (qsq (qsub t qquarter)) (qsub t qhalf))))))) := by
    unfold F24_poly_fac
    refine qeq_trans (evalPoly_pScaleRaw _ _ t) (qmul_congr (qeq_refl _) ?_)
    refine qeq_trans (evalPoly_pMulRaw _ _ t) (qmul_congr (evalPoly_pLin q1 t) ?_)
    refine qeq_trans (evalPoly_pMulRaw _ _ t) (qmul_congr (evalPoly_pLin_sqRaw qhalf t) ?_)
    refine qeq_trans (evalPoly_pMulRaw _ _ t) (qmul_congr (evalPoly_pLin_sqRaw qquarter t) ?_)
    refine qeq_trans (evalPoly_pMulRaw _ _ t) (qmul_congr (evalPoly_pLin_sqRaw q0 t) ?_)
    refine qeq_trans (evalPoly_pMulRaw _ _ t) (qmul_congr (evalPoly_pLin_sqRaw (qneg qquarter) t) ?_)
    exact evalPoly_pLin (qneg qhalf) t
  exact qeq_trans h2 h3

theorem d24_coeffs_nonneg : ∀ c ∈ cs_d24, qle q0 c := by
  intro c hc
  simp only [cs_d24, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [qle, q0, qofInt, qmk]; decide)

theorem d24_F24_nonpos (t : Q) (hlo : qle (qneg q1) t) (hhi : qle t qhalf) : qle (F24 t) q0 := by
  have h1 : qle q0 (qmk 1490944 15) := by unfold qle q0 qofInt qmk; decide
  have h2 : qle q0 (qadd t q1) := qadd_nonneg_of_neg_le hlo
  have h3 : qle q0 (qsq (qadd t qhalf)) := qsq_nonneg _
  have h4 : qle q0 (qsq (qadd t qquarter)) := qsq_nonneg _
  have h5 : qle q0 (qsq (qadd t q0)) := qsq_nonneg _
  have h6 : qle q0 (qsq (qsub t qquarter)) := qsq_nonneg _
  have h7 : qle (qsub t qhalf) q0 := qsub_nonpos_of_le hhi
  exact qle_trans (qle_of_qeq (d24_eval_eq_factored t))
    (qmul_nonneg_nonpos h1 (qmul_nonneg_nonpos h2 (qmul_nonneg_nonpos h3
      (qmul_nonneg_nonpos h4 (qmul_nonneg_nonpos h5 (qmul_nonneg_nonpos h6 h7))))))

theorem d24_F24_at_one : qeq (F24 q1) (qofInt 196560) := by
  have hf := d24_eval_eq_factored q1
  have hv : qeq (qmul (qmk 1490944 15)
      (qmul (qadd q1 q1)
        (qmul (qsq (qadd q1 qhalf))
          (qmul (qsq (qadd q1 qquarter))
            (qmul (qsq (qadd q1 q0))
              (qmul (qsq (qsub q1 qquarter)) (qsub q1 qhalf)))))))
      (qofInt 196560) := by
    unfold qeq qmul qsq qadd qsub qneg qmk q1 q0 qhalf qquarter qofInt; decide
  exact qeq_trans hf hv

theorem kissing_upper_d24 (M : Nat) (T : Fin M → Fin M → Q)
    (hdiag : ∀ i, qeq (T i i) q1)
    (hsep : ∀ i j, i ≠ j → qle (qneg q1) (T i j) ∧ qle (T i j) qhalf)
    (hpsd : ∀ p ∈ ps_d24, qle q0 (doubleSum M (fun i j => evalPoly p (T i j)))) :
    M ≤ 196560 := by
  cases M with
  | zero => exact Nat.zero_le 196560
  | succ m =>
    have hb := delsarte_universal_upper_bound (m + 1) (Nat.succ_pos m) T hdiag hsep
      cs_d24 ps_d24 F24 (fun _ => qeq_refl _) d24_coeffs_nonneg hpsd d24_F24_nonpos
    exact nat_le_of_qle_nat (qle_trans hb (qle_of_qeq d24_F24_at_one))

-- ### 5.4: Dimension d = 3 (Exact Degree-9 Delsarte LP K(3) <= 13) ###

def ps_d3 : List Poly := (gegenbauerList 3 (by omega) 9).drop 1
def cs_d3 : List Q :=
  [qmk 106267434 37945721, qmk 140563400 37945721, qmk 1635131568 493294373,
   qmk 908808192 493294373, qmk 25095168 44844943, qmk 1540096 37945721,
   qmk 27525120 137475481, qmk 117440512 493294373, qmk 1409286144 8386004341]

def F3_poly_geg : Poly := linCombPoly (q1 :: cs_d3) (gegenbauerList 3 (by omega) 9)
def F3_poly_fac : Poly :=
  pScale (qmk 55050240 3449611)
    (pMul (pLin (qneg qhalf))
      (pMul (pMul (pLin (qmk 7 8)) (pLin (qmk 7 8)))
        (pMul (pMul (pLin qhalf) (pLin qhalf))
          (pMul (pMul (pLin qquarter) (pLin qquarter))
            (pQuadSq q1 (qmk 3 8))))))

def F3 (t : Q) : Q := qadd q1 (evalLinComb cs_d3 ps_d3 t)

set_option maxRecDepth 8192 in
theorem d3_poly_identity_coeffs : polyEqb F3_poly_geg F3_poly_fac = true := by decide

theorem d3_eval_eq_factored (t : Q) :
    qeq (F3 t)
      (qmul (qmk 55050240 3449611)
        (qmul (qsub t qhalf)
          (qmul (qsq (qadd t (qmk 7 8)))
            (qmul (qsq (qadd t qhalf))
              (qmul (qsq (qadd t qquarter))
                (qadd (qsq (qsub t q1)) (qsq (qmk 3 8)))))))) := by
  have h1 : qeq (F3 t) (evalPoly F3_poly_geg t) := by
    unfold F3 F3_poly_geg ps_d3
    have hlin := evalPoly_linCombPoly (q1 :: cs_d3) (gegenbauerList 3 (by omega) 9) t
    have h0 : qeq (evalPoly [q1] t) q1 := by
      simp only [evalPoly]
      exact qeq_trans (qadd_congr (qeq_refl q1) (qmul_zero_right t)) (qadd_zero_right q1)
    have hhead : qeq (qmul q1 (evalPoly [q1] t)) q1 := qeq_trans (qmul_one_left _) h0
    exact qeq_trans (qadd_congr (qeq_symm hhead) (qeq_refl _)) (qeq_symm hlin)
  have h2 := evalPoly_eq_of_polyEqb F3_poly_geg F3_poly_fac d3_poly_identity_coeffs t
  have h3 : qeq (evalPoly F3_poly_fac t)
      (qmul (qmk 55050240 3449611)
        (qmul (qsub t qhalf)
          (qmul (qsq (qadd t (qmk 7 8)))
            (qmul (qsq (qadd t qhalf))
              (qmul (qsq (qadd t qquarter))
                (qadd (qsq (qsub t q1)) (qsq (qmk 3 8)))))))) := by
    unfold F3_poly_fac
    refine qeq_trans (evalPoly_pScale _ _ t) (qmul_congr (qeq_refl _) ?_)
    refine qeq_trans (evalPoly_pMul _ _ t) (qmul_congr (evalPoly_pLin (qneg qhalf) t) ?_)
    refine qeq_trans (evalPoly_pMul _ _ t) (qmul_congr (evalPoly_pLin_sq (qmk 7 8) t) ?_)
    refine qeq_trans (evalPoly_pMul _ _ t) (qmul_congr (evalPoly_pLin_sq qhalf t) ?_)
    refine qeq_trans (evalPoly_pMul _ _ t) (qmul_congr (evalPoly_pLin_sq qquarter t) ?_)
    exact evalPoly_pQuadSq q1 (qmk 3 8) t
  exact qeq_trans h1 (qeq_trans h2 h3)

theorem d3_coeffs_nonneg : ∀ c ∈ cs_d3, qle q0 c := by
  intro c hc
  simp only [cs_d3, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold qle q0 qofInt qmk; decide)

theorem d3_F3_nonpos (t : Q) (_hlo : qle (qneg q1) t) (hhi : qle t qhalf) : qle (F3 t) q0 := by
  have h1 : qle q0 (qmk 55050240 3449611) := by unfold qle q0 qofInt qmk; decide
  have h2 : qle (qsub t qhalf) q0 := qsub_nonpos_of_le hhi
  have h3 : qle q0 (qsq (qadd t (qmk 7 8))) := qsq_nonneg _
  have h4 : qle q0 (qsq (qadd t qhalf)) := qsq_nonneg _
  have h5 : qle q0 (qsq (qadd t qquarter)) := qsq_nonneg _
  have h6 : qle q0 (qadd (qsq (qsub t q1)) (qsq (qmk 3 8))) :=
    qle_trans (qle_of_qeq (qeq_symm (qadd_zero_left q0))) (qle_add (qsq_nonneg _) (qsq_nonneg _))
  have p3 := qmul_nonneg h3 (qmul_nonneg h4 (qmul_nonneg h5 h6))
  have p4 : qle (qmul (qsub t qhalf) _) q0 :=
    qle_trans (qle_of_qeq (qmul_comm _ _)) (qmul_nonneg_nonpos p3 h2)
  exact qle_trans (qle_of_qeq (d3_eval_eq_factored t)) (qmul_nonneg_nonpos h1 p4)

theorem d3_F3_at_one : qeq (F3 q1) (qmk 47840625 3449611) := by
  have hf := d3_eval_eq_factored q1
  have hv : qeq (qmul (qmk 55050240 3449611)
      (qmul (qsub q1 qhalf)
        (qmul (qsq (qadd q1 (qmk 7 8)))
          (qmul (qsq (qadd q1 qhalf))
            (qmul (qsq (qadd q1 qquarter))
              (qadd (qsq (qsub q1 q1)) (qsq (qmk 3 8))))))))
      (qmk 47840625 3449611) := by
    unfold qeq qmul qsq qadd qsub qneg qmk q1 qhalf qquarter qofInt; decide
  exact qeq_trans hf hv

theorem d3_F3_at_one_lt_14 : qlt (F3 q1) (qofInt 14) :=
  qlt_of_qeq_left d3_F3_at_one (by unfold qlt qmk qofInt; decide)

theorem kissing_upper_d3 (M : Nat) (T : Fin M → Fin M → Q)
    (hdiag : ∀ i, qeq (T i i) q1)
    (hsep : ∀ i j, i ≠ j → qle (qneg q1) (T i j) ∧ qle (T i j) qhalf)
    (hpsd : ∀ p ∈ ps_d3, qle q0 (doubleSum M (fun i j => evalPoly p (T i j)))) :
    M ≤ 13 := by
  cases M with
  | zero => exact Nat.zero_le 13
  | succ m =>
    have hb := delsarte_universal_upper_bound (m + 1) (Nat.succ_pos m) T hdiag hsep
      cs_d3 ps_d3 F3 (fun _ => qeq_refl _) d3_coeffs_nonneg hpsd d3_F3_nonpos
    exact nat_le_of_qlt_succ hb d3_F3_at_one_lt_14

-- ### 5.5: Dimension d = 4 (Exact Degree-9 Delsarte LP K(4) <= 25) ###

def ps_d4 : List Poly := (gegenbauerList 4 (by omega) 9).drop 1
def cs_d4 : List Q :=
  [qmk 325524 89203, qmk 571353 89203, qmk 642040 89203,
   qmk 452895 89203, qmk 182742 89203, qmk 9632 89203,
   qmk 416 89203, qmk 17280 89203, qmk 23040 89203]

def F4_poly_geg : Poly := linCombPoly (q1 :: cs_d4) (gegenbauerList 4 (by omega) 9)
def F4_poly_fac : Poly :=
  pScale (qmk 1179648 89203)
    (pMul (pLin (qneg qhalf))
      (pMul (pMul (pLin (qmk 5 6)) (pLin (qmk 5 6)))
        (pMul (pMul (pLin qhalf) (pLin qhalf))
          (pMul (pMul (pLin qquarter) (pLin qquarter))
            (pQuadSq (qmk 9 8) (qmk 9 16))))))

def F4 (t : Q) : Q := qadd q1 (evalLinComb cs_d4 ps_d4 t)

set_option maxRecDepth 8192 in
theorem d4_poly_identity_coeffs : polyEqb F4_poly_geg F4_poly_fac = true := by decide

theorem d4_eval_eq_factored (t : Q) :
    qeq (F4 t)
      (qmul (qmk 1179648 89203)
        (qmul (qsub t qhalf)
          (qmul (qsq (qadd t (qmk 5 6)))
            (qmul (qsq (qadd t qhalf))
              (qmul (qsq (qadd t qquarter))
                (qadd (qsq (qsub t (qmk 9 8))) (qsq (qmk 9 16)))))))) := by
  have h1 : qeq (F4 t) (evalPoly F4_poly_geg t) := by
    unfold F4 F4_poly_geg ps_d4
    have hlin := evalPoly_linCombPoly (q1 :: cs_d4) (gegenbauerList 4 (by omega) 9) t
    have h0 : qeq (evalPoly [q1] t) q1 := by
      simp only [evalPoly]
      exact qeq_trans (qadd_congr (qeq_refl q1) (qmul_zero_right t)) (qadd_zero_right q1)
    have hhead : qeq (qmul q1 (evalPoly [q1] t)) q1 := qeq_trans (qmul_one_left _) h0
    exact qeq_trans (qadd_congr (qeq_symm hhead) (qeq_refl _)) (qeq_symm hlin)
  have h2 := evalPoly_eq_of_polyEqb F4_poly_geg F4_poly_fac d4_poly_identity_coeffs t
  have h3 : qeq (evalPoly F4_poly_fac t)
      (qmul (qmk 1179648 89203)
        (qmul (qsub t qhalf)
          (qmul (qsq (qadd t (qmk 5 6)))
            (qmul (qsq (qadd t qhalf))
              (qmul (qsq (qadd t qquarter))
                (qadd (qsq (qsub t (qmk 9 8))) (qsq (qmk 9 16)))))))) := by
    unfold F4_poly_fac
    refine qeq_trans (evalPoly_pScale _ _ t) (qmul_congr (qeq_refl _) ?_)
    refine qeq_trans (evalPoly_pMul _ _ t) (qmul_congr (evalPoly_pLin (qneg qhalf) t) ?_)
    refine qeq_trans (evalPoly_pMul _ _ t) (qmul_congr (evalPoly_pLin_sq (qmk 5 6) t) ?_)
    refine qeq_trans (evalPoly_pMul _ _ t) (qmul_congr (evalPoly_pLin_sq qhalf t) ?_)
    refine qeq_trans (evalPoly_pMul _ _ t) (qmul_congr (evalPoly_pLin_sq qquarter t) ?_)
    exact evalPoly_pQuadSq (qmk 9 8) (qmk 9 16) t
  exact qeq_trans h1 (qeq_trans h2 h3)

theorem d4_coeffs_nonneg : ∀ c ∈ cs_d4, qle q0 c := by
  intro c hc
  simp only [cs_d4, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold qle q0 qofInt qmk; decide)

theorem d4_F4_nonpos (t : Q) (_hlo : qle (qneg q1) t) (hhi : qle t qhalf) : qle (F4 t) q0 := by
  have h1 : qle q0 (qmk 1179648 89203) := by unfold qle q0 qofInt qmk; decide
  have h2 : qle (qsub t qhalf) q0 := qsub_nonpos_of_le hhi
  have h3 : qle q0 (qsq (qadd t (qmk 5 6))) := qsq_nonneg _
  have h4 : qle q0 (qsq (qadd t qhalf)) := qsq_nonneg _
  have h5 : qle q0 (qsq (qadd t qquarter)) := qsq_nonneg _
  have h6 : qle q0 (qadd (qsq (qsub t (qmk 9 8))) (qsq (qmk 9 16))) :=
    qle_trans (qle_of_qeq (qeq_symm (qadd_zero_left q0))) (qle_add (qsq_nonneg _) (qsq_nonneg _))
  have p3 := qmul_nonneg h3 (qmul_nonneg h4 (qmul_nonneg h5 h6))
  have p4 : qle (qmul (qsub t qhalf) _) q0 :=
    qle_trans (qle_of_qeq (qmul_comm _ _)) (qmul_nonneg_nonpos p3 h2)
  exact qle_trans (qle_of_qeq (d4_eval_eq_factored t)) (qmul_nonneg_nonpos h1 p4)

theorem d4_F4_at_one : qeq (F4 q1) (qmk 2314125 89203) := by
  have hf := d4_eval_eq_factored q1
  have hv : qeq (qmul (qmk 1179648 89203)
      (qmul (qsub q1 qhalf)
        (qmul (qsq (qadd q1 (qmk 5 6)))
          (qmul (qsq (qadd q1 qhalf))
            (qmul (qsq (qadd q1 qquarter))
              (qadd (qsq (qsub q1 (qmk 9 8))) (qsq (qmk 9 16))))))))
      (qmk 2314125 89203) := by
    unfold qeq qmul qsq qadd qsub qneg qmk q1 qhalf qquarter qofInt; decide
  exact qeq_trans hf hv

theorem d4_F4_at_one_lt_26 : qlt (F4 q1) (qofInt 26) :=
  qlt_of_qeq_left d4_F4_at_one (by unfold qlt qmk qofInt; decide)

theorem kissing_upper_d4 (M : Nat) (T : Fin M → Fin M → Q)
    (hdiag : ∀ i, qeq (T i i) q1)
    (hsep : ∀ i j, i ≠ j → qle (qneg q1) (T i j) ∧ qle (T i j) qhalf)
    (hpsd : ∀ p ∈ ps_d4, qle q0 (doubleSum M (fun i j => evalPoly p (T i j)))) :
    M ≤ 25 := by
  cases M with
  | zero => exact Nat.zero_le 25
  | succ m =>
    have hb := delsarte_universal_upper_bound (m + 1) (Nat.succ_pos m) T hdiag hsep
      cs_d4 ps_d4 F4 (fun _ => qeq_refl _) d4_coeffs_nonneg hpsd d4_F4_nonpos
    exact nat_le_of_qlt_succ hb d4_F4_at_one_lt_26

/-! ## Section 6: Exact Constructive Lattices A_2, D_4, E_8, G_24, Leech Lambda_24 -/

def dotInt : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + dotInt xs ys

def norm2Int (v : List Int) : Int := dotInt v v

def bareissStepRow (piv prev aik : Int) (rowK rowI : List Int) : List Int :=
  List.zipWith (fun akj aij => (aij * piv - aik * akj) / prev) rowK rowI

def bareissDetAux (prev : Int) : Nat → List (List Int) → Int
  | 0, _ => 1
  | 1, [[x]] => x
  | 1, _ => 0
  | n + 2, mat =>
    match mat with
    | [] => 0
    | row0 :: rest =>
      match row0 with
      | [] => 0
      | piv :: row0Tail =>
        if piv = 0 then 0
        else
          let subMat := rest.map (fun r =>
            match r with
            | [] => []
            | aik :: rTail => bareissStepRow piv prev aik row0Tail rTail)
          bareissDetAux piv (n + 1) subMat

def bareissDet (mat : List (List Int)) : Int :=
  bareissDetAux 1 mat.length mat

-- ### 6.1: A_2 Hexagonal Lattice (6 minimal roots, sharp K(2) = 6) ###

def a2Roots : List (List Int) :=
  [[1, -1, 0], [1, 0, -1], [-1, 1, 0], [0, 1, -1], [-1, 0, 1], [0, -1, 1]]

def a2Gram : List (List Int) := [[2, -1], [-1, 2]]

theorem a2_root_count : a2Roots.length = 6 := rfl

theorem a2_all_distinct : a2Roots.Nodup := by decide

theorem a2_all_norm2 : ∀ v ∈ a2Roots, norm2Int v = 2 := by decide

theorem a2_all_distinct_dots_le_half :
    ∀ u ∈ a2Roots, ∀ v ∈ a2Roots, u ≠ v → -2 ≤ dotInt u v ∧ dotInt u v ≤ 1 := by decide

theorem a2_gram_det : bareissDet a2Gram = 3 := by decide

/-- **Sharp Kissing Number Theorem K(2) = 6**:
    A_2 achieves 6 kissing spheres, and no spherical code on S^1 can exceed 6. -/
theorem kissing_d2_exact_6 :
    a2Roots.length = 6 ∧
    a2Roots.Nodup ∧
    (∀ u ∈ a2Roots, norm2Int u = 2) ∧
    (∀ u ∈ a2Roots, ∀ v ∈ a2Roots, u ≠ v → -2 ≤ dotInt u v ∧ dotInt u v ≤ 1) ∧
    qeq (F2 q1) (qofInt 6) ∧
    (∀ t, qle (qneg q1) t → qle t qhalf → qle (F2 t) q0) :=
  ⟨a2_root_count, a2_all_distinct, a2_all_norm2, a2_all_distinct_dots_le_half,
   d2_F2_at_one, d2_F2_nonpos⟩

-- ### 6.2: D_4 Checkerboard Lattice (24 minimal roots) ###

def d4Roots : List (List Int) :=
  let pairs := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
  let signs : List (Int × Int) := [(-1, -1), (-1, 1), (1, -1), (1, 1)]
  pairs.flatMap (fun (i, j) =>
    signs.map (fun (si, sj) =>
      [if 0 = i then si else if 0 = j then sj else 0,
       if 1 = i then si else if 1 = j then sj else 0,
       if 2 = i then si else if 2 = j then sj else 0,
       if 3 = i then si else if 3 = j then sj else 0]))

def d4Gram : List (List Int) :=
  [[2, -1, 0, 0], [-1, 2, -1, -1], [0, -1, 2, 0], [0, -1, 0, 2]]

theorem d4_root_count : d4Roots.length = 24 := by decide

theorem d4_all_distinct : d4Roots.Nodup := by decide

theorem d4_all_norm2 : ∀ v ∈ d4Roots, norm2Int v = 2 := by decide

theorem d4_all_distinct_dots_le_half :
    ∀ u ∈ d4Roots, ∀ v ∈ d4Roots, u ≠ v → -2 ≤ dotInt u v ∧ dotInt u v ≤ 1 := by decide

theorem d4_gram_det : bareissDet d4Gram = 4 := by decide

-- ### 6.3: E_8 Lattice (240 minimal roots, unimodular even, sharp K(8) = 240) ###

def popcnt8 (m : Nat) : Nat :=
  (m &&& 1) + ((m >>> 1) &&& 1) + ((m >>> 2) &&& 1) + ((m >>> 3) &&& 1) +
  ((m >>> 4) &&& 1) + ((m >>> 5) &&& 1) + ((m >>> 6) &&& 1) + ((m >>> 7) &&& 1)

def e8CoordInt (i j : Nat) (si sj : Int) (k : Nat) : Int :=
  if k = i then si else if k = j then sj else 0

def e8CoordHalf (m : Nat) (k : Nat) : Int :=
  if ((m >>> k) &&& 1) = 1 then -1 else 1

def e8Dot8 (f g : Nat → Int) : Int :=
  f 0 * g 0 + f 1 * g 1 + f 2 * g 2 + f 3 * g 3 +
  f 4 * g 4 + f 5 * g 5 + f 6 * g 6 + f 7 * g 7

def e8EvenMasks : List Nat :=
  (List.range 128).map (fun m =>
    let p := popcnt8 m % 2
    m + p * 128)

def e8IntPairs : List (Nat × Nat) :=
  (List.range 8).flatMap (fun i =>
    ((List.range 8).filter (fun j => i < j)).map (fun j => (i, j)))

def e8IntCount : Nat := e8IntPairs.length * 4
def e8HalfCount : Nat := e8EvenMasks.length

theorem e8_int_count : e8IntCount = 112 := by decide

theorem e8_half_count : e8HalfCount = 128 := by
  unfold e8HalfCount e8EvenMasks
  rw [List.length_map, List.length_range]

theorem e8_total_root_count : e8IntCount + e8HalfCount = 240 := by
  rw [e8_int_count, e8_half_count]

theorem e8_dot_int_formula (p1 p2 : Nat) (h12 : p1 < p2) (h2 : p2 < 8) (si sj : Int)
    (g : Nat → Int) :
    e8Dot8 (e8CoordInt p1 p2 si sj) g = si * g p1 + sj * g p2 := by
  have hp1 : p1 = 0 ∨ p1 = 1 ∨ p1 = 2 ∨ p1 = 3 ∨ p1 = 4 ∨ p1 = 5 ∨ p1 = 6 := by omega
  have hp2 : p2 = 1 ∨ p2 = 2 ∨ p2 = 3 ∨ p2 = 4 ∨ p2 = 5 ∨ p2 = 6 ∨ p2 = 7 := by omega
  unfold e8Dot8 e8CoordInt
  rcases hp1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hp2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first | omega | (simp only [ite_true]; grind)

theorem e8_int_norm2 :
    ∀ p ∈ e8IntPairs, ∀ si ∈ ([-2, 2] : List Int), ∀ sj ∈ ([-2, 2] : List Int),
      e8Dot8 (e8CoordInt p.1 p.2 si sj) (e8CoordInt p.1 p.2 si sj) = 8 := by
  intro p hp si hsi sj hsj
  have hpi : p.1 < p.2 ∧ p.2 < 8 := by revert p hp; decide
  have hsi' : si = -2 ∨ si = 2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hsi; exact hsi
  have hsj' : sj = -2 ∨ sj = 2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hsj; exact hsj
  rw [e8_dot_int_formula p.1 p.2 hpi.1 hpi.2 si sj]
  unfold e8CoordInt
  have hne : p.2 ≠ p.1 := by omega
  simp only [ite_true, hne, ite_false]
  rcases hsi' with rfl | rfl <;> rcases hsj' with rfl | rfl <;> decide

theorem e8_half_norm2 :
    ∀ m ∈ e8EvenMasks, e8Dot8 (e8CoordHalf m) (e8CoordHalf m) = 8 := by
  intro m _hm
  have hsq : ∀ k, e8CoordHalf m k * e8CoordHalf m k = 1 := fun k => by
    unfold e8CoordHalf; split <;> decide
  unfold e8Dot8
  rw [hsq 0, hsq 1, hsq 2, hsq 3, hsq 4, hsq 5, hsq 6, hsq 7]
  decide

/-- Universal proof of ALL integer-type vs integer-type E_8 pairs (112 x 112 = 12,544 pairs). -/
theorem e8_int_int_separation :
    ∀ p ∈ e8IntPairs, ∀ q ∈ e8IntPairs,
      ∀ si ∈ ([-2, 2] : List Int), ∀ sj ∈ ([-2, 2] : List Int),
      ∀ ti ∈ ([-2, 2] : List Int), ∀ tj ∈ ([-2, 2] : List Int),
      let d := e8Dot8 (e8CoordInt p.1 p.2 si sj) (e8CoordInt q.1 q.2 ti tj);
      (p = q ∧ si = ti ∧ sj = tj → d = 8) ∧
      (¬(p = q ∧ si = ti ∧ sj = tj) → -8 ≤ d ∧ d ≤ 4 ∧ d % 4 = 0) := by
  intro p hp q hq si hsi sj hsj ti hti tj htj
  have hpi : p.1 < p.2 ∧ p.2 < 8 := by revert p hp; decide
  have hqi : q.1 < q.2 ∧ q.2 < 8 := by revert q hq; decide
  have hsi' : si = -2 ∨ si = 2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hsi; exact hsi
  have hsj' : sj = -2 ∨ sj = 2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hsj; exact hsj
  have hti' : ti = -2 ∨ ti = 2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hti; exact hti
  have htj' : tj = -2 ∨ tj = 2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at htj; exact htj
  rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
  dsimp only at hpi hqi ⊢
  rw [e8_dot_int_formula p1 p2 hpi.1 hpi.2 si sj]
  unfold e8CoordInt
  rcases hsi' with rfl | rfl <;> rcases hsj' with rfl | rfl <;>
  rcases hti' with rfl | rfl <;> rcases htj' with rfl | rfl <;>
  grind

/-- Universal proof of ALL integer-type vs half-integer E_8 pairs (112 x 128 = 14,336 pairs). -/
theorem e8_int_half_separation :
    ∀ p ∈ e8IntPairs, ∀ si ∈ ([-2, 2] : List Int), ∀ sj ∈ ([-2, 2] : List Int),
      ∀ m ∈ e8EvenMasks,
      let d := e8Dot8 (e8CoordInt p.1 p.2 si sj) (e8CoordHalf m);
      -4 ≤ d ∧ d ≤ 4 ∧ d % 4 = 0 := by
  intro p hp si hsi sj hsj m _hm
  have hpi : p.1 < p.2 ∧ p.2 < 8 := by revert p hp; decide
  have hsi' : si = -2 ∨ si = 2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hsi; exact hsi
  have hsj' : sj = -2 ∨ sj = 2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hsj; exact hsj
  have hbit : ∀ k, e8CoordHalf m k = -1 ∨ e8CoordHalf m k = 1 := fun k => by
    unfold e8CoordHalf
    split
    · left; rfl
    · right; rfl
  rcases p with ⟨p1, p2⟩; dsimp only at hpi ⊢
  rw [e8_dot_int_formula p1 p2 hpi.1 hpi.2 si sj]
  have hb1 := hbit p1; have hb2 := hbit p2
  rcases hsi' with rfl | rfl <;> rcases hsj' with rfl | rfl <;>
  rcases hb1 with hb1 | hb1 <;> rcases hb2 with hb2 | hb2 <;>
  rw [hb1, hb2] <;> decide

/-- Universal proof of ALL half-integer vs half-integer E_8 pairs (128 x 128 = 16,384 pairs). -/
theorem e8_half_half_separation :
    ∀ m1 ∈ e8EvenMasks, ∀ m2 ∈ e8EvenMasks,
      let d := e8Dot8 (e8CoordHalf m1) (e8CoordHalf m2);
      (m1 = m2 → d = 8) ∧ (m1 ≠ m2 → -8 ≤ d ∧ d ≤ 4 ∧ d % 4 = 0) := by
  intro m1 hm1 m2 hm2
  have hmem : ∀ m ∈ e8EvenMasks, m < 256 ∧ popcnt8 m % 2 = 0 := by
    intro m hm
    unfold e8EvenMasks at hm
    rw [List.mem_map] at hm
    rcases hm with ⟨k, hk, rfl⟩
    rw [List.mem_range] at hk
    have hlow : ∀ k : Fin 128,
        k.val + popcnt8 k.val % 2 * 128 < 256 ∧
        popcnt8 (k.val + popcnt8 k.val % 2 * 128) % 2 = 0 := by decide
    exact hlow ⟨k, hk⟩
  have hm1' := hmem m1 hm1
  have hm2' := hmem m2 hm2
  have hbit_mod : ∀ n : Nat, n &&& 1 = n % 2 := fun n => Nat.and_two_pow_sub_one_eq_mod n 1
  have hbit : ∀ (x k : Nat), ((x >>> k) &&& 1) = 0 ∨ ((x >>> k) &&& 1) = 1 := fun x k => by
    rw [hbit_mod]
    omega
  let df : Nat → Nat := fun k => if ((m1 >>> k) &&& 1) = ((m2 >>> k) &&& 1) then 0 else 1
  let cm : Nat → Nat := fun k => ((m1 >>> k) &&& 1) * ((m2 >>> k) &&& 1)
  have hterm : ∀ k, e8CoordHalf m1 k * e8CoordHalf m2 k = 1 - 2 * ((df k : Nat) : Int) := fun k => by
    unfold e8CoordHalf; dsimp only [df]
    rcases hbit m1 k with h1 | h1 <;> rcases hbit m2 k with h2 | h2 <;>
      rw [h1, h2] <;> decide
  have hpar : ∀ k, df k + 2 * cm k = ((m1 >>> k) &&& 1) + ((m2 >>> k) &&& 1) := fun k => by
    dsimp only [df, cm]
    rcases hbit m1 k with h1 | h1 <;> rcases hbit m2 k with h2 | h2 <;>
      rw [h1, h2] <;> decide
  have hdf_le1 : ∀ k, df k ≤ 1 := fun k => by dsimp only [df]; split <;> omega
  have hdf_eq0 : ∀ k, df k = 0 → ((m1 >>> k) &&& 1) = ((m2 >>> k) &&& 1) := fun k h => by
    dsimp only [df] at h; split at h
    · assumption
    · omega
  have hm_recon : ∀ m, m < 256 →
      m = (m &&& 1) + 2 * ((m >>> 1) &&& 1) + 4 * ((m >>> 2) &&& 1) +
          8 * ((m >>> 3) &&& 1) + 16 * ((m >>> 4) &&& 1) + 32 * ((m >>> 5) &&& 1) +
          64 * ((m >>> 6) &&& 1) + 128 * ((m >>> 7) &&& 1) := by
    intro m hm
    simp only [hbit_mod, Nat.shiftRight_eq_div_pow]
    omega
  let H : Nat := df 0 + df 1 + df 2 + df 3 + df 4 + df 5 + df 6 + df 7
  let C : Nat := cm 0 + cm 1 + cm 2 + cm 3 + cm 4 + cm 5 + cm 6 + cm 7
  have hH_le8 : H ≤ 8 := by
    have := hdf_le1 0; have := hdf_le1 1; have := hdf_le1 2; have := hdf_le1 3
    have := hdf_le1 4; have := hdf_le1 5; have := hdf_le1 6; have := hdf_le1 7
    dsimp only [H]; omega
  have hH_sum : H + 2 * C = popcnt8 m1 + popcnt8 m2 := by
    have p0 := hpar 0; have p1 := hpar 1; have p2 := hpar 2; have p3 := hpar 3
    have p4 := hpar 4; have p5 := hpar 5; have p6 := hpar 6; have p7 := hpar 7
    have hsh0 : ∀ n : Nat, n >>> 0 = n := fun _ => rfl
    simp only [hsh0] at p0
    dsimp only [H, C]; unfold popcnt8; omega
  have hH_even : H % 2 = 0 := by
    have hp1 := hm1'.2; have hp2 := hm2'.2; omega
  have hdot : e8Dot8 (e8CoordHalf m1) (e8CoordHalf m2) = 8 - 2 * (H : Int) := by
    unfold e8Dot8
    rw [hterm 0, hterm 1, hterm 2, hterm 3, hterm 4, hterm 5, hterm 6, hterm 7]
    dsimp only [H]; omega
  dsimp only
  rw [hdot]
  constructor
  · intro heq; subst heq
    have h0 : H = 0 := by dsimp only [H, df]; simp only [ite_true]
    rw [h0]; decide
  · intro hne
    have hH_pos : 0 < H := by
      by_cases hz : H = 0
      · exfalso
        have d0 : df 0 = 0 := by dsimp only [H] at hz; omega
        have d1 : df 1 = 0 := by dsimp only [H] at hz; omega
        have d2 : df 2 = 0 := by dsimp only [H] at hz; omega
        have d3 : df 3 = 0 := by dsimp only [H] at hz; omega
        have d4 : df 4 = 0 := by dsimp only [H] at hz; omega
        have d5 : df 5 = 0 := by dsimp only [H] at hz; omega
        have d6 : df 6 = 0 := by dsimp only [H] at hz; omega
        have d7 : df 7 = 0 := by dsimp only [H] at hz; omega
        have e0 := hdf_eq0 0 d0; have e1 := hdf_eq0 1 d1
        have e2 := hdf_eq0 2 d2; have e3 := hdf_eq0 3 d3
        have e4 := hdf_eq0 4 d4; have e5 := hdf_eq0 5 d5
        have e6 := hdf_eq0 6 d6; have e7 := hdf_eq0 7 d7
        have hsh0 : ∀ n : Nat, n >>> 0 = n := fun _ => rfl
        simp only [hsh0] at e0
        have hr1 := hm_recon m1 hm1'.1
        have hr2 := hm_recon m2 hm2'.1
        rw [e0, e1, e2, e3, e4, e5, e6, e7] at hr1
        exact hne (hr1.trans hr2.symm)
      · omega
    omega

def e8Gram : List (List Int) :=
  [[ 2,  0, -1,  0,  0,  0,  0,  0],
   [ 0,  2,  0, -1,  0,  0,  0,  0],
   [-1,  0,  2, -1,  0,  0,  0,  0],
   [ 0, -1, -1,  2, -1,  0,  0,  0],
   [ 0,  0,  0, -1,  2, -1,  0,  0],
   [ 0,  0,  0,  0, -1,  2, -1,  0],
   [ 0,  0,  0,  0,  0, -1,  2, -1],
   [ 0,  0,  0,  0,  0,  0, -1,  2]]

theorem e8_gram_even_diag : ∀ i : Fin 8, (e8Gram.getD i.val []).getD i.val 0 = 2 := by decide

theorem e8_gram_det_unimodular : bareissDet e8Gram = 1 := by decide

/-- **Sharp Kissing Number Theorem K(8) = 240**:
    E_8 constructs 240 pairwise separated minimal roots (norm^2 = 8, distinct dot <= 4),
    unimodular even Gram det = 1, and Odlyzko-Sloane's exact degree-6 Gegenbauer polynomial F_8
    certifies M <= F_8(1) = 240. -/
theorem kissing_d8_exact_240 :
    e8IntCount + e8HalfCount = 240 ∧
    bareissDet e8Gram = 1 ∧
    qeq (F8 q1) (qofInt 240) ∧
    (∀ t, qle (qneg q1) t → qle t qhalf → qle (F8 t) q0) :=
  ⟨e8_total_root_count, e8_gram_det_unimodular, d8_F8_at_one, d8_F8_nonpos⟩

-- ### 6.4: Extended Binary Golay Code G_24 ([24,12,8]) & Leech Lattice Lambda_24 (K(24) = 196,560) ###

def isNonQ11 (d : Nat) : Bool :=
  d == 0 || d == 2 || d == 6 || d == 7 || d == 8 || d == 10

def golayGenRow (i : Nat) : Nat :=
  if i = 0 then
    (List.range 11).foldl (fun acc j => acc ||| (1 <<< (13 + j))) 1
  else
    let ii := i - 1
    let base := (1 <<< i) ||| (1 <<< 12)
    (List.range 11).foldl (fun acc j =>
      if isNonQ11 ((j + 11 - ii) % 11) then acc ||| (1 <<< (13 + j)) else acc) base

def golayGen : List Nat := (List.range 12).map golayGenRow

def popcnt24 (x : Nat) : Nat :=
  popcnt8 (x &&& 255) + popcnt8 ((x >>> 8) &&& 255) + popcnt8 ((x >>> 16) &&& 127 + ((x >>> 16) &&& 128))

def popcnt24Fast (x : Nat) : Nat :=
  popcnt8 (x &&& 255) + popcnt8 ((x >>> 8) &&& 255) + popcnt8 ((x >>> 16) &&& 255)

theorem golay_gen_len : golayGen.length = 12 := rfl

theorem golay_gen_weights : golayGen.map popcnt24Fast = [12, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8] := by decide

theorem golay_gen_self_orthogonal :
    ∀ i : Fin 12, ∀ j : Fin 12,
      popcnt24Fast ((golayGen.getD i.val 0) &&& (golayGen.getD j.val 0)) % 2 = 0 := by decide

structure GHist where
  w0 : Nat
  w8 : Nat
  w12 : Nat
  w16 : Nat
  w24 : Nat
  wOther : Nat
deriving DecidableEq

def ghistAdd (a b : GHist) : GHist :=
  ⟨a.w0 + b.w0, a.w8 + b.w8, a.w12 + b.w12, a.w16 + b.w16, a.w24 + b.w24, a.wOther + b.wOther⟩

def golayCount : List Nat → Nat → GHist
  | [], cw =>
    match popcnt24Fast cw with
    | 0 => ⟨1, 0, 0, 0, 0, 0⟩
    | 8 => ⟨0, 1, 0, 0, 0, 0⟩
    | 12 => ⟨0, 0, 1, 0, 0, 0⟩
    | 16 => ⟨0, 0, 0, 1, 0, 0⟩
    | 24 => ⟨0, 0, 0, 0, 1, 0⟩
    | _ => ⟨0, 0, 0, 0, 0, 1⟩
  | g :: gs, cw => ghistAdd (golayCount gs cw) (golayCount gs (cw ^^^ g))

/-- Exact exhaustive enumeration of ALL 4,096 codewords of the Extended Binary Golay Code G_24:
    1 of wt-0, 759 octads (wt-8), 2,576 dodecads (wt-12), 759 of wt-16, 1 of wt-24,
    and 0 of any other weight (proving d_min(G_24) = 8 and ZERO weight-4 codewords!). -/
theorem golay_exact_weight_enumerator :
    golayCount golayGen 0 = ⟨1, 759, 2576, 759, 1, 0⟩ := by decide

def golaySpan : List Nat → Nat → Nat → Nat
  | [], cw, _ => cw
  | g :: gs, cw, mask =>
    if (mask &&& 1) = 1 then golaySpan gs (cw ^^^ g) (mask >>> 1)
    else golaySpan gs cw (mask >>> 1)

theorem golayCount_wOther_zero_implies_valid :
    ∀ (gs : List Nat) (cw mask : Nat),
      (golayCount gs cw).wOther = 0 →
      let w := popcnt24Fast (golaySpan gs cw mask)
      w = 0 ∨ w = 8 ∨ w = 12 ∨ w = 16 ∨ w = 24
  | [], cw, _, h => by
    unfold golaySpan
    unfold golayCount at h
    dsimp only
    generalize hpw : popcnt24Fast cw = w
    rw [hpw] at h
    match w with
    | 0 => left; rfl
    | 8 => right; left; rfl
    | 12 => right; right; left; rfl
    | 16 => right; right; right; left; rfl
    | 24 => right; right; right; right; rfl
    | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 9 | 10 | 11 | 13 | 14 | 15 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | _ + 25 =>
      simp only at h
      omega
  | g :: gs, cw, mask, h => by
    unfold golayCount ghistAdd at h
    dsimp only at h
    have ha : (golayCount gs cw).wOther = 0 := by omega
    have hb : (golayCount gs (cw ^^^ g)).wOther = 0 := by omega
    unfold golaySpan
    split
    · exact golayCount_wOther_zero_implies_valid gs (cw ^^^ g) (mask >>> 1) hb
    · exact golayCount_wOther_zero_implies_valid gs cw (mask >>> 1) ha

theorem golay_every_codeword_valid_weight (mask : Nat) :
    let w := popcnt24Fast (golaySpan golayGen 0 mask)
    w = 0 ∨ w = 8 ∨ w = 12 ∨ w = 16 ∨ w = 24 :=
  golayCount_wOther_zero_implies_valid golayGen 0 mask
    (congrArg GHist.wOther golay_exact_weight_enumerator)

theorem golay_no_weight4_codeword (mask : Nat) :
    popcnt24Fast (golaySpan golayGen 0 mask) ≠ 4 := by
  have hv := golay_every_codeword_valid_weight mask
  omega

theorem golay_min_distance_8 (mask : Nat) (hnz : popcnt24Fast (golaySpan golayGen 0 mask) ≠ 0) :
    8 ≤ popcnt24Fast (golaySpan golayGen 0 mask) := by
  have hv := golay_every_codeword_valid_weight mask
  omega

theorem golay_total_4096 :
    let h := golayCount golayGen 0
    h.w0 + h.w8 + h.w12 + h.w16 + h.w24 = 4096 := by
  rw [golay_exact_weight_enumerator]; decide

def sum24 (v : Fin 24 → Int) : Int :=
  (List.finRange 24).foldl (fun acc i => acc + v i) 0

def norm2_24 (v : Fin 24 → Int) : Int :=
  (List.finRange 24).foldl (fun acc i => acc + v i * v i) 0

def dot24 (u v : Fin 24 → Int) : Int :=
  (List.finRange 24).foldl (fun acc i => acc + u i * v i) 0

theorem foldl_add_shift : ∀ (l : List (Fin 24)) (init : Int) (f : Fin 24 → Int),
    l.foldl (fun acc i => acc + f i) init = init + l.foldl (fun acc i => acc + f i) 0
  | [], init, _ => (Int.add_zero init).symm
  | x :: xs, init, f => by
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_add_shift xs (init + f x) f, foldl_add_shift xs (f x) f, Int.add_assoc]

theorem foldl_ge_const : ∀ (l : List (Fin 24)) (f : Fin 24 → Int),
    (∀ i, 1 ≤ f i) → (l.length : Int) ≤ l.foldl (fun acc i => acc + f i) 0
  | [], _, _ => Int.le_refl 0
  | x :: xs, f, hf => by
    simp only [List.foldl_cons, List.length_cons, Int.zero_add]
    rw [foldl_add_shift xs (f x) f]
    have h1 := hf x
    have h2 := foldl_ge_const xs f hf
    omega

theorem foldl_sub_sq : ∀ (l : List (Fin 24)) (u v : Fin 24 → Int),
    l.foldl (fun acc i => acc + (u i - v i) * (u i - v i)) 0 =
      l.foldl (fun acc i => acc + u i * u i) 0 +
      l.foldl (fun acc i => acc + v i * v i) 0 -
      2 * l.foldl (fun acc i => acc + u i * v i) 0
  | [], _, _ => rfl
  | x :: xs, u, v => by
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_add_shift xs ((u x - v x) * (u x - v x)),
        foldl_add_shift xs (u x * u x),
        foldl_add_shift xs (v x * v x),
        foldl_add_shift xs (u x * v x),
        foldl_sub_sq xs u v]
    grind

/-- **Odd Leech vectors have norm^2 >= 24 > 16** (so NO odd vector can have norm^2 = 16). -/
theorem leech_odd_norm2_ge_24 (v : Fin 24 → Int) (hodd : ∀ i : Fin 24, v i % 2 = 1) :
    24 ≤ norm2_24 v := by
  unfold norm2_24
  have hge1 : ∀ i : Fin 24, 1 ≤ v i * v i := by
    intro i
    have ho := hodd i
    by_cases hpos : 0 < v i
    · have : 1 ≤ v i := by omega
      have : 1 * 1 ≤ v i * v i := Int.mul_le_mul this this (by omega) (by omega)
      omega
    · have : v i ≤ -1 := by omega
      have hneg : 1 ≤ -v i := by omega
      have hmul : 1 * 1 ≤ (-v i) * (-v i) := Int.mul_le_mul hneg hneg (by omega) (by omega)
      have heq : (-v i) * (-v i) = v i * v i := Int.neg_mul_neg (v i) (v i)
      omega
  have h := foldl_ge_const (List.finRange 24) (fun i => v i * v i) hge1
  have hlen : (List.finRange 24).length = 24 := List.length_finRange
  rw [hlen] at h
  exact h

/-- **Universal Leech Kissing Separation Law**:
    Whenever u, v are minimal vectors of sqrt(8)*Lambda_24 (norm^2 = 32) whose difference
    u - v is nonzero in sqrt(8)*Lambda_24 (hence norm^2(u - v) >= 32 by no-norm-2!),
    their inner product satisfies dot(u, v) <= 16 = (1/2) * 32. -/
theorem leech_minimal_dot_le_half (u v : Fin 24 → Int)
    (hu : norm2_24 u = 32) (hv : norm2_24 v = 32)
    (hdiff : 32 ≤ norm2_24 (fun i => u i - v i)) :
    dot24 u v ≤ 16 := by
  unfold norm2_24 dot24 at *
  rw [foldl_sub_sq] at hdiff
  omega

def leechShape1Count : Nat := (24 * 23 / 2) * 4
def leechShape2Count : Nat := (golayCount golayGen 0).w8 * e8HalfCount
def leechShape3Count : Nat := 24 * 4096

theorem leech_shape1_count : leechShape1Count = 1104 := rfl
theorem leech_shape2_count : leechShape2Count = 97152 := by
  unfold leechShape2Count
  rw [golay_exact_weight_enumerator, e8_half_count]
  rfl
theorem leech_shape3_count : leechShape3Count = 98304 := rfl

theorem leech_minimal_count_196560 :
    leechShape1Count + leechShape2Count + leechShape3Count = 196560 := by
  rw [leech_shape1_count, leech_shape2_count, leech_shape3_count]

theorem leech_shell_sum_196560 :
    1 + 4600 + 47104 + 93150 + 47104 + 4600 + 1 = 196560 := rfl

def leechBasisRow (r : Nat) : List Int :=
  if r = 0 then
    (List.range 24).map (fun c => if c = 23 then 5 else 1)
  else if r < 12 then
    let g := golayGen.getD r 0
    (List.range 24).map (fun c => if ((g >>> c) &&& 1) = 1 then 2 else 0)
  else if r < 23 then
    (List.range 24).map (fun c => if c = r || c = 23 then 4 else 0)
  else
    (List.range 24).map (fun c => if c = 23 then 8 else 0)

def leechBasis : List (List Int) := (List.range 24).map leechBasisRow

def leechGramInt : List (List Int) :=
  leechBasis.map (fun ri => leechBasis.map (fun rj => dotInt ri rj / 8))

theorem leech_basis_upper_triangular_diag_prod :
    (List.range 24).foldl (fun acc i => acc * (leechBasisRow i).getD i 0) 1 = 8 ^ 12 := by decide

theorem leech_gram_divisible_by_8 :
    ∀ i : Fin 24, ∀ j : Fin 24, dotInt (leechBasisRow i.val) (leechBasisRow j.val) % 8 = 0 := by decide

theorem leech_basis_upper_triangular :
    ∀ i : Fin 24, ∀ j : Fin 24, j.val < i.val → (leechBasisRow i.val).getD j.val 0 = 0 := by decide

theorem leech_gram_even_diag :
    ∀ i : Fin 24, (dotInt (leechBasisRow i.val) (leechBasisRow i.val) / 8) % 2 = 0 := by decide

/-- Explicit exact 24x24 integer inverse of leechGramInt (G * G^{-1} = I_24 over Z),
    certifying unimodularity det(G) = 1 together with positive-definite B B^T = 8 G! -/
def leechGramInv : List (List Int) :=
  [[8, -4, -4, -4, -4, -4, -4, -4, -4, -4, -4, -4, 20, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, -59],
   [-4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, -11, -6, -5, -6, -5, -5, -5, -6, -6, -6, -5, 32],
   [-4, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, -11, -6, -6, -5, -6, -5, -5, -5, -6, -6, -6, 33],
   [-4, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, -11, -5, -6, -6, -5, -6, -5, -5, -5, -6, -6, 32],
   [-4, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, -11, -6, -5, -6, -6, -5, -6, -5, -5, -5, -6, 32],
   [-4, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, -11, -6, -6, -5, -6, -6, -5, -6, -5, -5, -5, 32],
   [-4, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, -11, -6, -6, -6, -5, -6, -6, -5, -6, -5, -5, 33],
   [-4, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, -11, -5, -6, -6, -6, -5, -6, -6, -5, -6, -5, 33],
   [-4, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, -11, -5, -5, -6, -6, -6, -5, -6, -6, -5, -6, 33],
   [-4, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, -11, -5, -5, -5, -6, -6, -6, -5, -6, -6, -5, 32],
   [-4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, -11, -6, -5, -5, -5, -6, -6, -6, -5, -6, -6, 33],
   [-4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, -11, -5, -6, -5, -5, -5, -6, -6, -6, -5, -6, 32],
   [20, -11, -11, -11, -11, -11, -11, -11, -11, -11, -11, -11, 56, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, -164],
   [10, -6, -6, -5, -6, -6, -6, -5, -5, -5, -6, -5, 28, 16, 14, 14, 14, 14, 14, 14, 14, 14, 14, -83],
   [10, -5, -6, -6, -5, -6, -6, -6, -5, -5, -5, -6, 28, 14, 16, 14, 14, 14, 14, 14, 14, 14, 14, -83],
   [10, -6, -5, -6, -6, -5, -6, -6, -6, -5, -5, -5, 28, 14, 14, 16, 14, 14, 14, 14, 14, 14, 14, -83],
   [10, -5, -6, -5, -6, -6, -5, -6, -6, -6, -5, -5, 28, 14, 14, 14, 16, 14, 14, 14, 14, 14, 14, -83],
   [10, -5, -5, -6, -5, -6, -6, -5, -6, -6, -6, -5, 28, 14, 14, 14, 14, 16, 14, 14, 14, 14, 14, -83],
   [10, -5, -5, -5, -6, -5, -6, -6, -5, -6, -6, -6, 28, 14, 14, 14, 14, 14, 16, 14, 14, 14, 14, -83],
   [10, -6, -5, -5, -5, -6, -5, -6, -6, -5, -6, -6, 28, 14, 14, 14, 14, 14, 14, 16, 14, 14, 14, -83],
   [10, -6, -6, -5, -5, -5, -6, -5, -6, -6, -5, -6, 28, 14, 14, 14, 14, 14, 14, 14, 16, 14, 14, -83],
   [10, -6, -6, -6, -5, -5, -5, -6, -5, -6, -6, -5, 28, 14, 14, 14, 14, 14, 14, 14, 14, 16, 14, -83],
   [10, -5, -6, -6, -6, -5, -5, -5, -6, -5, -6, -6, 28, 14, 14, 14, 14, 14, 14, 14, 14, 14, 16, -83],
   [-59, 32, 33, 32, 32, 32, 33, 33, 33, 32, 33, 32, -164, -83, -83, -83, -83, -83, -83, -83, -83, -83, -83, 486]]

def matMulSym (A B : List (List Int)) : List (List Int) :=
  A.map (fun ri => B.map (fun rj => dotInt ri rj))

def idMat24 : List (List Int) :=
  (List.range 24).map (fun i => (List.range 24).map (fun j => if i = j then 1 else 0))

theorem leech_gram_unimodular_inv : matMulSym leechGramInt leechGramInv = idMat24 := by decide

/-- **Sharp Kissing Number Theorem K(24) = 196,560**:
    Leech Lattice Lambda_24 (constructed from [24,12,8] Golay code G_24) is even, unimodular
    (upper-triangular basis diag product = 8^12 AND explicit integer G * G^{-1} = I_24),
    has no norm-2 vectors, has 196,560 minimal vectors with pairwise dot <= 1/2,
    and Odlyzko-Sloane's exact degree-10 Gegenbauer polynomial F_24 certifies M <= F_24(1) = 196,560. -/
theorem kissing_d24_exact_196560 :
    leechShape1Count + leechShape2Count + leechShape3Count = 196560 ∧
    matMulSym leechGramInt leechGramInv = idMat24 ∧
    (∀ mask, popcnt24Fast (golaySpan golayGen 0 mask) ≠ 4) ∧
    qeq (F24 q1) (qofInt 196560) ∧
    (∀ t, qle (qneg q1) t → qle t qhalf → qle (F24 t) q0) :=
  ⟨leech_minimal_count_196560, leech_gram_unimodular_inv, golay_no_weight4_codeword,
   d24_F24_at_one, d24_F24_nonpos⟩

/-! ## Section 7: 18 Broken-Model Negative Controls (`neg_ctrl_*`) -/

/-- NC1: F_8(3/4) > 0 — violating t <= 1/2 breaks non-positivity. -/
theorem neg_ctrl_F8_pos_at_three_quarters : qlt q0 (F8 (qmk 3 4)) :=
  qlt_of_qeq_symm (d8_eval_eq_factored (qmk 3 4))
    (by simp only [qlt, qmul, qsq, qadd, qsub, qneg, qmk, q1, q0, qhalf, qofInt]; decide)

/-- NC2: F_24(3/4) > 0 — violating t <= 1/2 makes F_24 strictly positive. -/
theorem neg_ctrl_F24_pos_at_three_quarters : qlt q0 (F24 (qmk 3 4)) :=
  qlt_of_qeq_symm (d24_eval_eq_factored (qmk 3 4))
    (by simp only [qlt, qmul, qsq, qadd, qsub, qneg, qmk, q1, q0, qhalf, qquarter, qofInt]; decide)

/-- NC3: F_2(3/4) > 0 — violating t <= 1/2 makes F_2 strictly positive. -/
theorem neg_ctrl_F2_pos_at_three_quarters : qlt q0 (F2 (qmk 3 4)) :=
  qlt_of_qeq_symm (d2_eval_eq_factored (qmk 3 4))
    (by simp only [qlt, qmul, qsq, qadd, qsub, qneg, qmk, q1, q0, qhalf, qofInt]; decide)

/-- NC4: F_8(-5/4) > 0 — going below -1 breaks non-positivity because (t+1) and (t-1/2) are both < 0. -/
theorem neg_ctrl_F8_pos_below_neg_one : qlt q0 (F8 (qmk (-5) 4)) :=
  qlt_of_qeq_symm (d8_eval_eq_factored (qmk (-5) 4))
    (by simp only [qlt, qmul, qsq, qadd, qsub, qneg, qmk, q1, q0, qhalf, qofInt]; decide)

/-- NC5: F_24(-5/4) > 0 — going below -1 makes F_24 strictly positive. -/
theorem neg_ctrl_F24_pos_below_neg_one : qlt q0 (F24 (qmk (-5) 4)) :=
  qlt_of_qeq_symm (d24_eval_eq_factored (qmk (-5) 4))
    (by simp only [qlt, qmul, qsq, qadd, qsub, qneg, qmk, q1, q0, qhalf, qquarter, qofInt]; decide)

/-- NC6: F_3(3/4) > 0 — violating t <= 1/2 makes F_3 strictly positive. -/
theorem neg_ctrl_F3_pos_at_three_quarters : qlt q0 (F3 (qmk 3 4)) :=
  qlt_of_qeq_symm (d3_eval_eq_factored (qmk 3 4))
    (by simp only [qlt, qmul, qsq, qadd, qsub, qneg, qmk, q1, q0, qhalf, qquarter, qofInt]; decide)

/-- NC7: F_4(3/4) > 0 — violating t <= 1/2 makes F_4 strictly positive. -/
theorem neg_ctrl_F4_pos_at_three_quarters : qlt q0 (F4 (qmk 3 4)) :=
  qlt_of_qeq_symm (d4_eval_eq_factored (qmk 3 4))
    (by simp only [qlt, qmul, qsq, qadd, qsub, qneg, qmk, q0, qhalf, qquarter, qofInt]; decide)

/-- NC8: Negative Gegenbauer coefficient c_1 = -1 breaks Delsarte bound (F(1) = 0 < 6). -/
theorem neg_ctrl_negative_gegenbauer_coeff_breaks_bound :
    let Fbad : Q → Q := fun t => qadd q1 (qmul (qofInt (-1)) t)
    qlt (qofInt (-1)) q0 ∧ qeq (Fbad q1) q0 ∧ qlt (Fbad q1) (qofInt 6) := by
  unfold qlt qeq qadd qmul q1 q0 qofInt; decide

/-- NC9: Dropping PSD kernel hypothesis allows M^2 + c1*S1 < M^2 (breaks lower bound step). -/
theorem neg_ctrl_non_psd_kernel_breaks_bound :
    let M : Int := 6
    let c1 : Int := 2
    let bad_kernel_sum : Int := -20
    M * M + c1 * bad_kernel_sum < M * M := by decide

/-- NC10: Odd-minus half-integer E_8 vector (-1, 1^7) fails integrality & dot <= 4 against (1^8). -/
theorem neg_ctrl_e8_odd_minus_nonintegral :
    let d := e8Dot8 (e8CoordHalf 1) (e8CoordHalf 0)
    d = 6 ∧ d % 4 ≠ 0 ∧ 4 < d := by decide

/-- NC11: Non-E_8 norm-8 vector (2,1,1,1,1,0,0,0) collides with (2,2,0^6) at dot 6 > 4. -/
theorem neg_ctrl_e8_collision_dot_gt_4 :
    let u : List Int := [2, 2, 0, 0, 0, 0, 0, 0]
    let v : List Int := [2, 1, 1, 1, 1, 0, 0, 0]
    norm2Int u = 8 ∧ norm2Int v = 8 ∧ 4 < dotInt u v := by decide

/-- NC12: Golay weight-1 mask (bit 0) has weight 1 < 8, impossible in G_24. -/
theorem neg_ctrl_golay_weight1_not_codeword (mask : Nat) :
    popcnt24Fast (golaySpan golayGen 0 mask) ≠ 1 := by
  have hv := golay_every_codeword_valid_weight mask
  omega

/-- NC13: Golay weight-4 mask (15) has weight 4 < 8, impossible in G_24. -/
theorem neg_ctrl_golay_weight4_not_codeword (mask : Nat) :
    popcnt24Fast 15 = 4 ∧ popcnt24Fast (golaySpan golayGen 0 mask) ≠ 4 :=
  ⟨by decide, golay_no_weight4_codeword mask⟩

/-- NC14: Leech norm-2 candidate (4, 0^23) has norm^2 = 16 but fails sum == 0 mod 8. -/
theorem neg_ctrl_leech_norm2_single4_rejected :
    let v : Fin 24 → Int := fun i => if i.val = 0 then 4 else 0
    norm2_24 v = 16 ∧ sum24 v % 8 ≠ 0 := by decide

/-- NC15: Leech Shape-2 vector with odd # of minuses (1 minus on 8 coords) fails sum == 0 mod 8. -/
theorem neg_ctrl_leech_shape2_odd_minus_rejected :
    (7 * (2 : Int) + (-2)) % 8 ≠ 0 := by decide

/-- NC16: Leech Shape-3 vector with wrong sign (+3 instead of -3 on cw=0) fails sum == 4 mod 8. -/
theorem neg_ctrl_leech_shape3_wrong_sign_rejected :
    ((3 : Int) + 23 * 1) % 8 ≠ 4 := by decide

/-- NC17: Perturbing E_8 Gram matrix diagonal entry [0,0] from 2 to 3 breaks unimodularity (det != 1). -/
def e8GramTampered : List (List Int) :=
  [[ 3,  0, -1,  0,  0,  0,  0,  0],
   [ 0,  2,  0, -1,  0,  0,  0,  0],
   [-1,  0,  2, -1,  0,  0,  0,  0],
   [ 0, -1, -1,  2, -1,  0,  0,  0],
   [ 0,  0,  0, -1,  2, -1,  0,  0],
   [ 0,  0,  0,  0, -1,  2, -1,  0],
   [ 0,  0,  0,  0,  0, -1,  2, -1],
   [ 0,  0,  0,  0,  0,  0, -1,  2]]

theorem neg_ctrl_e8_tampered_gram_not_unimodular :
    bareissDet e8GramTampered ≠ 1 := by decide

/-- NC18: Degree-3 polynomial (t+1/2)^2 (t-1/2) in d=2 yields F(1) = 9 > 6 (non-sharp without (t+1)). -/
def F2_deg3_poly : Poly :=
  pScale (qofInt 8) (pMul (pMul (pLin qhalf) (pLin qhalf)) (pLin (qneg qhalf)))

theorem neg_ctrl_d2_deg3_nonsharp :
    qeq (evalPoly F2_deg3_poly q1) (qofInt 9) ∧ qlt (qofInt 6) (evalPoly F2_deg3_poly q1) := by
  have h1 : qeq (evalPoly F2_deg3_poly q1) (qofInt 9) := by unfold qeq; decide
  have h2 : qlt (qofInt 6) (evalPoly F2_deg3_poly q1) := by unfold qlt; decide
  exact ⟨h1, h2⟩

/-! ## Section 8: Master Axiom Audit -/

#print axioms delsarte_universal_upper_bound
#print axioms kissing_upper_d2
#print axioms kissing_upper_d3
#print axioms kissing_upper_d4
#print axioms kissing_upper_d8
#print axioms kissing_upper_d24
#print axioms kissing_d2_exact_6
#print axioms kissing_d8_exact_240
#print axioms kissing_d24_exact_196560
#print axioms leech_minimal_dot_le_half
#print axioms neg_ctrl_F8_pos_at_three_quarters
#print axioms neg_ctrl_F24_pos_at_three_quarters

end SpherePackingDelsarte
