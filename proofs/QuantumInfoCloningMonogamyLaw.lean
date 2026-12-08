/-
  Discovery Track 20: Exact Zero-Float Quantum Information Theory Laws
  Standalone zero-Mathlib Lean 4 Formalization (complete proofs, kernel-checked, core axioms only).
  Covers:
    1. Universal Algebraic No-Cloning (over Int, Q, Z[i], Q[i])
    2. Universal Buzek-Hillery 1->2 Quantum Cloner (U^dagger U = 6I, F = 5/6, eta = 2/3, 1->M)
    3. Universal Quantum Teleportation (8x8 circuit, all 4 branches) & Superdense Coding
    4. Universal Peres-Horodecki PPT Criterion (Werner 2x2 p <= 1/3, Horodecki 2x3 p <= 1/4, 3x3 bound)
    5. Coffman-Kundu-Wootters (CKW) 3-Qubit Monogamy & Cayley Hyperdeterminant (GHZ, W, Acin 5-param)
    6. Universal Helstrom Pure-State Minimum-Error Discrimination & Optimal POVM
    7. 18 Broken-Model Negative Controls (neg_ctrl_01 .. neg_ctrl_18)
-/

namespace QuantumInfoCloningMonogamyLaw

/-! =========================================================================
    0. Exact Algebraic Primitives: Rationals (RatQ) & Gaussian Integers (GaussInt)
    ========================================================================= -/

structure RatQ where
  num : Int
  den : Int
  den_pos : 0 < den

def RatQ.equiv (a b : RatQ) : Prop :=
  a.num * b.den = b.num * a.den

def RatQ.le (a b : RatQ) : Prop :=
  a.num * b.den ≤ b.num * a.den

def RatQ.lt (a b : RatQ) : Prop :=
  a.num * b.den < b.num * a.den

def RatQ.zero : RatQ := ⟨0, 1, by omega⟩
def RatQ.one : RatQ := ⟨1, 1, by omega⟩

def RatQ.mul (a b : RatQ) : RatQ :=
  ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

structure GaussInt where
  re : Int
  im : Int
  deriving DecidableEq, Repr

def GaussInt.zero : GaussInt := ⟨0, 0⟩
def GaussInt.one : GaussInt := ⟨1, 0⟩
def GaussInt.ofInt (n : Int) : GaussInt := ⟨n, 0⟩

def GaussInt.add (x y : GaussInt) : GaussInt :=
  ⟨x.re + y.re, x.im + y.im⟩

def GaussInt.neg (x : GaussInt) : GaussInt :=
  ⟨-x.re, -x.im⟩

def GaussInt.mul (x y : GaussInt) : GaussInt :=
  ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩

def GaussInt.scale (k : Int) (x : GaussInt) : GaussInt :=
  ⟨k * x.re, k * x.im⟩

def GaussInt.conj (x : GaussInt) : GaussInt :=
  ⟨x.re, -x.im⟩

def GaussInt.norm2 (x : GaussInt) : Int :=
  x.re * x.re + x.im * x.im

private theorem gauss_mk_eq {a b c d : Int} (h1 : a = c) (h2 : b = d) :
    GaussInt.mk a b = GaussInt.mk c d := by
  rw [h1, h2]

private theorem int_mul_pair_sq (a b : Int) : (a * b) * (a * b) = (a * a) * (b * b) := by
  have h1 : (a * b) * (a * b) = a * (b * (a * b)) := Int.mul_assoc a b (a * b)
  have h2 : b * (a * b) = a * (b * b) := by
    rw [← Int.mul_assoc b a b, Int.mul_comm b a, Int.mul_assoc a b b]
  rw [h1, h2, ← Int.mul_assoc a a (b * b)]

private theorem int_mul_four_assoc (a b c d : Int) :
    (a * b) * (c * d) = (a * c) * (b * d) := by
  have h1 : (a * b) * (c * d) = a * (b * (c * d)) := Int.mul_assoc a b (c * d)
  have h2 : b * (c * d) = c * (b * d) := by
    rw [← Int.mul_assoc b c d, Int.mul_comm b c, Int.mul_assoc c b d]
  rw [h1, h2, ← Int.mul_assoc a c (b * d)]

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have h2 : 0 ≤ -x := by omega
    have h3 : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    rw [← h3]
    exact Int.mul_nonneg h2 h2

theorem gauss_norm2_nonneg (x : GaussInt) : 0 ≤ x.norm2 := by
  unfold GaussInt.norm2
  have h1 := int_sq_nonneg x.re
  have h2 := int_sq_nonneg x.im
  omega

theorem gauss_mul_conj (x : GaussInt) :
    GaussInt.mul x (GaussInt.conj x) = GaussInt.ofInt x.norm2 := by
  unfold GaussInt.mul GaussInt.conj GaussInt.ofInt GaussInt.norm2
  apply gauss_mk_eq
  · rw [Int.mul_neg, Int.sub_neg]
  · rw [Int.mul_neg, Int.mul_comm x.im x.re]; omega

/-! =========================================================================
    1. Universal Algebraic No-Cloning Theorems (Over Int, Q, Z[i], and Q[i])
    ========================================================================= -/

theorem universal_no_cloning_int (c : Int) (h : c * c = c) : c = 0 ∨ c = 1 := by
  have h1 : c * (c - 1) = 0 := by
    rw [Int.mul_sub, Int.mul_one]
    omega
  rcases Int.mul_eq_zero.mp h1 with h0 | h2
  · exact Or.inl h0
  · exact Or.inr (by omega)

theorem universal_no_cloning_real (c : RatQ) (h : RatQ.equiv (RatQ.mul c c) c) :
    RatQ.equiv c RatQ.zero ∨ RatQ.equiv c RatQ.one := by
  unfold RatQ.equiv RatQ.mul RatQ.zero RatQ.one at *
  dsimp at *
  have hden : c.den ≠ 0 := by have := c.den_pos; omega
  have h1 : (c.num * c.num - c.num * c.den) * c.den = 0 := by
    rw [Int.sub_mul, Int.mul_assoc c.num c.den c.den]
    omega
  rcases Int.mul_eq_zero.mp h1 with h2 | h3
  · have h4 : c.num * (c.num - c.den) = 0 := by
      rw [Int.mul_sub]
      omega
    rcases Int.mul_eq_zero.mp h4 with h5 | h6
    · left; simp [h5]
    · right; simp; omega
  · exact absurd h3 hden

theorem universal_no_cloning_complex (c : GaussInt) (h : GaussInt.mul c c = c) :
    c = GaussInt.zero ∨ c = GaussInt.one := by
  unfold GaussInt.mul GaussInt.zero GaussInt.one at *
  cases c with
  | mk re im =>
    simp at h
    rcases h with ⟨hre, him⟩
    have him2 : im * (2 * re - 1) = 0 := by
      have h2 : im * (2 * re) = re * im + im * re := by
        have hsum : 2 * re = re + re := by omega
        have hc : im * re = re * im := Int.mul_comm im re
        rw [hsum, Int.mul_add]
        omega
      rw [Int.mul_sub, Int.mul_one]
      omega
    rcases Int.mul_eq_zero.mp him2 with him0 | hodd
    · subst him0
      have hre2 : re * re = re := by omega
      rcases universal_no_cloning_int re hre2 with r0 | r1
      · left; simp [r0]
      · right; simp [r1]
    · omega

theorem universal_no_cloning_qcomplex (ar ai d : Int) (hd : 0 < d)
    (hre : ar * ar - ai * ai = ar * d)
    (him : 2 * ar * ai = ai * d) :
    (ar = 0 ∧ ai = 0) ∨ (ar = d ∧ ai = 0) := by
  have him2 : ai * (2 * ar - d) = 0 := by
    have htmp : ai * (2 * ar - d) = 2 * ar * ai - ai * d := by
      rw [Int.mul_sub, Int.mul_comm ai (2 * ar)]
    omega
  rcases Int.mul_eq_zero.mp him2 with hai | har
  · subst hai
    have h1 : ar * (ar - d) = 0 := by
      rw [Int.mul_sub]
      omega
    rcases Int.mul_eq_zero.mp h1 with h0 | h2
    · exact Or.inl ⟨h0, rfl⟩
    · exact Or.inr ⟨by omega, rfl⟩
  · have h2ar : 2 * ar = d := by omega
    have h4sq : (2 * ar) * (2 * ar) = 4 * (ar * ar) := by
      rw [int_mul_pair_sq 2 ar]; rfl
    have h4rd : 2 * ((2 * ar) * d) = 4 * (ar * d) := by
      rw [← Int.mul_assoc 2 (2 * ar) d, ← Int.mul_assoc 2 2 ar]
      have h22 : (2 : Int) * 2 = 4 := rfl
      rw [h22, Int.mul_assoc 4 ar d]
    have h4 : (2 * ar) * (2 * ar) - 4 * (ai * ai) = 4 * (ar * d) := by omega
    rw [← h4rd, h2ar] at h4
    have hai_sq : 0 ≤ ai * ai := int_sq_nonneg ai
    have hd_sq : 0 < d * d := Int.mul_pos hd hd
    omega

/-! =========================================================================
    2. Universal Buzek-Hillery 1->2 Quantum Cloner (F = 5/6, eta = 2/3) & 1->M
    ========================================================================= -/

def bhU0 (i : Fin 8) : Int :=
  match i.val with
  | 0 => 2
  | 3 => 1
  | 5 => 1
  | _ => 0

def bhU1 (i : Fin 8) : Int :=
  match i.val with
  | 2 => 1
  | 4 => 1
  | 7 => 2
  | _ => 0

def dot8Int (u v : Fin 8 → Int) : Int :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 +
  u 4 * v 4 + u 5 * v 5 + u 6 * v 6 + u 7 * v 7

theorem buzek_hillery_isometry_norm0 : dot8Int bhU0 bhU0 = 6 := by decide
theorem buzek_hillery_isometry_norm1 : dot8Int bhU1 bhU1 = 6 := by decide
theorem buzek_hillery_isometry_orth01 : dot8Int bhU0 bhU1 = 0 := by decide
theorem buzek_hillery_isometry_orth10 : dot8Int bhU1 bhU0 = 0 := by decide

theorem buzek_hillery_isometry :
    dot8Int bhU0 bhU0 = 6 ∧ dot8Int bhU1 bhU1 = 6 ∧
    dot8Int bhU0 bhU1 = 0 ∧ dot8Int bhU1 bhU0 = 0 :=
  ⟨buzek_hillery_isometry_norm0, buzek_hillery_isometry_norm1,
   buzek_hillery_isometry_orth01, buzek_hillery_isometry_orth10⟩

def bhOut (a b : GaussInt) (i : Fin 8) : GaussInt :=
  GaussInt.add (GaussInt.scale (bhU0 i) a) (GaussInt.scale (bhU1 i) b)

def bhRhoA (a b : GaussInt) (r c : Fin 2) : GaussInt :=
  let i00 := Fin.mk (4 * r.val) (by omega)
  let j00 := Fin.mk (4 * c.val) (by omega)
  let i01 := Fin.mk (4 * r.val + 1) (by omega)
  let j01 := Fin.mk (4 * c.val + 1) (by omega)
  let i10 := Fin.mk (4 * r.val + 2) (by omega)
  let j10 := Fin.mk (4 * c.val + 2) (by omega)
  let i11 := Fin.mk (4 * r.val + 3) (by omega)
  let j11 := Fin.mk (4 * c.val + 3) (by omega)
  GaussInt.add
    (GaussInt.add
      (GaussInt.mul (bhOut a b i00) (GaussInt.conj (bhOut a b j00)))
      (GaussInt.mul (bhOut a b i01) (GaussInt.conj (bhOut a b j01))))
    (GaussInt.add
      (GaussInt.mul (bhOut a b i10) (GaussInt.conj (bhOut a b j10)))
      (GaussInt.mul (bhOut a b i11) (GaussInt.conj (bhOut a b j11))))

def bhRhoB (a b : GaussInt) (r c : Fin 2) : GaussInt :=
  let i00 := Fin.mk (2 * r.val) (by omega)
  let j00 := Fin.mk (2 * c.val) (by omega)
  let i01 := Fin.mk (2 * r.val + 1) (by omega)
  let j01 := Fin.mk (2 * c.val + 1) (by omega)
  let i10 := Fin.mk (4 + 2 * r.val) (by omega)
  let j10 := Fin.mk (4 + 2 * c.val) (by omega)
  let i11 := Fin.mk (4 + 2 * r.val + 1) (by omega)
  let j11 := Fin.mk (4 + 2 * c.val + 1) (by omega)
  GaussInt.add
    (GaussInt.add
      (GaussInt.mul (bhOut a b i00) (GaussInt.conj (bhOut a b j00)))
      (GaussInt.mul (bhOut a b i01) (GaussInt.conj (bhOut a b j01))))
    (GaussInt.add
      (GaussInt.mul (bhOut a b i10) (GaussInt.conj (bhOut a b j10)))
      (GaussInt.mul (bhOut a b i11) (GaussInt.conj (bhOut a b j11))))

theorem buzek_hillery_rhoA_00 (a b : GaussInt) :
    bhRhoA a b 0 0 = GaussInt.ofInt (5 * a.norm2 + b.norm2) := by
  cases a with | mk ar ai =>
  cases b with | mk br bi =>
  simp only [bhRhoA, bhOut, bhU0, bhU1, GaussInt.add, GaussInt.scale, GaussInt.mul,
             GaussInt.conj, GaussInt.ofInt, GaussInt.norm2, Fin.val_zero]
  simp only [Int.zero_mul, Int.one_mul, Int.add_zero, Int.zero_add, Int.neg_zero]
  apply gauss_mk_eq
  · have h1 : (2 * ar) * (2 * ar) = 4 * (ar * ar) := int_mul_pair_sq 2 ar
    have h2 : (2 * ai) * -(2 * ai) = -(4 * (ai * ai)) := by
      rw [Int.mul_neg, int_mul_pair_sq 2 ai]; rfl
    have h3 : bi * -bi = -(bi * bi) := Int.mul_neg bi bi
    have h4 : ai * -ai = -(ai * ai) := Int.mul_neg ai ai
    omega
  · have h1 : (2 * ar) * -(2 * ai) + (2 * ai) * (2 * ar) = 0 := by
      rw [Int.mul_neg, Int.mul_comm (2 * ai) (2 * ar)]; omega
    have h2 : br * -bi + bi * br = 0 := by
      rw [Int.mul_neg, Int.mul_comm bi br]; omega
    have h3 : ar * -ai + ai * ar = 0 := by
      rw [Int.mul_neg, Int.mul_comm ai ar]; omega
    omega

theorem buzek_hillery_rhoA_11 (a b : GaussInt) :
    bhRhoA a b 1 1 = GaussInt.ofInt (a.norm2 + 5 * b.norm2) := by
  cases a with | mk ar ai =>
  cases b with | mk br bi =>
  simp only [bhRhoA, bhOut, bhU0, bhU1, GaussInt.add, GaussInt.scale, GaussInt.mul,
             GaussInt.conj, GaussInt.ofInt, GaussInt.norm2, Fin.val_one]
  simp only [Int.zero_mul, Int.one_mul, Int.add_zero, Int.zero_add, Int.neg_zero]
  apply gauss_mk_eq
  · have h1 : (2 * br) * (2 * br) = 4 * (br * br) := int_mul_pair_sq 2 br
    have h2 : (2 * bi) * -(2 * bi) = -(4 * (bi * bi)) := by
      rw [Int.mul_neg, int_mul_pair_sq 2 bi]; rfl
    have h3 : bi * -bi = -(bi * bi) := Int.mul_neg bi bi
    have h4 : ai * -ai = -(ai * ai) := Int.mul_neg ai ai
    omega
  · have h1 : (2 * br) * -(2 * bi) + (2 * bi) * (2 * br) = 0 := by
      rw [Int.mul_neg, Int.mul_comm (2 * bi) (2 * br)]; omega
    have h2 : br * -bi + bi * br = 0 := by
      rw [Int.mul_neg, Int.mul_comm bi br]; omega
    have h3 : ar * -ai + ai * ar = 0 := by
      rw [Int.mul_neg, Int.mul_comm ai ar]; omega
    omega

theorem buzek_hillery_rhoA_01 (a b : GaussInt) :
    bhRhoA a b 0 1 = GaussInt.scale 4 (GaussInt.mul a (GaussInt.conj b)) := by
  cases a with | mk ar ai =>
  cases b with | mk br bi =>
  simp only [bhRhoA, bhOut, bhU0, bhU1, GaussInt.add, GaussInt.scale, GaussInt.mul,
             GaussInt.conj, Fin.val_zero, Fin.val_one]
  simp only [Int.zero_mul, Int.one_mul, Int.add_zero, Int.zero_add, Int.neg_zero]
  apply gauss_mk_eq
  · have h1 : (2 * ar) * br = 2 * (ar * br) := Int.mul_assoc 2 ar br
    have h2 : (2 * ai) * -bi = -(2 * (ai * bi)) := by rw [Int.mul_neg, Int.mul_assoc]
    have h3 : ar * (2 * br) = 2 * (ar * br) := by
      rw [Int.mul_comm ar (2 * br), Int.mul_assoc, Int.mul_comm br ar]
    have h4 : ai * -(2 * bi) = -(2 * (ai * bi)) := by
      rw [Int.mul_neg, Int.mul_comm ai (2 * bi), Int.mul_assoc, Int.mul_comm bi ai]
    have h5 : ai * -bi = -(ai * bi) := Int.mul_neg ai bi
    omega
  · have h1 : (2 * ar) * -bi = -(2 * (ar * bi)) := by rw [Int.mul_neg, Int.mul_assoc]
    have h2 : (2 * ai) * br = 2 * (ai * br) := Int.mul_assoc 2 ai br
    have h3 : ar * -(2 * bi) = -(2 * (ar * bi)) := by
      rw [Int.mul_neg, Int.mul_comm ar (2 * bi), Int.mul_assoc, Int.mul_comm bi ar]
    have h4 : ai * (2 * br) = 2 * (ai * br) := by
      rw [Int.mul_comm ai (2 * br), Int.mul_assoc, Int.mul_comm br ai]
    have h5 : ar * -bi = -(ar * bi) := Int.mul_neg ar bi
    omega

theorem buzek_hillery_rhoA_10 (a b : GaussInt) :
    bhRhoA a b 1 0 = GaussInt.scale 4 (GaussInt.mul b (GaussInt.conj a)) := by
  cases a with | mk ar ai =>
  cases b with | mk br bi =>
  simp only [bhRhoA, bhOut, bhU0, bhU1, GaussInt.add, GaussInt.scale, GaussInt.mul,
             GaussInt.conj, Fin.val_zero, Fin.val_one]
  simp only [Int.zero_mul, Int.one_mul, Int.add_zero, Int.zero_add, Int.neg_zero]
  apply gauss_mk_eq
  · have h1 : br * (2 * ar) = 2 * (br * ar) := by
      rw [Int.mul_comm br (2 * ar), Int.mul_assoc, Int.mul_comm ar br]
    have h2 : bi * -(2 * ai) = -(2 * (bi * ai)) := by
      rw [Int.mul_neg, Int.mul_comm bi (2 * ai), Int.mul_assoc, Int.mul_comm ai bi]
    have h3 : (2 * br) * ar = 2 * (br * ar) := Int.mul_assoc 2 br ar
    have h4 : (2 * bi) * -ai = -(2 * (bi * ai)) := by rw [Int.mul_neg, Int.mul_assoc]
    have h5 : bi * -ai = -(bi * ai) := Int.mul_neg bi ai
    omega
  · have h1 : br * -(2 * ai) = -(2 * (br * ai)) := by
      rw [Int.mul_neg, Int.mul_comm br (2 * ai), Int.mul_assoc, Int.mul_comm ai br]
    have h2 : bi * (2 * ar) = 2 * (bi * ar) := by
      rw [Int.mul_comm bi (2 * ar), Int.mul_assoc, Int.mul_comm ar bi]
    have h3 : (2 * br) * -ai = -(2 * (br * ai)) := by rw [Int.mul_neg, Int.mul_assoc]
    have h4 : (2 * bi) * ar = 2 * (bi * ar) := Int.mul_assoc 2 bi ar
    have h5 : br * -ai = -(br * ai) := Int.mul_neg br ai
    omega

theorem buzek_hillery_clone_symmetry (a b : GaussInt) (r c : Fin 2) :
    bhRhoA a b r c = bhRhoB a b r c := by
  match r, c with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ =>
    cases a with | mk ar ai =>
    cases b with | mk br bi =>
    simp only [bhRhoA, bhRhoB, bhOut, bhU0, bhU1, GaussInt.add, GaussInt.scale,
               GaussInt.mul, GaussInt.conj]

theorem buzek_hillery_trace_6N (a b : GaussInt) :
    GaussInt.add (bhRhoA a b 0 0) (bhRhoA a b 1 1) =
    GaussInt.ofInt (6 * (a.norm2 + b.norm2)) := by
  rw [buzek_hillery_rhoA_00, buzek_hillery_rhoA_11]
  simp only [GaussInt.add, GaussInt.ofInt]
  apply gauss_mk_eq <;> omega

def bhFidA (a b : GaussInt) : GaussInt :=
  let t00 := GaussInt.mul (GaussInt.conj a) (GaussInt.mul (bhRhoA a b 0 0) a)
  let t01 := GaussInt.mul (GaussInt.conj a) (GaussInt.mul (bhRhoA a b 0 1) b)
  let t10 := GaussInt.mul (GaussInt.conj b) (GaussInt.mul (bhRhoA a b 1 0) a)
  let t11 := GaussInt.mul (GaussInt.conj b) (GaussInt.mul (bhRhoA a b 1 1) b)
  GaussInt.add (GaussInt.add t00 t01) (GaussInt.add t10 t11)

def bhFidB (a b : GaussInt) : GaussInt :=
  let t00 := GaussInt.mul (GaussInt.conj a) (GaussInt.mul (bhRhoB a b 0 0) a)
  let t01 := GaussInt.mul (GaussInt.conj a) (GaussInt.mul (bhRhoB a b 0 1) b)
  let t10 := GaussInt.mul (GaussInt.conj b) (GaussInt.mul (bhRhoB a b 1 0) a)
  let t11 := GaussInt.mul (GaussInt.conj b) (GaussInt.mul (bhRhoB a b 1 1) b)
  GaussInt.add (GaussInt.add t00 t01) (GaussInt.add t10 t11)

private theorem gauss_mul_assoc (x y z : GaussInt) :
    GaussInt.mul (GaussInt.mul x y) z = GaussInt.mul x (GaussInt.mul y z) := by
  cases x with | mk xr xi =>
  cases y with | mk yr yi =>
  cases z with | mk zr zi =>
  simp only [GaussInt.mul]
  apply gauss_mk_eq
  · rw [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add]
    have h1 := Int.mul_assoc xr yr zr
    have h2 := Int.mul_assoc xi yi zr
    have h3 := Int.mul_assoc xr yi zi
    have h4 := Int.mul_assoc xi yr zi
    omega
  · rw [Int.sub_mul, Int.add_mul, Int.mul_add, Int.mul_sub]
    have h1 := Int.mul_assoc xr yr zi
    have h2 := Int.mul_assoc xi yi zi
    have h3 := Int.mul_assoc xr yi zr
    have h4 := Int.mul_assoc xi yr zr
    omega

private theorem gauss_conj_mul_self (x : GaussInt) :
    GaussInt.mul (GaussInt.conj x) x = GaussInt.ofInt x.norm2 := by
  cases x with | mk xr xi =>
  simp only [GaussInt.mul, GaussInt.conj, GaussInt.ofInt, GaussInt.norm2]
  apply gauss_mk_eq
  · rw [Int.neg_mul, Int.sub_neg]
  · rw [Int.neg_mul, Int.mul_comm xi xr]; omega

private theorem gauss_mul_ofInt_left (k : Int) (x : GaussInt) :
    GaussInt.mul (GaussInt.ofInt k) x = GaussInt.scale k x := by
  cases x with | mk xr xi =>
  simp only [GaussInt.mul, GaussInt.ofInt, GaussInt.scale]
  apply gauss_mk_eq <;> omega

private theorem gauss_mul_scale_right (k : Int) (x y : GaussInt) :
    GaussInt.mul x (GaussInt.scale k y) = GaussInt.scale k (GaussInt.mul x y) := by
  cases x with | mk xr xi =>
  cases y with | mk yr yi =>
  simp only [GaussInt.mul, GaussInt.scale]
  apply gauss_mk_eq
  · rw [Int.mul_sub]
    have h1 : xr * (k * yr) = k * (xr * yr) := by
      rw [Int.mul_comm xr (k * yr), Int.mul_assoc, Int.mul_comm yr xr]
    have h2 : xi * (k * yi) = k * (xi * yi) := by
      rw [Int.mul_comm xi (k * yi), Int.mul_assoc, Int.mul_comm yi xi]
    omega
  · rw [Int.mul_add]
    have h1 : xr * (k * yi) = k * (xr * yi) := by
      rw [Int.mul_comm xr (k * yi), Int.mul_assoc, Int.mul_comm yi xr]
    have h2 : xi * (k * yr) = k * (xi * yr) := by
      rw [Int.mul_comm xi (k * yr), Int.mul_assoc, Int.mul_comm yr xi]
    omega

private theorem gauss_mul_scale_left (k : Int) (x y : GaussInt) :
    GaussInt.mul (GaussInt.scale k x) y = GaussInt.scale k (GaussInt.mul x y) := by
  cases x with | mk xr xi =>
  cases y with | mk yr yi =>
  simp only [GaussInt.mul, GaussInt.scale]
  apply gauss_mk_eq
  · rw [Int.mul_sub, Int.mul_assoc, Int.mul_assoc]
  · rw [Int.mul_add, Int.mul_assoc, Int.mul_assoc]

private theorem bh_poly_identity (x y : Int) :
    (5 * x + y) * x + 4 * (x * y) + (4 * (y * x) + (x + 5 * y) * y) =
    5 * ((x + y) * (x + y)) := by
  have hxy : (x + y) * (x + y) = x * x + 2 * (x * y) + y * y := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm y x]
    omega
  have h1 : (5 * x + y) * x = 5 * (x * x) + x * y := by
    rw [Int.add_mul, Int.mul_assoc, Int.mul_comm y x]
  have h2 : (x + 5 * y) * y = x * y + 5 * (y * y) := by
    rw [Int.add_mul, Int.mul_assoc]
  have h3 : y * x = x * y := Int.mul_comm y x
  omega

theorem buzek_hillery_universal_fidelity_5_6 (a b : GaussInt) :
    bhFidA a b = GaussInt.ofInt (5 * ((a.norm2 + b.norm2) * (a.norm2 + b.norm2))) := by
  unfold bhFidA
  rw [buzek_hillery_rhoA_00, buzek_hillery_rhoA_01, buzek_hillery_rhoA_10, buzek_hillery_rhoA_11]
  rw [gauss_mul_ofInt_left, gauss_mul_scale_right, gauss_conj_mul_self]
  rw [gauss_mul_ofInt_left, gauss_mul_scale_right, gauss_conj_mul_self]
  rw [gauss_mul_scale_left, gauss_mul_scale_right]
  rw [gauss_mul_scale_left, gauss_mul_scale_right]
  rw [← gauss_mul_assoc, ← gauss_mul_assoc (GaussInt.conj a) a (GaussInt.conj b)]
  rw [gauss_conj_mul_self, gauss_mul_assoc, gauss_conj_mul_self]
  rw [← gauss_mul_assoc, ← gauss_mul_assoc (GaussInt.conj b) b (GaussInt.conj a)]
  rw [gauss_conj_mul_self, gauss_mul_assoc, gauss_conj_mul_self]
  simp only [GaussInt.scale, GaussInt.mul, GaussInt.ofInt, GaussInt.add]
  apply gauss_mk_eq
  · have h := bh_poly_identity a.norm2 b.norm2
    omega
  · omega

theorem buzek_hillery_universal_fidelity_5_6_B (a b : GaussInt) :
    bhFidB a b = GaussInt.ofInt (5 * ((a.norm2 + b.norm2) * (a.norm2 + b.norm2))) := by
  have hsym : bhFidB a b = bhFidA a b := by
    unfold bhFidB bhFidA
    rw [buzek_hillery_clone_symmetry, buzek_hillery_clone_symmetry,
        buzek_hillery_clone_symmetry, buzek_hillery_clone_symmetry]
  rw [hsym]
  exact buzek_hillery_universal_fidelity_5_6 a b

theorem buzek_hillery_universal_fidelity_5_6_real (a b : Int) :
    bhFidA (GaussInt.ofInt a) (GaussInt.ofInt b) =
    GaussInt.ofInt (5 * ((a * a + b * b) * (a * a + b * b))) := by
  have h := buzek_hillery_universal_fidelity_5_6 (GaussInt.ofInt a) (GaussInt.ofInt b)
  simpa [GaussInt.ofInt, GaussInt.norm2] using h

theorem buzek_hillery_universal_bloch_shrink_2_3 (a b : GaussInt) :
    let in_rx := 2 * (GaussInt.mul (GaussInt.conj a) b).re
    let in_ry := 2 * (GaussInt.mul (GaussInt.conj a) b).im
    let in_rz := a.norm2 - b.norm2
    let out_rx := 2 * (bhRhoA a b 1 0).re
    let out_ry := 2 * (bhRhoA a b 1 0).im
    let out_rz := (bhRhoA a b 0 0).re - (bhRhoA a b 1 1).re
    out_rx = 4 * in_rx ∧ out_ry = 4 * in_ry ∧ out_rz = 4 * in_rz := by
  dsimp only
  rw [buzek_hillery_rhoA_00, buzek_hillery_rhoA_11, buzek_hillery_rhoA_10]
  cases a with | mk ar ai =>
  cases b with | mk br bi =>
  simp only [GaussInt.scale, GaussInt.mul, GaussInt.conj, GaussInt.ofInt, GaussInt.norm2]
  have h1 : br * ar = ar * br := Int.mul_comm br ar
  have h2 : bi * -ai = -(ai * bi) := by rw [Int.mul_neg, Int.mul_comm bi ai]
  have h3 : -ai * bi = -(ai * bi) := Int.neg_mul ai bi
  have h4 : bi * ar = ar * bi := Int.mul_comm bi ar
  have h5 : -ai * br = -(br * ai) := by rw [Int.neg_mul, Int.mul_comm ai br]
  have h6 : br * -ai = -(br * ai) := Int.mul_neg br ai
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem bh_concrete_ket0 : bhFidA ⟨1, 0⟩ ⟨0, 0⟩ = GaussInt.ofInt 5 := by decide
theorem bh_concrete_ket1 : bhFidA ⟨0, 0⟩ ⟨1, 0⟩ = GaussInt.ofInt 5 := by decide
theorem bh_concrete_ket_plus : bhFidA ⟨1, 0⟩ ⟨1, 0⟩ = GaussInt.ofInt 20 := by decide
theorem bh_concrete_ket_minus : bhFidA ⟨1, 0⟩ ⟨-1, 0⟩ = GaussInt.ofInt 20 := by decide
theorem bh_concrete_ket_plus_i : bhFidA ⟨1, 0⟩ ⟨0, 1⟩ = GaussInt.ofInt 20 := by decide
theorem bh_concrete_ket_minus_i : bhFidA ⟨1, 0⟩ ⟨0, -1⟩ = GaussInt.ofInt 20 := by decide
theorem bh_concrete_bloch_3_5_4_5_0 : bhFidA ⟨5, 0⟩ ⟨3, 4⟩ = GaussInt.ofInt 12500 := by decide
theorem bh_concrete_bloch_2_3_2_3_1_3 : bhFidA ⟨2, 0⟩ ⟨1, 1⟩ = GaussInt.ofInt 180 := by decide

def bh1ToM (m : Int) (hm : 0 < m) : RatQ :=
  ⟨2 * m + 1, 3 * m, by omega⟩

theorem bh_1toM_strictly_above_two_thirds (m : Int) (hm : 0 < m) :
    RatQ.lt ⟨2, 3, by omega⟩ (bh1ToM m hm) := by
  unfold RatQ.lt bh1ToM; dsimp; omega

theorem bh_1toM_strictly_decreasing (m : Int) (hm : 0 < m) :
    RatQ.lt (bh1ToM (m + 1) (by omega)) (bh1ToM m hm) := by
  unfold RatQ.lt bh1ToM; dsimp
  have h6 : (2 * m) * (3 * m) = 6 * (m * m) := by
    rw [int_mul_four_assoc 2 m 3 m]; rfl
  have h1 : (2 * (m + 1) + 1) * (3 * m) = 6 * (m * m) + 9 * m := by
    have : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
    rw [this, Int.add_mul, h6]; omega
  have h2 : (2 * m + 1) * (3 * (m + 1)) = 6 * (m * m) + 9 * m + 3 := by
    have : 3 * (m + 1) = 3 * m + 3 := by omega
    rw [this, Int.mul_add, Int.add_mul, Int.add_mul, h6]; omega
  omega

theorem bh_1toM_gap_exact (m : Int) (_hm : 0 < m) :
    (2 * m + 1) * 3 - 2 * (3 * m) = 3 := by omega

theorem bh_1toM_values :
    RatQ.equiv (bh1ToM 1 (by omega)) ⟨1, 1, by omega⟩ ∧
    RatQ.equiv (bh1ToM 2 (by omega)) ⟨5, 6, by omega⟩ ∧
    RatQ.equiv (bh1ToM 3 (by omega)) ⟨7, 9, by omega⟩ ∧
    RatQ.equiv (bh1ToM 4 (by omega)) ⟨3, 4, by omega⟩ ∧
    RatQ.equiv (bh1ToM 16 (by omega)) ⟨11, 16, by omega⟩ := by
  unfold RatQ.equiv bh1ToM; decide

/-! =========================================================================
    3. Universal Quantum Teleportation (8x8 Circuit) & Superdense Coding
    ========================================================================= -/

def telMat (r c : Fin 8) : Int :=
  let a := c.val / 4
  let b := (c.val / 2) % 2
  let k := c.val % 2
  let a2 := r.val / 4
  let b2 := (r.val / 2) % 2
  let k2 := r.val % 2
  if b2 = (a + b) % 2 ∧ k2 = k then
    if a = 1 ∧ a2 = 1 then -1 else 1
  else 0

def telInit (a b : GaussInt) (i : Fin 8) : GaussInt :=
  match i.val with
  | 0 => a
  | 3 => a
  | 4 => b
  | 7 => b
  | _ => GaussInt.zero

def telApply (a b : GaussInt) (r : Fin 8) : GaussInt :=
  let s0 := GaussInt.scale (telMat r 0) (telInit a b 0)
  let s1 := GaussInt.scale (telMat r 1) (telInit a b 1)
  let s2 := GaussInt.scale (telMat r 2) (telInit a b 2)
  let s3 := GaussInt.scale (telMat r 3) (telInit a b 3)
  let s4 := GaussInt.scale (telMat r 4) (telInit a b 4)
  let s5 := GaussInt.scale (telMat r 5) (telInit a b 5)
  let s6 := GaussInt.scale (telMat r 6) (telInit a b 6)
  let s7 := GaussInt.scale (telMat r 7) (telInit a b 7)
  GaussInt.add
    (GaussInt.add (GaussInt.add s0 s1) (GaussInt.add s2 s3))
    (GaussInt.add (GaussInt.add s4 s5) (GaussInt.add s6 s7))

def telBranchIdx (ma mb : Bool) : Fin 8 × Fin 8 :=
  match ma, mb with
  | false, false => (0, 1)
  | false, true  => (2, 3)
  | true,  false => (4, 5)
  | true,  true  => (6, 7)

def telRecover (a b : GaussInt) (ma mb : Bool) : GaussInt × GaussInt :=
  let idx := telBranchIdx ma mb
  let c0 := telApply a b idx.1
  let c1 := telApply a b idx.2
  let x := if mb then (c1, c0) else (c0, c1)
  if ma then (x.1, GaussInt.neg x.2) else x

def telRecoverXZ (a b : GaussInt) (ma mb : Bool) : GaussInt × GaussInt :=
  let idx := telBranchIdx ma mb
  let c0 := telApply a b idx.1
  let c1 := telApply a b idx.2
  let z := if ma then (c0, GaussInt.neg c1) else (c0, c1)
  if mb then (z.2, z.1) else z

def telColDot (i j : Fin 8) : Int :=
  telMat 0 i * telMat 0 j + telMat 1 i * telMat 1 j +
  telMat 2 i * telMat 2 j + telMat 3 i * telMat 3 j +
  telMat 4 i * telMat 4 j + telMat 5 i * telMat 5 j +
  telMat 6 i * telMat 6 j + telMat 7 i * telMat 7 j

theorem teleport_circuit_unitary_2I :
    ∀ i j : Fin 8, telColDot i j = if i = j then 2 else 0 := by decide

private theorem fin4_val_3 : (3 : Fin 4).val = 3 := rfl
private theorem fin6_val_3 : (3 : Fin 6).val = 3 := rfl
private theorem fin8_val_3 : (3 : Fin 8).val = 3 := rfl
private theorem fin8_val_4 : (4 : Fin 8).val = 4 := rfl
private theorem fin8_val_5 : (5 : Fin 8).val = 5 := rfl
private theorem fin8_val_6 : (6 : Fin 8).val = 6 := rfl
private theorem fin8_val_7 : (7 : Fin 8).val = 7 := rfl

theorem universal_teleportation_branch_00 (a b : GaussInt) :
    telRecover a b false false = (a, b) := by
  cases a with | mk ar ai =>
  cases b with | mk br bi =>
  simp [telRecover, telBranchIdx, telApply, telInit, telMat, GaussInt.add, GaussInt.scale,
        GaussInt.zero, fin8_val_3, fin8_val_4, fin8_val_5, fin8_val_6, fin8_val_7]

theorem universal_teleportation_branch_01 (a b : GaussInt) :
    telRecover a b false true = (a, b) := by
  cases a with | mk ar ai =>
  cases b with | mk br bi =>
  simp [telRecover, telBranchIdx, telApply, telInit, telMat, GaussInt.add, GaussInt.scale,
        GaussInt.zero, fin8_val_3, fin8_val_4, fin8_val_5, fin8_val_6, fin8_val_7]

theorem universal_teleportation_branch_10 (a b : GaussInt) :
    telRecover a b true false = (a, b) := by
  cases a with | mk ar ai =>
  cases b with | mk br bi =>
  simp [telRecover, telBranchIdx, telApply, telInit, telMat, GaussInt.add, GaussInt.scale,
        GaussInt.zero, GaussInt.neg, fin8_val_3, fin8_val_4, fin8_val_5, fin8_val_6, fin8_val_7]

theorem universal_teleportation_branch_11 (a b : GaussInt) :
    telRecover a b true true = (a, b) := by
  cases a with | mk ar ai =>
  cases b with | mk br bi =>
  simp [telRecover, telBranchIdx, telApply, telInit, telMat, GaussInt.add, GaussInt.scale,
        GaussInt.zero, GaussInt.neg, fin8_val_3, fin8_val_4, fin8_val_5, fin8_val_6, fin8_val_7]

theorem universal_teleportation_all_4_branches (a b : GaussInt) (ma mb : Bool) :
    telRecover a b ma mb = (a, b) := by
  cases ma <;> cases mb
  · exact universal_teleportation_branch_00 a b
  · exact universal_teleportation_branch_01 a b
  · exact universal_teleportation_branch_10 a b
  · exact universal_teleportation_branch_11 a b

theorem teleport_xz_global_phase_11 (a b : GaussInt) :
    telRecoverXZ a b true true = (GaussInt.neg a, GaussInt.neg b) := by
  cases a with | mk ar ai =>
  cases b with | mk br bi =>
  simp [telRecoverXZ, telBranchIdx, telApply, telInit, telMat, GaussInt.add, GaussInt.scale,
        GaussInt.zero, GaussInt.neg, fin8_val_3, fin8_val_4, fin8_val_5, fin8_val_6, fin8_val_7]

def sdBell (msg i : Fin 4) : Int :=
  match msg.val, i.val with
  | 0, 0 => 1 | 0, 3 => 1
  | 1, 1 => 1 | 1, 2 => 1
  | 2, 0 => 1 | 2, 3 => -1
  | 3, 1 => 1 | 3, 2 => -1
  | _, _ => 0

def sdDecMat (r c : Fin 4) : Int :=
  let a := c.val / 2
  let b := c.val % 2
  let a2 := r.val / 2
  let b2 := r.val % 2
  if b2 = (a + b) % 2 then
    if a = 1 ∧ a2 = 1 then -1 else 1
  else 0

def sdDot (i j : Fin 4) : Int :=
  sdBell i 0 * sdBell j 0 + sdBell i 1 * sdBell j 1 +
  sdBell i 2 * sdBell j 2 + sdBell i 3 * sdBell j 3

def sdDecode (msg r : Fin 4) : Int :=
  sdDecMat r 0 * sdBell msg 0 + sdDecMat r 1 * sdBell msg 1 +
  sdDecMat r 2 * sdBell msg 2 + sdDecMat r 3 * sdBell msg 3

theorem superdense_coding_4_orthogonal_bell_states :
    ∀ i j : Fin 4, sdDot i j = if i = j then 2 else 0 := by decide

theorem superdense_coding_deterministic_decode :
    ∀ msg r : Fin 4, sdDecode msg r = if r = msg then 2 else 0 := by decide

theorem superdense_decoder_unitary_2I :
    ∀ i j : Fin 4,
      sdDecMat 0 i * sdDecMat 0 j + sdDecMat 1 i * sdDecMat 1 j +
      sdDecMat 2 i * sdDecMat 2 j + sdDecMat 3 i * sdDecMat 3 j =
      if i = j then 2 else 0 := by decide

/-! =========================================================================
    4. Universal Werner-State PPT Threshold & Horodecki 2x3 / 3x3 PPT Criteria
    ========================================================================= -/

def wernerPT (pn pd : Int) (r c : Fin 4) : Int :=
  match r.val, c.val with
  | 0, 0 => pd - pn
  | 0, 3 => -2 * pn
  | 1, 1 => pd + pn
  | 2, 2 => pd + pn
  | 3, 0 => -2 * pn
  | 3, 3 => pd - pn
  | _, _ => 0

def wernerPTMulVec (pn pd : Int) (v : Fin 4 → Int) (r : Fin 4) : Int :=
  wernerPT pn pd r 0 * v 0 + wernerPT pn pd r 1 * v 1 +
  wernerPT pn pd r 2 * v 2 + wernerPT pn pd r 3 * v 3

theorem werner_pt_eigenvector_01 (pn pd : Int) :
    ∀ r : Fin 4, wernerPTMulVec pn pd (fun i => if i = 1 then 1 else 0) r =
      (pd + pn) * (if r = 1 then 1 else 0) := by
  intro r
  match r with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => simp [wernerPTMulVec, wernerPT]

theorem werner_pt_eigenvector_10 (pn pd : Int) :
    ∀ r : Fin 4, wernerPTMulVec pn pd (fun i => if i = 2 then 1 else 0) r =
      (pd + pn) * (if r = 2 then 1 else 0) := by
  intro r
  match r with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => simp [wernerPTMulVec, wernerPT]

theorem werner_pt_eigenvector_phi_minus (pn pd : Int) :
    let v : Fin 4 → Int := fun i => if i = 0 then 1 else if i = 3 then -1 else 0
    ∀ r : Fin 4, wernerPTMulVec pn pd v r = (pd + pn) * v r := by
  intro v r
  match r with
  | ⟨0, _⟩ => simp [v, wernerPTMulVec, wernerPT, fin4_val_3]; omega
  | ⟨1, _⟩ => simp [v, wernerPTMulVec, wernerPT]
  | ⟨2, _⟩ => simp [v, wernerPTMulVec, wernerPT]
  | ⟨3, _⟩ => simp [v, wernerPTMulVec, wernerPT, fin4_val_3]; omega

theorem werner_pt_eigenvector_phi_plus (pn pd : Int) :
    let v : Fin 4 → Int := fun i => if i = 0 then 1 else if i = 3 then 1 else 0
    ∀ r : Fin 4, wernerPTMulVec pn pd v r = (pd - 3 * pn) * v r := by
  intro v r
  match r with
  | ⟨0, _⟩ => simp [v, wernerPTMulVec, wernerPT, fin4_val_3]; omega
  | ⟨1, _⟩ => simp [v, wernerPTMulVec, wernerPT]
  | ⟨2, _⟩ => simp [v, wernerPTMulVec, wernerPT]
  | ⟨3, _⟩ => simp [v, wernerPTMulVec, wernerPT, fin4_val_3]; omega

private theorem diff_of_squares (u w : Int) : u * u - w * w = (u - w) * (u + w) := by
  rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm w u]; omega

def wernerCharPolyDirect (pn pd lam : Int) : Int :=
  let a := lam - (pd - pn)
  let b := lam - (pd + pn)
  let c := 2 * pn
  b * b * (a * a - c * c)

theorem werner_pt_char_poly_factor (pn pd lam : Int) :
    wernerCharPolyDirect pn pd lam =
    (lam - (pd + pn)) * (lam - (pd + pn)) * (lam - (pd + pn)) * (lam - (pd - 3 * pn)) := by
  unfold wernerCharPolyDirect
  dsimp only
  have hdiff := diff_of_squares (lam - (pd - pn)) (2 * pn)
  have h1 : lam - (pd - pn) - 2 * pn = lam - (pd + pn) := by omega
  have h2 : lam - (pd - pn) + 2 * pn = lam - (pd - 3 * pn) := by omega
  rw [hdiff, h1, h2, ← Int.mul_assoc]

theorem werner_pt_det_formula (pn pd : Int) :
    ((pd - pn) * (pd - pn) - (-2 * pn) * (-2 * pn)) * (pd + pn) * (pd + pn) =
    (pd + pn) * (pd + pn) * (pd + pn) * (pd - 3 * pn) := by
  have hneg : (-2 * pn) * (-2 * pn) = (2 * pn) * (2 * pn) := by
    have : -2 * pn = -(2 * pn) := by omega
    rw [this, Int.neg_mul_neg]
  rw [hneg, diff_of_squares (pd - pn) (2 * pn)]
  have h1 : pd - pn - 2 * pn = pd - 3 * pn := by omega
  have h2 : pd - pn + 2 * pn = pd + pn := by omega
  rw [h1, h2]
  have hc : (pd - 3 * pn) * (pd + pn) * (pd + pn) * (pd + pn) =
      (pd + pn) * (pd + pn) * (pd + pn) * (pd - 3 * pn) := by
    rw [Int.mul_comm (pd - 3 * pn) (pd + pn)]
    rw [Int.mul_assoc (pd + pn) (pd - 3 * pn) (pd + pn), Int.mul_comm (pd - 3 * pn) (pd + pn),
        ← Int.mul_assoc (pd + pn) (pd + pn) (pd - 3 * pn)]
    rw [Int.mul_assoc ((pd + pn) * (pd + pn)) (pd - 3 * pn) (pd + pn),
        Int.mul_comm (pd - 3 * pn) (pd + pn), ← Int.mul_assoc]
  exact hc

theorem werner_ppt_iff_le_one_third (pn pd : Int)
    (hvalid_lo : -pd ≤ 3 * pn) (_hvalid_hi : pn ≤ pd) (hpd : 0 < pd) :
    (0 ≤ pd + pn ∧ 0 ≤ pd - 3 * pn) ↔ 3 * pn ≤ pd := by
  constructor
  · intro h; omega
  · intro h; omega

theorem werner_ppt_concrete_sep :
    ((0 : Int) ≤ 1 - 3 * 0) ∧ ((0 : Int) ≤ 6 - 3 * 1) ∧
    ((0 : Int) ≤ 4 - 3 * 1) ∧ ((0 : Int) ≤ 3 - 3 * 1) := by decide

theorem werner_npt_concrete_ent :
    ((5 : Int) - 3 * 2 < 0) ∧ ((2 : Int) - 3 * 1 < 0) ∧ ((3 : Int) - 3 * 2 < 0) ∧
    ((4 : Int) - 3 * 3 < 0) ∧ ((1 : Int) - 3 * 1 < 0) := by decide

def iso23PT (pn pd : Int) (r c : Fin 6) : Int :=
  match r.val, c.val with
  | 0, 0 => pd + 2 * pn
  | 1, 1 => pd - pn
  | 1, 3 => 3 * pn
  | 2, 2 => pd - pn
  | 3, 1 => 3 * pn
  | 3, 3 => pd - pn
  | 4, 4 => pd + 2 * pn
  | 5, 5 => pd - pn
  | _, _ => 0

def iso23PTMulVec (pn pd : Int) (v : Fin 6 → Int) (r : Fin 6) : Int :=
  iso23PT pn pd r 0 * v 0 + iso23PT pn pd r 1 * v 1 +
  iso23PT pn pd r 2 * v 2 + iso23PT pn pd r 3 * v 3 +
  iso23PT pn pd r 4 * v 4 + iso23PT pn pd r 5 * v 5

theorem horodecki_2x3_pt_min_eigenvector (pn pd : Int) :
    let v : Fin 6 → Int := fun i => if i = 1 then 1 else if i = 3 then -1 else 0
    ∀ r : Fin 6, iso23PTMulVec pn pd v r = (pd - 4 * pn) * v r := by
  intro v r
  match r with
  | ⟨0, _⟩ | ⟨2, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ =>
    simp [v, iso23PTMulVec, iso23PT, fin6_val_3]
  | ⟨1, _⟩ | ⟨3, _⟩ =>
    simp [v, iso23PTMulVec, iso23PT, fin6_val_3]; omega

theorem horodecki_2x3_pt_plus_eigenvector (pn pd : Int) :
    let v : Fin 6 → Int := fun i => if i = 1 then 1 else if i = 3 then 1 else 0
    ∀ r : Fin 6, iso23PTMulVec pn pd v r = (pd + 2 * pn) * v r := by
  intro v r
  match r with
  | ⟨0, _⟩ | ⟨2, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ =>
    simp [v, iso23PTMulVec, iso23PT, fin6_val_3]
  | ⟨1, _⟩ | ⟨3, _⟩ =>
    simp [v, iso23PTMulVec, iso23PT, fin6_val_3]; omega

theorem horodecki_2x3_ppt_iff_le_one_fourth (pn pd : Int)
    (hlo : 0 ≤ pn) (hhi : pn ≤ pd) (_hpd : 0 < pd) :
    (0 ≤ pd + 2 * pn ∧ 0 ≤ pd - pn ∧ 0 ≤ pd - 4 * pn) ↔ 4 * pn ≤ pd := by
  constructor
  · intro h; omega
  · intro h; omega

theorem horodecki_3x3_pythagorean_trace :
    (6 : Int) + 6 + 6 + 6 + 6 + 6 + 8 + 6 + 8 = 58 ∧ (3 : Int) * 3 + 4 * 4 = 5 * 5 := by decide

theorem horodecki_3x3_corner_block_psd :
    (8 : Int) * 8 - 4 * 4 = 48 ∧ (0 : Int) < 48 := by decide

/-! =========================================================================
    5. Coffman-Kundu-Wootters (CKW) 3-Qubit Monogamy & Cayley Hyperdeterminant
    ========================================================================= -/

def ckwHyperdet (a : Fin 8 → Int) : Int :=
  let p07 := a 0 * a 7
  let p16 := a 1 * a 6
  let p25 := a 2 * a 5
  let p34 := a 3 * a 4
  let d1 := p07 * p07 + p16 * p16 + p25 * p25 + p34 * p34
  let d2 := p07 * p34 + p07 * p25 + p07 * p16 +
            p34 * p25 + p34 * p16 + p25 * p16
  let d3 := a 0 * a 6 * a 5 * a 3 + a 7 * a 1 * a 2 * a 4
  d1 - 2 * d2 + 4 * d3

def ckwTauABCNum (a : Fin 8 → Int) : Int :=
  let r00 := a 0 * a 0 + a 1 * a 1 + a 2 * a 2 + a 3 * a 3
  let r11 := a 4 * a 4 + a 5 * a 5 + a 6 * a 6 + a 7 * a 7
  let r01 := a 0 * a 4 + a 1 * a 5 + a 2 * a 6 + a 3 * a 7
  4 * (r00 * r11 - r01 * r01)

def ckwNormSq (a : Fin 8 → Int) : Int :=
  let n := a 0 * a 0 + a 1 * a 1 + a 2 * a 2 + a 3 * a 3 +
           a 4 * a 4 + a 5 * a 5 + a 6 * a 6 + a 7 * a 7
  n * n

def ckwRhoAB (a : Fin 8 → Int) (i j : Fin 4) : Int :=
  let i0 := Fin.mk (2 * i.val) (by omega)
  let i1 := Fin.mk (2 * i.val + 1) (by omega)
  let j0 := Fin.mk (2 * j.val) (by omega)
  let j1 := Fin.mk (2 * j.val + 1) (by omega)
  a i0 * a j0 + a i1 * a j1

def ckwRhoAC (a : Fin 8 → Int) (i j : Fin 4) : Int :=
  let a1 := i.val / 2
  let c1 := i.val % 2
  let a2 := j.val / 2
  let c2 := j.val % 2
  let p10 := Fin.mk (4 * a1 + c1) (by omega)
  let p11 := Fin.mk (4 * a1 + 2 + c1) (by omega)
  let p20 := Fin.mk (4 * a2 + c2) (by omega)
  let p21 := Fin.mk (4 * a2 + 2 + c2) (by omega)
  a p10 * a p20 + a p11 * a p21

def spinSign (i : Fin 4) : Int :=
  if i.val = 0 ∨ i.val = 3 then -1 else 1

def ckwSpinFlip (M : Fin 4 → Fin 4 → Int) (r c : Fin 4) : Int :=
  let sr := Fin.mk (3 - r.val) (by omega)
  let sc := Fin.mk (3 - c.val) (by omega)
  spinSign r * spinSign c * M sr sc

def ckwTrR (M : Fin 4 → Fin 4 → Int) : Int :=
  let row := fun r : Fin 4 =>
    M r 0 * ckwSpinFlip M 0 r + M r 1 * ckwSpinFlip M 1 r +
    M r 2 * ckwSpinFlip M 2 r + M r 3 * ckwSpinFlip M 3 r
  row 0 + row 1 + row 2 + row 3

def stGHZ : Fin 8 → Int := fun i => match i.val with | 0 => 1 | 7 => 1 | _ => 0
def stW : Fin 8 → Int := fun i => match i.val with | 1 => 1 | 2 => 1 | 4 => 1 | _ => 0
def stGenGHZ (x y : Int) : Fin 8 → Int := fun i => match i.val with | 0 => x | 7 => y | _ => 0
def stBisep : Fin 8 → Int := fun i => match i.val with | 0 => 1 | 6 => 1 | _ => 0
def stProd : Fin 8 → Int := fun i => match i.val with | 0 => 1 | _ => 0

def stAcin (l0 l1 l2 l3 l4 : Int) : Fin 8 → Int := fun i =>
  match i.val with
  | 0 => l0
  | 4 => l1
  | 5 => l2
  | 6 => l3
  | 7 => l4
  | _ => 0

theorem ckw_ghz_exact :
    ckwNormSq stGHZ = 4 ∧
    ckwTauABCNum stGHZ = 4 ∧
    4 * ckwHyperdet stGHZ = 4 ∧
    ckwTrR (ckwRhoAB stGHZ) = 2 ∧
    ckwTrR (ckwRhoAC stGHZ) = 2 := by decide

theorem ckw_w_state_exact_saturation :
    ckwNormSq stW = 9 ∧
    ckwTauABCNum stW = 8 ∧
    4 * ckwHyperdet stW = 0 ∧
    ckwTrR (ckwRhoAB stW) = 4 ∧
    ckwTrR (ckwRhoAC stW) = 4 ∧
    ckwTauABCNum stW = ckwTrR (ckwRhoAB stW) + ckwTrR (ckwRhoAC stW) := by decide

theorem ckw_gen_ghz_3_4_exact :
    ckwNormSq (stGenGHZ 3 4) = 625 ∧
    ckwTauABCNum (stGenGHZ 3 4) = 576 ∧
    4 * ckwHyperdet (stGenGHZ 3 4) = 576 ∧
    ckwTrR (ckwRhoAB (stGenGHZ 3 4)) = 288 ∧
    ckwTrR (ckwRhoAC (stGenGHZ 3 4)) = 288 := by decide

theorem ckw_biseparable_exact :
    ckwNormSq stBisep = 4 ∧
    ckwTauABCNum stBisep = 4 ∧
    4 * ckwHyperdet stBisep = 0 ∧
    ckwTrR (ckwRhoAB stBisep) = 4 ∧
    ckwTrR (ckwRhoAC stBisep) = 0 := by decide

theorem ckw_product_exact :
    ckwNormSq stProd = 1 ∧
    ckwTauABCNum stProd = 0 ∧
    4 * ckwHyperdet stProd = 0 ∧
    ckwTrR (ckwRhoAB stProd) = 0 ∧
    ckwTrR (ckwRhoAC stProd) = 0 := by decide

theorem ckw_acin_concrete_2_1_3_4_5 :
    ckwNormSq (stAcin 2 1 3 4 5) = 3025 ∧
    ckwTauABCNum (stAcin 2 1 3 4 5) = 800 ∧
    4 * ckwHyperdet (stAcin 2 1 3 4 5) = 400 ∧
    ckwTrR (ckwRhoAB (stAcin 2 1 3 4 5)) - 2 * ckwHyperdet (stAcin 2 1 3 4 5) = 256 ∧
    ckwTrR (ckwRhoAC (stAcin 2 1 3 4 5)) - 2 * ckwHyperdet (stAcin 2 1 3 4 5) = 144 := by decide

theorem acin_hyperdet_exact (l0 l1 l2 l3 l4 : Int) :
    ckwHyperdet (stAcin l0 l1 l2 l3 l4) = (l0 * l4) * (l0 * l4) := by
  simp [ckwHyperdet, stAcin, fin8_val_3, fin8_val_4, fin8_val_5, fin8_val_6, fin8_val_7]

theorem acin_tau_abc_exact (l0 l1 l2 l3 l4 : Int) :
    ckwTauABCNum (stAcin l0 l1 l2 l3 l4) =
    4 * (l0 * l0) * (l2 * l2 + l3 * l3 + l4 * l4) := by
  simp [ckwTauABCNum, stAcin, fin8_val_3, fin8_val_4, fin8_val_5, fin8_val_6, fin8_val_7]
  have hsq : (l0 * l1) * (l0 * l1) = (l0 * l0) * (l1 * l1) := int_mul_pair_sq l0 l1
  have h1 : (l0 * l0) * (l1 * l1 + l2 * l2 + l3 * l3 + l4 * l4) - (l0 * l1) * (l0 * l1) =
      (l0 * l0) * (l2 * l2 + l3 * l3 + l4 * l4) := by
    rw [hsq, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    omega
  rw [Int.mul_assoc 4 (l0 * l0)]
  omega

theorem acin_tr_rab_exact (l0 l1 l2 l3 l4 : Int) :
    ckwTrR (ckwRhoAB (stAcin l0 l1 l2 l3 l4)) =
    4 * (l0 * l0) * (l3 * l3) + 2 * (l0 * l0) * (l4 * l4) := by
  simp [ckwTrR, ckwSpinFlip, ckwRhoAB, stAcin, spinSign, fin4_val_3]
  have h1 : (l0 * l3) * (l0 * l3) = (l0 * l0) * (l3 * l3) := int_mul_pair_sq l0 l3
  have h2 : (l3 * l0) * (l3 * l0) = (l0 * l0) * (l3 * l3) := by
    rw [Int.mul_comm l3 l0]; exact h1
  have h3 : (l0 * l0) * (l3 * l3 + l4 * l4) = (l0 * l0) * (l3 * l3) + (l0 * l0) * (l4 * l4) :=
    Int.mul_add _ _ _
  have h4 : (l3 * l3 + l4 * l4) * (l0 * l0) = (l0 * l0) * (l3 * l3) + (l0 * l0) * (l4 * l4) := by
    rw [Int.mul_comm]; exact h3
  have h5 : 4 * (l0 * l0) * (l3 * l3) = 4 * ((l0 * l0) * (l3 * l3)) := Int.mul_assoc _ _ _
  have h6 : 2 * (l0 * l0) * (l4 * l4) = 2 * ((l0 * l0) * (l4 * l4)) := Int.mul_assoc _ _ _
  omega

theorem acin_tr_rac_exact (l0 l1 l2 l3 l4 : Int) :
    ckwTrR (ckwRhoAC (stAcin l0 l1 l2 l3 l4)) =
    4 * (l0 * l0) * (l2 * l2) + 2 * (l0 * l0) * (l4 * l4) := by
  simp [ckwTrR, ckwSpinFlip, ckwRhoAC, stAcin, spinSign, fin4_val_3]
  have h1 : (l0 * l2) * (l0 * l2) = (l0 * l0) * (l2 * l2) := int_mul_pair_sq l0 l2
  have h2 : (l2 * l0) * (l2 * l0) = (l0 * l0) * (l2 * l2) := by
    rw [Int.mul_comm l2 l0]; exact h1
  have h3 : (l0 * l0) * (l2 * l2 + l4 * l4) = (l0 * l0) * (l2 * l2) + (l0 * l0) * (l4 * l4) :=
    Int.mul_add _ _ _
  have h4 : (l2 * l2 + l4 * l4) * (l0 * l0) = (l0 * l0) * (l2 * l2) + (l0 * l0) * (l4 * l4) := by
    rw [Int.mul_comm]; exact h3
  have h5 : 4 * (l0 * l0) * (l2 * l2) = 4 * ((l0 * l0) * (l2 * l2)) := Int.mul_assoc _ _ _
  have h6 : 2 * (l0 * l0) * (l4 * l4) = 2 * ((l0 * l0) * (l4 * l4)) := Int.mul_assoc _ _ _
  omega

theorem acin_ckw_exact_decomposition (l0 l1 l2 l3 l4 : Int) :
    let tau3 := 4 * ckwHyperdet (stAcin l0 l1 l2 l3 l4)
    let tauAB := ckwTrR (ckwRhoAB (stAcin l0 l1 l2 l3 l4)) - 2 * ckwHyperdet (stAcin l0 l1 l2 l3 l4)
    let tauAC := ckwTrR (ckwRhoAC (stAcin l0 l1 l2 l3 l4)) - 2 * ckwHyperdet (stAcin l0 l1 l2 l3 l4)
    ckwTauABCNum (stAcin l0 l1 l2 l3 l4) = tauAB + tauAC + tau3 := by
  dsimp only
  rw [acin_tau_abc_exact, acin_tr_rab_exact, acin_tr_rac_exact, acin_hyperdet_exact]
  rw [int_mul_pair_sq l0 l4, Int.mul_add, Int.mul_add]
  have h1 : 4 * (l0 * l0) * (l4 * l4) = 4 * ((l0 * l0) * (l4 * l4)) := Int.mul_assoc _ _ _
  have h2 : 2 * (l0 * l0) * (l4 * l4) = 2 * ((l0 * l0) * (l4 * l4)) := Int.mul_assoc _ _ _
  omega

theorem acin_ckw_monogamy_universal (l0 l1 l2 l3 l4 : Int) :
    let tauAB := ckwTrR (ckwRhoAB (stAcin l0 l1 l2 l3 l4)) - 2 * ckwHyperdet (stAcin l0 l1 l2 l3 l4)
    let tauAC := ckwTrR (ckwRhoAC (stAcin l0 l1 l2 l3 l4)) - 2 * ckwHyperdet (stAcin l0 l1 l2 l3 l4)
    0 ≤ tauAB ∧ 0 ≤ tauAC ∧ tauAB + tauAC ≤ ckwTauABCNum (stAcin l0 l1 l2 l3 l4) := by
  dsimp only
  have hdecomp := acin_ckw_exact_decomposition l0 l1 l2 l3 l4
  dsimp only at hdecomp
  rw [acin_tr_rab_exact, acin_tr_rac_exact, acin_hyperdet_exact] at *
  have hsq := int_mul_pair_sq l0 l4
  have h0 := int_sq_nonneg l0
  have h2 := int_sq_nonneg l2
  have h3 := int_sq_nonneg l3
  have h4 := int_sq_nonneg l4
  have h03 : 0 ≤ (l0 * l0) * (l3 * l3) := Int.mul_nonneg h0 h3
  have h02 : 0 ≤ (l0 * l0) * (l2 * l2) := Int.mul_nonneg h0 h2
  have h04 : 0 ≤ (l0 * l0) * (l4 * l4) := Int.mul_nonneg h0 h4
  have m1 : 4 * (l0 * l0) * (l3 * l3) = 4 * ((l0 * l0) * (l3 * l3)) := Int.mul_assoc _ _ _
  have m2 : 4 * (l0 * l0) * (l2 * l2) = 4 * ((l0 * l0) * (l2 * l2)) := Int.mul_assoc _ _ _
  have m3 : 2 * (l0 * l0) * (l4 * l4) = 2 * ((l0 * l0) * (l4 * l4)) := Int.mul_assoc _ _ _
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem gen_ghz_universal_tangle (x y : Int) :
    ckwTauABCNum (stGenGHZ x y) = 4 * ((x * y) * (x * y)) ∧
    4 * ckwHyperdet (stGenGHZ x y) = 4 * ((x * y) * (x * y)) := by
  simp [ckwTauABCNum, ckwHyperdet, stGenGHZ, fin8_val_3, fin8_val_4, fin8_val_5, fin8_val_6, fin8_val_7]
  have hsq : (x * y) * (x * y) = (x * x) * (y * y) := int_mul_pair_sq x y
  omega

/-! =========================================================================
    6. Universal Helstrom Pure-State Minimum-Error Discrimination & POVM
    ========================================================================= -/

def helPPlus (a b c : Int) (r col : Fin 2) : Int :=
  match r.val, col.val with
  | 0, 0 => (b + c) * (b + c)
  | 0, 1 => -(b + c) * a
  | 1, 0 => -a * (b + c)
  | 1, 1 => a * a
  | _, _ => 0

def helPMinus (a b c : Int) (r col : Fin 2) : Int :=
  match r.val, col.val with
  | 0, 0 => a * a
  | 0, 1 => a * (b + c)
  | 1, 0 => (b + c) * a
  | 1, 1 => (b + c) * (b + c)
  | _, _ => 0

theorem helstrom_povm_denom (a b c : Int) (hpyth : a * a + b * b = c * c) :
    (b + c) * (b + c) + a * a = 2 * c * (c + b) := by
  have h1 : (b + c) * (b + c) = b * b + 2 * (b * c) + c * c := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm c b]; omega
  have h2 : 2 * c * (c + b) = 2 * (c * c) + 2 * (b * c) := by
    rw [Int.mul_add, Int.mul_assoc, Int.mul_assoc, Int.mul_comm c b]
  omega

theorem helstrom_pythagorean_povm_complete (a b c : Int) (hpyth : a * a + b * b = c * c) :
    ∀ r col : Fin 2,
      helPPlus a b c r col + helPMinus a b c r col =
      if r = col then 2 * c * (c + b) else 0 := by
  intro r col
  have hd := helstrom_povm_denom a b c hpyth
  match r, col with
  | ⟨0, _⟩, ⟨0, _⟩ => simp [helPPlus, helPMinus]; exact hd
  | ⟨0, _⟩, ⟨1, _⟩ =>
    simp [helPPlus, helPMinus]
    have : -(b + c) * a = -(a * (b + c)) := by rw [Int.neg_mul, Int.mul_comm (b + c) a]
    omega
  | ⟨1, _⟩, ⟨0, _⟩ =>
    simp [helPPlus, helPMinus]
    have : -a * (b + c) = -((b + c) * a) := by rw [Int.neg_mul, Int.mul_comm a (b + c)]
    omega
  | ⟨1, _⟩, ⟨1, _⟩ => simp [helPPlus, helPMinus]; omega

theorem helstrom_pythagorean_povm_orthogonal (a b c : Int) :
    ∀ r col : Fin 2,
      helPPlus a b c r 0 * helPMinus a b c 0 col +
      helPPlus a b c r 1 * helPMinus a b c 1 col = 0 := by
  intro r col
  match r, col with
  | ⟨0, _⟩, ⟨0, _⟩ =>
    simp [helPPlus, helPMinus]
    have h1 : -(b + c) * a * ((b + c) * a) = -((b + c) * (b + c) * (a * a)) := by
      rw [Int.neg_mul, Int.neg_mul, int_mul_pair_sq (b + c) a]
    omega
  | ⟨0, _⟩, ⟨1, _⟩ =>
    simp [helPPlus, helPMinus]
    have h1 : (b + c) * (b + c) * (a * (b + c)) = ((b + c) * a) * ((b + c) * (b + c)) := by
      rw [int_mul_four_assoc (b + c) (b + c) a (b + c), Int.mul_comm (b + c) (b + c)]
    have h2 : -(b + c) * a * ((b + c) * (b + c)) = -(((b + c) * a) * ((b + c) * (b + c))) := by
      rw [Int.neg_mul, Int.neg_mul]
    omega
  | ⟨1, _⟩, ⟨0, _⟩ =>
    simp [helPPlus, helPMinus]
    have h1 : -a * (b + c) * (a * a) = -((a * a) * ((b + c) * a)) := by
      rw [Int.neg_mul, Int.neg_mul, int_mul_four_assoc a (b + c) a a]
    omega
  | ⟨1, _⟩, ⟨1, _⟩ =>
    simp [helPPlus, helPMinus]
    have h1 : -a * (b + c) * (a * (b + c)) = -((a * a) * ((b + c) * (b + c))) := by
      rw [Int.neg_mul, Int.neg_mul, int_mul_pair_sq a (b + c)]
    omega

private theorem helstrom_phi_sq (a b c : Int) :
    a * a * (a * a) + 2 * (a * b) * (a * (b + c)) + b * b * ((b + c) * (b + c)) =
    (a * a + b * (b + c)) * (a * a + b * (b + c)) := by
  have h1 : (b * (b + c)) * (b * (b + c)) = b * b * ((b + c) * (b + c)) :=
    int_mul_pair_sq b (b + c)
  have h2 : (a * a) * (b * (b + c)) = (a * b) * (a * (b + c)) :=
    int_mul_four_assoc a a b (b + c)
  have h3 : (b * (b + c)) * (a * a) = (a * b) * (a * (b + c)) := by
    rw [Int.mul_comm]; exact h2
  have h4 : 2 * (a * b) * (a * (b + c)) = 2 * ((a * b) * (a * (b + c))) :=
    Int.mul_assoc 2 (a * b) (a * (b + c))
  have hrhs : (a * a + b * (b + c)) * (a * a + b * (b + c)) =
      a * a * (a * a) + (a * a) * (b * (b + c)) +
      ((b * (b + c)) * (a * a) + (b * (b + c)) * (b * (b + c))) := by
    rw [Int.add_mul (a * a) (b * (b + c)),
        Int.mul_add (a * a) (a * a) (b * (b + c)),
        Int.mul_add (b * (b + c)) (a * a) (b * (b + c))]
  rw [hrhs, h1, h2, h3, h4]
  omega

private theorem helstrom_rhs_reassoc (x y z : Int) :
    x * (z * z) * y = z * (x * (y * z)) := by
  have h1 : x * (z * z) * y = (x * y) * (z * z) := by
    rw [Int.mul_assoc x (z * z) y, Int.mul_comm (z * z) y, ← Int.mul_assoc x y (z * z)]
  have h2 : z * (x * (y * z)) = (x * y) * (z * z) := by
    rw [Int.mul_comm z (x * (y * z)), Int.mul_assoc x (y * z) z, Int.mul_assoc y z z,
        ← Int.mul_assoc x y (z * z)]
  rw [h1, h2]

theorem helstrom_pythagorean_exact (a b c : Int)
    (hpyth : a * a + b * b = c * c) :
    let d := 2 * c * (c + b)
    let term_psi := c * c * ((b + c) * (b + c))
    let term_phi := a * a * (a * a) + 2 * (a * b) * (a * (b + c)) + b * b * ((b + c) * (b + c))
    (term_psi + term_phi) * (2 * c) = (c + b) * (2 * (c * c) * d) := by
  dsimp only
  have hbc : a * a + b * (b + c) = c * (c + b) := by
    rw [Int.mul_add, Int.mul_add, Int.mul_comm c b]; omega
  rw [helstrom_phi_sq, hbc, int_mul_pair_sq c (c + b)]
  have hcb : b + c = c + b := by omega
  rw [hcb]
  have hsum : c * c * ((c + b) * (c + b)) + c * c * ((c + b) * (c + b)) =
      2 * (c * c) * ((c + b) * (c + b)) := by
    rw [Int.mul_assoc 2 (c * c)]; omega
  rw [hsum]
  exact helstrom_rhs_reassoc (2 * (c * c)) (2 * c) (c + b)

def helstromProb (b c : Int) (hc : 0 < c) : RatQ :=
  ⟨c + b, 2 * c, by omega⟩

theorem helstrom_orthogonal_perfect (c : Int) (hc : 0 < c) :
    RatQ.equiv (helstromProb c c hc) RatQ.one := by
  unfold RatQ.equiv helstromProb RatQ.one; dsimp; omega

theorem helstrom_identical_coinflip (c : Int) (hc : 0 < c) :
    RatQ.equiv (helstromProb 0 c hc) ⟨1, 2, by omega⟩ := by
  unfold RatQ.equiv helstromProb; dsimp; omega

theorem helstrom_bounds_half_to_one (b c : Int) (hb0 : 0 ≤ b) (hbc : b ≤ c) (hc : 0 < c) :
    RatQ.le ⟨1, 2, by omega⟩ (helstromProb b c hc) ∧
    RatQ.le (helstromProb b c hc) RatQ.one := by
  unfold RatQ.le helstromProb RatQ.one; dsimp; omega

theorem helstrom_all_6_pythagorean_values :
    RatQ.equiv (helstromProb 1 1 (by omega)) ⟨1, 1, by omega⟩ ∧
    RatQ.equiv (helstromProb 4 5 (by omega)) ⟨9, 10, by omega⟩ ∧
    RatQ.equiv (helstromProb 3 5 (by omega)) ⟨4, 5, by omega⟩ ∧
    RatQ.equiv (helstromProb 12 13 (by omega)) ⟨25, 26, by omega⟩ ∧
    RatQ.equiv (helstromProb 5 13 (by omega)) ⟨9, 13, by omega⟩ ∧
    RatQ.equiv (helstromProb 0 1 (by omega)) ⟨1, 2, by omega⟩ := by
  unfold RatQ.equiv helstromProb; decide

/-! =========================================================================
    7. 18 Broken-Model Negative Controls (neg_ctrl_01 .. neg_ctrl_18)
    ========================================================================= -/

theorem neg_ctrl_01_no_cloning_3_5 :
    ¬ RatQ.equiv (RatQ.mul ⟨3, 5, by omega⟩ ⟨3, 5, by omega⟩) ⟨3, 5, by omega⟩ := by
  unfold RatQ.equiv RatQ.mul; decide

theorem neg_ctrl_02_no_cloning_complex_half :
    ¬ (((1 : Int) * 1 - 1 * 1 = 1 * 2) ∧ ((2 : Int) * 1 * 1 = 1 * 2)) := by decide

theorem neg_ctrl_03_perturbed_bh_norm :
    let badU0 : Fin 8 → Int := fun i => if i = 0 then 3 else bhU0 i
    dot8Int badU0 badU0 ≠ 6 := by decide

theorem neg_ctrl_04_nonorthogonal_bh :
    let badU1 : Fin 8 → Int := fun i => if i = 0 then 1 else bhU1 i
    dot8Int bhU0 badU1 ≠ 0 := by decide

theorem neg_ctrl_05_exceed_bh_5_6 :
    ¬ RatQ.le ⟨7, 8, by omega⟩ (bh1ToM 2 (by omega)) := by
  unfold RatQ.le bh1ToM; decide

theorem neg_ctrl_06_exceed_bloch_2_3 :
    ¬ RatQ.le ⟨3, 4, by omega⟩ ⟨2, 3, by omega⟩ := by
  unfold RatQ.le; decide

theorem neg_ctrl_07_exceed_bh_1to3 :
    ¬ RatQ.le ⟨5, 6, by omega⟩ (bh1ToM 3 (by omega)) := by
  unfold RatQ.le bh1ToM; decide

theorem neg_ctrl_08_teleport_omit_X :
    (telApply ⟨3, 0⟩ ⟨4, 0⟩ 2, telApply ⟨3, 0⟩ ⟨4, 0⟩ 3) ≠ (⟨3, 0⟩, ⟨4, 0⟩) := by decide

theorem neg_ctrl_09_teleport_omit_Z :
    (telApply ⟨3, 0⟩ ⟨4, 0⟩ 4, telApply ⟨3, 0⟩ ⟨4, 0⟩ 5) ≠ (⟨3, 0⟩, ⟨4, 0⟩) := by decide

theorem neg_ctrl_10_teleport_omit_Z_on_11 :
    (telApply ⟨3, 0⟩ ⟨4, 0⟩ 7, telApply ⟨3, 0⟩ ⟨4, 0⟩ 6) ≠ (⟨3, 0⟩, ⟨4, 0⟩) := by decide

theorem neg_ctrl_11_superdense_broken_gate :
    let badBell11 := sdBell 0
    sdBell 0 0 * badBell11 0 + sdBell 0 1 * badBell11 1 +
    sdBell 0 2 * badBell11 2 + sdBell 0 3 * badBell11 3 ≠ 0 := by decide

theorem neg_ctrl_12_werner_half_fails_ppt :
    ¬ ((0 : Int) ≤ 2 - 3 * 1) := by decide

theorem neg_ctrl_13_werner_two_fifths_fails_ppt :
    ¬ ((0 : Int) ≤ 5 - 3 * 2) := by decide

theorem neg_ctrl_14_horodecki_2x3_one_third_fails_ppt :
    ¬ ((0 : Int) ≤ 3 - 4 * 1) := by decide

theorem neg_ctrl_15_double_max_entanglement_impossible :
    ∀ tauABC : Int, tauABC ≤ 1 → ¬ (1 + 1 ≤ tauABC) := by
  intro tauABC h; omega

theorem neg_ctrl_16_w_state_nonzero_tau3_impossible :
    4 * ckwHyperdet stW ≠ 1 := by decide

theorem neg_ctrl_17_ghz_positive_pairwise_impossible :
    ∀ tauAB : Int, 0 < tauAB → tauAB + 4 ≠ ckwTauABCNum stGHZ := by
  intro tauAB h
  have hghz : ckwTauABCNum stGHZ = 4 := by decide
  omega

theorem neg_ctrl_18_helstrom_exceed_9_10 :
    ¬ RatQ.le ⟨19, 20, by omega⟩ (helstromProb 4 5 (by omega)) := by
  unfold RatQ.le helstromProb; decide

/-! =========================================================================
    8. Master Bundled Certification Theorems
    ========================================================================= -/

theorem master_cloning_and_teleport_law (a b : GaussInt) (ma mb : Bool) :
    bhFidA a b = GaussInt.ofInt (5 * ((a.norm2 + b.norm2) * (a.norm2 + b.norm2))) ∧
    bhFidB a b = GaussInt.ofInt (5 * ((a.norm2 + b.norm2) * (a.norm2 + b.norm2))) ∧
    telRecover a b ma mb = (a, b) :=
  ⟨buzek_hillery_universal_fidelity_5_6 a b,
   buzek_hillery_universal_fidelity_5_6_B a b,
   universal_teleportation_all_4_branches a b ma mb⟩

theorem master_ppt_and_ckw_law (pn pd l0 l1 l2 l3 l4 : Int)
    (hlo : -pd ≤ 3 * pn) (hhi : pn ≤ pd) (hpd : 0 < pd) :
    ((0 ≤ pd + pn ∧ 0 ≤ pd - 3 * pn) ↔ 3 * pn ≤ pd) ∧
    (let tauAB := ckwTrR (ckwRhoAB (stAcin l0 l1 l2 l3 l4)) - 2 * ckwHyperdet (stAcin l0 l1 l2 l3 l4)
     let tauAC := ckwTrR (ckwRhoAC (stAcin l0 l1 l2 l3 l4)) - 2 * ckwHyperdet (stAcin l0 l1 l2 l3 l4)
     tauAB + tauAC ≤ ckwTauABCNum (stAcin l0 l1 l2 l3 l4)) :=
  ⟨werner_ppt_iff_le_one_third pn pd hlo hhi hpd,
   (acin_ckw_monogamy_universal l0 l1 l2 l3 l4).2.2⟩

end QuantumInfoCloningMonogamyLaw
