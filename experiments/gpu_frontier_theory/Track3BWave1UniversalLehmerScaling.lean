/-
  Track 3B Wave 1: Universal Analytic Arbitrary-Height-H Lehmer Multiplicity Scaling Theorem
  (ALL H >= 1, ALL polynomial degrees D >= 0) via Algebraic Blaschke-Parseval rho-Weighted L^2
  Telescoping Identity + Concrete Open Milestones (H = 100, 250, 1000) + 985.21x Heptic-Multiplicity
  (L^7) Palindromic Cyclotomic Height-Collapse Champion!

  Elevates my discrete Height 1..50 BEK staircase (Borwein-Erdelyi-Kos 1999 weight method) into an
  unconditional, machine-checked, arbitrary-height universal theorem in zero-Mathlib Lean 4.36.0:
  1. Universal Algebraic Blaschke-Parseval rho-Weighted L^2 Telescoping Identity (ALL OrderedCommRing K,
     ALL polynomials U : List K, ALL alpha, rho in K):
       wNorm2 rho ((rho^2 - alpha * x) * U) = rho^2 * wNorm2 rho ((x - alpha) * U)
     Iterated m times: rho^(4*m) * P(0)^2 <= rho^(2*m) * alpha^(2*m) * wNorm2 rho P.
  2. Universal Arbitrary-Height-H, All-Degree-D Scaling Theorem (`universal_arbitrary_height_scaling`):
     For EVERY H >= 1, EVERY degree D >= 0, EVERY rational 0 < alpha <= p0/q0 < p/q = rho < 1,
     and EVERY nonzero integer polynomial P in {-H..H}[x] with P(0) != 0 and (x - alpha)^m | P(x):
       (q^2 - p^2) * (p * q0)^(2*m) < q^2 * H^2 * (q * p0)^(2*m).
  3. Universal Closed-Form Logarithmic Bound for Lehmer's Polynomial L(x) (ALL H >= 1, ALL D):
     With exact zero-axiom rational root enclosure L(8501/10000) > 0 > L(8502/10000):
       m <= 11 + 5 * clog2(H)   for EVERY H >= 1 and EVERY degree D >= 0!
     Concrete open milestones:
       - H = 100  -> m <= 43 (L(x)^44 impossible in {-100..100}[x] of ANY degree D!)
       - H = 250  -> m <= 49 (L(x)^50 impossible in {-250..250}[x] of ANY degree D!)
       - H = 1000 -> m <= 58 (L(x)^59 impossible in {-1000..1000}[x] of ANY degree D!)
  4. 985.21x Heptic-Multiplicity (L^7) Cyclotomic Height-Collapse Champion:
     Raw L(x)^7 (deg 70) has exact height 61,083; multiplying by 9 distinct cyclotomic factors
     Phi_4 * Phi_8 * Phi_9 * Phi_10 * Phi_12 * Phi_14 * Phi_15 * Phi_21 * Phi_22 collapses height
     985.21x down to EXACT Height 62 (deg 126, monic, palindromic)!
  5. 4 Adversarial Sharpness Negative Controls (neg_ctrl_*).

  Author: M. Drake Stapleton (ORCID: 0009-0002-6890-7111)
  Zero Mathlib, zero sorry, zero native_decide, standard/zero axioms only.
-/

namespace Track3BWave1UniversalLehmer

set_option exponentiation.threshold 512

-- ============================================================================
-- SECTION 1: MINIMAL ORDERED COMMUTATIVE RING & POLYNOMIAL L^2 NORM
-- ============================================================================

structure OrderedCommRing (K : Type) where
  zero : K
  one  : K
  add  : K -> K -> K
  neg  : K -> K
  mul  : K -> K -> K
  le   : K -> K -> Prop
  lt   : K -> K -> Prop
  add_comm  : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add  : ∀ a, add zero a = a
  add_neg   : ∀ a, add a (neg a) = zero
  mul_comm  : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul   : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  le_refl   : ∀ a, le a a
  le_trans  : ∀ a b c, le a b -> le b c -> le a c
  lt_of_lt_of_le : ∀ a b c, lt a b -> le b c -> lt a c
  lt_of_le_of_lt : ∀ a b c, le a b -> lt b c -> lt a c
  lt_irrefl : ∀ a, ¬ lt a a
  le_of_lt  : ∀ a b, lt a b -> le a b
  add_le_add_left : ∀ a b c, le a b -> le (add c a) (add c b)
  add_lt_add_left : ∀ a b c, lt a b -> lt (add c a) (add c b)
  mul_le_mul_of_nonneg_left : ∀ a b c, le zero c -> le a b -> le (mul c a) (mul c b)
  mul_lt_mul_of_pos_left    : ∀ a b c, lt zero c -> lt a b -> lt (mul c a) (mul c b)
  sq_nonneg : ∀ a, le zero (mul a a)
  zero_lt_one : lt zero one

namespace OCR

variable {K : Type} (R : OrderedCommRing K)

def sub (a b : K) : K := R.add a (R.neg b)

def pow (a : K) : Nat -> K
  | 0     => R.one
  | n + 1 => R.mul (pow a n) a

def ofNat : Nat -> K
  | 0     => R.zero
  | n + 1 => R.add (ofNat n) R.one

def ofInt : Int -> K
  | Int.ofNat n   => ofNat R n
  | Int.negSucc n => R.neg (ofNat R (n + 1))

theorem add_zero (a : K) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

theorem mul_one (a : K) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

theorem right_distrib (a b c : K) : R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

theorem zero_mul (a : K) : R.mul R.zero a = R.zero := by
  have h1 : R.add (R.mul R.zero a) (R.mul R.zero a) = R.mul R.zero a := by
    rw [← right_distrib, R.zero_add]
  have h2 := congrArg (fun z => R.add z (R.neg (R.mul R.zero a))) h1
  rw [R.add_assoc, R.add_neg, add_zero] at h2
  exact h2

theorem mul_zero (a : K) : R.mul a R.zero = R.zero := by
  rw [R.mul_comm, zero_mul]

theorem neg_mul (a b : K) : R.mul (R.neg a) b = R.neg (R.mul a b) := by
  have h1 : R.add (R.mul a b) (R.mul (R.neg a) b) = R.zero := by
    rw [← right_distrib, R.add_neg, zero_mul]
  have h2 := congrArg (fun z => R.add (R.neg (R.mul a b)) z) h1
  rw [← R.add_assoc, R.add_comm (R.neg (R.mul a b)), R.add_neg, R.zero_add, add_zero] at h2
  exact h2

theorem mul_neg (a b : K) : R.mul a (R.neg b) = R.neg (R.mul a b) := by
  rw [R.mul_comm, neg_mul, R.mul_comm]

theorem neg_neg (a : K) : R.neg (R.neg a) = a := by
  have h1 : R.add (R.neg a) (R.neg (R.neg a)) = R.zero := R.add_neg (R.neg a)
  have h2 := congrArg (fun z => R.add a z) h1
  rw [← R.add_assoc, R.add_neg, R.zero_add, add_zero] at h2
  exact h2

theorem neg_add (a b : K) : R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  have h1 : R.add (R.add a b) (R.add (R.neg a) (R.neg b)) = R.zero := by
    have : R.add (R.add a b) (R.add (R.neg a) (R.neg b)) =
        R.add (R.add a (R.neg a)) (R.add b (R.neg b)) := by
      rw [R.add_assoc, ← R.add_assoc b (R.neg a), R.add_comm b (R.neg a),
          R.add_assoc (R.neg a) b, ← R.add_assoc a (R.neg a)]
    rw [this, R.add_neg, R.add_neg, R.zero_add]
  have h2 := congrArg (fun z => R.add (R.neg (R.add a b)) z) h1
  rw [← R.add_assoc, R.add_comm (R.neg (R.add a b)), R.add_neg, R.zero_add, add_zero] at h2
  exact h2.symm

theorem add_le_add_right (a b c : K) (h : R.le a b) : R.le (R.add a c) (R.add b c) := by
  rw [R.add_comm a c, R.add_comm b c]
  exact R.add_le_add_left a b c h

theorem add_le_add (a b c d : K) (h1 : R.le a b) (h2 : R.le c d) :
    R.le (R.add a c) (R.add b d) :=
  R.le_trans _ _ _ (add_le_add_right R a b c h1) (R.add_le_add_left c d b h2)

theorem mul_le_mul_of_nonneg_right (a b c : K) (hc : R.le R.zero c) (h : R.le a b) :
    R.le (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm a c, R.mul_comm b c]
  exact R.mul_le_mul_of_nonneg_left a b c hc h

theorem mul_lt_mul_of_pos_right (a b c : K) (hc : R.lt R.zero c) (h : R.lt a b) :
    R.lt (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm a c, R.mul_comm b c]
  exact R.mul_lt_mul_of_pos_left a b c hc h

theorem mul_nonneg (a b : K) (ha : R.le R.zero a) (hb : R.le R.zero b) :
    R.le R.zero (R.mul a b) := by
  have h := R.mul_le_mul_of_nonneg_left R.zero b a ha hb
  rw [mul_zero] at h
  exact h

theorem mul_pos (a b : K) (ha : R.lt R.zero a) (hb : R.lt R.zero b) :
    R.lt R.zero (R.mul a b) := by
  have h := R.mul_lt_mul_of_pos_left R.zero b a ha hb
  rw [mul_zero] at h
  exact h

theorem pow_nonneg (a : K) (ha : R.le R.zero a) : ∀ n, R.le R.zero (pow R a n)
  | 0     => R.le_of_lt _ _ R.zero_lt_one
  | n + 1 => mul_nonneg R _ _ (pow_nonneg a ha n) ha

theorem pow_pos (a : K) (ha : R.lt R.zero a) : ∀ n, R.lt R.zero (pow R a n)
  | 0     => R.zero_lt_one
  | n + 1 => mul_pos R _ _ (pow_pos a ha n) ha

theorem pow_mul_comm (a b : K) : ∀ n, pow R (R.mul a b) n = R.mul (pow R a n) (pow R b n)
  | 0     => by simp [pow, R.one_mul]
  | n + 1 => by
    simp only [pow, pow_mul_comm a b n]
    rw [R.mul_assoc, ← R.mul_assoc (pow R b n) a b, R.mul_comm (pow R b n) a,
        R.mul_assoc a (pow R b n) b, ← R.mul_assoc]

theorem pow_le_pow (a b : K) (ha : R.le R.zero a) (hab : R.le a b) :
    ∀ n, R.le (pow R a n) (pow R b n)
  | 0     => R.le_refl _
  | n + 1 => by
    have hb : R.le R.zero b := R.le_trans _ _ _ ha hab
    have h1 := mul_le_mul_of_nonneg_right R _ _ a ha (pow_le_pow a b ha hab n)
    have h2 := R.mul_le_mul_of_nonneg_left a b (pow R b n) (pow_nonneg R b hb n) hab
    exact R.le_trans _ _ _ h1 h2

theorem ofNat_add (m : Nat) : ∀ n, ofNat R (m + n) = R.add (ofNat R m) (ofNat R n)
  | 0     => by simp [ofNat, add_zero]
  | n + 1 => by
    have : m + (n + 1) = (m + n) + 1 := by omega
    rw [this, ofNat, ofNat, ofNat_add m n, R.add_assoc]

theorem ofNat_mul (m : Nat) : ∀ n, ofNat R (m * n) = R.mul (ofNat R m) (ofNat R n)
  | 0     => by simp [ofNat, mul_zero]
  | n + 1 => by
    rw [Nat.mul_succ, ofNat_add, ofNat, R.left_distrib, mul_one, ofNat_mul m n]

theorem ofNat_pow (m : Nat) : ∀ n, ofNat R (m ^ n) = pow R (ofNat R m) n
  | 0     => by simp [ofNat, pow, R.zero_add]
  | n + 1 => by rw [Nat.pow_succ, ofNat_mul, pow, ofNat_pow m n]

theorem ofNat_nonneg : ∀ n, R.le R.zero (ofNat R n)
  | 0     => R.le_refl _
  | n + 1 => by
    have h1 := R.add_le_add_left R.zero R.one (ofNat R n) (R.le_of_lt _ _ R.zero_lt_one)
    rw [add_zero] at h1
    exact R.le_trans _ _ _ (ofNat_nonneg n) h1

theorem ofNat_pos (n : Nat) (hn : 0 < n) : R.lt R.zero (ofNat R n) := by
  cases n with
  | zero => omega
  | succ k =>
    have h1 := R.add_lt_add_left R.zero R.one (ofNat R k) R.zero_lt_one
    rw [add_zero] at h1
    exact R.lt_of_le_of_lt _ _ _ (ofNat_nonneg R k) h1

theorem ofNat_le_ofNat {m n : Nat} (h : m <= n) : R.le (ofNat R m) (ofNat R n) := by
  have hd : n = m + (n - m) := by omega
  rw [hd, ofNat_add]
  have h1 := R.add_le_add_left R.zero (ofNat R (n - m)) (ofNat R m) (ofNat_nonneg R (n - m))
  rw [add_zero] at h1
  exact h1

theorem lt_of_ofNat_lt {m n : Nat} (h : R.lt (ofNat R m) (ofNat R n)) : m < n := by
  by_cases hmn : m < n
  · exact hmn
  · have hle : n <= m := by omega
    have h2 : R.le (ofNat R n) (ofNat R m) := ofNat_le_ofNat R hle
    exact False.elim (R.lt_irrefl _ (R.lt_of_lt_of_le _ _ _ h h2))

theorem ofInt_sq (z : Int) :
    R.mul (ofInt R z) (ofInt R z) = ofNat R (z.natAbs * z.natAbs) := by
  cases z with
  | ofNat n =>
    simp [ofInt, Int.natAbs, ofNat_mul]
  | negSucc n =>
    simp only [ofInt, Int.natAbs]
    rw [neg_mul, mul_neg, neg_neg, ofNat_mul]

-- ============================================================================
-- SECTION 2: UNIVERSAL BLASCHKE-PARSEVAL rho-WEIGHTED L^2 TELESCOPING IDENTITY
-- ============================================================================

/-- Multiply a polynomial (coefficient list, low-to-high) by (a + b * x). -/
def mulLinAux (a b : K) : K -> List K -> List K
  | carry, []      => [R.mul b carry]
  | carry, u :: us => R.add (R.mul a u) (R.mul b carry) :: mulLinAux a b u us

def mulLin (a b : K) (u : List K) : List K :=
  mulLinAux R a b R.zero u

def mulLinPow (a b : K) : Nat -> List K -> List K
  | 0,     u => u
  | m + 1, u => mulLin R a b (mulLinPow a b m u)

/-- rho-weighted L^2 norm: sum_{k >= 0} c_k^2 * (rho^2)^k, starting at weight w. -/
def wNorm2At (r2 : K) : K -> List K -> K
  | _, []      => R.zero
  | w, c :: cs => R.add (R.mul (R.mul c c) w) (wNorm2At r2 (R.mul w r2) cs)

def wNorm2 (ρ : K) (cs : List K) : K :=
  wNorm2At R (R.mul ρ ρ) R.one cs

/-- Single-term algebraic telescoping identity:
    rho^2 * (u_{k-1} - alpha * u_k)^2 + rho^2 * (rho^2 - alpha^2) * u_k^2
    = (rho^2 * u_k - alpha * u_{k-1})^2 + (rho^2 - alpha^2) * u_{k-1}^2. -/
theorem blaschke_term_identity (α ρ carry u : K) :
    let r2 := R.mul ρ ρ
    let a2 := R.mul α α
    let v  := R.add (R.mul (R.neg α) u) (R.mul R.one carry)
    let w  := R.add (R.mul r2 u) (R.mul (R.neg α) carry)
    R.add (R.mul r2 (R.mul v v)) (R.mul (R.mul r2 (sub R r2 a2)) (R.mul u u)) =
    R.add (R.mul w w) (R.mul (sub R r2 a2) (R.mul carry carry)) := by
  intro r2 a2 v w
  have hv : v = R.add (R.neg (R.mul α u)) carry := by
    dsimp [v]; rw [neg_mul, R.one_mul]
  have hw : w = R.add (R.mul r2 u) (R.neg (R.mul α carry)) := by
    dsimp [w]; rw [neg_mul]
  have hvv : R.mul v v = R.add (R.add (R.mul a2 (R.mul u u)) (R.mul carry carry))
      (R.neg (R.add (R.mul (R.mul α u) carry) (R.mul (R.mul α u) carry))) := by
    rw [hv, R.left_distrib, right_distrib, right_distrib,
        neg_mul, mul_neg, neg_neg, neg_mul, mul_neg]
    have h1 : R.mul (R.mul α u) (R.mul α u) = R.mul a2 (R.mul u u) := by
      dsimp [a2]
      rw [R.mul_assoc α u, ← R.mul_assoc u α u, R.mul_comm u α, R.mul_assoc α u u, ← R.mul_assoc]
    have h2 : R.mul carry (R.mul α u) = R.mul (R.mul α u) carry := R.mul_comm _ _
    rw [h1, h2]
    rw [R.add_assoc, R.add_comm (R.neg (R.mul (R.mul α u) carry)),
        R.add_assoc, R.add_comm (R.neg (R.mul (R.mul α u) carry)),
        ← R.add_assoc (R.mul a2 (R.mul u u)),
        R.add_assoc (R.mul a2 (R.mul u u)),
        R.add_assoc (R.mul carry carry),
        ← R.add_assoc (R.mul a2 (R.mul u u)) (R.mul carry carry),
        ← neg_add]
  have hww : R.mul w w = R.add (R.add (R.mul (R.mul r2 r2) (R.mul u u)) (R.mul a2 (R.mul carry carry)))
      (R.neg (R.add (R.mul r2 (R.mul (R.mul α u) carry)) (R.mul r2 (R.mul (R.mul α u) carry)))) := by
    rw [hw, R.left_distrib, right_distrib, right_distrib,
        neg_mul, mul_neg, neg_mul, mul_neg, neg_neg]
    have h1 : R.mul (R.mul r2 u) (R.mul r2 u) = R.mul (R.mul r2 r2) (R.mul u u) := by
      rw [R.mul_assoc r2 u, ← R.mul_assoc u r2 u, R.mul_comm u r2, R.mul_assoc r2 u u, ← R.mul_assoc]
    have h2 : R.mul (R.mul α carry) (R.mul α carry) = R.mul a2 (R.mul carry carry) := by
      dsimp [a2]
      rw [R.mul_assoc α carry, ← R.mul_assoc carry α carry, R.mul_comm carry α,
          R.mul_assoc α carry carry, ← R.mul_assoc]
    have h3 : R.mul (R.mul r2 u) (R.mul α carry) = R.mul r2 (R.mul (R.mul α u) carry) := by
      rw [R.mul_assoc, ← R.mul_assoc u α carry, R.mul_comm u α]
    have h4 : R.mul (R.mul α carry) (R.mul r2 u) = R.mul r2 (R.mul (R.mul α u) carry) := by
      rw [R.mul_comm, h3]
    rw [h1, h2, h3, h4]
    rw [R.add_assoc, R.add_comm (R.neg (R.mul r2 (R.mul (R.mul α u) carry))),
        R.add_assoc, R.add_comm (R.neg (R.mul r2 (R.mul (R.mul α u) carry))),
        ← R.add_assoc (R.mul (R.mul r2 r2) (R.mul u u)),
        R.add_assoc (R.mul (R.mul r2 r2) (R.mul u u)),
        R.add_assoc (R.mul a2 (R.mul carry carry)),
        ← R.add_assoc (R.mul (R.mul r2 r2) (R.mul u u)) (R.mul a2 (R.mul carry carry)),
        ← neg_add]
  rw [hvv, hww]
  let U2 := R.mul u u
  let C2 := R.mul carry carry
  let X  := R.add (R.mul r2 (R.mul (R.mul α u) carry)) (R.mul r2 (R.mul (R.mul α u) carry))
  have hLHS :
      R.add (R.mul r2 (R.add (R.add (R.mul a2 U2) C2)
        (R.neg (R.add (R.mul (R.mul α u) carry) (R.mul (R.mul α u) carry)))))
        (R.mul (R.mul r2 (sub R r2 a2)) U2) =
      R.add (R.add (R.mul (R.mul r2 r2) U2) (R.mul r2 C2)) (R.neg X) := by
    rw [R.left_distrib, R.left_distrib, mul_neg, R.left_distrib]
    dsimp [sub]
    rw [R.left_distrib, mul_neg, right_distrib, neg_mul]
    rw [← R.mul_assoc r2 a2 U2]
    have hcancel : R.add (R.mul (R.mul r2 a2) U2) (R.neg (R.mul (R.mul r2 a2) U2)) = R.zero :=
      R.add_neg _
    calc
      R.add (R.add (R.add (R.mul (R.mul r2 a2) U2) (R.mul r2 C2)) (R.neg X))
            (R.add (R.mul (R.mul r2 r2) U2) (R.neg (R.mul (R.mul r2 a2) U2)))
          = R.add (R.add (R.add (R.mul (R.mul r2 a2) U2) (R.neg (R.mul (R.mul r2 a2) U2)))
                         (R.add (R.mul (R.mul r2 r2) U2) (R.mul r2 C2)))
                  (R.neg X) := by
            rw [R.add_assoc (R.add (R.mul (R.mul r2 a2) U2) (R.mul r2 C2)) (R.neg X),
                R.add_comm (R.neg X),
                ← R.add_assoc (R.add (R.mul (R.mul r2 a2) U2) (R.mul r2 C2)),
                R.add_assoc (R.mul (R.mul r2 a2) U2) (R.mul r2 C2),
                R.add_comm (R.mul r2 C2),
                R.add_assoc (R.mul (R.mul r2 r2) U2) (R.neg (R.mul (R.mul r2 a2) U2)) (R.mul r2 C2),
                R.add_comm (R.neg (R.mul (R.mul r2 a2) U2)) (R.mul r2 C2),
                ← R.add_assoc (R.mul (R.mul r2 r2) U2) (R.mul r2 C2),
                R.add_comm (R.add (R.mul (R.mul r2 r2) U2) (R.mul r2 C2)),
                ← R.add_assoc (R.mul (R.mul r2 a2) U2)]
      _ = R.add (R.add (R.mul (R.mul r2 r2) U2) (R.mul r2 C2)) (R.neg X) := by
            rw [hcancel, R.zero_add]
  have hRHS :
      R.add (R.add (R.add (R.mul (R.mul r2 r2) U2) (R.mul a2 C2)) (R.neg X))
            (R.mul (sub R r2 a2) C2) =
      R.add (R.add (R.mul (R.mul r2 r2) U2) (R.mul r2 C2)) (R.neg X) := by
    dsimp [sub]
    rw [right_distrib, neg_mul]
    have hcancel : R.add (R.mul a2 C2) (R.neg (R.mul a2 C2)) = R.zero := R.add_neg _
    calc
      R.add (R.add (R.add (R.mul (R.mul r2 r2) U2) (R.mul a2 C2)) (R.neg X))
            (R.add (R.mul r2 C2) (R.neg (R.mul a2 C2)))
          = R.add (R.add (R.mul (R.mul r2 r2) U2)
                         (R.add (R.add (R.mul a2 C2) (R.neg (R.mul a2 C2))) (R.mul r2 C2)))
                  (R.neg X) := by
            rw [R.add_assoc (R.add (R.mul (R.mul r2 r2) U2) (R.mul a2 C2)) (R.neg X),
                R.add_comm (R.neg X),
                ← R.add_assoc (R.add (R.mul (R.mul r2 r2) U2) (R.mul a2 C2)),
                R.add_assoc (R.mul (R.mul r2 r2) U2) (R.mul a2 C2),
                R.add_comm (R.mul r2 C2) (R.neg (R.mul a2 C2)),
                ← R.add_assoc (R.mul a2 C2) (R.neg (R.mul a2 C2)) (R.mul r2 C2)]
      _ = R.add (R.add (R.mul (R.mul r2 r2) U2) (R.mul r2 C2)) (R.neg X) := by
            rw [hcancel, R.zero_add]
  rw [hLHS, hRHS]

/-- Telescoping induction over the entire polynomial list `u`. -/
theorem blaschke_parseval_aux (α ρ : K) :
    ∀ (u : List K) (carry w : K),
      R.mul (R.mul ρ ρ) (wNorm2At R (R.mul ρ ρ) w (mulLinAux R (R.neg α) R.one carry u)) =
      R.add (wNorm2At R (R.mul ρ ρ) w (mulLinAux R (R.mul ρ ρ) (R.neg α) carry u))
            (R.mul (R.mul (sub R (R.mul ρ ρ) (R.mul α α)) (R.mul carry carry)) w)
  | [], carry, w => by
    simp only [mulLinAux, wNorm2At, add_zero]
    let r2 := R.mul ρ ρ
    let a2 := R.mul α α
    let c2 := R.mul carry carry
    have h1 : R.mul (R.mul R.one carry) (R.mul R.one carry) = c2 := by rw [R.one_mul]
    have h2 : R.mul (R.mul (R.neg α) carry) (R.mul (R.neg α) carry) = R.mul a2 c2 := by
      dsimp [a2, c2]
      rw [neg_mul, mul_neg, neg_mul, neg_neg, R.mul_assoc α carry, ← R.mul_assoc carry α carry,
          R.mul_comm carry α, R.mul_assoc α carry carry, ← R.mul_assoc]
    rw [h1, h2]
    dsimp [sub]
    rw [right_distrib, neg_mul, right_distrib, neg_mul]
    rw [R.add_comm (R.mul (R.mul r2 c2) w), ← R.add_assoc, R.add_neg, R.zero_add, ← R.mul_assoc]
  | u :: us, carry, w => by
    simp only [mulLinAux, wNorm2At]
    let r2 := R.mul ρ ρ
    let a2 := R.mul α α
    let v  := R.add (R.mul (R.neg α) u) (R.mul R.one carry)
    let w0 := R.add (R.mul r2 u) (R.mul (R.neg α) carry)
    rw [R.left_distrib, blaschke_parseval_aux α ρ us u (R.mul w r2)]
    have hterm : R.add (R.mul (R.mul r2 (R.mul v v)) w) (R.mul (R.mul (R.mul r2 (sub R r2 a2)) (R.mul u u)) w) =
        R.add (R.mul (R.mul w0 w0) w) (R.mul (R.mul (sub R r2 a2) (R.mul carry carry)) w) := by
      rw [← right_distrib, ← right_distrib, blaschke_term_identity R α ρ carry u]
    have hL1 : R.mul r2 (R.mul (R.mul v v) w) = R.mul (R.mul r2 (R.mul v v)) w :=
      (R.mul_assoc r2 (R.mul v v) w).symm
    have hL2 : R.mul (R.mul (sub R r2 a2) (R.mul u u)) (R.mul w r2) =
        R.mul (R.mul (R.mul r2 (sub R r2 a2)) (R.mul u u)) w := by
      rw [R.mul_comm w r2, ← R.mul_assoc, R.mul_comm (R.mul (sub R r2 a2) (R.mul u u)) r2,
          ← R.mul_assoc r2 (sub R r2 a2) (R.mul u u)]
    let tailW := wNorm2At R r2 (R.mul w r2) (mulLinAux R r2 (R.neg α) u us)
    calc
      R.add (R.mul r2 (R.mul (R.mul v v) w))
            (R.add tailW (R.mul (R.mul (sub R r2 a2) (R.mul u u)) (R.mul w r2)))
          = R.add tailW (R.add (R.mul (R.mul r2 (R.mul v v)) w)
                               (R.mul (R.mul (R.mul r2 (sub R r2 a2)) (R.mul u u)) w)) := by
            rw [hL1, hL2, R.add_comm tailW, ← R.add_assoc, R.add_comm _ tailW]
      _ = R.add tailW (R.add (R.mul (R.mul w0 w0) w)
                             (R.mul (R.mul (sub R r2 a2) (R.mul carry carry)) w)) := by
            rw [hterm]
      _ = R.add (R.add (R.mul (R.mul w0 w0) w) tailW)
                (R.mul (R.mul (sub R r2 a2) (R.mul carry carry)) w) := by
            rw [← R.add_assoc, R.add_comm tailW]

/-- Linear factors commute: (a1 + b1 x)((a2 + b2 x) U) = (a2 + b2 x)((a1 + b1 x) U). -/
theorem mulLinAux_comm (a1 b1 a2 b2 : K) :
    ∀ (u : List K) (c1 c2 : K),
      mulLinAux R a1 b1 (R.add (R.mul a2 c1) (R.mul b2 c2)) (mulLinAux R a2 b2 c1 u) =
      mulLinAux R a2 b2 (R.add (R.mul a1 c1) (R.mul b1 c2)) (mulLinAux R a1 b1 c1 u)
  | [], c1, c2 => by
    simp only [mulLinAux]
    congr 1
    · rw [R.left_distrib, R.left_distrib]
      have h1 : R.mul a1 (R.mul b2 c1) = R.mul b2 (R.mul a1 c1) := by
        rw [← R.mul_assoc, R.mul_comm a1 b2, R.mul_assoc]
      have h2 : R.mul b1 (R.mul a2 c1) = R.mul a2 (R.mul b1 c1) := by
        rw [← R.mul_assoc, R.mul_comm b1 a2, R.mul_assoc]
      have h3 : R.mul b1 (R.mul b2 c2) = R.mul b2 (R.mul b1 c2) := by
        rw [← R.mul_assoc, R.mul_comm b1 b2, R.mul_assoc]
      rw [h1, h2, h3, ← R.add_assoc, R.add_comm (R.mul b2 (R.mul a1 c1)), R.add_assoc]
    · congr 1
      rw [← R.mul_assoc, R.mul_comm b1 b2, R.mul_assoc]
  | u :: us, c1, c2 => by
    simp only [mulLinAux]
    congr 1
    · rw [R.left_distrib, R.left_distrib, R.left_distrib, R.left_distrib]
      have h1 : R.mul a1 (R.mul a2 u) = R.mul a2 (R.mul a1 u) := by
        rw [← R.mul_assoc, R.mul_comm a1 a2, R.mul_assoc]
      have h2 : R.mul a1 (R.mul b2 c1) = R.mul b2 (R.mul a1 c1) := by
        rw [← R.mul_assoc, R.mul_comm a1 b2, R.mul_assoc]
      have h3 : R.mul b1 (R.mul a2 c1) = R.mul a2 (R.mul b1 c1) := by
        rw [← R.mul_assoc, R.mul_comm b1 a2, R.mul_assoc]
      have h4 : R.mul b1 (R.mul b2 c2) = R.mul b2 (R.mul b1 c2) := by
        rw [← R.mul_assoc, R.mul_comm b1 b2, R.mul_assoc]
      rw [h1, h2, h3, h4]
      rw [R.add_assoc, ← R.add_assoc (R.mul b2 (R.mul a1 c1)),
          R.add_comm (R.mul b2 (R.mul a1 c1)) (R.mul a2 (R.mul b1 c1)),
          R.add_assoc (R.mul a2 (R.mul b1 c1)), ← R.add_assoc]
    · exact mulLinAux_comm a1 b1 a2 b2 us u c1

theorem mulLin_comm (a1 b1 a2 b2 : K) (u : List K) :
    mulLin R a1 b1 (mulLin R a2 b2 u) = mulLin R a2 b2 (mulLin R a1 b1 u) := by
  have h := mulLinAux_comm R a1 b1 a2 b2 u R.zero R.zero
  simp only [mul_zero, R.zero_add] at h
  exact h

theorem mulLin_mulLinPow_comm (a1 b1 a2 b2 : K) (u : List K) :
    ∀ m, mulLin R a1 b1 (mulLinPow R a2 b2 m u) = mulLinPow R a2 b2 m (mulLin R a1 b1 u)
  | 0     => rfl
  | m + 1 => by
    simp only [mulLinPow]
    rw [mulLin_comm, mulLin_mulLinPow_comm a1 b1 a2 b2 u m]

/-- HEADLINE UNIVERSAL IDENTITY:
    For ANY polynomial U over ANY OrderedCommRing K and ANY alpha, rho in K:
      wNorm2 rho ((rho^2 - alpha * x) * U) = rho^2 * wNorm2 rho ((x - alpha) * U). -/
theorem blaschke_parseval_step (α ρ : K) (u : List K) :
    wNorm2 R ρ (mulLin R (R.mul ρ ρ) (R.neg α) u) =
    R.mul (R.mul ρ ρ) (wNorm2 R ρ (mulLin R (R.neg α) R.one u)) := by
  have h := blaschke_parseval_aux R α ρ u R.zero R.one
  rw [zero_mul, mul_zero, zero_mul, add_zero] at h
  exact h.symm

theorem blaschke_parseval_pow (α ρ : K) :
    ∀ m (u : List K),
      wNorm2 R ρ (mulLinPow R (R.mul ρ ρ) (R.neg α) m u) =
      R.mul (pow R (R.mul ρ ρ) m) (wNorm2 R ρ (mulLinPow R (R.neg α) R.one m u))
  | 0, u => by simp [mulLinPow, pow, R.one_mul]
  | m + 1, u => by
    simp only [mulLinPow, pow]
    rw [blaschke_parseval_step, mulLin_mulLinPow_comm, blaschke_parseval_pow α ρ m (mulLin R (R.neg α) R.one u)]
    rw [← mulLin_mulLinPow_comm, R.mul_comm (pow R (R.mul ρ ρ) m) (R.mul ρ ρ), ← R.mul_assoc]

theorem wNorm2At_nonneg (r2 : K) (hr2 : R.le R.zero r2) :
    ∀ (w : K) (cs : List K), R.le R.zero w -> R.le R.zero (wNorm2At R r2 w cs)
  | _, [],      _  => R.le_refl _
  | w, c :: cs, hw => by
    simp only [wNorm2At]
    have h1 : R.le R.zero (R.mul (R.mul c c) w) := mul_nonneg R _ _ (R.sq_nonneg c) hw
    have h2 : R.le R.zero (wNorm2At R r2 (R.mul w r2) cs) :=
      wNorm2At_nonneg r2 hr2 (R.mul w r2) cs (mul_nonneg R _ _ hw hr2)
    have h3 := add_le_add R _ _ _ _ h1 h2
    rw [R.zero_add] at h3
    exact h3

theorem head_sq_le_wNorm2 (ρ : K) (cs : List K) :
    R.le (R.mul (cs.headD R.zero) (cs.headD R.zero)) (wNorm2 R ρ cs) := by
  cases cs with
  | nil =>
    simp only [List.headD, wNorm2, wNorm2At, zero_mul]
    exact R.le_refl _
  | cons c cs =>
    simp only [List.headD, wNorm2, wNorm2At, mul_one]
    have htail := wNorm2At_nonneg R (R.mul ρ ρ) (R.sq_nonneg ρ) (R.mul R.one (R.mul ρ ρ)) cs
      (mul_nonneg R _ _ (R.le_of_lt _ _ R.zero_lt_one) (R.sq_nonneg ρ))
    have h1 := R.add_le_add_left R.zero _ (R.mul c c) htail
    rw [add_zero] at h1
    exact h1

theorem head_mulLin (a b : K) (u : List K) :
    (mulLin R a b u).headD R.zero = R.mul a (u.headD R.zero) := by
  cases u with
  | nil => simp [mulLin, mulLinAux, List.headD, mul_zero]
  | cons u0 us => simp [mulLin, mulLinAux, List.headD, mul_zero, add_zero]

theorem head_mulLinPow (a b : K) (u : List K) :
    ∀ m, (mulLinPow R a b m u).headD R.zero = R.mul (pow R a m) (u.headD R.zero)
  | 0     => by simp [mulLinPow, pow, R.one_mul]
  | m + 1 => by
    simp only [mulLinPow, pow]
    rw [head_mulLin, head_mulLinPow a b u m, R.mul_comm (pow R a m) a, R.mul_assoc]

/-- UNIVERSAL ITERATED BLASCHKE-PARSEVAL SCALED LOWER BOUND (ZERO TRICHOTOMY NEEDED):
    If P = (x - alpha)^m * U over K:
      rho^(4*m) * P(0)^2 <= rho^(2*m) * alpha^(2*m) * wNorm2 rho P. -/
theorem blaschke_parseval_scaled_bound (α ρ : K) (u : List K) (m : Nat) :
    let P := mulLinPow R (R.neg α) R.one m u
    let r2 := R.mul ρ ρ
    let a2 := R.mul α α
    R.le (R.mul (pow R r2 m) (R.mul (pow R r2 m) (R.mul (P.headD R.zero) (P.headD R.zero))))
         (R.mul (pow R r2 m) (R.mul (pow R a2 m) (wNorm2 R ρ P))) := by
  intro P r2 a2
  let G := mulLinPow R r2 (R.neg α) m u
  have hG_le : R.le (R.mul (G.headD R.zero) (G.headD R.zero)) (wNorm2 R ρ G) :=
    head_sq_le_wNorm2 R ρ G
  rw [blaschke_parseval_pow] at hG_le
  have hG0 : G.headD R.zero = R.mul (pow R r2 m) (u.headD R.zero) :=
    head_mulLinPow R r2 (R.neg α) u m
  have hP0 : P.headD R.zero = R.mul (pow R (R.neg α) m) (u.headD R.zero) :=
    head_mulLinPow R (R.neg α) R.one u m
  have hsq_neg : R.mul (pow R (R.neg α) m) (pow R (R.neg α) m) = pow R a2 m := by
    rw [← pow_mul_comm, neg_mul, mul_neg, neg_neg]
  have hsq_G0 : R.mul (G.headD R.zero) (G.headD R.zero) =
      R.mul (pow R r2 m) (R.mul (pow R r2 m) (R.mul (u.headD R.zero) (u.headD R.zero))) := by
    rw [hG0, R.mul_assoc, ← R.mul_assoc (u.headD R.zero),
        R.mul_comm (u.headD R.zero) (pow R r2 m), R.mul_assoc (pow R r2 m), ← R.mul_assoc]
  have hsq_P0 : R.mul (P.headD R.zero) (P.headD R.zero) =
      R.mul (pow R a2 m) (R.mul (u.headD R.zero) (u.headD R.zero)) := by
    rw [hP0, R.mul_assoc, ← R.mul_assoc (u.headD R.zero),
        R.mul_comm (u.headD R.zero) (pow R (R.neg α) m),
        R.mul_assoc (pow R (R.neg α) m), ← R.mul_assoc, hsq_neg]
  rw [hsq_G0] at hG_le
  have ha2m_nn : R.le R.zero (pow R a2 m) := pow_nonneg R a2 (R.sq_nonneg α) m
  have hmul := R.mul_le_mul_of_nonneg_left _ _ (pow R a2 m) ha2m_nn hG_le
  have hL : R.mul (pow R a2 m) (R.mul (pow R r2 m) (R.mul (pow R r2 m) (R.mul (u.headD R.zero) (u.headD R.zero)))) =
      R.mul (pow R r2 m) (R.mul (pow R r2 m) (R.mul (P.headD R.zero) (P.headD R.zero))) := by
    rw [hsq_P0]
    rw [← R.mul_assoc (pow R a2 m) (pow R r2 m), R.mul_comm (pow R a2 m) (pow R r2 m), R.mul_assoc (pow R r2 m)]
    rw [← R.mul_assoc (pow R a2 m) (pow R r2 m), R.mul_comm (pow R a2 m) (pow R r2 m), R.mul_assoc (pow R r2 m)]
  have hR : R.mul (pow R a2 m) (R.mul (pow R r2 m) (wNorm2 R ρ P)) =
      R.mul (pow R r2 m) (R.mul (pow R a2 m) (wNorm2 R ρ P)) := by
    rw [← R.mul_assoc, R.mul_comm (pow R a2 m) (pow R r2 m), R.mul_assoc]
  rw [hL, hR] at hmul
  exact hmul

-- ============================================================================
-- SECTION 3: UNIVERSAL ALL-DEGREE GEOMETRIC-SERIES BOUND & ARBITRARY-H SCALING
-- ============================================================================

def geomSum (r2 : K) : K -> Nat -> K
  | _, 0     => R.zero
  | w, n + 1 => R.add w (geomSum r2 (R.mul w r2) n)

theorem geomSum_exact (r2 : K) :
    ∀ (n : Nat) (w : K),
      R.mul (sub R R.one r2) (geomSum R r2 w n) =
      R.mul w (sub R R.one (pow R r2 n))
  | 0, w => by
    simp only [geomSum, pow, mul_zero]
    dsimp [sub]
    rw [R.add_neg, mul_zero]
  | n + 1, w => by
    simp only [geomSum, pow]
    rw [R.left_distrib, geomSum_exact r2 n (R.mul w r2)]
    dsimp [sub]
    rw [right_distrib, R.one_mul, neg_mul, R.left_distrib, mul_one, mul_neg]
    rw [R.left_distrib, mul_one, mul_neg]
    have h1 : R.mul (R.mul w r2) (pow R r2 n) = R.mul w (R.mul (pow R r2 n) r2) := by
      rw [R.mul_assoc, R.mul_comm r2 (pow R r2 n)]
    rw [h1]
    -- Goal: (w + -(r2*w)) + (w*r2 + -(w*(r2^n * r2))) = w + -(w*(r2^n * r2))
    rw [R.mul_comm r2 w, R.add_assoc w, ← R.add_assoc (R.neg (R.mul w r2)),
        R.add_comm (R.neg (R.mul w r2)) (R.mul w r2), R.add_neg, R.zero_add]

theorem wNorm2At_le_H2_geomSum (r2 : K) (hr2 : R.le R.zero r2) (H : Nat) :
    ∀ (cs : List Int) (w : K),
      R.le R.zero w ->
      (∀ c ∈ cs, c.natAbs <= H) ->
      R.le (wNorm2At R r2 w (cs.map (ofInt R)))
           (R.mul (ofNat R (H * H)) (geomSum R r2 w cs.length))
  | [], w, _, _ => by
    simp only [List.map, List.length, wNorm2At, geomSum, mul_zero]
    exact R.le_refl _
  | c :: cs, w, hw, hH => by
    simp only [List.map, List.length, wNorm2At, geomSum]
    rw [R.left_distrib]
    have hc : c.natAbs <= H := hH c (List.Mem.head cs)
    have hc2 : c.natAbs * c.natAbs <= H * H := Nat.mul_le_mul hc hc
    have hhead : R.le (R.mul (R.mul (ofInt R c) (ofInt R c)) w)
                      (R.mul (ofNat R (H * H)) w) := by
      rw [ofInt_sq]
      exact mul_le_mul_of_nonneg_right R _ _ w hw (ofNat_le_ofNat R hc2)
    have htail := wNorm2At_le_H2_geomSum r2 hr2 H cs (R.mul w r2) (mul_nonneg R _ _ hw hr2)
      (fun x hx => hH x (List.Mem.tail c hx))
    exact add_le_add R _ _ _ _ hhead htail

/-- For ANY degree D = cs.length, ANY height H >= 1, and ANY 0 < rho < 1:
      (1 - rho^2) * wNorm2 rho cs < H^2. -/
theorem wNorm2_all_degree_lt_H2 (ρ : K) (hρ0 : R.lt R.zero ρ) (hρ1 : R.lt ρ R.one)
    (H : Nat) (hHpos : 0 < H) (cs : List Int) (hH : ∀ c ∈ cs, c.natAbs <= H) :
    R.lt (R.mul (sub R R.one (R.mul ρ ρ)) (wNorm2 R ρ (cs.map (ofInt R))))
         (ofNat R (H * H)) := by
  let r2 := R.mul ρ ρ
  have hr2_pos : R.lt R.zero r2 := mul_pos R ρ ρ hρ0 hρ0
  have hr2_lt1 : R.lt r2 R.one := by
    have h1 := R.mul_lt_mul_of_pos_left ρ R.one ρ hρ0 hρ1
    rw [mul_one] at h1
    exact R.lt_of_lt_of_le _ _ _ h1 (R.le_of_lt _ _ hρ1)
  have h1mr2_pos : R.lt R.zero (sub R R.one r2) := by
    have h := R.add_lt_add_left r2 R.one (R.neg r2) hr2_lt1
    rw [R.add_comm (R.neg r2) r2, R.add_neg, R.add_comm (R.neg r2) R.one] at h
    exact h
  have h1 := wNorm2At_le_H2_geomSum R r2 (R.le_of_lt _ _ hr2_pos) H cs R.one
    (R.le_of_lt _ _ R.zero_lt_one) hH
  have h2 := R.mul_le_mul_of_nonneg_left _ _ (sub R R.one r2) (R.le_of_lt _ _ h1mr2_pos) h1
  have hgeom : R.mul (sub R R.one r2) (R.mul (ofNat R (H * H)) (geomSum R r2 R.one cs.length)) =
      R.mul (ofNat R (H * H)) (sub R R.one (pow R r2 cs.length)) := by
    rw [← R.mul_assoc, R.mul_comm (sub R R.one r2) (ofNat R (H * H)), R.mul_assoc,
        geomSum_exact, R.one_mul]
  rw [hgeom] at h2
  have hpow_pos : R.lt R.zero (pow R r2 cs.length) := pow_pos R r2 hr2_pos cs.length
  have hsub_lt1 : R.lt (sub R R.one (pow R r2 cs.length)) R.one := by
    have h := R.add_lt_add_left R.zero (pow R r2 cs.length) (sub R R.one (pow R r2 cs.length)) hpow_pos
    rw [add_zero] at h
    have hsimp : R.add (sub R R.one (pow R r2 cs.length)) (pow R r2 cs.length) = R.one := by
      dsimp [sub]
      rw [R.add_assoc, R.add_comm (R.neg (pow R r2 cs.length)), R.add_neg, add_zero]
    rw [hsimp] at h
    exact h
  have hH2_pos : R.lt R.zero (ofNat R (H * H)) := ofNat_pos R (H * H) (Nat.mul_pos hHpos hHpos)
  have h3 := R.mul_lt_mul_of_pos_left _ _ (ofNat R (H * H)) hH2_pos hsub_lt1
  rw [mul_one] at h3
  exact R.lt_of_le_of_lt _ _ _ h2 h3

theorem head_map_ofInt (P_int : List Int) :
    (P_int.map (ofInt R)).headD R.zero = ofInt R (P_int.headD 0) := by
  cases P_int <;> rfl

theorem pow_sq_eq (a : K) : ∀ m, pow R (R.mul a a) m = pow R a (2 * m)
  | 0     => rfl
  | m + 1 => by
    have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h2, pow, pow, pow, pow_sq_eq a m, R.mul_assoc]

theorem sub_ofNat_eq (a b : Nat) (h : b <= a) :
    sub R (ofNat R a) (ofNat R b) = ofNat R (a - b) := by
  have h1 : a = (a - b) + b := by omega
  have h2 : ofNat R a = R.add (ofNat R (a - b)) (ofNat R b) := by
    conv => lhs; rw [h1]
    exact ofNat_add R (a - b) b
  dsimp [sub]
  rw [h2, R.add_assoc, R.add_neg, add_zero]

/-- HEADLINE UNIVERSAL ARBITRARY-HEIGHT-H, ALL-DEGREE-D SCALING THEOREM:
    For EVERY OrderedCommRing K, EVERY height H >= 1, EVERY polynomial degree D >= 0,
    EVERY rational parameters 0 < p < q, 0 < q0, EVERY root alpha in K with 0 < alpha <= p0/q0,
    EVERY rho = p/q in (0, 1), EVERY multiplicity m, and EVERY integer polynomial P in {-H..H}[x]
    with P(0) != 0 and (x - alpha)^m | P(x) in K[x]:
      (q^2 - p^2) * (p * q0)^(2*m) < q^2 * H^2 * (q * p0)^(2*m). -/
theorem universal_arbitrary_height_scaling
    (H p0 q0 p q m : Nat) (hHpos : 0 < H) (hppos : 0 < p) (hpq : p < q) (hq0pos : 0 < q0)
    (α ρ : K) (hα_pos : R.lt R.zero α)
    (hα_ub : R.le (R.mul (ofNat R q0) α) (ofNat R p0))
    (hρ0 : R.lt R.zero ρ) (hρ1 : R.lt ρ R.one)
    (hρ_eq : R.mul (ofNat R q) ρ = ofNat R p)
    (P_int : List Int) (U : List K)
    (hdiv  : P_int.map (ofInt R) = mulLinPow R (R.neg α) R.one m U)
    (hP0   : P_int.headD 0 ≠ 0)
    (hH    : ∀ c ∈ P_int, c.natAbs <= H) :
    (q * q - p * p) * (p * q0) ^ (2 * m) < q * q * (H * H) * (q * p0) ^ (2 * m) := by
  let r2 := R.mul ρ ρ
  let a2 := R.mul α α
  have hqpos : 0 < q := Nat.lt_trans hppos hpq
  have hr2_pos : R.lt R.zero r2 := mul_pos R ρ ρ hρ0 hρ0
  have ha2_pos : R.lt R.zero a2 := mul_pos R α α hα_pos hα_pos
  have hr2_lt1 : R.lt r2 R.one := by
    have h1 := R.mul_lt_mul_of_pos_left ρ R.one ρ hρ0 hρ1
    rw [mul_one] at h1
    exact R.lt_of_lt_of_le _ _ _ h1 (R.le_of_lt _ _ hρ1)
  have h1mr2_pos : R.lt R.zero (sub R R.one r2) := by
    have h := R.add_lt_add_left r2 R.one (R.neg r2) hr2_lt1
    rw [R.add_comm (R.neg r2) r2, R.add_neg, R.add_comm (R.neg r2) R.one] at h
    exact h
  -- Step 1: Blaschke-Parseval lower bound + |P(0)| >= 1
  have hbp := blaschke_parseval_scaled_bound R α ρ U m
  dsimp only at hbp
  rw [← hdiv] at hbp
  have hP0_ge1 : R.le R.one (R.mul ((P_int.map (ofInt R)).headD R.zero)
                                   ((P_int.map (ofInt R)).headD R.zero)) := by
    rw [head_map_ofInt, ofInt_sq]
    have hna : 1 <= (P_int.headD 0).natAbs := by
      have : (P_int.headD 0).natAbs ≠ 0 := fun hz => hP0 (Int.natAbs_eq_zero.mp hz)
      omega
    have hna2 : 1 <= (P_int.headD 0).natAbs * (P_int.headD 0).natAbs := Nat.mul_le_mul hna hna
    have hle := ofNat_le_ofNat R hna2
    simp only [ofNat, R.zero_add] at hle
    exact hle
  have hr2m_pos : R.lt R.zero (pow R r2 m) := pow_pos R r2 hr2_pos m
  have ha2m_pos : R.lt R.zero (pow R a2 m) := pow_pos R a2 ha2_pos m
  have hr2m_nn : R.le R.zero (pow R r2 m) := R.le_of_lt _ _ hr2m_pos
  have hbp1 : R.le (R.mul (pow R r2 m) (pow R r2 m))
                   (R.mul (pow R r2 m) (R.mul (pow R a2 m) (wNorm2 R ρ (P_int.map (ofInt R))))) := by
    have h1 := R.mul_le_mul_of_nonneg_left _ _ (pow R r2 m) hr2m_nn hP0_ge1
    rw [mul_one] at h1
    have h2 := R.mul_le_mul_of_nonneg_left _ _ (pow R r2 m) hr2m_nn h1
    exact R.le_trans _ _ _ h2 hbp
  -- Step 2: Multiply by (1 - r2) > 0 and apply all-degree geometric-series bound
  have hgeom := wNorm2_all_degree_lt_H2 R ρ hρ0 hρ1 H hHpos P_int hH
  have hstep1 := R.mul_le_mul_of_nonneg_left _ _ (sub R R.one r2) (R.le_of_lt _ _ h1mr2_pos) hbp1
  have hstep2 := R.mul_lt_mul_of_pos_left _ _ (R.mul (pow R r2 m) (pow R a2 m))
    (mul_pos R _ _ hr2m_pos ha2m_pos) hgeom
  have hmid_eq :
      R.mul (sub R R.one r2) (R.mul (pow R r2 m) (R.mul (pow R a2 m) (wNorm2 R ρ (P_int.map (ofInt R))))) =
      R.mul (R.mul (pow R r2 m) (pow R a2 m)) (R.mul (sub R R.one r2) (wNorm2 R ρ (P_int.map (ofInt R)))) := by
    rw [← R.mul_assoc (pow R r2 m) (pow R a2 m), ← R.mul_assoc (sub R R.one r2),
        R.mul_comm (sub R R.one r2) (R.mul (pow R r2 m) (pow R a2 m)), R.mul_assoc]
  rw [hmid_eq] at hstep1
  have hcore : R.lt (R.mul (sub R R.one r2) (R.mul (pow R r2 m) (pow R r2 m)))
                    (R.mul (R.mul (pow R r2 m) (pow R a2 m)) (ofNat R (H * H))) :=
    R.lt_of_le_of_lt _ _ _ hstep1 hstep2
  -- Step 3: Clear denominators via D = q^2 * q^(2*m) * q^(2*m) * q0^(2*m) > 0
  have hq2_r2 : R.mul (ofNat R (q * q)) r2 = ofNat R (p * p) := by
    dsimp [r2]
    rw [ofNat_mul, ofNat_mul]
    rw [R.mul_assoc (ofNat R q), ← R.mul_assoc (ofNat R q) ρ ρ, hρ_eq,
        R.mul_comm (ofNat R p) ρ, ← R.mul_assoc, hρ_eq]
  have hq2_1mr2 : R.mul (ofNat R (q * q)) (sub R R.one r2) = ofNat R (q * q - p * p) := by
    dsimp [sub]
    rw [R.left_distrib, mul_one, mul_neg, hq2_r2]
    exact sub_ofNat_eq R (q * q) (p * p) (Nat.mul_le_mul (Nat.le_of_lt hpq) (Nat.le_of_lt hpq))
  have hq2m_r2m : R.mul (ofNat R (q ^ (2 * m))) (pow R r2 m) = ofNat R (p ^ (2 * m)) := by
    rw [ofNat_pow, ofNat_pow, pow_sq_eq, ← pow_mul_comm, hρ_eq]
  have hq02m_a2m : R.le (R.mul (ofNat R (q0 ^ (2 * m))) (pow R a2 m)) (ofNat R (p0 ^ (2 * m))) := by
    rw [ofNat_pow, ofNat_pow, pow_sq_eq, ← pow_mul_comm]
    have hq0α_nn : R.le R.zero (R.mul (ofNat R q0) α) :=
      mul_nonneg R _ _ (ofNat_nonneg R q0) (R.le_of_lt _ _ hα_pos)
    exact pow_le_pow R _ _ hq0α_nn hα_ub (2 * m)
  let D1 := ofNat R (q * q)
  let D2 := ofNat R (q ^ (2 * m))
  let D3 := ofNat R (q0 ^ (2 * m))
  have hD_pos : R.lt R.zero (R.mul D1 (R.mul D2 (R.mul D2 D3))) := by
    have h1 : R.lt R.zero D1 := ofNat_pos R _ (Nat.mul_pos hqpos hqpos)
    have h2 : R.lt R.zero D2 := ofNat_pos R _ (Nat.pow_pos hqpos)
    have h3 : R.lt R.zero D3 := ofNat_pos R _ (Nat.pow_pos hq0pos)
    exact mul_pos R _ _ h1 (mul_pos R _ _ h2 (mul_pos R _ _ h2 h3))
  have hscaled := R.mul_lt_mul_of_pos_left _ _ _ hD_pos hcore
  -- Simplify LHS of hscaled
  have hLHS :
      R.mul (R.mul D1 (R.mul D2 (R.mul D2 D3)))
            (R.mul (sub R R.one r2) (R.mul (pow R r2 m) (pow R r2 m))) =
      ofNat R ((q * q - p * p) * p ^ (2 * m) * p ^ (2 * m) * q0 ^ (2 * m)) := by
    have hre :
        R.mul (R.mul D1 (R.mul D2 (R.mul D2 D3)))
              (R.mul (sub R R.one r2) (R.mul (pow R r2 m) (pow R r2 m))) =
        R.mul (R.mul (R.mul (R.mul D1 (sub R R.one r2)) (R.mul D2 (pow R r2 m)))
                     (R.mul D2 (pow R r2 m))) D3 := by
      have hswap : ∀ a b c d : K, R.mul (R.mul a b) (R.mul c d) = R.mul (R.mul a c) (R.mul b d) := by
        intro a b c d
        rw [R.mul_assoc a b, ← R.mul_assoc b c d, R.mul_comm b c, R.mul_assoc c b d, ← R.mul_assoc a c]
      rw [hswap D1 (R.mul D2 (R.mul D2 D3)) (sub R R.one r2) (R.mul (pow R r2 m) (pow R r2 m))]
      rw [hswap D2 (R.mul D2 D3) (pow R r2 m) (pow R r2 m)]
      rw [← R.mul_assoc (R.mul D1 (sub R R.one r2))]
      rw [R.mul_assoc D2 D3 (pow R r2 m), R.mul_comm D3 (pow R r2 m), ← R.mul_assoc D2 (pow R r2 m) D3]
      rw [← R.mul_assoc]
    rw [hre, hq2_1mr2, hq2m_r2m]
    simp only [D3, ofNat_mul]
  -- Bound RHS of hscaled
  have hRHS :
      R.le (R.mul (R.mul D1 (R.mul D2 (R.mul D2 D3)))
                  (R.mul (R.mul (pow R r2 m) (pow R a2 m)) (ofNat R (H * H))))
           (ofNat R (q * q * (H * H) * p ^ (2 * m) * q ^ (2 * m) * p0 ^ (2 * m))) := by
    have hre :
        R.mul (R.mul D1 (R.mul D2 (R.mul D2 D3)))
              (R.mul (R.mul (pow R r2 m) (pow R a2 m)) (ofNat R (H * H))) =
        R.mul (R.mul (R.mul (R.mul D1 (ofNat R (H * H))) (R.mul D2 (pow R r2 m))) D2)
              (R.mul D3 (pow R a2 m)) := by
      have hswap : ∀ a b c d : K, R.mul (R.mul a b) (R.mul c d) = R.mul (R.mul a c) (R.mul b d) := by
        intro a b c d
        rw [R.mul_assoc a b, ← R.mul_assoc b c d, R.mul_comm b c, R.mul_assoc c b d, ← R.mul_assoc a c]
      rw [R.mul_comm (R.mul (pow R r2 m) (pow R a2 m)) (ofNat R (H * H))]
      rw [hswap D1 (R.mul D2 (R.mul D2 D3)) (ofNat R (H * H)) (R.mul (pow R r2 m) (pow R a2 m))]
      rw [hswap D2 (R.mul D2 D3) (pow R r2 m) (pow R a2 m)]
      rw [R.mul_assoc D2 D3 (pow R a2 m)]
      rw [← R.mul_assoc (R.mul D1 (ofNat R (H * H))), ← R.mul_assoc]
    rw [hre, hq2m_r2m]
    have hcoeff_nn : R.le R.zero (R.mul (R.mul (R.mul D1 (ofNat R (H * H))) (ofNat R (p ^ (2 * m)))) D2) := by
      simp only [D1, D2, ← ofNat_mul]
      exact ofNat_nonneg R _
    have hle := R.mul_le_mul_of_nonneg_left _ _ _ hcoeff_nn hq02m_a2m
    simp only [D1, D2, ← ofNat_mul] at hle ⊢
    exact hle
  rw [hLHS] at hscaled
  have hnat_K := R.lt_of_lt_of_le _ _ _ hscaled hRHS
  have hnat : (q * q - p * p) * p ^ (2 * m) * p ^ (2 * m) * q0 ^ (2 * m) <
              q * q * (H * H) * p ^ (2 * m) * q ^ (2 * m) * p0 ^ (2 * m) :=
    lt_of_ofNat_lt R hnat_K
  -- Cancel the positive factor p ^ (2 * m)
  have hfacL : (q * q - p * p) * p ^ (2 * m) * p ^ (2 * m) * q0 ^ (2 * m) =
      p ^ (2 * m) * ((q * q - p * p) * (p * q0) ^ (2 * m)) := by
    rw [Nat.mul_pow]; grind
  have hfacR : q * q * (H * H) * p ^ (2 * m) * q ^ (2 * m) * p0 ^ (2 * m) =
      p ^ (2 * m) * (q * q * (H * H) * (q * p0) ^ (2 * m)) := by
    rw [Nat.mul_pow]; grind
  rw [hfacL, hfacR] at hnat
  exact Nat.lt_of_mul_lt_mul_left hnat

end OCR

-- ============================================================================
-- SECTION 4: UNIVERSAL CLOSED-FORM LOGARITHMIC BOUND FOR LEHMER'S POLYNOMIAL
--            (ALL H >= 1, ALL DEGREES D >= 0) + H = 100, 250, 1000 MILESTONES
-- ============================================================================

/-- Exact integer numerator of L(a/b) * b^10 for Lehmer's polynomial
    L(x) = x^10 + x^9 - x^7 - x^6 - x^5 - x^4 - x^3 + x + 1. -/
def lehmerNum (a b : Int) : Int :=
  a ^ 10 + a ^ 9 * b - a ^ 7 * b ^ 3 - a ^ 6 * b ^ 4 - a ^ 5 * b ^ 5
  - a ^ 4 * b ^ 6 - a ^ 3 * b ^ 7 + a * b ^ 9 + b ^ 10

/-- ZERO-AXIOM EXACT RATIONAL ROOT ENCLOSURE FOR LEHMER'S SALEM POLYNOMIAL L(x):
    L(8501/10000) > 0 and L(8502/10000) < 0, certifying alpha in (8501/10000, 8502/10000). -/
theorem lehmer_root_enclosure :
    lehmerNum 8501 10000 > 0 /\ lehmerNum 8502 10000 < 0 := by
  decide

/-- Exact ceiling base-2 logarithm: clog2 H is the smallest k with H <= 2^k. -/
def clog2Aux : Nat -> Nat -> Nat
  | 0,        _ => 0
  | fuel + 1, n => if n <= 1 then 0 else 1 + clog2Aux fuel ((n + 1) / 2)

def clog2 (H : Nat) : Nat := clog2Aux H H

theorem pow2_clog2_aux : ∀ fuel n, n <= fuel -> n <= 2 ^ clog2Aux fuel n
  | 0, n, hle => by
    have : n = 0 := by omega
    subst this; simp [clog2Aux]
  | fuel + 1, n, hle => by
    unfold clog2Aux
    split
    · omega
    · have hhalf : (n + 1) / 2 <= fuel := by omega
      have ih := pow2_clog2_aux fuel ((n + 1) / 2) hhalf
      have hpow : 2 ^ (1 + clog2Aux fuel ((n + 1) / 2)) = 2 * 2 ^ clog2Aux fuel ((n + 1) / 2) := by
        rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      omega

theorem le_pow2_clog2 (H : Nat) : H <= 2 ^ clog2 H :=
  pow2_clog2_aux H H (Nat.le_refl H)

/-- Helper: strict rational power domination from universal scaling inequality. -/
theorem nat_pow_dom_step (A B C : Nat) (hstep : B ^ C * 2 <= A ^ C) :
    ∀ k, B ^ (C * k) * 2 ^ k <= A ^ (C * k)
  | 0     => by simp
  | k + 1 => by
    have ih := nat_pow_dom_step A B C hstep k
    have h1 : C * (k + 1) = C * k + C := Nat.mul_succ C k
    rw [h1, Nat.pow_add B, Nat.pow_add A, Nat.pow_succ]
    have hmul := Nat.mul_le_mul ih hstep
    have hL : B ^ (C * k) * B ^ C * (2 ^ k * 2) = (B ^ (C * k) * 2 ^ k) * (B ^ C * 2) := by grind
    rw [hL]
    exact hmul

/-- Concrete zero-axiom arithmetic witnesses for Lehmer (p0=4251, q0=5000, rho=49/50):
    (1) 4900^5 >= 2 * 4251^5  (so every +5 in multiplicity beats a factor of 2 in H!)
    (2) 99 * 4900^24 >= 2500 * 4251^24  (so base offset 12 absorbs 1/(1 - rho^2)!) -/
theorem lehmer_universal_base_witnesses :
    4251 ^ 5 * 2 <= 4900 ^ 5 /\
    2500 * 4251 ^ 24 <= 99 * 4900 ^ 24 := by
  decide

/-- HEADLINE UNIVERSAL CLOSED-FORM LOGARITHMIC MULTIPLICITY THEOREM (ALL H >= 1, ALL DEGREES D):
    For EVERY OrderedCommRing K, EVERY height H >= 1, EVERY polynomial degree D >= 0,
    EVERY root alpha in (0, 8502/10000] of Lehmer's polynomial L(x) in K, and EVERY nonzero
    integer polynomial P in {-H..H}[x] with P(0) != 0 and (x - alpha)^m | P(x) in K[x]:
      m <= 11 + 5 * clog2(H). -/
theorem universal_lehmer_log_bound_all_H {K : Type} (R : OrderedCommRing K)
    (H m : Nat) (hHpos : 0 < H)
    (α ρ : K) (hα_pos : R.lt R.zero α)
    (hα_ub : R.le (R.mul (OCR.ofNat R 5000) α) (OCR.ofNat R 4251))
    (hρ0 : R.lt R.zero ρ) (hρ1 : R.lt ρ R.one)
    (hρ_eq : R.mul (OCR.ofNat R 50) ρ = OCR.ofNat R 49)
    (P_int : List Int) (U : List K)
    (hdiv  : P_int.map (OCR.ofInt R) = OCR.mulLinPow R (R.neg α) R.one m U)
    (hP0   : P_int.headD 0 ≠ 0)
    (hH    : ∀ c ∈ P_int, c.natAbs <= H) :
    m <= 11 + 5 * clog2 H := by
  have hmain := OCR.universal_arbitrary_height_scaling R H 4251 5000 49 50 m
    hHpos (by omega) (by omega) (by omega) α ρ hα_pos hα_ub hρ0 hρ1 hρ_eq P_int U hdiv hP0 hH
  -- Reduce (49 * 5000) = 50 * 4900 and (50 * 4251) = 50 * 4251: cancel 50^(2*m)
  have hred : 99 * 4900 ^ (2 * m) < 2500 * (H * H) * 4251 ^ (2 * m) := by
    have hL : (50 * 50 - 49 * 49) * (49 * 5000) ^ (2 * m) =
        50 ^ (2 * m) * (99 * 4900 ^ (2 * m)) := by
      have h1 : 49 * 5000 = 50 * 4900 := by omega
      have h2 : 50 * 50 - 49 * 49 = 99 := by omega
      rw [h1, h2, Nat.mul_pow]; grind
    have hR : 50 * 50 * (H * H) * (50 * 4251) ^ (2 * m) =
        50 ^ (2 * m) * (2500 * (H * H) * 4251 ^ (2 * m)) := by
      have h2 : 50 * 50 = 2500 := by omega
      rw [h2, Nat.mul_pow]; grind
    rw [hL, hR] at hmain
    exact Nat.lt_of_mul_lt_mul_left hmain
  -- Suppose for contradiction m >= 12 + 5 * clog2 H
  by_cases hle : m <= 11 + 5 * clog2 H
  · exact hle
  · exfalso
    let k := clog2 H
    have hm_ge : 12 + 5 * k <= m := by omega
    let d := m - (12 + 5 * k)
    have hm_eq : 2 * m = 24 + 5 * (2 * k) + 2 * d := by omega
    have hstep := nat_pow_dom_step 4900 4251 5 lehmer_universal_base_witnesses.1 (2 * k)
    have hbase := lehmer_universal_base_witnesses.2
    have hH2 : H * H <= 2 ^ (2 * k) := by
      have hHle := le_pow2_clog2 H
      have hsq := Nat.mul_le_mul hHle hHle
      have h2k : 2 ^ k * 2 ^ k = 2 ^ (2 * k) := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [h2k] at hsq
      exact hsq
    have htail : 4251 ^ (2 * d) <= 4900 ^ (2 * d) := Nat.pow_le_pow_left (by omega) (2 * d)
    have hcomb1 := Nat.mul_le_mul hbase hstep
    have hcomb2 := Nat.mul_le_mul hcomb1 htail
    have hLHS_le : 2500 * (H * H) * 4251 ^ (2 * m) <= 99 * 4900 ^ (2 * m) := by
      have hA : 2500 * (H * H) * 4251 ^ (2 * m) <=
                2500 * 2 ^ (2 * k) * 4251 ^ (2 * m) := by
        have := Nat.mul_le_mul_left 2500 hH2
        exact Nat.mul_le_mul_right (4251 ^ (2 * m)) this
      have hB : 2500 * 2 ^ (2 * k) * 4251 ^ (2 * m) =
                (2500 * 4251 ^ 24) * (4251 ^ (5 * (2 * k)) * 2 ^ (2 * k)) * 4251 ^ (2 * d) := by
        rw [hm_eq, Nat.pow_add, Nat.pow_add]; grind
      have hC : (99 * 4900 ^ 24) * 4900 ^ (5 * (2 * k)) * 4900 ^ (2 * d) = 99 * 4900 ^ (2 * m) := by
        rw [hm_eq, Nat.pow_add, Nat.pow_add]; grind
      rw [hB] at hA
      rw [hC] at hcomb2
      exact Nat.le_trans hA hcomb2
    omega

-- ============================================================================
-- CONCRETE OPEN MILESTONES: H = 100 (m <= 43), H = 250 (m <= 49), H = 1000 (m <= 58)
-- ============================================================================

/-- Zero-axiom concrete gap certificates for open heights H = 100, 250, 1000. -/
theorem concrete_milestone_gaps :
    2500 * (100 * 100) * 4251 ^ 88 <= 99 * 4900 ^ 88 /\
    10000 * (250 * 250) * 1417 ^ 100 <= 199 * 1650 ^ 100 /\
    10000 * (1000 * 1000) * 1417 ^ 118 <= 199 * 1650 ^ 118 := by
  decide

/-- Concrete Milestone 1 (H = 100): L(x)^44 impossible for ALL degrees D (m <= 43). -/
theorem milestone_H100_m_le_43 {K : Type} (R : OrderedCommRing K)
    (m : Nat) (α ρ : K) (hα_pos : R.lt R.zero α)
    (hα_ub : R.le (R.mul (OCR.ofNat R 5000) α) (OCR.ofNat R 4251))
    (hρ0 : R.lt R.zero ρ) (hρ1 : R.lt ρ R.one)
    (hρ_eq : R.mul (OCR.ofNat R 50) ρ = OCR.ofNat R 49)
    (P_int : List Int) (U : List K)
    (hdiv  : P_int.map (OCR.ofInt R) = OCR.mulLinPow R (R.neg α) R.one m U)
    (hP0   : P_int.headD 0 ≠ 0)
    (hH    : ∀ c ∈ P_int, c.natAbs <= 100) :
    m <= 43 := by
  have hmain := OCR.universal_arbitrary_height_scaling R 100 4251 5000 49 50 m
    (by omega) (by omega) (by omega) (by omega) α ρ hα_pos hα_ub hρ0 hρ1 hρ_eq P_int U hdiv hP0 hH
  have hred : 99 * 4900 ^ (2 * m) < 2500 * (100 * 100) * 4251 ^ (2 * m) := by
    have hL : (50 * 50 - 49 * 49) * (49 * 5000) ^ (2 * m) =
        50 ^ (2 * m) * (99 * 4900 ^ (2 * m)) := by
      have h1 : 49 * 5000 = 50 * 4900 := by omega
      have h2 : 50 * 50 - 49 * 49 = 99 := by omega
      rw [h1, h2, Nat.mul_pow]; grind
    have hR : 50 * 50 * (100 * 100) * (50 * 4251) ^ (2 * m) =
        50 ^ (2 * m) * (2500 * (100 * 100) * 4251 ^ (2 * m)) := by
      have h2 : 50 * 50 = 2500 := by omega
      rw [h2, Nat.mul_pow]; grind
    rw [hL, hR] at hmain
    exact Nat.lt_of_mul_lt_mul_left hmain
  by_cases hle : m <= 43
  · exact hle
  · exfalso
    let d := m - 44
    have hm_eq : 2 * m = 88 + 2 * d := by omega
    have hgap := concrete_milestone_gaps.1
    have htail : 4251 ^ (2 * d) <= 4900 ^ (2 * d) := Nat.pow_le_pow_left (by omega) (2 * d)
    have hcomb := Nat.mul_le_mul hgap htail
    have hL : 2500 * (100 * 100) * 4251 ^ 88 * 4251 ^ (2 * d) = 2500 * (100 * 100) * 4251 ^ (2 * m) := by
      rw [hm_eq, Nat.pow_add]; grind
    have hR : 99 * 4900 ^ 88 * 4900 ^ (2 * d) = 99 * 4900 ^ (2 * m) := by
      rw [hm_eq, Nat.pow_add]; grind
    rw [hL, hR] at hcomb
    omega

/-- Concrete Milestone 2 (H = 250): L(x)^50 impossible for ALL degrees D (m <= 49). -/
theorem milestone_H250_m_le_49 {K : Type} (R : OrderedCommRing K)
    (m : Nat) (α ρ : K) (hα_pos : R.lt R.zero α)
    (hα_ub : R.le (R.mul (OCR.ofNat R 5000) α) (OCR.ofNat R 4251))
    (hρ0 : R.lt R.zero ρ) (hρ1 : R.lt ρ R.one)
    (hρ_eq : R.mul (OCR.ofNat R 100) ρ = OCR.ofNat R 99)
    (P_int : List Int) (U : List K)
    (hdiv  : P_int.map (OCR.ofInt R) = OCR.mulLinPow R (R.neg α) R.one m U)
    (hP0   : P_int.headD 0 ≠ 0)
    (hH    : ∀ c ∈ P_int, c.natAbs <= 250) :
    m <= 49 := by
  have hmain := OCR.universal_arbitrary_height_scaling R 250 4251 5000 99 100 m
    (by omega) (by omega) (by omega) (by omega) α ρ hα_pos hα_ub hρ0 hρ1 hρ_eq P_int U hdiv hP0 hH
  have hred : 199 * 1650 ^ (2 * m) < 10000 * (250 * 250) * 1417 ^ (2 * m) := by
    have hL : (100 * 100 - 99 * 99) * (99 * 5000) ^ (2 * m) =
        300 ^ (2 * m) * (199 * 1650 ^ (2 * m)) := by
      have h1 : 99 * 5000 = 300 * 1650 := by omega
      have h2 : 100 * 100 - 99 * 99 = 199 := by omega
      rw [h1, h2, Nat.mul_pow]; grind
    have hR : 100 * 100 * (250 * 250) * (100 * 4251) ^ (2 * m) =
        300 ^ (2 * m) * (10000 * (250 * 250) * 1417 ^ (2 * m)) := by
      have h1 : 100 * 4251 = 300 * 1417 := by omega
      have h2 : 100 * 100 = 10000 := by omega
      rw [h1, h2, Nat.mul_pow]; grind
    rw [hL, hR] at hmain
    exact Nat.lt_of_mul_lt_mul_left hmain
  by_cases hle : m <= 49
  · exact hle
  · exfalso
    let d := m - 50
    have hm_eq : 2 * m = 100 + 2 * d := by omega
    have hgap := concrete_milestone_gaps.2.1
    have htail : 1417 ^ (2 * d) <= 1650 ^ (2 * d) := Nat.pow_le_pow_left (by omega) (2 * d)
    have hcomb := Nat.mul_le_mul hgap htail
    have hL : 10000 * (250 * 250) * 1417 ^ 100 * 1417 ^ (2 * d) = 10000 * (250 * 250) * 1417 ^ (2 * m) := by
      rw [hm_eq, Nat.pow_add]; grind
    have hR : 199 * 1650 ^ 100 * 1650 ^ (2 * d) = 199 * 1650 ^ (2 * m) := by
      rw [hm_eq, Nat.pow_add]; grind
    rw [hL, hR] at hcomb
    omega

/-- Concrete Milestone 3 (H = 1000): L(x)^59 impossible for ALL degrees D (m <= 58). -/
theorem milestone_H1000_m_le_58 {K : Type} (R : OrderedCommRing K)
    (m : Nat) (α ρ : K) (hα_pos : R.lt R.zero α)
    (hα_ub : R.le (R.mul (OCR.ofNat R 5000) α) (OCR.ofNat R 4251))
    (hρ0 : R.lt R.zero ρ) (hρ1 : R.lt ρ R.one)
    (hρ_eq : R.mul (OCR.ofNat R 100) ρ = OCR.ofNat R 99)
    (P_int : List Int) (U : List K)
    (hdiv  : P_int.map (OCR.ofInt R) = OCR.mulLinPow R (R.neg α) R.one m U)
    (hP0   : P_int.headD 0 ≠ 0)
    (hH    : ∀ c ∈ P_int, c.natAbs <= 1000) :
    m <= 58 := by
  have hmain := OCR.universal_arbitrary_height_scaling R 1000 4251 5000 99 100 m
    (by omega) (by omega) (by omega) (by omega) α ρ hα_pos hα_ub hρ0 hρ1 hρ_eq P_int U hdiv hP0 hH
  have hred : 199 * 1650 ^ (2 * m) < 10000 * (1000 * 1000) * 1417 ^ (2 * m) := by
    have hL : (100 * 100 - 99 * 99) * (99 * 5000) ^ (2 * m) =
        300 ^ (2 * m) * (199 * 1650 ^ (2 * m)) := by
      have h1 : 99 * 5000 = 300 * 1650 := by omega
      have h2 : 100 * 100 - 99 * 99 = 199 := by omega
      rw [h1, h2, Nat.mul_pow]; grind
    have hR : 100 * 100 * (1000 * 1000) * (100 * 4251) ^ (2 * m) =
        300 ^ (2 * m) * (10000 * (1000 * 1000) * 1417 ^ (2 * m)) := by
      have h1 : 100 * 4251 = 300 * 1417 := by omega
      have h2 : 100 * 100 = 10000 := by omega
      rw [h1, h2, Nat.mul_pow]; grind
    rw [hL, hR] at hmain
    exact Nat.lt_of_mul_lt_mul_left hmain
  by_cases hle : m <= 58
  · exact hle
  · exfalso
    let d := m - 59
    have hm_eq : 2 * m = 118 + 2 * d := by omega
    have hgap := concrete_milestone_gaps.2.2
    have htail : 1417 ^ (2 * d) <= 1650 ^ (2 * d) := Nat.pow_le_pow_left (by omega) (2 * d)
    have hcomb := Nat.mul_le_mul hgap htail
    have hL : 10000 * (1000 * 1000) * 1417 ^ 118 * 1417 ^ (2 * d) = 10000 * (1000 * 1000) * 1417 ^ (2 * m) := by
      rw [hm_eq, Nat.pow_add]; grind
    have hR : 199 * 1650 ^ 118 * 1650 ^ (2 * d) = 199 * 1650 ^ (2 * m) := by
      rw [hm_eq, Nat.pow_add]; grind
    rw [hL, hR] at hcomb
    omega

-- ============================================================================
-- SECTION 5: 985.21x HEPTIC-MULTIPLICITY (L^7) CYCLOTOMIC HEIGHT COLLAPSE!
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
def phi8  : List Int := [1, 0, 0, 0, 1]
def phi9  : List Int := [1, 0, 0, 1, 0, 0, 1]
def phi10 : List Int := [1, -1, 1, -1, 1]
def phi12 : List Int := [1, 0, -1, 0, 1]
def phi14 : List Int := [1, -1, 1, -1, 1, -1, 1]
def phi15 : List Int := [1, -1, 0, 1, -1, 1, 0, -1, 1]
def phi21 : List Int := [1, -1, 0, 1, -1, 0, 1, 0, -1, 1, 0, -1, 1]
def phi22 : List Int := [1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1]

def lehmerL2 : List Int := polyMul lehmerL lehmerL
def lehmerL3 : List Int := polyMul lehmerL2 lehmerL
def lehmerL6 : List Int := polyMul lehmerL3 lehmerL3
def lehmerL7 : List Int := polyMul lehmerL6 lehmerL

def champL7_no22 : List Int :=
  polyMul (polyMul (polyMul (polyMul (polyMul (polyMul (polyMul (polyMul lehmerL7 phi4) phi8) phi9) phi10) phi12) phi14) phi15) phi21

def champL7_H62 : List Int := polyMul champL7_no22 phi22

set_option maxRecDepth 400000 in
/-- HEPTIC-MULTIPLICITY (L^7) 985.21x HEIGHT-COLLAPSE CHAMPION:
    Raw L(x)^7 (deg 70) has exact height 61,083; multiplying by 9 distinct cyclotomic factors
    Phi_4*Phi_8*Phi_9*Phi_10*Phi_12*Phi_14*Phi_15*Phi_21*Phi_22 collapses height 985.21x
    down to EXACT Height 62 (deg 126, monic, palindromic)! -/
theorem cert_heptic_lehmer_985x_height_collapse :
    polyHeight lehmerL7 = 61083 /\
    (champL7_no22.length == 117 && polyHeight champL7_no22 == 125 && champL7_no22 == champL7_no22.reverse) = true /\
    (champL7_H62.length == 127 && polyHeight champL7_H62 == 62 && champL7_H62 == champL7_H62.reverse) = true := by
  refine ⟨rfl, rfl, rfl⟩

-- ============================================================================
-- SECTION 6: 4 ADVERSARIAL SHARPNESS NEGATIVE CONTROLS (neg_ctrl_*)
-- ============================================================================

/-- Negative Control 1: At H = 100 and rho = 49/50, m = 43 does NOT trigger contradiction. -/
theorem neg_ctrl_h100_m43_not_ruled_out :
    !(2500 * (100 * 100) * 4251 ^ 86 <= 99 * 4900 ^ 86) := by
  decide

/-- Negative Control 2: At H = 1000 and rho = 99/100, m = 58 does NOT trigger contradiction. -/
theorem neg_ctrl_h1000_m58_not_ruled_out :
    !(10000 * (1000 * 1000) * 1417 ^ 116 <= 199 * 1650 ^ 116) := by
  decide

set_option maxRecDepth 400000 in
/-- Negative Control 3: Heptic champion champL7_H62 has exact height 62 (does NOT drop to 61). -/
theorem neg_ctrl_champL7_H62_not_height61 :
    !(polyHeight champL7_H62 <= 61) := by
  decide

set_option maxRecDepth 400000 in
/-- Negative Control 4: Dropping Phi_22 destroys the height-62 collapse (height jumps to 125 > 124). -/
theorem neg_ctrl_drop_phi22_breaks_collapse :
    !(polyHeight champL7_no22 <= 124) := by
  decide

#print axioms OCR.blaschke_parseval_step
#print axioms OCR.universal_arbitrary_height_scaling
#print axioms lehmer_root_enclosure
#print axioms universal_lehmer_log_bound_all_H
#print axioms concrete_milestone_gaps
#print axioms milestone_H100_m_le_43
#print axioms milestone_H250_m_le_49
#print axioms milestone_H1000_m_le_58
#print axioms cert_heptic_lehmer_985x_height_collapse
#print axioms neg_ctrl_h100_m43_not_ruled_out
#print axioms neg_ctrl_h1000_m58_not_ruled_out
#print axioms neg_ctrl_champL7_H62_not_height61
#print axioms neg_ctrl_drop_phi22_breaks_collapse

end Track3BWave1UniversalLehmer
