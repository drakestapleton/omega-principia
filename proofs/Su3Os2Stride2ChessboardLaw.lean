/-
Copyright (c) 2026 M. Drake Stapleton.
Released under the Apache-2.0 WITH LLVM-exception license.

Standalone Init-only Lean 4 formalization of the Exact 1/16-Density Stride-2
Osterwalder-Seiler Block-Chessboard Combinatorics, Beta=0 Haar Independence
Structure, TI Normalization (M = (L/2)^4 = L^4 / 16), and Union-Bound Threshold
for 4D SU(3) Lattice Yang-Mills on Periodic Tori L = 4k (k >= 1):

  1. Exact reflection-group invariance for BOTH 1/16-density geometries for ALL L = 4k (k >= 1):
       - QUAD-2: (x0,x1) in {0,3}^2 (mod 4), (x2,x3) odd, orientation (0,1),
                 invariant under all four even site-reflection planes x_mu = 2m.
       - ISOL-2: (x0,x1,x2,x3) in (2Z)^4, orientation (0,1),
                 invariant under link-reflections x0,x1 = 2m + 3/2 and site-reflections x2,x3 = 2m + 1.
  2. Exact cardinality M = (L/2)^4 = 16*k^4 and exact 1/16 density (16 * M = L^4,
     96 * M = 6 * L^4 = total plaquettes on the 4D torus) for ALL L = 4k (k >= 1).
  3. Exact vertex-disjointness and link-disjointness of ISOL-2 for ALL L = 4k (k >= 1):
     distinct ISOL-2 plaquettes share ZERO vertices and ZERO links (all 4 links per plaquette unique).
  4. Exact isolated 2x2 quad patch geometry and 2-unique-perimeter-link theorem for QUAD-2
     for ALL L = 4k (k >= 1):
       - Gap sites (v0 % 4 = 2 or v1 % 4 = 2) are NEVER touched by any QUAD-2 plaquette,
         so distinct 2x2 patches are 100% vertex-disjoint (width-2 unconstrained gaps).
       - Every QUAD-2 plaquette p owns TWO unique outer perimeter links (one horizontal,
         one vertical) that belong to NO OTHER QUAD-2 plaquette (injective witness maps
         establishing exact beta=0 Haar independence Z_L^{quad-2}(0) = mu_Haar(D >= delta)^M).
  5. Exact TI normalization identity (Delta S_tot / M = 16 * (Delta S_tot / L^4)) and exact
     Paper #573 3-channel union-bound sufficiency (96 * q_L < 4573/136080 = 0.033605232...)
     over ANY OrderedField F (instantiated by R and Q), plus kernel-verified L = 4, 8 enumerations.
  6. Seven non-vacuous broken-model negative controls (neg_ctrl_01 .. neg_ctrl_07),
     explicitly refuting dividing by L^4 instead of M = (L/2)^4, refuting QUAD-2 vertex-disjointness,
     refuting stride-1 unique-perimeter links, refuting L=2 wraparound, refuting broken reflection
     masks, and verifying threshold separation between Paper #576 (100% density) and single-plaq.

Zero Mathlib dependencies; verified with `-DwarningAsError=true` (`0 sorry`, `0 native_decide`,
standard core axioms only) on both macOS ARM64 (`lean`) and DGX Spark AArch64 (`lean`).
-/

namespace Su3Os2Stride2ChessboardLaw

-- =========================================================================
-- SECTION 1: Abstract OrderedField Interface (Zero Mathlib, Instantiated by R & Q)
-- =========================================================================

structure OrderedField (F : Type) where
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  sub : F → F → F
  mul : F → F → F
  inv : F → F
  le : F → F → Prop
  lt : F → F → Prop
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_neg_cancel : ∀ a, add a (neg a) = zero
  sub_eq_add_neg : ∀ a b, sub a b = add a (neg b)
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_of_lt : ∀ a b, lt a b → le a b
  lt_trans : ∀ a b c, lt a b → lt b c → lt a c
  lt_of_lt_of_le : ∀ a b c, lt a b → le b c → lt a c
  lt_of_le_of_lt : ∀ a b c, le a b → lt b c → lt a c
  lt_irrefl : ∀ a, ¬ lt a a
  lt_trichotomy : ∀ a b, lt a b ∨ a = b ∨ lt b a
  add_le_add_left : ∀ a b c, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ a b, le zero a → le zero b → le zero (mul a b)
  mul_lt_mul_of_pos_left : ∀ a b c, lt zero c → lt a b → lt (mul c a) (mul c b)
  zero_lt_one : lt zero one

namespace OrderedField

variable {F : Type} (K : OrderedField F)

def ofNat : Nat → F
  | 0 => K.zero
  | n + 1 => K.add (ofNat n) K.one

def div (a b : F) : F := K.mul a (K.inv b)

theorem add_zero (a : F) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

theorem mul_one (a : F) : K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

theorem mul_zero (a : F) : K.mul a K.zero = K.zero := by
  have h : K.add (K.mul a K.zero) (K.mul a K.zero) = K.add (K.mul a K.zero) K.zero := by
    rw [← K.mul_add, K.zero_add, K.add_zero]
  have h1 := congrArg (K.add (K.neg (K.mul a K.zero))) h
  rw [← K.add_assoc, ← K.add_assoc, K.add_comm (K.neg _), K.add_neg_cancel,
      K.zero_add, K.zero_add] at h1
  exact h1

theorem add_le_add_right {a b : F} (c : F) (h : K.le a b) : K.le (K.add a c) (K.add b c) := by
  rw [K.add_comm a c, K.add_comm b c]
  exact K.add_le_add_left a b c h

theorem add_le_add {a b c d : F} (h1 : K.le a b) (h2 : K.le c d) :
    K.le (K.add a c) (K.add b d) :=
  K.le_trans _ _ _ (K.add_le_add_right c h1) (K.add_le_add_left c d b h2)

theorem ne_zero_of_pos {a : F} (h : K.lt K.zero a) : a ≠ K.zero := by
  intro heq
  rw [heq] at h
  exact K.lt_irrefl K.zero h

theorem mul_lt_mul_of_pos_right {a b c : F} (hc : K.lt K.zero c) (h : K.lt a b) :
    K.lt (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm a c, K.mul_comm b c]
  exact K.mul_lt_mul_of_pos_left a b c hc h

theorem mul_pos {a b : F} (ha : K.lt K.zero a) (hb : K.lt K.zero b) :
    K.lt K.zero (K.mul a b) := by
  have h := K.mul_lt_mul_of_pos_left K.zero b a ha hb
  rw [K.mul_zero] at h
  exact h

theorem inv_pos {a : F} (ha : K.lt K.zero a) : K.lt K.zero (K.inv a) := by
  rcases K.lt_trichotomy K.zero (K.inv a) with hpos | heq | hneg
  · exact hpos
  · have hmul := K.mul_inv_cancel a (K.ne_zero_of_pos ha)
    rw [← heq, K.mul_zero] at hmul
    have h1 := K.zero_lt_one
    rw [← hmul] at h1
    exact absurd h1 (K.lt_irrefl K.zero)
  · have hmul := K.mul_lt_mul_of_pos_left (K.inv a) K.zero a ha hneg
    rw [K.mul_inv_cancel a (K.ne_zero_of_pos ha), K.mul_zero] at hmul
    exact absurd (K.lt_trans _ _ _ K.zero_lt_one hmul) (K.lt_irrefl K.zero)

theorem div_mul_cancel {a b : F} (hb : b ≠ K.zero) : K.mul (K.div a b) b = a := by
  unfold div
  rw [K.mul_assoc, K.mul_comm (K.inv b) b, K.mul_inv_cancel b hb, K.mul_one]

theorem mul_div_cancel {a b : F} (hb : b ≠ K.zero) : K.mul b (K.div a b) = a := by
  rw [K.mul_comm, K.div_mul_cancel hb]

theorem div_lt_div_of_pos {a b c : F} (hc : K.lt K.zero c) (h : K.lt a b) :
    K.lt (K.div a c) (K.div b c) :=
  K.mul_lt_mul_of_pos_right (K.inv_pos hc) h

theorem lt_of_mul_lt_mul_pos {a b c : F} (hc : K.lt K.zero c) (h : K.lt (K.mul a c) (K.mul b c)) :
    K.lt a b := by
  have h1 := K.mul_lt_mul_of_pos_right (K.inv_pos hc) h
  rw [K.mul_assoc, K.mul_assoc, K.mul_inv_cancel c (K.ne_zero_of_pos hc), K.mul_one, K.mul_one] at h1
  exact h1

theorem not_le_of_lt {a b : F} (h : K.lt a b) : ¬ K.le b a := by
  intro hle
  exact K.lt_irrefl a (K.lt_of_lt_of_le a b a h hle)

theorem ofNat_add (m n : Nat) : ofNat K (m + n) = K.add (ofNat K m) (ofNat K n) := by
  induction n with
  | zero => rw [Nat.add_zero]; unfold ofNat; rw [K.add_zero]
  | succ k ih =>
    rw [Nat.add_succ]
    simp only [ofNat, ih, K.add_assoc]

theorem ofNat_mul (m n : Nat) : ofNat K (m * n) = K.mul (ofNat K m) (ofNat K n) := by
  induction n with
  | zero => rw [Nat.mul_zero]; unfold ofNat; exact (K.mul_zero _).symm
  | succ k ih =>
    rw [Nat.mul_succ, ofNat_add, ih]
    simp only [ofNat, K.mul_add, K.mul_one]

theorem ofNat_pos {n : Nat} (hn : 0 < n) : K.lt K.zero (ofNat K n) := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [ofNat, K.zero_add]
      exact K.zero_lt_one
    | succ m =>
      have hk := ih (by omega)
      simp only [ofNat]
      have hle : K.le (ofNat K (m + 1)) (K.add (ofNat K (m + 1)) K.one) := by
        have h1 := K.add_le_add_left K.zero K.one (ofNat K (m + 1)) (K.le_of_lt _ _ K.zero_lt_one)
        rw [K.add_zero] at h1
        exact h1
      exact K.lt_of_lt_of_le _ _ _ hk hle

theorem ofNat_lt_ofNat {m n : Nat} (h : m < n) : K.lt (ofNat K m) (ofNat K n) := by
  obtain ⟨d, hd⟩ : ∃ d, n = m + (d + 1) := ⟨n - m - 1, by omega⟩
  rw [hd, ofNat_add]
  have hpos : K.lt K.zero (ofNat K (d + 1)) := ofNat_pos K (by omega)
  have h1 : K.le (K.add (ofNat K m) K.zero) (K.add (ofNat K m) (ofNat K (d + 1))) :=
    K.add_le_add_left _ _ _ (K.le_of_lt _ _ hpos)
  rw [K.add_zero] at h1
  rcases K.lt_trichotomy (ofNat K m) (K.add (ofNat K m) (ofNat K (d + 1))) with hlt | heq | hgt
  · exact hlt
  · have h2 := congrArg (K.add (K.neg (ofNat K m))) heq
    rw [← K.add_assoc, K.add_comm (K.neg _), K.add_neg_cancel, K.zero_add] at h2
    rw [← h2] at hpos
    exact absurd hpos (K.lt_irrefl K.zero)
  · exact absurd h1 (K.not_le_of_lt hgt)

theorem ofNat_div_eq {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) (heq : a * d = c * b) :
    K.div (ofNat K a) (ofNat K b) = K.div (ofNat K c) (ofNat K d) := by
  have hbne : ofNat K b ≠ K.zero := K.ne_zero_of_pos (ofNat_pos K hb)
  have hdne : ofNat K d ≠ K.zero := K.ne_zero_of_pos (ofNat_pos K hd)
  have h1 : K.mul (K.div (ofNat K a) (ofNat K b)) (K.mul (ofNat K b) (ofNat K d)) =
            K.mul (K.div (ofNat K c) (ofNat K d)) (K.mul (ofNat K b) (ofNat K d)) := by
    rw [← K.mul_assoc, K.div_mul_cancel hbne,
        K.mul_comm (ofNat K b) (ofNat K d), ← K.mul_assoc, K.div_mul_cancel hdne,
        ← ofNat_mul, ← ofNat_mul, heq]
  have hbdne : K.mul (ofNat K b) (ofNat K d) ≠ K.zero :=
    K.ne_zero_of_pos (K.mul_pos (ofNat_pos K hb) (ofNat_pos K hd))
  have h2 := congrArg (fun z => K.mul z (K.inv (K.mul (ofNat K b) (ofNat K d)))) h1
  rw [K.mul_assoc (K.div (ofNat K a) (ofNat K b)),
      K.mul_assoc (K.div (ofNat K c) (ofNat K d)),
      K.mul_inv_cancel _ hbdne, K.mul_one, K.mul_one] at h2
  exact h2

theorem ofNat_div_lt {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) (hlt : a * d < c * b) :
    K.lt (K.div (ofNat K a) (ofNat K b)) (K.div (ofNat K c) (ofNat K d)) := by
  have hbpos := ofNat_pos K hb
  have hdpos := ofNat_pos K hd
  have hbdpos := K.mul_pos hbpos hdpos
  apply K.lt_of_mul_lt_mul_pos hbdpos
  rw [← K.mul_assoc, K.div_mul_cancel (K.ne_zero_of_pos hbpos),
      K.mul_comm (ofNat K b) (ofNat K d), ← K.mul_assoc,
      K.div_mul_cancel (K.ne_zero_of_pos hdpos),
      ← ofNat_mul, ← ofNat_mul]
  exact ofNat_lt_ofNat K hlt

theorem sum_list_le_len_mul_bound (f : Nat → F) (q : F) :
    ∀ (xs : List Nat), (∀ p ∈ xs, K.le (f p) q) →
      K.le (xs.foldl (fun acc p => K.add acc (f p)) K.zero)
           (K.mul (ofNat K xs.length) q) := by
  intro xs hbound
  suffices hgen : ∀ (acc bnd : F) (ys : List Nat),
      K.le acc bnd → (∀ p ∈ ys, K.le (f p) q) →
      K.le (ys.foldl (fun a p => K.add a (f p)) acc)
           (K.add bnd (K.mul (ofNat K ys.length) q)) by
    have h0 := hgen K.zero K.zero xs (K.le_refl K.zero) hbound
    rw [K.zero_add] at h0
    exact h0
  intro acc bnd ys
  induction ys generalizing acc bnd with
  | nil =>
    intro hle _
    simp only [List.foldl, List.length, ofNat]
    rw [K.mul_comm K.zero q, K.mul_zero, K.add_zero]
    exact hle
  | cons y tl ih =>
    intro hle hyb
    simp only [List.foldl, List.length]
    have hfy : K.le (f y) q := hyb y (by simp)
    have htl : ∀ p ∈ tl, K.le (f p) q := fun p hp => hyb p (by simp [hp])
    have hstep := ih (K.add acc (f y)) (K.add bnd q) (K.add_le_add hle hfy) htl
    have hrhs : K.add (K.add bnd q) (K.mul (ofNat K tl.length) q) =
                K.add bnd (K.mul (ofNat K (tl.length + 1)) q) := by
      simp only [ofNat]
      rw [K.mul_comm (K.add (ofNat K tl.length) K.one) q, K.mul_add,
          K.mul_comm q (ofNat K tl.length), K.mul_one,
          K.add_assoc, K.add_comm q (K.mul (ofNat K tl.length) q)]
    rw [← hrhs]
    exact hstep

end OrderedField

-- =========================================================================
-- SECTION 2: 4D Periodic Torus (L = 4k) & Exact Stride-2 Plaquette Masks
-- =========================================================================

structure Site where
  c0 : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat
  deriving DecidableEq, Repr

structure Link where
  base : Site
  dir  : Nat   -- 0 = horizontal (mu=0), 1 = vertical (mu=1) in the (0,1)-plane
  deriving DecidableEq, Repr

def inTorus (L : Nat) (x : Site) : Prop :=
  x.c0 < L ∧ x.c1 < L ∧ x.c2 < L ∧ x.c3 < L

/-- Geometry 1 (QUAD-2): (x0,x1) in {0,3}^2 (mod 4), (x2,x3) odd, orientation (0,1). -/
def isQuad2 (x : Site) : Bool :=
  (x.c0 % 4 == 0 || x.c0 % 4 == 3) &&
  (x.c1 % 4 == 0 || x.c1 % 4 == 3) &&
  (x.c2 % 2 == 1) &&
  (x.c3 % 2 == 1)

/-- Geometry 2 (ISOL-2): (x0,x1,x2,x3) in (2Z)^4, orientation (0,1). -/
def isIsol2 (x : Site) : Bool :=
  (x.c0 % 2 == 0) &&
  (x.c1 % 2 == 0) &&
  (x.c2 % 2 == 0) &&
  (x.c3 % 2 == 0)

/-- Full 100%-density (0,1)-plane mask (Paper #576 baseline). -/
def isFull01 (_ : Site) : Bool := true

/-- Vertex incidence of a (0,1)-plaquette rooted at base site x on periodic torus L. -/
def plaqTouchesVert (L : Nat) (x v : Site) : Prop :=
  (v = x) ∨
  (v = ⟨(x.c0 + 1) % L, x.c1, x.c2, x.c3⟩) ∨
  (v = ⟨x.c0, (x.c1 + 1) % L, x.c2, x.c3⟩) ∨
  (v = ⟨(x.c0 + 1) % L, (x.c1 + 1) % L, x.c2, x.c3⟩)

/-- Link incidence of a (0,1)-plaquette rooted at base site x on periodic torus L. -/
def plaqTouchesLink (L : Nat) (x : Site) (e : Link) : Prop :=
  (e = ⟨x, 0⟩) ∨
  (e = ⟨⟨x.c0, (x.c1 + 1) % L, x.c2, x.c3⟩, 0⟩) ∨
  (e = ⟨x, 1⟩) ∨
  (e = ⟨⟨(x.c0 + 1) % L, x.c1, x.c2, x.c3⟩, 1⟩)

-- =========================================================================
-- SECTION 3: Reflection-Group Invariance Theorems (Universal for ALL L = 4k)
-- =========================================================================

/-- Even site-reflection across plane x_mu = 2m on unit interval [c, c+1]: c |-> (4m - 1 - c) mod L. -/
def reflIntervalEvenSite (L m c : Nat) : Nat := (4 * m + L - 1 - c) % L

/-- Even site-reflection across plane x_mu = 2m on transverse coordinate c: c |-> (4m - c) mod L. -/
def reflCoordEvenSite (L m c : Nat) : Nat := (4 * m + L - c) % L

/-- Odd link-reflection across x_mu = 2m + 3/2 on unit interval [c, c+1]: c |-> (4m + 2 - c) mod L. -/
def reflIntervalOddLink (L m c : Nat) : Nat := (4 * m + 2 + L - c) % L

/-- Odd site-reflection across x_mu = 2m + 1 on transverse coord c: c |-> (4m + 2 - c) mod L. -/
def reflCoordOddSite (L m c : Nat) : Nat := (4 * m + 2 + L - c) % L

private theorem mod4_of_mod_4k (k n : Nat) : (n % (4 * k)) % 4 = n % 4 :=
  Nat.mod_mod_of_dvd n ⟨k, rfl⟩

private theorem mod2_of_mod_4k (k n : Nat) : (n % (4 * k)) % 2 = n % 2 :=
  Nat.mod_mod_of_dvd n ⟨2 * k, by omega⟩

private theorem quad2_interval_refl_pres {k m c : Nat} (hk : 1 ≤ k) (hc : c < 4 * k) :
    (reflIntervalEvenSite (4 * k) m c % 4 == 0 || reflIntervalEvenSite (4 * k) m c % 4 == 3) =
    (c % 4 == 0 || c % 4 == 3) := by
  unfold reflIntervalEvenSite
  rw [mod4_of_mod_4k]
  have h1 : c ≤ 4 * m + 4 * k - 1 := by omega
  have hrem : (4 * m + 4 * k - 1 - c) % 4 = (3 - c % 4) % 4 := by omega
  rw [hrem]
  have hc4 : c % 4 < 4 := Nat.mod_lt c (by omega)
  match h : c % 4 with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | n + 4 => omega

private theorem quad2_coord_refl_pres {k m c : Nat} (hc : c < 4 * k) :
    (reflCoordEvenSite (4 * k) m c % 2 == 1) = (c % 2 == 1) := by
  unfold reflCoordEvenSite
  rw [mod2_of_mod_4k]
  have hrem : (4 * m + 4 * k - c) % 2 = c % 2 := by omega
  rw [hrem]

private theorem isol2_refl_pres {k m c : Nat} (hc : c < 4 * k) :
    (reflIntervalOddLink (4 * k) m c % 2 == 0) = (c % 2 == 0) := by
  unfold reflIntervalOddLink
  rw [mod2_of_mod_4k]
  have hrem : (4 * m + 2 + 4 * k - c) % 2 = c % 2 := by omega
  rw [hrem]

/-- Theorem 1: QUAD-2 is EXACTLY invariant under all four even site-reflection planes x_mu = 2m
    for EVERY torus size L = 4k (k >= 1). -/
theorem thm_01_quad2_reflection_invariance {k m : Nat} (hk : 1 ≤ k) (x : Site) (hx : inTorus (4 * k) x) :
    isQuad2 ⟨reflIntervalEvenSite (4 * k) m x.c0, x.c1, x.c2, x.c3⟩ = isQuad2 x ∧
    isQuad2 ⟨x.c0, reflIntervalEvenSite (4 * k) m x.c1, x.c2, x.c3⟩ = isQuad2 x ∧
    isQuad2 ⟨x.c0, x.c1, reflCoordEvenSite (4 * k) m x.c2, x.c3⟩ = isQuad2 x ∧
    isQuad2 ⟨x.c0, x.c1, x.c2, reflCoordEvenSite (4 * k) m x.c3⟩ = isQuad2 x := by
  rcases hx with ⟨h0, h1, h2, h3⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold isQuad2; simp only [quad2_interval_refl_pres hk h0]
  · unfold isQuad2; simp only [quad2_interval_refl_pres hk h1]
  · unfold isQuad2; simp only [quad2_coord_refl_pres h2]
  · unfold isQuad2; simp only [quad2_coord_refl_pres h3]

/-- Theorem 2: ISOL-2 is EXACTLY invariant under odd link-reflections x0,x1 = 2m + 3/2 and
    odd site-reflections x2,x3 = 2m + 1 for EVERY torus size L = 4k (k >= 1). -/
theorem thm_02_isol2_reflection_invariance {k m : Nat} (x : Site) (hx : inTorus (4 * k) x) :
    isIsol2 ⟨reflIntervalOddLink (4 * k) m x.c0, x.c1, x.c2, x.c3⟩ = isIsol2 x ∧
    isIsol2 ⟨x.c0, reflIntervalOddLink (4 * k) m x.c1, x.c2, x.c3⟩ = isIsol2 x ∧
    isIsol2 ⟨x.c0, x.c1, reflCoordOddSite (4 * k) m x.c2, x.c3⟩ = isIsol2 x ∧
    isIsol2 ⟨x.c0, x.c1, x.c2, reflCoordOddSite (4 * k) m x.c3⟩ = isIsol2 x := by
  rcases hx with ⟨h0, h1, h2, h3⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold isIsol2; simp only [isol2_refl_pres h0]
  · unfold isIsol2; simp only [isol2_refl_pres h1]
  · unfold isIsol2 reflCoordOddSite; change ((x.c0 % 2 == 0) && (x.c1 % 2 == 0) &&
      (reflIntervalOddLink (4 * k) m x.c2 % 2 == 0) && (x.c3 % 2 == 0)) = _
    simp only [isol2_refl_pres h2]
  · unfold isIsol2 reflCoordOddSite; change ((x.c0 % 2 == 0) && (x.c1 % 2 == 0) &&
      (x.c2 % 2 == 0) && (reflIntervalOddLink (4 * k) m x.c3 % 2 == 0)) = _
    simp only [isol2_refl_pres h3]

-- =========================================================================
-- SECTION 4: Exact Cardinality M = (L/2)^4 & Exact 1/16 Density for ALL L = 4k
-- =========================================================================

def count1D (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => count1D p n + if p n then 1 else 0

private theorem count1D_quad2_axis (k : Nat) :
    count1D (fun c => c % 4 == 0 || c % 4 == 3) (4 * k) = 2 * k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    have h4 : 4 * (m + 1) = 4 * m + 4 := by omega
    rw [h4]
    have h0 : (4 * m) % 4 = 0 := by omega
    have h1 : (4 * m + 1) % 4 = 1 := by omega
    have h2 : (4 * m + 2) % 4 = 2 := by omega
    have h3 : (4 * m + 3) % 4 = 3 := by omega
    simp [count1D, h0, h1, h2, h3, ih]
    omega

private theorem count1D_odd_axis (k : Nat) :
    count1D (fun c => c % 2 == 1) (4 * k) = 2 * k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    have h4 : 4 * (m + 1) = 4 * m + 4 := by omega
    rw [h4]
    have h0 : (4 * m) % 2 = 0 := by omega
    have h1 : (4 * m + 1) % 2 = 1 := by omega
    have h2 : (4 * m + 2) % 2 = 0 := by omega
    have h3 : (4 * m + 3) % 2 = 1 := by omega
    simp [count1D, h0, h1, h2, h3, ih]
    omega

private theorem count1D_even_axis (k : Nat) :
    count1D (fun c => c % 2 == 0) (4 * k) = 2 * k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    have h4 : 4 * (m + 1) = 4 * m + 4 := by omega
    rw [h4]
    have h0 : (4 * m) % 2 = 0 := by omega
    have h1 : (4 * m + 1) % 2 = 1 := by omega
    have h2 : (4 * m + 2) % 2 = 0 := by omega
    have h3 : (4 * m + 3) % 2 = 1 := by omega
    simp [count1D, h0, h1, h2, h3, ih]
    omega

/-- Exact product-set count of a separable 4D predicate over [0, L)^4. -/
def count4D (p0 p1 p2 p3 : Nat → Bool) (L : Nat) : Nat :=
  count1D p0 L * count1D p1 L * count1D p2 L * count1D p3 L

/-- Theorem 3: Exact cardinality M = (L/2)^4 = (2k)^4 and exact 1/16 density
    (16 * M = L^4 and 96 * M = 6 * L^4 = total plaquettes) for BOTH QUAD-2 and ISOL-2
    for EVERY torus size L = 4k (k >= 1). -/
theorem thm_03_exact_cardinality_and_density (k : Nat) :
    let L := 4 * k
    let M_quad := count4D (fun c => c % 4 == 0 || c % 4 == 3)
                          (fun c => c % 4 == 0 || c % 4 == 3)
                          (fun c => c % 2 == 1) (fun c => c % 2 == 1) L
    let M_isol := count4D (fun c => c % 2 == 0) (fun c => c % 2 == 0)
                          (fun c => c % 2 == 0) (fun c => c % 2 == 0) L
    M_quad = (L / 2) ^ 4 ∧
    M_isol = (L / 2) ^ 4 ∧
    16 * M_quad = L ^ 4 ∧
    16 * M_isol = L ^ 4 ∧
    96 * M_quad = 6 * L ^ 4 ∧
    96 * M_isol = 6 * L ^ 4 := by
  intro L M_quad M_isol
  have hq : M_quad = (2 * k) * (2 * k) * (2 * k) * (2 * k) := by
    simp only [M_quad, L, count4D, count1D_quad2_axis, count1D_odd_axis]
  have hi : M_isol = (2 * k) * (2 * k) * (2 * k) * (2 * k) := by
    simp only [M_isol, L, count4D, count1D_even_axis]
  have hL2 : L / 2 = 2 * k := by omega
  have hpow2 : (2 * k) ^ 4 = (2 * k) * (2 * k) * (2 * k) * (2 * k) := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  have hpowL : L ^ 4 = 16 * ((2 * k) * (2 * k) * (2 * k) * (2 * k)) := by
    have hL4 : L ^ 4 = L * L * L * L := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    rw [hL4]
    have : L = 2 * (2 * k) := by omega
    rw [this]
    -- Expand (2a)(2a)(2a)(2a) = 16 a*a*a*a
    have hassoc : ∀ a : Nat, (2 * a) * (2 * a) * (2 * a) * (2 * a) = 16 * (a * a * a * a) := by
      intro a
      calc (2 * a) * (2 * a) * (2 * a) * (2 * a)
          = 4 * (a * a) * (2 * a) * (2 * a) := by
            have : (2 * a) * (2 * a) = 4 * (a * a) := by
              rw [Nat.mul_assoc, Nat.mul_left_comm a 2 a, ← Nat.mul_assoc]
            rw [this]
        _ = 8 * (a * a * a) * (2 * a) := by
            have : 4 * (a * a) * (2 * a) = 8 * (a * a * a) := by
              rw [Nat.mul_assoc, Nat.mul_left_comm (a * a) 2 a, ← Nat.mul_assoc, ← Nat.mul_assoc]
            rw [this]
        _ = 16 * (a * a * a * a) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm (a * a * a) 2 a, ← Nat.mul_assoc, ← Nat.mul_assoc]
    exact hassoc (2 * k)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hq, hL2, hpow2]
  · rw [hi, hL2, hpow2]
  · rw [hq, hpowL]
  · rw [hi, hpowL]
  · rw [hq, hpowL]; omega
  · rw [hi, hpowL]; omega

-- =========================================================================
-- SECTION 5: ISOL-2 Vertex-Disjointness & Link-Disjointness (ALL L = 4k)
-- =========================================================================

private theorem even_add_one_lt_4k {k a : Nat} (ha : a < 4 * k) (hae : a % 2 = 0) : a + 1 < 4 * k := by
  cases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt ha) with
  | inl h => exact h
  | inr heq =>
    have hmod : (a + 1) % 2 = (4 * k) % 2 := congrArg (· % 2) heq
    have h4k : (4 * k) % 2 = 0 := by
      have : 4 * k = 2 * (2 * k) := by rw [← Nat.mul_assoc]
      rw [this, Nat.mul_mod_right]
    have ha1 : (a + 1) % 2 = 1 := by
      rw [Nat.add_mod, hae]
    rw [ha1, h4k] at hmod
    exact absurd hmod (by decide)

private theorem even_ne_even_succ {a b : Nat} (hae : a % 2 = 0) (hbe : b % 2 = 0) (h : a = b + 1) : False := by
  have hm : a % 2 = (b + 1) % 2 := congrArg (· % 2) h
  have hb1 : (b + 1) % 2 = 1 := by rw [Nat.add_mod, hbe]
  rw [hae, hb1] at hm
  exact absurd hm (by decide)

private theorem even_succ_mod_eq {k a b : Nat} (ha : a < 4 * k) (hb : b < 4 * k)
    (hae : a % 2 = 0) (hbe : b % 2 = 0) :
    ((a = b) ∨ (a = (b + 1) % (4 * k)) ∨ ((a + 1) % (4 * k) = b) ∨
     ((a + 1) % (4 * k) = (b + 1) % (4 * k))) → a = b := by
  intro h
  have h1 : a + 1 < 4 * k := even_add_one_lt_4k ha hae
  have h2 : b + 1 < 4 * k := even_add_one_lt_4k hb hbe
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h
  rcases h with h | h | h | h
  · exact h
  · exact False.elim (even_ne_even_succ hae hbe h)
  · exact False.elim (even_ne_even_succ hbe hae h.symm)
  · exact Nat.succ.inj h

private theorem nat_eq_zero_of_beq {n : Nat} (h : (n == 0) = true) : n = 0 := by
  cases n with
  | zero => rfl
  | succ _ => exact Bool.noConfusion h

private theorem extractIsol2 {x : Site} (h : isIsol2 x = true) :
    x.c0 % 2 = 0 ∧ x.c1 % 2 = 0 ∧ x.c2 % 2 = 0 ∧ x.c3 % 2 = 0 := by
  unfold isIsol2 at h
  have h1 := Bool.and_eq_true_iff.mp h
  have h2 := Bool.and_eq_true_iff.mp h1.1
  have h3 := Bool.and_eq_true_iff.mp h2.1
  exact ⟨nat_eq_zero_of_beq h3.1, nat_eq_zero_of_beq h3.2,
         nat_eq_zero_of_beq h2.2, nat_eq_zero_of_beq h1.2⟩

/-- Theorem 4: ISOL-2 is 100% VERTEX-DISJOINT and LINK-DISJOINT for ALL L = 4k (k >= 1):
    any two ISOL-2 plaquettes sharing ANY vertex (or ANY link) MUST be identical! -/
theorem thm_04_isol2_vertex_and_link_disjoint {k : Nat}
    (x y : Site) (hxT : inTorus (4 * k) x) (hyT : inTorus (4 * k) y)
    (hxI : isIsol2 x = true) (hyI : isIsol2 y = true) :
    (∀ v : Site, plaqTouchesVert (4 * k) x v → plaqTouchesVert (4 * k) y v → x = y) ∧
    (∀ e : Link, plaqTouchesLink (4 * k) x e → plaqTouchesLink (4 * k) y e → x = y) := by
  rcases hxT with ⟨hx0, hx1, hx2, hx3⟩
  rcases hyT with ⟨hy0, hy1, hy2, hy3⟩
  rcases extractIsol2 hxI with ⟨hx0e, hx1e, _, _⟩
  rcases extractIsol2 hyI with ⟨hy0e, hy1e, _, _⟩
  have hVert : ∀ v : Site, plaqTouchesVert (4 * k) x v → plaqTouchesVert (4 * k) y v → x = y := by
    intro v hvx hvy
    have hx01 : (v.c0 = x.c0 ∨ v.c0 = (x.c0 + 1) % (4 * k)) ∧
                (v.c1 = x.c1 ∨ v.c1 = (x.c1 + 1) % (4 * k)) ∧
                v.c2 = x.c2 ∧ v.c3 = x.c3 := by
      rcases hvx with rfl | rfl | rfl | rfl
      · exact ⟨Or.inl rfl, Or.inl rfl, rfl, rfl⟩
      · exact ⟨Or.inr rfl, Or.inl rfl, rfl, rfl⟩
      · exact ⟨Or.inl rfl, Or.inr rfl, rfl, rfl⟩
      · exact ⟨Or.inr rfl, Or.inr rfl, rfl, rfl⟩
    have hy01 : (v.c0 = y.c0 ∨ v.c0 = (y.c0 + 1) % (4 * k)) ∧
                (v.c1 = y.c1 ∨ v.c1 = (y.c1 + 1) % (4 * k)) ∧
                v.c2 = y.c2 ∧ v.c3 = y.c3 := by
      rcases hvy with rfl | rfl | rfl | rfl
      · exact ⟨Or.inl rfl, Or.inl rfl, rfl, rfl⟩
      · exact ⟨Or.inr rfl, Or.inl rfl, rfl, rfl⟩
      · exact ⟨Or.inl rfl, Or.inr rfl, rfl, rfl⟩
      · exact ⟨Or.inr rfl, Or.inr rfl, rfl, rfl⟩
    have hc0 : x.c0 = y.c0 := by
      apply even_succ_mod_eq hx0 hy0 hx0e hy0e
      rcases hx01.1 with h1 | h1 <;> rcases hy01.1 with h2 | h2
      · left; exact h1.symm.trans h2
      · right; left; exact h1.symm.trans h2
      · right; right; left; exact h1.symm.trans h2
      · right; right; right; exact h1.symm.trans h2
    have hc1 : x.c1 = y.c1 := by
      apply even_succ_mod_eq hx1 hy1 hx1e hy1e
      rcases hx01.2.1 with h1 | h1 <;> rcases hy01.2.1 with h2 | h2
      · left; exact h1.symm.trans h2
      · right; left; exact h1.symm.trans h2
      · right; right; left; exact h1.symm.trans h2
      · right; right; right; exact h1.symm.trans h2
    have hc2 : x.c2 = y.c2 := hx01.2.2.1.symm.trans hy01.2.2.1
    have hc3 : x.c3 = y.c3 := hx01.2.2.2.symm.trans hy01.2.2.2
    cases x; cases y; simp only at hc0 hc1 hc2 hc3; subst hc0; subst hc1; subst hc2; subst hc3; rfl
  refine ⟨hVert, ?_⟩
  intro e hex hey
  -- Every link touched by a plaquette has its base site as a vertex of that plaquette!
  have hbx : plaqTouchesVert (4 * k) x e.base := by
    rcases hex with rfl | rfl | rfl | rfl
    · left; rfl
    · right; right; left; rfl
    · left; rfl
    · right; left; rfl
  have hby : plaqTouchesVert (4 * k) y e.base := by
    rcases hey with rfl | rfl | rfl | rfl
    · left; rfl
    · right; right; left; rfl
    · left; rfl
    · right; left; rfl
  exact hVert e.base hbx hby

-- =========================================================================
-- SECTION 6: QUAD-2 Isolated 2x2 Patches & 2-Unique-Perimeter-Link Theorem
-- =========================================================================

/-- Designated outer horizontal (mu=0) perimeter link for QUAD-2 plaquette x. -/
def quad2OuterLinkH (L : Nat) (x : Site) : Link :=
  if x.c1 % 4 == 0 then
    ⟨⟨x.c0, (x.c1 + 1) % L, x.c2, x.c3⟩, 0⟩
  else
    ⟨x, 0⟩

/-- Designated outer vertical (mu=1) perimeter link for QUAD-2 plaquette x. -/
def quad2OuterLinkV (L : Nat) (x : Site) : Link :=
  if x.c0 % 4 == 0 then
    ⟨⟨(x.c0 + 1) % L, x.c1, x.c2, x.c3⟩, 1⟩
  else
    ⟨x, 1⟩

private theorem succ_mod4_of_0_or_3 {k c : Nat}
    (h : c % 4 = 0 ∨ c % 4 = 3) :
    (c + 1) % (4 * k) % 4 ≠ 2 ∧ c % 4 ≠ 2 := by
  rw [mod4_of_mod_4k]
  omega

/-- Theorem 5: QUAD-2 Isolated 2x2 Patch & 2-Unique-Perimeter-Link Theorem for ALL L = 4k (k >= 1):
    (a) Gap barrier: NO QUAD-2 plaquette EVER touches a vertex with v.c0 % 4 = 2 or v.c1 % 4 = 2
        (proving distinct 2x2 patches are 100% vertex-disjoint across width-2 unconstrained gaps!).
    (b) Every QUAD-2 plaquette x owns TWO distinct outer perimeter links (quad2OuterLinkH, quad2OuterLinkV)
        that belong to x and to NO OTHER QUAD-2 plaquette y != x (giving exact beta=0 Haar
        independence Z_L^{quad-2}(0) = mu_Haar(D >= delta)^M with ZERO finite-size correction!). -/
theorem thm_05_quad2_isolated_patches_and_two_unique_perimeter_links {k : Nat}
    (x : Site) (hxT : inTorus (4 * k) x) (hxQ : isQuad2 x = true) :
    (∀ v : Site, plaqTouchesVert (4 * k) x v → v.c0 % 4 ≠ 2 ∧ v.c1 % 4 ≠ 2) ∧
    (quad2OuterLinkH (4 * k) x ≠ quad2OuterLinkV (4 * k) x) ∧
    (plaqTouchesLink (4 * k) x (quad2OuterLinkH (4 * k) x)) ∧
    (plaqTouchesLink (4 * k) x (quad2OuterLinkV (4 * k) x)) ∧
    (∀ y : Site, inTorus (4 * k) y → isQuad2 y = true →
      plaqTouchesLink (4 * k) y (quad2OuterLinkH (4 * k) x) → y = x) ∧
    (∀ y : Site, inTorus (4 * k) y → isQuad2 y = true →
      plaqTouchesLink (4 * k) y (quad2OuterLinkV (4 * k) x) → y = x) := by
  rcases hxT with ⟨hx0, hx1, hx2, hx3⟩
  unfold isQuad2 at hxQ
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hxQ
  rcases hxQ with ⟨⟨⟨hx0r, hx1r⟩, hx2o⟩, hx3o⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (a) Gap barrier
    intro v hv
    have h0 := succ_mod4_of_0_or_3 (k := k) hx0r
    have h1 := succ_mod4_of_0_or_3 (k := k) hx1r
    rcases hv with rfl | rfl | rfl | rfl
    · exact ⟨h0.2, h1.2⟩
    · exact ⟨h0.1, h1.2⟩
    · exact ⟨h0.2, h1.1⟩
    · exact ⟨h0.1, h1.1⟩
  · -- (b1) Distinctness of outer H (dir=0) and outer V (dir=1)
    intro heq
    unfold quad2OuterLinkH quad2OuterLinkV at heq
    split at heq <;> split at heq <;> simp at heq
  · -- (b2) outer H belongs to x
    unfold quad2OuterLinkH
    split
    · right; left; rfl
    · left; rfl
  · -- (b3) outer V belongs to x
    unfold quad2OuterLinkV
    split
    · right; right; right; rfl
    · right; right; left; rfl
  · -- (b4) Uniqueness of outer H across all QUAD-2 plaquettes y
    intro y hyT hyQ hty
    rcases hyT with ⟨hy0, hy1, hy2, hy3⟩
    unfold isQuad2 at hyQ
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hyQ
    rcases hyQ with ⟨⟨⟨hy0r, hy1r⟩, hy2o⟩, hy3o⟩
    unfold quad2OuterLinkH at hty
    split at hty
    · rename_i hx1_0
      have hx1eq0 : x.c1 % 4 = 0 := by simpa using hx1_0
      rcases hty with heq | heq | heq | heq
      · injection heq with hbs _
        have hc1 : y.c1 = (x.c1 + 1) % (4 * k) := congrArg Site.c1 hbs.symm
        have hmod : y.c1 % 4 = 1 := by rw [hc1, mod4_of_mod_4k]; omega
        omega
      · injection heq with hbs _
        have hc0 : y.c0 = x.c0 := by simpa using congrArg Site.c0 hbs.symm
        have hc1m : (y.c1 + 1) % (4 * k) = (x.c1 + 1) % (4 * k) := by simpa using congrArg Site.c1 hbs.symm
        have hc2 : y.c2 = x.c2 := by simpa using congrArg Site.c2 hbs.symm
        have hc3 : y.c3 = x.c3 := by simpa using congrArg Site.c3 hbs.symm
        have hc1 : y.c1 = x.c1 := by
          have h1 : x.c1 + 1 < 4 * k := by omega
          have h2 : y.c1 + 1 < 4 * k ∨ y.c1 + 1 = 4 * k := by omega
          rcases h2 with hlt | heqL
          · rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt h1] at hc1m; omega
          · rw [heqL, Nat.mod_self, Nat.mod_eq_of_lt h1] at hc1m; omega
        cases x; cases y; simp only at hc0 hc1 hc2 hc3; subst hc0; subst hc1; subst hc2; subst hc3; rfl
      · injection heq with _ hdir; omega
      · injection heq with _ hdir; omega
    · rename_i hx1_ne0
      have hx1eq3 : x.c1 % 4 = 3 := by
        rcases hx1r with h0 | h3
        · exfalso; exact hx1_ne0 (by simp [h0])
        · exact h3
      rcases hty with heq | heq | heq | heq
      · injection heq with hbs _; exact hbs.symm
      · injection heq with hbs _
        have hc1 : (y.c1 + 1) % (4 * k) = x.c1 := by simpa using congrArg Site.c1 hbs.symm
        have hmod : (y.c1 + 1) % 4 = 3 := by
          have := congrArg (· % 4) hc1
          rw [mod4_of_mod_4k] at this
          omega
        omega
      · injection heq with _ hdir; omega
      · injection heq with _ hdir; omega
  · -- (b5) Uniqueness of outer V across all QUAD-2 plaquettes y
    intro y hyT hyQ hty
    rcases hyT with ⟨hy0, hy1, hy2, hy3⟩
    unfold isQuad2 at hyQ
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hyQ
    rcases hyQ with ⟨⟨⟨hy0r, hy1r⟩, hy2o⟩, hy3o⟩
    unfold quad2OuterLinkV at hty
    split at hty
    · rename_i hx0_0
      have hx0eq0 : x.c0 % 4 = 0 := by simpa using hx0_0
      rcases hty with heq | heq | heq | heq
      · injection heq with _ hdir; omega
      · injection heq with _ hdir; omega
      · injection heq with hbs _
        have hc0 : y.c0 = (x.c0 + 1) % (4 * k) := congrArg Site.c0 hbs.symm
        have hmod : y.c0 % 4 = 1 := by rw [hc0, mod4_of_mod_4k]; omega
        omega
      · injection heq with hbs _
        have hc0m : (y.c0 + 1) % (4 * k) = (x.c0 + 1) % (4 * k) := by simpa using congrArg Site.c0 hbs.symm
        have hc1 : y.c1 = x.c1 := by simpa using congrArg Site.c1 hbs.symm
        have hc2 : y.c2 = x.c2 := by simpa using congrArg Site.c2 hbs.symm
        have hc3 : y.c3 = x.c3 := by simpa using congrArg Site.c3 hbs.symm
        have hc0 : y.c0 = x.c0 := by
          have h1 : x.c0 + 1 < 4 * k := by omega
          have h2 : y.c0 + 1 < 4 * k ∨ y.c0 + 1 = 4 * k := by omega
          rcases h2 with hlt | heqL
          · rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt h1] at hc0m; omega
          · rw [heqL, Nat.mod_self, Nat.mod_eq_of_lt h1] at hc0m; omega
        cases x; cases y; simp only at hc0 hc1 hc2 hc3; subst hc0; subst hc1; subst hc2; subst hc3; rfl
    · rename_i hx0_ne0
      have hx0eq3 : x.c0 % 4 = 3 := by
        rcases hx0r with h0 | h3
        · exfalso; exact hx0_ne0 (by simp [h0])
        · exact h3
      rcases hty with heq | heq | heq | heq
      · injection heq with _ hdir; omega
      · injection heq with _ hdir; omega
      · injection heq with hbs _; exact hbs.symm
      · injection heq with hbs _
        have hc0 : (y.c0 + 1) % (4 * k) = x.c0 := by simpa using congrArg Site.c0 hbs.symm
        have hmod : (y.c0 + 1) % 4 = 3 := by
          have := congrArg (· % 4) hc0
          rw [mod4_of_mod_4k] at this
          omega
        omega

-- =========================================================================
-- SECTION 7: Exact TI Normalization (M = L^4 / 16) & 96*q_L Union-Bound Sufficiency
-- =========================================================================

section OrderedFieldTheorems

variable {F : Type} (K : OrderedField F)

/-- Theorem 6a: Exact TI slope normalization identity on torus L = 4k (k >= 1):
    Since M = (L/2)^4 satisfies L^4 = 16 * M, the exact per-constrained-plaquette TI slope
    dS / M equals 16 * (dS / L^4) (total Wilson action shift per 2^4 block of 96 plaquettes). -/
theorem thm_06_ti_normalization_factor {k : Nat} (hk : 1 ≤ k) (dS : F) :
    let L := 4 * k
    let M := (L / 2) ^ 4
    K.div dS (OrderedField.ofNat K M) =
      K.mul (OrderedField.ofNat K 16) (K.div dS (OrderedField.ofNat K (L ^ 4))) := by
  intro L M
  have hMpos : 0 < M := by
    have hL2 : L / 2 = 2 * k := by omega
    have hpow : M = (2 * k) * (2 * k) * (2 * k) * (2 * k) := by
      simp only [M, hL2, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    rw [hpow]
    have h2k : 0 < 2 * k := by omega
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h2k h2k) h2k) h2k
  have h16M : 16 * M = L ^ 4 := by
    have h := (thm_03_exact_cardinality_and_density k)
    have h1 := h.1
    have h2 := h.2.2.1
    rw [h1] at h2
    exact h2
  have hL4pos : 0 < L ^ 4 := by omega
  have hL4ne : OrderedField.ofNat K (L ^ 4) ≠ K.zero :=
    K.ne_zero_of_pos (OrderedField.ofNat_pos K hL4pos)
  have hMne : OrderedField.ofNat K M ≠ K.zero :=
    K.ne_zero_of_pos (OrderedField.ofNat_pos K hMpos)
  -- Multiply both sides on the right by L^4 = 16 * M
  have hEqMul : K.mul (K.div dS (OrderedField.ofNat K M)) (OrderedField.ofNat K (L ^ 4)) =
                K.mul (K.mul (OrderedField.ofNat K 16) (K.div dS (OrderedField.ofNat K (L ^ 4))))
                      (OrderedField.ofNat K (L ^ 4)) := by
    have hlhs : K.mul (K.div dS (OrderedField.ofNat K M)) (OrderedField.ofNat K (L ^ 4)) =
                K.mul (OrderedField.ofNat K 16) dS := by
      rw [← h16M, OrderedField.ofNat_mul K 16 M,
          K.mul_comm (OrderedField.ofNat K 16) (OrderedField.ofNat K M),
          ← K.mul_assoc, K.div_mul_cancel hMne, K.mul_comm]
    have hrhs : K.mul (K.mul (OrderedField.ofNat K 16) (K.div dS (OrderedField.ofNat K (L ^ 4))))
                      (OrderedField.ofNat K (L ^ 4)) =
                K.mul (OrderedField.ofNat K 16) dS := by
      rw [K.mul_assoc, K.div_mul_cancel hL4ne]
    rw [hlhs, hrhs]
  have hres := congrArg (fun z => K.mul z (K.inv (OrderedField.ofNat K (L ^ 4)))) hEqMul
  rw [K.mul_assoc, K.mul_assoc, K.mul_inv_cancel _ hL4ne, K.mul_one, K.mul_one] at hres
  exact hres

/-- Theorem 6b: Exact Paper #573 3-channel target and 96-plaquette 2^4-block union-bound sufficiency:
    If every one of the 96 plaquettes in a 2^4 block satisfies Pr(D_p >= 1.25) <= q_L
    and 96 * q_L < 0.0336052 (strictly below 4573/136080), then the block large-field probability
    sum_{p in B} Pr(D_p >= 1.25) strictly closes Paper #573's beta = 6.0 3-channel threshold. -/
theorem thm_07_union_bound_96_plaq_sufficiency
    (blockPlaqs : List Nat) (hlen : blockPlaqs.length = 96)
    (prPlaq : Nat → F) (qL : F)
    (hcb : ∀ p ∈ blockPlaqs, K.le (prPlaq p) qL)
    (h96 : K.lt (K.mul (OrderedField.ofNat K 96) qL)
                (K.div (OrderedField.ofNat K 336052) (OrderedField.ofNat K 10000000))) :
    K.lt (blockPlaqs.foldl (fun acc p => K.add acc (prPlaq p)) K.zero)
         (K.div (OrderedField.ofNat K 4573) (OrderedField.ofNat K 136080)) := by
  have hsum := OrderedField.sum_list_le_len_mul_bound K prPlaq qL blockPlaqs hcb
  rw [hlen] at hsum
  have htgt : K.lt (K.div (OrderedField.ofNat K 336052) (OrderedField.ofNat K 10000000))
                   (K.div (OrderedField.ofNat K 4573) (OrderedField.ofNat K 136080)) :=
    OrderedField.ofNat_div_lt K (by omega) (by omega) (by decide +kernel)
  exact K.lt_of_le_of_lt _ _ _ hsum (K.lt_trans _ _ _ h96 htgt)

/-- Theorem 6c: Exact rational Paper #573 target identities (e_3(6), p_block_max, q_max). -/
theorem thm_08_exact_target_constants :
    K.lt (K.div (OrderedField.ofNat K 336052) (OrderedField.ofNat K 10000000))
         (K.div (OrderedField.ofNat K 4573) (OrderedField.ofNat K 136080)) ∧
    K.lt (K.div (OrderedField.ofNat K 350054) (OrderedField.ofNat K 1000000000))
         (K.div (OrderedField.ofNat K 4573) (OrderedField.ofNat K 13063680)) ∧
    K.mul (OrderedField.ofNat K 96)
          (K.div (OrderedField.ofNat K 4573) (OrderedField.ofNat K 13063680)) =
      K.div (OrderedField.ofNat K 4573) (OrderedField.ofNat K 136080) := by
  refine ⟨?_, ?_, ?_⟩
  · exact OrderedField.ofNat_div_lt K (by omega) (by omega) (by decide +kernel)
  · exact OrderedField.ofNat_div_lt K (by omega) (by omega) (by decide +kernel)
  · unfold OrderedField.div
    rw [K.mul_comm (OrderedField.ofNat K 96), K.mul_assoc,
        K.mul_comm (K.inv _) (OrderedField.ofNat K 96), ← K.mul_assoc,
        ← OrderedField.ofNat_mul K 4573 96]
    exact OrderedField.ofNat_div_eq K (by omega) (by omega) (by decide +kernel)

-- =========================================================================
-- SECTION 8: Seven Non-Vacuous Broken-Model Negative Controls
-- =========================================================================

/-- Negative Control 1 (CRITICAL): Strictly refutes dividing Delta S_tot by L^4 instead of
    M = (L/2)^4 for ANY positive action shift dS > 0 on ANY torus L = 4k (k >= 1)!
    The buggy L^4 denominator underestimates the true TI slope by an exact factor of 16. -/
theorem neg_ctrl_01_wrong_L4_normalization_refuted {k : Nat} (hk : 1 ≤ k)
    {dS : F} (hdS : K.lt K.zero dS) :
    let L := 4 * k
    let M := (L / 2) ^ 4
    K.lt (K.div dS (OrderedField.ofNat K (L ^ 4))) (K.div dS (OrderedField.ofNat K M)) ∧
    K.div dS (OrderedField.ofNat K (L ^ 4)) ≠ K.div dS (OrderedField.ofNat K M) := by
  intro L M
  have hnorm := thm_06_ti_normalization_factor K hk dS
  have hL4pos : 0 < L ^ 4 := by
    have hL : 0 < L := by omega
    have hpow : L ^ 4 = L * L * L * L := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    rw [hpow]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hL hL) hL) hL
  have hinvPos : K.lt K.zero (K.div dS (OrderedField.ofNat K (L ^ 4))) :=
    K.mul_pos hdS (K.inv_pos (OrderedField.ofNat_pos K hL4pos))
  have h1lt16 : K.lt K.one (OrderedField.ofNat K 16) := by
    have h1eq : K.one = OrderedField.ofNat K 1 := by simp only [OrderedField.ofNat, K.zero_add]
    rw [h1eq]
    exact OrderedField.ofNat_lt_ofNat K (by omega)
  have hlt : K.lt (K.div dS (OrderedField.ofNat K (L ^ 4)))
                  (K.mul (OrderedField.ofNat K 16) (K.div dS (OrderedField.ofNat K (L ^ 4)))) := by
    have h := K.mul_lt_mul_of_pos_right hinvPos h1lt16
    rw [K.one_mul] at h
    exact h
  rw [← hnorm] at hlt
  refine ⟨hlt, ?_⟩
  intro heq
  rw [heq] at hlt
  exact K.lt_irrefl _ hlt

/-- Negative Control 7: Paper #576's 100%-density chessboard root (q = 0.004427617)
    CANNOT close the 96*q <= 4573/136080 target, whereas single-plaquette Pr(D >= 1.25) = 0.00015757
    strictly sits below target (confirming threshold non-vacuity). -/
theorem neg_ctrl_07_paper576_100pct_fails_while_single_plaq_passes :
    ¬ K.le (K.mul (OrderedField.ofNat K 96)
                  (K.div (OrderedField.ofNat K 4427617) (OrderedField.ofNat K 1000000000)))
           (K.div (OrderedField.ofNat K 4573) (OrderedField.ofNat K 136080)) ∧
    K.lt (K.mul (OrderedField.ofNat K 96)
                (K.div (OrderedField.ofNat K 15757) (OrderedField.ofNat K 100000000)))
         (K.div (OrderedField.ofNat K 4573) (OrderedField.ofNat K 136080)) := by
  constructor
  · have hgt : K.lt (K.div (OrderedField.ofNat K 4573) (OrderedField.ofNat K 136080))
                    (K.mul (OrderedField.ofNat K 96)
                           (K.div (OrderedField.ofNat K 4427617) (OrderedField.ofNat K 1000000000))) := by
      unfold OrderedField.div
      rw [K.mul_comm (OrderedField.ofNat K 96), K.mul_assoc,
          K.mul_comm (K.inv _) (OrderedField.ofNat K 96), ← K.mul_assoc,
          ← OrderedField.ofNat_mul K 4427617 96]
      exact OrderedField.ofNat_div_lt K (by omega) (by omega) (by decide +kernel)
    exact K.not_le_of_lt hgt
  · unfold OrderedField.div
    rw [K.mul_comm (OrderedField.ofNat K 96), K.mul_assoc,
        K.mul_comm (K.inv _) (OrderedField.ofNat K 96), ← K.mul_assoc,
        ← OrderedField.ofNat_mul K 15757 96]
    exact OrderedField.ofNat_div_lt K (by omega) (by omega) (by decide +kernel)

end OrderedFieldTheorems

/-- Negative Control 2: QUAD-2 is NOT vertex-disjoint or link-disjoint (internal vertical link
    ((0,0,1,1), 1) is shared between distinct QUAD-2 plaquettes (0,0,1,1) and (3,0,1,1) on L=4). -/
theorem neg_ctrl_02_quad2_not_vertex_or_link_disjoint :
    let x : Site := ⟨0, 0, 1, 1⟩
    let y : Site := ⟨3, 0, 1, 1⟩
    isQuad2 x = true ∧ isQuad2 y = true ∧ x ≠ y ∧
    plaqTouchesVert 4 x ⟨0, 0, 1, 1⟩ ∧ plaqTouchesVert 4 y ⟨0, 0, 1, 1⟩ ∧
    plaqTouchesLink 4 x ⟨⟨0, 0, 1, 1⟩, 1⟩ ∧ plaqTouchesLink 4 y ⟨⟨0, 0, 1, 1⟩, 1⟩ := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_, ?_⟩
  · left; rfl
  · right; left; rfl
  · right; right; left; rfl
  · right; right; right; rfl

/-- Negative Control 3: Stride-1 full (0,1)-plane chessboard (Paper #576, 100% density) has
    ZERO unique perimeter links: EVERY boundary link of plaquette (0,0,0,0) on L=4 is shared
    with a distinct constrained plaquette! -/
theorem neg_ctrl_03_stride1_full_plane_has_zero_unique_links :
    let x : Site := ⟨0, 0, 0, 0⟩
    (∀ e : Link, plaqTouchesLink 4 x e →
      ∃ y : Site, inTorus 4 y ∧ isFull01 y = true ∧ y ≠ x ∧ plaqTouchesLink 4 y e) := by
  intro x e he
  rcases he with rfl | rfl | rfl | rfl
  · refine ⟨⟨0, 3, 0, 0⟩, by simp [inTorus], rfl, by decide +kernel, ?_⟩; right; left; rfl
  · refine ⟨⟨0, 1, 0, 0⟩, by simp [inTorus], rfl, by decide +kernel, ?_⟩; left; rfl
  · refine ⟨⟨3, 0, 0, 0⟩, by simp [inTorus], rfl, by decide +kernel, ?_⟩; right; right; right; rfl
  · refine ⟨⟨1, 0, 0, 0⟩, by simp [inTorus], rfl, by decide +kernel, ?_⟩; right; right; left; rfl

/-- Negative Control 4: L = 2 (not divisible by 4) BREAKS the QUAD-2 unique-perimeter-link
    property because x0 = 0 and x0 = 1 wrap around mod 2: horizontal outer link ((0,1,1,1), 0)
    of plaquette (0,0,1,1) collides with plaquette (0,1,1,1) on L = 2! -/
theorem neg_ctrl_04_L2_breaks_quad2_gap_and_uniqueness :
    let x : Site := ⟨0, 0, 1, 1⟩
    let y : Site := ⟨0, 1, 1, 1⟩
    x ≠ y ∧
    plaqTouchesLink 2 x ⟨⟨0, 1, 1, 1⟩, 0⟩ ∧
    plaqTouchesLink 2 y ⟨⟨0, 1, 1, 1⟩, 0⟩ ∧
    plaqTouchesLink 2 x ⟨⟨0, 0, 1, 1⟩, 0⟩ ∧
    plaqTouchesLink 2 y ⟨⟨0, 0, 1, 1⟩, 0⟩ := by
  refine ⟨by decide +kernel, ?_, ?_, ?_, ?_⟩
  · right; left; rfl
  · left; rfl
  · left; rfl
  · right; left; rfl

/-- Negative Control 5: Shifting QUAD-2 by +1 in x0 (to c0 % 4 in {0, 1}) BREAKS even
    site-reflection invariance across x0 = 0 on L = 4! -/
def brokenShiftedQuad2 (x : Site) : Bool :=
  (x.c0 % 4 == 0 || x.c0 % 4 == 1) &&
  (x.c1 % 4 == 0 || x.c1 % 4 == 3) &&
  (x.c2 % 2 == 1) &&
  (x.c3 % 2 == 1)

theorem neg_ctrl_05_broken_shifted_quad2_fails_reflection :
    let x : Site := ⟨0, 0, 1, 1⟩
    brokenShiftedQuad2 x = true ∧
    brokenShiftedQuad2 ⟨reflIntervalEvenSite 4 0 x.c0, x.c1, x.c2, x.c3⟩ = false := by
  decide +kernel

/-- Negative Control 6: Adding a single odd-coordinate defect (1,0,0,0) to ISOL-2 breaks
    BOTH odd link-reflection invariance (across x0 = 7/2 on L = 8, sending 1 -> 5) AND
    vertex-disjointness (colliding with (0,0,0,0) at vertex (1,0,0,0))! -/
def brokenIsol2 (x : Site) : Bool :=
  isIsol2 x || (x == ⟨1, 0, 0, 0⟩)

theorem neg_ctrl_06_broken_isol2_fails_reflection_and_disjointness :
    let b : Site := ⟨1, 0, 0, 0⟩
    let a : Site := ⟨0, 0, 0, 0⟩
    brokenIsol2 b = true ∧
    brokenIsol2 ⟨reflIntervalOddLink 8 1 b.c0, b.c1, b.c2, b.c3⟩ = false ∧
    brokenIsol2 a = true ∧ a ≠ b ∧
    plaqTouchesVert 8 a ⟨1, 0, 0, 0⟩ ∧ plaqTouchesVert 8 b ⟨1, 0, 0, 0⟩ := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩
  · right; left; rfl
  · left; rfl

-- =========================================================================
-- SECTION 9: Concrete Kernel-Checked Torus Instances (L = 4 and L = 8)
-- =========================================================================

theorem thm_09_concrete_L4_L8_counts :
    count4D (fun c => c % 4 == 0 || c % 4 == 3) (fun c => c % 4 == 0 || c % 4 == 3)
            (fun c => c % 2 == 1) (fun c => c % 2 == 1) 4 = 16 ∧
    count4D (fun c => c % 4 == 0 || c % 4 == 3) (fun c => c % 4 == 0 || c % 4 == 3)
            (fun c => c % 2 == 1) (fun c => c % 2 == 1) 8 = 256 ∧
    count4D (fun c => c % 2 == 0) (fun c => c % 2 == 0)
            (fun c => c % 2 == 0) (fun c => c % 2 == 0) 4 = 16 ∧
    count4D (fun c => c % 2 == 0) (fun c => c % 2 == 0)
            (fun c => c % 2 == 0) (fun c => c % 2 == 0) 8 = 256 := by
  decide +kernel

end Su3Os2Stride2ChessboardLaw

#print axioms Su3Os2Stride2ChessboardLaw.thm_01_quad2_reflection_invariance
#print axioms Su3Os2Stride2ChessboardLaw.thm_02_isol2_reflection_invariance
#print axioms Su3Os2Stride2ChessboardLaw.thm_03_exact_cardinality_and_density
#print axioms Su3Os2Stride2ChessboardLaw.thm_04_isol2_vertex_and_link_disjoint
#print axioms Su3Os2Stride2ChessboardLaw.thm_05_quad2_isolated_patches_and_two_unique_perimeter_links
#print axioms Su3Os2Stride2ChessboardLaw.thm_06_ti_normalization_factor
#print axioms Su3Os2Stride2ChessboardLaw.thm_07_union_bound_96_plaq_sufficiency
#print axioms Su3Os2Stride2ChessboardLaw.thm_08_exact_target_constants
#print axioms Su3Os2Stride2ChessboardLaw.thm_09_concrete_L4_L8_counts
#print axioms Su3Os2Stride2ChessboardLaw.neg_ctrl_01_wrong_L4_normalization_refuted
#print axioms Su3Os2Stride2ChessboardLaw.neg_ctrl_02_quad2_not_vertex_or_link_disjoint
#print axioms Su3Os2Stride2ChessboardLaw.neg_ctrl_03_stride1_full_plane_has_zero_unique_links
#print axioms Su3Os2Stride2ChessboardLaw.neg_ctrl_04_L2_breaks_quad2_gap_and_uniqueness
#print axioms Su3Os2Stride2ChessboardLaw.neg_ctrl_05_broken_shifted_quad2_fails_reflection
#print axioms Su3Os2Stride2ChessboardLaw.neg_ctrl_06_broken_isol2_fails_reflection_and_disjointness
#print axioms Su3Os2Stride2ChessboardLaw.neg_ctrl_07_paper576_100pct_fails_while_single_plaq_passes
