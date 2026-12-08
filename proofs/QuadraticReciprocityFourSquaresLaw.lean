/-
  QuadraticReciprocityFourSquaresLaw.lean
  Standalone Zero-Mathlib Lean 4 Formalization of Three Crown Jewels of Classical Number Theory:
    1. Gauss's Law of Quadratic Reciprocity (Eisenstein Lattice-Point Proof) + First & Second Supplements
    2. Fermat's Christmas Two-Square Theorem (via Euclidean Gaussian Integers Z[i] & Wilson's Theorem)
    3. Lagrange's 1770 Four-Square Theorem (via Pigeonhole & Euler Quaternion Infinite Descent)
       + Legendre's Three-Square Obstruction 4^k (8m + 7)
    4. >= 20 Broken-Model Negative Controls (neg_ctrl_*)

  Zero Mathlib imports, zero sorry, zero native_decide, zero custom axioms.
  Standard core axioms only: [propext, Classical.choice, Quot.sound].
  Spark Lean 4.36.0 compatible: no deprecated if_pos/if_neg, no recursive unfold, disjoint match arms.
-/

namespace QuadraticReciprocityFourSquares

-- ============================================================================
-- SECTION 1: Primality, Divisibility, Bezout's Identity & Modular Arithmetic
-- ============================================================================

def Prime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def OddPrime (p : Nat) : Prop :=
  Prime p ∧ p % 2 = 1

theorem prime_ge_two {p : Nat} (hp : Prime p) : 2 ≤ p := hp.1

theorem prime_pos {p : Nat} (hp : Prime p) : 0 < p := by
  have := hp.1; omega

theorem prime_ne_zero {p : Nat} (hp : Prime p) : p ≠ 0 := by
  have := hp.1; omega

theorem odd_prime_ge_three {p : Nat} (hp : OddPrime p) : 3 ≤ p := by
  have h1 := hp.1.1; have h2 := hp.2; omega

theorem nat_not_dvd_of_lt {a p : Nat} (ha : 0 < a) (hlt : a < p) : ¬ (p ∣ a) := by
  intro ⟨k, hk⟩
  cases k with
  | zero => omega
  | succ k' =>
    have : p ≤ p * (k' + 1) := Nat.le_mul_of_pos_right p (Nat.succ_pos k')
    omega

theorem gcd_eq_one_of_prime_not_dvd {p a : Nat} (hp : Prime p) (hnd : ¬ (p ∣ a)) :
    Nat.gcd a p = 1 := by
  have hd : Nat.gcd a p ∣ p := Nat.gcd_dvd_right a p
  rcases hp.2 (Nat.gcd a p) hd with h1 | hp'
  · exact h1
  · exfalso
    have hda : Nat.gcd a p ∣ a := Nat.gcd_dvd_left a p
    rw [hp'] at hda
    exact hnd hda

theorem nat_strong_ind {P : Nat → Prop} (h : ∀ n, (∀ m, m < n → P m) → P n) : ∀ n, P n := by
  intro n
  have hle : ∀ k m, m ≤ k → P m := by
    intro k
    induction k with
    | zero =>
      intro m hm
      have : m = 0 := by omega
      subst this
      exact h 0 (fun j hj => by omega)
    | succ k ih =>
      intro m hm
      exact h m (fun j hj => ih j (by omega))
  exact hle n n (Nat.le_refl n)

theorem bezout_int : ∀ b a : Nat, ∃ u v : Int, u * (a : Int) + v * (b : Int) = (Nat.gcd a b : Int) := by
  refine nat_strong_ind (P := fun b => ∀ a : Nat, ∃ u v : Int, u * (a : Int) + v * (b : Int) = (Nat.gcd a b : Int)) ?_
  intro b ih a
  cases b with
  | zero =>
    refine ⟨1, 0, ?_⟩
    simp [Nat.gcd_zero_right]
  | succ b' =>
    let b1 := b' + 1
    have hlt : a % b1 < b1 := Nat.mod_lt a (Nat.succ_pos b')
    obtain ⟨u', v', huv⟩ := ih (a % b1) hlt b1
    refine ⟨v', u' - v' * ((a / b1 : Nat) : Int), ?_⟩
    have hgcd : Nat.gcd a b1 = Nat.gcd b1 (a % b1) := by
      rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
    rw [hgcd, ← huv]
    have hdiv : (a : Int) = (b1 : Int) * ((a / b1 : Nat) : Int) + ((a % b1 : Nat) : Int) := by
      have hnat := Nat.div_add_mod a b1
      omega
    rw [hdiv]
    have h1 : v' * ((b1 : Int) * ↑(a / b1) + ↑(a % b1)) =
        v' * (b1 : Int) * ↑(a / b1) + v' * ↑(a % b1) := by
      rw [Int.mul_add, ← Int.mul_assoc]
    have h2 : (u' - v' * ↑(a / b1)) * (b1 : Int) =
        u' * (b1 : Int) - v' * ↑(a / b1) * (b1 : Int) := by
      rw [Int.sub_mul]
    have h3 : v' * (b1 : Int) * ↑(a / b1) = v' * ↑(a / b1) * (b1 : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (b1 : Int) ↑(a / b1), ← Int.mul_assoc]
    rw [h1, h2, ← h3]
    omega

theorem euclid_lemma_nat {p a b : Nat} (hp : Prime p) (hd : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases hpa : p ∣ a
  · exact Or.inl hpa
  · right
    have hgcd := gcd_eq_one_of_prime_not_dvd hp hpa
    obtain ⟨u, v, huv⟩ := bezout_int p a
    rw [hgcd] at huv
    obtain ⟨k, hk⟩ := hd
    have hmul : (b : Int) = u * ((a * b : Nat) : Int) + v * (p : Int) * (b : Int) := by
      have hb1 : (b : Int) = (u * (a : Int) + v * (p : Int)) * (b : Int) := by
        rw [huv]; simp
      calc
        (b : Int) = (u * (a : Int) + v * (p : Int)) * (b : Int) := hb1
        _ = u * (a : Int) * (b : Int) + v * (p : Int) * (b : Int) := Int.add_mul _ _ _
        _ = u * ((a * b : Nat) : Int) + v * (p : Int) * (b : Int) := by
          rw [Int.mul_assoc, Int.natCast_mul]
    have hab : ((a * b : Nat) : Int) = (p : Int) * (k : Int) := by
      rw [hk]; simp
    rw [hab] at hmul
    have hdvd_int : (p : Int) ∣ (b : Int) := by
      refine ⟨u * (k : Int) + v * (b : Int), ?_⟩
      have h1 : u * ((p : Int) * (k : Int)) = (p : Int) * (u * (k : Int)) := by
        rw [← Int.mul_assoc, Int.mul_comm u (p : Int), Int.mul_assoc]
      have h2 : v * (p : Int) * (b : Int) = (p : Int) * (v * (b : Int)) := by
        rw [Int.mul_comm v (p : Int), Int.mul_assoc]
      calc
        (b : Int) = u * ((p : Int) * (k : Int)) + v * (p : Int) * (b : Int) := hmul
        _ = (p : Int) * (u * (k : Int)) + (p : Int) * (v * (b : Int)) := by rw [h1, h2]
        _ = (p : Int) * (u * (k : Int) + v * (b : Int)) := (Int.mul_add _ _ _).symm
    exact Int.ofNat_dvd.mp hdvd_int

theorem euclid_lemma_int {p : Nat} {a b : Int} (hp : Prime p)
    (hd : (p : Int) ∣ a * b) : (p : Int) ∣ a ∨ (p : Int) ∣ b := by
  have hd_nat : p ∣ a.natAbs * b.natAbs := by
    have h1 : (p : Int) ∣ ((a * b).natAbs : Int) := Int.dvd_natAbs.mpr hd
    rw [Int.natAbs_mul] at h1
    exact Int.ofNat_dvd.mp h1
  rcases euclid_lemma_nat hp hd_nat with ha | hb
  · left
    exact Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr ha)
  · right
    exact Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr hb)

theorem prime_dvd_pow {p a k : Nat} (hp : Prime p) (hd : p ∣ a ^ k) : p ∣ a := by
  induction k with
  | zero =>
    simp at hd
    have := hp.1
    omega
  | succ k ih =>
    rw [Nat.pow_succ] at hd
    rcases euclid_lemma_nat hp hd with h1 | h2
    · exact ih h1
    · exact h2

theorem int_dvd_of_emod_eq {p : Nat} {a b : Int} (h : a % (p : Int) = b % (p : Int)) :
    (p : Int) ∣ (a - b) := by
  have ha : (p : Int) * (a / (p : Int)) + a % (p : Int) = a := Int.mul_ediv_add_emod a (p : Int)
  have hb : (p : Int) * (b / (p : Int)) + b % (p : Int) = b := Int.mul_ediv_add_emod b (p : Int)
  refine ⟨a / (p : Int) - b / (p : Int), ?_⟩
  rw [Int.mul_sub]
  omega

theorem emod_eq_of_int_dvd {p : Nat} {a b : Int} (hd : (p : Int) ∣ (a - b)) :
    a % (p : Int) = b % (p : Int) := by
  obtain ⟨k, hk⟩ := hd
  have ha : a = b + (p : Int) * k := by omega
  rw [ha, Int.add_mul_emod_self_left]

theorem nat_dvd_diff_of_mod_eq {p a b : Nat} (h : a % p = b % p) :
    (p : Int) ∣ ((a : Int) - (b : Int)) := by
  apply int_dvd_of_emod_eq
  have ha : (a : Int) % (p : Int) = ((a % p : Nat) : Int) := by omega
  have hb : (b : Int) % (p : Int) = ((b % p : Nat) : Int) := by omega
  rw [ha, hb, h]

theorem mod_eq_of_nat_dvd_diff {p a b : Nat}
    (hd : (p : Int) ∣ ((a : Int) - (b : Int))) : a % p = b % p := by
  have he := emod_eq_of_int_dvd hd
  have ha : (a : Int) % (p : Int) = ((a % p : Nat) : Int) := by omega
  have hb : (b : Int) % (p : Int) = ((b % p : Nat) : Int) := by omega
  rw [ha, hb] at he
  exact Int.ofNat.inj he

theorem mod_cancel_left {p c a b : Nat} (hp : Prime p) (hc : ¬ (p ∣ c))
    (h : (c * a) % p = (c * b) % p) : a % p = b % p := by
  have hd : (p : Int) ∣ ((c * a : Nat) : Int) - ((c * b : Nat) : Int) :=
    nat_dvd_diff_of_mod_eq h
  have hfac : ((c * a : Nat) : Int) - ((c * b : Nat) : Int) = (c : Int) * ((a : Int) - (b : Int)) := by
    simp [Int.mul_sub]
  rw [hfac] at hd
  rcases euclid_lemma_int hp hd with hpc | hab
  · exfalso; exact hc (Int.ofNat_dvd.mp hpc)
  · exact mod_eq_of_nat_dvd_diff hab

theorem mod_cancel_int {p : Nat} {c a b : Int} (hp : Prime p) (hc : ¬ ((p : Int) ∣ c))
    (h : (c * a) % (p : Int) = (c * b) % (p : Int)) : a % (p : Int) = b % (p : Int) := by
  have hd : (p : Int) ∣ (c * a - c * b) := int_dvd_of_emod_eq h
  rw [← Int.mul_sub] at hd
  rcases euclid_lemma_int hp hd with hpc | hab
  · exact absurd hpc hc
  · exact emod_eq_of_int_dvd hab

theorem mod_inv_exists {p a : Nat} (hp : Prime p) (hnd : ¬ (p ∣ a)) :
    ∃ b : Nat, 1 ≤ b ∧ b < p ∧ (a * b) % p = 1 := by
  have hgcd := gcd_eq_one_of_prime_not_dvd hp hnd
  obtain ⟨u, v, huv⟩ := bezout_int p a
  rw [hgcd] at huv
  have hp_pos : (0 : Int) < (p : Int) := by have := hp.1; omega
  have hu_nn : 0 ≤ u % (p : Int) := Int.emod_nonneg u (by omega)
  have hu_lt : u % (p : Int) < (p : Int) := Int.emod_lt_of_pos u hp_pos
  let b : Nat := (u % (p : Int)).toNat
  have hb_cast : (b : Int) = u % (p : Int) := Int.toNat_of_nonneg hu_nn
  have hb_lt : b < p := by omega
  have hprod_int : ((a * b : Nat) : Int) % (p : Int) = 1 % (p : Int) := by
    have h1 : (a : Int) * (b : Int) % (p : Int) = (a : Int) * u % (p : Int) := by
      rw [hb_cast, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    have h2 : (a : Int) * u = 1 - v * (p : Int) := by
      rw [Int.mul_comm]; omega
    have h3 : (1 - v * (p : Int)) % (p : Int) = 1 % (p : Int) := by
      have : 1 - v * (p : Int) = 1 + (p : Int) * (-v) := by
        rw [Int.mul_neg, Int.mul_comm]; omega
      rw [this, Int.add_mul_emod_self_left]
    rw [Int.natCast_mul, h1, h2, h3]
  have h1mod : (1 : Nat) % p = 1 := Nat.mod_eq_of_lt hp.1
  have hprod : (a * b) % p = 1 := by
    have hlt1 : (((a * b) % p : Nat) : Int) = ((a * b : Nat) : Int) % (p : Int) :=
      Int.natCast_emod (a * b) p
    have hlt2 : ((1 % p : Nat) : Int) = (1 : Int) % (p : Int) :=
      Int.natCast_emod 1 p
    have hEq : (((a * b) % p : Nat) : Int) = ((1 % p : Nat) : Int) := by
      rw [hlt1, hprod_int, ← hlt2]
    have hnat : (a * b) % p = 1 % p := Int.ofNat.inj hEq
    rw [hnat, h1mod]
  have hb_ge1 : 1 ≤ b := by
    by_cases hb0 : b = 0
    · rw [hb0] at hprod; simp at hprod
    · omega
  exact ⟨b, hb_ge1, hb_lt, hprod⟩

theorem mod_sq_eq_sq {p x y : Nat} (hp : Prime p) (h : (x * x) % p = (y * y) % p) :
    x % p = y % p ∨ (x + y) % p = 0 := by
  have hd : (p : Int) ∣ ((x * x : Nat) : Int) - ((y * y : Nat) : Int) :=
    nat_dvd_diff_of_mod_eq h
  have hfac : ((x * x : Nat) : Int) - ((y * y : Nat) : Int) =
      ((x : Int) - (y : Int)) * ((x : Int) + (y : Int)) := by
    simp [Int.sub_mul, Int.mul_add]
    have hxy : (x : Int) * (y : Int) = (y : Int) * (x : Int) := Int.mul_comm _ _
    omega
  rw [hfac] at hd
  rcases euclid_lemma_int hp hd with hsub | hadd
  · left; exact mod_eq_of_nat_dvd_diff hsub
  · right
    have hadd_nat : p ∣ (x + y) := Int.ofNat_dvd.mp (by simpa using hadd)
    exact Nat.mod_eq_zero_of_dvd hadd_nat

theorem mod_sq_eq_one {p x : Nat} (hp : Prime p) (h : (x * x) % p = 1) :
    x % p = 1 ∨ x % p = p - 1 := by
  have h1 : (1 * 1) % p = 1 := Nat.mod_eq_of_lt hp.1
  have hsq : (x * x) % p = (1 * 1) % p := by rw [h, h1]
  rcases mod_sq_eq_sq hp hsq with heq | hsum
  · left; rw [heq, Nat.mod_eq_of_lt hp.1]
  · right
    have hlt := Nat.mod_lt x (prime_pos hp)
    have hp2 := hp.1
    have hrem : (x % p + 1) % p = 0 := by
      have : (x % p + 1) % p = (x + 1) % p := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [this]; exact hsum
    by_cases h0 : x % p = 0
    · rw [h0] at hrem; simp [Nat.mod_eq_of_lt hp2] at hrem
    · by_cases he : x % p + 1 = p
      · omega
      · have hlt2 : x % p + 1 < p := by omega
        rw [Nat.mod_eq_of_lt hlt2] at hrem
        omega

-- ============================================================================
-- SECTION 2: Finite Products/Sums, Bijections, Fermat, Wilson & Euler
-- ============================================================================

def prodRange (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => prodRange f n * f (n + 1)

def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRange f n + f (n + 1)

def fact (n : Nat) : Nat := prodRange id n

def listProd : List Nat → Nat
  | [] => 1
  | x :: xs => x * listProd xs

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

def range1 : Nat → List Nat
  | 0 => []
  | n + 1 => range1 n ++ [n + 1]

def range0 : Nat → List Nat
  | 0 => []
  | n + 1 => range0 n ++ [n]

theorem listProd_append (l1 l2 : List Nat) :
    listProd (l1 ++ l2) = listProd l1 * listProd l2 := by
  induction l1 with
  | nil => simp [listProd]
  | cons x xs ih => simp [listProd, ih, Nat.mul_assoc]

theorem listSum_append (l1 l2 : List Nat) :
    listSum (l1 ++ l2) = listSum l1 + listSum l2 := by
  induction l1 with
  | nil => simp [listSum]
  | cons x xs ih => simp [listSum, ih, Nat.add_assoc]

theorem range1_length (n : Nat) : (range1 n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [range1, ih]

theorem mem_range1 {x n : Nat} : x ∈ range1 n ↔ 1 ≤ x ∧ x ≤ n := by
  induction n with
  | zero => simp [range1]; omega
  | succ n ih =>
    simp [range1, ih]
    omega

theorem range1_nodup (n : Nat) : (range1 n).Nodup := by
  induction n with
  | zero => simp [range1]
  | succ n ih =>
    rw [range1, List.nodup_append]
    refine ⟨ih, by simp, ?_⟩
    intro a ha b hb
    have h1 := mem_range1.mp ha
    simp at hb
    omega

theorem listProd_map_range1 (f : Nat → Nat) (n : Nat) :
    listProd ((range1 n).map f) = prodRange f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [range1, listProd_append, listProd, prodRange, ih]

theorem listSum_map_range1 (f : Nat → Nat) (n : Nat) :
    listSum ((range1 n).map f) = sumRange f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [range1, listSum_append, listSum, sumRange, ih]

theorem range0_length (n : Nat) : (range0 n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [range0, ih]

theorem mem_range0 {x n : Nat} : x ∈ range0 n ↔ x < n := by
  induction n with
  | zero => simp [range0]
  | succ n ih =>
    simp [range0, ih]
    omega

theorem range0_nodup (n : Nat) : (range0 n).Nodup := by
  induction n with
  | zero => simp [range0]
  | succ n ih =>
    rw [range0, List.nodup_append]
    refine ⟨ih, by simp, ?_⟩
    intro a ha b hb
    have h1 := mem_range0.mp ha
    simp at hb
    omega

theorem prodRange_const_mul (a : Nat) (f : Nat → Nat) (n : Nat) :
    prodRange (fun k => a * f k) n = a ^ n * prodRange f n := by
  induction n with
  | zero => simp [prodRange]
  | succ n ih =>
    simp only [prodRange, ih, Nat.pow_succ]
    calc
      a ^ n * prodRange f n * (a * f (n + 1))
          = a ^ n * (prodRange f n * (a * f (n + 1))) := Nat.mul_assoc _ _ _
      _ = a ^ n * (a * (prodRange f n * f (n + 1))) := by
          rw [← Nat.mul_assoc (prodRange f n), Nat.mul_comm (prodRange f n) a, Nat.mul_assoc]
      _ = a ^ n * a * (prodRange f n * f (n + 1)) := (Nat.mul_assoc _ _ _).symm

theorem prodRange_mod_congr {f g : Nat → Nat} {n p : Nat}
    (h : ∀ k, 1 ≤ k → k ≤ n → f k % p = g k % p) :
    prodRange f n % p = prodRange g n % p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [prodRange]
    rw [Nat.mul_mod, ih (fun k h1 h2 => h k h1 (by omega)), h (n + 1) (by omega) (by omega),
        ← Nat.mul_mod]

theorem prime_not_dvd_fact {p n : Nat} (hp : Prime p) (hn : n < p) : ¬ (p ∣ fact n) := by
  induction n with
  | zero =>
    simp [fact, prodRange]
    have := hp.1; omega
  | succ n ih =>
    simp only [fact, prodRange, id]
    intro hd
    rcases euclid_lemma_nat hp hd with h1 | h2
    · exact ih (by omega) h1
    · exact nat_not_dvd_of_lt (by omega) hn h2

theorem mem_erase_iff_of_nodup {a x : Nat} {L : List Nat} (hnd : L.Nodup) :
    x ∈ L.erase a ↔ x ≠ a ∧ x ∈ L := by
  induction L with
  | nil => simp
  | cons y ys ih =>
    have hy_nm := (List.nodup_cons.mp hnd).1
    have hys_nd := (List.nodup_cons.mp hnd).2
    by_cases hya : y = a
    · subst hya
      rw [List.erase_cons_head]
      constructor
      · intro hx
        exact ⟨fun hxa => hy_nm (hxa ▸ hx), List.mem_cons_of_mem y hx⟩
      · intro ⟨hxa, hmem⟩
        rcases List.mem_cons.mp hmem with rfl | h
        · exact absurd rfl hxa
        · exact h
    · have hne : (y == a) = false := beq_false_of_ne hya
      rw [List.erase_cons]
      simp only [hne, Bool.false_eq_true, ite_false, List.mem_cons, ih hys_nd]
      constructor
      · intro h
        rcases h with rfl | ⟨hxa, hxs⟩
        · exact ⟨hya, Or.inl rfl⟩
        · exact ⟨hxa, Or.inr hxs⟩
      · intro ⟨hxa, hmem⟩
        rcases hmem with rfl | hxs
        · exact Or.inl rfl
        · exact Or.inr ⟨hxa, hxs⟩

theorem listProd_erase {a : Nat} {L : List Nat} (h : a ∈ L) :
    listProd L = a * listProd (L.erase a) := by
  induction L with
  | nil => simp at h
  | cons x xs ih =>
    by_cases hxa : x = a
    · subst hxa
      simp [listProd, List.erase_cons_head]
    · have hmem : a ∈ xs := by
        rcases List.mem_cons.mp h with rfl | h'
        · exact absurd rfl hxa
        · exact h'
      have hne : (x == a) = false := beq_false_of_ne hxa
      rw [List.erase_cons]
      simp only [hne, Bool.false_eq_true, ite_false, listProd]
      rw [ih hmem, ← Nat.mul_assoc, Nat.mul_comm x a, Nat.mul_assoc]

theorem listSum_erase {a : Nat} {L : List Nat} (h : a ∈ L) :
    listSum L = a + listSum (L.erase a) := by
  induction L with
  | nil => simp at h
  | cons x xs ih =>
    by_cases hxa : x = a
    · subst hxa
      simp [listSum, List.erase_cons_head]
    · have hmem : a ∈ xs := by
        rcases List.mem_cons.mp h with rfl | h'
        · exact absurd rfl hxa
        · exact h'
      have hne : (x == a) = false := beq_false_of_ne hxa
      rw [List.erase_cons]
      simp only [hne, Bool.false_eq_true, ite_false, listSum]
      rw [ih hmem]; omega

theorem list_nodup_subset_perm_prod :
    ∀ L1 L2 : List Nat, L1.Nodup → L2.Nodup → L1.length = L2.length →
      (∀ x, x ∈ L1 → x ∈ L2) → listProd L1 = listProd L2 := by
  intro L1
  induction L1 with
  | nil =>
    intro L2 _ _ hlen _
    cases L2 with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a t ih =>
    intro L2 hnd1 hnd2 hlen hsub
    have ha_nmem : a ∉ t := (List.nodup_cons.mp hnd1).1
    have ht_nd : t.Nodup := (List.nodup_cons.mp hnd1).2
    have ha_in2 : a ∈ L2 := hsub a (List.mem_cons_self ..)
    have hlen' : t.length = (L2.erase a).length := by
      have he := List.length_erase_of_mem ha_in2
      simp only [List.length_cons] at hlen
      omega
    have hnd2' : (L2.erase a).Nodup := hnd2.erase a
    have hsub' : ∀ x, x ∈ t → x ∈ L2.erase a := by
      intro x hxt
      have hne : x ≠ a := fun hxa => ha_nmem (hxa ▸ hxt)
      exact (mem_erase_iff_of_nodup hnd2).mpr ⟨hne, hsub x (List.mem_cons_of_mem a hxt)⟩
    rw [listProd_erase ha_in2, listProd, ih (L2.erase a) ht_nd hnd2' hlen' hsub']

theorem list_nodup_subset_perm_sum :
    ∀ L1 L2 : List Nat, L1.Nodup → L2.Nodup → L1.length = L2.length →
      (∀ x, x ∈ L1 → x ∈ L2) → listSum L1 = listSum L2 := by
  intro L1
  induction L1 with
  | nil =>
    intro L2 _ _ hlen _
    cases L2 with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a t ih =>
    intro L2 hnd1 hnd2 hlen hsub
    have ha_nmem : a ∉ t := (List.nodup_cons.mp hnd1).1
    have ht_nd : t.Nodup := (List.nodup_cons.mp hnd1).2
    have ha_in2 : a ∈ L2 := hsub a (List.mem_cons_self ..)
    have hlen' : t.length = (L2.erase a).length := by
      have he := List.length_erase_of_mem ha_in2
      simp only [List.length_cons] at hlen
      omega
    have hnd2' : (L2.erase a).Nodup := hnd2.erase a
    have hsub' : ∀ x, x ∈ t → x ∈ L2.erase a := by
      intro x hxt
      have hne : x ≠ a := fun hxa => ha_nmem (hxa ▸ hxt)
      exact (mem_erase_iff_of_nodup hnd2).mpr ⟨hne, hsub x (List.mem_cons_of_mem a hxt)⟩
    rw [listSum_erase ha_in2, listSum, ih (L2.erase a) ht_nd hnd2' hlen' hsub']

theorem nodup_map_of_inj {f : Nat → Nat} {L : List Nat} (hnd : L.Nodup)
    (hinj : ∀ x y, x ∈ L → y ∈ L → f x = f y → x = y) : (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have ha_nm := (List.nodup_cons.mp hnd).1
    have ht_nd := (List.nodup_cons.mp hnd).2
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih ht_nd (fun x y hx hy h => hinj x y (List.mem_cons_of_mem a hx) (List.mem_cons_of_mem a hy) h)⟩
    intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨b, hbt, hfb⟩ := hmem
    have hba : b = a := hinj b a (List.mem_cons_of_mem a hbt) (List.mem_cons_self ..) hfb
    exact ha_nm (hba ▸ hbt)

theorem fermat_little_theorem {p a : Nat} (hp : Prime p) (hnd : ¬ (p ∣ a)) :
    a ^ (p - 1) % p = 1 := by
  let f : Nat → Nat := fun k => (a * k) % p
  have hmem : ∀ x, x ∈ (range1 (p - 1)).map f → x ∈ range1 (p - 1) := by
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    have hk' := mem_range1.mp hk
    have hlt : f k < p := Nat.mod_lt (a * k) (prime_pos hp)
    have hne0 : f k ≠ 0 := by
      intro h0
      have hd : p ∣ a * k := Nat.dvd_of_mod_eq_zero h0
      rcases euclid_lemma_nat hp hd with ha | hpk
      · exact hnd ha
      · exact nat_not_dvd_of_lt (by omega) (by omega) hpk
    exact mem_range1.mpr ⟨by omega, by omega⟩
  have hinj : ∀ x y, x ∈ range1 (p - 1) → y ∈ range1 (p - 1) → f x = f y → x = y := by
    intro x y hx hy hxy
    have hx' := mem_range1.mp hx
    have hy' := mem_range1.mp hy
    have hmod := mod_cancel_left hp hnd hxy
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
    exact hmod
  have hnd_map := nodup_map_of_inj (range1_nodup (p - 1)) hinj
  have hprod_eq : listProd ((range1 (p - 1)).map f) = listProd (range1 (p - 1)) :=
    list_nodup_subset_perm_prod _ _ hnd_map (range1_nodup (p - 1))
      (by simp [range1_length]) hmem
  have h1 : prodRange f (p - 1) = fact (p - 1) := by
    rw [← listProd_map_range1, hprod_eq]
    have h2 := listProd_map_range1 id (p - 1)
    simp at h2
    exact h2
  have h2 : prodRange f (p - 1) % p = prodRange (fun k => a * id k) (p - 1) % p := by
    apply prodRange_mod_congr
    intro k _ _
    exact Nat.mod_mod _ _
  rw [h1, prodRange_const_mul a id (p - 1)] at h2
  have h3 : (fact (p - 1) * a ^ (p - 1)) % p = (fact (p - 1) * 1) % p := by
    rw [Nat.mul_comm, Nat.mul_one]
    exact h2.symm
  have hnd_fact : ¬ (p ∣ fact (p - 1)) := prime_not_dvd_fact hp (by have := hp.1; omega)
  have hres := mod_cancel_left hp hnd_fact h3
  rw [Nat.mod_eq_of_lt hp.1] at hres
  exact hres

theorem prod_pairing_mod {p c : Nat} (σ : Nat → Nat) :
    ∀ n : Nat, ∀ L : List Nat, L.length = 2 * n → L.Nodup →
      (∀ x, x ∈ L → σ x ∈ L) →
      (∀ x, x ∈ L → σ (σ x) = x) →
      (∀ x, x ∈ L → σ x ≠ x) →
      (∀ x, x ∈ L → (x * σ x) % p = c % p) →
      listProd L % p = c ^ n % p := by
  intro n
  induction n with
  | zero =>
    intro L hlen _ _ _ _ _
    cases L with
    | nil => simp [listProd]
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro L hlen hnd hcl hinv hnofix hmul
    cases L with
    | nil => simp at hlen
    | cons a t =>
      have ha_mem : a ∈ a :: t := List.mem_cons_self ..
      have hnd_a : a ∉ t := (List.nodup_cons.mp hnd).1
      have hnd_t : t.Nodup := (List.nodup_cons.mp hnd).2
      have hsig_in : σ a ∈ a :: t := hcl a ha_mem
      have hsig_ne : σ a ≠ a := hnofix a ha_mem
      have hsig_t : σ a ∈ t := by
        rcases List.mem_cons.mp hsig_in with h | h
        · exact absurd h hsig_ne
        · exact h
      let L' := t.erase (σ a)
      have hlen' : L'.length = 2 * n := by
        have he : (t.erase (σ a)).length = t.length - 1 := List.length_erase_of_mem hsig_t
        have hlt_pos : 0 < t.length := List.length_pos_of_mem hsig_t
        simp only [List.length_cons] at hlen
        show (t.erase (σ a)).length = 2 * n
        omega
      have hnd' : L'.Nodup := hnd_t.erase (σ a)
      have hcl' : ∀ x, x ∈ L' → σ x ∈ L' := by
        intro x hx
        have hxt_both := (mem_erase_iff_of_nodup hnd_t).mp hx
        have hx_ne_sa : x ≠ σ a := hxt_both.1
        have hxt : x ∈ t := hxt_both.2
        have hx_all : x ∈ a :: t := List.mem_cons_of_mem a hxt
        have hx_ne_a : x ≠ a := fun h => hnd_a (h ▸ hxt)
        have hsx_all : σ x ∈ a :: t := hcl x hx_all
        have hsx_ne_a : σ x ≠ a := by
          intro h
          have : x = σ a := by rw [← hinv x hx_all, h]
          exact hx_ne_sa this
        have hsx_ne_sa : σ x ≠ σ a := by
          intro h
          have : x = a := by rw [← hinv x hx_all, h, hinv a ha_mem]
          exact hx_ne_a this
        have hsx_t : σ x ∈ t := by
          rcases List.mem_cons.mp hsx_all with h | h
          · exact absurd h hsx_ne_a
          · exact h
        exact (mem_erase_iff_of_nodup hnd_t).mpr ⟨hsx_ne_sa, hsx_t⟩
      have hinv' : ∀ x, x ∈ L' → σ (σ x) = x := fun x hx =>
        hinv x (List.mem_cons_of_mem a ((mem_erase_iff_of_nodup hnd_t).mp hx).2)
      have hnofix' : ∀ x, x ∈ L' → σ x ≠ x := fun x hx =>
        hnofix x (List.mem_cons_of_mem a ((mem_erase_iff_of_nodup hnd_t).mp hx).2)
      have hmul' : ∀ x, x ∈ L' → (x * σ x) % p = c % p := fun x hx =>
        hmul x (List.mem_cons_of_mem a ((mem_erase_iff_of_nodup hnd_t).mp hx).2)
      have hprod_t : listProd t = σ a * listProd L' := listProd_erase hsig_t
      have hprod_L : listProd (a :: t) = (a * σ a) * listProd L' := by
        simp only [listProd, hprod_t, Nat.mul_assoc]
      rw [hprod_L, Nat.mul_mod, hmul a ha_mem, ih L' hlen' hnd' hcl' hinv' hnofix' hmul',
          ← Nat.mul_mod, Nat.mul_comm c (c ^ n), ← Nat.pow_succ]

noncomputable def modInv (p a : Nat) : Nat :=
  @dite _ (Prime p ∧ ¬ (p ∣ a)) (Classical.propDecidable _)
    (fun h => Classical.choose (mod_inv_exists h.1 h.2))
    (fun _ => 0)

theorem modInv_spec {p a : Nat} (hp : Prime p) (hnd : ¬ (p ∣ a)) :
    1 ≤ modInv p a ∧ modInv p a < p ∧ (a * modInv p a) % p = 1 := by
  have h : Prime p ∧ ¬ (p ∣ a) := ⟨hp, hnd⟩
  unfold modInv
  simp only [h]
  exact Classical.choose_spec (mod_inv_exists hp hnd)

theorem modInv_unique {p a b : Nat} (hp : Prime p) (hnd : ¬ (p ∣ a))
    (hbp : b < p) (hm : (a * b) % p = 1) : modInv p a = b := by
  have hs := modInv_spec hp hnd
  have heq : (a * modInv p a) % p = (a * b) % p := by rw [hs.2.2, hm]
  have hc := mod_cancel_left hp hnd heq
  rw [Nat.mod_eq_of_lt hs.2.1, Nat.mod_eq_of_lt hbp] at hc
  exact hc

theorem wilson_theorem {p : Nat} (hp : Prime p) : fact (p - 1) % p = p - 1 := by
  by_cases hp2 : p = 2
  · subst hp2; decide
  · have hp_ge3 : 3 ≤ p := by have := hp.1; omega
    have hp_odd : p % 2 = 1 := by
      by_cases he : p % 2 = 0
      · have hd2 : 2 ∣ p := Nat.dvd_of_mod_eq_zero he
        rcases hp.2 2 hd2 with h | h <;> omega
      · omega
    let L := (range1 (p - 2)).erase 1
    have h1_in : 1 ∈ range1 (p - 2) := mem_range1.mpr ⟨by omega, by omega⟩
    have hlen : L.length = 2 * ((p - 3) / 2) := by
      have he : ((range1 (p - 2)).erase 1).length = (range1 (p - 2)).length - 1 :=
        List.length_erase_of_mem h1_in
      rw [range1_length] at he
      show ((range1 (p - 2)).erase 1).length = 2 * ((p - 3) / 2)
      omega
    have hnd : L.Nodup := (range1_nodup (p - 2)).erase 1
    have hmem_L : ∀ x, x ∈ L ↔ 2 ≤ x ∧ x ≤ p - 2 := by
      intro x
      constructor
      · intro hx
        have h1 := (mem_erase_iff_of_nodup (range1_nodup (p - 2))).mp hx
        have h2 := mem_range1.mp h1.2
        omega
      · intro ⟨h1, h2⟩
        exact (mem_erase_iff_of_nodup (range1_nodup (p - 2))).mpr
          ⟨by omega, mem_range1.mpr ⟨by omega, h2⟩⟩
    have hnd_x : ∀ x, x ∈ L → ¬ (p ∣ x) := by
      intro x hx
      have ⟨h1, h2⟩ := (hmem_L x).mp hx
      exact nat_not_dvd_of_lt (by omega) (by omega)
    have hcl : ∀ x, x ∈ L → modInv p x ∈ L := by
      intro x hx
      have ⟨h1, h2⟩ := (hmem_L x).mp hx
      have hs := modInv_spec hp (hnd_x x hx)
      apply (hmem_L (modInv p x)).mpr
      have hne1 : modInv p x ≠ 1 := by
        intro h
        have hm := hs.2.2
        rw [h, Nat.mul_one, Nat.mod_eq_of_lt (by omega)] at hm
        omega
      have hnepm1 : modInv p x ≠ p - 1 := by
        intro h
        have hm := hs.2.2
        rw [h] at hm
        have h1' : (x * (p - 1) + x) % p = (1 + x) % p := by
          rw [Nat.add_mod, hm, Nat.add_mod 1 x, Nat.mod_eq_of_lt hp.1]
        have h2' : x * (p - 1) + x = x * p := by
          have : p = (p - 1) + 1 := by omega
          conv => rhs; rw [this, Nat.mul_add, Nat.mul_one]
        rw [h2', Nat.mul_mod_left] at h1'
        have hlt : 1 + x < p := by omega
        rw [Nat.mod_eq_of_lt hlt] at h1'
        omega
      omega
    have hinv : ∀ x, x ∈ L → modInv p (modInv p x) = x := by
      intro x hx
      have ⟨h1, h2⟩ := (hmem_L x).mp hx
      have hs := modInv_spec hp (hnd_x x hx)
      have hsx := hcl x hx
      have hm : (modInv p x * x) % p = 1 := by rw [Nat.mul_comm]; exact hs.2.2
      exact modInv_unique hp (hnd_x (modInv p x) hsx) (by omega) hm
    have hnofix : ∀ x, x ∈ L → modInv p x ≠ x := by
      intro x hx hfix
      have ⟨h1, h2⟩ := (hmem_L x).mp hx
      have hs := modInv_spec hp (hnd_x x hx)
      have hsq : (x * x) % p = 1 := by
        have hm := hs.2.2; rw [hfix] at hm; exact hm
      rcases mod_sq_eq_one hp hsq with h | h
      · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
    have hmul : ∀ x, x ∈ L → (x * modInv p x) % p = 1 % p := by
      intro x hx
      rw [(modInv_spec hp (hnd_x x hx)).2.2, Nat.mod_eq_of_lt hp.1]
    have hL_mod : listProd L % p = 1 % p := by
      have hres := prod_pairing_mod (modInv p) ((p - 3) / 2) L hlen hnd hcl hinv hnofix hmul
      simpa using hres
    have hfact_eq : fact (p - 1) = listProd L * (p - 1) := by
      have hpm1 : p - 1 = (p - 2) + 1 := by omega
      have h1 : fact (p - 1) = fact (p - 2) * (p - 1) := by
        rw [hpm1]; rfl
      have h2 : fact (p - 2) = listProd (range1 (p - 2)) := by
        have hm := listProd_map_range1 id (p - 2)
        simp at hm
        exact hm.symm
      have h3 : listProd (range1 (p - 2)) = 1 * listProd L := listProd_erase h1_in
      rw [h1, h2, h3, Nat.one_mul]
    rw [hfact_eq, Nat.mul_mod, hL_mod, ← Nat.mul_mod, Nat.one_mul, Nat.mod_eq_of_lt (by omega)]

def IsQuadRes (a p : Nat) : Prop :=
  ∃ x : Nat, (x * x) % p = a % p

theorem euler_criterion_forward {p a : Nat} (hp : OddPrime p) (hnd : ¬ (p ∣ a))
    (hqr : IsQuadRes a p) : a ^ ((p - 1) / 2) % p = 1 := by
  obtain ⟨x, hx⟩ := hqr
  have hndx : ¬ (p ∣ x) := by
    intro hdx
    have h0 : (x * x) % p = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hdx (Nat.dvd_mul_right x x))
    rw [h0] at hx
    exact hnd (Nat.dvd_of_mod_eq_zero hx.symm)
  have hpow_eq : a ^ ((p - 1) / 2) % p = (x * x) ^ ((p - 1) / 2) % p := by
    induction ((p - 1) / 2) with
    | zero => rfl
    | succ k ih =>
      rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ih, ← hx, ← Nat.mul_mod]
  have h2 : (x * x) ^ ((p - 1) / 2) = x ^ (p - 1) := by
    have hsq : x * x = x ^ 2 := by rw [Nat.pow_two]
    rw [hsq, ← Nat.pow_mul]
    have he : 2 * ((p - 1) / 2) = p - 1 := by have := hp.2; have := hp.1.1; omega
    rw [he]
  rw [hpow_eq, h2]
  exact fermat_little_theorem hp.1 hndx

theorem euler_criterion_nonres_forward {p a : Nat} (hp : OddPrime p) (hnd : ¬ (p ∣ a))
    (hnqr : ¬ IsQuadRes a p) : a ^ ((p - 1) / 2) % p = p - 1 := by
  let L := range1 (p - 1)
  have hlen : L.length = 2 * ((p - 1) / 2) := by
    rw [range1_length]; have := hp.2; have := hp.1.1; omega
  have hndL : L.Nodup := range1_nodup (p - 1)
  let σ : Nat → Nat := fun x => (a * modInv p x) % p
  have hnd_x : ∀ x, x ∈ L → ¬ (p ∣ x) := by
    intro x hx
    have ⟨h1, h2⟩ := mem_range1.mp hx
    exact nat_not_dvd_of_lt (by omega) (by omega)
  have hmul : ∀ x, x ∈ L → (x * σ x) % p = a % p := by
    intro x hx
    have hs := modInv_spec hp.1 (hnd_x x hx)
    calc
      (x * ((a * modInv p x) % p)) % p = (x * (a * modInv p x)) % p := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = (a * (x * modInv p x)) % p := by
        rw [← Nat.mul_assoc, Nat.mul_comm x a, Nat.mul_assoc]
      _ = (a % p * ((x * modInv p x) % p)) % p := Nat.mul_mod _ _ _
      _ = (a % p * 1) % p := by rw [hs.2.2]
      _ = a % p := by rw [Nat.mul_one, Nat.mod_mod]
  have hcl : ∀ x, x ∈ L → σ x ∈ L := by
    intro x hx
    have hlt : σ x < p := Nat.mod_lt _ (prime_pos hp.1)
    have hne0 : σ x ≠ 0 := by
      intro h0
      have hm := hmul x hx
      rw [h0, Nat.mul_zero, Nat.zero_mod] at hm
      exact hnd (Nat.dvd_of_mod_eq_zero hm.symm)
    exact mem_range1.mpr ⟨by omega, by omega⟩
  have hinv : ∀ x, x ∈ L → σ (σ x) = x := by
    intro x hx
    have ⟨h1, h2⟩ := mem_range1.mp hx
    have hsx := hcl x hx
    have h1' := hmul x hx
    have h2' := hmul (σ x) hsx
    have heq : (σ x * σ (σ x)) % p = (σ x * x) % p := by
      rw [h2', Nat.mul_comm, h1']
    have hc := mod_cancel_left hp.1 (hnd_x (σ x) hsx) heq
    have hss := mem_range1.mp (hcl (σ x) hsx)
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hc
    exact hc
  have hnofix : ∀ x, x ∈ L → σ x ≠ x := by
    intro x hx hfix
    have hm := hmul x hx
    rw [hfix] at hm
    exact hnqr ⟨x, hm⟩
  have hpair := prod_pairing_mod σ ((p - 1) / 2) L hlen hndL hcl hinv hnofix hmul
  have hL_fact : listProd L = fact (p - 1) := by
    have hm := listProd_map_range1 id (p - 1)
    simp at hm; exact hm
  rw [hL_fact, wilson_theorem hp.1] at hpair
  exact hpair.symm

theorem euler_criterion {p a : Nat} (hp : OddPrime p) (hnd : ¬ (p ∣ a)) :
    IsQuadRes a p ↔ a ^ ((p - 1) / 2) % p = 1 := by
  constructor
  · exact euler_criterion_forward hp hnd
  · intro hpow
    by_cases hqr : IsQuadRes a p
    · exact hqr
    · exfalso
      have hnr := euler_criterion_nonres_forward hp hnd hqr
      have hp3 := odd_prime_ge_three hp
      omega

theorem euler_criterion_nonres {p a : Nat} (hp : OddPrime p) (hnd : ¬ (p ∣ a)) :
    ¬ IsQuadRes a p ↔ a ^ ((p - 1) / 2) % p = p - 1 := by
  constructor
  · exact euler_criterion_nonres_forward hp hnd
  · intro hpow hqr
    have h1 := euler_criterion_forward hp hnd hqr
    have hp3 := odd_prime_ge_three hp
    omega

def legendre (a : Int) (p : Nat) : Int :=
  if (p : Int) ∣ a then 0
  else if ((a % (p : Int)).toNat ^ ((p - 1) / 2)) % p = 1 then 1
  else -1

theorem legendre_nat_eq {a p : Nat} (hnd : ¬ (p ∣ a)) :
    legendre (a : Int) p = if a ^ ((p - 1) / 2) % p = 1 then 1 else -1 := by
  have hnd_i : ¬ ((p : Int) ∣ (a : Int)) := fun h => hnd (Int.ofNat_dvd.mp h)
  have hmod : ((a : Int) % (p : Int)).toNat = a % p := by omega
  have hpow : (a % p) ^ ((p - 1) / 2) % p = a ^ ((p - 1) / 2) % p := by
    induction ((p - 1) / 2) with
    | zero => rfl
    | succ k ih =>
      rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ih, Nat.mod_mod, ← Nat.mul_mod]
  simp only [legendre, hnd_i, ite_false, hmod, hpow]

theorem legendre_eq_one_iff {a p : Nat} (hp : OddPrime p) (hnd : ¬ (p ∣ a)) :
    legendre (a : Int) p = 1 ↔ IsQuadRes a p := by
  rw [legendre_nat_eq hnd, euler_criterion hp hnd]
  split
  · rename_i h; exact ⟨fun _ => h, fun _ => rfl⟩
  · rename_i h; exact ⟨fun h1 => by omega, fun h2 => absurd h2 h⟩

theorem legendre_eq_neg_one_iff {a p : Nat} (hp : OddPrime p) (hnd : ¬ (p ∣ a)) :
    legendre (a : Int) p = -1 ↔ ¬ IsQuadRes a p := by
  rw [legendre_nat_eq hnd, euler_criterion hp hnd]
  split
  · rename_i h; exact ⟨fun h1 => by omega, fun h2 => absurd h h2⟩
  · rename_i h; exact ⟨fun _ => h, fun _ => rfl⟩

theorem legendre_congr_pow {a p : Nat} (hp : OddPrime p) (hnd : ¬ (p ∣ a)) :
    (p : Int) ∣ ((a ^ ((p - 1) / 2) : Nat) : Int) - legendre (a : Int) p := by
  by_cases hqr : IsQuadRes a p
  · have h1 := euler_criterion_forward hp hnd hqr
    have hl := (legendre_eq_one_iff hp hnd).mpr hqr
    rw [hl]
    exact nat_dvd_diff_of_mod_eq (by rw [h1, Nat.mod_eq_of_lt hp.1.1])
  · have h1 := euler_criterion_nonres_forward hp hnd hqr
    have hl := (legendre_eq_neg_one_iff hp hnd).mpr hqr
    rw [hl]
    have hd := nat_dvd_diff_of_mod_eq (a := a ^ ((p - 1) / 2)) (b := p - 1)
      (by rw [h1, Nat.mod_eq_of_lt (by have := hp.1.1; omega)])
    obtain ⟨k, hk⟩ := hd
    refine ⟨k + 1, ?_⟩
    have hp1 := hp.1.1
    have : (((a ^ ((p - 1) / 2) : Nat) : Int) - (-1 : Int)) =
        (((a ^ ((p - 1) / 2) : Nat) : Int) - ((p - 1 : Nat) : Int)) + (p : Int) := by omega
    rw [this, hk, Int.mul_add, Int.mul_one]

theorem legendre_eq_of_congr_sign {a p : Nat} {s : Int} (hp : OddPrime p) (hnd : ¬ (p ∣ a))
    (hs : s = 1 ∨ s = -1) (hd : (p : Int) ∣ ((a ^ ((p - 1) / 2) : Nat) : Int) - s) :
    legendre (a : Int) p = s := by
  have hl := legendre_congr_pow hp hnd
  have hdiff : (p : Int) ∣ (legendre (a : Int) p - s) := by
    have : legendre (a : Int) p - s =
        (((a ^ ((p - 1) / 2) : Nat) : Int) - s) -
        (((a ^ ((p - 1) / 2) : Nat) : Int) - legendre (a : Int) p) := by omega
    rw [this]
    exact Int.dvd_sub hd hl
  have hlv : legendre (a : Int) p = 1 ∨ legendre (a : Int) p = -1 := by
    rw [legendre_nat_eq hnd]; split <;> simp
  have hp3 := odd_prime_ge_three hp
  rcases hlv with h1 | h1 <;> rcases hs with h2 | h2
  · rw [h1, h2]
  · exfalso
    rw [h1, h2] at hdiff
    have : p ∣ 2 := Int.ofNat_dvd.mp (by simpa using hdiff)
    have : p ≤ 2 := Nat.le_of_dvd (by decide) this
    omega
  · exfalso
    rw [h1, h2] at hdiff
    have hpos : (p : Int) ∣ (2 : Int) := by
      have : (2 : Int) = -((-1 : Int) - 1) := by decide
      rw [this]; exact Int.dvd_neg.mpr hdiff
    have : p ∣ 2 := Int.ofNat_dvd.mp hpos
    have : p ≤ 2 := Nat.le_of_dvd (by decide) this
    omega
  · rw [h1, h2]

theorem neg_one_pow_emod_eq (k : Nat) :
    ((-1 : Int) ^ k = 1 ∧ k % 2 = 0) ∨ ((-1 : Int) ^ k = -1 ∧ k % 2 = 1) := by
  induction k with
  | zero => left; simp
  | succ k ih =>
    rcases ih with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · right; rw [Int.pow_succ, h1]; exact ⟨by decide, by omega⟩
    · left; rw [Int.pow_succ, h1]; exact ⟨by decide, by omega⟩

theorem neg_one_pow_eq_of_mod2_eq {m n : Nat} (h : m % 2 = n % 2) :
    ((-1 : Int) ^ m) = ((-1 : Int) ^ n) := by
  rcases neg_one_pow_emod_eq m with ⟨h1, hm⟩ | ⟨h1, hm⟩ <;>
  rcases neg_one_pow_emod_eq n with ⟨h2, hn⟩ | ⟨h2, hn⟩ <;>
  omega

theorem legendre_mul_nat {a b p : Nat} (hp : OddPrime p) (ha : ¬ (p ∣ a)) (hb : ¬ (p ∣ b)) :
    legendre ((a * b : Nat) : Int) p = legendre (a : Int) p * legendre (b : Int) p := by
  have hab : ¬ (p ∣ a * b) := fun h => by
    rcases euclid_lemma_nat hp.1 h with h1 | h2
    · exact ha h1
    · exact hb h2
  have hla := legendre_congr_pow hp ha
  have hlb := legendre_congr_pow hp hb
  have hsa : legendre (a : Int) p = 1 ∨ legendre (a : Int) p = -1 := by
    rw [legendre_nat_eq ha]; split <;> simp
  have hsb : legendre (b : Int) p = 1 ∨ legendre (b : Int) p = -1 := by
    rw [legendre_nat_eq hb]; split <;> simp
  have hsab : legendre (a : Int) p * legendre (b : Int) p = 1 ∨
      legendre (a : Int) p * legendre (b : Int) p = -1 := by
    rcases hsa with h1 | h1 <;> rcases hsb with h2 | h2 <;> simp [h1, h2]
  apply legendre_eq_of_congr_sign hp hab hsab
  have hpow : (((a * b) ^ ((p - 1) / 2) : Nat) : Int) =
      ((a ^ ((p - 1) / 2) : Nat) : Int) * ((b ^ ((p - 1) / 2) : Nat) : Int) := by
    rw [Nat.mul_pow]; simp
  rw [hpow]
  obtain ⟨ka, hka⟩ := hla
  obtain ⟨kb, hkb⟩ := hlb
  have ha_eq : ((a ^ ((p - 1) / 2) : Nat) : Int) = legendre (a : Int) p + (p : Int) * ka := by omega
  have hb_eq : ((b ^ ((p - 1) / 2) : Nat) : Int) = legendre (b : Int) p + (p : Int) * kb := by omega
  rw [ha_eq, hb_eq]
  refine ⟨legendre (a : Int) p * kb + ka * legendre (b : Int) p + (p : Int) * ka * kb, ?_⟩
  rw [Int.add_mul, Int.mul_add, Int.mul_add]
  have t1 : legendre (a : Int) p * ((p : Int) * kb) = (p : Int) * (legendre (a : Int) p * kb) := by
    rw [← Int.mul_assoc, Int.mul_comm (legendre (a : Int) p) (p : Int), Int.mul_assoc]
  have t2 : (p : Int) * ka * legendre (b : Int) p = (p : Int) * (ka * legendre (b : Int) p) := by
    rw [Int.mul_assoc]
  have t3 : (p : Int) * ka * ((p : Int) * kb) = (p : Int) * ((p : Int) * ka * kb) := by
    rw [Int.mul_assoc (p : Int) ka, ← Int.mul_assoc ka (p : Int) kb,
        Int.mul_comm ka (p : Int), Int.mul_assoc (p : Int) ka kb]
  rw [t1, t2, t3, Int.mul_add, Int.mul_add]
  omega

theorem legendre_neg_one_eq_pm1 {p : Nat} (hp : OddPrime p) :
    legendre (-1) p = legendre ((p - 1 : Nat) : Int) p := by
  have hp3 := odd_prime_ge_three hp
  have hnd : ¬ ((p : Int) ∣ (-1 : Int)) := by
    intro ⟨k, hk⟩
    have : p ∣ 1 := Int.ofNat_dvd.mp ⟨-k, by rw [Int.mul_neg]; omega⟩
    have : p ≤ 1 := Nat.le_of_dvd (by decide) this
    omega
  have hnd_pm1 : ¬ (p ∣ (p - 1)) := nat_not_dvd_of_lt (by omega) (by omega)
  have hnd_i : ¬ ((p : Int) ∣ ((p - 1 : Nat) : Int)) := fun h => hnd_pm1 (Int.ofNat_dvd.mp h)
  have hmod1 : ((-1 : Int) % (p : Int)).toNat = p - 1 := by
    have : (-1 : Int) % (p : Int) = ((p - 1 : Nat) : Int) := by
      have : (-1 : Int) = (p : Int) * (-1) + ((p - 1 : Nat) : Int) := by omega
      rw [this, Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [this]; omega
  have hmod2 : (((p - 1 : Nat) : Int) % (p : Int)).toNat = p - 1 := by
    rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
  simp only [legendre, hnd, hnd_i, ite_false, hmod1, hmod2]

theorem first_supplement_neg_one {p : Nat} (hp : OddPrime p) :
    legendre (-1) p = (-1 : Int) ^ ((p - 1) / 2) := by
  have hp3 := odd_prime_ge_three hp
  have hnd_pm1 : ¬ (p ∣ (p - 1)) := nat_not_dvd_of_lt (by omega) (by omega)
  rw [legendre_neg_one_eq_pm1 hp]
  apply legendre_eq_of_congr_sign hp hnd_pm1
  · rcases neg_one_pow_emod_eq ((p - 1) / 2) with ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr h
  · have hstep : ∀ k : Nat, (p : Int) ∣ ((((p - 1) ^ k : Nat) : Int) - (-1 : Int) ^ k) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        obtain ⟨q, hq⟩ := ih
        have hbase : ((p - 1 : Nat) : Int) = (p : Int) - 1 := by omega
        have hcast : (((p - 1) ^ (k + 1) : Nat) : Int) = (((p - 1) ^ k : Nat) : Int) * ((p - 1 : Nat) : Int) := by
          rw [Nat.pow_succ]; simp
        rw [hcast, Int.pow_succ, hbase]
        have hprev : (((p - 1) ^ k : Nat) : Int) = (-1 : Int) ^ k + (p : Int) * q := by omega
        rw [hprev]
        refine ⟨(-1 : Int) ^ k + q * ((p : Int) - 1), ?_⟩
        rw [Int.add_mul, Int.mul_sub, Int.mul_one, Int.mul_add, ← Int.mul_assoc,
            Int.mul_comm ((-1 : Int) ^ k) (p : Int), Int.mul_assoc]
        omega
    exact hstep ((p - 1) / 2)

theorem first_supplement_iff {p : Nat} (hp : OddPrime p) :
    IsQuadRes (p - 1) p ↔ p % 4 = 1 := by
  have hp3 := odd_prime_ge_three hp
  have hnd : ¬ (p ∣ p - 1) := nat_not_dvd_of_lt (by omega) (by omega)
  rw [← legendre_eq_one_iff hp hnd, ← legendre_neg_one_eq_pm1 hp, first_supplement_neg_one hp]
  have hp_odd := hp.2
  rcases neg_one_pow_emod_eq ((p - 1) / 2) with ⟨hpow, hev⟩ | ⟨hpow, hodd⟩
  · rw [hpow]; exact ⟨fun _ => by omega, fun _ => rfl⟩
  · rw [hpow]; exact ⟨fun h => by omega, fun h => by omega⟩

-- ============================================================================
-- SECTION 3: Gauss's Lemma, Eisenstein Parity, Rectangle Bijection & QR
-- ============================================================================

def gaussMu (a p : Nat) : Nat :=
  sumRange (fun k => if (k * a) % p > (p - 1) / 2 then 1 else 0) ((p - 1) / 2)

def eisensteinSum (a p : Nat) : Nat :=
  sumRange (fun k => (k * a) / p) ((p - 1) / 2)

theorem gauss_lemma_prod_step {a p : Nat} (hp : OddPrime p) :
    ∀ n : Nat,
      (p : Int) ∣
        ((prodRange (fun k => if (k * a) % p > (p - 1) / 2 then p - (k * a) % p else (k * a) % p) n : Nat) : Int) -
        (-1 : Int) ^ (sumRange (fun k => if (k * a) % p > (p - 1) / 2 then 1 else 0) n) *
          ((a ^ n * fact n : Nat) : Int) := by
  intro n
  induction n with
  | zero =>
    simp [prodRange, sumRange, fact]
  | succ n ih =>
    let s := fun k => if (k * a) % p > (p - 1) / 2 then p - (k * a) % p else (k * a) % p
    let ind := fun k => if (k * a) % p > (p - 1) / 2 then 1 else 0
    have hstep : (p : Int) ∣ ((s (n + 1) : Nat) : Int) - (-1 : Int) ^ (ind (n + 1)) * (((a * (n + 1) : Nat) : Int)) := by
      show (p : Int) ∣
        ((if ((n + 1) * a) % p > (p - 1) / 2 then p - ((n + 1) * a) % p else ((n + 1) * a) % p : Nat) : Int) -
        (-1 : Int) ^ (if ((n + 1) * a) % p > (p - 1) / 2 then 1 else 0) * (((a * (n + 1) : Nat) : Int))
      have hdiv := Nat.div_add_mod ((n + 1) * a) p
      have hlt := Nat.mod_lt ((n + 1) * a) (prime_pos hp.1)
      have hcomm : (n + 1) * a = a * (n + 1) := Nat.mul_comm _ _
      split
      · rename_i hgt
        refine ⟨1 + (((n + 1) * a / p : Nat) : Int), ?_⟩
        rw [Int.pow_one, Int.mul_add, Int.mul_one]
        omega
      · rename_i hle
        refine ⟨-(((n + 1) * a / p : Nat) : Int), ?_⟩
        rw [Int.pow_zero, Int.one_mul, Int.mul_neg]
        omega
    obtain ⟨q1, hq1⟩ := ih
    obtain ⟨q2, hq2⟩ := hstep
    let P := ((prodRange s n : Nat) : Int)
    let Q := (-1 : Int) ^ (sumRange ind n) * ((a ^ n * fact n : Nat) : Int)
    let S := ((s (n + 1) : Nat) : Int)
    let T := (-1 : Int) ^ (ind (n + 1)) * ((a * (n + 1) : Nat) : Int)
    have hP : P = Q + (p : Int) * q1 := by
      have hsub : P - Q = (p : Int) * q1 := hq1
      omega
    have hS : S = T + (p : Int) * q2 := by
      have hsub : S - T = (p : Int) * q2 := hq2
      omega
    have hQT : Q * T =
        (-1 : Int) ^ (sumRange ind n + ind (n + 1)) *
        ((a ^ (n + 1) * (fact n * (n + 1)) : Nat) : Int) := by
      dsimp only [Q, T]
      rw [Int.pow_add]
      have hnat : ((a ^ (n + 1) * (fact n * (n + 1)) : Nat) : Int) =
          ((a ^ n * fact n : Nat) : Int) * ((a * (n + 1) : Nat) : Int) := by
        have h1 : a ^ (n + 1) * (fact n * (n + 1)) = (a ^ n * fact n) * (a * (n + 1)) := by
          rw [Nat.pow_succ]
          calc
            a ^ n * a * (fact n * (n + 1))
                = a ^ n * (a * (fact n * (n + 1))) := Nat.mul_assoc _ _ _
            _ = a ^ n * (fact n * (a * (n + 1))) := by
                rw [← Nat.mul_assoc a (fact n), Nat.mul_comm a (fact n), Nat.mul_assoc]
            _ = a ^ n * fact n * (a * (n + 1)) := (Nat.mul_assoc _ _ _).symm
        rw [h1]; simp
      rw [hnat]
      rw [Int.mul_assoc, ← Int.mul_assoc ((a ^ n * fact n : Nat) : Int),
          Int.mul_comm ((a ^ n * fact n : Nat) : Int) ((-1 : Int) ^ ind (n + 1)),
          Int.mul_assoc ((-1 : Int) ^ ind (n + 1)), ← Int.mul_assoc]
    have hPS : ((prodRange s n * s (n + 1) : Nat) : Int) = P * S := by simp [P, S]
    change (p : Int) ∣ ((prodRange s n * s (n + 1) : Nat) : Int) -
      (-1 : Int) ^ (sumRange ind n + ind (n + 1)) *
      ((a ^ (n + 1) * (fact n * (n + 1)) : Nat) : Int)
    rw [hPS, ← hQT, hP, hS]
    refine ⟨Q * q2 + q1 * T + (p : Int) * q1 * q2, ?_⟩
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have t1 : Q * ((p : Int) * q2) = (p : Int) * (Q * q2) := by
      rw [← Int.mul_assoc, Int.mul_comm Q (p : Int), Int.mul_assoc]
    have t2 : (p : Int) * q1 * T = (p : Int) * (q1 * T) := by rw [Int.mul_assoc]
    have t3 : (p : Int) * q1 * ((p : Int) * q2) = (p : Int) * ((p : Int) * q1 * q2) := by
      rw [Int.mul_assoc (p : Int) q1, ← Int.mul_assoc q1 (p : Int) q2,
          Int.mul_comm q1 (p : Int), Int.mul_assoc (p : Int) q1 q2]
    rw [t1, t2, t3, Int.mul_add, Int.mul_add]
    omega

theorem gauss_signed_bijection {a p : Nat} (hp : OddPrime p) (hnd : ¬ (p ∣ a)) :
    (∀ x, x ∈ (range1 ((p - 1) / 2)).map
      (fun k => if (k * a) % p > (p - 1) / 2 then p - (k * a) % p else (k * a) % p) →
      x ∈ range1 ((p - 1) / 2)) ∧
    ((range1 ((p - 1) / 2)).map
      (fun k => if (k * a) % p > (p - 1) / 2 then p - (k * a) % p else (k * a) % p)).Nodup := by
  have hp3 := odd_prime_ge_three hp
  have h2h : 2 * ((p - 1) / 2) = p - 1 := by have := hp.2; omega
  constructor
  · intro x hx
    rw [List.mem_map] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    have ⟨hk1, hkh⟩ := mem_range1.mp hk
    have hr_lt : (k * a) % p < p := Nat.mod_lt _ (prime_pos hp.1)
    have hr_ne0 : (k * a) % p ≠ 0 := by
      intro h0
      rcases euclid_lemma_nat hp.1 (Nat.dvd_of_mod_eq_zero h0) with hpk | hpa
      · exact nat_not_dvd_of_lt (by omega) (by omega) hpk
      · exact hnd hpa
    split
    · rename_i hgt; exact mem_range1.mpr ⟨by omega, by omega⟩
    · rename_i hle; exact mem_range1.mpr ⟨by omega, by omega⟩
  · apply nodup_map_of_inj (range1_nodup ((p - 1) / 2))
    intro j k hj hk heq
    have ⟨hj1, hjh⟩ := mem_range1.mp hj
    have ⟨hk1, hkh⟩ := mem_range1.mp hk
    have hrj_lt : (j * a) % p < p := Nat.mod_lt _ (prime_pos hp.1)
    have hrk_lt : (k * a) % p < p := Nat.mod_lt _ (prime_pos hp.1)
    have hcase : (j * a) % p = (k * a) % p ∨ (j * a) % p + (k * a) % p = p := by
      split at heq <;> split at heq <;> omega
    rcases hcase with hsame | hsum
    · have hcomm : (a * j) % p = (a * k) % p := by
        rw [Nat.mul_comm a j, Nat.mul_comm a k]; exact hsame
      have hc := mod_cancel_left hp.1 hnd hcomm
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hc
      exact hc
    · exfalso
      have hmod0 : ((j + k) * a) % p = 0 := by
        rw [Nat.add_mul, Nat.add_mod, hsum, Nat.mod_self]
      rcases euclid_lemma_nat hp.1 (Nat.dvd_of_mod_eq_zero hmod0) with hjk | hpa
      · exact nat_not_dvd_of_lt (by omega) (by omega) hjk
      · exact hnd hpa

theorem gauss_lemma {a p : Nat} (hp : OddPrime p) (hnd : ¬ (p ∣ a)) :
    legendre (a : Int) p = (-1 : Int) ^ (gaussMu a p) := by
  let h := (p - 1) / 2
  let s := fun k => if (k * a) % p > h then p - (k * a) % p else (k * a) % p
  have ⟨hmem, hnd_map⟩ := gauss_signed_bijection hp hnd
  have hprod_eq : prodRange s h = fact h := by
    rw [← listProd_map_range1]
    have hp1 := list_nodup_subset_perm_prod ((range1 h).map s) (range1 h) hnd_map (range1_nodup h)
      (by simp [range1_length]) hmem
    rw [hp1]
    have hm := listProd_map_range1 id h
    simp at hm; exact hm
  have hstep := gauss_lemma_prod_step (a := a) hp h
  have hstep' : (p : Int) ∣ ((fact h : Nat) : Int) -
      (-1 : Int) ^ (gaussMu a p) * ((a ^ h * fact h : Nat) : Int) := by
    simpa [s, gaussMu, h, hprod_eq] using hstep
  have hfact_factor : ((fact h : Nat) : Int) -
      (-1 : Int) ^ (gaussMu a p) * ((a ^ h * fact h : Nat) : Int) =
      ((fact h : Nat) : Int) * (1 - (-1 : Int) ^ (gaussMu a p) * ((a ^ h : Nat) : Int)) := by
    rw [Int.natCast_mul, Int.mul_sub, Int.mul_one]
    have hre : ((fact h : Nat) : Int) * ((-1 : Int) ^ gaussMu a p * ((a ^ h : Nat) : Int)) =
        (-1 : Int) ^ gaussMu a p * (((a ^ h : Nat) : Int) * ((fact h : Nat) : Int)) := by
      rw [← Int.mul_assoc, Int.mul_comm ((fact h : Nat) : Int) ((-1 : Int) ^ gaussMu a p),
          Int.mul_assoc, Int.mul_comm ((fact h : Nat) : Int) ((a ^ h : Nat) : Int)]
    rw [hre]
  rw [hfact_factor] at hstep'
  have hnd_fh : ¬ ((p : Int) ∣ ((fact h : Nat) : Int)) := by
    intro hd
    have hlt : h < p := by have := hp.1.1; omega
    exact prime_not_dvd_fact hp.1 hlt (Int.ofNat_dvd.mp hd)
  rcases euclid_lemma_int hp.1 hstep' with hbad | hcore
  · exact absurd hbad hnd_fh
  · have hsign : (-1 : Int) ^ (gaussMu a p) = 1 ∨ (-1 : Int) ^ (gaussMu a p) = -1 := by
      rcases neg_one_pow_emod_eq (gaussMu a p) with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inl h1
      · exact Or.inr h1
    apply legendre_eq_of_congr_sign hp hnd hsign
    have hmul_sign : (p : Int) ∣ (-1 : Int) ^ (gaussMu a p) *
        (1 - (-1 : Int) ^ (gaussMu a p) * ((a ^ h : Nat) : Int)) :=
      Int.dvd_mul_of_dvd_right hcore
    have hsq1 : (-1 : Int) ^ (gaussMu a p) * (-1 : Int) ^ (gaussMu a p) = 1 := by
      rcases hsign with h1 | h1 <;> rw [h1] <;> decide
    have hsimp : (-1 : Int) ^ (gaussMu a p) *
        (1 - (-1 : Int) ^ (gaussMu a p) * ((a ^ h : Nat) : Int)) =
        -(((a ^ h : Nat) : Int) - (-1 : Int) ^ (gaussMu a p)) := by
      rw [Int.mul_sub, Int.mul_one, ← Int.mul_assoc, hsq1, Int.one_mul]
      omega
    rw [hsimp] at hmul_sign
    exact Int.dvd_neg.mp hmul_sign

theorem sumRange_const_mul (c : Nat) (f : Nat → Nat) (n : Nat) :
    sumRange (fun k => c * f k) n = c * sumRange f n := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => simp [sumRange, ih, Nat.mul_add]

theorem sumRange_add (f g : Nat → Nat) (n : Nat) :
    sumRange (fun k => f k + g k) n = sumRange f n + sumRange g n := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => simp [sumRange, ih]; omega

theorem sumRange_congr {f g : Nat → Nat} {n : Nat}
    (h : ∀ k, 1 ≤ k → k ≤ n → f k = g k) : sumRange f n = sumRange g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRange]
    rw [ih (fun k h1 h2 => h k h1 (by omega)), h (n + 1) (by omega) (by omega)]

theorem sumRange_zero (n : Nat) : sumRange (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumRange, ih]

theorem sumRange_swap (f : Nat → Nat → Nat) (m n : Nat) :
    sumRange (fun x => sumRange (fun y => f x y) n) m =
    sumRange (fun y => sumRange (fun x => f x y) m) n := by
  induction m with
  | zero =>
    simp only [sumRange]
    exact (sumRange_zero n).symm
  | succ m ihm =>
    simp only [sumRange]
    rw [ihm, ← sumRange_add]

theorem sumRange_const_one (n : Nat) : sumRange (fun _ => 1) n = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumRange, ih]

theorem sumRange_ite_le (c n : Nat) (hc : c ≤ n) :
    sumRange (fun k => if k ≤ c then 1 else 0) n = c := by
  induction n with
  | zero =>
    have : c = 0 := by omega
    subst this; rfl
  | succ n ih =>
    simp only [sumRange]
    by_cases hcn : c ≤ n
    · have hgt : ¬ (n + 1 ≤ c) := by omega
      simp only [hgt, ite_false, Nat.add_zero]
      exact ih hcn
    · have hceq : c = n + 1 := by omega
      subst hceq
      simp only [Nat.le_refl, ite_true]
      have h1 : sumRange (fun k => if k ≤ n + 1 then 1 else 0) n = sumRange (fun _ => 1) n := by
        apply sumRange_congr
        intro k _ hk
        have : k ≤ n + 1 := by omega
        simp [this]
      rw [h1, sumRange_const_one]

theorem sumRange_ite_gt (c n : Nat) (hc : c ≤ n) :
    sumRange (fun k => if k > c then 1 else 0) n = n - c := by
  have htot : sumRange (fun k => if k ≤ c then 1 else 0) n +
      sumRange (fun k => if k > c then 1 else 0) n = n := by
    rw [← sumRange_add]
    have h1 : sumRange (fun k => (if k ≤ c then 1 else 0) + (if k > c then 1 else 0)) n =
        sumRange (fun _ => 1) n := by
      apply sumRange_congr
      intro k _ _
      by_cases hk : k ≤ c
      · have hng : ¬ (k > c) := by omega
        simp [hk, hng]
      · have hg : k > c := by omega
        simp [hk, hg]
    rw [h1, sumRange_const_one]
  rw [sumRange_ite_le c n hc] at htot
  omega

theorem second_supplement_gaussMu {p : Nat} (hp : OddPrime p) :
    gaussMu 2 p = (p - 1) / 2 - (p - 1) / 4 := by
  have hp3 := odd_prime_ge_three hp
  unfold gaussMu
  have hcongr : sumRange (fun k => if (k * 2) % p > (p - 1) / 2 then 1 else 0) ((p - 1) / 2) =
      sumRange (fun k => if k > (p - 1) / 4 then 1 else 0) ((p - 1) / 2) := by
    apply sumRange_congr
    intro k hk1 hkh
    have hlt : k * 2 < p := by omega
    rw [Nat.mod_eq_of_lt hlt]
    by_cases h1 : k * 2 > (p - 1) / 2
    · have h2 : k > (p - 1) / 4 := by omega
      simp [h1, h2]
    · have h2 : ¬ (k > (p - 1) / 4) := by omega
      simp [h1, h2]
  rw [hcongr]
  exact sumRange_ite_gt ((p - 1) / 4) ((p - 1) / 2) (by omega)

theorem second_supplement_two {p : Nat} (hp : OddPrime p) :
    legendre 2 p = (-1 : Int) ^ ((p * p - 1) / 8) := by
  have hp3 := odd_prime_ge_three hp
  have hnd2 : ¬ (p ∣ 2) := nat_not_dvd_of_lt (by decide) (by omega)
  have h2cast : (2 : Int) = ((2 : Nat) : Int) := rfl
  rw [h2cast, gauss_lemma hp hnd2, second_supplement_gaussMu hp]
  apply neg_one_pow_eq_of_mod2_eq
  have hp_odd := hp.2
  have hmod8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  let q := p / 8
  have hp_eq : p = 8 * q + p % 8 := by omega
  have h8sq : (8 * q) * (8 * q) = 8 * (8 * (q * q)) := by
    calc
      (8 * q) * (8 * q) = 8 * (q * (8 * q)) := Nat.mul_assoc 8 q (8 * q)
      _ = 8 * (8 * (q * q)) := by rw [← Nat.mul_assoc q 8 q, Nat.mul_comm q 8, Nat.mul_assoc]
  rcases hmod8 with h | h | h | h
  · rw [hp_eq, h]
    have h1 : (8 * q + 1) * (8 * q + 1) - 1 = 8 * (8 * (q * q) + 2 * q) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, h8sq]; omega
    rw [h1, Nat.mul_div_right _ (by decide)]
    omega
  · rw [hp_eq, h]
    have h1 : (8 * q + 3) * (8 * q + 3) - 1 = 8 * (8 * (q * q) + 6 * q + 1) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, h8sq]; omega
    rw [h1, Nat.mul_div_right _ (by decide)]
    omega
  · rw [hp_eq, h]
    have h1 : (8 * q + 5) * (8 * q + 5) - 1 = 8 * (8 * (q * q) + 10 * q + 3) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, h8sq]; omega
    rw [h1, Nat.mul_div_right _ (by decide)]
    omega
  · rw [hp_eq, h]
    have h1 : (8 * q + 7) * (8 * q + 7) - 1 = 8 * (8 * (q * q) + 14 * q + 6) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, h8sq]; omega
    rw [h1, Nat.mul_div_right _ (by decide)]
    omega

theorem second_supplement_iff {p : Nat} (hp : OddPrime p) :
    IsQuadRes 2 p ↔ (p % 8 = 1 ∨ p % 8 = 7) := by
  have hp3 := odd_prime_ge_three hp
  have hnd2 : ¬ (p ∣ 2) := nat_not_dvd_of_lt (by decide) (by omega)
  rw [← legendre_eq_one_iff hp hnd2, gauss_lemma hp hnd2, second_supplement_gaussMu hp]
  have hp_odd := hp.2
  rcases neg_one_pow_emod_eq ((p - 1) / 2 - (p - 1) / 4) with ⟨hpow, hev⟩ | ⟨hpow, hodd⟩
  · rw [hpow]; exact ⟨fun _ => by omega, fun _ => rfl⟩
  · rw [hpow]; exact ⟨fun h => by omega, fun h => by omega⟩

theorem eisenstein_parity_lemma {a p : Nat} (hp : OddPrime p) (ha_odd : a % 2 = 1)
    (hnd : ¬ (p ∣ a)) : gaussMu a p % 2 = eisensteinSum a p % 2 := by
  let h := (p - 1) / 2
  let r := fun k => (k * a) % p
  let s := fun k => if r k > h then p - r k else r k
  let rgt := fun k => if r k > h then r k else 0
  have ⟨hmem, hnd_map⟩ := gauss_signed_bijection hp hnd
  have hsum_s : sumRange s h = sumRange id h := by
    rw [← listSum_map_range1]
    have hs1 := list_nodup_subset_perm_sum ((range1 h).map s) (range1 h) hnd_map (range1_nodup h)
      (by simp [range1_length]) hmem
    rw [hs1]
    have hm := listSum_map_range1 id h
    simp at hm; exact hm
  have hdiv_sum : a * sumRange id h = p * eisensteinSum a p + sumRange r h := by
    have h1 : a * sumRange id h = sumRange (fun k => k * a) h := by
      rw [← sumRange_const_mul]
      apply sumRange_congr; intro k _ _; simp [Nat.mul_comm]
    rw [h1, eisensteinSum, ← sumRange_const_mul, ← sumRange_add]
    apply sumRange_congr
    intro k _ _
    exact (Nat.div_add_mod (k * a) p).symm
  have hrel : sumRange s h + 2 * sumRange rgt h = sumRange r h + p * gaussMu a p := by
    rw [gaussMu, ← sumRange_const_mul, ← sumRange_const_mul, ← sumRange_add, ← sumRange_add]
    apply sumRange_congr
    intro k _ _
    have hlt : r k < p := Nat.mod_lt _ (prime_pos hp.1)
    dsimp only [s, rgt]
    split <;> omega
  have hcomb : a * sumRange id h + p * gaussMu a p =
      p * eisensteinSum a p + sumRange id h + 2 * sumRange rgt h := by
    omega
  have hp_odd := hp.2
  have h1 : (a * sumRange id h + p * gaussMu a p) % 2 =
      (p * eisensteinSum a p + sumRange id h + 2 * sumRange rgt h) % 2 := by
    rw [hcomb]
  have hmod_l : (a * sumRange id h + p * gaussMu a p) % 2 = (sumRange id h + gaussMu a p) % 2 := by
    rw [Nat.add_mod, Nat.mul_mod a, Nat.mul_mod p, ha_odd, hp_odd]
    simp [Nat.add_mod]
  have hmod_r : (p * eisensteinSum a p + sumRange id h + 2 * sumRange rgt h) % 2 =
      (eisensteinSum a p + sumRange id h) % 2 := by
    rw [Nat.add_mod, Nat.add_mod (p * _), Nat.mul_mod p, hp_odd]
    simp [Nat.add_mod]
  rw [hmod_l, hmod_r] at h1
  omega

theorem eisenstein_rectangle_identity {p q : Nat} (hp : OddPrime p) (hq : OddPrime q)
    (hne : p ≠ q) :
    eisensteinSum q p + eisensteinSum p q = ((p - 1) / 2) * ((q - 1) / 2) := by
  let hp2 := (p - 1) / 2
  let hq2 := (q - 1) / 2
  have hp3 := odd_prime_ge_three hp
  have hq3 := odd_prime_ge_three hq
  have hnd_qp : ¬ (p ∣ q) := by
    intro hd
    rcases hq.1.2 p hd with h1 | h2
    · omega
    · exact hne h2
  have hno_diag : ∀ x y, 1 ≤ x → x ≤ hp2 → 1 ≤ y → y ≤ hq2 → q * x ≠ p * y := by
    intro x y hx1 hxh _ _ heq
    have hd : p ∣ q * x := ⟨y, heq⟩
    rcases euclid_lemma_nat hp.1 hd with h1 | h2
    · exact hnd_qp h1
    · exact nat_not_dvd_of_lt (by omega) (by omega) h2
  have hbound_qp : ∀ x, 1 ≤ x → x ≤ hp2 → (x * q) / p ≤ hq2 := by
    intro x _ hxh
    have hmul : x * q < p * (hq2 + 1) := by
      have h2q : 2 * hq2 + 1 = q := by have := hq.2; omega
      have h2p : 2 * hp2 = p - 1 := by have := hp.2; omega
      have h1 : 2 * (x * q) ≤ (2 * hp2) * q := by
        have : 2 * (x * q) = (2 * x) * q := (Nat.mul_assoc 2 x q).symm
        rw [this]
        exact Nat.mul_le_mul_right q (by omega)
      have h2 : (2 * hp2) * q < 2 * (p * (hq2 + 1)) := by
        have hl : (2 * hp2) * q = (p - 1) * (2 * hq2 + 1) := by rw [h2p, h2q]
        have hr : 2 * (p * (hq2 + 1)) = p * (2 * hq2 + 2) := by
          rw [Nat.mul_comm 2, Nat.mul_assoc]; congr 1; omega
        rw [hl, hr]
        have hlt1 : (p - 1) * (2 * hq2 + 1) < p * (2 * hq2 + 1) :=
          Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
        have hlt2 : p * (2 * hq2 + 1) < p * (2 * hq2 + 2) :=
          Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        omega
      omega
    have hdiv_lt : (x * q) / p < hq2 + 1 := Nat.div_lt_of_lt_mul hmul
    omega
  have hbound_pq : ∀ y, 1 ≤ y → y ≤ hq2 → (y * p) / q ≤ hp2 := by
    intro y _ hyh
    have hmul : y * p < q * (hp2 + 1) := by
      have h2q : 2 * hq2 = q - 1 := by have := hq.2; omega
      have h2p : 2 * hp2 + 1 = p := by have := hp.2; omega
      have h1 : 2 * (y * p) ≤ (2 * hq2) * p := by
        have : 2 * (y * p) = (2 * y) * p := (Nat.mul_assoc 2 y p).symm
        rw [this]
        exact Nat.mul_le_mul_right p (by omega)
      have h2 : (2 * hq2) * p < 2 * (q * (hp2 + 1)) := by
        have hl : (2 * hq2) * p = (q - 1) * (2 * hp2 + 1) := by rw [h2q, h2p]
        have hr : 2 * (q * (hp2 + 1)) = q * (2 * hp2 + 2) := by
          rw [Nat.mul_comm 2, Nat.mul_assoc]; congr 1; omega
        rw [hl, hr]
        have hlt1 : (q - 1) * (2 * hp2 + 1) < q * (2 * hp2 + 1) :=
          Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
        have hlt2 : q * (2 * hp2 + 1) < q * (2 * hp2 + 2) :=
          Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        omega
      omega
    have hdiv_lt : (y * p) / q < hp2 + 1 := Nat.div_lt_of_lt_mul hmul
    omega
  have hS1 : eisensteinSum q p =
      sumRange (fun x => sumRange (fun y => if p * y < q * x then 1 else 0) hq2) hp2 := by
    unfold eisensteinSum
    apply sumRange_congr
    intro x hx1 hxh
    have hle := hbound_qp x hx1 hxh
    rw [← sumRange_ite_le ((x * q) / p) hq2 hle]
    apply sumRange_congr
    intro y hy1 hyh
    have hndg := hno_diag x y hx1 hxh hy1 hyh
    have hiff : y ≤ (x * q) / p ↔ p * y < q * x := by
      have hdiv_iff : y ≤ (x * q) / p ↔ y * p ≤ x * q := Nat.le_div_iff_mul_le (prime_pos hp.1)
      rw [hdiv_iff, Nat.mul_comm y p, Nat.mul_comm x q]
      omega
    by_cases hy : y ≤ (x * q) / p
    · have hlt := hiff.mp hy
      simp [hy, hlt]
    · have hnl : ¬ (p * y < q * x) := fun h => hy (hiff.mpr h)
      simp [hy, hnl]
  have hS2 : eisensteinSum p q =
      sumRange (fun y => sumRange (fun x => if q * x < p * y then 1 else 0) hp2) hq2 := by
    unfold eisensteinSum
    apply sumRange_congr
    intro y hy1 hyh
    have hle := hbound_pq y hy1 hyh
    rw [← sumRange_ite_le ((y * p) / q) hp2 hle]
    apply sumRange_congr
    intro x hx1 hxh
    have hndg := hno_diag x y hx1 hxh hy1 hyh
    have hiff : x ≤ (y * p) / q ↔ q * x < p * y := by
      have hdiv_iff : x ≤ (y * p) / q ↔ x * q ≤ y * p := Nat.le_div_iff_mul_le (prime_pos hq.1)
      rw [hdiv_iff, Nat.mul_comm x q, Nat.mul_comm y p]
      omega
    by_cases hx : x ≤ (y * p) / q
    · have hlt := hiff.mp hx
      simp [hx, hlt]
    · have hnl : ¬ (q * x < p * y) := fun h => hx (hiff.mpr h)
      simp [hx, hnl]
  rw [hS1, hS2, ← sumRange_swap (fun x y => if q * x < p * y then 1 else 0) hp2 hq2, ← sumRange_add]
  have hinner : sumRange (fun x =>
      sumRange (fun y => if p * y < q * x then 1 else 0) hq2 +
      sumRange (fun y => if q * x < p * y then 1 else 0) hq2) hp2 =
      sumRange (fun _ => hq2) hp2 := by
    apply sumRange_congr
    intro x hx1 hxh
    rw [← sumRange_add]
    have h1 : sumRange (fun y => (if p * y < q * x then 1 else 0) +
        (if q * x < p * y then 1 else 0)) hq2 = sumRange (fun _ => 1) hq2 := by
      apply sumRange_congr
      intro y hy1 hyh
      have hndg := hno_diag x y hx1 hxh hy1 hyh
      by_cases hlt : p * y < q * x
      · have hng : ¬ (q * x < p * y) := by omega
        simp [hlt, hng]
      · have hg : q * x < p * y := by omega
        simp [hlt, hg]
    rw [h1, sumRange_const_one]
  rw [hinner]
  have hconst : sumRange (fun _ => hq2) hp2 = hp2 * hq2 := by
    have h1 := sumRange_const_mul hq2 (fun _ => 1) hp2
    simp only [Nat.mul_one, sumRange_const_one] at h1
    rw [h1, Nat.mul_comm]
  exact hconst

-- MASTER THEOREM 1: UNIVERSAL GAUSS'S LAW OF QUADRATIC RECIPROCITY
theorem quadratic_reciprocity_universal {p q : Nat} (hp : OddPrime p) (hq : OddPrime q)
    (hne : p ≠ q) :
    legendre (p : Int) q * legendre (q : Int) p =
      (-1 : Int) ^ (((p - 1) / 2) * ((q - 1) / 2)) := by
  have hp3 := odd_prime_ge_three hp
  have hq3 := odd_prime_ge_three hq
  have hnd_pq : ¬ (q ∣ p) := by
    intro hd
    rcases hp.1.2 q hd with h1 | h2
    · omega
    · exact hne h2.symm
  have hnd_qp : ¬ (p ∣ q) := by
    intro hd
    rcases hq.1.2 p hd with h1 | h2
    · omega
    · exact hne h2
  rw [gauss_lemma hq hnd_pq, gauss_lemma hp hnd_qp, ← Int.pow_add]
  apply neg_one_pow_eq_of_mod2_eq
  rw [← eisenstein_rectangle_identity hp hq hne]
  have he1 := eisenstein_parity_lemma hq hp.2 hnd_pq
  have he2 := eisenstein_parity_lemma hp hq.2 hnd_qp
  omega

theorem quadratic_reciprocity_mod4 {p q : Nat} (hp : OddPrime p) (hq : OddPrime q)
    (hne : p ≠ q) :
    ((p % 4 = 1 ∨ q % 4 = 1) → legendre (p : Int) q = legendre (q : Int) p) ∧
    ((p % 4 = 3 ∧ q % 4 = 3) → legendre (p : Int) q = - legendre (q : Int) p) := by
  have hqr := quadratic_reciprocity_universal hp hq hne
  have hp3 := odd_prime_ge_three hp
  have hq3 := odd_prime_ge_three hq
  have hnd_pq : ¬ (q ∣ p) := by
    intro hd; rcases hp.1.2 q hd with h1 | h2 <;> omega
  have hnd_qp : ¬ (p ∣ q) := by
    intro hd; rcases hq.1.2 p hd with h1 | h2 <;> omega
  have hsp : legendre (p : Int) q = 1 ∨ legendre (p : Int) q = -1 := by
    rw [legendre_nat_eq hnd_pq]; split <;> simp
  have hsq : legendre (q : Int) p = 1 ∨ legendre (q : Int) p = -1 := by
    rw [legendre_nat_eq hnd_qp]; split <;> simp
  have hp_odd := hp.2
  have hq_odd := hq.2
  constructor
  · intro h1
    have hev : (((p - 1) / 2) * ((q - 1) / 2)) % 2 = 0 := by
      rcases h1 with h | h
      · have : ((p - 1) / 2) % 2 = 0 := by omega
        rw [Nat.mul_mod, this]; simp
      · have : ((q - 1) / 2) % 2 = 0 := by omega
        rw [Nat.mul_mod, this]; simp
    have hrhs : (-1 : Int) ^ (((p - 1) / 2) * ((q - 1) / 2)) = 1 := by
      rcases neg_one_pow_emod_eq (((p - 1) / 2) * ((q - 1) / 2)) with ⟨h, _⟩ | ⟨_, ho⟩
      · exact h
      · omega
    rw [hrhs] at hqr
    rcases hsp with a | a <;> rcases hsq with b | b <;> rw [a, b] at hqr ⊢ <;> omega
  · intro ⟨hp3m, hq3m⟩
    have hodd : (((p - 1) / 2) * ((q - 1) / 2)) % 2 = 1 := by
      have h1 : ((p - 1) / 2) % 2 = 1 := by omega
      have h2 : ((q - 1) / 2) % 2 = 1 := by omega
      rw [Nat.mul_mod, h1, h2]
    have hrhs : (-1 : Int) ^ (((p - 1) / 2) * ((q - 1) / 2)) = -1 := by
      rcases neg_one_pow_emod_eq (((p - 1) / 2) * ((q - 1) / 2)) with ⟨_, he⟩ | ⟨h, _⟩
      · omega
      · exact h
    rw [hrhs] at hqr
    rcases hsp with a | a <;> rcases hsq with b | b <;> rw [a, b] at hqr ⊢ <;> omega

-- ============================================================================
-- SECTION 4: Gaussian Integers Z[i], Euclidean Division & Fermat Two-Square
-- ============================================================================

structure GaussInt where
  re : Int
  im : Int
  deriving DecidableEq

def GaussInt.zero : GaussInt := ⟨0, 0⟩
def GaussInt.one : GaussInt := ⟨1, 0⟩
def GaussInt.ofInt (n : Int) : GaussInt := ⟨n, 0⟩
def GaussInt.add (z w : GaussInt) : GaussInt := ⟨z.re + w.re, z.im + w.im⟩
def GaussInt.sub (z w : GaussInt) : GaussInt := ⟨z.re - w.re, z.im - w.im⟩
def GaussInt.neg (z : GaussInt) : GaussInt := ⟨-z.re, -z.im⟩
def GaussInt.mul (z w : GaussInt) : GaussInt :=
  ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def GaussInt.conj (z : GaussInt) : GaussInt := ⟨z.re, -z.im⟩
def GaussInt.normInt (z : GaussInt) : Int := z.re * z.re + z.im * z.im
def GaussInt.norm (z : GaussInt) : Nat := z.re.natAbs * z.re.natAbs + z.im.natAbs * z.im.natAbs

theorem int_sq_eq_natAbs_sq (x : Int) : x * x = ((x.natAbs * x.natAbs : Nat) : Int) := by
  have h : (x * x).natAbs = x.natAbs * x.natAbs := Int.natAbs_mul x x
  have hnn : 0 ≤ x * x := by
    by_cases hx : 0 ≤ x
    · exact Int.mul_nonneg hx hx
    · have hnx : 0 ≤ -x := by omega
      have : x * x = (-x) * (-x) := by rw [Int.neg_mul_neg]
      rw [this]
      exact Int.mul_nonneg hnx hnx
  have habs := Int.natAbs_of_nonneg hnn
  omega

theorem gauss_normInt_eq_norm (z : GaussInt) : z.normInt = (z.norm : Int) := by
  unfold GaussInt.normInt GaussInt.norm
  rw [int_sq_eq_natAbs_sq z.re, int_sq_eq_natAbs_sq z.im]
  simp

theorem gauss_norm_eq_zero_iff (z : GaussInt) : z.norm = 0 ↔ z = GaussInt.zero := by
  unfold GaussInt.norm GaussInt.zero
  constructor
  · intro h
    have hre : z.re.natAbs = 0 := by
      by_cases hr : z.re.natAbs = 0
      · exact hr
      · have : 0 < z.re.natAbs * z.re.natAbs := Nat.mul_pos (by omega) (by omega)
        omega
    have him : z.im.natAbs = 0 := by
      by_cases hi : z.im.natAbs = 0
      · exact hi
      · have : 0 < z.im.natAbs * z.im.natAbs := Nat.mul_pos (by omega) (by omega)
        omega
    have h1 : z.re = 0 := Int.natAbs_eq_zero.mp hre
    have h2 : z.im = 0 := Int.natAbs_eq_zero.mp him
    cases z; simp_all
  · intro h; subst h; rfl

theorem gauss_norm_pos_of_ne_zero {z : GaussInt} (hz : z ≠ GaussInt.zero) : 0 < z.norm := by
  by_cases h0 : z.norm = 0
  · exact absurd ((gauss_norm_eq_zero_iff z).mp h0) hz
  · omega

theorem int_mul4_rearrange (a b c d : Int) :
    (a * b) * (c * d) = (a * c) * (b * d) := by
  calc
    (a * b) * (c * d) = a * (b * (c * d)) := Int.mul_assoc _ _ _
    _ = a * ((b * c) * d) := by rw [Int.mul_assoc b c d]
    _ = a * ((c * b) * d) := by rw [Int.mul_comm b c]
    _ = a * (c * (b * d)) := by rw [Int.mul_assoc c b d]
    _ = (a * c) * (b * d) := (Int.mul_assoc _ _ _).symm

theorem brahmagupta_fibonacci_int (a b c d : Int) :
    (a * c - b * d) * (a * c - b * d) + (a * d + b * c) * (a * d + b * c) =
    (a * a + b * b) * (c * c + d * d) := by
  have h1 : (a * c - b * d) * (a * c - b * d) =
      (a * c) * (a * c) - (a * c) * (b * d) - (b * d) * (a * c) + (b * d) * (b * d) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have h2 : (a * d + b * c) * (a * d + b * c) =
      (a * d) * (a * d) + (a * d) * (b * c) + (b * c) * (a * d) + (b * c) * (b * c) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  have h3 : (a * a + b * b) * (c * c + d * d) =
      (a * a) * (c * c) + (a * a) * (d * d) + (b * b) * (c * c) + (b * b) * (d * d) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  have e1 : (a * c) * (a * c) = (a * a) * (c * c) := int_mul4_rearrange a c a c
  have e2 : (b * d) * (b * d) = (b * b) * (d * d) := int_mul4_rearrange b d b d
  have e3 : (a * d) * (a * d) = (a * a) * (d * d) := int_mul4_rearrange a d a d
  have e4 : (b * c) * (b * c) = (b * b) * (c * c) := int_mul4_rearrange b c b c
  have c1 : (a * c) * (b * d) = (a * d) * (b * c) := by
    rw [int_mul4_rearrange a c b d, int_mul4_rearrange a d b c, Int.mul_comm c d]
  have c2 : (b * d) * (a * c) = (a * c) * (b * d) := Int.mul_comm _ _
  have c3 : (b * c) * (a * d) = (a * d) * (b * c) := Int.mul_comm _ _
  rw [h1, h2, h3, e1, e2, e3, e4, c2, c3, c1]
  omega

theorem gauss_norm_mul (z w : GaussInt) : (z.mul w).norm = z.norm * w.norm := by
  have hint : (z.mul w).normInt = z.normInt * w.normInt := by
    unfold GaussInt.mul GaussInt.normInt
    exact brahmagupta_fibonacci_int z.re z.im w.re w.im
  rw [gauss_normInt_eq_norm, gauss_normInt_eq_norm, gauss_normInt_eq_norm] at hint
  have : (((z.mul w).norm : Nat) : Int) = ((z.norm * w.norm : Nat) : Int) := by
    simpa [Int.natCast_mul] using hint
  exact Int.ofNat.inj this

theorem gauss_mul_comm (z w : GaussInt) : z.mul w = w.mul z := by
  unfold GaussInt.mul
  have h1 : z.re * w.re - z.im * w.im = w.re * z.re - w.im * z.im := by
    rw [Int.mul_comm z.re w.re, Int.mul_comm z.im w.im]
  have h2 : z.re * w.im + z.im * w.re = w.re * z.im + w.im * z.re := by
    rw [Int.mul_comm z.re w.im, Int.mul_comm z.im w.re, Int.add_comm]
  rw [h1, h2]

theorem gauss_mul_assoc (x y z : GaussInt) : (x.mul y).mul z = x.mul (y.mul z) := by
  unfold GaussInt.mul
  have hre : (x.re * y.re - x.im * y.im) * z.re - (x.re * y.im + x.im * y.re) * z.im =
      x.re * (y.re * z.re - y.im * z.im) - x.im * (y.re * z.im + y.im * z.re) := by
    rw [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add]
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
    omega
  have him : (x.re * y.re - x.im * y.im) * z.im + (x.re * y.im + x.im * y.re) * z.re =
      x.re * (y.re * z.im + y.im * z.re) + x.im * (y.re * z.re - y.im * z.im) := by
    rw [Int.sub_mul, Int.add_mul, Int.mul_add, Int.mul_sub]
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
    omega
  simp only [hre, him]

theorem gauss_mul_add (x y z : GaussInt) : x.mul (y.add z) = (x.mul y).add (x.mul z) := by
  unfold GaussInt.mul GaussInt.add
  have h1 : x.re * (y.re + z.re) - x.im * (y.im + z.im) =
      (x.re * y.re - x.im * y.im) + (x.re * z.re - x.im * z.im) := by
    rw [Int.mul_add, Int.mul_add]; omega
  have h2 : x.re * (y.im + z.im) + x.im * (y.re + z.re) =
      (x.re * y.im + x.im * y.re) + (x.re * z.im + x.im * z.re) := by
    rw [Int.mul_add, Int.mul_add]; omega
  simp only [h1, h2]

theorem gauss_mul_sub (x y z : GaussInt) : x.mul (y.sub z) = (x.mul y).sub (x.mul z) := by
  unfold GaussInt.mul GaussInt.sub
  have h1 : x.re * (y.re - z.re) - x.im * (y.im - z.im) =
      (x.re * y.re - x.im * y.im) - (x.re * z.re - x.im * z.im) := by
    rw [Int.mul_sub, Int.mul_sub]; omega
  have h2 : x.re * (y.im - z.im) + x.im * (y.re - z.re) =
      (x.re * y.im + x.im * y.re) - (x.re * z.im + x.im * z.re) := by
    rw [Int.mul_sub, Int.mul_sub]; omega
  simp only [h1, h2]

theorem gauss_sub_mul (x y z : GaussInt) : (x.sub y).mul z = (x.mul z).sub (y.mul z) := by
  rw [gauss_mul_comm, gauss_mul_sub, gauss_mul_comm z x, gauss_mul_comm z y]

theorem gauss_mul_conj (z : GaussInt) : z.mul z.conj = GaussInt.ofInt z.normInt := by
  unfold GaussInt.mul GaussInt.conj GaussInt.ofInt GaussInt.normInt
  have h1 : z.re * z.re - z.im * -z.im = z.re * z.re + z.im * z.im := by
    rw [Int.mul_neg]; omega
  have h2 : z.re * -z.im + z.im * z.re = 0 := by
    rw [Int.mul_neg, Int.mul_comm z.im z.re]; omega
  simp only [h1, h2]

theorem gauss_nearest_div (num den : Int) (hd : 0 < den) :
    ∃ q : Int, 2 * (num - q * den).natAbs ≤ den.natAbs := by
  let q0 := num / den
  let r0 := num % den
  have hdiv : den * q0 + r0 = num := Int.mul_ediv_add_emod num den
  have hr_nn : 0 ≤ r0 := Int.emod_nonneg num (by omega)
  have hr_lt : r0 < den := Int.emod_lt_of_pos num hd
  by_cases hhalf : 2 * r0 ≤ den
  · refine ⟨q0, ?_⟩
    have hdiff : num - q0 * den = r0 := by rw [Int.mul_comm]; omega
    rw [hdiff]; omega
  · refine ⟨q0 + 1, ?_⟩
    have hdiff : num - (q0 + 1) * den = r0 - den := by
      rw [Int.add_mul, Int.one_mul, Int.mul_comm q0 den]; omega
    rw [hdiff]; omega

theorem gauss_euclidean_div (a b : GaussInt) (hb : b ≠ GaussInt.zero) :
    ∃ q r : GaussInt, a = (b.mul q).add r ∧ r.norm < b.norm := by
  have hbn : 0 < b.norm := gauss_norm_pos_of_ne_zero hb
  have hden_pos : (0 : Int) < (b.norm : Int) := by omega
  let prod := a.mul b.conj
  obtain ⟨qr, hqr⟩ := gauss_nearest_div prod.re (b.norm : Int) hden_pos
  obtain ⟨qi, hqi⟩ := gauss_nearest_div prod.im (b.norm : Int) hden_pos
  let q : GaussInt := ⟨qr, qi⟩
  let r : GaussInt := a.sub (b.mul q)
  refine ⟨q, r, ?_, ?_⟩
  · dsimp only [r]; cases a; cases b; unfold GaussInt.add GaussInt.sub GaussInt.mul; simp; constructor <;> omega
  · have hrb : r.mul b.conj =
        ⟨prod.re - qr * (b.norm : Int), prod.im - qi * (b.norm : Int)⟩ := by
      have h1 : r.mul b.conj = (a.mul b.conj).sub ((b.mul q).mul b.conj) :=
        gauss_sub_mul a (b.mul q) b.conj
      have h2 : (b.mul q).mul b.conj = (b.mul b.conj).mul q := by
        rw [gauss_mul_assoc, gauss_mul_comm q b.conj, ← gauss_mul_assoc]
      rw [h1, h2, gauss_mul_conj, gauss_normInt_eq_norm]
      dsimp only [prod, q]
      unfold GaussInt.ofInt GaussInt.mul GaussInt.sub
      have hr1 : (b.norm : Int) * qr - 0 * qi = qr * (b.norm : Int) := by
        rw [Int.zero_mul, Int.mul_comm]; omega
      have hi1 : (b.norm : Int) * qi + 0 * qr = qi * (b.norm : Int) := by
        rw [Int.zero_mul, Int.mul_comm]; omega
      simp only [hr1, hi1]
    have hconj_n : b.conj.norm = b.norm := by
      unfold GaussInt.conj GaussInt.norm; simp
    have hmul_n : r.norm * b.norm = (r.mul b.conj).norm := by
      rw [gauss_norm_mul, hconj_n]
    have h4 : 4 * (r.mul b.conj).norm ≤ 2 * (b.norm * b.norm) := by
      rw [hrb]
      unfold GaussInt.norm
      let x := (prod.re - qr * (b.norm : Int)).natAbs
      let y := (prod.im - qi * (b.norm : Int)).natAbs
      have hx : 2 * x ≤ b.norm := by simpa [x] using hqr
      have hy : 2 * y ≤ b.norm := by simpa [y] using hqi
      have hx2 : 4 * (x * x) ≤ b.norm * b.norm := by
        have hsq : (2 * x) * (2 * x) = 4 * (x * x) := by
          calc
            (2 * x) * (2 * x) = 2 * (x * (2 * x)) := Nat.mul_assoc 2 x (2 * x)
            _ = 2 * (2 * (x * x)) := by rw [← Nat.mul_assoc x 2 x, Nat.mul_comm x 2, Nat.mul_assoc]
            _ = 4 * (x * x) := by rw [← Nat.mul_assoc]
        rw [← hsq]
        exact Nat.mul_le_mul hx hx
      have hy2 : 4 * (y * y) ≤ b.norm * b.norm := by
        have hsq : (2 * y) * (2 * y) = 4 * (y * y) := by
          calc
            (2 * y) * (2 * y) = 2 * (y * (2 * y)) := Nat.mul_assoc 2 y (2 * y)
            _ = 2 * (2 * (y * y)) := by rw [← Nat.mul_assoc y 2 y, Nat.mul_comm y 2, Nat.mul_assoc]
            _ = 4 * (y * y) := by rw [← Nat.mul_assoc]
        rw [← hsq]
        exact Nat.mul_le_mul hy hy
      show 4 * (x * x + y * y) ≤ 2 * (b.norm * b.norm)
      rw [Nat.mul_add]
      omega
    rw [← hmul_n] at h4
    have hlt4 : 4 * (r.norm * b.norm) < 4 * (b.norm * b.norm) := by
      have hpos_sq : 0 < b.norm * b.norm := Nat.mul_pos hbn hbn
      omega
    have hlt_mul : r.norm * b.norm < b.norm * b.norm := Nat.lt_of_mul_lt_mul_left hlt4
    exact Nat.lt_of_mul_lt_mul_right hlt_mul

-- Wilson square root of -1 for primes p == 1 (mod 4)
theorem prodRange_rev_congr (p : Nat) :
    ∀ n : Nat, n < p →
      (p : Int) ∣ ((prodRange (fun k => p - k) n : Nat) : Int) -
        (-1 : Int) ^ n * ((fact n : Nat) : Int) := by
  intro n
  induction n with
  | zero => intro _; simp [prodRange, fact]
  | succ n ih =>
    intro hlt
    obtain ⟨q1, hq1⟩ := ih (by omega)
    have hstep : (p : Int) ∣ ((p - (n + 1) : Nat) : Int) - (-1 : Int) * ((n + 1 : Nat) : Int) := by
      refine ⟨1, ?_⟩; omega
    obtain ⟨q2, hq2⟩ := hstep
    let P := ((prodRange (fun k => p - k) n : Nat) : Int)
    let Q := (-1 : Int) ^ n * ((fact n : Nat) : Int)
    let S := ((p - (n + 1) : Nat) : Int)
    let T := (-1 : Int) * ((n + 1 : Nat) : Int)
    have hP : P = Q + (p : Int) * q1 := by have : P - Q = (p : Int) * q1 := hq1; omega
    have hS : S = T + (p : Int) * q2 := by have : S - T = (p : Int) * q2 := hq2; omega
    have hQT : Q * T = (-1 : Int) ^ (n + 1) * ((fact n * (n + 1) : Nat) : Int) := by
      dsimp only [Q, T]
      rw [Int.pow_succ, Int.natCast_mul]
      rw [Int.mul_assoc, ← Int.mul_assoc ((fact n : Nat) : Int),
          Int.mul_comm ((fact n : Nat) : Int) (-1 : Int),
          Int.mul_assoc (-1 : Int), ← Int.mul_assoc]
    have hPS : ((prodRange (fun k => p - k) (n + 1) : Nat) : Int) = P * S := by
      simp [prodRange, P, S]
    change (p : Int) ∣ ((prodRange (fun k => p - k) (n + 1) : Nat) : Int) -
      (-1 : Int) ^ (n + 1) * ((fact n * (n + 1) : Nat) : Int)
    rw [hPS, ← hQT, hP, hS]
    refine ⟨Q * q2 + q1 * T + (p : Int) * q1 * q2, ?_⟩
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have t1 : Q * ((p : Int) * q2) = (p : Int) * (Q * q2) := by
      rw [← Int.mul_assoc, Int.mul_comm Q (p : Int), Int.mul_assoc]
    have t2 : (p : Int) * q1 * T = (p : Int) * (q1 * T) := by rw [Int.mul_assoc]
    have t3 : (p : Int) * q1 * ((p : Int) * q2) = (p : Int) * ((p : Int) * q1 * q2) := by
      rw [Int.mul_assoc (p : Int) q1, ← Int.mul_assoc q1 (p : Int) q2,
          Int.mul_comm q1 (p : Int), Int.mul_assoc (p : Int) q1 q2]
    rw [t1, t2, t3, Int.mul_add, Int.mul_add]
    omega

theorem fact_split_half {p : Nat} (hp : OddPrime p) :
    fact (p - 1) = fact ((p - 1) / 2) * prodRange (fun k => p - k) ((p - 1) / 2) := by
  let h := (p - 1) / 2
  have hp3 := odd_prime_ge_three hp
  have h2h : 2 * h = p - 1 := by have := hp.2; omega
  have hL : (range1 h ++ (range1 h).map (fun k => p - k)).length = (range1 (p - 1)).length := by
    simp [range1_length]; omega
  have hnd2 : ((range1 h).map (fun k => p - k)).Nodup := by
    apply nodup_map_of_inj (range1_nodup h)
    intro x y hx hy heq
    have hx' := mem_range1.mp hx
    have hy' := mem_range1.mp hy
    omega
  have hnd : (range1 h ++ (range1 h).map (fun k => p - k)).Nodup := by
    rw [List.nodup_append]
    refine ⟨range1_nodup h, hnd2, ?_⟩
    intro a ha b hb
    have ha' := mem_range1.mp ha
    rw [List.mem_map] at hb
    obtain ⟨k, hk, rfl⟩ := hb
    have hk' := mem_range1.mp hk
    omega
  have hsub : ∀ x, x ∈ range1 h ++ (range1 h).map (fun k => p - k) → x ∈ range1 (p - 1) := by
    intro x hx
    rw [List.mem_append] at hx
    rcases hx with h1 | h2
    · have := mem_range1.mp h1; exact mem_range1.mpr ⟨by omega, by omega⟩
    · rw [List.mem_map] at h2
      obtain ⟨k, hk, rfl⟩ := h2
      have := mem_range1.mp hk
      exact mem_range1.mpr ⟨by omega, by omega⟩
  have hperm := list_nodup_subset_perm_prod _ _ hnd (range1_nodup (p - 1)) hL hsub
  rw [listProd_append, listProd_map_range1] at hperm
  have hf1 : listProd (range1 (p - 1)) = fact (p - 1) := by
    have := listProd_map_range1 id (p - 1); simp at this; exact this
  have hf2 : listProd (range1 h) = fact h := by
    have := listProd_map_range1 id h; simp at this; exact this
  rw [hf1, hf2] at hperm
  exact hperm.symm

theorem wilson_sqrt_neg_one {p : Nat} (hp : Prime p) (hmod : p % 4 = 1) :
    p ∣ (fact ((p - 1) / 2)) ^ 2 + 1 := by
  have hop : OddPrime p := ⟨hp, by omega⟩
  let h := (p - 1) / 2
  have h_even : h % 2 = 0 := by have := hp.1; omega
  have hneg1 : (-1 : Int) ^ h = 1 := by
    rcases neg_one_pow_emod_eq h with ⟨he, _⟩ | ⟨_, ho⟩
    · exact he
    · omega
  have hrev := prodRange_rev_congr p h (by have := hp.1; omega)
  rw [hneg1, Int.one_mul] at hrev
  have hmul : (p : Int) ∣ ((fact h : Nat) : Int) * ((prodRange (fun k => p - k) h : Nat) : Int) -
      ((fact h : Nat) : Int) * ((fact h : Nat) : Int) := by
    rw [← Int.mul_sub]
    exact Int.dvd_mul_of_dvd_right hrev
  have hsplit := fact_split_half hop
  have hwil := wilson_theorem hp
  have hwil_int : (p : Int) ∣ ((fact (p - 1) : Nat) : Int) + 1 := by
    have hd := nat_dvd_diff_of_mod_eq (a := fact (p - 1)) (b := p - 1)
      (by rw [hwil, Nat.mod_eq_of_lt (by have := hp.1; omega)])
    obtain ⟨k, hk⟩ := hd
    refine ⟨k + 1, ?_⟩
    have := hp.1
    have : ((fact (p - 1) : Nat) : Int) + 1 =
        (((fact (p - 1) : Nat) : Int) - ((p - 1 : Nat) : Int)) + (p : Int) := by omega
    rw [this, hk, Int.mul_add, Int.mul_one]
  have hf_eq : ((fact (p - 1) : Nat) : Int) =
      ((fact h : Nat) : Int) * ((prodRange (fun k => p - k) h : Nat) : Int) := by
    dsimp only [h]; rw [hsplit]; simp
  rw [← hf_eq] at hmul
  have hsum : (p : Int) ∣ ((fact h : Nat) : Int) * ((fact h : Nat) : Int) + 1 := by
    have : ((fact h : Nat) : Int) * ((fact h : Nat) : Int) + 1 =
        (((fact (p - 1) : Nat) : Int) + 1) -
        (((fact (p - 1) : Nat) : Int) - ((fact h : Nat) : Int) * ((fact h : Nat) : Int)) := by omega
    rw [this]
    exact Int.dvd_sub hwil_int hmul
  have hnat : ((fact h ^ 2 + 1 : Nat) : Int) = ((fact h : Nat) : Int) * ((fact h : Nat) : Int) + 1 := by
    rw [Nat.pow_two]; simp
  rw [← hnat] at hsum
  exact Int.ofNat_dvd.mp hsum

-- Ideal membership in Z[i]: I = (p, x + i)
def InGaussIdeal (p x : Nat) (z : GaussInt) : Prop :=
  ∃ u v : GaussInt, z = ((GaussInt.ofInt p).mul u).add ((⟨(x : Int), 1⟩ : GaussInt).mul v)

theorem in_gauss_ideal_p (p x : Nat) : InGaussIdeal p x (GaussInt.ofInt p) := by
  refine ⟨GaussInt.one, GaussInt.zero, ?_⟩
  unfold GaussInt.ofInt GaussInt.one GaussInt.zero GaussInt.mul GaussInt.add
  simp

theorem in_gauss_ideal_xi (p x : Nat) : InGaussIdeal p x ⟨(x : Int), 1⟩ := by
  refine ⟨GaussInt.zero, GaussInt.one, ?_⟩
  unfold GaussInt.ofInt GaussInt.one GaussInt.zero GaussInt.mul GaussInt.add
  simp

theorem in_gauss_ideal_sub {p x : Nat} {z w : GaussInt}
    (hz : InGaussIdeal p x z) (hw : InGaussIdeal p x w) :
    InGaussIdeal p x (z.sub w) := by
  obtain ⟨u1, v1, rfl⟩ := hz
  obtain ⟨u2, v2, rfl⟩ := hw
  refine ⟨u1.sub u2, v1.sub v2, ?_⟩
  rw [gauss_mul_sub, gauss_mul_sub]
  unfold GaussInt.add GaussInt.sub
  simp; constructor <;> omega

theorem in_gauss_ideal_mul {p x : Nat} {z : GaussInt} (q : GaussInt)
    (hz : InGaussIdeal p x z) : InGaussIdeal p x (z.mul q) := by
  obtain ⟨u, v, rfl⟩ := hz
  refine ⟨u.mul q, v.mul q, ?_⟩
  rw [gauss_mul_comm, gauss_mul_add, gauss_mul_comm q, gauss_mul_comm q,
      gauss_mul_assoc, gauss_mul_assoc]

theorem nat_exists_min {P : Nat → Prop} (hex : ∃ n, P n) :
    ∃ m, P m ∧ ∀ k, k < m → ¬ P k := by
  have hstrong : ∀ n, P n → ∃ m, P m ∧ ∀ k, k < m → ¬ P k := by
    refine nat_strong_ind (P := fun n => P n → ∃ m, P m ∧ ∀ k, k < m → ¬ P k) ?_
    intro n ih hn
    by_cases hlt : ∃ k, k < n ∧ P k
    · obtain ⟨k, hkn, hpk⟩ := hlt
      exact ih k hkn hpk
    · refine ⟨n, hn, ?_⟩
      intro k hkn hpk
      exact hlt ⟨k, hkn, hpk⟩
  obtain ⟨n, hn⟩ := hex
  exact hstrong n hn

-- MASTER THEOREM 2: UNIVERSAL FERMAT'S CHRISTMAS TWO-SQUARE THEOREM
theorem fermat_two_squares_universal {p : Nat} (hp : Prime p) (hmod : p % 4 = 1) :
    ∃ a b : Nat, a ^ 2 + b ^ 2 = p := by
  have hwil := wilson_sqrt_neg_one hp hmod
  let x := fact ((p - 1) / 2)
  have hx : p ∣ x ^ 2 + 1 := hwil
  have hex_norm : ∃ n : Nat, 0 < n ∧ ∃ z : GaussInt, InGaussIdeal p x z ∧ z.norm = n := by
    refine ⟨(GaussInt.ofInt p).norm, ?_, GaussInt.ofInt p, in_gauss_ideal_p p x, rfl⟩
    unfold GaussInt.ofInt GaussInt.norm
    have := hp.1
    have : 0 < p * p := Nat.mul_pos (by omega) (by omega)
    simpa using this
  obtain ⟨m, ⟨hm_pos, g, hg_in, hg_norm⟩, hm_min⟩ := nat_exists_min hex_norm
  have hg_ne0 : g ≠ GaussInt.zero := by
    intro h0; rw [h0] at hg_norm; simp [GaussInt.zero, GaussInt.norm] at hg_norm; omega
  have hg_div_ideal : ∀ z : GaussInt, InGaussIdeal p x z → ∃ q : GaussInt, z = g.mul q := by
    intro z hz
    obtain ⟨q, r, hqr, hr_lt⟩ := gauss_euclidean_div z g hg_ne0
    have hr_in : InGaussIdeal p x r := by
      have hreq : r = z.sub (g.mul q) := by
        rw [hqr]
        cases g.mul q; cases r; unfold GaussInt.add GaussInt.sub; simp; constructor <;> omega
      rw [hreq]
      exact in_gauss_ideal_sub hz (in_gauss_ideal_mul q hg_in)
    have hr0 : r.norm = 0 := by
      by_cases hpos : 0 < r.norm
      · exfalso
        have hlt_m : r.norm < m := by omega
        exact hm_min r.norm hlt_m ⟨hpos, r, hr_in, rfl⟩
      · omega
    have hrz : r = GaussInt.zero := (gauss_norm_eq_zero_iff r).mp hr0
    refine ⟨q, ?_⟩
    rw [hqr, hrz]
    cases g.mul q; unfold GaussInt.add GaussInt.zero; simp
  obtain ⟨qp, hqp⟩ := hg_div_ideal (GaussInt.ofInt p) (in_gauss_ideal_p p x)
  obtain ⟨qxi, hqxi⟩ := hg_div_ideal ⟨(x : Int), 1⟩ (in_gauss_ideal_xi p x)
  have hnorm_p : (GaussInt.ofInt p).norm = p * p := by
    unfold GaussInt.ofInt GaussInt.norm; simp
  have hdiv_pp : m ∣ p * p := by
    refine ⟨qp.norm, ?_⟩
    have := congrArg GaussInt.norm hqp
    rw [hnorm_p, gauss_norm_mul, hg_norm] at this
    exact this
  have hm_cases : m = 1 ∨ m = p ∨ m = p * p := by
    by_cases hpm : p ∣ m
    · obtain ⟨k, hk⟩ := hpm
      rw [hk] at hdiv_pp
      obtain ⟨j, hj⟩ := hdiv_pp
      have hkj : p = k * j := by
        have : p * p = p * (k * j) := by rw [← Nat.mul_assoc, ← hj]
        exact Nat.eq_of_mul_eq_mul_left (prime_pos hp) this
      rcases hp.2 k ⟨j, hkj⟩ with hk1 | hkp
      · right; left; rw [hk, hk1, Nat.mul_one]
      · right; right; rw [hk, hkp]
    · left
      have hcop : Nat.gcd m p = 1 := gcd_eq_one_of_prime_not_dvd hp hpm
      obtain ⟨r, hr⟩ := hdiv_pp
      have hpr : p ∣ r := by
        have hd1 : p ∣ m * r := ⟨p, hr.symm⟩
        rcases euclid_lemma_nat hp hd1 with h1 | h2
        · exact absurd h1 hpm
        · exact h2
      obtain ⟨r', rfl⟩ := hpr
      have hp_eq : p = m * r' := by
        have : p * p = p * (m * r') := by
          rw [hr, ← Nat.mul_assoc, Nat.mul_comm m p, Nat.mul_assoc]
        exact Nat.eq_of_mul_eq_mul_left (prime_pos hp) this
      rcases hp.2 m ⟨r', hp_eq⟩ with h1 | h2
      · exact h1
      · exfalso; exact hpm (h2 ▸ Nat.dvd_refl p)
  rcases hm_cases with hm1 | hmp | hmpp
  · -- Case m = 1 impossible because p | x^2 + 1
    exfalso
    have h1_in : InGaussIdeal p x GaussInt.one := by
      have hgc : g.mul g.conj = GaussInt.one := by
        rw [gauss_mul_conj, gauss_normInt_eq_norm, hg_norm, hm1]
        rfl
      rw [← hgc]
      exact in_gauss_ideal_mul g.conj hg_in
    obtain ⟨u, v, huv⟩ := h1_in
    let xbar : GaussInt := ⟨(x : Int), -1⟩
    have hmul_xbar := congrArg (fun w => w.mul xbar) huv
    have hlhs : GaussInt.one.mul xbar = xbar := by
      unfold GaussInt.one GaussInt.mul; simp
    have hxx : (⟨(x : Int), 1⟩ : GaussInt).mul xbar = GaussInt.ofInt ((x ^ 2 + 1 : Nat) : Int) := by
      unfold GaussInt.mul GaussInt.ofInt xbar
      rw [Nat.pow_two]
      simp
      omega
    have hrhs : (((GaussInt.ofInt p).mul u).add ((⟨(x : Int), 1⟩ : GaussInt).mul v)).mul xbar =
        ((GaussInt.ofInt p).mul (u.mul xbar)).add ((GaussInt.ofInt ((x ^ 2 + 1 : Nat) : Int)).mul v) := by
      rw [gauss_mul_comm, gauss_mul_add, gauss_mul_comm xbar, gauss_mul_comm xbar,
          gauss_mul_assoc, gauss_mul_assoc, gauss_mul_comm v xbar,
          ← gauss_mul_assoc (⟨(x : Int), 1⟩ : GaussInt) xbar v, hxx]
    rw [hlhs, hrhs] at hmul_xbar
    have him := congrArg GaussInt.im hmul_xbar
    obtain ⟨k, hk⟩ := hx
    have hxp : ((x ^ 2 + 1 : Nat) : Int) = (p : Int) * (k : Int) := by rw [hk]; simp
    unfold GaussInt.add GaussInt.mul GaussInt.ofInt xbar at him
    simp only [Int.zero_mul, Int.add_zero] at him
    rw [hxp] at him
    have hd_neg1 : (p : Int) ∣ (-1 : Int) := by
      refine ⟨(u.mul ⟨(x : Int), -1⟩).im + (k : Int) * v.im, ?_⟩
      rw [Int.mul_add, ← Int.mul_assoc]
      exact him
    have hd1 : p ∣ 1 := Int.ofNat_dvd.mp (Int.dvd_neg.mp hd_neg1)
    have : p ≤ 1 := Nat.le_of_dvd (by decide) hd1
    have := hp.1
    omega
  · -- Case m = p: SUCCESS!
    refine ⟨g.re.natAbs, g.im.natAbs, ?_⟩
    rw [Nat.pow_two, Nat.pow_two]
    have : g.norm = p := by rw [hg_norm, hmp]
    exact this
  · -- Case m = p * p impossible because g | x + i
    exfalso
    have hqp_norm : qp.norm = 1 := by
      have h1 := congrArg GaussInt.norm hqp
      rw [hnorm_p, gauss_norm_mul, hg_norm, hmpp] at h1
      have hpos : 0 < p * p := Nat.mul_pos (prime_pos hp) (prime_pos hp)
      have : p * p * 1 = p * p * qp.norm := by rw [Nat.mul_one]; exact h1
      exact (Nat.eq_of_mul_eq_mul_left hpos this).symm
    have hqp_inv : qp.mul qp.conj = GaussInt.one := by
      rw [gauss_mul_conj, gauss_normInt_eq_norm, hqp_norm]; rfl
    have hg_eq : g = (GaussInt.ofInt p).mul qp.conj := by
      have h1 := congrArg (fun w => w.mul qp.conj) hqp
      rw [gauss_mul_assoc, hqp_inv] at h1
      have h2 : g.mul GaussInt.one = g := by
        cases g; unfold GaussInt.mul GaussInt.one; simp
      rw [h2] at h1
      exact h1.symm
    rw [hg_eq, gauss_mul_assoc] at hqxi
    have him := congrArg GaussInt.im hqxi
    unfold GaussInt.ofInt GaussInt.mul at him
    simp only [Int.zero_mul, Int.add_zero] at him
    have hd1 : p ∣ 1 := Int.ofNat_dvd.mp ⟨(qp.conj.mul qxi).im, him⟩
    have : p ≤ 1 := Nat.le_of_dvd (by decide) hd1
    have := hp.1
    omega

theorem sq_mod_four (n : Nat) : (n ^ 2) % 4 = 0 ∨ (n ^ 2) % 4 = 1 := by
  rw [Nat.pow_two, Nat.mul_mod]
  have : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases this with h | h | h | h <;> rw [h] <;> decide

theorem two_squares_impossible_mod4_eq3 {n : Nat} (h : n % 4 = 3) :
    ¬ ∃ a b : Nat, a ^ 2 + b ^ 2 = n := by
  intro ⟨a, b, hab⟩
  have ha := sq_mod_four a
  have hb := sq_mod_four b
  have hsum : (a ^ 2 + b ^ 2) % 4 = 3 := by rw [hab, h]
  rw [Nat.add_mod] at hsum
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] at hsum <;> omega

theorem fermat_two_squares_prime_iff {p : Nat} (hp : OddPrime p) :
    (∃ a b : Nat, a ^ 2 + b ^ 2 = p) ↔ p % 4 = 1 := by
  constructor
  · intro hex
    have hp_odd := hp.2
    by_cases h1 : p % 4 = 1
    · exact h1
    · have h3 : p % 4 = 3 := by omega
      exact absurd hex (two_squares_impossible_mod4_eq3 h3)
  · exact fermat_two_squares_universal hp.1

-- ============================================================================
-- SECTION 5: Euler 4-Square Identity, Pigeonhole, Descent & Lagrange 4-Square
-- ============================================================================

def sum4Sq (a b c d : Nat) : Nat := a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2
def sum4SqInt (a b c d : Int) : Int := a * a + b * b + c * c + d * d

theorem int_sq_expand4 (x y z w : Int) :
    (x + y + z + w) * (x + y + z + w) =
    x * x + y * y + z * z + w * w +
    2 * (x * y + x * z + x * w + y * z + y * w + z * w) := by
  rw [Int.add_mul, Int.add_mul, Int.add_mul]
  rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add,
      Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
  have c1 : y * x = x * y := Int.mul_comm _ _
  have c2 : z * x = x * z := Int.mul_comm _ _
  have c3 : w * x = x * w := Int.mul_comm _ _
  have c4 : z * y = y * z := Int.mul_comm _ _
  have c5 : w * y = y * w := Int.mul_comm _ _
  have c6 : w * z = z * w := Int.mul_comm _ _
  rw [c1, c2, c3, c4, c5, c6]
  omega

theorem euler_four_square_identity_int (a0 a1 a2 a3 b0 b1 b2 b3 : Int) :
    sum4SqInt
      (a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3)
      (a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2)
      (a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1)
      (a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0) =
    sum4SqInt a0 a1 a2 a3 * sum4SqInt b0 b1 b2 b3 := by
  unfold sum4SqInt
  have h0 : (a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3) =
      (a0 * b0) + (-(a1 * b1)) + (-(a2 * b2)) + (-(a3 * b3)) := by omega
  have h1 : (a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2) =
      (a0 * b1) + (a1 * b0) + (a2 * b3) + (-(a3 * b2)) := by omega
  have h2 : (a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1) =
      (a0 * b2) + (-(a1 * b3)) + (a2 * b0) + (a3 * b1) := by omega
  have h3 : (a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0) =
      (a0 * b3) + (a1 * b2) + (-(a2 * b1)) + (a3 * b0) := by omega
  rw [h0, h1, h2, h3]
  rw [int_sq_expand4, int_sq_expand4, int_sq_expand4, int_sq_expand4]
  simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]
  have e00 : (a0 * b0) * (a0 * b0) = (a0 * a0) * (b0 * b0) := int_mul4_rearrange a0 b0 a0 b0
  have e11 : (a1 * b1) * (a1 * b1) = (a1 * a1) * (b1 * b1) := int_mul4_rearrange a1 b1 a1 b1
  have e22 : (a2 * b2) * (a2 * b2) = (a2 * a2) * (b2 * b2) := int_mul4_rearrange a2 b2 a2 b2
  have e33 : (a3 * b3) * (a3 * b3) = (a3 * a3) * (b3 * b3) := int_mul4_rearrange a3 b3 a3 b3
  have e01 : (a0 * b1) * (a0 * b1) = (a0 * a0) * (b1 * b1) := int_mul4_rearrange a0 b1 a0 b1
  have e10 : (a1 * b0) * (a1 * b0) = (a1 * a1) * (b0 * b0) := int_mul4_rearrange a1 b0 a1 b0
  have e23 : (a2 * b3) * (a2 * b3) = (a2 * a2) * (b3 * b3) := int_mul4_rearrange a2 b3 a2 b3
  have e32 : (a3 * b2) * (a3 * b2) = (a3 * a3) * (b2 * b2) := int_mul4_rearrange a3 b2 a3 b2
  have e02 : (a0 * b2) * (a0 * b2) = (a0 * a0) * (b2 * b2) := int_mul4_rearrange a0 b2 a0 b2
  have e13 : (a1 * b3) * (a1 * b3) = (a1 * a1) * (b3 * b3) := int_mul4_rearrange a1 b3 a1 b3
  have e20 : (a2 * b0) * (a2 * b0) = (a2 * a2) * (b0 * b0) := int_mul4_rearrange a2 b0 a2 b0
  have e31 : (a3 * b1) * (a3 * b1) = (a3 * a3) * (b1 * b1) := int_mul4_rearrange a3 b1 a3 b1
  have e03 : (a0 * b3) * (a0 * b3) = (a0 * a0) * (b3 * b3) := int_mul4_rearrange a0 b3 a0 b3
  have e12 : (a1 * b2) * (a1 * b2) = (a1 * a1) * (b2 * b2) := int_mul4_rearrange a1 b2 a1 b2
  have e21 : (a2 * b1) * (a2 * b1) = (a2 * a2) * (b1 * b1) := int_mul4_rearrange a2 b1 a2 b1
  have e30 : (a3 * b0) * (a3 * b0) = (a3 * a3) * (b0 * b0) := int_mul4_rearrange a3 b0 a3 b0
  -- 12 cross-term cancellations
  have x1 : (a0 * b0) * (a1 * b1) = (a0 * b1) * (a1 * b0) := by
    rw [int_mul4_rearrange a0 b0 a1 b1, int_mul4_rearrange a0 b1 a1 b0, Int.mul_comm b0 b1]
  have x2 : (a0 * b0) * (a2 * b2) = (a0 * b2) * (a2 * b0) := by
    rw [int_mul4_rearrange a0 b0 a2 b2, int_mul4_rearrange a0 b2 a2 b0, Int.mul_comm b0 b2]
  have x3 : (a0 * b0) * (a3 * b3) = (a0 * b3) * (a3 * b0) := by
    rw [int_mul4_rearrange a0 b0 a3 b3, int_mul4_rearrange a0 b3 a3 b0, Int.mul_comm b0 b3]
  have x4 : (a1 * b1) * (a2 * b2) = (a1 * b2) * (a2 * b1) := by
    rw [int_mul4_rearrange a1 b1 a2 b2, int_mul4_rearrange a1 b2 a2 b1, Int.mul_comm b1 b2]
  have x5 : (a1 * b1) * (a3 * b3) = (a1 * b3) * (a3 * b1) := by
    rw [int_mul4_rearrange a1 b1 a3 b3, int_mul4_rearrange a1 b3 a3 b1, Int.mul_comm b1 b3]
  have x6 : (a2 * b2) * (a3 * b3) = (a2 * b3) * (a3 * b2) := by
    rw [int_mul4_rearrange a2 b2 a3 b3, int_mul4_rearrange a2 b3 a3 b2, Int.mul_comm b2 b3]
  have x7 : (a0 * b1) * (a2 * b3) = (a0 * b3) * (a2 * b1) := by
    rw [int_mul4_rearrange a0 b1 a2 b3, int_mul4_rearrange a0 b3 a2 b1, Int.mul_comm b1 b3]
  have x8 : (a0 * b1) * (a3 * b2) = (a0 * b2) * (a3 * b1) := by
    rw [int_mul4_rearrange a0 b1 a3 b2, int_mul4_rearrange a0 b2 a3 b1, Int.mul_comm b1 b2]
  have x9 : (a1 * b0) * (a2 * b3) = (a1 * b3) * (a2 * b0) := by
    rw [int_mul4_rearrange a1 b0 a2 b3, int_mul4_rearrange a1 b3 a2 b0, Int.mul_comm b0 b3]
  have x10 : (a1 * b0) * (a3 * b2) = (a1 * b2) * (a3 * b0) := by
    rw [int_mul4_rearrange a1 b0 a3 b2, int_mul4_rearrange a1 b2 a3 b0, Int.mul_comm b0 b2]
  have x11 : (a0 * b2) * (a1 * b3) = (a0 * b3) * (a1 * b2) := by
    rw [int_mul4_rearrange a0 b2 a1 b3, int_mul4_rearrange a0 b3 a1 b2, Int.mul_comm b2 b3]
  have x12 : (a1 * b3) * (a3 * b1) = (a1 * b3) * (a3 * b1) := rfl
  have x13 : (a2 * b0) * (a3 * b1) = (a2 * b1) * (a3 * b0) := by
    rw [int_mul4_rearrange a2 b0 a3 b1, int_mul4_rearrange a2 b1 a3 b0, Int.mul_comm b0 b1]
  have hrhs : (a0 * a0 + a1 * a1 + a2 * a2 + a3 * a3) * (b0 * b0 + b1 * b1 + b2 * b2 + b3 * b3) =
      (a0 * a0) * (b0 * b0) + (a0 * a0) * (b1 * b1) + (a0 * a0) * (b2 * b2) + (a0 * a0) * (b3 * b3) +
      (a1 * a1) * (b0 * b0) + (a1 * a1) * (b1 * b1) + (a1 * a1) * (b2 * b2) + (a1 * a1) * (b3 * b3) +
      (a2 * a2) * (b0 * b0) + (a2 * a2) * (b1 * b1) + (a2 * a2) * (b2 * b2) + (a2 * a2) * (b3 * b3) +
      (a3 * a3) * (b0 * b0) + (a3 * a3) * (b1 * b1) + (a3 * a3) * (b2 * b2) + (a3 * a3) * (b3 * b3) := by
    rw [Int.add_mul, Int.add_mul, Int.add_mul]
    rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add,
        Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    omega
  rw [hrhs, e00, e11, e22, e33, e01, e10, e23, e32, e02, e13, e20, e31, e03, e12, e21, e30]
  rw [x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x13]
  omega

theorem euler_four_square_conj_int (a b c d x0 x1 x2 x3 : Int) :
    sum4SqInt
      (a * x0 + b * x1 + c * x2 + d * x3)
      (a * x1 - b * x0 + c * x3 - d * x2)
      (a * x2 - b * x3 - c * x0 + d * x1)
      (a * x3 + b * x2 - c * x1 - d * x0) =
    sum4SqInt a b c d * sum4SqInt x0 x1 x2 x3 := by
  have h := euler_four_square_identity_int a b c d x0 (-x1) (-x2) (-x3)
  have hsq : sum4SqInt x0 (-x1) (-x2) (-x3) = sum4SqInt x0 x1 x2 x3 := by
    unfold sum4SqInt; simp only [Int.neg_mul_neg]
  rw [hsq] at h
  rw [← h]
  unfold sum4SqInt
  simp only [Int.mul_neg]
  have s0 : a * x0 + b * x1 + c * x2 + d * x3 = a * x0 - -(b * x1) - -(c * x2) - -(d * x3) := by omega
  have s1 : a * x1 - b * x0 + c * x3 - d * x2 = -(-(a * x1) + b * x0 + -(c * x3) - -(d * x2)) := by omega
  have s2 : a * x2 - b * x3 - c * x0 + d * x1 = -(-(a * x2) - -(b * x3) + c * x0 + -(d * x1)) := by omega
  have s3 : a * x3 + b * x2 - c * x1 - d * x0 = -(-(a * x3) + -(b * x2) - -(c * x1) + d * x0) := by omega
  rw [s0, s1, s2, s3]
  simp only [Int.neg_mul_neg]

theorem euler_four_square_identity_nat {m n : Nat}
    (hm : ∃ a0 a1 a2 a3 : Nat, sum4Sq a0 a1 a2 a3 = m)
    (hn : ∃ b0 b1 b2 b3 : Nat, sum4Sq b0 b1 b2 b3 = n) :
    ∃ c0 c1 c2 c3 : Nat, sum4Sq c0 c1 c2 c3 = m * n := by
  obtain ⟨a0, a1, a2, a3, ha⟩ := hm
  obtain ⟨b0, b1, b2, b3, hb⟩ := hn
  let c0 : Int := (a0 : Int) * b0 - a1 * b1 - a2 * b2 - a3 * b3
  let c1 : Int := (a0 : Int) * b1 + a1 * b0 + a2 * b3 - a3 * b2
  let c2 : Int := (a0 : Int) * b2 - a1 * b3 + a2 * b0 + a3 * b1
  let c3 : Int := (a0 : Int) * b3 + a1 * b2 - a2 * b1 + a3 * b0
  refine ⟨c0.natAbs, c1.natAbs, c2.natAbs, c3.natAbs, ?_⟩
  have hid := euler_four_square_identity_int a0 a1 a2 a3 b0 b1 b2 b3
  have ha_i : sum4SqInt a0 a1 a2 a3 = (m : Int) := by
    unfold sum4SqInt; rw [← ha]; unfold sum4Sq; simp [Nat.pow_two]
  have hb_i : sum4SqInt b0 b1 b2 b3 = (n : Int) := by
    unfold sum4SqInt; rw [← hb]; unfold sum4Sq; simp [Nat.pow_two]
  have hc_i : sum4SqInt c0 c1 c2 c3 = ((sum4Sq c0.natAbs c1.natAbs c2.natAbs c3.natAbs : Nat) : Int) := by
    unfold sum4SqInt sum4Sq
    rw [int_sq_eq_natAbs_sq c0, int_sq_eq_natAbs_sq c1, int_sq_eq_natAbs_sq c2, int_sq_eq_natAbs_sq c3]
    simp [Nat.pow_two]
  have hEq : ((sum4Sq c0.natAbs c1.natAbs c2.natAbs c3.natAbs : Nat) : Int) = ((m * n : Nat) : Int) := by
    rw [← hc_i, Int.natCast_mul, ← ha_i, ← hb_i]
    exact hid
  exact Int.ofNat.inj hEq

-- Universal Pigeonhole Principle on {0, ..., p-1}
theorem nodup_lt_length_le :
    ∀ n : Nat, ∀ L : List Nat, L.Nodup → (∀ x, x ∈ L → x < n) → L.length ≤ n := by
  intro n
  induction n with
  | zero =>
    intro L _ hlt
    cases L with
    | nil => simp
    | cons a _ =>
      have := hlt a (List.mem_cons_self ..)
      omega
  | succ n ih =>
    intro L hnd hlt
    by_cases hmem : n ∈ L
    · have hnd' : (L.erase n).Nodup := hnd.erase n
      have hlt' : ∀ x, x ∈ L.erase n → x < n := by
        intro x hx
        have h1 := (mem_erase_iff_of_nodup hnd).mp hx
        have h2 := hlt x h1.2
        omega
      have hle := ih (L.erase n) hnd' hlt'
      have hel := List.length_erase_of_mem hmem
      have hpos : 0 < L.length := List.length_pos_of_mem hmem
      omega
    · have hlt' : ∀ x, x ∈ L → x < n := by
        intro x hx
        have h1 := hlt x hx
        have hne : x ≠ n := fun h => hmem (h ▸ hx)
        omega
      have hle := ih L hnd hlt'
      omega

theorem pigeonhole_mod_p {p : Nat} {A B : List Nat}
    (hndA : A.Nodup) (hndB : B.Nodup)
    (hltA : ∀ x, x ∈ A → x < p) (hltB : ∀ x, x ∈ B → x < p)
    (hlen : A.length + B.length > p) :
    ∃ x : Nat, x ∈ A ∧ x ∈ B := by
  by_cases hex : ∃ x : Nat, x ∈ A ∧ x ∈ B
  · exact hex
  · exfalso
    have hndAB : (A ++ B).Nodup := by
      rw [List.nodup_append]
      refine ⟨hndA, hndB, ?_⟩
      intro a ha b hb hab
      subst hab
      exact hex ⟨a, ha, hb⟩
    have hltAB : ∀ x, x ∈ A ++ B → x < p := by
      intro x hx
      rw [List.mem_append] at hx
      rcases hx with h | h
      · exact hltA x h
      · exact hltB x h
    have hle := nodup_lt_length_le p (A ++ B) hndAB hltAB
    rw [List.length_append] at hle
    omega

theorem prime_sum_two_sq_plus_one {p : Nat} (hp : OddPrime p) :
    ∃ x y : Nat, x ≤ (p - 1) / 2 ∧ y ≤ (p - 1) / 2 ∧ p ∣ x * x + y * y + 1 := by
  have hp3 := odd_prime_ge_three hp
  let k := (p + 1) / 2
  have hk : 2 * k = p + 1 := by have := hp.2; omega
  let A := (range0 k).map (fun x => (x * x) % p)
  let B := (range0 k).map (fun y => (p - 1 - (y * y) % p) % p)
  have hndA : A.Nodup := by
    apply nodup_map_of_inj (range0_nodup k)
    intro x1 x2 hx1 hx2 heq
    have h1 := mem_range0.mp hx1
    have h2 := mem_range0.mp hx2
    rcases mod_sq_eq_sq hp.1 heq with hs | hsum
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hs
      exact hs
    · have hlt : x1 + x2 < p := by omega
      rw [Nat.mod_eq_of_lt hlt] at hsum
      omega
  have hndB : B.Nodup := by
    apply nodup_map_of_inj (range0_nodup k)
    intro y1 y2 hy1 hy2 heq
    have h1 := mem_range0.mp hy1
    have h2 := mem_range0.mp hy2
    have hr1 : (y1 * y1) % p < p := Nat.mod_lt _ (prime_pos hp.1)
    have hr2 : (y2 * y2) % p < p := Nat.mod_lt _ (prime_pos hp.1)
    have hsub1 : p - 1 - (y1 * y1) % p < p := by omega
    have hsub2 : p - 1 - (y2 * y2) % p < p := by omega
    rw [Nat.mod_eq_of_lt hsub1, Nat.mod_eq_of_lt hsub2] at heq
    have hsq : (y1 * y1) % p = (y2 * y2) % p := by omega
    rcases mod_sq_eq_sq hp.1 hsq with hs | hsum
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hs
      exact hs
    · have hlt : y1 + y2 < p := by omega
      rw [Nat.mod_eq_of_lt hlt] at hsum
      omega
  have hltA : ∀ z, z ∈ A → z < p := by
    intro z hz
    rw [List.mem_map] at hz
    obtain ⟨x, _, rfl⟩ := hz
    exact Nat.mod_lt _ (prime_pos hp.1)
  have hltB : ∀ z, z ∈ B → z < p := by
    intro z hz
    rw [List.mem_map] at hz
    obtain ⟨y, _, rfl⟩ := hz
    exact Nat.mod_lt _ (prime_pos hp.1)
  have hlen : A.length + B.length > p := by
    simp [A, B, range0_length]; omega
  obtain ⟨z, hzA, hzB⟩ := pigeonhole_mod_p hndA hndB hltA hltB hlen
  rw [List.mem_map] at hzA hzB
  obtain ⟨x, hx, hzx⟩ := hzA
  obtain ⟨y, hy, hzy⟩ := hzB
  have hx' := mem_range0.mp hx
  have hy' := mem_range0.mp hy
  refine ⟨x, y, by omega, by omega, ?_⟩
  have hry : (y * y) % p < p := Nat.mod_lt _ (prime_pos hp.1)
  have hsub : p - 1 - (y * y) % p < p := by omega
  rw [Nat.mod_eq_of_lt hsub] at hzy
  have heq : (x * x) % p = p - 1 - (y * y) % p := by rw [hzx, ← hzy]
  have hmod0 : (x * x + y * y + 1) % p = 0 := by
    have h1 : (x * x + y * y + 1) % p = ((x * x) % p + (y * y) % p + 1) % p := by
      rw [Nat.add_mod (x * x + y * y), Nat.add_mod (x * x), Nat.add_mod ((x * x) % p + (y * y) % p)]
    rw [h1, heq]
    have hp_eq : p - 1 - (y * y) % p + (y * y) % p + 1 = p := by omega
    rw [hp_eq, Nat.mod_self]
  exact Nat.dvd_of_mod_eq_zero hmod0

theorem prime_exists_small_mult_4sq {p : Nat} (hp : OddPrime p) :
    ∃ (m : Nat) (a b c d : Int), 1 ≤ m ∧ m < p ∧ sum4SqInt a b c d = (m : Int) * (p : Int) := by
  obtain ⟨x, y, hx, hy, hd⟩ := prime_sum_two_sq_plus_one hp
  obtain ⟨m, hm⟩ := hd
  have hp3 := odd_prime_ge_three hp
  have hm_pos : 1 ≤ m := by
    by_cases h0 : m = 0
    · rw [h0] at hm; simp at hm
    · omega
  have hm_lt : m < p := by
    have h1 : x * x ≤ ((p - 1) / 2) * ((p - 1) / 2) := Nat.mul_le_mul hx hx
    have h2 : y * y ≤ ((p - 1) / 2) * ((p - 1) / 2) := Nat.mul_le_mul hy hy
    have h3 : 4 * (x * x + y * y + 1) < 4 * (p * p) := by
      have hsq : 4 * (((p - 1) / 2) * ((p - 1) / 2)) = (p - 1) * (p - 1) := by
        have h2h : 2 * ((p - 1) / 2) = p - 1 := by have := hp.2; omega
        calc
          4 * (((p - 1) / 2) * ((p - 1) / 2))
              = (2 * ((p - 1) / 2)) * (2 * ((p - 1) / 2)) := by
                rw [Nat.mul_assoc 2, ← Nat.mul_assoc ((p - 1) / 2) 2,
                    Nat.mul_comm ((p - 1) / 2) 2, Nat.mul_assoc 2, ← Nat.mul_assoc 2 2]
          _ = (p - 1) * (p - 1) := by rw [h2h]
      have hpm1_sq : (p - 1) * (p - 1) + 2 * p = p * p + 1 := by
        have hp_eq : p = (p - 1) + 1 := by omega
        conv => rhs; rw [hp_eq, Nat.add_mul, Nat.mul_add, Nat.mul_add]
        omega
      have : 4 * (x * x + y * y + 1) ≤ 2 * ((p - 1) * (p - 1)) + 4 := by
        rw [Nat.mul_add, Nat.mul_add]
        have : 4 * (x * x) ≤ (p - 1) * (p - 1) := by
          calc 4 * (x * x) ≤ 4 * (((p - 1) / 2) * ((p - 1) / 2)) := Nat.mul_le_mul_left 4 h1
            _ = (p - 1) * (p - 1) := hsq
        have : 4 * (y * y) ≤ (p - 1) * (p - 1) := by
          calc 4 * (y * y) ≤ 4 * (((p - 1) / 2) * ((p - 1) / 2)) := Nat.mul_le_mul_left 4 h2
            _ = (p - 1) * (p - 1) := hsq
        omega
      have hlt_pp : 2 * ((p - 1) * (p - 1)) + 4 < 4 * (p * p) := by
        have : (p - 1) * (p - 1) < p * p := Nat.mul_lt_mul_of_pos_right (by omega) (by omega) |>
          fun h' => Nat.lt_trans (Nat.mul_lt_mul_of_pos_left (by omega) (by omega)) h'
        omega
      omega
    have hlt_p : p * m < p * p := by rw [← hm]; omega
    exact Nat.lt_of_mul_lt_mul_left hlt_p
  refine ⟨m, (x : Int), (y : Int), 1, 0, hm_pos, hm_lt, ?_⟩
  unfold sum4SqInt
  have : ((x * x + y * y + 1 : Nat) : Int) = (m : Int) * (p : Int) := by
    rw [hm, Nat.mul_comm]; simp
  simp only [Int.mul_one, Int.mul_zero, Int.add_zero]
  simpa using this

-- Euler descent step: even m case
theorem euler_even_pair_identity (u1 u2 v1 v2 : Int)
    (h1 : (u1 + u2) % 2 = 0) (h2 : (v1 + v2) % 2 = 0) :
    2 * sum4SqInt ((u1 + u2) / 2) ((u1 - u2) / 2) ((v1 + v2) / 2) ((v1 - v2) / 2) =
    sum4SqInt u1 u2 v1 v2 := by
  have hd1 : 2 * ((u1 + u2) / 2) = u1 + u2 := by omega
  have hd2 : 2 * ((u1 - u2) / 2) = u1 - u2 := by omega
  have hd3 : 2 * ((v1 + v2) / 2) = v1 + v2 := by omega
  have hd4 : 2 * ((v1 - v2) / 2) = v1 - v2 := by omega
  have hsq : ∀ s t : Int, (s + t) * (s + t) + (s - t) * (s - t) = 2 * (s * s + t * t) := by
    intro s t
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have : t * s = s * t := Int.mul_comm _ _
    rw [this]; omega
  have h4mul : ∀ q : Int, 4 * (q * q) = (2 * q) * (2 * q) := by
    intro q
    calc
      4 * (q * q) = (2 * 2) * (q * q) := rfl
      _ = 2 * (2 * (q * q)) := Int.mul_assoc 2 2 (q * q)
      _ = 2 * ((2 * q) * q) := by rw [Int.mul_assoc 2 q q]
      _ = 2 * (q * (2 * q)) := by rw [Int.mul_comm (2 * q) q]
      _ = (2 * q) * (2 * q) := (Int.mul_assoc 2 q (2 * q)).symm
  unfold sum4SqInt
  have h2tot : 4 * (((u1 + u2) / 2) * ((u1 + u2) / 2) + ((u1 - u2) / 2) * ((u1 - u2) / 2) +
      ((v1 + v2) / 2) * ((v1 + v2) / 2) + ((v1 - v2) / 2) * ((v1 - v2) / 2)) =
      2 * (u1 * u1 + u2 * u2 + v1 * v1 + v2 * v2) := by
    rw [Int.mul_add, Int.mul_add, Int.mul_add, h4mul, h4mul, h4mul, h4mul,
        hd1, hd2, hd3, hd4]
    have hu := hsq u1 u2
    have hv := hsq v1 v2
    omega
  omega

theorem euler_descent_even {p m : Nat} {a b c d : Int}
    (hm_even : m % 2 = 0) (hm_gt1 : 1 < m)
    (hsum : sum4SqInt a b c d = (m : Int) * (p : Int)) :
    ∃ (m' : Nat) (a' b' c' d' : Int), 1 ≤ m' ∧ m' < m ∧
      sum4SqInt a' b' c' d' = (m' : Int) * (p : Int) := by
  have heven_sq : sum4SqInt a b c d % 2 = 0 := by
    rw [hsum]
    have : (m : Int) % 2 = 0 := by omega
    rw [Int.mul_emod, this]; simp
  have hpar_sq : ∀ x : Int, (x * x) % 2 = x % 2 := by
    intro x
    rw [Int.mul_emod]
    have : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases this with h | h <;> rw [h] <;> decide
  have hpar_sum : (a % 2 + b % 2 + c % 2 + d % 2) % 2 = 0 := by
    unfold sum4SqInt at heven_sq
    rw [Int.add_emod, Int.add_emod (a * a + b * b), Int.add_emod (a * a),
        hpar_sq a, hpar_sq b, hpar_sq c, hpar_sq d] at heven_sq
    omega
  refine ⟨m / 2, ?_⟩
  by_cases hab : a % 2 = b % 2
  · have hcd : c % 2 = d % 2 := by omega
    refine ⟨(a + b) / 2, (a - b) / 2, (c + d) / 2, (c - d) / 2, by omega, by omega, ?_⟩
    have hid := euler_even_pair_identity a b c d (by omega) (by omega)
    rw [hsum] at hid
    have hm2 : (m : Int) = 2 * ((m / 2 : Nat) : Int) := by omega
    rw [hm2, Int.mul_assoc] at hid
    omega
  · by_cases hac : a % 2 = c % 2
    · have hbd : b % 2 = d % 2 := by omega
      refine ⟨(a + c) / 2, (a - c) / 2, (b + d) / 2, (b - d) / 2, by omega, by omega, ?_⟩
      have hid := euler_even_pair_identity a c b d (by omega) (by omega)
      have hcomm : sum4SqInt a c b d = sum4SqInt a b c d := by unfold sum4SqInt; omega
      rw [hcomm, hsum] at hid
      have hm2 : (m : Int) = 2 * ((m / 2 : Nat) : Int) := by omega
      rw [hm2, Int.mul_assoc] at hid
      omega
    · have had : a % 2 = d % 2 := by omega
      have hbc : b % 2 = c % 2 := by omega
      refine ⟨(a + d) / 2, (a - d) / 2, (b + c) / 2, (b - c) / 2, by omega, by omega, ?_⟩
      have hid := euler_even_pair_identity a d b c (by omega) (by omega)
      have hcomm : sum4SqInt a d b c = sum4SqInt a b c d := by unfold sum4SqInt; omega
      rw [hcomm, hsum] at hid
      have hm2 : (m : Int) = 2 * ((m / 2 : Nat) : Int) := by omega
      rw [hm2, Int.mul_assoc] at hid
      omega

-- Balanced residue modulo odd m
theorem balanced_residue_odd (v : Int) (m : Nat) (hm_odd : m % 2 = 1) :
    ∃ x q : Int, v = (m : Int) * q + x ∧ 2 * x.natAbs < m := by
  have hm_i : (0 : Int) < (m : Int) := by omega
  let q0 := v / (m : Int)
  let r0 := v % (m : Int)
  have hdiv : (m : Int) * q0 + r0 = v := Int.mul_ediv_add_emod v (m : Int)
  have hr_nn : 0 ≤ r0 := Int.emod_nonneg v (by omega)
  have hr_lt : r0 < (m : Int) := Int.emod_lt_of_pos v hm_i
  by_cases hhalf : 2 * r0 < (m : Int)
  · exact ⟨r0, q0, by omega, by omega⟩
  · refine ⟨r0 - (m : Int), q0 + 1, ?_, ?_⟩
    · rw [Int.mul_add, Int.mul_one]; omega
    · omega

-- Euler descent step: odd m case (Hamilton conjugate quaternion descent)
theorem euler_descent_odd {p m : Nat} {a b c d : Int}
    (hp : OddPrime p) (hm_odd : m % 2 = 1) (hm_gt1 : 1 < m) (hm_ltp : m < p)
    (hsum : sum4SqInt a b c d = (m : Int) * (p : Int)) :
    ∃ (m' : Nat) (a' b' c' d' : Int), 1 ≤ m' ∧ m' < m ∧
      sum4SqInt a' b' c' d' = (m' : Int) * (p : Int) := by
  obtain ⟨x0, q0, ha, hx0⟩ := balanced_residue_odd a m hm_odd
  obtain ⟨x1, q1, hb, hx1⟩ := balanced_residue_odd b m hm_odd
  obtain ⟨x2, q2, hc, hx2⟩ := balanced_residue_odd c m hm_odd
  obtain ⟨x3, q3, hd, hx3⟩ := balanced_residue_odd d m hm_odd
  have hsq_mod : (m : Int) ∣ sum4SqInt x0 x1 x2 x3 := by
    have hdiff : sum4SqInt a b c d - sum4SqInt x0 x1 x2 x3 =
        (m : Int) * ((m : Int) * (q0 * q0 + q1 * q1 + q2 * q2 + q3 * q3) +
          2 * (q0 * x0 + q1 * x1 + q2 * x2 + q3 * x3)) := by
      unfold sum4SqInt
      rw [ha, hb, hc, hd]
      have hexp : ∀ q x : Int, ((m : Int) * q + x) * ((m : Int) * q + x) - x * x =
          (m : Int) * ((m : Int) * (q * q)) + 2 * ((m : Int) * (q * x)) := by
        intro q x
        rw [Int.add_mul, Int.mul_add, Int.mul_add]
        have h1 : ((m : Int) * q) * ((m : Int) * q) = (m : Int) * ((m : Int) * (q * q)) := by
          rw [int_mul4_rearrange (m : Int) q (m : Int) q, Int.mul_assoc]
        have h2 : ((m : Int) * q) * x = (m : Int) * (q * x) := Int.mul_assoc _ _ _
        have h3 : x * ((m : Int) * q) = (m : Int) * (q * x) := by
          rw [Int.mul_comm x, Int.mul_assoc]
        rw [h1, h2, h3]
        omega
      have h2m : ∀ t : Int, (m : Int) * (2 * t) = 2 * ((m : Int) * t) := by
        intro t
        rw [← Int.mul_assoc, Int.mul_comm (m : Int) 2, Int.mul_assoc]
      have e0 := hexp q0 x0
      have e1 := hexp q1 x1
      have e2 := hexp q2 x2
      have e3 := hexp q3 x3
      rw [Int.mul_add (m : Int), h2m]
      rw [Int.mul_add (m : Int), Int.mul_add (m : Int), Int.mul_add (m : Int)]
      rw [Int.mul_add (m : Int), Int.mul_add (m : Int), Int.mul_add (m : Int)]
      rw [Int.mul_add (m : Int), Int.mul_add (m : Int), Int.mul_add (m : Int)]
      omega
    have hd_ab : (m : Int) ∣ sum4SqInt a b c d := ⟨(p : Int), hsum⟩
    have hd_df : (m : Int) ∣ sum4SqInt a b c d - sum4SqInt x0 x1 x2 x3 := ⟨_, hdiff⟩
    have : sum4SqInt x0 x1 x2 x3 = sum4SqInt a b c d - (sum4SqInt a b c d - sum4SqInt x0 x1 x2 x3) := by omega
    rw [this]
    exact Int.dvd_sub hd_ab hd_df
  obtain ⟨m'_int, hm'_eq⟩ := hsq_mod
  have hx_nn : 0 ≤ sum4SqInt x0 x1 x2 x3 := by
    unfold sum4SqInt
    rw [int_sq_eq_natAbs_sq x0, int_sq_eq_natAbs_sq x1, int_sq_eq_natAbs_sq x2, int_sq_eq_natAbs_sq x3]
    omega
  have hm'_nn : 0 ≤ m'_int := by
    by_cases hneg : m'_int < 0
    · exfalso
      have : (m : Int) * m'_int < 0 := Int.mul_neg_of_pos_of_neg (by omega) hneg
      omega
    · omega
  let m' : Nat := m'_int.toNat
  have hm'_cast : (m' : Int) = m'_int := Int.toNat_of_nonneg hm'_nn
  have hm'_pos : 1 ≤ m' := by
    by_cases h0 : m' = 0
    · exfalso
      have hx00 : sum4SqInt x0 x1 x2 x3 = 0 := by rw [hm'_eq, ← hm'_cast, h0]; simp
      unfold sum4SqInt at hx00
      rw [int_sq_eq_natAbs_sq x0, int_sq_eq_natAbs_sq x1, int_sq_eq_natAbs_sq x2, int_sq_eq_natAbs_sq x3] at hx00
      have h0a : x0.natAbs = 0 := by
        by_cases h : x0.natAbs = 0
        · exact h
        · have : 0 < x0.natAbs * x0.natAbs := Nat.mul_pos (by omega) (by omega); omega
      have h0b : x1.natAbs = 0 := by
        by_cases h : x1.natAbs = 0
        · exact h
        · have : 0 < x1.natAbs * x1.natAbs := Nat.mul_pos (by omega) (by omega); omega
      have h0c : x2.natAbs = 0 := by
        by_cases h : x2.natAbs = 0
        · exact h
        · have : 0 < x2.natAbs * x2.natAbs := Nat.mul_pos (by omega) (by omega); omega
      have h0d : x3.natAbs = 0 := by
        by_cases h : x3.natAbs = 0
        · exact h
        · have : 0 < x3.natAbs * x3.natAbs := Nat.mul_pos (by omega) (by omega); omega
      have rx0 : x0 = 0 := Int.natAbs_eq_zero.mp h0a
      have rx1 : x1 = 0 := Int.natAbs_eq_zero.mp h0b
      have rx2 : x2 = 0 := Int.natAbs_eq_zero.mp h0c
      have rx3 : x3 = 0 := Int.natAbs_eq_zero.mp h0d
      rw [rx0, Int.add_zero] at ha
      rw [rx1, Int.add_zero] at hb
      rw [rx2, Int.add_zero] at hc
      rw [rx3, Int.add_zero] at hd
      have hm2_dvd : (m : Int) * (m : Int) ∣ (m : Int) * (p : Int) := by
        rw [← hsum]; unfold sum4SqInt; rw [ha, hb, hc, hd]
        refine ⟨q0 * q0 + q1 * q1 + q2 * q2 + q3 * q3, ?_⟩
        rw [int_mul4_rearrange (m : Int) q0 (m : Int) q0,
            int_mul4_rearrange (m : Int) q1 (m : Int) q1,
            int_mul4_rearrange (m : Int) q2 (m : Int) q2,
            int_mul4_rearrange (m : Int) q3 (m : Int) q3]
        rw [Int.mul_add, Int.mul_add, Int.mul_add]
      obtain ⟨k, hk⟩ := hm2_dvd
      have hmp : (p : Int) = (m : Int) * k := by
        have : (m : Int) * (p : Int) = (m : Int) * ((m : Int) * k) := by
          rw [← Int.mul_assoc]; exact hk
        exact Int.eq_of_mul_eq_mul_left (by omega) this
      have hmp_nat : m ∣ p := Int.ofNat_dvd.mp ⟨k, hmp⟩
      rcases hp.1.2 m hmp_nat with h1 | h2 <;> omega
    · omega
  have hm'_lt : m' < m := by
    have h4x : ∀ z : Int, 2 * z.natAbs < m → 4 * (z.natAbs * z.natAbs) < m * m := by
      intro z hz
      have hsq : (2 * z.natAbs) * (2 * z.natAbs) = 4 * (z.natAbs * z.natAbs) := by
        calc
          (2 * z.natAbs) * (2 * z.natAbs) = 2 * (z.natAbs * (2 * z.natAbs)) := Nat.mul_assoc _ _ _
          _ = 2 * (2 * (z.natAbs * z.natAbs)) := by
              rw [← Nat.mul_assoc z.natAbs 2, Nat.mul_comm z.natAbs 2, Nat.mul_assoc]
          _ = 4 * (z.natAbs * z.natAbs) := (Nat.mul_assoc 2 2 _).symm
      rw [← hsq]
      exact Nat.mul_lt_mul_of_lt_of_le hz (by omega) (by omega)
    have b0 := h4x x0 hx0
    have b1 := h4x x1 hx1
    have b2 := h4x x2 hx2
    have b3 := h4x x3 hx3
    have hnat_sum : x0.natAbs * x0.natAbs + x1.natAbs * x1.natAbs +
        x2.natAbs * x2.natAbs + x3.natAbs * x3.natAbs = m * m' := by
      have h1 : ((x0.natAbs * x0.natAbs + x1.natAbs * x1.natAbs +
          x2.natAbs * x2.natAbs + x3.natAbs * x3.natAbs : Nat) : Int) = ((m * m' : Nat) : Int) := by
        rw [Int.natCast_mul, hm'_cast, ← hm'_eq]
        unfold sum4SqInt
        rw [int_sq_eq_natAbs_sq x0, int_sq_eq_natAbs_sq x1, int_sq_eq_natAbs_sq x2, int_sq_eq_natAbs_sq x3]
        simp
      exact Int.ofNat.inj h1
    have hlt4 : 4 * (m * m') < 4 * (m * m) := by omega
    have hlt_mm : m * m' < m * m := Nat.lt_of_mul_lt_mul_left hlt4
    exact Nat.lt_of_mul_lt_mul_left hlt_mm
  -- Construct the 4 new coordinates via conjugate quaternion multiplication / m
  let u0 := a * x0 + b * x1 + c * x2 + d * x3
  let u1 := a * x1 - b * x0 + c * x3 - d * x2
  let u2 := a * x2 - b * x3 - c * x0 + d * x1
  let u3 := a * x3 + b * x2 - c * x1 - d * x0
  have hd0 : (m : Int) ∣ u0 := by
    dsimp only [u0]; rw [ha, hb, hc, hd]
    refine ⟨q0 * x0 + q1 * x1 + q2 * x2 + q3 * x3 + m'_int, ?_⟩
    have hxsum : x0 * x0 + x1 * x1 + x2 * x2 + x3 * x3 = (m : Int) * m'_int := hm'_eq
    rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
    rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    omega
  have hd1 : (m : Int) ∣ u1 := by
    dsimp only [u1]; rw [ha, hb, hc, hd]
    refine ⟨q0 * x1 - q1 * x0 + q2 * x3 - q3 * x2, ?_⟩
    rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
    rw [Int.mul_sub, Int.mul_add, Int.mul_sub]
    have c1 : x1 * x0 = x0 * x1 := Int.mul_comm _ _
    have c2 : x3 * x2 = x2 * x3 := Int.mul_comm _ _
    rw [c1, c2]; omega
  have hd2 : (m : Int) ∣ u2 := by
    dsimp only [u2]; rw [ha, hb, hc, hd]
    refine ⟨q0 * x2 - q1 * x3 - q2 * x0 + q3 * x1, ?_⟩
    rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
    rw [Int.mul_add, Int.mul_sub, Int.mul_sub]
    have c1 : x2 * x0 = x0 * x2 := Int.mul_comm _ _
    have c2 : x3 * x1 = x1 * x3 := Int.mul_comm _ _
    rw [c1, c2]; omega
  have hd3 : (m : Int) ∣ u3 := by
    dsimp only [u3]; rw [ha, hb, hc, hd]
    refine ⟨q0 * x3 + q1 * x2 - q2 * x1 - q3 * x0, ?_⟩
    rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
    rw [Int.mul_sub, Int.mul_sub, Int.mul_add]
    have c1 : x3 * x0 = x0 * x3 := Int.mul_comm _ _
    have c2 : x2 * x1 = x1 * x2 := Int.mul_comm _ _
    rw [c1, c2]; omega
  obtain ⟨a', ha'⟩ := hd0
  obtain ⟨b', hb'⟩ := hd1
  obtain ⟨c', hc'⟩ := hd2
  obtain ⟨d', hd'⟩ := hd3
  refine ⟨m', a', b', c', d', hm'_pos, hm'_lt, ?_⟩
  have hid := euler_four_square_conj_int a b c d x0 x1 x2 x3
  change sum4SqInt u0 u1 u2 u3 = sum4SqInt a b c d * sum4SqInt x0 x1 x2 x3 at hid
  rw [ha', hb', hc', hd', hsum, hm'_eq, ← hm'_cast] at hid
  have hlhs : sum4SqInt ((m : Int) * a') ((m : Int) * b') ((m : Int) * c') ((m : Int) * d') =
      ((m : Int) * (m : Int)) * sum4SqInt a' b' c' d' := by
    unfold sum4SqInt
    rw [int_mul4_rearrange (m : Int) a' (m : Int) a',
        int_mul4_rearrange (m : Int) b' (m : Int) b',
        int_mul4_rearrange (m : Int) c' (m : Int) c',
        int_mul4_rearrange (m : Int) d' (m : Int) d']
    rw [Int.mul_add, Int.mul_add, Int.mul_add]
  have hrhs : ((m : Int) * (p : Int)) * ((m : Int) * (m' : Int)) =
      ((m : Int) * (m : Int)) * ((m' : Int) * (p : Int)) := by
    rw [int_mul4_rearrange (m : Int) (p : Int) (m : Int) (m' : Int), Int.mul_comm (p : Int) (m' : Int)]
  rw [hlhs, hrhs] at hid
  have hm2_ne : (m : Int) * (m : Int) ≠ 0 := by
    have : (0 : Int) < (m : Int) * (m : Int) := Int.mul_pos (by omega) (by omega)
    omega
  exact Int.eq_of_mul_eq_mul_left hm2_ne hid

theorem euler_descent_step {p m : Nat} {a b c d : Int}
    (hp : OddPrime p) (hm_gt1 : 1 < m) (hm_ltp : m < p)
    (hsum : sum4SqInt a b c d = (m : Int) * (p : Int)) :
    ∃ (m' : Nat) (a' b' c' d' : Int), 1 ≤ m' ∧ m' < m ∧
      sum4SqInt a' b' c' d' = (m' : Int) * (p : Int) := by
  by_cases hev : m % 2 = 0
  · exact euler_descent_even hev hm_gt1 hsum
  · exact euler_descent_odd hp (by omega) hm_gt1 hm_ltp hsum

theorem lagrange_odd_prime_four_squares {p : Nat} (hp : OddPrime p) :
    ∃ a b c d : Nat, sum4Sq a b c d = p := by
  have hdesc : ∀ m : Nat, 1 ≤ m → m < p →
      (∃ a b c d : Int, sum4SqInt a b c d = (m : Int) * (p : Int)) →
      ∃ a b c d : Int, sum4SqInt a b c d = (p : Int) := by
    refine nat_strong_ind (P := fun m => 1 ≤ m → m < p →
      (∃ a b c d : Int, sum4SqInt a b c d = (m : Int) * (p : Int)) →
      ∃ a b c d : Int, sum4SqInt a b c d = (p : Int)) ?_
    intro m ih hm1 hmp ⟨a, b, c, d, hsum⟩
    by_cases heq1 : m = 1
    · subst heq1
      exact ⟨a, b, c, d, by simpa using hsum⟩
    · obtain ⟨m', a', b', c', d', hm'1, hm'lt, hsum'⟩ :=
        euler_descent_step hp (by omega) hmp hsum
      exact ih m' hm'lt hm'1 (by omega) ⟨a', b', c', d', hsum'⟩
  obtain ⟨m, a, b, c, d, hm1, hmp, hsum⟩ := prime_exists_small_mult_4sq hp
  obtain ⟨a1, b1, c1, d1, hp_eq⟩ := hdesc m hm1 hmp ⟨a, b, c, d, hsum⟩
  refine ⟨a1.natAbs, b1.natAbs, c1.natAbs, d1.natAbs, ?_⟩
  have hcast : ((sum4Sq a1.natAbs b1.natAbs c1.natAbs d1.natAbs : Nat) : Int) = (p : Int) := by
    rw [← hp_eq]
    unfold sum4Sq sum4SqInt
    rw [int_sq_eq_natAbs_sq a1, int_sq_eq_natAbs_sq b1, int_sq_eq_natAbs_sq c1, int_sq_eq_natAbs_sq d1]
    simp [Nat.pow_two]
  exact Int.ofNat.inj hcast

theorem lagrange_prime_four_squares {p : Nat} (hp : Prime p) :
    ∃ a b c d : Nat, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = p := by
  by_cases hp2 : p = 2
  · subst hp2; exact ⟨1, 1, 0, 0, by decide⟩
  · have hp_odd : p % 2 = 1 := by
      by_cases he : p % 2 = 0
      · rcases hp.2 2 (Nat.dvd_of_mod_eq_zero he) with h | h <;> omega
      · omega
    exact lagrange_odd_prime_four_squares ⟨hp, hp_odd⟩

theorem exists_proper_divisor_of_not_prime {n : Nat} (hn : 2 ≤ n) (hnp : ¬ Prime n) :
    ∃ d : Nat, 2 ≤ d ∧ d < n ∧ d ∣ n := by
  by_cases hex : ∃ d : Nat, 2 ≤ d ∧ d < n ∧ d ∣ n
  · exact hex
  · exfalso
    apply hnp
    refine ⟨hn, ?_⟩
    intro d hd
    have hd_pos : 0 < d := by
      cases d with
      | zero => obtain ⟨k, hk⟩ := hd; simp at hk; omega
      | succ _ => exact Nat.succ_pos _
    have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hd
    by_cases h1 : d = 1
    · exact Or.inl h1
    · by_cases h2 : d = n
      · exact Or.inr h2
      · exfalso; exact hex ⟨d, by omega, by omega, hd⟩

-- MASTER THEOREM 3: UNIVERSAL LAGRANGE'S 1770 FOUR-SQUARE THEOREM
theorem lagrange_four_squares_universal :
    ∀ n : Nat, ∃ a b c d : Nat, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n := by
  refine nat_strong_ind (P := fun n => ∃ a b c d : Nat, sum4Sq a b c d = n) ?_
  intro n ih
  cases n with
  | zero => exact ⟨0, 0, 0, 0, by decide⟩
  | succ n' =>
    cases n' with
    | zero => exact ⟨1, 0, 0, 0, by decide⟩
    | succ k =>
      let m := k + 2
      by_cases hp : Prime m
      · exact lagrange_prime_four_squares hp
      · obtain ⟨d, hd2, hdm, hdvd⟩ := exists_proper_divisor_of_not_prime (n := m) (by omega) hp
        obtain ⟨q, hq⟩ := hdvd
        have hq_lt : q < m := by
          have hq_pos : 0 < q := by
            cases q with
            | zero => simp [m] at hq
            | succ _ => exact Nat.succ_pos _
          have : 2 * q ≤ d * q := Nat.mul_le_mul_right q hd2
          omega
        have hm1 := ih d hdm
        have hm2 := ih q hq_lt
        change ∃ a b c d, sum4Sq a b c d = m
        rw [hq]
        exact euler_four_square_identity_nat hm1 hm2

-- ============================================================================
-- SECTION 6: Universal Legendre Three-Square Obstruction 4^k (8m + 7)
-- ============================================================================

theorem sq_mod_eight (n : Nat) : (n ^ 2) % 8 = 0 ∨ (n ^ 2) % 8 = 1 ∨ (n ^ 2) % 8 = 4 := by
  rw [Nat.pow_two, Nat.mul_mod]
  have : n % 8 = 0 ∨ n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨
         n % 8 = 4 ∨ n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 := by omega
  rcases this with h | h | h | h | h | h | h | h <;> rw [h] <;> decide

theorem sum_three_sq_mod8_ne_7 (a b c : Nat) : (a ^ 2 + b ^ 2 + c ^ 2) % 8 ≠ 7 := by
  have ha := sq_mod_eight a
  have hb := sq_mod_eight b
  have hc := sq_mod_eight c
  have hmod : (a ^ 2 + b ^ 2 + c ^ 2) % 8 = ((a ^ 2) % 8 + (b ^ 2) % 8 + (c ^ 2) % 8) % 8 := by
    rw [Nat.add_mod (a ^ 2 + b ^ 2), Nat.add_mod (a ^ 2),
        Nat.add_mod ((a ^ 2) % 8 + (b ^ 2) % 8), Nat.mod_mod]
  rw [hmod]
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
  rcases hc with hc | hc | hc <;> rw [ha, hb, hc] <;> decide

theorem sum_three_sq_div4_all_even {a b c : Nat} (h : 4 ∣ a ^ 2 + b ^ 2 + c ^ 2) :
    2 ∣ a ∧ 2 ∣ b ∧ 2 ∣ c := by
  have ha := sq_mod_four a
  have hb := sq_mod_four b
  have hc := sq_mod_four c
  have h0 : (a ^ 2 + b ^ 2 + c ^ 2) % 4 = 0 := Nat.mod_eq_zero_of_dvd h
  have hmod : (a ^ 2 + b ^ 2 + c ^ 2) % 4 = ((a ^ 2) % 4 + (b ^ 2) % 4 + (c ^ 2) % 4) % 4 := by
    rw [Nat.add_mod (a ^ 2 + b ^ 2), Nat.add_mod (a ^ 2),
        Nat.add_mod ((a ^ 2) % 4 + (b ^ 2) % 4), Nat.mod_mod]
  rw [hmod] at h0
  have ha0 : (a ^ 2) % 4 = 0 := by
    rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    rcases hc with hc | hc
    all_goals rw [ha, hb, hc] at h0; omega
  have hb0 : (b ^ 2) % 4 = 0 := by
    rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    rcases hc with hc | hc
    all_goals rw [ha, hb, hc] at h0; omega
  have hc0 : (c ^ 2) % 4 = 0 := by
    rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    rcases hc with hc | hc
    all_goals rw [ha, hb, hc] at h0; omega
  have h2dvd : ∀ x : Nat, (x ^ 2) % 4 = 0 → 2 ∣ x := by
    intro x hx
    rw [Nat.pow_two, Nat.mul_mod] at hx
    have : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
    rcases this with h | h | h | h
    · exact Nat.dvd_of_mod_eq_zero (by omega)
    · rw [h] at hx; simp at hx
    · exact Nat.dvd_of_mod_eq_zero (by omega)
    · rw [h] at hx; simp at hx
  exact ⟨h2dvd a ha0, h2dvd b hb0, h2dvd c hc0⟩

theorem legendre_three_squares_obstruction :
    ∀ k m : Nat, ¬ ∃ a b c : Nat, a ^ 2 + b ^ 2 + c ^ 2 = 4 ^ k * (8 * m + 7) := by
  intro k
  induction k with
  | zero =>
    intro m ⟨a, b, c, h⟩
    have h7 : (a ^ 2 + b ^ 2 + c ^ 2) % 8 = 7 := by
      rw [h]; simp
    exact sum_three_sq_mod8_ne_7 a b c h7
  | succ k ih =>
    intro m ⟨a, b, c, h⟩
    have hd4 : 4 ∣ a ^ 2 + b ^ 2 + c ^ 2 := by
      rw [h, Nat.pow_succ, Nat.mul_comm (4 ^ k) 4, Nat.mul_assoc]
      exact Nat.dvd_mul_right 4 _
    obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩, ⟨c', rfl⟩⟩ := sum_three_sq_div4_all_even hd4
    have h4eq : 4 * (a' ^ 2 + b' ^ 2 + c' ^ 2) = 4 * (4 ^ k * (8 * m + 7)) := by
      have hsq : ∀ x : Nat, (2 * x) ^ 2 = 4 * (x ^ 2) := by
        intro x
        rw [Nat.pow_two, Nat.pow_two]
        calc
          (2 * x) * (2 * x) = 2 * (x * (2 * x)) := Nat.mul_assoc _ _ _
          _ = 2 * (2 * (x * x)) := by rw [← Nat.mul_assoc x 2, Nat.mul_comm x 2, Nat.mul_assoc]
          _ = 4 * (x * x) := (Nat.mul_assoc 2 2 _).symm
      rw [Nat.mul_add, Nat.mul_add, ← hsq a', ← hsq b', ← hsq c', h,
          Nat.pow_succ, Nat.mul_comm (4 ^ k) 4, Nat.mul_assoc]
    have hrec : a' ^ 2 + b' ^ 2 + c' ^ 2 = 4 ^ k * (8 * m + 7) :=
      Nat.eq_of_mul_eq_mul_left (by decide) h4eq
    exact ih m ⟨a', b', c', hrec⟩

-- ============================================================================
-- SECTION 7: Landmark Primality Witnesses & Unified Master Theorem
-- ============================================================================

theorem prime_of_check {p : Nat} (hp2 : 2 ≤ p)
    (hchk : (range1 (p - 2)).all (fun d => d == 1 || p % d != 0) = true) : Prime p := by
  refine ⟨hp2, ?_⟩
  intro d hd
  have hd_pos : 0 < d := by
    cases d with
    | zero => obtain ⟨k, hk⟩ := hd; simp at hk; omega
    | succ _ => exact Nat.succ_pos _
  have hd_le : d ≤ p := Nat.le_of_dvd (by omega) hd
  by_cases h1 : d = 1
  · exact Or.inl h1
  · by_cases h2 : d = p
    · exact Or.inr h2
    · by_cases hpm1 : d = p - 1
      · exfalso
        obtain ⟨k, hk⟩ := hd
        rw [hpm1] at hk
        cases k with
        | zero => simp at hk; omega
        | succ k' =>
          cases k' with
          | zero => simp at hk; omega
          | succ k'' =>
            have hkk : k'' + 1 + 1 = k'' + 2 := rfl
            rw [hkk] at hk
            have : (p - 1) * 2 ≤ (p - 1) * (k'' + 2) := Nat.mul_le_mul_left (p - 1) (by omega)
            omega
      · exfalso
        have hmem : d ∈ range1 (p - 2) := mem_range1.mpr ⟨by omega, by omega⟩
        have hall := List.all_eq_true.mp hchk d hmem
        have hmod0 : p % d = 0 := Nat.mod_eq_zero_of_dvd hd
        have hne1 : (d == 1) = false := beq_false_of_ne h1
        simp [hne1, hmod0] at hall

theorem oddPrime_3 : OddPrime 3 := ⟨prime_of_check (by decide) (by decide), by decide⟩
theorem oddPrime_5 : OddPrime 5 := ⟨prime_of_check (by decide) (by decide), by decide⟩
theorem oddPrime_7 : OddPrime 7 := ⟨prime_of_check (by decide) (by decide), by decide⟩
theorem oddPrime_11 : OddPrime 11 := ⟨prime_of_check (by decide) (by decide), by decide⟩
theorem oddPrime_13 : OddPrime 13 := ⟨prime_of_check (by decide) (by decide), by decide⟩
theorem oddPrime_17 : OddPrime 17 := ⟨prime_of_check (by decide) (by decide), by decide⟩
theorem oddPrime_19 : OddPrime 19 := ⟨prime_of_check (by decide) (by decide), by decide⟩
theorem oddPrime_47 : OddPrime 47 := ⟨prime_of_check (by decide) (by decide), by decide⟩

theorem cert_qr_pair_3_7 :
    legendre 3 7 * legendre 7 3 = -1 ∧ eisensteinSum 3 7 + eisensteinSum 7 3 = 3 := by
  have h1 := quadratic_reciprocity_universal oddPrime_3 oddPrime_7 (by decide)
  have h2 := eisenstein_rectangle_identity oddPrime_3 oddPrime_7 (by decide)
  exact ⟨h1, by omega⟩

theorem cert_qr_pair_5_11 :
    legendre 5 11 * legendre 11 5 = 1 ∧ eisensteinSum 5 11 + eisensteinSum 11 5 = 10 := by
  have h1 := quadratic_reciprocity_universal oddPrime_5 oddPrime_11 (by decide)
  have h2 := eisenstein_rectangle_identity oddPrime_5 oddPrime_11 (by decide)
  exact ⟨h1, by omega⟩

theorem cert_qr_pair_11_19 :
    legendre 11 19 * legendre 19 11 = -1 ∧ eisensteinSum 11 19 + eisensteinSum 19 11 = 45 := by
  have h1 := quadratic_reciprocity_universal oddPrime_11 oddPrime_19 (by decide)
  have h2 := eisenstein_rectangle_identity oddPrime_11 oddPrime_19 (by decide)
  exact ⟨h1, by omega⟩

theorem cert_fermat_two_squares_examples :
    (1 ^ 2 + 2 ^ 2 = 5) ∧ (2 ^ 2 + 3 ^ 2 = 13) ∧ (1 ^ 2 + 4 ^ 2 = 17) ∧
    (4 ^ 2 + 9 ^ 2 = 97) ∧ (6 ^ 2 + 31 ^ 2 = 997) := by
  decide

theorem cert_lagrange_four_squares_examples :
    (1 ^ 2 + 1 ^ 2 + 1 ^ 2 + 2 ^ 2 = 7) ∧
    (1 ^ 2 + 1 ^ 2 + 2 ^ 2 + 3 ^ 2 = 15) ∧
    (1 ^ 2 + 2 ^ 2 + 3 ^ 2 + 3 ^ 2 = 23) ∧
    (1 ^ 2 + 1 ^ 2 + 1 ^ 2 + 5 ^ 2 = 28) ∧
    (1 ^ 2 + 1 ^ 2 + 3 ^ 2 + 7 ^ 2 = 60) ∧
    (2 ^ 2 + 2 ^ 2 + 13 ^ 2 + 43 ^ 2 = 2026) := by
  decide

-- UNIFIED CAPSTONE MASTER THEOREM
theorem crown_jewels_number_theory_master :
    (∀ p q : Nat, OddPrime p → OddPrime q → p ≠ q →
      legendre (p : Int) q * legendre (q : Int) p = (-1 : Int) ^ (((p - 1) / 2) * ((q - 1) / 2))) ∧
    (∀ p : Nat, OddPrime p → legendre (-1) p = (-1 : Int) ^ ((p - 1) / 2)) ∧
    (∀ p : Nat, OddPrime p → legendre 2 p = (-1 : Int) ^ ((p * p - 1) / 8)) ∧
    (∀ p : Nat, OddPrime p → ((∃ a b : Nat, a ^ 2 + b ^ 2 = p) ↔ p % 4 = 1)) ∧
    (∀ n : Nat, ∃ a b c d : Nat, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n) ∧
    (∀ k m : Nat, ¬ ∃ a b c : Nat, a ^ 2 + b ^ 2 + c ^ 2 = 4 ^ k * (8 * m + 7)) := by
  exact ⟨
    fun _ _ hp hq hne => quadratic_reciprocity_universal hp hq hne,
    fun _ hp => first_supplement_neg_one hp,
    fun _ hp => second_supplement_two hp,
    fun _ hp => fermat_two_squares_prime_iff hp,
    lagrange_four_squares_universal,
    legendre_three_squares_obstruction
  ⟩

-- ============================================================================
-- SECTION 8: 20 Formal Broken-Model Negative Controls (neg_ctrl_*)
-- ============================================================================

theorem neg_ctrl_01_false_qr_sign_3_7 : ¬ (legendre 3 7 * legendre 7 3 = 1) := by
  have h := cert_qr_pair_3_7.1; omega

theorem neg_ctrl_02_false_qr_sign_11_19 : ¬ (legendre 11 19 * legendre 19 11 = 1) := by
  have h := cert_qr_pair_11_19.1; omega

theorem neg_ctrl_03_false_qr_always_symmetric :
    ¬ (∀ p q : Nat, OddPrime p → OddPrime q → p ≠ q → legendre (p : Int) q = legendre (q : Int) p) := by
  intro hall
  have hsym := hall 3 7 oddPrime_3 oddPrime_7 (by decide)
  have hprod : legendre ((3 : Nat) : Int) 7 * legendre ((7 : Nat) : Int) 3 = -1 := cert_qr_pair_3_7.1
  rw [hsym] at hprod
  have hval : legendre ((7 : Nat) : Int) 3 = 1 ∨ legendre ((7 : Nat) : Int) 3 = -1 := by
    have hnd : ¬ (3 ∣ 7) := by decide
    rw [legendre_nat_eq hnd]; split <;> simp
  rcases hval with h | h <;> rw [h] at hprod <;> omega

theorem neg_ctrl_04_false_supp1_neg_one_mod7 : ¬ IsQuadRes 6 7 := by
  have h := (first_supplement_iff oddPrime_7).mp
  intro hqr
  have := h hqr
  omega

theorem neg_ctrl_05_false_supp1_neg_one_mod11 : ¬ IsQuadRes 10 11 := by
  have h := (first_supplement_iff oddPrime_11).mp
  intro hqr
  have := h hqr
  omega

theorem neg_ctrl_06_false_supp1_universal :
    ¬ (∀ p : Nat, OddPrime p → IsQuadRes (p - 1) p) := by
  intro hall
  exact neg_ctrl_04_false_supp1_neg_one_mod7 (hall 7 oddPrime_7)

theorem neg_ctrl_07_false_supp2_two_mod3 : ¬ IsQuadRes 2 3 := by
  have h := (second_supplement_iff oddPrime_3).mp
  intro hqr
  have := h hqr
  omega

theorem neg_ctrl_08_false_supp2_two_mod5 : ¬ IsQuadRes 2 5 := by
  have h := (second_supplement_iff oddPrime_5).mp
  intro hqr
  have := h hqr
  omega

theorem neg_ctrl_09_false_supp2_universal :
    ¬ (∀ p : Nat, OddPrime p → IsQuadRes 2 p) := by
  intro hall
  exact neg_ctrl_07_false_supp2_two_mod3 (hall 3 oddPrime_3)

theorem neg_ctrl_10_false_eisenstein_offset_5_11 :
    ¬ (eisensteinSum 5 11 + eisensteinSum 11 5 + 1 = ((5 - 1) / 2) * ((11 - 1) / 2)) := by
  have h := cert_qr_pair_5_11.2
  omega

theorem neg_ctrl_11_false_fermat_2sq_3 : ¬ ∃ a b : Nat, a ^ 2 + b ^ 2 = 3 :=
  two_squares_impossible_mod4_eq3 (by decide)

theorem neg_ctrl_12_false_fermat_2sq_19 : ¬ ∃ a b : Nat, a ^ 2 + b ^ 2 = 19 :=
  two_squares_impossible_mod4_eq3 (by decide)

theorem neg_ctrl_13_false_fermat_2sq_47 : ¬ ∃ a b : Nat, a ^ 2 + b ^ 2 = 47 :=
  two_squares_impossible_mod4_eq3 (by decide)

theorem neg_ctrl_14_false_fermat_all_odd_primes :
    ¬ (∀ p : Nat, OddPrime p → ∃ a b : Nat, a ^ 2 + b ^ 2 = p) := by
  intro hall
  exact neg_ctrl_11_false_fermat_2sq_3 (hall 3 oddPrime_3)

theorem neg_ctrl_15_false_three_sq_7 : ¬ ∃ a b c : Nat, a ^ 2 + b ^ 2 + c ^ 2 = 7 :=
  legendre_three_squares_obstruction 0 0

theorem neg_ctrl_16_false_three_sq_15 : ¬ ∃ a b c : Nat, a ^ 2 + b ^ 2 + c ^ 2 = 15 :=
  legendre_three_squares_obstruction 0 1

theorem neg_ctrl_17_false_three_sq_28 : ¬ ∃ a b c : Nat, a ^ 2 + b ^ 2 + c ^ 2 = 28 :=
  legendre_three_squares_obstruction 1 0

theorem neg_ctrl_18_false_three_sq_60 : ¬ ∃ a b c : Nat, a ^ 2 + b ^ 2 + c ^ 2 = 60 :=
  legendre_three_squares_obstruction 1 1

theorem neg_ctrl_19_false_lagrange_three_squares :
    ¬ (∀ n : Nat, ∃ a b c : Nat, a ^ 2 + b ^ 2 + c ^ 2 = n) := by
  intro hall
  exact neg_ctrl_15_false_three_sq_7 (hall 7)

theorem neg_ctrl_20_false_euler_quat_sign :
    ¬ (∀ a0 a1 a2 a3 b0 b1 b2 b3 : Int,
      sum4SqInt
        (a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3)
        (a0 * b1 + a1 * b0 + a2 * b3 + a3 * b2)
        (a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1)
        (a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0) =
      sum4SqInt a0 a1 a2 a3 * sum4SqInt b0 b1 b2 b3) := by
  intro hall
  have h := hall 1 2 3 4 5 6 7 8
  unfold sum4SqInt at h
  omega

end QuadraticReciprocityFourSquares

