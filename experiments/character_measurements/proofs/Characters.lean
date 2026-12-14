import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/- Integer model of characters.om. Points and modes are sets of active axes.
   All forecasts are numerators. The scaling h is half the size of the cube.
   This models exact mathematical integers, independently of the machine. -/
namespace Measurement
open Finset

variable {ι : Type} [DecidableEq ι]

def bit (x : Finset ι) (i : ι) : ℤ := if i ∈ x then -1 else 1
def χ (m x : Finset ι) : ℤ := ∏ i ∈ m, bit x i

lemma byCard (m x : Finset ι) : χ m x = (-1 : ℤ) ^ (m ∩ x).card := by
  unfold χ bit
  rw [← prod_filter (fun i => i ∈ x) (fun _ => (-1 : ℤ)), filter_mem_eq_inter, prod_const]

lemma symm (m x : Finset ι) : χ m x = χ x m := by
  rw [byCard, byCard, inter_comm]

lemma square (m x : Finset ι) : χ m x * χ m x = 1 := by
  rw [byCard]
  rcases neg_one_pow_eq_or ℤ (m ∩ x).card with h | h <;> simp [h]

variable [Fintype ι]

def face (x : Finset ι) := χ univ x
def size (ι : Type) [Fintype ι] : ℤ := 2 ^ Fintype.card ι

lemma face_sign (x : Finset ι) : face x = 1 ∨ face x = -1 := by
  rw [face, byCard, univ_inter]
  exact neg_one_pow_eq_or ℤ x.card

theorem complement_sign (m x : Finset ι) : χ mᶜ x = face x * χ m x := by
  have h : χ mᶜ x * χ m x = face x := by
    unfold face χ
    rw [compl_eq_univ_sdiff, prod_sdiff (subset_univ m)]
  rw [← h, mul_assoc, square, mul_one]

theorem orth (x y : Finset ι) :
    (∑ m : Finset ι, χ m x * χ m y) = if x = y then size ι else 0 := by
  by_cases h : x = y
  · subst y
    simp [square, size, Fintype.card_finset]
  rw [if_neg h]
  have hex : ∃ i, ¬ (i ∈ x ↔ i ∈ y) := by
    by_contra hx
    exact h (Finset.ext fun i => Classical.byContradiction fun hn => hx ⟨i, hn⟩)
  obtain ⟨i, hi⟩ := hex
  have hz : 1 + bit x i * bit y i = 0 := by
    by_cases a : i ∈ x <;> by_cases b : i ∈ y <;> simp_all [bit]
  simp only [χ, ← prod_mul_distrib]
  rw [← powerset_univ, ← prod_one_add (f := fun j => bit x j * bit y j)]
  exact prod_eq_zero (mem_univ i) hz

def spectrum (f : Finset ι → ℤ) (m : Finset ι) : ℤ :=
  ∑ y, χ m y * f y

theorem reconstruct (f : Finset ι → ℤ) (x : Finset ι) :
    (∑ m, χ m x * spectrum f m) = size ι * f x := by
  unfold spectrum
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul, orth, ite_mul, zero_mul]
  simp

theorem parseval (f : Finset ι → ℤ) :
    (∑ m, spectrum f m ^ 2) = size ι * ∑ x, f x ^ 2 := by
  calc
    _ = ∑ m, ∑ x, f x * (χ m x * spectrum f m) := by
      refine sum_congr rfl fun m _ => ?_
      rw [sq, ← show (∑ x, (χ m x * f x) * spectrum f m) =
        spectrum f m * spectrum f m by rw [← sum_mul]; rfl]
      exact sum_congr rfl fun x _ => by ring
    _ = _ := by
      rw [sum_comm, mul_sum]
      exact sum_congr rfl fun x _ => by rw [← mul_sum, reconstruct]; ring

def low (ι : Type) [Fintype ι] [DecidableEq ι] (d : ℕ) :=
  (univ : Finset (Finset ι)).filter (fun m => m.card ≤ d)

variable {d : ℕ}

lemma splitSum (hk : Fintype.card ι = 2*d + 1) (F : Finset ι → ℤ) :
    (∑ m, F m) = ∑ m ∈ low ι d, (F m + F mᶜ) := by
  unfold low
  rw [sum_add_distrib, ← sum_filter_add_sum_filter_not univ (fun m : Finset ι => m.card ≤ d) F]
  congr 1
  refine sum_bij (fun m _ => mᶜ) ?_ ?_ ?_ ?_
  · intro m hm
    simp only [mem_filter, mem_univ, true_and, card_compl] at *
    omega
  · intro a _ b _ hab
    exact compl_injective hab
  · intro b hb
    refine ⟨bᶜ, ?_, compl_compl b⟩
    simp only [mem_filter, mem_univ, true_and, card_compl] at *
    omega
  · intro m _
    simp

def slice (s : ℤ) (f : Finset ι → ℤ) (m : Finset ι) : ℤ :=
  ∑ x : Finset ι with face x = s, χ m x * f x

lemma slice_eq (f : Finset ι → ℤ) (m : Finset ι) {s : ℤ}
    (hs : s = 1 ∨ s = -1) :
    2 * slice s f m = spectrum f m + s * spectrum f mᶜ := by
  unfold slice spectrum
  rw [sum_filter, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [complement_sign]
  rcases hs with rfl | rfl <;> rcases face_sign x with H | H <;> rw [H] <;> simp <;> ring

#print axioms complement_sign
#print axioms orth
#print axioms reconstruct
#print axioms parseval
#print axioms splitSum
#print axioms slice_eq

def half (d : ℕ) : ℤ := 2 ^ (2*d)

omit [DecidableEq ι] in
lemma size_eq (hk : Fintype.card ι = 2*d + 1) : size ι = 2 * half d := by
  rw [size, hk, pow_succ, mul_comm]
  rfl

def predict (d : ℕ) (f : Finset ι → ℤ) (x : Finset ι) : ℤ :=
  ∑ m ∈ low ι d, χ m x * slice (-face x) f m

theorem error_formula (hk : Fintype.card ι = 2*d + 1)
    (f : Finset ι → ℤ) (x : Finset ι) :
    half d * f x - predict d f x =
      face x * ∑ m ∈ low ι d, χ m x * spectrum f mᶜ := by
  have hs : -face x = 1 ∨ -face x = -1 := by
    rcases face_sign x with h | h <;> simp [h]
  have hr := reconstruct f x
  rw [splitSum hk, size_eq hk] at hr
  have he : 2 * predict d f x + 2 * (face x * ∑ m ∈ low ι d, χ m x * spectrum f mᶜ) =
      2 * half d * f x := by
    rw [← hr, predict, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun m _ => ?_
    rw [complement_sign m x, mul_left_comm (2:ℤ) (χ m x), slice_eq f m hs]
    ring
  linarith

theorem exact_of_low (hk : Fintype.card ι = 2*d + 1)
    (f : Finset ι → ℤ) (absent : ∀ m : Finset ι, d < m.card → spectrum f m = 0)
    (x : Finset ι) : predict d f x = half d * f x := by
  have hz : (∑ m ∈ low ι d, χ m x * spectrum f mᶜ) = 0 := by
    refine sum_eq_zero fun m hm => ?_
    have h := (mem_filter.mp hm).2
    rw [absent _ (by rw [card_compl]; omega), mul_zero]
  have h := error_formula hk f x
  rw [hz, mul_zero] at h
  exact (sub_eq_zero.mp h).symm

lemma restricted_orth (hk : Fintype.card ι = 2*d + 1) {s : ℤ}
    (hs : s = 1 ∨ s = -1) {m n : Finset ι}
    (hm : m ∈ low ι d) (hn : n ∈ low ι d) :
    (∑ x : Finset ι with face x = s, χ m x * χ n x) =
      if m = n then half d else 0 := by
  have hno : mᶜ ≠ n := by
    intro h
    have hc := congrArg Finset.card h
    rw [card_compl] at hc
    have hm' := (mem_filter.mp hm).2
    have hn' := (mem_filter.mp hn).2
    omega
  have ht (a : Finset ι) :
      spectrum (χ n) a = if a = n then size ι else 0 := by
    unfold spectrum
    simp_rw [fun x => symm a x, fun x => symm n x]
    exact orth a n
  have h := slice_eq (χ n) m hs
  rw [ht, ht, if_neg hno, mul_zero, add_zero, size_eq hk, slice] at h
  split <;> split at h <;> first | contradiction | linarith

theorem face_energy (hk : Fintype.card ι = 2*d + 1) {s : ℤ}
    (hs : s = 1 ∨ s = -1) (a : Finset ι → ℤ) :
    (∑ x : Finset ι with face x = s, (∑ m ∈ low ι d, χ m x * a m)^2) =
      half d * ∑ m ∈ low ι d, a m ^ 2 := by
  simp only [sq, sum_mul_sum]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun m hm => ?_
  rw [sum_comm]
  calc
    _ = ∑ n ∈ low ι d, (if m = n then half d else 0) * (a m * a n) := by
      refine sum_congr rfl fun n hn => ?_
      rw [← restricted_orth hk hs hm hn, sum_mul]
      exact sum_congr rfl fun x _ => by ring
    _ = _ := by simp [ite_mul, hm]

/-- Both split directions have the same sum of squared errors in numerator units. -/
theorem squared_error (hk : Fintype.card ι = 2*d + 1) {s : ℤ}
    (hs : s = 1 ∨ s = -1) (f : Finset ι → ℤ) :
    (∑ x : Finset ι with face x = s, (half d * f x - predict d f x)^2) =
      half d * ∑ m ∈ low ι d, (spectrum f mᶜ)^2 := by
  rw [← face_energy hk hs (fun m => spectrum f mᶜ)]
  refine sum_congr rfl fun x _ => ?_
  rw [error_formula hk, mul_pow]
  have h : face x ^ 2 = 1 := by rw [face, sq, square]
  rw [h, one_mul]

#print axioms error_formula
#print axioms exact_of_low
#print axioms restricted_orth
#print axioms face_energy
#print axioms squared_error

/-- Whole-cube parity is indistinguishable from a constant on the even samples.
    No predictor using only those samples works on every possible response. -/
theorem blind_pair (i : ι)
    (guess : ({x : Finset ι // face x = 1} → ℤ) → Finset ι → ℤ) :
    ∃ f : Finset ι → ℤ, guess (fun x => f x.val) {i} ≠ f {i} := by
  have hsame : (fun x : {x : Finset ι // face x = 1} => face x.val) =
      (fun _ => (1 : ℤ)) := funext fun x => x.property
  by_cases h : guess (fun _ => 1) {i} = 1
  · refine ⟨face, ?_⟩
    rw [hsame, h]
    simp [face, byCard]
  · exact ⟨fun _ => 1, h⟩

/-- A strict error budget gives a sufficient condition for sign stability. -/
theorem sign_stable (pred actual radius : ℤ) (lo : pred - radius ≤ actual)
    (hi : actual ≤ pred + radius) :
    (radius < pred → 0 < actual) ∧ (pred < -radius → actual < 0) := by
  omega

#print axioms blind_pair
#print axioms sign_stable

/-- If both masks have more than half the bits, at least one common bit fixes
    the sign of the coefficient. The other singleton readings identify the mask. -/
theorem one_mode_unique (hk : Fintype.card ι = 2*d + 1)
    {a b : Finset ι} {u v : ℤ} (ha : d < a.card) (hb : d < b.card)
    (hu : u ≠ 0)
    (same : ∀ i : ι, χ a {i} * u = χ b {i} * v) :
    a = b ∧ u = v := by
  have hc := card_union_add_card_inter a b
  have hbnd := card_le_univ (a ∪ b)
  obtain ⟨j, hj⟩ := card_pos.mp (show 0 < (a ∩ b).card by omega)
  obtain ⟨hja, hjb⟩ := mem_inter.mp hj
  have atBit (i : ι) : bit a i * u = bit b i * v := by
    have h := same i
    rw [Measurement.symm a {i}, Measurement.symm b {i}] at h
    simpa only [χ, prod_singleton] using h
  have uv : u = v := by simpa [bit, hja, hjb] using atBit j
  subst v
  refine ⟨Finset.ext fun i => ?_, rfl⟩
  have heq := atBit i
  unfold bit at heq
  by_cases hi : i ∈ a <;> by_cases hi' : i ∈ b <;>
    simp [hi, hi'] at heq ⊢ <;> omega

/-- With at most one nonzero high coefficient the residual is exactly one
    signed character. Its value on each singleton is the probe in one_mode_unique. -/
theorem one_mode_residual (hk : Fintype.card ι = 2*d + 1)
    (f : Finset ι → ℤ) (a : Finset ι) (ha : d < a.card)
    (vanish : ∀ m : Finset ι, d < m.card → m ≠ a → spectrum f m = 0) (x : Finset ι) :
    half d * f x - predict d f x = χ a x * spectrum f a := by
  have hlow : aᶜ ∈ low ι d := by
    simp only [low, mem_filter, mem_univ, true_and, card_compl]
    omega
  rw [error_formula hk, sum_eq_single_of_mem aᶜ hlow]
  · rw [compl_compl, complement_sign, ← mul_assoc, ← mul_assoc, face, square, one_mul]
  · intro m hm hne
    have h := (mem_filter.mp hm).2
    have h' : mᶜ ≠ a := by
      intro e
      apply hne
      rw [← e, compl_compl]
    rw [vanish _ (by rw [card_compl]; omega) h', mul_zero]

/-- A split giving only six yes/no responses cannot separate 128 hypotheses.
    The sign of the coefficient is free, including when its magnitude is known. -/
theorem six_insufficient (encode : Fin 128 → (Fin 6 → Bool)) :
    ¬ Function.Injective encode := by
  intro hi
  have h := Fintype.card_le_of_injective encode hi
  simp at h

#print axioms one_mode_unique
#print axioms one_mode_residual
#print axioms six_insufficient

end Measurement
