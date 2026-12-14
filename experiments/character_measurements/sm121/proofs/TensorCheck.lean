import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Integer model for tcLive, tcDry, and tcZeta. A signed digit consists of
the sign of the input times a base-256 digit of its magnitude. The native
bit layouts, transcendental calculations, and GPU are checked separately. -/
namespace TensorCheck
open Finset

def sg (x : ℤ) := if x < 0 then (-1 : ℤ) else 1

theorem split (x : ℤ) (hx : |x| ≤ 16777215) :
    let t := |x|
    (sg x * (t % 256)) + 256 * (sg x * ((t / 256) % 256)) +
    65536 * (sg x * ((t / 65536) % 256)) = x := by
  dsimp [sg]
  split
  next h => rw [abs_of_neg h] at hx ⊢; omega
  next h => rw [abs_of_nonneg (le_of_not_gt h)] at hx ⊢; omega

theorem digitsFit (x : ℤ) :
    |sg x * (|x| % 256)| ≤ 255 ∧
    |sg x * ((|x| / 256) % 256)| ≤ 255 ∧
    |sg x * ((|x| / 65536) % 256)| ≤ 255 := by
  unfold sg
  split <;> simp only [neg_mul, one_mul, abs_neg] <;>
    simp only [abs_le] <;> omega

/-- Each parallel partial sum is bounded, for any subset of the 128 terms. -/
theorem partialBound (s : Finset ℕ) (h : s.card ≤ 128) (d : ℕ → ℤ)
    (hd : ∀ i ∈ s, |d i| ≤ 255) : |∑ i ∈ s, d i| ≤ 32640 := by
  calc
    _ ≤ ∑ i ∈ s, |d i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ s, (255 : ℤ) := Finset.sum_le_sum hd
    _ ≤ 32640 := by rw [sum_const, nsmul_eq_mul]; omega

/-- Digit reconstruction commutes with every signed linear combination. -/
theorem lift (s : Finset ℕ) (f a b c t : ℕ → ℤ)
    (h : ∀ i ∈ s, a i + 256 * b i + 65536 * c i = f i) :
    (∑ i ∈ s, t i * a i) + 256 * (∑ i ∈ s, t i * b i) +
      65536 * (∑ i ∈ s, t i * c i) = ∑ i ∈ s, t i * f i := by
  rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← h i hi]
  ring

/-- The 128 separately rounded blocks introduce at most 64000 billionths
if each rounded block is within 500 billionths of its exact target. -/
theorem blockError (x y : ℕ → ℤ) (h : ∀ i ∈ range 128, |x i - y i| ≤ 500) :
    |(∑ i ∈ range 128, x i) - (∑ i ∈ range 128, y i)| ≤ 64000 := by
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ range 128, |x i - y i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ range 128, (500 : ℤ) := Finset.sum_le_sum h
    _ = 64000 := by norm_num

/-- The least doubled distance in the saved reference is 10300211. -/
theorem stable (old new : ℤ) (h : |old - new| ≤ 64001)
    (g : 10300211 ≤ |2 * old - 693147181|) :
    (346573590 < new ↔ 346573590 < old) := by
  rw [abs_le] at h
  rcases le_abs.mp g with h' | h' <;> omega


/-- Decode a destination register, warp lane and CTA into the original
mask, input column and digit. Slots count FP32 words. -/
def pos (m j p : ℕ) :=
  let cta := m / 16 + (18*p + j / 8) * 8
  let dst := ((m % 16) / 8)*2 + j % 2
  let lane := m % 8 * 4 + j % 8 / 2
  cta * 128 + dst * 32 + lane

theorem pack (block dst lane : ℕ) (hb : block < 432)
    (hd : dst < 4) (hl : lane < 32) :
    let i := block * 128 + dst * 32 + lane
    i < 55296 ∧ i / 128 = block ∧ i % 128 / 32 = dst ∧ i % 32 = lane := by
  dsimp
  omega

theorem unpack (m j p : ℕ) (hm : m < 128) (hj : j < 144) (hp : p < 3) :
    let b := m / 16 + (18*p + j / 8) * 8
    let d := ((m % 16) / 8)*2 + j % 2
    let l := m % 8 * 4 + j % 8 / 2
    b < 432 ∧ d < 4 ∧ l < 32 ∧
    (b % 8)*16 + (d/2)*8 + l/4 = m ∧
    (b/8 % 18)*8 + (l%4)*2 + d%2 = j ∧ b/144 = p := by
  dsimp
  have h1 : (m / 16 + (18*p + j / 8)*8) % 8 = m/16 := by omega
  have h2 : (m / 16 + (18*p + j / 8)*8) / 8 % 18 = j/8 := by omega
  have h3 : ((m % 16) / 8 * 2 + j % 2) / 2 = m % 16 / 8 := by omega
  have h4 : ((m % 16) / 8 * 2 + j % 2) % 2 = j % 2 := by omega
  have h5 : (m % 8 * 4 + j % 8 / 2) / 4 = m % 8 := by omega
  have h6 : (m % 8 * 4 + j % 8 / 2) % 4 = j % 8 / 2 := by omega
  rw [h1, h2, h3, h4, h5, h6]
  omega

def unpos (i : ℕ) :=
  let b := i / 128
  let d := i % 128 / 32
  let l := i % 32
  ((b % 8)*16 + (d/2)*8 + l/4, (b/8 % 18)*8 + (l%4)*2 + d%2, b/144)

theorem leftInverse (m j p : ℕ) (hm : m < 128) (hj : j < 144) (hp : p < 3) :
    pos m j p < 55296 ∧ unpos (pos m j p) = (m,j,p) := by
  obtain ⟨hb, hd, hl, rm, rj, rp⟩ := unpack m j p hm hj hp
  obtain ⟨small, b, d, l⟩ := pack _ _ _ hb hd hl
  refine ⟨small, ?_⟩
  simp only [unpos, pos, b, d, l, rm, rj, rp]

#print axioms pack
#print axioms unpack
#print axioms leftInverse

#print axioms split
#print axioms digitsFit
#print axioms partialBound
#print axioms lift
#print axioms blockError
#print axioms stable
end TensorCheck
