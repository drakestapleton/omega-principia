import Std

namespace Astra
-- Physical weight site used by advance, distinct from logical KV depth.
def site (d : Nat) : Nat := if d < 10 then d else d - 8

theorem sharing (d : Nat) (lo : 2 ≤ d) (hi : d < 10) :
    site (d+8) = site d ∧ (d+8)*524288 ≠ d*524288 := by
  have h : ¬ d + 8 < 10 := by omega
  simp only [site, h, hi, ↓reduceIte]
  omega

-- loc in forge and index decoder of cut, for the last down projection.
def loc (i k : Nat) := (k / 8)*32768 + i*8 + k%8

theorem packed (i k : Nat) (hi : i < 4096) (hk : k < 1024) :
    loc i k < 4194304 ∧ loc i k / 8 % 4096 = i ∧
    loc i k / 32768 * 8 + loc i k % 8 = k := by
  unfold loc
  omega

-- Exact unsigned 64-bit prefix updates, outside the loop the old suffix remains.
def transform (f : UInt64 → UInt64) (xs : Nat → UInt64) (n i : Nat) :=
  if i < n then f (xs i) else xs i

theorem compose (f g : UInt64 → UInt64) (xs : Nat → UInt64) (n : Nat) :
    transform g (transform f xs n) n = transform (g ∘ f) xs n := by
  funext i
  simp only [transform]
  split <;> rfl

theorem boundary (xs : Nat → UInt64) (f : UInt64 → UInt64) (i n : Nat)
    (h : n ≤ i) : transform f xs n i = xs i := by
  simp [transform, Nat.not_lt.mpr h]

-- Integer abstraction of old/new word equality validation, no float subtraction.
def swap (a b x : Nat) := if x = a then some b else none

theorem restore (a b x : Nat) (h : swap a b x = some b) :
    swap b a b = some x := by
  simp [swap] at h
  simp [swap, h]

#print axioms sharing
#print axioms packed
#print axioms compose
#print axioms boundary
#print axioms restore
-- Two keys and a fixed readout component, exact integer scalar abstraction.
-- Cancellation of cross terms means the update is silent on a protected key.
theorem silence (x y a b s : Int) (hz : x * a + y * b = 0) :
    x * (a * s) + y * (b * s) = 0 := by
  rw [← Int.mul_assoc, ← Int.mul_assoc, ← Int.add_mul, hz, Int.zero_mul]

-- If a solved row reaches its requested (unscaled) margin increment, the gap closes.
theorem gap (t r dt dr goal : Int) (h : dt - dr = goal - (t - r)) :
    t + dt - (r + dr) = goal := by omega
#print axioms silence
#print axioms gap
end Astra

namespace Roles
-- Every sample set has a first array beginning with 2 and exercises length 1.
-- Model a 64-bit word and the two possible sources at array position zero.
def writeAt (role : Bool) (op : BitVec 64 → BitVec 64 → BitVec 64)
    (k : BitVec 64) (old : Nat → BitVec 64) (n i : Nat) :=
  if i < n then op (if role then BitVec.ofNat 64 i else old i) k else old i

theorem suffix (role : Bool) (op : BitVec 64 → BitVec 64 → BitVec 64)
    (k : BitVec 64) (old : Nat → BitVec 64) (n i : Nat) (h : n ≤ i) :
    writeAt role op k old n i = old i := by
  simp [writeAt, Nat.not_lt.mpr h]

theorem xorRole (k : BitVec 64) (old : Nat → BitVec 64) (h : old 0 = 2) :
    writeAt true (· ^^^ ·) k old 1 0 ≠ writeAt false (· ^^^ ·) k old 1 0 := by
  simp only [writeAt, h]
  intro heq
  have he := congrArg (fun z => z ^^^ k) heq
  simp [BitVec.xor_assoc] at he

theorem rankRole (a b c r : Int) (ha : a > b) (hc : c > a) :
    a + r > b + r ∧ a + r < c + r := by omega
-- Kernel reduction over the finite operand and array ranges, including 32 and 48.
def indexValue (i : Fin 8) := BitVec.ofNat 64 i.val
def operand (v : Fin 50) := BitVec.ofNat 64 v.val

theorem collision : ∀ i : Fin 8,
    (indexValue i ^^^ 32) = indexValue i + 32 ∧
    (indexValue i ^^^ 48) = indexValue i + 48 := by decide

set_option maxHeartbeats 750000 in
theorem separated : ∀ v : Fin 50, v.val % 8 ≠ 0 →
    ∃ i : Fin 8, (indexValue i ^^^ operand v) ≠ indexValue i + operand v := by decide

#print axioms collision
#print axioms separated
#print axioms suffix
#print axioms xorRole
#print axioms rankRole
end Roles

namespace Checks
open Roles Astra

-- Witnesses against the six broken variants tested in the release.
theorem neg_ctrl_unroll : site 17 ≠ 17 := by decide
theorem neg_ctrl_stride : loc 1 0 ≠ 1024 := by decide
theorem neg_ctrl_rollback : swap 5 2 4 = none := by decide
theorem neg_ctrl_last : writeAt true (· + ·) 3 (fun _ => 9) 1 1 ≠ 4 := by decide
theorem neg_ctrl_read :
    writeAt true (· ^^^ ·) 23 (fun _ => 2) 1 0 ≠
    writeAt false (· ^^^ ·) 23 (fun _ => 2) 1 0 := by decide
theorem neg_ctrl_xor : ((1 : BitVec 64) ^^^ 33) ≠ 1 + 33 := by decide

#print axioms neg_ctrl_unroll
#print axioms neg_ctrl_stride
#print axioms neg_ctrl_rollback
#print axioms neg_ctrl_last
#print axioms neg_ctrl_read
#print axioms neg_ctrl_xor
end Checks
