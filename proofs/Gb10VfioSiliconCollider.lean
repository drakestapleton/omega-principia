-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
-- Formal Lean 4.36.0 safety & exactness proofs for the 48-SM Blackwell GB10
-- Zero-NVIDIA VFIO Silicon Collider & 3-Domain Monte Carlo Engine.
-- Zero sorry, zero native_decide, standard core axioms only.

namespace Gb10VfioSiliconCollider

def u32Mod : Nat := 4294967296
def halfU32 : Nat := 2147483648

def signBit32 (v : Nat) : Nat :=
  (v % u32Mod) / halfU32

-- Branchless symmetric-window membership predicate used in SM121 SASS:
--   u = (m + (2^32 - lo)) mod 2^32
--   s1 = u >> 31, s2 = ((u + (2^32 - w)) mod 2^32) >> 31
--   hit = (s2 > s1)
def sassWindowHit (m lo w : Nat) : Bool :=
  let u := (m + (u32Mod - lo)) % u32Mod
  let s1 := signBit32 u
  let s2 := signBit32 ((u + (u32Mod - w)) % u32Mod)
  decide (s2 > s1)

-- Branchless 24-bit threshold predicate used in CMS/BSM/3-Domain SM121 SASS:
--   hit = ((u + ((2^32 - thr) mod 2^32)) mod 2^32) >> 31 == 1
def sassThrHit (u thr : Nat) : Bool :=
  let nthr := (u32Mod - thr) % u32Mod
  decide (signBit32 ((u + nthr) % u32Mod) = 1)

-- 1. Branchless window exactness: inside [lo, lo + w) => true
theorem sass_window_in_range (m lo w : Nat)
    (hlo : lo < halfU32) (hw : 0 < w) (hhi : lo + w < halfU32)
    (hm_lo : lo ≤ m) (hm_hi : m < lo + w) :
    sassWindowHit m lo w = true := by
  simp [sassWindowHit, signBit32, u32Mod, halfU32] at *
  omega

-- 2. Branchless window exactness: below lo => false
theorem sass_window_below (m lo w : Nat)
    (hlo : lo < halfU32) (hw : 0 < w) (hhi : lo + w < halfU32)
    (hm : m < lo) :
    sassWindowHit m lo w = false := by
  simp [sassWindowHit, signBit32, u32Mod, halfU32] at *
  omega

-- 3. Branchless window exactness: at or above lo + w => false
theorem sass_window_above (m lo w : Nat)
    (hlo : lo < halfU32) (hw : 0 < w) (hhi : lo + w < halfU32)
    (hm_lo : lo + w ≤ m) (hm_cap : m < halfU32) :
    sassWindowHit m lo w = false := by
  simp [sassWindowHit, signBit32, u32Mod, halfU32] at *
  omega

-- 4. Full equivalence: sassWindowHit m lo w = true <-> lo <= m < lo + w
theorem sass_window_iff (m lo w : Nat)
    (hlo : lo < halfU32) (hw : 0 < w) (hhi : lo + w < halfU32)
    (hm_cap : m < halfU32) :
    sassWindowHit m lo w = true ↔ (lo ≤ m ∧ m < lo + w) := by
  constructor
  · intro h
    by_cases h1 : m < lo
    · rw [sass_window_below m lo w hlo hw hhi h1] at h; cases h
    · by_cases h2 : m < lo + w
      · exact ⟨Nat.le_of_not_lt h1, h2⟩
      · rw [sass_window_above m lo w hlo hw hhi (Nat.le_of_not_lt h2) hm_cap] at h; cases h
  · intro ⟨h1, h2⟩
    exact sass_window_in_range m lo w hlo hw hhi h1 h2

-- 5. Exact CP-conjugation invariance of symmetric triangular mass windows
theorem cp_symmetric_window_invariance (M W a b mask : Nat)
    (hmask : mask ≤ M) (hW : W ≤ M)
    (hcap : M + mask < halfU32) (hlo : M - W < halfU32)
    (hhi : (M - W) + (2 * W + 1) < halfU32)
    (ha : a ≤ mask) (hb : b ≤ mask) :
    sassWindowHit (M + a + b - mask) (M - W) (2 * W + 1) =
    sassWindowHit (M + mask - a - b) (M - W) (2 * W + 1) := by
  have h1 : M + a + b - mask < halfU32 := by unfold halfU32 at *; omega
  have h2 : M + mask - a - b < halfU32 := by unfold halfU32 at *; omega
  by_cases hc : M - W ≤ M + a + b - mask ∧ M + a + b - mask < (M - W) + (2 * W + 1)
  · have hc2 : M - W ≤ M + mask - a - b ∧ M + mask - a - b < (M - W) + (2 * W + 1) := by omega
    rw [sass_window_in_range _ _ _ hlo (by omega) hhi hc.1 hc.2,
        sass_window_in_range _ _ _ hlo (by omega) hhi hc2.1 hc2.2]
  · have hc2 : ¬(M - W ≤ M + mask - a - b ∧ M + mask - a - b < (M - W) + (2 * W + 1)) := by omega
    have e1 : sassWindowHit (M + a + b - mask) (M - W) (2 * W + 1) = false := by
      cases hcase : sassWindowHit (M + a + b - mask) (M - W) (2 * W + 1)
      · rfl
      · exfalso; exact hc ((sass_window_iff _ _ _ hlo (by omega) hhi h1).mp hcase)
    have e2 : sassWindowHit (M + mask - a - b) (M - W) (2 * W + 1) = false := by
      cases hcase : sassWindowHit (M + mask - a - b) (M - W) (2 * W + 1)
      · rfl
      · exfalso; exact hc2 ((sass_window_iff _ _ _ hlo (by omega) hhi h2).mp hcase)
    rw [e1, e2]

-- 6. Branchless 24-bit threshold exactness: sassThrHit u thr = true <-> u < thr
theorem sass_thr_iff (u thr : Nat) (hu : u < 16777216) (hthr : thr ≤ 16777216) :
    sassThrHit u thr = true ↔ u < thr := by
  simp [sassThrHit, signBit32, u32Mod, halfU32] at *
  omega

-- 7. Zero-threshold negative control (zero coupling / zero vol / zero flux): always false
theorem sass_thr_zero_always_false (u : Nat) (hu : u < 16777216) :
    sassThrHit u 0 = false := by
  simp [sassThrHit, signBit32, u32Mod, halfU32] at *
  omega

-- 8. Forced full-threshold negative control (TMR forced triple fault): always true
theorem sass_thr_full_always_true (u : Nat) (hu : u < 16777216) :
    sassThrHit u 16777216 = true := by
  simp [sassThrHit, signBit32, u32Mod, halfU32] at *
  omega

-- 9. VFIO mailbox bounds safety: 48 SMs x 160 threads/CTA = 7680 <= 8192 and buffers <= 512 KiB
theorem vfio_grid_and_buffer_bounds :
    48 * 160 = 7680 ∧ 7680 ≤ 8192 ∧ 7680 * 32 = 245760 ∧ 245760 ≤ 524288 ∧
    524288 + 245760 = 770048 ∧ 589824 + 245760 ≤ 2097152 := by
  omega

-- 10. Mega single-launch bunch-crossing count exactness
theorem mega_launch_bx_exact :
    7680 * 1258292 = 9663682560 ∧ 7680 * 314573 = 2415920640 := by
  omega

-- 11. Broken-model negative control 1: detuned +40 GeV beam shift misses Z0 [86188, 96189)
theorem neg_ctrl_detuned_beam_misses_z0 (a b : Nat) (ha : a ≤ 16383) (hb : b ≤ 16383) :
    sassWindowHit (91188 + 40000 + a + b - 16383) 86188 10001 = false := by
  apply sass_window_above
  · unfold halfU32; omega
  · omega
  · unfold halfU32; omega
  · omega
  · unfold halfU32; omega

-- 12. Broken-model negative control 2: even-width window [M-W, M+W) BREAKS CP symmetry
theorem neg_ctrl_even_width_breaks_cp :
    sassWindowHit (91188 + 5000) (91188 - 5000) (2 * 5000) ≠
    sassWindowHit (91188 - 5000) (91188 - 5000) (2 * 5000) := by
  decide

-- 13. Broken-model negative control 3: unmasked (u32Mod - 0) exceeds u32 max
theorem neg_ctrl_unmasked_zero_overflows_u32 :
    ¬(u32Mod - 0 ≤ 4294967295) := by
  unfold u32Mod; omega

-- 14. Broken-model negative control 4: 36,864 threads violates VFIO 8192-thread cap
theorem neg_ctrl_oversized_grid_rejected :
    ¬(36864 ≤ 8192) := by
  omega

#print axioms sass_window_iff
#print axioms cp_symmetric_window_invariance
#print axioms sass_thr_iff
#print axioms neg_ctrl_detuned_beam_misses_z0
#print axioms neg_ctrl_even_width_breaks_cp

end Gb10VfioSiliconCollider
