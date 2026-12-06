/-
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
-/
import BrouwerCwcMultiD_C27_Data
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace BrouwerCwcMultiD
def octEntries_BrouwerCwcMultiD_C27_Oct0 : List (Nat × List Nat) := [
  (0x47, [2048, 2138, 2273, 2956, 4040]),
  (0x53, [649, 1744, 2048, 3104, 3206]),
  (0x164, [2064, 2826, 3712, 3809, 3972]),
  (0x261, [874, 1665, 2688, 3088, 3972]),
  (0x40d, [8, 1024, 1242, 2028, 3009]),
  (0x464, [395, 1036, 1640, 1792, 2064]),
  (0x4c8, [800, 1920, 2433, 2780, 2818]),
  (0x528, [2064, 2152, 2304, 2317, 3210]),
  (0x829, [768, 897, 1100, 1794, 3888]),
  (0x911, [649, 1664, 2128, 3946, 4044]),
  (0x912, [218, 649, 2700, 2816, 3872]),
  (0x928, [768, 1756, 2697, 3210, 3872]),
  (0x988, [80, 106, 204, 1664, 2697]),
  (0xc14, [512, 900, 1802, 1840, 3393]),
  (0xc28, [512, 1729, 2948, 3210, 3888]),
  (0x1068, [264, 1328, 2061, 2634, 2688]),
  (0x1190, [716, 1360, 1386, 1664, 2185]),
  (0x1241, [1500, 1546, 2273, 2688, 3400]),
  (0x1281, [769, 1626, 2540, 3328, 3400]),
  (0x140c, [512, 522, 560, 1284, 3009]),
  (0x1604, [560, 640, 1282, 1921, 3788]),
  (0x1828, [488, 512, 897, 1756, 2634]),
  (0x1841, [1516, 1546, 2392, 2560, 3137]),
  (0x2051, [140, 907, 2176, 2904, 3104]),
  (0x2502, [2180, 2513, 3082, 3200, 3360]),
  (0x2520, [832, 1152, 2152, 2513, 2694]),
  (0x2602, [1792, 1864, 3082, 3853, 4016]),
  (0x2e00, [737, 1864, 2432, 3162, 3212]),
  (0x3050, [907, 1408, 2400, 2436, 2576]),
  (0x4013, [13, 778, 3104, 3160, 3968]),
  (0x40c1, [858, 896, 972, 1632, 2441]),
  (0x4844, [72, 1920, 2956, 3690, 3793]),
  (0x500c, [320, 560, 2061, 2562, 3456]),
  (0x10045, [576, 1104, 2956, 3170, 3329]),
  (0x10061, [214, 576, 1665, 1928, 3936]),
  (0x10218, [138, 1409, 2856, 3152, 3724]),
  (0x10308, [1409, 1504, 3136, 3922, 3980]),
  (0x10310, [998, 1088, 1360, 1409, 2952]),
  (0x10920, [1032, 1376, 2128, 2381, 3210]),
  (0x11082, [1418, 1676, 2312, 2624, 3249]),
  (0x120a0, [848, 1376, 2433, 3142, 3848]),
  (0x12810, [10, 520, 1409, 1964, 3280]),
  (0x13001, [520, 576, 769, 1510, 2640]),
  (0x14802, [1032, 1418, 2705, 2956, 3168]),
  (0x14900, [224, 320, 982, 1032, 2689]),
  (0x18003, [617, 1744, 2186, 3084, 3264]),
  (0x18208, [138, 645, 976, 1504, 2240]),
  (0x18220, [208, 645, 2186, 2752, 3296]),
  (0x1c008, [976, 1160, 2150, 3073, 4032]),
  (0x1c010, [224, 780, 1234, 1984, 3073]),
  (0x1e000, [780, 1160, 2800, 3585, 3978]),
  (0x21802, [586, 1680, 2508, 3624, 4033]),
  (0x22048, [449, 584, 3216, 3276, 3882]),
  (0x23400, [584, 971, 1552, 1612, 3360]),
  (0x26001, [2248, 2378, 2637, 2832, 3104]),
  (0x44021, [236, 1896, 2224, 3114, 4065]),
  (0x47000, [360, 1772, 2800, 3690, 4065]),
  (0x48041, [744, 1002, 2224, 2657, 3884]),
  (0x70800, [880, 1964, 2593, 3114, 3624])
]
def checkOct_BrouwerCwcMultiD_C27_Oct0 : List (Nat × List Nat) → Bool
  | [] => true
  | (e, hits) :: rest => if checkOctadHits basis27 e hits octads27 then checkOct_BrouwerCwcMultiD_C27_Oct0 rest else false
theorem octEntries_BrouwerCwcMultiD_C27_Oct0_ok : checkOct_BrouwerCwcMultiD_C27_Oct0 octEntries_BrouwerCwcMultiD_C27_Oct0 = true := rfl
theorem octEntries_BrouwerCwcMultiD_C27_Oct0_sound :
    ∀ eh ∈ octEntries_BrouwerCwcMultiD_C27_Oct0, ∀ k ∈ octads27, (eh.1 &&& linComb k basis27) = eh.1 → k ∈ eh.2 := by
  have h : ∀ L, checkOct_BrouwerCwcMultiD_C27_Oct0 L = true → ∀ eh ∈ L, ∀ k ∈ octads27, (eh.1 &&& linComb k basis27) = eh.1 → k ∈ eh.2 := by
    intro L hL
    induction L with
    | nil => intro _ hm; cases hm
    | cons hd tl ih =>
      rcases hd with ⟨e, hits⟩; unfold checkOct_BrouwerCwcMultiD_C27_Oct0 at hL
      split at hL
      · next hok =>
        intro eh heh
        rcases List.mem_cons.mp heh with rfl | htl
        · exact checkOctadHits_sound basis27 e hits octads27 hok
        · exact ih hL eh htl
      · cases hL
  exact h octEntries_BrouwerCwcMultiD_C27_Oct0 octEntries_BrouwerCwcMultiD_C27_Oct0_ok
end BrouwerCwcMultiD
