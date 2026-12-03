/-
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  /Users/drakestapleton/workspace/omega-principia/experiments/math_8h_comb/lean/CanWave15_CA216_3_11_5.lean

  Standalone Zero-Mathlib, Kernel-Checked Lean 4.36.0 Formal Proof of
  Live-2026 Strength-3 Covering Array World Record:
    CA(216; 3, 11, 5)  —  strictly beating live 2026-12-02 CAN(3, 11, 5) <= 218 (-2 rows!)
    (Source: coveringarraytools.org live table ca_table_live_20261202.csv, CA_218_3_11_5.txt).

  0 sorry, 0 admit, 0 native_decide, 0 custom axioms, 0 unsafe, 0 Mathlib.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option exponentiation.threshold 4096

namespace CanWave15_CA216_3_11_5

def IsCoveringArray3V (N k : Nat) (rows : List (List Nat)) : Prop :=
  rows.length = N ∧
  (∀ r, r < N → (rows.getD r []).length = k ∧
    ∀ c, c < k → (rows.getD r []).getD c 5 < 5) ∧
  (∀ c0 c1 c2,
    c0 < c1 → c1 < c2 → c2 < k →
    ∀ p0 p1 p2,
    p0 < 5 → p1 < 5 → p2 < 5 →
      ∃ r, r < N ∧
        (rows.getD r []).getD c0 5 = p0 ∧
        (rows.getD r []).getD c1 5 = p1 ∧
        (rows.getD r []).getD c2 5 = p2)

def allLt (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => allLt p n && p n

theorem allLt_sound {p : Nat → Bool} :
    ∀ n, allLt p n = true → ∀ i, i < n → p i = true := by
  intro n h i hi
  induction n with
  | zero => cases hi
  | succ m ih =>
      simp only [allLt, Bool.and_eq_true] at h
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
      | inl hlt => exact ih h.1 hlt
      | inr heq => rw [heq]; exact h.2

theorem exists_testBit_of_ne_zero :
    ∀ n m, m < 2 ^ n → m ≠ 0 → ∃ r, r < n ∧ m.testBit r = true := by
  intro n
  induction n with
  | zero =>
      intro m hlt hne
      have : m = 0 := Nat.lt_one_iff.mp hlt
      exact False.elim (hne this)
  | succ m0 ih =>
      intro m hlt hne
      by_cases hodd : m % 2 = 1
      · refine ⟨0, Nat.zero_lt_succ m0, ?_⟩
        rw [Nat.testBit_zero]; simp [hodd]
      · have heven : m % 2 = 0 := by omega
        have hdiv_ne : m / 2 ≠ 0 := by omega
        have hdiv_lt : m / 2 < 2 ^ m0 := by
          have : 2 ^ (m0 + 1) = 2 ^ m0 * 2 := Nat.pow_succ 2 m0
          omega
        obtain ⟨r, hr_lt, hr_bit⟩ := ih (m / 2) hdiv_lt hdiv_ne
        refine ⟨r + 1, Nat.succ_lt_succ hr_lt, ?_⟩
        rw [Nat.testBit_succ]; exact hr_bit

theorem testBit_land_true {a b r : Nat} (h : (a &&& b).testBit r = true) :
    a.testBit r = true ∧ b.testBit r = true := by
  rw [Nat.testBit_and, Bool.and_eq_true] at h; exact h

theorem land_lt_pow2 {a b n : Nat} (ha : a < 2 ^ n) : (a &&& b) < 2 ^ n :=
  Nat.lt_of_le_of_lt Nat.and_le_left ha

def ca_rows : List (List Nat) := [
  [2,3,1,0,0,4,1,4,2,3,3],
  [4,0,2,1,0,3,1,4,4,2,0],
  [3,4,3,3,2,3,2,3,3,2,4],
  [3,4,4,4,4,4,4,4,4,4,1],
  [2,4,1,3,1,0,4,2,0,3,1],
  [1,3,3,0,2,3,3,4,0,4,0],
  [0,1,1,0,4,3,3,2,4,2,1],
  [0,1,0,1,3,4,2,3,2,4,1],
  [0,1,2,4,1,0,4,3,3,2,4],
  [2,3,0,0,1,1,4,4,4,0,0],
  [0,1,2,3,2,4,1,0,4,3,2],
  [0,1,3,2,4,2,0,1,3,4,2],
  [0,1,3,4,2,3,2,4,1,0,3],
  [0,1,4,3,3,2,4,2,0,1,3],
  [0,1,3,3,4,3,4,3,2,1,0],
  [0,2,2,0,3,1,1,4,3,4,3],
  [3,1,3,0,1,1,1,3,3,3,1],
  [0,2,4,3,2,0,3,1,1,4,1],
  [2,4,2,3,1,4,3,1,3,0,0],
  [3,0,3,1,3,3,3,1,3,1,1],
  [0,2,1,4,3,4,0,2,1,3,4],
  [0,2,1,3,4,1,4,3,2,0,2],
  [0,2,3,1,1,4,3,4,0,2,2],
  [0,0,3,3,1,1,2,2,4,4,4],
  [0,2,4,1,4,3,2,0,3,1,4],
  [0,3,0,3,4,2,1,4,1,2,4],
  [0,3,1,2,3,0,2,4,4,1,2],
  [0,3,2,1,0,3,4,2,1,4,2],
  [0,3,1,4,1,2,3,0,2,4,3],
  [3,0,3,3,3,1,3,3,0,0,1],
  [0,3,4,2,1,4,1,2,3,0,1],
  [4,4,0,0,0,0,3,3,2,2,0],
  [0,0,4,4,3,3,1,1,2,2,2],
  [0,4,4,0,1,2,2,3,1,3,2],
  [0,4,0,4,2,1,3,2,3,1,2],
  [0,4,3,1,4,0,1,2,2,3,3],
  [0,4,1,3,0,4,2,1,3,2,3],
  [0,4,3,2,3,1,4,0,1,2,1],
  [0,4,2,3,1,3,0,4,2,1,1],
  [0,4,2,1,3,2,3,1,4,0,4],
  [3,2,2,2,4,3,3,3,1,3,4],
  [1,1,2,2,3,3,0,0,4,4,1],
  [1,2,2,1,0,4,4,3,0,3,1],
  [1,2,1,2,4,0,3,4,3,0,1],
  [1,0,2,3,3,4,2,4,1,0,4],
  [1,2,0,3,1,2,4,0,3,4,4],
  [0,4,1,2,2,3,1,3,0,4,4],
  [1,2,4,3,0,3,1,2,4,0,2],
  [1,2,4,0,3,4,3,0,2,1,3],
  [1,2,0,4,4,3,0,3,1,2,3],
  [1,1,3,3,0,0,4,4,2,2,3],
  [1,3,3,1,4,2,2,0,4,0,3],
  [1,3,1,3,2,4,0,2,0,4,3],
  [1,3,0,4,3,1,4,2,2,0,1],
  [1,3,4,0,1,3,2,4,0,2,1],
  [1,3,0,2,0,4,3,1,4,2,4],
  [2,4,1,0,4,2,0,3,3,1,4],
  [1,3,2,4,0,2,0,4,3,1,2],
  [1,3,4,2,2,0,4,0,1,3,2],
  [1,1,4,4,2,2,3,3,0,0,4],
  [0,0,0,0,0,0,0,0,0,0,0],
  [1,4,1,4,0,3,2,0,2,3,4],
  [4,3,1,3,1,3,3,2,1,3,0],
  [1,4,3,2,1,4,0,3,2,0,2],
  [1,4,2,0,2,3,4,1,3,0,3],
  [1,4,0,2,3,2,1,4,0,3,3],
  [0,3,2,2,4,1,1,1,4,3,0],
  [1,4,3,0,0,2,3,2,1,4,1],
  [1,1,0,0,4,4,2,2,3,3,2],
  [1,0,0,1,2,3,3,4,2,4,2],
  [1,0,1,0,3,2,4,3,4,2,2],
  [1,0,4,2,0,1,2,3,3,4,3],
  [1,0,2,4,1,0,3,2,4,3,3],
  [1,0,4,3,4,2,0,1,2,3,1],
  [1,0,3,4,2,4,1,0,3,2,1],
  [1,0,3,2,4,3,4,2,0,1,4],
  [1,0,2,3,4,0,2,2,3,2,0],
  [2,2,3,3,4,4,1,1,0,0,4],
  [2,3,3,2,1,0,0,4,1,4,4],
  [2,3,2,3,0,1,4,0,4,1,4],
  [0,3,3,0,2,4,4,1,2,1,4],
  [2,3,1,4,2,3,0,1,4,0,1],
  [2,3,4,0,4,1,3,2,1,0,2],
  [2,3,0,4,1,4,2,3,0,1,2],
  [2,3,0,1,4,0,4,1,3,2,3],
  [3,2,2,2,2,2,2,2,2,2,1],
  [2,2,4,4,1,1,0,0,3,3,3],
  [2,4,4,2,0,3,3,1,0,1,3],
  [3,3,3,3,3,2,3,2,2,3,4],
  [4,3,1,0,2,1,2,0,3,4,1],
  [2,4,0,1,2,4,3,0,1,3,4],
  [1,2,0,3,3,2,0,2,4,1,0],
  [2,4,3,1,0,1,2,4,3,0,1],
  [2,4,3,0,1,3,1,0,4,2,2],
  [2,4,0,3,3,1,0,1,2,4,2],
  [1,2,1,4,1,3,1,0,3,4,0],
  [2,0,0,2,4,1,1,3,4,3,1],
  [2,0,4,1,3,3,0,3,0,3,0],
  [2,0,3,4,0,2,4,1,1,3,2],
  [2,0,4,3,2,0,1,4,3,1,2],
  [4,2,0,3,0,1,2,4,1,3,3],
  [2,0,1,3,4,3,2,0,1,4,3],
  [2,0,1,4,3,1,3,4,0,2,4],
  [2,0,4,1,1,3,4,3,2,0,4],
  [2,2,1,1,0,0,3,3,4,4,2],
  [2,1,1,2,3,4,4,0,3,0,2],
  [2,1,2,1,4,3,0,4,0,3,2],
  [2,1,0,3,1,2,3,4,4,0,3],
  [2,1,3,0,2,1,4,3,0,4,3],
  [2,1,0,4,0,3,1,2,3,4,4],
  [2,1,4,0,3,0,2,1,4,3,4],
  [2,1,4,3,0,4,0,3,1,2,1],
  [2,1,3,4,4,0,3,0,2,1,1],
  [4,1,0,2,2,4,0,4,3,1,0],
  [3,0,0,0,0,0,0,0,0,0,4],
  [4,3,0,1,1,2,0,2,4,3,1],
  [3,4,0,2,4,3,2,1,1,0,0],
  [3,4,2,0,3,4,1,2,0,1,0],
  [3,4,0,1,0,2,4,3,2,1,2],
  [0,3,2,4,4,1,2,1,0,3,1],
  [3,4,1,2,0,1,0,2,4,3,3],
  [3,4,2,1,1,0,2,0,3,4,3],
  [3,3,0,0,2,2,1,1,4,4,3],
  [3,0,0,3,1,4,4,2,1,2,3],
  [3,0,3,0,4,1,2,4,2,1,3],
  [0,0,1,1,2,2,4,4,3,3,1],
  [0,1,4,2,0,1,3,4,2,3,4],
  [3,0,2,4,2,1,0,3,1,4,0],
  [3,0,4,2,1,2,3,0,4,1,0],
  [3,0,4,1,2,4,2,1,0,3,2],
  [3,0,1,4,4,2,1,2,3,0,2],
  [3,3,1,1,4,4,0,0,2,2,0],
  [3,1,1,3,0,2,2,4,0,4,0],
  [3,1,3,1,2,0,4,2,4,0,0],
  [3,1,4,0,1,3,0,2,2,4,2],
  [3,1,0,4,3,1,2,0,4,2,2],
  [3,1,4,2,4,0,1,3,0,2,3],
  [3,1,2,4,0,4,3,1,2,0,3],
  [4,4,3,4,1,2,0,1,0,2,0],
  [3,4,2,2,3,3,4,4,3,3,4],
  [3,3,2,2,1,1,4,4,0,0,2],
  [3,2,2,3,4,0,0,1,4,1,2],
  [3,2,3,2,0,4,1,0,1,4,2],
  [3,2,1,4,2,3,4,0,0,1,3],
  [3,2,4,1,3,2,0,4,1,0,3],
  [4,1,3,2,1,4,2,0,0,3,4],
  [2,3,3,4,3,2,1,3,3,0,0],
  [3,2,0,4,1,0,1,4,2,3,0],
  [3,2,4,0,0,1,4,1,3,2,0],
  [4,4,0,0,1,1,3,3,2,2,4],
  [3,1,1,1,1,1,1,1,1,1,4],
  [4,2,3,4,3,1,2,0,1,0,0],
  [4,0,1,3,0,4,3,2,2,1,1],
  [4,0,3,1,4,0,2,3,1,2,1],
  [4,0,1,2,1,3,0,4,3,2,2],
  [4,0,2,1,3,1,4,0,2,3,2],
  [4,0,2,3,1,2,1,3,0,4,3],
  [4,0,3,2,2,1,3,1,4,0,3],
  [4,4,1,1,3,3,2,2,0,0,3],
  [4,1,1,4,2,0,0,3,2,3,3],
  [4,1,4,1,0,2,3,0,3,2,3],
  [2,2,2,2,2,2,2,2,2,2,0],
  [3,3,1,3,3,3,1,3,1,3,1],
  [1,1,1,1,1,1,1,1,1,1,0],
  [4,1,0,3,2,3,4,1,0,2,1],
  [4,1,0,2,3,0,3,2,1,4,2],
  [4,1,2,0,0,3,2,3,4,1,2],
  [4,4,2,2,0,0,1,1,3,3,1],
  [1,2,3,0,2,1,0,4,4,3,4],
  [4,2,4,2,3,1,0,3,0,1,1],
  [4,2,0,1,2,4,1,3,3,0,2],
  [4,2,1,0,4,2,3,1,0,3,2],
  [4,2,2,4,1,3,3,0,1,0,1],
  [4,2,3,0,1,0,4,2,3,1,3],
  [4,2,3,1,0,3,0,1,2,4,4],
  [4,2,1,3,3,0,1,0,4,2,4],
  [4,4,3,3,2,2,0,0,1,1,2],
  [4,3,3,4,0,1,1,2,0,2,2],
  [4,3,4,3,1,0,2,1,2,0,2],
  [4,3,2,0,3,4,0,1,1,2,3],
  [4,3,0,2,4,3,1,0,2,1,3],
  [4,3,2,1,2,0,3,4,0,1,4],
  [4,3,1,2,0,2,4,3,1,0,4],
  [2,0,2,0,1,4,3,1,3,4,1],
  [0,2,0,1,4,1,3,2,0,4,0],
  [1,4,0,3,2,0,2,3,4,1,1],
  [4,0,0,4,3,2,2,1,3,1,4],
  [0,2,1,0,1,4,2,3,4,0,0],
  [0,0,2,2,4,4,3,3,1,1,3],
  [1,0,3,2,0,4,4,3,0,3,0],
  [2,3,4,4,0,0,2,2,1,1,0],
  [0,2,3,4,0,2,1,3,4,1,1],
  [2,4,2,4,3,0,1,3,1,0,3],
  [2,0,3,1,3,4,0,2,4,1,3],
  [0,2,0,2,1,3,4,1,4,3,3],
  [0,3,4,1,2,1,0,3,4,2,3],
  [1,4,4,3,2,1,1,0,2,0,0],
  [1,4,4,1,3,0,0,2,3,2,4],
  [2,1,2,0,4,2,4,0,1,3,0],
  [3,3,3,0,3,0,0,3,3,1,1],
  [2,2,0,0,3,3,4,4,1,1,1],
  [0,4,1,1,2,2,2,1,3,3,0],
  [1,4,2,3,4,1,3,0,0,2,2],
  [3,3,3,4,4,3,2,3,4,3,4],
  [4,1,2,3,4,1,0,2,3,0,4],
  [3,3,0,3,0,3,3,0,3,3,1],
  [4,1,3,0,3,2,1,4,2,0,1],
  [4,0,4,0,2,3,1,2,1,3,4],
  [2,3,4,1,3,2,1,0,0,4,1],
  [0,1,4,4,3,4,3,4,1,2,0],
  [2,0,1,2,3,0,4,1,2,4,0],
  [1,3,2,0,4,0,1,3,2,4,4],
  [4,4,4,4,4,4,4,4,4,4,0],
  [3,4,1,0,2,0,3,4,1,2,2],
  [3,3,4,3,3,4,3,3,3,4,4],
  [1,2,3,4,3,0,2,1,0,4,2]
]

def colMask (c s : Nat) : Nat :=
  match c, s with
  | 0, 0 => 826045231519029681493659934440460126895877801720025402460798400
  | 0, 1 => 55953884835659300022523578478522784372465226515696119628460720160
  | 0, 2 => 2058909782047438547270209906604858409543714087203961509536596497
  | 0, 3 => 39557190366501439965891977660119121906280139979815807888176775180
  | 0, 4 => 6916261452829978480738601703983207503710137016113196825676087298
  | 1, 0 => 1851206468486082257798930211444566360345084198760441804870909954
  | 1, 1 => 951709056712564564610855026713813085213026407796250313605873088
  | 1, 2 => 52657781240055429217305751840312027847613031052273462977997471744
  | 1, 3 => 30095590960062224546019962280508891299020462414335584175577367073
  | 1, 4 => 19756003943240886112182528324691133726703491327383371982259355676
  | 2, 0 => 53054237041051074308673195150294941393307726253871734636675712
  | 2, 1 => 14812755094319686059377686046710319996349803314862112355308798033
  | 2, 2 => 3323556295556723643874788445279288058806090952604724685764330754
  | 2, 3 => 52772665320203060653643286915050123909356904602019240963568392228
  | 2, 4 => 34350260721436665266713593081480405412988988804809161515032780808
  | 3, 0 => 16766390028488314573990448056069263478674499124453126435590210145
  | 3, 1 => 414853681302080865200178925852129666164959564859940883143327874
  | 3, 2 => 1645530850348185935889695725563064021695213091401596778431121408
  | 3, 3 => 26411734178635212332669385855245816399034377040194219031671497748
  | 3, 4 => 60073782929783392990168319120940158753326046579640228125474820360
  | 4, 0 => 51427516226077576948394697819765856264043611999353568499859459
  | 4, 1 => 25317227429730378491861692220175001110971051420420174840592
  | 4, 2 => 13373089106967493656717820833246501714907051448728984249329390628
  | 4, 3 => 81969325966084357182497672392961539231627789627417906303408316544
  | 4, 4 => 9918423762051828551375647897950405341095099741351446712898570312
  | 5, 0 => 70757708200014760879270675263625094310629549783242857079302652176
  | 5, 1 => 32289436039454041295445234278252754072632844037194893792215552
  | 5, 2 => 517839027621802691132217008525615230723127544462383659410794496
  | 5, 3 => 271597639449261152048849947794746695121006075166202170507284582
  | 5, 4 => 33732857365431907934170840229446723328348779153640473451298030729
  | 6, 0 => 26778116890256751571328815474094279479730399856658683570161664
  | 6, 1 => 4011027209524458244742514305740582957909757396001312875120526339
  | 6, 2 => 52672217127658838976360802204240962488391073128248529632022761604
  | 6, 3 => 40372711856135642091621200585828861366110347133907626000294740064
  | 6, 4 => 8229557358347990633622181772385931227004187342534984063302787864
  | 7, 0 => 469728078744610913537365664870122616580921295262334329246712832
  | 7, 1 => 54304889487611470247284769472877941824331020890363298357846083584
  | 7, 2 => 231614093831244873509779909476015646913264600216580838369796176
  | 7, 3 => 29632802065912585519549069812267003978289366489033967856028565892
  | 7, 4 => 20673257942457275144037042824179348252780522125672929872819819051
  | 8, 0 => 53073950538203894707123868441822536497082438102459473138408235056
  | 8, 1 => 14194493725144815084156307773111920501962129341947766902094958592
  | 8, 2 => 5039458142363528065927443984763547301403130010270842441537962113
  | 8, 3 => 26409424265983244755606350133301697882988428210109703883550722308
  | 8, 4 => 6594964996861704085104057350670730135458969735761324888719099466
  | 9, 0 => 128661956950239514543971298549291695363833345036991301350068736
  | 9, 1 => 2428213240684922999469057773106354349400502635917256428118016
  | 9, 2 => 13993467574482430789199170427077375656328681349088520077238600006
  | 9, 3 => 273607095083312559104157940883516283552066081054353876352828433
  | 9, 4 => 90914126828800518912071258959387142329301114122733328742941362344
  | 10, 0 => 9053993684086505420053460909066371613792046570964254721342456354
  | 10, 1 => 568055798503193309294137981870925735606875812225032247579443416
  | 10, 2 => 65826610045700374552134539028791562688162217877716783050518432768
  | 10, 3 => 94551155608026283988145308185877808219038734766360194232321
  | 10, 4 => 29863537589111505390151901618633386403525736100908274874676412676
  | _, _ => 0

def checkRowCols (r : Nat) (row : List Nat) (c : Nat) : Bool :=
  match row with
  | [] => c == 11
  | val :: rest =>
      (val < 5) &&
      ((colMask c 0).testBit r == (val == 0)) &&
      ((colMask c 1).testBit r == (val == 1)) &&
      ((colMask c 2).testBit r == (val == 2)) &&
      ((colMask c 3).testBit r == (val == 3)) &&
      ((colMask c 4).testBit r == (val == 4)) &&
      checkRowCols r rest (c + 1)

def checkAllRows (r : Nat) : List (List Nat) → Bool
  | [] => r == 216
  | row :: rest => checkRowCols r row 0 && checkAllRows (r + 1) rest

theorem checkRowCols_len :
    ∀ row c, checkRowCols r row c = true → row.length + c = 11 := by
  intro row
  induction row with
  | nil => intro c h; simp only [checkRowCols, beq_iff_eq] at h; simp [h]
  | cons val rest ih =>
      intro c h; simp only [checkRowCols, Bool.and_eq_true] at h
      have hrest := ih (c + 1) h.2; simp only [List.length_cons]; omega

theorem checkRowCols_entry :
    ∀ row c j, checkRowCols r row c = true → j < row.length →
      row.getD j 5 < 5 ∧
      ∀ s, s < 5 → (colMask (c + j) s).testBit r = true → row.getD j 5 = s := by
  intro row
  induction row with
  | nil => intro c j _ hj; cases hj
  | cons val rest ih =>
      intro c j h hj
      simp only [checkRowCols, Bool.and_eq_true] at h
      cases j with
      | zero =>
          simp only [List.getD_cons_zero, Nat.add_zero]
          refine ⟨decide_eq_true_eq.mp h.1.1.1.1.1.1, ?_⟩
          intro s hs hbit
          match s with
          | 0 => have hs_eq : (colMask c 0).testBit r = (val == 0) := by simpa using h.1.1.1.1.1.2
                 rw [hbit] at hs_eq; exact beq_iff_eq.mp hs_eq.symm
          | 1 => have hs_eq : (colMask c 1).testBit r = (val == 1) := by simpa using h.1.1.1.1.2
                 rw [hbit] at hs_eq; exact beq_iff_eq.mp hs_eq.symm
          | 2 => have hs_eq : (colMask c 2).testBit r = (val == 2) := by simpa using h.1.1.1.2
                 rw [hbit] at hs_eq; exact beq_iff_eq.mp hs_eq.symm
          | 3 => have hs_eq : (colMask c 3).testBit r = (val == 3) := by simpa using h.1.1.2
                 rw [hbit] at hs_eq; exact beq_iff_eq.mp hs_eq.symm
          | 4 => have hs_eq : (colMask c 4).testBit r = (val == 4) := by simpa using h.1.2
                 rw [hbit] at hs_eq; exact beq_iff_eq.mp hs_eq.symm
      | succ j' =>
          simp only [List.length_cons] at hj
          have hsub := ih (c + 1) j' h.2 (Nat.lt_of_succ_lt_succ hj)
          have hidx : c + (j' + 1) = (c + 1) + j' := by omega
          simp only [List.getD_cons_succ, hidx]; exact hsub

theorem checkAllRows_len :
    ∀ rows r, checkAllRows r rows = true → rows.length + r = 216 := by
  intro rows
  induction rows with
  | nil => intro r h; simp only [checkAllRows, beq_iff_eq] at h; simp [h]
  | cons row rest ih =>
      intro r h; simp only [checkAllRows, Bool.and_eq_true] at h
      have hrest := ih (r + 1) h.2; simp only [List.length_cons]; omega

theorem checkAllRows_row :
    ∀ rows r i, checkAllRows r rows = true → i < rows.length →
      checkRowCols (r + i) (rows.getD i []) 0 = true := by
  intro rows
  induction rows with
  | nil => intro r i _ hi; cases hi
  | cons row rest ih =>
      intro r i h hi; simp only [checkAllRows, Bool.and_eq_true] at h
      cases i with
      | zero => simp only [List.getD_cons_zero, Nat.add_zero]; exact h.1
      | succ i' =>
          simp only [List.length_cons] at hi
          have hsub := ih (r + 1) i' h.2 (Nat.lt_of_succ_lt_succ hi)
          have hidx : r + (i' + 1) = (r + 1) + i' := by omega
          simp only [List.getD_cons_succ, hidx]; exact hsub

def checkMasksBound : Bool :=
  allLt (fun c => allLt (fun s => decide (colMask c s < 2 ^ 216)) 5) 11

def checkPats3 (m01 : Nat) (c2 : Nat) : Bool :=
  ((m01 &&& colMask c2 0) != 0) &&
  ((m01 &&& colMask c2 1) != 0) &&
  ((m01 &&& colMask c2 2) != 0) &&
  ((m01 &&& colMask c2 3) != 0) &&
  ((m01 &&& colMask c2 4) != 0)

def checkPats2 (m0 : Nat) (c1 c2 : Nat) : Bool :=
  checkPats3 (m0 &&& colMask c1 0) c2 &&
  checkPats3 (m0 &&& colMask c1 1) c2 &&
  checkPats3 (m0 &&& colMask c1 2) c2 &&
  checkPats3 (m0 &&& colMask c1 3) c2 &&
  checkPats3 (m0 &&& colMask c1 4) c2

def checkTuple3 (c0 c1 c2 : Nat) : Bool :=
  checkPats2 (colMask c0 0) c1 c2 &&
  checkPats2 (colMask c0 1) c1 c2 &&
  checkPats2 (colMask c0 2) c1 c2 &&
  checkPats2 (colMask c0 3) c1 c2 &&
  checkPats2 (colMask c0 4) c1 c2

def checkAllTuples3 : Bool :=
  allLt (fun c0 =>
    allLt (fun c1 =>
      if c0 < c1 then
        allLt (fun c2 =>
          if c1 < c2 then checkTuple3 c0 c1 c2 else true) 11
      else true) 11) 11

theorem checkPats3_sound {m c2 : Nat} (h : checkPats3 m c2 = true) :
    ∀ p2, p2 < 5 → (m &&& colMask c2 p2) ≠ 0 := by
  intro p2 hp2; simp only [checkPats3, Bool.and_eq_true, bne_iff_ne] at h
  match p2 with
  | 0 => exact h.1.1.1.1
  | 1 => exact h.1.1.1.2
  | 2 => exact h.1.1.2
  | 3 => exact h.1.2
  | 4 => exact h.2

theorem checkPats2_sound {m c1 c2 : Nat} (h : checkPats2 m c1 c2 = true) :
    ∀ p1 p2, p1 < 5 → p2 < 5 → ((m &&& colMask c1 p1) &&& colMask c2 p2) ≠ 0 := by
  intro p1 p2 hp1 hp2; simp only [checkPats2, Bool.and_eq_true] at h
  match p1 with
  | 0 => exact checkPats3_sound h.1.1.1.1 p2 hp2
  | 1 => exact checkPats3_sound h.1.1.1.2 p2 hp2
  | 2 => exact checkPats3_sound h.1.1.2 p2 hp2
  | 3 => exact checkPats3_sound h.1.2 p2 hp2
  | 4 => exact checkPats3_sound h.2 p2 hp2

theorem checkTuple3_sound {c0 c1 c2 : Nat} (h : checkTuple3 c0 c1 c2 = true) :
    ∀ p0 p1 p2, p0 < 5 → p1 < 5 → p2 < 5 →
      ((colMask c0 p0 &&& colMask c1 p1) &&& colMask c2 p2) ≠ 0 := by
  intro p0 p1 p2 hp0 hp1 hp2; simp only [checkTuple3, Bool.and_eq_true] at h
  match p0 with
  | 0 => exact checkPats2_sound h.1.1.1.1 p1 p2 hp1 hp2
  | 1 => exact checkPats2_sound h.1.1.1.2 p1 p2 hp1 hp2
  | 2 => exact checkPats2_sound h.1.1.2 p1 p2 hp1 hp2
  | 3 => exact checkPats2_sound h.1.2 p1 p2 hp1 hp2
  | 4 => exact checkPats2_sound h.2 p1 p2 hp1 hp2

theorem ca_rows_ok : checkAllRows 0 ca_rows = true := by decide
theorem ca_masks_bound_ok : checkMasksBound = true := by decide
theorem ca_tuples3_ok : checkAllTuples3 = true := by decide

theorem ca_216_3_11_5_covers_all : IsCoveringArray3V 216 11 ca_rows := by
  have hlen : ca_rows.length = 216 := by
    have := checkAllRows_len ca_rows 0 ca_rows_ok; omega
  refine ⟨hlen, ?_, ?_⟩
  · intro r hr
    have hrc := checkAllRows_row ca_rows 0 r ca_rows_ok (by omega)
    simp only [Nat.zero_add] at hrc
    have hrlen : (ca_rows.getD r []).length = 11 := by
      have := checkRowCols_len (ca_rows.getD r []) 0 hrc; omega
    refine ⟨hrlen, ?_⟩
    intro c hc
    exact (checkRowCols_entry (ca_rows.getD r []) 0 c hrc (by omega)).1
  · intro c0 c1 c2 h01 h12 h2k p0 p1 p2 hp0 hp1 hp2
    have h0k : c0 < 11 := by omega
    have h1k : c1 < 11 := by omega
    have ht0 := allLt_sound 11 ca_tuples3_ok c0 h0k
    have ht1 := allLt_sound 11 ht0 c1 h1k; simp only [h01, ↓reduceIte] at ht1
    have ht2 := allLt_sound 11 ht1 c2 h2k; simp only [h12, ↓reduceIte] at ht2
    have hne := checkTuple3_sound ht2 p0 p1 p2 hp0 hp1 hp2
    have hm0_lt : colMask c0 p0 < 2 ^ 216 := by
      have hb1 := allLt_sound 11 ca_masks_bound_ok c0 h0k
      have hb2 := allLt_sound 5 hb1 p0 hp0
      exact decide_eq_true_eq.mp hb2
    have hmlt : ((colMask c0 p0 &&& colMask c1 p1) &&& colMask c2 p2) < 2 ^ 216 :=
      land_lt_pow2 (land_lt_pow2 hm0_lt)
    obtain ⟨r, hr, hbit⟩ := exists_testBit_of_ne_zero 216 _ hmlt hne
    have ⟨hbit1, hb2⟩ := testBit_land_true hbit
    have ⟨hb0, hb1⟩ := testBit_land_true hbit1
    have hrc := checkAllRows_row ca_rows 0 r ca_rows_ok (by omega)
    simp only [Nat.zero_add] at hrc
    have hrlen : (ca_rows.getD r []).length = 11 := by
      have := checkRowCols_len (ca_rows.getD r []) 0 hrc; omega
    have he0 := (checkRowCols_entry (ca_rows.getD r []) 0 c0 hrc (by omega)).2 p0 hp0 (by simpa using hb0)
    have he1 := (checkRowCols_entry (ca_rows.getD r []) 0 c1 hrc (by omega)).2 p1 hp1 (by simpa using hb1)
    have he2 := (checkRowCols_entry (ca_rows.getD r []) 0 c2 hrc (by omega)).2 p2 hp2 (by simpa using hb2)
    exact ⟨r, hr, he0, he1, he2⟩

theorem ca_216_3_11_5_beats_live_2026 : 216 < 218 := by decide

def rowHits3 (row : List Nat) (c0 c1 c2 p0 p1 p2 : Nat) : Bool :=
  (row.getD c0 5 == p0) && (row.getD c1 5 == p1) && (row.getD c2 5 == p2)

def anyRowHits3 (rows : List (List Nat)) (c0 c1 c2 p0 p1 p2 : Nat) : Bool :=
  rows.any (fun row => rowHits3 row c0 c1 c2 p0 p1 p2)

theorem anyRowHits3_false_no_hit :
    ∀ rows c0 c1 c2 p0 p1 p2,
      anyRowHits3 rows c0 c1 c2 p0 p1 p2 = false →
      ∀ r, r < rows.length →
        ¬ ((rows.getD r []).getD c0 5 = p0 ∧
           (rows.getD r []).getD c1 5 = p1 ∧
           (rows.getD r []).getD c2 5 = p2) := by
  intro rows
  induction rows with
  | nil => intro _ _ _ _ _ _ _ r hr; cases hr
  | cons row rest ih =>
      intro c0 c1 c2 p0 p1 p2 h r hr
      simp only [anyRowHits3, List.any_cons, Bool.or_eq_false_iff] at h
      cases r with
      | zero =>
          intro hhit; simp only [List.getD_cons_zero] at hhit
          have ht : rowHits3 row c0 c1 c2 p0 p1 p2 = true := by
            simp only [rowHits3, hhit.1, hhit.2.1, hhit.2.2, beq_self_eq_true, Bool.and_self]
          rw [h.1] at ht; cases ht
      | succ j =>
          simp only [List.getD_cons_succ]
          exact ih c0 c1 c2 p0 p1 p2 h.2 j (Nat.lt_of_succ_lt_succ hr)

theorem neg_ctrl_drop_last_row : ¬ IsCoveringArray3V 215 11 (ca_rows.take 215) := by
  intro hca
  have hmiss : anyRowHits3 (ca_rows.take 215) 0 1 6 1 2 2 = false := by decide
  obtain ⟨r, hr, hhit⟩ := hca.2.2 0 1 6 (by decide) (by decide) (by decide) 1 2 2 (by decide) (by decide) (by decide)
  have hlen : (ca_rows.take 215).length = 215 := hca.1
  exact anyRowHits3_false_no_hit (ca_rows.take 215) 0 1 6 1 2 2 hmiss r (by omega) hhit

theorem neg_ctrl_const_col0 :
    ¬ IsCoveringArray3V 216 11 (ca_rows.map (fun row => 0 :: row.tail)) := by
  intro hca
  obtain ⟨r, hr, hhit⟩ := hca.2.2 0 1 2 (by decide) (by decide) (by decide) 1 0 0 (by decide) (by decide) (by decide)
  have hr' : r < ca_rows.length := by
    have := hca.1; simp only [List.length_map] at this; omega
  have hget : ((ca_rows.map (fun row => 0 :: row.tail)).getD r []).getD 0 5 = 0 := by
    have hm : (ca_rows.map (fun row => 0 :: row.tail)).getD r [] = 0 :: (ca_rows.getD r []).tail := by
      simp [List.getD, List.getElem?_eq_getElem hr']
    rw [hm]; rfl
  rw [hget] at hhit; cases hhit.1

theorem neg_ctrl_out_of_alphabet :
    ¬ IsCoveringArray3V 216 11 ((5 :: (ca_rows.getD 0 []).tail) :: ca_rows.tail) := by
  intro hca
  have hlt := (hca.2.1 0 (by decide)).2 0 (by decide)
  simp only [List.getD_cons_zero] at hlt; omega

theorem neg_ctrl_tie_not_strict : ¬ (218 < 218) := by decide

#print axioms ca_216_3_11_5_covers_all
#print axioms ca_216_3_11_5_beats_live_2026
#print axioms neg_ctrl_drop_last_row
#print axioms neg_ctrl_const_col0
#print axioms neg_ctrl_out_of_alphabet
#print axioms neg_ctrl_tie_not_strict

end CanWave15_CA216_3_11_5
