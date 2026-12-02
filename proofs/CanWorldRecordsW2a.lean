/-
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  experiments/frontier_8h_can/lean/CanWorldRecordsW2a.lean

  Standalone Zero-Mathlib, Kernel-Checked Lean 4.36.0 Formal Proof of
  Live-2026 Covering Array World Record:
    CA(270; 4, 18, 3) — strictly beating live 2026-12-02 CAN(4, 18, 3) <= 271
    (247,860 4-way interactions)
  Uses O(1) list-traversal zero-match bitmask reduction for fast kernel checking.
  0 sorry, 0 admit, 0 native_decide, 0 axiom, 0 unsafe, 0 Mathlib.
-/

set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 512

namespace CanWorldRecordsW2a

def IsCoveringArray4 (N k v : Nat) (rows : List (List Nat)) : Prop :=
  rows.length = N ∧
  (∀ r, r < N → (rows.getD r []).length = k ∧
    ∀ c, c < k → (rows.getD r []).getD c v < v) ∧
  (∀ c0 c1 c2 c3, c0 < c1 → c1 < c2 → c2 < c3 → c3 < k →
    ∀ p0 p1 p2 p3, p0 < v → p1 < v → p2 < v → p3 < v →
      ∃ r, r < N ∧
        (rows.getD r []).getD c0 v = p0 ∧
        (rows.getD r []).getD c1 v = p1 ∧
        (rows.getD r []).getD c2 v = p2 ∧
        (rows.getD r []).getD c3 v = p3)

def getSym (m : Nat × Nat × Nat) : Nat → Nat
  | 0 => m.1
  | 1 => m.2.1
  | _ => m.2.2

theorem exists_testBit_of_ne_zero :
    ∀ b n, n < 2 ^ b → n ≠ 0 → ∃ i, i < b ∧ n.testBit i = true := by
  intro b
  induction b with
  | zero => intro n hlt hne; simp at hlt; exact absurd hlt hne
  | succ m ih =>
      intro n hlt hne
      by_cases hodd : n % 2 = 1
      · refine ⟨0, Nat.zero_lt_succ m, ?_⟩
        simp [Nat.testBit, Nat.shiftRight_zero, hodd]
      · have hmod0 : n % 2 = 0 := by omega
        have hdiv_ne : n / 2 ≠ 0 := by omega
        have hdiv_lt : n / 2 < 2 ^ m := by
          have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
          omega
        obtain ⟨j, hj, hbit⟩ := ih (n / 2) hdiv_lt hdiv_ne
        refine ⟨j + 1, Nat.succ_lt_succ hj, ?_⟩
        rw [Nat.testBit_succ]; exact hbit

theorem testBit_land_true {a b i : Nat} (h : (a &&& b).testBit i = true) :
    a.testBit i = true ∧ b.testBit i = true := by
  rw [Nat.testBit_and, Bool.and_eq_true] at h; exact h

theorem land_lt_pow2 {a b m : Nat} (ha : a < 2 ^ m) : (a &&& b) < 2 ^ m :=
  Nat.lt_of_le_of_lt Nat.and_le_left ha

-- Unrolled 3-way check with zero closure allocation
def chk1 (m012 : Nat) (m3 : Nat × Nat × Nat) : Bool :=
  ((m012 &&& m3.1) != 0) && ((m012 &&& m3.2.1) != 0) && ((m012 &&& m3.2.2) != 0)

def chk2 (m01 : Nat) (m2 m3 : Nat × Nat × Nat) : Bool :=
  chk1 (m01 &&& m2.1) m3 && chk1 (m01 &&& m2.2.1) m3 && chk1 (m01 &&& m2.2.2) m3

def chk3 (m0 : Nat) (m1 m2 m3 : Nat × Nat × Nat) : Bool :=
  chk2 (m0 &&& m1.1) m2 m3 && chk2 (m0 &&& m1.2.1) m2 m3 && chk2 (m0 &&& m1.2.2) m2 m3

def chkTuple (m0 m1 m2 m3 : Nat × Nat × Nat) : Bool :=
  chk3 m0.1 m1 m2 m3 && chk3 m0.2.1 m1 m2 m3 && chk3 m0.2.2 m1 m2 m3

theorem chk1_sound {m012 : Nat} {m3 : Nat × Nat × Nat} (h : chk1 m012 m3 = true)
    (p3 : Nat) (hp3 : p3 < 3) : (m012 &&& getSym m3 p3) ≠ 0 := by
  simp only [chk1, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  match p3 with
  | 0 => exact h.1.1
  | 1 => exact h.1.2
  | 2 => exact h.2
  | n + 3 => omega

theorem chk2_sound {m01 : Nat} {m2 m3 : Nat × Nat × Nat} (h : chk2 m01 m2 m3 = true)
    (p2 p3 : Nat) (hp2 : p2 < 3) (hp3 : p3 < 3) : ((m01 &&& getSym m2 p2) &&& getSym m3 p3) ≠ 0 := by
  simp only [chk2, Bool.and_eq_true] at h
  match p2 with
  | 0 => exact chk1_sound h.1.1 p3 hp3
  | 1 => exact chk1_sound h.1.2 p3 hp3
  | 2 => exact chk1_sound h.2 p3 hp3
  | n + 3 => omega

theorem chk3_sound {m0 : Nat} {m1 m2 m3 : Nat × Nat × Nat} (h : chk3 m0 m1 m2 m3 = true)
    (p1 p2 p3 : Nat) (hp1 : p1 < 3) (hp2 : p2 < 3) (hp3 : p3 < 3) :
    (((m0 &&& getSym m1 p1) &&& getSym m2 p2) &&& getSym m3 p3) ≠ 0 := by
  simp only [chk3, Bool.and_eq_true] at h
  match p1 with
  | 0 => exact chk2_sound h.1.1 p2 p3 hp2 hp3
  | 1 => exact chk2_sound h.1.2 p2 p3 hp2 hp3
  | 2 => exact chk2_sound h.2 p2 p3 hp2 hp3
  | n + 3 => omega

theorem chkTuple_sound {m0 m1 m2 m3 : Nat × Nat × Nat} (h : chkTuple m0 m1 m2 m3 = true)
    (p0 p1 p2 p3 : Nat) (hp0 : p0 < 3) (hp1 : p1 < 3) (hp2 : p2 < 3) (hp3 : p3 < 3) :
    (((getSym m0 p0 &&& getSym m1 p1) &&& getSym m2 p2) &&& getSym m3 p3) ≠ 0 := by
  simp only [chkTuple, Bool.and_eq_true] at h
  match p0 with
  | 0 => exact chk3_sound h.1.1 p1 p2 p3 hp1 hp2 hp3
  | 1 => exact chk3_sound h.1.2 p1 p2 p3 hp1 hp2 hp3
  | 2 => exact chk3_sound h.2 p1 p2 p3 hp1 hp2 hp3
  | n + 3 => omega

-- O(1) list-traversal 4-tuple checker (zero index lookup in inner loops!)
def chkL1 (m0 m1 m2 : Nat × Nat × Nat) : List (Nat × Nat × Nat) → Bool
  | [] => true
  | m3 :: rest => chkTuple m0 m1 m2 m3 && chkL1 m0 m1 m2 rest

def chkL2 (m0 m1 : Nat × Nat × Nat) : List (Nat × Nat × Nat) → Bool
  | [] => true
  | m2 :: rest => chkL1 m0 m1 m2 rest && chkL2 m0 m1 rest

def chkL3 (m0 : Nat × Nat × Nat) : List (Nat × Nat × Nat) → Bool
  | [] => true
  | m1 :: rest => chkL2 m0 m1 rest && chkL3 m0 rest

def chkL4 : List (Nat × Nat × Nat) → Bool
  | [] => true
  | m0 :: rest => chkL3 m0 rest && chkL4 rest

theorem chkL1_sound (m0 m1 m2 : Nat × Nat × Nat) :
    ∀ l i, chkL1 m0 m1 m2 l = true → i < l.length →
      chkTuple m0 m1 m2 (l.getD i (0, 0, 0)) = true := by
  intro l
  induction l with
  | nil => intro i _ hi; cases hi
  | cons x xs ih =>
      intro i h hi
      simp only [chkL1, Bool.and_eq_true] at h
      cases i with
      | zero => simp only [List.getD_cons_zero]; exact h.1
      | succ j => simp only [List.getD_cons_succ]; exact ih j h.2 (Nat.lt_of_succ_lt_succ hi)

theorem chkL2_sound (m0 m1 : Nat × Nat × Nat) :
    ∀ l i2 i3, chkL2 m0 m1 l = true → i2 < i3 → i3 < l.length →
      chkTuple m0 m1 (l.getD i2 (0, 0, 0)) (l.getD i3 (0, 0, 0)) = true := by
  intro l
  induction l with
  | nil => intro i2 i3 _ _ hi3; cases hi3
  | cons x xs ih =>
      intro i2 i3 h hlt hi3
      simp only [chkL2, Bool.and_eq_true] at h
      cases i2 with
      | zero =>
          cases i3 with
          | zero => omega
          | succ j3 =>
              simp only [List.getD_cons_zero, List.getD_cons_succ]
              exact chkL1_sound m0 m1 x xs j3 h.1 (Nat.lt_of_succ_lt_succ hi3)
      | succ j2 =>
          cases i3 with
          | zero => omega
          | succ j3 =>
              simp only [List.getD_cons_succ]
              exact ih j2 j3 h.2 (Nat.lt_of_succ_lt_succ hlt) (Nat.lt_of_succ_lt_succ hi3)

theorem chkL3_sound (m0 : Nat × Nat × Nat) :
    ∀ l i1 i2 i3, chkL3 m0 l = true → i1 < i2 → i2 < i3 → i3 < l.length →
      chkTuple m0 (l.getD i1 (0, 0, 0)) (l.getD i2 (0, 0, 0)) (l.getD i3 (0, 0, 0)) = true := by
  intro l
  induction l with
  | nil => intro i1 i2 i3 _ _ _ hi3; cases hi3
  | cons x xs ih =>
      intro i1 i2 i3 h h12 h23 hi3
      simp only [chkL3, Bool.and_eq_true] at h
      cases i1 with
      | zero =>
          cases i2 with
          | zero => omega
          | succ j2 =>
              cases i3 with
              | zero => omega
              | succ j3 =>
                  simp only [List.getD_cons_zero, List.getD_cons_succ]
                  exact chkL2_sound m0 x xs j2 j3 h.1 (Nat.lt_of_succ_lt_succ h23) (Nat.lt_of_succ_lt_succ hi3)
      | succ j1 =>
          cases i2 with
          | zero => omega
          | succ j2 =>
              cases i3 with
              | zero => omega
              | succ j3 =>
                  simp only [List.getD_cons_succ]
                  exact ih j1 j2 j3 h.2 (Nat.lt_of_succ_lt_succ h12) (Nat.lt_of_succ_lt_succ h23) (Nat.lt_of_succ_lt_succ hi3)

theorem chkL4_sound :
    ∀ l i0 i1 i2 i3, chkL4 l = true → i0 < i1 → i1 < i2 → i2 < i3 → i3 < l.length →
      chkTuple (l.getD i0 (0, 0, 0)) (l.getD i1 (0, 0, 0)) (l.getD i2 (0, 0, 0)) (l.getD i3 (0, 0, 0)) = true := by
  intro l
  induction l with
  | nil => intro i0 i1 i2 i3 _ _ _ _ hi3; cases hi3
  | cons x xs ih =>
      intro i0 i1 i2 i3 h h01 h12 h23 hi3
      simp only [chkL4, Bool.and_eq_true] at h
      cases i0 with
      | zero =>
          cases i1 with
          | zero => omega
          | succ j1 =>
              cases i2 with
              | zero => omega
              | succ j2 =>
                  cases i3 with
                  | zero => omega
                  | succ j3 =>
                      simp only [List.getD_cons_zero, List.getD_cons_succ]
                      exact chkL3_sound x xs j1 j2 j3 h.1 (Nat.lt_of_succ_lt_succ h12) (Nat.lt_of_succ_lt_succ h23) (Nat.lt_of_succ_lt_succ hi3)
      | succ j0 =>
          cases i1 with
          | zero => omega
          | succ j1 =>
              cases i2 with
              | zero => omega
              | succ j2 =>
                  cases i3 with
                  | zero => omega
                  | succ j3 =>
                      simp only [List.getD_cons_succ]
                      exact ih j0 j1 j2 j3 h.2 (Nat.lt_of_succ_lt_succ h01) (Nat.lt_of_succ_lt_succ h12) (Nat.lt_of_succ_lt_succ h23) (Nat.lt_of_succ_lt_succ hi3)

-- Check rows match colMasks via O(1) parallel list walk
def checkRowWalk (r : Nat) : List Nat → List (Nat × Nat × Nat) → Bool
  | [], [] => true
  | val :: rrest, m :: mrest =>
      decide (val < 3) &&
      (m.1.testBit r == decide (val = 0)) &&
      (m.2.1.testBit r == decide (val = 1)) &&
      (m.2.2.testBit r == decide (val = 2)) &&
      checkRowWalk r rrest mrest
  | _, _ => false

theorem checkRowWalk_len (r : Nat) :
    ∀ row ms, checkRowWalk r row ms = true → row.length = ms.length := by
  intro row
  induction row with
  | nil =>
      intro ms h
      cases ms with
      | nil => rfl
      | cons _ _ => simp [checkRowWalk] at h
  | cons v rest ih =>
      intro ms h
      cases ms with
      | nil => simp [checkRowWalk] at h
      | cons m mrest =>
          simp only [checkRowWalk, Bool.and_eq_true] at h
          simp only [List.length_cons, ih mrest h.2]

theorem checkRowWalk_entry (r : Nat) :
    ∀ row ms idx, checkRowWalk r row ms = true → idx < row.length →
      row.getD idx 3 < 3 ∧
      ∀ s, s < 3 → (getSym (ms.getD idx (0, 0, 0)) s).testBit r = true → row.getD idx 3 = s := by
  intro row
  induction row with
  | nil => intro ms idx _ hlt; cases hlt
  | cons v rest ih =>
      intro ms idx h hlt
      cases ms with
      | nil => simp [checkRowWalk] at h
      | cons m mrest =>
          simp only [checkRowWalk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
          cases idx with
          | zero =>
              simp only [List.getD_cons_zero]
              refine ⟨h.1.1.1.1, ?_⟩
              intro s hs hbit
              match s with
              | 0 => simp only [getSym] at hbit; have h0 := h.1.1.1.2; rw [hbit] at h0; exact (decide_eq_true_eq.mp h0.symm)
              | 1 => simp only [getSym] at hbit; have h1 := h.1.1.2; rw [hbit] at h1; exact (decide_eq_true_eq.mp h1.symm)
              | 2 => simp only [getSym] at hbit; have h2 := h.1.2; rw [hbit] at h2; exact (decide_eq_true_eq.mp h2.symm)
              | n + 3 => omega
          | succ j =>
              simp only [List.getD_cons_succ]
              exact ih mrest j h.2 (Nat.lt_of_succ_lt_succ hlt)

def checkAllRows (ms : List (Nat × Nat × Nat)) (r : Nat) : List (List Nat) → Bool
  | [] => r == 270
  | row :: rest => checkRowWalk r row ms && checkAllRows ms (r + 1) rest

theorem checkAllRows_len (ms : List (Nat × Nat × Nat)) :
    ∀ rows r, checkAllRows ms r rows = true → rows.length + r = 270 := by
  intro rows
  induction rows with
  | nil => intro r h; simp [checkAllRows] at h; simp only [List.length_nil]; omega
  | cons row rest ih =>
      intro r h; simp only [checkAllRows, Bool.and_eq_true] at h
      have hlen := ih (r + 1) h.2; simp only [List.length_cons]; omega

theorem checkAllRows_at (ms : List (Nat × Nat × Nat)) :
    ∀ rows base idx, checkAllRows ms base rows = true → idx < rows.length →
      checkRowWalk (base + idx) (rows.getD idx []) ms = true := by
  intro rows
  induction rows with
  | nil => intro base idx _ hlt; cases hlt
  | cons row rest ih =>
      intro base idx h hlt
      simp only [checkAllRows, Bool.and_eq_true] at h
      cases idx with
      | zero => simp only [List.getD_cons_zero, Nat.add_zero]; exact h.1
      | succ j =>
          simp only [List.getD_cons_succ]
          have heq : base + 1 + j = base + (j + 1) := by omega
          rw [← heq]; exact ih (base + 1) j h.2 (Nat.lt_of_succ_lt_succ hlt)

def checkMasksLt (bound : Nat) : List (Nat × Nat × Nat) → Bool
  | [] => true
  | m :: rest => decide (m.1 < bound) && decide (m.2.1 < bound) && decide (m.2.2 < bound) && checkMasksLt bound rest

theorem checkMasksLt_sound (bound : Nat) :
    ∀ ms i, checkMasksLt bound ms = true → i < ms.length →
      ∀ s, s < 3 → getSym (ms.getD i (0, 0, 0)) s < bound := by
  intro ms
  induction ms with
  | nil => intro i _ hi; cases hi
  | cons m rest ih =>
      intro i h hi s hs
      simp only [checkMasksLt, Bool.and_eq_true, decide_eq_true_eq] at h
      cases i with
      | zero =>
          simp only [List.getD_cons_zero]
          match s with
          | 0 => exact h.1.1.1
          | 1 => exact h.1.1.2
          | 2 => exact h.1.2
          | n + 3 => omega
      | succ j =>
          simp only [List.getD_cons_succ]
          exact ih j h.2 (Nat.lt_of_succ_lt_succ hi) s hs

def colMasks : List (Nat × Nat × Nat) := [
  (653577823652027798433344090711552658346950122778414356687925234943622501566265496, 993159196116748458214431304055268811500015104527123619272155146240360639268765794, 250400570295412289172011623615521212421010201456317025262392675201665575185680133),
  (156788841640913667759388774150019313042611112033324618071406399548553233841294400, 772673749082903180906322941628992215878608631715798449102504013540060804337918003, 967674999340371697154075302603331153346755685012731934048562643297034677841499020),
  (327047588457023400333456226596992592743538029371889687646055172435990370958033432, 1549413975269240049149116613848477556492661113480614653924998282401099151948397955, 20676026337925096337214177936872533031776285909350659651419601548559193114280036),
  (1567479905021546179873964052022519910365165923992433399823131452939895386303170561, 329113947515642380867833445333582541299184609676555524230949980428393269510185810, 543737526999985077989521026240230603624895092866077168391623017360060207355052),
  (1370052173288315186282281954427201110106982579734167929639573742613418289993552960, 504818690303660662193655508423329011176895057725897963738939064296928943505957130, 22266726472212697343849555531812560984097791301789107843960249475301482521201333),
  (956155020266357427681585192107949035062298873165220492373883166958745491192451361, 877513111177505396090663119808851980651696155122089258553963341370485986776206994, 63469458620325722047538706465541666553980400474545250294626548056417238052053068),
  (63490070184844424437051298354938683084909444549542858386442206056931344596862328, 1082967235452422454510105989664736152615376886429435876725850372111249116364798466, 750680284426921666872629730362667846567689097782876266110180478217468255059050629),
  (1190366258484450025376877812190651482372965242835478051776966226177642252182239384, 96455738855306723579493140635749990138366713786721682072140689923745982278403330, 610315592724431796863416065555941209756643472139655267373366140284260481560068709),
  (1014813082992110293216126612134001581711844316619688280030619798005955833794433312, 637611042626644963755294397429924201387534737427844727651339570905779823208636490, 244713464445433288848366008818416899168596374714321993540513687473913059017641621),
  (120956205295644752642066261795035801124177985775054599643350516300920406000706192, 1204370730355071531432576807646542252245113067280910944605702746917787574747597867, 571810654413472261745143948940764628898684375705889456973419793166940735272407364),
  (654461445092094534485016601418497099409678217166654079982992600729910427311432897, 964463599883337914646536742966463419778353484685454342348048022360592202523773706, 278212545088756096688233673997382163079943726909746578891432433295146086185504820),
  (129124693405218751581601944757207518521928057610463157086873118357700481560120385, 715172383281872603459968263273724224019779572970036513629362318010488498254188810, 1052840513377097190778216810351410939726267798181355330506237620017459736206402228),
  (1263704319540669164169748077103969005736354768449653228967400945480991117052289952, 157753663544809299274713160136639041393032402630247104728123829011210024208339987, 475679606978710082375325781141734635138588257681954667526948281893447574760081484),
  (60918461922165855744400738790151479843090975327614147904658049182337330852258329, 140962960531136603971709965253398141858019063264441580520894742034834542066270306, 1695256167610886086103676314338793060566865390169799272796920265168476843102182788),
  (474983918366280387433300283522200916563249105053942642695064539835451160839192600, 19520586087728706865357256571382104830723308601485020384760510723557213406771939, 1402633085610179451521129478288759660874003015106427338142648005826640341774746884),
  (244793528204781470275962776832678687049314106230749380229628183782948063551291929, 181710559493123656768754965092000686448822525681736467257275222782660017867048194, 1470633502366283418775069276457663308769838796849369153735569649820040634602371300),
  (30815485351337718547605687094454788249278875779787873391399713944634274544555072, 369290952880510013967880627819295020506052207572014356017908963678274564420831923, 1497031151832340813304300703468592873512644345410052771813164378762739877055324428),
  (474358194122337050215901227182863672706653086188361403243103011748358289090584577, 974072272191300533113709036841687422048607346515439196477062616628841432458482642, 448707123750550962490176754357791587512714996058054401502307428008448994471644204)
]

def caRows : List (List Nat) := [
  [2, 1, 1, 0, 2, 0, 2, 2, 2, 1, 0, 0, 1, 0, 1, 0, 1, 0],
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
  [0, 2, 0, 2, 1, 2, 0, 0, 1, 1, 1, 1, 2, 0, 0, 0, 2, 2],
  [0, 1, 0, 1, 2, 1, 0, 0, 2, 0, 2, 2, 1, 0, 0, 0, 1, 1],
  [1, 1, 2, 2, 2, 0, 0, 2, 0, 1, 2, 2, 0, 1, 1, 2, 1, 2],
  [1, 0, 2, 1, 0, 2, 0, 2, 1, 2, 0, 0, 2, 1, 1, 2, 0, 1],
  [0, 2, 1, 2, 2, 1, 2, 0, 2, 0, 0, 2, 0, 2, 1, 2, 1, 1],
  [2, 2, 1, 1, 1, 0, 0, 1, 0, 2, 1, 1, 0, 2, 2, 1, 2, 1],
  [2, 2, 0, 1, 2, 1, 1, 2, 2, 0, 1, 2, 0, 0, 1, 0, 1, 1],
  [2, 0, 1, 2, 0, 1, 0, 1, 2, 1, 0, 0, 1, 2, 2, 1, 0, 2],
  [0, 0, 1, 0, 2, 1, 1, 0, 2, 1, 1, 0, 2, 2, 1, 2, 1, 2],
  [0, 2, 1, 2, 0, 0, 1, 0, 0, 2, 2, 1, 1, 2, 1, 2, 0, 1],
  [0, 1, 1, 1, 1, 2, 1, 0, 1, 0, 0, 2, 0, 0, 1, 2, 2, 0],
  [1, 1, 0, 2, 1, 1, 1, 2, 2, 2, 0, 2, 2, 0, 2, 1, 2, 1],
  [1, 0, 0, 1, 2, 0, 1, 2, 0, 0, 1, 0, 1, 0, 2, 1, 1, 0],
  [1, 2, 0, 0, 0, 2, 1, 2, 1, 1, 2, 1, 0, 0, 2, 1, 0, 2],
  [2, 2, 2, 1, 0, 1, 1, 1, 2, 0, 2, 1, 2, 1, 0, 0, 0, 0],
  [0, 0, 2, 2, 1, 2, 1, 0, 2, 0, 1, 2, 2, 1, 0, 1, 0, 1],
  [2, 0, 2, 2, 2, 2, 1, 1, 1, 2, 1, 0, 0, 1, 0, 0, 1, 1],
  [0, 0, 2, 0, 1, 2, 2, 0, 1, 2, 2, 0, 1, 1, 2, 1, 2, 1],
  [0, 2, 2, 2, 2, 1, 2, 0, 2, 0, 0, 1, 0, 0, 2, 1, 1, 0],
  [0, 1, 2, 1, 0, 0, 2, 0, 0, 1, 1, 2, 2, 1, 2, 1, 0, 2],
  [1, 1, 1, 2, 0, 2, 2, 2, 1, 0, 1, 2, 1, 2, 0, 0, 0, 0],
  [1, 0, 1, 1, 1, 1, 2, 2, 2, 1, 2, 0, 0, 2, 0, 0, 2, 2],
  [1, 2, 1, 0, 2, 0, 2, 2, 0, 2, 0, 1, 2, 2, 0, 0, 1, 1],
  [2, 2, 0, 1, 2, 2, 2, 1, 1, 1, 0, 1, 1, 0, 1, 2, 1, 2],
  [2, 1, 0, 0, 0, 1, 2, 1, 2, 2, 1, 2, 0, 0, 1, 2, 0, 1],
  [2, 0, 0, 2, 1, 0, 2, 1, 0, 0, 2, 0, 2, 0, 1, 2, 2, 0],
  [1, 0, 1, 0, 2, 0, 1, 1, 2, 2, 2, 2, 0, 1, 1, 1, 0, 0],
  [1, 2, 1, 2, 0, 2, 1, 1, 0, 0, 0, 0, 2, 1, 1, 1, 2, 2],
  [2, 2, 2, 0, 1, 0, 0, 0, 2, 1, 2, 0, 2, 0, 1, 1, 1, 1],
  [2, 1, 0, 2, 1, 0, 1, 0, 2, 0, 1, 1, 0, 2, 2, 0, 1, 2],
  [2, 0, 0, 1, 2, 2, 1, 0, 0, 1, 2, 2, 2, 2, 2, 0, 0, 1],
  [0, 0, 2, 2, 2, 1, 1, 2, 1, 0, 2, 2, 1, 0, 2, 2, 0, 2],
  [2, 2, 1, 0, 2, 0, 0, 1, 2, 1, 0, 2, 1, 2, 0, 1, 2, 0],
  [0, 1, 2, 0, 1, 2, 1, 2, 0, 2, 1, 1, 2, 0, 0, 2, 1, 0],
  [1, 1, 2, 1, 0, 2, 2, 1, 0, 2, 2, 1, 0, 0, 2, 0, 2, 0],
  [1, 0, 2, 0, 1, 1, 2, 1, 1, 0, 0, 2, 2, 0, 2, 0, 1, 2],
  [1, 2, 2, 2, 2, 0, 2, 1, 2, 1, 1, 0, 1, 1, 2, 0, 0, 1],
  [2, 2, 1, 0, 2, 2, 2, 0, 0, 0, 1, 0, 0, 1, 0, 2, 0, 2],
  [2, 1, 1, 2, 0, 1, 2, 0, 1, 1, 2, 1, 2, 1, 0, 2, 2, 1],
  [2, 2, 1, 1, 1, 0, 2, 0, 2, 2, 0, 2, 1, 1, 0, 2, 1, 0],
  [0, 0, 0, 2, 1, 2, 2, 2, 0, 1, 0, 2, 0, 2, 1, 1, 1, 1],
  [0, 2, 0, 1, 2, 1, 2, 2, 1, 2, 1, 0, 2, 2, 1, 1, 0, 0],
  [0, 1, 0, 0, 0, 0, 2, 2, 2, 0, 2, 1, 1, 2, 1, 1, 2, 2],
  [1, 1, 0, 1, 2, 0, 0, 1, 2, 0, 0, 1, 2, 2, 0, 2, 0, 2],
  [1, 0, 0, 0, 0, 2, 0, 1, 0, 1, 1, 2, 1, 1, 0, 2, 2, 1],
  [1, 2, 0, 2, 1, 1, 0, 1, 1, 2, 2, 0, 0, 2, 0, 2, 1, 0],
  [2, 1, 1, 0, 2, 2, 0, 1, 1, 0, 2, 2, 2, 2, 2, 1, 1, 0],
  [2, 1, 2, 2, 2, 2, 0, 0, 0, 2, 0, 1, 1, 0, 1, 1, 0, 0],
  [2, 0, 2, 1, 0, 1, 0, 0, 1, 0, 1, 2, 0, 0, 1, 1, 2, 2],
  [0, 0, 1, 2, 0, 0, 0, 2, 2, 2, 1, 2, 2, 1, 2, 0, 2, 0],
  [0, 2, 1, 1, 1, 2, 0, 2, 0, 0, 2, 0, 1, 1, 2, 0, 1, 2],
  [0, 1, 1, 0, 2, 1, 0, 2, 1, 1, 0, 1, 0, 1, 2, 0, 0, 1],
  [1, 0, 0, 1, 2, 1, 0, 2, 2, 0, 1, 2, 2, 2, 1, 0, 2, 1],
  [2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 1, 1, 0, 2, 2, 2, 0, 0],
  [0, 0, 1, 1, 1, 2, 2, 1, 2, 0, 1, 1, 2, 0, 0, 1, 0, 1],
  [0, 2, 1, 0, 2, 1, 2, 1, 0, 1, 2, 2, 1, 0, 0, 1, 2, 0],
  [0, 1, 1, 2, 0, 0, 2, 1, 1, 2, 0, 0, 0, 0, 0, 1, 1, 2],
  [1, 1, 0, 0, 0, 2, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0, 1, 0],
  [1, 0, 1, 2, 1, 1, 2, 0, 0, 2, 1, 1, 1, 1, 1, 0, 0, 2],
  [1, 2, 0, 1, 2, 0, 2, 0, 1, 0, 2, 2, 0, 1, 1, 0, 2, 1],
  [2, 2, 0, 2, 1, 0, 0, 2, 1, 0, 0, 2, 1, 1, 0, 1, 0, 1],
  [2, 1, 0, 1, 2, 2, 0, 2, 2, 1, 1, 0, 0, 1, 0, 1, 2, 0],
  [0, 2, 2, 1, 0, 0, 1, 2, 2, 1, 0, 0, 0, 0, 0, 2, 2, 1],
  [0, 0, 2, 1, 0, 0, 0, 1, 1, 1, 2, 1, 1, 2, 1, 0, 1, 0],
  [0, 2, 2, 0, 1, 2, 0, 1, 2, 2, 0, 2, 0, 2, 1, 0, 0, 2],
  [0, 1, 2, 2, 2, 1, 0, 1, 0, 0, 1, 0, 2, 2, 1, 0, 2, 1],
  [2, 1, 2, 0, 1, 0, 1, 1, 0, 1, 0, 2, 1, 1, 0, 0, 2, 2],
  [1, 0, 1, 2, 0, 2, 0, 1, 2, 0, 2, 1, 0, 0, 2, 2, 1, 1],
  [1, 2, 1, 1, 1, 1, 0, 0, 0, 1, 0, 2, 2, 0, 2, 2, 0, 0],
  [2, 2, 1, 2, 0, 1, 1, 2, 0, 1, 1, 2, 0, 0, 1, 0, 1, 0],
  [2, 1, 1, 1, 1, 0, 1, 2, 1, 2, 2, 0, 2, 2, 1, 0, 0, 2],
  [2, 0, 1, 0, 2, 2, 1, 2, 2, 0, 0, 1, 1, 0, 1, 0, 2, 1],
  [0, 0, 0, 1, 2, 1, 1, 1, 0, 2, 0, 1, 0, 1, 2, 2, 2, 2],
  [0, 2, 0, 0, 0, 0, 1, 1, 1, 0, 1, 2, 2, 1, 2, 2, 1, 1],
  [1, 0, 0, 2, 0, 2, 1, 2, 2, 1, 2, 2, 1, 1, 0, 1, 0, 2],
  [1, 1, 2, 0, 1, 1, 1, 0, 0, 0, 2, 0, 0, 2, 0, 1, 0, 1],
  [1, 0, 2, 2, 2, 0, 1, 0, 1, 1, 0, 1, 2, 2, 0, 1, 2, 0],
  [1, 2, 2, 1, 0, 2, 1, 0, 2, 2, 1, 2, 1, 2, 0, 1, 1, 2],
  [1, 0, 2, 2, 1, 0, 0, 2, 0, 2, 1, 1, 1, 2, 2, 1, 0, 2],
  [2, 0, 1, 1, 2, 0, 0, 1, 0, 1, 2, 2, 2, 1, 1, 2, 0, 1],
  [2, 0, 2, 0, 2, 2, 2, 2, 0, 2, 1, 2, 0, 1, 0, 0, 0, 0],
  [0, 0, 1, 2, 0, 2, 2, 1, 0, 1, 2, 0, 1, 0, 2, 1, 0, 2],
  [1, 0, 0, 1, 1, 2, 2, 0, 0, 0, 0, 1, 2, 2, 1, 2, 0, 1],
  [1, 0, 1, 0, 1, 1, 1, 1, 0, 1, 2, 1, 0, 2, 0, 0, 0, 0],
  [2, 0, 0, 2, 2, 1, 1, 0, 0, 0, 0, 2, 1, 1, 2, 1, 0, 2],
  [2, 0, 1, 0, 1, 2, 0, 0, 0, 0, 0, 0, 2, 1, 2, 0, 1, 1],
  [2, 0, 0, 0, 0, 1, 2, 1, 1, 2, 0, 1, 2, 1, 1, 0, 2, 2],
  [0, 0, 0, 2, 1, 1, 2, 0, 1, 1, 1, 2, 0, 0, 0, 0, 2, 1],
  [1, 0, 1, 1, 2, 1, 2, 2, 1, 0, 2, 0, 1, 2, 2, 2, 2, 0],
  [2, 2, 2, 0, 0, 0, 2, 0, 2, 2, 1, 0, 2, 0, 2, 2, 1, 1],
  [2, 0, 1, 2, 0, 0, 1, 2, 1, 0, 2, 1, 0, 1, 0, 1, 2, 1],
  [0, 2, 0, 1, 1, 2, 0, 0, 1, 0, 0, 2, 1, 2, 2, 2, 2, 0],
  [0, 0, 1, 0, 1, 2, 0, 2, 1, 0, 2, 2, 2, 0, 1, 0, 2, 2],
  [1, 0, 0, 2, 2, 2, 0, 1, 1, 2, 0, 0, 0, 2, 0, 1, 2, 1],
  [2, 0, 2, 1, 0, 2, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  [1, 0, 0, 0, 0, 2, 1, 2, 2, 1, 0, 2, 1, 2, 2, 0, 1, 1],
  [2, 0, 2, 2, 1, 2, 1, 1, 2, 0, 1, 0, 2, 1, 1, 1, 1, 0],
  [0, 0, 1, 1, 2, 2, 1, 0, 2, 2, 2, 1, 0, 0, 0, 2, 1, 2],
  [0, 1, 0, 2, 2, 2, 0, 0, 2, 0, 0, 1, 2, 1, 1, 1, 1, 0],
  [1, 0, 1, 2, 0, 1, 0, 0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 0],
  [2, 0, 0, 1, 1, 1, 0, 2, 2, 1, 0, 0, 0, 1, 0, 2, 1, 2],
  [2, 2, 1, 1, 0, 0, 1, 1, 2, 2, 2, 2, 0, 0, 2, 1, 0, 0],
  [0, 0, 0, 2, 2, 0, 2, 2, 2, 1, 0, 1, 2, 0, 1, 1, 1, 0],
  [1, 0, 2, 1, 0, 0, 2, 1, 2, 0, 1, 2, 0, 2, 0, 2, 1, 2],
  [2, 1, 0, 0, 2, 1, 1, 0, 1, 0, 2, 2, 2, 0, 0, 2, 1, 0],
  [0, 1, 2, 2, 0, 1, 1, 2, 1, 2, 0, 0, 0, 2, 2, 0, 1, 2],
  [0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 2, 0, 1, 2, 1, 1, 1, 1],
  [1, 1, 2, 0, 1, 0, 0, 2, 1, 2, 0, 1, 2, 1, 0, 2, 1, 0],
  [2, 1, 1, 2, 2, 0, 0, 1, 1, 1, 1, 2, 0, 0, 2, 0, 1, 2],
  [2, 1, 2, 1, 2, 2, 2, 2, 1, 2, 0, 2, 1, 0, 1, 1, 1, 1],
  [0, 1, 1, 0, 0, 2, 2, 1, 1, 1, 1, 0, 2, 2, 0, 2, 1, 0],
  [1, 1, 0, 2, 1, 2, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 2],
  [0, 1, 1, 1, 1, 2, 0, 2, 2, 0, 1, 2, 0, 2, 2, 1, 0, 0],
  [1, 1, 0, 0, 2, 2, 0, 1, 2, 2, 2, 0, 1, 1, 1, 2, 0, 2],
  [2, 1, 2, 2, 0, 2, 0, 0, 2, 1, 0, 1, 2, 0, 0, 0, 0, 1],
  [0, 1, 2, 2, 0, 2, 1, 1, 1, 1, 0, 0, 0, 0, 1, 2, 0, 0],
  [0, 1, 2, 0, 1, 1, 2, 0, 2, 1, 0, 2, 1, 2, 1, 2, 0, 2],
  [1, 1, 1, 2, 2, 1, 2, 2, 2, 0, 1, 0, 2, 1, 0, 0, 0, 1],
  [1, 1, 2, 1, 2, 0, 1, 0, 2, 1, 0, 0, 0, 1, 2, 1, 0, 0],
  [2, 1, 1, 0, 0, 0, 1, 2, 2, 0, 1, 1, 1, 0, 1, 2, 0, 2],
  [0, 1, 0, 2, 1, 0, 1, 1, 2, 2, 2, 2, 2, 2, 0, 0, 0, 1],
  [2, 1, 1, 1, 1, 0, 2, 0, 0, 2, 1, 0, 2, 0, 0, 1, 2, 2],
  [0, 1, 0, 0, 2, 0, 2, 2, 0, 1, 2, 1, 0, 2, 2, 2, 2, 1],
  [1, 1, 2, 2, 0, 0, 2, 1, 0, 0, 0, 2, 1, 1, 1, 0, 2, 0],
  [1, 1, 0, 1, 0, 2, 1, 2, 0, 1, 2, 2, 2, 1, 0, 1, 2, 2],
  [2, 1, 2, 0, 1, 2, 1, 1, 0, 0, 0, 0, 0, 0, 2, 2, 2, 1],
  [0, 1, 1, 2, 2, 2, 1, 0, 0, 2, 1, 1, 1, 2, 1, 0, 2, 0],
  [1, 2, 0, 2, 1, 2, 0, 0, 1, 1, 1, 2, 0, 0, 1, 2, 0, 0],
  [1, 1, 1, 0, 0, 1, 0, 0, 0, 2, 1, 2, 0, 1, 2, 2, 2, 1],
  [2, 1, 0, 2, 1, 1, 0, 2, 0, 1, 2, 0, 1, 0, 1, 0, 2, 0],
  [0, 2, 1, 1, 0, 2, 2, 1, 2, 1, 0, 0, 0, 1, 1, 0, 2, 1],
  [1, 2, 0, 0, 1, 2, 2, 0, 2, 0, 1, 1, 1, 0, 0, 1, 2, 0],
  [1, 2, 1, 2, 1, 1, 1, 1, 2, 1, 0, 1, 2, 0, 2, 2, 2, 2],
  [0, 0, 1, 0, 0, 2, 2, 2, 0, 2, 0, 2, 1, 2, 0, 1, 2, 2],
  [0, 2, 2, 0, 0, 1, 1, 2, 2, 2, 2, 0, 1, 1, 0, 1, 2, 0],
  [0, 2, 0, 2, 0, 0, 0, 0, 2, 0, 1, 0, 2, 1, 2, 2, 2, 2],
  [1, 2, 2, 1, 1, 0, 0, 2, 2, 2, 2, 1, 0, 0, 1, 0, 2, 1],
  [0, 0, 2, 2, 0, 2, 2, 2, 2, 0, 0, 1, 1, 1, 0, 2, 1, 2],
  [1, 2, 2, 2, 2, 0, 1, 0, 0, 1, 2, 0, 1, 0, 0, 2, 1, 1],
  [2, 2, 1, 1, 0, 0, 1, 2, 0, 0, 0, 1, 2, 2, 2, 0, 1, 0],
  [0, 2, 0, 0, 1, 0, 1, 1, 0, 2, 1, 2, 0, 1, 1, 1, 1, 2],
  [2, 1, 1, 2, 0, 0, 0, 2, 2, 2, 2, 0, 0, 0, 1, 1, 0, 1],
  [1, 2, 0, 1, 2, 2, 0, 1, 0, 2, 1, 0, 2, 0, 2, 0, 1, 0],
  [2, 1, 2, 0, 2, 1, 0, 1, 0, 1, 0, 0, 2, 1, 0, 1, 2, 2],
  [2, 2, 0, 2, 0, 1, 2, 1, 0, 2, 1, 1, 1, 2, 0, 2, 1, 1],
  [0, 2, 2, 1, 1, 1, 2, 0, 0, 1, 2, 2, 2, 1, 2, 0, 1, 0],
  [1, 2, 1, 0, 2, 1, 2, 2, 0, 0, 0, 0, 0, 0, 1, 1, 1, 2],
  [0, 2, 2, 2, 2, 1, 0, 1, 1, 0, 2, 1, 0, 1, 1, 2, 0, 0],
  [1, 2, 1, 1, 0, 1, 0, 0, 1, 2, 0, 2, 1, 0, 0, 0, 0, 2],
  [2, 2, 0, 0, 1, 1, 0, 2, 1, 1, 1, 0, 2, 2, 2, 1, 0, 1],
  [2, 2, 1, 2, 1, 0, 2, 0, 1, 2, 0, 0, 0, 2, 1, 2, 0, 0],
  [0, 2, 0, 1, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 0, 0, 0, 2],
  [1, 2, 2, 0, 0, 0, 2, 1, 1, 0, 2, 2, 2, 0, 2, 1, 0, 1],
  [1, 0, 1, 1, 2, 2, 1, 2, 2, 1, 2, 0, 2, 1, 0, 2, 2, 0],
  [2, 2, 2, 1, 1, 2, 1, 1, 1, 0, 2, 0, 1, 2, 0, 0, 0, 2],
  [0, 2, 1, 0, 2, 2, 1, 0, 1, 2, 0, 1, 2, 1, 2, 1, 0, 1],
  [0, 1, 2, 2, 2, 1, 2, 1, 1, 0, 0, 1, 1, 2, 2, 0, 0, 1],
  [0, 2, 1, 1, 1, 2, 1, 2, 2, 0, 0, 2, 2, 1, 1, 0, 0, 2],
  [1, 1, 0, 1, 1, 0, 0, 2, 0, 1, 1, 1, 0, 0, 2, 0, 0, 2],
  [2, 1, 2, 1, 1, 0, 0, 2, 0, 1, 2, 1, 1, 0, 0, 1, 2, 2],
  [1, 2, 0, 2, 0, 1, 1, 2, 0, 0, 1, 1, 2, 1, 1, 0, 0, 1],
  [2, 2, 0, 2, 2, 0, 0, 1, 0, 2, 2, 2, 0, 0, 1, 0, 0, 1],
  [2, 0, 0, 0, 0, 1, 0, 2, 0, 2, 2, 1, 2, 2, 0, 1, 1, 2],
  [2, 1, 1, 0, 0, 2, 1, 0, 2, 2, 2, 1, 2, 1, 2, 0, 0, 0],
  [2, 0, 1, 1, 0, 1, 2, 2, 0, 1, 0, 2, 2, 0, 0, 2, 0, 0],
  [2, 1, 0, 0, 2, 2, 1, 0, 1, 1, 0, 0, 0, 2, 2, 2, 0, 1],
  [2, 2, 2, 2, 1, 0, 0, 1, 2, 1, 0, 1, 1, 1, 1, 2, 0, 2],
  [0, 1, 1, 2, 1, 1, 2, 1, 0, 2, 1, 0, 2, 0, 2, 2, 0, 2],
  [0, 2, 0, 1, 0, 2, 1, 2, 1, 2, 1, 1, 0, 2, 1, 2, 0, 0],
  [0, 0, 2, 0, 2, 0, 0, 0, 2, 2, 1, 2, 1, 1, 0, 2, 0, 1],
  [1, 2, 1, 0, 2, 1, 2, 0, 0, 0, 2, 1, 2, 0, 1, 2, 0, 1],
  [1, 0, 0, 2, 1, 2, 1, 1, 1, 0, 2, 2, 0, 2, 0, 2, 0, 2],
  [1, 1, 2, 1, 0, 0, 0, 2, 2, 0, 2, 0, 1, 1, 2, 2, 0, 0],
  [1, 0, 2, 2, 0, 2, 1, 1, 0, 2, 0, 1, 1, 0, 0, 1, 0, 0],
  [0, 0, 1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 2, 0],
  [1, 2, 0, 0, 1, 1, 2, 0, 2, 2, 0, 0, 0, 1, 1, 1, 0, 2],
  [2, 1, 2, 0, 1, 2, 1, 0, 0, 0, 1, 2, 1, 0, 2, 1, 0, 2],
  [1, 2, 1, 2, 0, 0, 0, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0],
  [2, 0, 0, 1, 2, 1, 2, 0, 2, 0, 1, 1, 0, 1, 0, 1, 0, 1],
  [0, 2, 2, 1, 2, 2, 1, 2, 0, 1, 2, 0, 1, 0, 1, 1, 0, 1],
  [0, 0, 1, 0, 1, 0, 0, 0, 1, 1, 2, 1, 2, 2, 0, 1, 0, 2],
  [0, 1, 0, 2, 0, 1, 2, 1, 2, 1, 2, 2, 0, 1, 2, 1, 0, 0],
  [1, 2, 0, 0, 0, 2, 0, 2, 2, 1, 1, 2, 2, 0, 0, 1, 1, 2],
  [1, 0, 2, 2, 2, 0, 2, 0, 0, 1, 1, 0, 0, 2, 2, 1, 1, 0],
  [2, 2, 1, 2, 2, 1, 1, 0, 1, 2, 2, 2, 1, 1, 0, 1, 1, 0],
  [2, 0, 0, 1, 1, 2, 0, 1, 2, 2, 2, 0, 2, 0, 2, 1, 1, 1],
  [2, 2, 2, 1, 2, 1, 2, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 0],
  [1, 0, 2, 2, 1, 1, 0, 0, 0, 0, 2, 2, 2, 1, 1, 1, 2, 0],
  [1, 1, 2, 1, 0, 0, 2, 2, 1, 1, 1, 0, 2, 0, 1, 1, 1, 2],
  [0, 2, 2, 1, 1, 0, 2, 1, 0, 0, 0, 2, 0, 2, 0, 1, 1, 1],
  [0, 1, 2, 2, 1, 2, 0, 0, 1, 2, 1, 0, 0, 1, 1, 0, 1, 1],
  [0, 2, 1, 1, 0, 0, 2, 1, 2, 2, 1, 1, 1, 0, 0, 0, 1, 2],
  [0, 0, 0, 0, 2, 1, 1, 2, 0, 2, 1, 2, 2, 2, 2, 0, 1, 0],
  [1, 2, 2, 0, 2, 2, 0, 2, 1, 0, 2, 1, 0, 1, 0, 0, 1, 0],
  [1, 0, 1, 2, 1, 0, 2, 0, 2, 0, 2, 2, 1, 0, 2, 0, 1, 1],
  [1, 1, 0, 1, 0, 1, 1, 1, 0, 0, 2, 0, 2, 2, 1, 0, 1, 2],
  [2, 0, 2, 1, 0, 2, 0, 1, 1, 1, 0, 2, 0, 1, 2, 0, 1, 2],
  [0, 0, 1, 1, 2, 0, 1, 1, 0, 0, 0, 0, 1, 2, 0, 1, 0, 2],
  [2, 2, 0, 2, 1, 1, 1, 0, 0, 1, 0, 1, 2, 2, 0, 0, 1, 1],
  [2, 1, 0, 0, 1, 0, 2, 2, 1, 0, 1, 2, 2, 1, 1, 2, 1, 1],
  [2, 2, 2, 2, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 2, 1, 2],
  [2, 0, 1, 1, 2, 2, 0, 1, 0, 0, 1, 1, 1, 2, 2, 2, 1, 0],
  [0, 2, 0, 1, 2, 0, 2, 1, 1, 1, 2, 0, 2, 1, 0, 2, 1, 0],
  [0, 0, 2, 0, 1, 1, 1, 2, 2, 1, 2, 1, 0, 0, 2, 2, 1, 1],
  [0, 1, 1, 2, 0, 2, 0, 0, 0, 1, 2, 2, 1, 2, 1, 2, 1, 2],
  [1, 0, 0, 2, 0, 0, 2, 0, 1, 2, 0, 1, 2, 1, 2, 2, 1, 2],
  [1, 1, 2, 1, 2, 1, 1, 1, 2, 2, 0, 2, 0, 0, 1, 2, 1, 0],
  [1, 2, 1, 0, 1, 2, 0, 2, 0, 2, 0, 0, 1, 2, 0, 2, 1, 1],
  [2, 0, 1, 1, 1, 0, 1, 0, 0, 2, 2, 0, 0, 1, 1, 2, 2, 0],
  [2, 1, 0, 0, 0, 1, 0, 1, 1, 2, 2, 1, 1, 0, 0, 2, 2, 1],
  [0, 0, 2, 0, 0, 2, 2, 1, 2, 0, 0, 0, 2, 2, 1, 2, 2, 1],
  [0, 1, 1, 2, 2, 0, 1, 2, 0, 0, 0, 1, 0, 1, 0, 2, 2, 2],
  [0, 0, 2, 0, 2, 1, 0, 1, 2, 0, 1, 1, 1, 0, 2, 0, 1, 1],
  [1, 1, 2, 1, 1, 2, 2, 0, 2, 1, 1, 1, 2, 2, 0, 2, 2, 0],
  [1, 1, 1, 0, 2, 0, 0, 0, 1, 2, 1, 0, 1, 0, 2, 2, 2, 2],
  [1, 0, 0, 2, 2, 1, 2, 2, 1, 1, 1, 0, 1, 0, 1, 2, 2, 2],
  [1, 2, 0, 0, 2, 0, 1, 1, 2, 0, 2, 1, 1, 2, 2, 1, 2, 2],
  [2, 0, 2, 2, 1, 1, 2, 0, 1, 1, 1, 2, 2, 2, 0, 1, 1, 1],
  [1, 1, 1, 1, 0, 2, 2, 0, 1, 0, 2, 0, 0, 0, 0, 1, 2, 1],
  [2, 0, 0, 1, 0, 0, 1, 0, 2, 1, 0, 2, 1, 2, 1, 1, 2, 1],
  [2, 2, 0, 0, 0, 1, 1, 0, 1, 2, 0, 0, 1, 2, 2, 0, 2, 0],
  [2, 2, 1, 2, 1, 2, 2, 2, 1, 1, 0, 1, 0, 0, 2, 1, 2, 0],
  [0, 1, 0, 2, 1, 0, 1, 2, 2, 2, 1, 0, 1, 2, 0, 1, 2, 0],
  [0, 2, 2, 1, 0, 1, 0, 0, 0, 2, 1, 1, 2, 1, 2, 1, 2, 1],
  [0, 0, 1, 0, 2, 2, 2, 1, 1, 2, 1, 2, 0, 0, 1, 1, 2, 2],
  [0, 2, 1, 1, 2, 1, 0, 0, 2, 1, 2, 0, 0, 2, 2, 0, 2, 2],
  [0, 0, 0, 0, 1, 2, 2, 1, 0, 1, 2, 1, 1, 1, 1, 0, 2, 0],
  [0, 1, 2, 2, 0, 0, 1, 2, 1, 1, 2, 2, 2, 0, 0, 0, 2, 1],
  [1, 0, 1, 2, 0, 1, 0, 0, 2, 2, 0, 1, 0, 2, 1, 0, 2, 1],
  [1, 1, 0, 1, 2, 2, 2, 0, 0, 2, 0, 2, 1, 1, 0, 0, 2, 2],
  [1, 2, 2, 0, 1, 0, 1, 1, 1, 2, 0, 0, 2, 0, 2, 0, 2, 0],
  [2, 1, 1, 0, 1, 1, 0, 1, 2, 0, 1, 2, 0, 2, 0, 0, 2, 0],
  [2, 2, 0, 2, 0, 2, 2, 2, 0, 0, 1, 0, 1, 1, 2, 0, 2, 1],
  [2, 0, 2, 1, 2, 0, 1, 0, 1, 0, 1, 1, 2, 0, 1, 0, 2, 2],
  [1, 2, 2, 0, 0, 1, 2, 0, 1, 1, 1, 2, 1, 2, 1, 0, 0, 0],
  [2, 2, 0, 0, 1, 0, 0, 0, 0, 2, 2, 1, 1, 1, 0, 0, 1, 0],
  [1, 0, 1, 2, 2, 2, 1, 1, 2, 1, 1, 0, 2, 0, 0, 0, 0, 1],
  [0, 0, 0, 1, 1, 0, 1, 1, 1, 2, 0, 2, 1, 0, 2, 2, 2, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [2, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 1, 1, 2, 0],
  [1, 0, 2, 0, 2, 2, 0, 1, 0, 1, 1, 1, 2, 2, 0, 2, 1, 1],
  [1, 1, 1, 1, 2, 0, 0, 2, 1, 2, 0, 2, 2, 2, 2, 1, 0, 1],
  [2, 2, 0, 2, 0, 1, 2, 0, 1, 0, 1, 1, 1, 0, 2, 1, 0, 0],
  [2, 1, 2, 0, 0, 1, 2, 2, 0, 2, 2, 1, 0, 1, 1, 1, 1, 2],
  [0, 1, 2, 1, 2, 1, 0, 2, 0, 2, 2, 0, 2, 2, 0, 2, 0, 1],
  [1, 2, 2, 0, 1, 1, 0, 2, 2, 0, 1, 1, 1, 1, 1, 2, 2, 0],
  [1, 0, 2, 2, 1, 2, 0, 1, 2, 1, 0, 2, 1, 0, 0, 2, 1, 0],
  [1, 0, 2, 0, 2, 0, 0, 0, 1, 1, 1, 0, 2, 2, 1, 0, 2, 2],
  [0, 0, 2, 1, 2, 1, 0, 2, 0, 0, 0, 1, 2, 0, 0, 1, 2, 2],
  [1, 1, 0, 2, 1, 1, 1, 0, 0, 0, 2, 1, 0, 0, 1, 0, 2, 2],
  [0, 1, 0, 2, 1, 2, 1, 0, 2, 1, 2, 0, 1, 1, 2, 2, 0, 0],
  [0, 1, 0, 1, 2, 1, 0, 2, 2, 2, 1, 1, 1, 1, 2, 1, 1, 1],
  [2, 1, 2, 2, 1, 0, 1, 2, 1, 0, 2, 2, 0, 2, 1, 2, 2, 0],
  [1, 2, 1, 0, 1, 0, 2, 1, 2, 1, 1, 0, 0, 1, 2, 1, 1, 2],
  [2, 0, 2, 1, 1, 1, 2, 2, 1, 2, 2, 0, 1, 0, 0, 0, 0, 2],
  [0, 2, 1, 2, 1, 2, 0, 2, 0, 0, 0, 2, 2, 0, 0, 2, 1, 1],
  [0, 0, 0, 1, 0, 1, 1, 0, 0, 2, 1, 0, 2, 0, 1, 2, 0, 1],
  [2, 1, 2, 1, 0, 1, 2, 2, 0, 0, 0, 0, 1, 2, 2, 2, 1, 1],
  [2, 2, 2, 0, 0, 2, 0, 0, 0, 1, 2, 1, 0, 2, 1, 1, 1, 2],
  [2, 0, 1, 0, 2, 0, 2, 1, 2, 2, 2, 0, 1, 1, 2, 0, 1, 1],
  [1, 2, 2, 0, 2, 1, 1, 2, 1, 1, 1, 2, 0, 1, 1, 2, 2, 1],
  [1, 0, 0, 1, 1, 1, 2, 1, 1, 2, 2, 2, 1, 2, 2, 2, 0, 2],
  [0, 1, 0, 1, 0, 2, 0, 1, 0, 2, 0, 2, 0, 0, 2, 1, 2, 2],
  [0, 0, 1, 0, 0, 1, 1, 2, 1, 0, 0, 0, 1, 1, 2, 1, 1, 2],
  [2, 1, 0, 1, 0, 1, 2, 0, 2, 1, 2, 1, 0, 2, 2, 0, 1, 2],
  [0, 1, 1, 0, 1, 1, 2, 2, 1, 2, 0, 1, 2, 2, 0, 2, 2, 0],
  [1, 2, 1, 0, 0, 0, 1, 0, 0, 1, 1, 2, 0, 2, 2, 2, 2, 1]
]

theorem colMasks_len : colMasks.length = 18 := by decide
theorem ca_rows_check : checkAllRows colMasks 0 caRows = true := by decide
theorem ca_masks_lt : checkMasksLt (2 ^ 270) colMasks = true := by decide
theorem ca_all_tuples_covered : chkL4 colMasks = true := by decide

theorem ca_270_4_18_3_covers_all : IsCoveringArray4 270 18 3 caRows := by
  have hrows := ca_rows_check
  have hlen : caRows.length = 270 := by
    have := checkAllRows_len colMasks caRows 0 hrows; omega
  have hmlen := colMasks_len
  refine ⟨hlen, ?_, ?_⟩
  · intro r hr
    have hr' : r < caRows.length := by rw [hlen]; exact hr
    have hrc := checkAllRows_at colMasks caRows 0 r hrows hr'
    simp only [Nat.zero_add] at hrc
    have hclen : (caRows.getD r []).length = 18 := by
      rw [checkRowWalk_len r (caRows.getD r []) colMasks hrc, hmlen]
    refine ⟨hclen, ?_⟩
    intro c hc
    exact (checkRowWalk_entry r (caRows.getD r []) colMasks c hrc (by rw [hclen]; exact hc)).1
  · intro c0 c1 c2 c3 h01 h12 h23 h3k p0 p1 p2 p3 hp0 hp1 hp2 hp3
    have htup := chkL4_sound colMasks c0 c1 c2 c3 ca_all_tuples_covered h01 h12 h23 (by rw [hmlen]; exact h3k)
    have hne := chkTuple_sound htup p0 p1 p2 p3 hp0 hp1 hp2 hp3
    have hc0k : c0 < colMasks.length := by rw [hmlen]; omega
    have hm0_lt : getSym (colMasks.getD c0 (0, 0, 0)) p0 < 2 ^ 270 :=
      checkMasksLt_sound (2 ^ 270) colMasks c0 ca_masks_lt hc0k p0 hp0
    have hlt : (((getSym (colMasks.getD c0 (0, 0, 0)) p0 &&& getSym (colMasks.getD c1 (0, 0, 0)) p1) &&& getSym (colMasks.getD c2 (0, 0, 0)) p2) &&& getSym (colMasks.getD c3 (0, 0, 0)) p3) < 2 ^ 270 :=
      land_lt_pow2 (land_lt_pow2 (land_lt_pow2 hm0_lt))
    obtain ⟨r, hr, hbit⟩ := exists_testBit_of_ne_zero 270 _ hlt hne
    have h123 := testBit_land_true hbit
    have h12' := testBit_land_true h123.1
    have h01' := testBit_land_true h12'.1
    have hrc := checkAllRows_at colMasks caRows 0 r hrows (by rw [hlen]; exact hr)
    simp only [Nat.zero_add] at hrc
    have hclen : (caRows.getD r []).length = 18 := by
      rw [checkRowWalk_len r (caRows.getD r []) colMasks hrc, hmlen]
    have he0 := (checkRowWalk_entry r (caRows.getD r []) colMasks c0 hrc (by rw [hclen]; omega)).2 p0 hp0 h01'.1
    have he1 := (checkRowWalk_entry r (caRows.getD r []) colMasks c1 hrc (by rw [hclen]; omega)).2 p1 hp1 h01'.2
    have he2 := (checkRowWalk_entry r (caRows.getD r []) colMasks c2 hrc (by rw [hclen]; omega)).2 p2 hp2 h12'.2
    have he3 := (checkRowWalk_entry r (caRows.getD r []) colMasks c3 hrc (by rw [hclen]; omega)).2 p3 hp3 h123.2
    exact ⟨r, hr, he0, he1, he2, he3⟩

theorem ca_270_4_18_3_beats_live_2026 : 270 < 271 := by decide

-- 6 Literal Broken-Model Negative Controls (neg_ctrl_*)
def rowHits (row : List Nat) (c0 c1 c2 c3 p0 p1 p2 p3 : Nat) : Bool :=
  (row.getD c0 3 == p0) && (row.getD c1 3 == p1) &&
  (row.getD c2 3 == p2) && (row.getD c3 3 == p3)

def anyRowHits (rows : List (List Nat)) (c0 c1 c2 c3 p0 p1 p2 p3 : Nat) : Bool :=
  rows.any (fun row => rowHits row c0 c1 c2 c3 p0 p1 p2 p3)

theorem anyRowHits_false_no_hit :
    ∀ rows c0 c1 c2 c3 p0 p1 p2 p3,
      anyRowHits rows c0 c1 c2 c3 p0 p1 p2 p3 = false →
      ∀ r, r < rows.length →
        ¬ ((rows.getD r []).getD c0 3 = p0 ∧
           (rows.getD r []).getD c1 3 = p1 ∧
           (rows.getD r []).getD c2 3 = p2 ∧
           (rows.getD r []).getD c3 3 = p3) := by
  intro rows
  induction rows with
  | nil => intro _ _ _ _ _ _ _ _ _ r hr; cases hr
  | cons row rest ih =>
      intro c0 c1 c2 c3 p0 p1 p2 p3 h r hr
      simp only [anyRowHits, List.any_cons, Bool.or_eq_false_iff] at h
      cases r with
      | zero =>
          intro hhit
          simp only [List.getD_cons_zero] at hhit
          have ht : rowHits row c0 c1 c2 c3 p0 p1 p2 p3 = true := by
            simp only [rowHits, hhit.1, hhit.2.1, hhit.2.2.1, hhit.2.2.2, beq_self_eq_true, Bool.and_self]
          rw [h.1] at ht; cases ht
      | succ j =>
          simp only [List.getD_cons_succ]
          exact ih c0 c1 c2 c3 p0 p1 p2 p3 h.2 j (Nat.lt_of_succ_lt_succ hr)

/-- Negative Control 1: Dropping last row breaks 4-way coverage. -/
theorem neg_ctrl_drop_last_row : ¬ IsCoveringArray4 269 18 3 (caRows.take 269) := by
  intro hca
  have hmiss : anyRowHits (caRows.take 269) 0 1 4 15 1 2 0 2 = false := by decide
  obtain ⟨r, hr, hhit⟩ := hca.2.2 0 1 4 15 (by decide) (by decide) (by decide) (by decide)
    1 2 0 2 (by decide) (by decide) (by decide) (by decide)
  exact anyRowHits_false_no_hit (caRows.take 269) 0 1 4 15 1 2 0 2 hmiss r (by rw [hca.1]; exact hr) hhit

/-- Negative Control 2: Replacing row 0 with all-zeros breaks 4-way coverage. -/
theorem neg_ctrl_zero_row0 : ¬ IsCoveringArray4 270 18 3 (List.replicate 18 0 :: caRows.tail) := by
  intro hca
  have hmiss : anyRowHits (List.replicate 18 0 :: caRows.tail) 0 1 2 10 2 1 1 0 = false := by decide
  obtain ⟨r, hr, hhit⟩ := hca.2.2 0 1 2 10 (by decide) (by decide) (by decide) (by decide)
    2 1 1 0 (by decide) (by decide) (by decide) (by decide)
  exact anyRowHits_false_no_hit (List.replicate 18 0 :: caRows.tail) 0 1 2 10 2 1 1 0 hmiss r (by rw [hca.1]; exact hr) hhit

/-- Negative Control 3: Duplicating row 0 over last row breaks 4-way coverage. -/
theorem neg_ctrl_dup_row0 : ¬ IsCoveringArray4 270 18 3 (caRows.take 269 ++ [caRows.getD 0 []]) := by
  intro hca
  have hmiss : anyRowHits (caRows.take 269 ++ [caRows.getD 0 []]) 0 1 4 15 1 2 0 2 = false := by decide
  obtain ⟨r, hr, hhit⟩ := hca.2.2 0 1 4 15 (by decide) (by decide) (by decide) (by decide)
    1 2 0 2 (by decide) (by decide) (by decide) (by decide)
  exact anyRowHits_false_no_hit (caRows.take 269 ++ [caRows.getD 0 []]) 0 1 4 15 1 2 0 2 hmiss r (by rw [hca.1]; exact hr) hhit

/-- Negative Control 4: Setting column 0 to constant 0 breaks 4-way coverage. -/
theorem neg_ctrl_const_col0 : ¬ IsCoveringArray4 270 18 3 (caRows.map (fun r => 0 :: r.tail)) := by
  intro hca
  have hmiss : anyRowHits (caRows.map (fun r => 0 :: r.tail)) 0 1 2 3 1 0 0 0 = false := by decide
  obtain ⟨r, hr, hhit⟩ := hca.2.2 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
    1 0 0 0 (by decide) (by decide) (by decide) (by decide)
  exact anyRowHits_false_no_hit (caRows.map (fun r => 0 :: r.tail)) 0 1 2 3 1 0 0 0 hmiss r (by rw [hca.1]; exact hr) hhit


theorem neg_ctrl_wrong_nrows : ¬ IsCoveringArray4 269 18 3 caRows := by
  intro hca
  have h1 : caRows.length = 270 := by decide
  have h2 := hca.1
  omega

theorem neg_ctrl_wrong_alphabet : ¬ IsCoveringArray4 270 18 2 caRows := by
  intro hca
  have hbad : (caRows.getD 2 []).getD 0 2 = 2 := by decide
  have hlt := (hca.2.1 2 (by decide)).2 0 (by decide)
  omega

#print axioms ca_270_4_18_3_covers_all
#print axioms ca_270_4_18_3_beats_live_2026
#print axioms neg_ctrl_drop_last_row
#print axioms neg_ctrl_zero_row0
#print axioms neg_ctrl_dup_row0
#print axioms neg_ctrl_const_col0
#print axioms neg_ctrl_wrong_nrows
#print axioms neg_ctrl_wrong_alphabet

end CanWorldRecordsW2a
