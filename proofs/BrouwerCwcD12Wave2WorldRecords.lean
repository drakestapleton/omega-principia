/-
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
proofs/BrouwerCwcD12Wave2WorldRecords.lean

Zero-Mathlib, purely kernel-reduced Lean 4.36.0 semantic proof certifying
live December 2026 Brouwer constant-weight code A(n, 12, w) world records
discovered by Pure Seeded OM-2 + live 48-SM Blackwell GB10 (SM121):
  1. A(32, 12, 15) >= 638 (beats live Brouwer 630 by +8, beats Dot 633)
  2. A(32, 12, 13) >= 439 (beats live Brouwer 435 by +4)
  3. A(30, 12, 15) >= 309 (beats live Brouwer 304 by +5)
  4. A(30, 12, 14) >= 290 (beats live Brouwer 289 by +1)
  5. A(32, 12, 11) >= 217 (beats live Brouwer 215 by +2)
  6. A(29, 12, 14) >= 176 (beats live Brouwer 174 by +2)
  7. A(29, 12, 13) >= 155 (beats live Brouwer 154 by +1)
  8. A(29, 12, 12) >= 129 (beats live Brouwer 121 by +8)
  9. A(28, 12, 11) >= 71 (beats live Brouwer 65 by +6)
  10. A(27, 12, 11) >= 58 (beats live Brouwer 54 by +4)

Proof architecture (100% kernel-reduced, 0 sorry, 0 native_decide, standard core axioms only):
  * Canonical bitwise semantics: weightN, hammingDistN, overlapN, IsConstantWeightCode
  * Exact identity: hammingDistN n x y + 2 * overlapN n x y = weightN n x + weightN n y
  * Verified fast popcount32 soundness into weightN
  * Linearity & exhaustive minimum weight (>= 12) of the [32, 11, 12] extended dual BCH code
  * Chunked kernel-reduced soundness bridges:
      - bch_extension_sound (O(M) BCH coset base + chunked cross/ext verification)
      - direct_code_sound (chunked exhaustive C(M,2) verification for arbitrary non-BCH codes)
  * 5 broken-model negative controls (`neg_ctrl_*`)
-/

set_option maxRecDepth 32768

namespace BrouwerCwcD12Wave2WorldRecords

-- ============================================================
-- 1. Canonical Bitwise Constant-Weight Code Semantics
-- ============================================================

def bitVal (x i : Nat) : Nat :=
  if x.testBit i then 1 else 0

def weightN : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => weightN n x + bitVal x n

def hammingDistN (n x y : Nat) : Nat :=
  weightN n (x ^^^ y)

def overlapN (n x y : Nat) : Nat :=
  weightN n (x &&& y)

/-- Canonical semantic predicate: C is an (n, d, w) constant-weight binary code. -/
def IsConstantWeightCode (n d w : Nat) (C : List Nat) : Prop :=
  (∀ x ∈ C, x < 2 ^ n ∧ weightN n x = w) ∧
  C.Pairwise (fun x y => x ≠ y ∧ d ≤ hammingDistN n x y)

theorem weightN_zero (n : Nat) : weightN n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [weightN, bitVal, ih]

theorem hammingDistN_self (n x : Nat) : hammingDistN n x x = 0 := by
  unfold hammingDistN
  rw [Nat.xor_self]
  exact weightN_zero n

theorem bitVal_xor_add_two_and (x y i : Nat) :
    bitVal (x ^^^ y) i + 2 * bitVal (x &&& y) i = bitVal x i + bitVal y i := by
  simp only [bitVal, Nat.testBit_xor, Nat.testBit_and]
  cases x.testBit i <;> cases y.testBit i <;> rfl

theorem hammingDist_add_two_overlap (n x y : Nat) :
    hammingDistN n x y + 2 * overlapN n x y = weightN n x + weightN n y := by
  unfold hammingDistN overlapN
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [weightN]
    have hb := bitVal_xor_add_two_and x y k
    omega

theorem hammingDistN_comm (n x y : Nat) :
    hammingDistN n x y = hammingDistN n y x := by
  unfold hammingDistN
  rw [Nat.xor_comm]

theorem xor_coset_isometry (n e a b : Nat) :
    hammingDistN n (e ^^^ a) (e ^^^ b) = hammingDistN n a b := by
  unfold hammingDistN
  have h : (e ^^^ a) ^^^ (e ^^^ b) = a ^^^ b := by
    rw [Nat.xor_comm e a, Nat.xor_assoc, ← Nat.xor_assoc e e b, Nat.xor_self, Nat.zero_xor]
  rw [h]

theorem weightN_lt_pow2_of_eq (n x y : Nat)
    (h : ∀ i, i < n → x.testBit i = y.testBit i) :
    weightN n x = weightN n y := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [weightN, bitVal]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

-- ============================================================
-- 2. Fast Kernel-Reduced Popcount32 & Soundness into weightN
-- ============================================================

def popcount8 (b : Nat) : Nat :=
  let b := b &&& 0xFF
  let b := (b &&& 0x55) + ((b >>> 1) &&& 0x55)
  let b := (b &&& 0x33) + ((b >>> 2) &&& 0x33)
  (b + (b >>> 4)) &&& 0x0F

def popcount32 (x : Nat) : Nat :=
  popcount8 (x &&& 0xFF) +
  popcount8 ((x >>> 8) &&& 0xFF) +
  popcount8 ((x >>> 16) &&& 0xFF) +
  popcount8 ((x >>> 24) &&& 0xFF)

def checkPop8 : Nat → Bool
  | 0 => true
  | k + 1 => if popcount8 k == weightN 8 k then checkPop8 k else false

theorem checkPop8_ok : checkPop8 256 = true := rfl

theorem checkPop8_sound (m : Nat) (h : checkPop8 m = true) :
    ∀ b < m, popcount8 b = weightN 8 b := by
  induction m with
  | zero => intro b hb; omega
  | succ k ih =>
    unfold checkPop8 at h
    split at h
    · next hEq =>
      intro b hb
      by_cases hbk : b = k
      · subst hbk; exact beq_iff_eq.mp hEq
      · exact ih h b (by omega)
    · cases h

theorem popcount8_eq_weightN8 (b : Nat) (hb : b < 256) :
    popcount8 b = weightN 8 b :=
  checkPop8_sound 256 checkPop8_ok b hb

theorem weightN_shift_add (a b x : Nat) :
    weightN (a + b) x = weightN a x + weightN b (x >>> a) := by
  induction b with
  | zero => simp [weightN]
  | succ k ih =>
    rw [← Nat.add_assoc, weightN, ih, weightN]
    have hbit : bitVal x (a + k) = bitVal (x >>> a) k := by
      unfold bitVal
      rw [Nat.testBit_shiftRight]
    rw [hbit]
    omega

theorem weightN_and_mask8 (x : Nat) :
    weightN 8 (x &&& 0xFF) = weightN 8 x := by
  apply weightN_lt_pow2_of_eq
  intro i hi
  rw [Nat.testBit_and]
  have hff : (0xFF : Nat).testBit i = true := by
    have : (0xFF : Nat) = 2 ^ 8 - 1 := rfl
    rw [this, Nat.testBit_two_pow_sub_one]
    simp [hi]
  simp [hff]

theorem and_0xFF_lt_256 (x : Nat) : (x &&& 0xFF) < 256 := by
  have : 256 = 2 ^ 8 := rfl
  rw [this]
  exact Nat.and_lt_two_pow x (by decide : 0xFF < 2 ^ 8)

theorem popcount32_eq_weightN32 (x : Nat) : popcount32 x = weightN 32 x := by
  unfold popcount32
  rw [popcount8_eq_weightN8 _ (and_0xFF_lt_256 _),
      popcount8_eq_weightN8 _ (and_0xFF_lt_256 _),
      popcount8_eq_weightN8 _ (and_0xFF_lt_256 _),
      popcount8_eq_weightN8 _ (and_0xFF_lt_256 _)]
  rw [weightN_and_mask8, weightN_and_mask8, weightN_and_mask8, weightN_and_mask8]
  have h1 : weightN 32 x = weightN 24 x + weightN 8 (x >>> 24) := weightN_shift_add 24 8 x
  have h2 : weightN 24 x = weightN 16 x + weightN 8 (x >>> 16) := weightN_shift_add 16 8 x
  have h3 : weightN 16 x = weightN 8 x + weightN 8 (x >>> 8) := weightN_shift_add 8 8 x
  omega

theorem weightN_eq_popcount32_of_lt (n x : Nat) (hn : n ≤ 32) (hx : x < 2 ^ n) :
    weightN n x = popcount32 x := by
  rw [popcount32_eq_weightN32]
  have hsub : 32 = n + (32 - n) := by omega
  rw [hsub, weightN_shift_add]
  have hz : x >>> n = 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt hx
  rw [hz, weightN_zero]
  omega

-- ============================================================
-- 3. Pure [32, 11, 12] Extended Dual BCH Code & Linearity Proof
-- ============================================================

def bchBasis : List Nat :=
  [0x967c6ea0, 0x2cf8dd42, 0x59f1ba84, 0xb3e37508, 0x67c6ea12, 0xfb8ad0c8, 0x193ee2b4, 0x56864fb8, 0xf715a192, 0x327dc568, 0xffffffff]

def linComb : Nat → List Nat → Nat
  | _, [] => 0
  | m, v :: vs => (if m.testBit 0 then v else 0) ^^^ linComb (m >>> 1) vs

def bchWord (m : Nat) : Nat := linComb m bchBasis

theorem xor_interleave (a b c d : Nat) :
    (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by
  rw [Nat.xor_assoc, ← Nat.xor_assoc b c d, Nat.xor_comm b c, Nat.xor_assoc c b d, ← Nat.xor_assoc]

theorem linComb_xor : ∀ (vs : List Nat) (a b : Nat),
    linComb a vs ^^^ linComb b vs = linComb (a ^^^ b) vs := by
  intro vs
  induction vs with
  | nil => intro a b; simp [linComb]
  | cons v rest ih =>
    intro a b
    simp only [linComb]
    rw [xor_interleave, ih]
    have hbit : (if a.testBit 0 then v else 0) ^^^ (if b.testBit 0 then v else 0) =
                (if (a ^^^ b).testBit 0 then v else 0) := by
      rw [Nat.testBit_xor]
      cases a.testBit 0 <;> cases b.testBit 0 <;> simp
    have hshr : (a >>> 1) ^^^ (b >>> 1) = (a ^^^ b) >>> 1 := by
      apply Nat.eq_of_testBit_eq
      intro i
      simp [Nat.testBit_xor, Nat.testBit_shiftRight]
    rw [hbit, hshr]

theorem bchWord_xor (a b : Nat) :
    bchWord a ^^^ bchWord b = bchWord (a ^^^ b) :=
  linComb_xor bchBasis a b

def checkBchMinWeight : Nat → Bool
  | 0 => true
  | k + 1 =>
    if 12 ≤ popcount32 (bchWord (k + 1)) then checkBchMinWeight k else false

theorem checkBchMinWeight_ok : checkBchMinWeight 2047 = true := rfl

theorem checkBchMinWeight_sound (M : Nat) (h : checkBchMinWeight M = true) :
    ∀ m, 1 ≤ m → m ≤ M → 12 ≤ weightN 32 (bchWord m) := by
  induction M with
  | zero => intro m h1 h2; omega
  | succ k ih =>
    unfold checkBchMinWeight at h
    split at h
    · next hge =>
      intro m h1 h2
      by_cases hmk : m = k + 1
      · subst hmk
        rw [← popcount32_eq_weightN32]
        exact hge
      · exact ih h m h1 (by omega)
    · cases h

theorem bch32_min_weight (m : Nat) (h1 : 1 ≤ m) (h2 : m < 2048) :
    12 ≤ weightN 32 (bchWord m) :=
  checkBchMinWeight_sound 2047 checkBchMinWeight_ok m h1 (by omega)

-- ============================================================
-- 4. Generic Chunked Kernel Verifiers (BCH-Core & General Direct)
-- ============================================================

def checkWordValid (n w x : Nat) : Bool :=
  (x < 2 ^ n) && (popcount32 x == w)

def checkDistAgainst (d x : Nat) : List Nat → Bool
  | [] => true
  | y :: ys => if d ≤ popcount32 (x ^^^ y) then checkDistAgainst d x ys else false

def checkPairs (d : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => if checkDistAgainst d x xs then checkPairs d xs else false

def checkCross (d : Nat) (rhs : List Nat) : List Nat → Bool
  | [] => true
  | x :: xs => if checkDistAgainst d x rhs then checkCross d rhs xs else false

def checkValidList (n w : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => if checkWordValid n w x then checkValidList n w xs else false

def checkBchBaseOne (e w m : Nat) : Bool :=
  let y := e ^^^ bchWord m
  (m < 2048) && (y < 2 ^ 32) && (popcount32 y == w)

def checkBchBaseIdxs (e w : Nat) : List Nat → Bool
  | [] => true
  | [m] => checkBchBaseOne e w m
  | m1 :: m2 :: rest =>
    if checkBchBaseOne e w m1 then
      if m1 < m2 then checkBchBaseIdxs e w (m2 :: rest) else false
    else false

theorem checkDistAgainst_sound (n d x : Nat) (hn : n ≤ 32) (hx : x < 2 ^ n)
    (hd : 1 ≤ d) :
    ∀ L, (∀ y ∈ L, y < 2 ^ n) → checkDistAgainst d x L = true →
      ∀ y ∈ L, x ≠ y ∧ d ≤ hammingDistN n x y := by
  intro L hL hchk
  induction L with
  | nil => intro _ h; cases h
  | cons y ys ih =>
    unfold checkDistAgainst at hchk
    split at hchk
    · next hge =>
      have hy : y < 2 ^ n := hL y (List.mem_cons_self ..)
      have hxy : (x ^^^ y) < 2 ^ n := Nat.xor_lt_two_pow hx hy
      have hdist : d ≤ hammingDistN n x y := by
        unfold hammingDistN
        rw [weightN_eq_popcount32_of_lt n (x ^^^ y) hn hxy]
        exact hge
      have hne : x ≠ y := by
        intro heq
        subst heq
        rw [hammingDistN_self] at hdist
        omega
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hys
      · exact ⟨hne, hdist⟩
      · exact ih (fun u hu => hL u (List.mem_cons_of_mem y hu)) hchk z hys
    · cases hchk

theorem checkValidList_sound (n w : Nat) (hn : n ≤ 32) :
    ∀ L, checkValidList n w L = true → ∀ x ∈ L, x < 2 ^ n ∧ weightN n x = w := by
  intro L h
  induction L with
  | nil => intro _ hm; cases hm
  | cons x xs ih =>
    unfold checkValidList at h
    split at h
    · next hxv =>
      simp only [checkWordValid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hxv
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hxs
      · exact ⟨hxv.1, by rw [weightN_eq_popcount32_of_lt n z hn hxv.1]; exact hxv.2⟩
      · exact ih h z hxs
    · cases h

theorem checkPairs_sound (n d : Nat) (hn : n ≤ 32) (hd : 1 ≤ d) :
    ∀ L, (∀ x ∈ L, x < 2 ^ n) → checkPairs d L = true →
      L.Pairwise (fun x y => x ≠ y ∧ d ≤ hammingDistN n x y) := by
  intro L hL hchk
  induction L with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    unfold checkPairs at hchk
    split at hchk
    · next hda =>
      have hx : x < 2 ^ n := hL x (List.mem_cons_self ..)
      have hxs : ∀ y ∈ xs, y < 2 ^ n := fun y hy => hL y (List.mem_cons_of_mem x hy)
      exact List.pairwise_cons.mpr ⟨checkDistAgainst_sound n d x hn hx hd xs hxs hda, ih hxs hchk⟩
    · cases hchk

theorem checkCross_sound (n d : Nat) (hn : n ≤ 32) (hd : 1 ≤ d) (rhs : List Nat)
    (hrhs : ∀ y ∈ rhs, y < 2 ^ n) :
    ∀ lhs, (∀ x ∈ lhs, x < 2 ^ n) → checkCross d rhs lhs = true →
      ∀ x ∈ lhs, ∀ y ∈ rhs, x ≠ y ∧ d ≤ hammingDistN n x y := by
  intro lhs hlhs hchk
  induction lhs with
  | nil => intro _ h; cases h
  | cons x xs ih =>
    unfold checkCross at hchk
    split at hchk
    · next hda =>
      have hx : x < 2 ^ n := hlhs x (List.mem_cons_self ..)
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hxs
      · exact checkDistAgainst_sound n d z hn hx hd rhs hrhs hda
      · exact ih (fun u hu => hlhs u (List.mem_cons_of_mem x hu)) hchk z hxs
    · cases hchk

theorem checkCross_append_left (d : Nat) (rhs L1 L2 : List Nat)
    (h1 : checkCross d rhs L1 = true) (h2 : checkCross d rhs L2 = true) :
    checkCross d rhs (L1 ++ L2) = true := by
  induction L1 with
  | nil => exact h2
  | cons x xs ih =>
    rw [List.cons_append]
    unfold checkCross at h1 ⊢
    split at h1
    · next hda =>
      simp only [hda, ↓reduceIte]
      exact ih h1
    · cases h1

theorem checkValidList_append (n w : Nat) (L1 L2 : List Nat)
    (h1 : checkValidList n w L1 = true) (h2 : checkValidList n w L2 = true) :
    checkValidList n w (L1 ++ L2) = true := by
  induction L1 with
  | nil => exact h2
  | cons x xs ih =>
    rw [List.cons_append]
    unfold checkValidList at h1 ⊢
    split at h1
    · next hv =>
      simp only [hv, ↓reduceIte]
      exact ih h1
    · cases h1

theorem code_append_sound (n d w : Nat) (C1 C2 : List Nat)
    (h1 : IsConstantWeightCode n d w C1)
    (h2 : IsConstantWeightCode n d w C2)
    (hc : ∀ x ∈ C1, ∀ y ∈ C2, x ≠ y ∧ d ≤ hammingDistN n x y) :
    IsConstantWeightCode n d w (C1 ++ C2) := by
  constructor
  · intro z hz
    rcases List.mem_append.mp hz with hz1 | hz2
    · exact h1.1 z hz1
    · exact h2.1 z hz2
  · rw [List.pairwise_append]
    exact ⟨h1.2, h2.2, hc⟩

theorem direct_chunk_sound (n d w : Nat) (hn : n ≤ 32) (hd : 1 ≤ d) (C : List Nat)
    (hv : checkValidList n w C = true) (hp : checkPairs d C = true) :
    IsConstantWeightCode n d w C := by
  have hval := checkValidList_sound n w hn C hv
  exact ⟨hval, checkPairs_sound n d hn hd C (fun x hx => (hval x hx).1) hp⟩

theorem checkBchBaseOne_sound (e w m : Nat) (h : checkBchBaseOne e w m = true) :
    m < 2048 ∧ (e ^^^ bchWord m) < 2 ^ 32 ∧ popcount32 (e ^^^ bchWord m) = w := by
  unfold checkBchBaseOne at h
  dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem checkBchBaseIdxs_sound (e w : Nat) :
    ∀ L, checkBchBaseIdxs e w L = true →
      L.Pairwise (· < ·) ∧
      (∀ m ∈ L, m < 2048 ∧ (e ^^^ bchWord m) < 2 ^ 32 ∧ popcount32 (e ^^^ bchWord m) = w) := by
  intro L
  induction L with
  | nil => intro _; exact ⟨List.Pairwise.nil, by intro _ h; cases h⟩
  | cons a rest ih =>
    cases rest with
    | nil =>
      intro h
      unfold checkBchBaseIdxs at h
      have ha := checkBchBaseOne_sound e w a h
      refine ⟨List.pairwise_singleton .., ?_⟩
      intro m hm
      rcases List.mem_cons.mp hm with rfl | hnil
      · exact ha
      · cases hnil
    | cons c cs =>
      intro h
      unfold checkBchBaseIdxs at h
      split at h
      · next ha1 =>
        split at h
        · next hac =>
          have ha := checkBchBaseOne_sound e w a ha1
          rcases ih h with ⟨hpw, hmem⟩
          have hcpw : ∀ u ∈ cs, c < u := (List.pairwise_cons.mp hpw).1
          have hall : ∀ b ∈ c :: cs, a < b := by
            intro b hb
            rcases List.mem_cons.mp hb with rfl | hcs
            · exact hac
            · exact Nat.lt_trans hac (hcpw b hcs)
          refine ⟨List.pairwise_cons.mpr ⟨hall, hpw⟩, ?_⟩
          intro m hm
          rcases List.mem_cons.mp hm with rfl | hrest
          · exact ha
          · exact hmem m hrest
        · cases h
      · cases h

theorem bch_base_code_sound (w e : Nat) (idxs baseWords : List Nat)
    (hBaseEq : idxs.map (fun m => e ^^^ bchWord m) = baseWords)
    (hBaseOk : checkBchBaseIdxs e w idxs = true) :
    IsConstantWeightCode 32 12 w baseWords := by
  rcases checkBchBaseIdxs_sound e w idxs hBaseOk with ⟨hlt, hmem⟩
  rw [← hBaseEq]
  constructor
  · intro z hz
    rcases List.mem_map.mp hz with ⟨m, hm, rfl⟩
    rcases hmem m hm with ⟨_, hlt32, hpop⟩
    exact ⟨hlt32, by rw [← popcount32_eq_weightN32]; exact hpop⟩
  · rw [List.pairwise_map]
    have himp : idxs.Pairwise (fun m1 m2 => m1 < m2 ∧ m1 < 2048 ∧ m2 < 2048) := by
      clear hBaseEq hBaseOk
      induction idxs with
      | nil => exact List.Pairwise.nil
      | cons a t ih =>
        have hpw := List.pairwise_cons.mp hlt
        have ha := (hmem a (List.mem_cons_self ..)).1
        refine List.pairwise_cons.mpr ⟨?_, ih hpw.2 (fun u hu => hmem u (List.mem_cons_of_mem a hu))⟩
        intro b hb
        exact ⟨hpw.1 b hb, ha, (hmem b (List.mem_cons_of_mem a hb)).1⟩
    refine himp.imp ?_
    intro m1 m2 ⟨h12, hm1, hm2⟩
    have hxor_ne : m1 ^^^ m2 ≠ 0 := by
      intro h0
      have heq : m1 = m2 := by
        have := congrArg (· ^^^ m2) h0
        rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] at this
        exact this
      omega
    have hxor_lt : m1 ^^^ m2 < 2048 := by
      have h2048 : 2048 = 2 ^ 11 := rfl
      rw [h2048] at hm1 hm2 ⊢
      exact Nat.xor_lt_two_pow hm1 hm2
    have hdist : 12 ≤ hammingDistN 32 (e ^^^ bchWord m1) (e ^^^ bchWord m2) := by
      rw [xor_coset_isometry]
      unfold hammingDistN
      rw [bchWord_xor]
      exact bch32_min_weight (m1 ^^^ m2) (by omega) hxor_lt
    have hne : (e ^^^ bchWord m1) ≠ (e ^^^ bchWord m2) := by
      intro heq
      rw [heq, hammingDistN_self] at hdist
      omega
    exact ⟨hne, hdist⟩

theorem bch_extension_sound (w e : Nat) (idxs baseWords ext : List Nat)
    (hBaseEq : idxs.map (fun m => e ^^^ bchWord m) = baseWords)
    (hBaseOk : checkBchBaseIdxs e w idxs = true)
    (hExtOk : IsConstantWeightCode 32 12 w ext)
    (hCross : checkCross 12 baseWords ext = true) :
    IsConstantWeightCode 32 12 w (baseWords ++ ext) := by
  have hBase := bch_base_code_sound w e idxs baseWords hBaseEq hBaseOk
  have hCrossRel := checkCross_sound 32 12 (by decide) (by decide) baseWords
    (fun b hb => (hBase.1 b hb).1) ext (fun u hu => (hExtOk.1 u hu).1) hCross
  refine code_append_sound 32 12 w baseWords ext hBase hExtOk ?_
  intro b hb u hu
  have hrel := hCrossRel u hu b hb
  exact ⟨Ne.symm hrel.1, by rw [hammingDistN_comm]; exact hrel.2⟩


-- ============================================================
-- Record: A(32, 12, 15) >= 638 (beats 633, Brouwer=630)
-- ============================================================

def idxs_A_32_12_15 : List Nat :=
[
  0, 2, 4, 6, 9, 11, 13, 15, 19, 26, 30, 33, 35, 37, 39, 40,
  42, 44, 46, 54, 59, 63, 66, 68, 73, 79, 81, 83, 92, 94, 97, 101,
  106, 110, 121, 125, 127, 129, 131, 133, 135, 136, 138, 140, 142, 144, 148, 153,
  157, 160, 162, 164, 166, 169, 171, 173, 175, 183, 186, 190, 193, 195, 197, 200,
  202, 204, 206, 210, 214, 219, 223, 228, 230, 237, 239, 243, 245, 250, 252, 261,
  263, 268, 270, 274, 276, 283, 285, 297, 299, 301, 303, 305, 309, 314, 318, 323,
  327, 332, 345, 347, 349, 351, 354, 358, 363, 369, 371, 373, 375, 376, 378, 380,
  382, 384, 388, 390, 393, 395, 397, 399, 403, 407, 410, 414, 421, 423, 424, 426,
  432, 438, 443, 448, 450, 452, 454, 457, 459, 461, 463, 465, 469, 476, 488, 492,
  494, 498, 502, 505, 509, 513, 519, 522, 524, 528, 530, 541, 543, 544, 546, 553,
  555, 561, 567, 568, 574, 577, 581, 588, 592, 594, 596, 598, 601, 603, 605, 607,
  608, 610, 621, 623, 625, 631, 634, 636, 649, 651, 653, 655, 663, 664, 668, 675,
  679, 682, 686, 688, 690, 692, 694, 697, 699, 703, 706, 710, 713, 717, 721, 723,
  725, 741, 743, 748, 750, 754, 756, 763, 765, 770, 774, 779, 783, 787, 789, 791,
  792, 794, 796, 798, 805, 807, 812, 814, 818, 820, 827, 829, 832, 838, 843, 845,
  853, 855, 856, 858, 869, 872, 874, 882, 884, 889, 895, 897, 899, 901, 903, 904,
  906, 908, 910, 914, 918, 923, 927, 930, 932, 939, 941, 945, 947, 952, 954, 961,
  965, 968, 972, 976, 978, 980, 982, 989, 991, 992, 994, 996, 998, 1001, 1005, 1007,
  1009, 1013, 1016, 1020, 1027, 1031, 1032, 1049, 1051, 1053, 1055, 1056, 1060, 1067, 1071, 1073,
  1075, 1077, 1079, 1089, 1091, 1096, 1098, 1104, 1110, 1113, 1119, 1120, 1122, 1124, 1126, 1129,
  1131, 1133, 1137, 1141, 1148, 1156, 1163, 1167, 1176, 1178, 1180, 1182, 1187, 1192, 1196, 1209,
  1211, 1213, 1215, 1216, 1220, 1227, 1231, 1233, 1235, 1237, 1239, 1249, 1255, 1258, 1260, 1268,
  1270, 1273, 1275, 1282, 1284, 1289, 1295, 1297, 1299, 1308, 1310, 1313, 1317, 1320, 1324, 1328,
  1330, 1332, 1334, 1337, 1341, 1343, 1344, 1346, 1348, 1350, 1353, 1355, 1357, 1359, 1363, 1367,
  1370, 1374, 1384, 1386, 1388, 1390, 1394, 1398, 1401, 1405, 1409, 1413, 1418, 1422, 1424, 1426,
  1428, 1430, 1440, 1446, 1449, 1455, 1457, 1459, 1464, 1466, 1475, 1479, 1480, 1488, 1490, 1492,
  1494, 1506, 1515, 1519, 1521, 1523, 1525, 1527, 1530, 1532, 1534, 1540, 1542, 1549, 1551, 1553,
  1559, 1560, 1569, 1575, 1578, 1580, 1588, 1590, 1593, 1595, 1600, 1602, 1606, 1619, 1623, 1624,
  1628, 1635, 1637, 1642, 1644, 1648, 1650, 1657, 1659, 1667, 1671, 1674, 1678, 1680, 1682, 1684,
  1689, 1691, 1693, 1695, 1696, 1698, 1700, 1702, 1717, 1722, 1726, 1729, 1731, 1733, 1735, 1736,
  1738, 1740, 1742, 1744, 1748, 1753, 1757, 1762, 1764, 1769, 1777, 1779, 1788, 1790, 1800, 1804,
  1806, 1810, 1814, 1817, 1821, 1824, 1830, 1835, 1837, 1845, 1847, 1850, 1857, 1859, 1864, 1866,
  1872, 1878, 1881, 1887, 1888, 1894, 1897, 1903, 1909, 1911, 1916, 1918, 1920, 1931, 1935, 1939,
  1941, 1943, 1953, 1955, 1964, 1966, 1968, 1974, 1979, 1981, 1984, 1986, 1988, 1990, 2003, 2007,
  2012, 2019, 2023, 2024, 2028, 2032, 2034, 2036, 2038
]

def baseWords_A_32_12_15 : List Nat :=
[
  0x7036cf90, 0x5cce12d2, 0x29c77514, 0x053fa856, 0x55a9d438, 0x7951097a, 0x0c586ebc, 0x20a0b3fe,
  0xad749660, 0x88eb8dc8, 0xd11a374c, 0x1dc071f8, 0x3138acba, 0x4431cb7c, 0x68c9163e, 0x385f6a50,
  0x14a7b712, 0x61aed0d4, 0x4d560d96, 0x9973928c, 0xe51d33a0, 0xbcec8924, 0x45f0f066, 0x30f997a0,
  0x4c97368c, 0x399e514a, 0x98b2a996, 0xb44a74d4, 0xe4dc08ba, 0xc824d5f8, 0x04fe934c, 0x5d0f29c8,
  0x0d9955a6, 0x5468ef22, 0xd0db0c56, 0x892ab6d2, 0xa5d26b90, 0xb0ccee88, 0x9c3433ca, 0xe93d540c,
  0xc5c5894e, 0x9553f520, 0xb9ab2862, 0xcca24fa4, 0xe05a92e6, 0x41766a3a, 0x1887d0be, 0x64e97192,
  0x3d18cb16, 0xdd3a50e0, 0xf1c28da2, 0x84cbea64, 0xa8333726, 0xf8a54b48, 0xd45d960a, 0xa154f1cc,
  0x8dac2c8e, 0x5989b394, 0x25e712b8, 0x7c16a83c, 0xa9f20c3c, 0x850ad17e, 0xf003b6b8, 0x8c6d1794,
  0xa095cad6, 0xd59cad10, 0xf9647052, 0x74b055cc, 0x2d41ef48, 0x512f4e64, 0x08def4e0, 0x9df508d0,
  0xb10dd592, 0xb86a1378, 0x9492ce3a, 0x1946eba4, 0x6c4f8c62, 0x3cd9f00c, 0x49d097ca, 0x48aeba26,
  0x64566764, 0x6d31a18e, 0x41c97ccc, 0xcc1d5952, 0xb9143e94, 0xe98242fa, 0x9c8b253c, 0x5936a562,
  0x75ce7820, 0x00c71fe6, 0x2c3fc2a4, 0x8d133a78, 0xd4e280fc, 0x8474fc92, 0xdd854616, 0x24993f54,
  0x7d6885d0, 0x740f433a, 0xdc447d0c, 0xf0bca04e, 0x85b5c788, 0xa94d1aca, 0x496f813c, 0x109e3bb8,
  0x6cf09a94, 0x942dd8cc, 0xb8d5058e, 0xcddc6248, 0xe124bf0a, 0xb1b2c364, 0x9d4a1e26, 0xe84379e0,
  0xc4bba4a2, 0xd1a521ba, 0x88549b3e, 0xa4ac467c, 0xf43a3a12, 0xd8c2e750, 0xadcb8096, 0x81335dd4,
  0x0ce7784a, 0x5516c2ce, 0x297863e2, 0x7089d966, 0xe5a22556, 0xc95af814, 0x99cc847a, 0xb5345938,
  0x4de91b60, 0x38e07ca6, 0x448edd8a, 0xc89bc30e, 0xe4631e4c, 0x916a798a, 0xbd92a4c8, 0xed04d8a6,
  0xc1fc05e4, 0xb4f56222, 0x980dbf60, 0x392147bc, 0x60d0fd38, 0x454fe690, 0x80f266ce, 0xd903dc4a,
  0xf5fb0108, 0x782f2496, 0x21de9e12, 0x7148e27c, 0x28b958f8, 0xd4376458, 0xa13e039e, 0xdd50a2b2,
  0xa859c574, 0x258de0ea, 0x09753da8, 0x59e341c6, 0x751b9c84, 0xb9c1da30, 0x95390772, 0x9c5ec198,
  0xb0a61cda, 0x487b5e82, 0x3d723944, 0x6de4452a, 0x18ed22ec, 0xcd0986ec, 0x94f83c68, 0xb16727c0,
  0x3cb3025e, 0x104bdf1c, 0x6542b8da, 0x49ba6598, 0x192c19f6, 0x35d4c4b4, 0x40dda372, 0x6c257e30,
  0xa0ff3884, 0x8c07e5c6, 0xdc9199a8, 0xf06944ea, 0x5145bc36, 0x244cdbf0, 0x58227adc, 0x2d2b1d1a,
  0x31525ee8, 0x1daa83aa, 0x68a3e46c, 0x445b392e, 0x907ea634, 0xc0e8da5a, 0x991960de, 0x55c3266a,
  0x0c329cee, 0x705c3dc2, 0x29ad8746, 0x88817f9a, 0xa479a2d8, 0xd170c51e, 0xfd88185c, 0xad1e6432,
  0x81e6b970, 0xd81703f4, 0x210b7ab6, 0x78fac032, 0x286cbc5c, 0x719d06d8, 0xfc492346, 0xd0b1fe04,
  0xa5b899c2, 0x39f4a318, 0x150c7e5a, 0x1c6bb8b0, 0x309365f2, 0xbd47406c, 0xc84e27aa, 0x98d85bc4,
  0xedd13c02, 0x99a67628, 0xc057ccac, 0xbc396d80, 0xe5c8d704, 0x681cf29a, 0x1d15955c, 0x31ed481e,
  0x617b3470, 0x4d83e932, 0x388a8ef4, 0x147253b6, 0x8159af86, 0xada172c4, 0xa4c6b42e, 0x883e696c,
  0x05ea4cf2, 0x70e32b34, 0x2075575a, 0x557c309c, 0xac6049de, 0xd9692e18, 0xa5078f34, 0xd00ee8f2,
  0x042b77e8, 0x28d3aaaa, 0x7845d6c4, 0x54bd0b86, 0x98674d32, 0xe409ec1e, 0xc8f1315c, 0x1cd4ae46,
  0x69ddc980, 0x15b368ac, 0x60ba0f6a, 0x75a48a72, 0x595c5730, 0x2c5530f6, 0x00adedb4, 0x503b91da,
  0x7cc34c98, 0x09ca2b5e, 0x2532f61c, 0xa8e6d382, 0xf1176906, 0x8d79c82a, 0xd48872ae, 0x34aae958,
  0x41a38e9e, 0x1135f2f0, 0x643c9536, 0xe9e8b0a8, 0xc5106dea, 0xcc77ab00, 0xe08f7642, 0x6c9a68c6,
  0x356bd242, 0x4905736e, 0x10f4c9ea, 0x9d20ec74, 0xb1d83136, 0xc4d156f0, 0xe8298bb2, 0xe14e4d58,
  0xcdb6901a, 0x016cd6ae, 0x2d940bec, 0x589d6c2a, 0x7465b168, 0x24f3cd06, 0x7d027782, 0x51faaac0,
  0xf0d6521c, 0xa927e898, 0xd54949b4, 0x8cb8f330, 0x354d838d, 0x6cbc3909, 0x3c2a4567, 0xcd90c1d5,
  0xe1681c97, 0x94617b51, 0xb899a613, 0x7443e0a7, 0x2db25a23, 0x7d24264d, 0x24d59cc9, 0x85f96415,
  0xa901b957, 0xdc08de91, 0xf0f003d3, 0x008bbc7b, 0x2c736139, 0x2514a7d3, 0x09ec7a91, 0xf13138c9,
  0x84385f0f, 0xd4ae2361, 0xa1a744a7, 0x6d7d0213, 0x4185df51, 0x348cb897, 0x187465d5, 0x48e219bb,
  0x641ac4f9, 0x1113a33f, 0x9cc786a1, 0xc5363c25, 0xe0a9278d, 0x80bec553, 0xd028b93d, 0x89d903b9,
  0x0d6ae0cd, 0x21923d8f, 0x549b5a49, 0x7863870b, 0x98411cfd, 0x9126da17, 0xc8d76093, 0x609c5ea5,
  0x4c6483e7, 0x396de421, 0x15953963, 0xc0719d63, 0x998027e7, 0xc9165b89, 0x90e7e10d, 0x31cb19d1,
  0x1d33c493, 0x683aa355, 0x44c27e17, 0xad87230b, 0xd88e44cd, 0xa4e0e5e1, 0xd1e98227, 0x05cc1d3d,
  0x2934c07f, 0x79a2bc11, 0x555a6153, 0x54244cbf, 0x212d2b79, 0x5d438a55, 0x284aed93, 0x8966154f,
  0xa59ec80d, 0xf508b463, 0xd9f06921, 0x152a2f95, 0x4cdb9511, 0x30b5343d, 0x69448eb9, 0xe490ab27,
  0xc8687665, 0xbd6111a3, 0x9199cce1, 0xc10fb08f, 0x98fe0a0b, 0xb406d749, 0x61e27349, 0x4d1aae0b,
  0x3813c9cd, 0x14eb148f, 0x447d68e1, 0x6885b5a3, 0x1d8cd265, 0x31740f27, 0xbca02ab9, 0xe551903d,
  0x993f3111, 0xc0ce8b95, 0x298bd689, 0x05730bcb, 0x707a6c0d, 0x5c82b14f, 0xd15694d1, 0x88a72e55,
  0xd831523b, 0x81c0e8bf, 0xb826b0e5, 0xe1d70a61, 0xb141760f, 0xe8b0cc8b, 0x499c3457, 0x6564e915,
  0x106d8ed3, 0x3c955391, 0xd5d00e8d, 0xa0d9694b, 0xf04f1525, 0x854672e3, 0x246a8a3f, 0x0892577d,
  0x01f59197, 0x2d0d4cd5, 0x8de08f13, 0xd4113597, 0x848749f9, 0x50a2d6e3, 0x7c5a0ba1, 0x09536c67,
  0x25abb125, 0xe016317b, 0xc5892ad3, 0x9c789057, 0x3d54688b, 0x11acb5c9, 0x64a5d20f, 0x485d0f4d,
  0x3433ae61, 0x413ac9a7, 0x6dc214e5, 0xe4454f83, 0xc8bd92c1, 0xc1da542b, 0xed228969, 0x4c0e71b5,
  0x39071673, 0x69916a1d, 0xd0424b6f, 0xa54b2ca9, 0xd9258d85, 0xac2cea43, 0x78097559, 0x54f1a81b,
  0x0467d475, 0x289f0937, 0xa48a17b3, 0x8872caf1, 0xd1837075, 0x79c84e43, 0x2039f4c7, 0x70af88a9,
  0x295e322d, 0xe5847499, 0x908d135f, 0xc01b6f31, 0xb51208f7, 0x38c62d69, 0x143ef02b, 0x1d5936c1,
  0x31a1eb83, 0x51b6095d, 0x0847b3d9, 0x742912f5, 0x2dd8a871, 0x8cf450ad, 0xa00c8def, 0xd505ea29,
  0xa96b4b05, 0x85939647, 0xf09af181, 0xdc622cc3, 0x10b86a77, 0x3c40b735, 0x4949d0f3, 0x65b10db1,
  0xb8f35441, 0xe865282f, 0xb19492ab, 0x647036ab, 0x4888ebe9, 0x3d818c2f, 0x1179516d, 0x41ef2d03,
  0x6d17f041, 0x181e9787, 0x34e64ac5, 0x95cab219, 0xcc3b089d, 0xb055a9b1, 0xe9a41335, 0x257e5581,
  0x50773247, 0x2c19936b, 0xf83c0c71, 0xd4c4d133, 0x8452ad5d, 0xa8aa701f, 0xf942219d, 0xa0b39b19,
  0x8c4b465b, 0x019f63c5, 0x586ed941, 0x08f8a52f, 0x51091fab, 0xb12b845d, 0xc422e39b, 0xb84c42b7,
  0xcd452571, 0x1960ba6b, 0x35986729, 0x49f6c605, 0xc5e3d881, 0xe91b05c3, 0xe07cc329, 0xcc841e6b,
  0x34595c33, 0x41503bf5, 0x11c6479b, 0x64cf205d, 0xa81566e9, 0xdd1c012f, 0x8d8a7d41, 0xf8831a87,
  0x005e58df, 0x2ca6859d, 0x25c14377, 0x09399e35, 0x1c271b2d, 0x1540ddc7, 0x4cb16743, 0xc16542dd,
  0xb46c251b, 0x9894f859, 0x71d1a545, 0x5d297807, 0x0dbf0469, 0x2147d92b, 0x806b21f7, 0xf5624631,
  0x890ce71d, 0xfc0580db, 0x0519f999, 0x29e124db, 0x5ce8431d, 0x70109e5f, 0xd85ba069, 0x81aa1aed,
  0x88cddc07, 0x44179ab3, 0x1de62037, 0x4d705c59, 0x1481e6dd, 0x9955c343, 0xb5ad1e01, 0xc0a479c7,
  0xec5ca485
]

theorem baseWords_eq_A_32_12_15 :
    idxs_A_32_12_15.map (fun m => 0x7036cf90 ^^^ bchWord m) = baseWords_A_32_12_15 := rfl

theorem checkBase_A_32_12_15 :
    checkBchBaseIdxs 0x7036cf90 15 idxs_A_32_12_15 = true := rfl

def ext_A_32_12_15_c0 : List Nat :=
[
  0x06d4647b, 0x072d34b3, 0x0a597317, 0x0e35ec0d, 0x0f3612d5, 0x12ea7531, 0x135ca0e7, 0x1361a9dc,
  0x13db4b22, 0x16d0faa1, 0x17b6dc40, 0x1b9d188d, 0x1bd3b052, 0x1bf80696, 0x1e0c07f9, 0x2643279e,
  0x26be2607, 0x27ca854b, 0x27e52c64, 0x2ecd4a29, 0x2ef901c5, 0x32255de1, 0x32c3926d, 0x37809f98
]

theorem ext_A_32_12_15_v0 : checkValidList 32 15 ext_A_32_12_15_c0 = true := rfl
theorem ext_A_32_12_15_p0 : checkPairs 12 ext_A_32_12_15_c0 = true := rfl
theorem ext_A_32_12_15_ok0 : IsConstantWeightCode 32 12 15 ext_A_32_12_15_c0 :=
  direct_chunk_sound 32 12 15 (by decide) (by decide) ext_A_32_12_15_c0 ext_A_32_12_15_v0 ext_A_32_12_15_p0

def ext_A_32_12_15_c1 : List Nat :=
[
  0x3b2ad82c, 0x3e14562e, 0x4323457b, 0x4333b781, 0x460a9f65, 0x468981bf, 0x46d3e1c8, 0x4fbc4834,
  0x5284eb1e, 0x53e5170c, 0x5e7700aa, 0x5f112f24, 0x5fa1a0e1, 0x62579954, 0x631d8a2e, 0x636631a6,
  0x63b5e412, 0x662e09d3, 0x66a9cec0, 0x6786c3a1, 0x6a6e424e, 0x6b0864af, 0x6f401b0f, 0x76073c0b
]

theorem ext_A_32_12_15_v1 : checkValidList 32 15 ext_A_32_12_15_c1 = true := rfl
theorem ext_A_32_12_15_p1 : checkPairs 12 ext_A_32_12_15_c1 = true := rfl
theorem ext_A_32_12_15_ok1 : IsConstantWeightCode 32 12 15 ext_A_32_12_15_c1 :=
  direct_chunk_sound 32 12 15 (by decide) (by decide) ext_A_32_12_15_c1 ext_A_32_12_15_v1 ext_A_32_12_15_p1

def ext_A_32_12_15_c2 : List Nat :=
[
  0x7a20d197, 0x7e9834b0, 0x83b12e2b, 0x86857725, 0x86c43adc, 0x8b5e8d21, 0x8b83bca4, 0x92bd9832,
  0x9626ada8, 0x9b1215ba, 0x9e1b8ac2, 0x9ea11d46, 0xa2e1d49c, 0xa3bc7061, 0xa770c287, 0xa799521a,
  0xaa8e1f0c, 0xab4057d1, 0xae12f90a, 0xb282ec47, 0xb6550655, 0xb6d611e0, 0xba18a3ac, 0xbe266314
]

theorem ext_A_32_12_15_v2 : checkValidList 32 15 ext_A_32_12_15_c2 = true := rfl
theorem ext_A_32_12_15_p2 : checkPairs 12 ext_A_32_12_15_c2 = true := rfl
theorem ext_A_32_12_15_ok2 : IsConstantWeightCode 32 12 15 ext_A_32_12_15_c2 :=
  direct_chunk_sound 32 12 15 (by decide) (by decide) ext_A_32_12_15_c2 ext_A_32_12_15_v2 ext_A_32_12_15_p2

def ext_A_32_12_15_c3 : List Nat :=
[
  0xc2981dd9, 0xc3545e46, 0xcaaa8639, 0xcf2cb144, 0xd7a84583, 0xda463a31, 0xde6bc404, 0xea04a676,
  0xeae42d90, 0xee0a32c9, 0xf32ca291, 0xfa95c025, 0xfb600ae4
]

theorem ext_A_32_12_15_v3 : checkValidList 32 15 ext_A_32_12_15_c3 = true := rfl
theorem ext_A_32_12_15_p3 : checkPairs 12 ext_A_32_12_15_c3 = true := rfl
theorem ext_A_32_12_15_ok3 : IsConstantWeightCode 32 12 15 ext_A_32_12_15_c3 :=
  direct_chunk_sound 32 12 15 (by decide) (by decide) ext_A_32_12_15_c3 ext_A_32_12_15_v3 ext_A_32_12_15_p3

theorem ext_A_32_12_15_x_0_1 : checkCross 12 ext_A_32_12_15_c1 ext_A_32_12_15_c0 = true := rfl
theorem ext_A_32_12_15_x_0_2 : checkCross 12 ext_A_32_12_15_c2 ext_A_32_12_15_c0 = true := rfl
theorem ext_A_32_12_15_x_0_3 : checkCross 12 ext_A_32_12_15_c3 ext_A_32_12_15_c0 = true := rfl
theorem ext_A_32_12_15_x_1_2 : checkCross 12 ext_A_32_12_15_c2 ext_A_32_12_15_c1 = true := rfl
theorem ext_A_32_12_15_x_1_3 : checkCross 12 ext_A_32_12_15_c3 ext_A_32_12_15_c1 = true := rfl
theorem ext_A_32_12_15_x_2_3 : checkCross 12 ext_A_32_12_15_c3 ext_A_32_12_15_c2 = true := rfl

def ext_A_32_12_15_s3 : List Nat := ext_A_32_12_15_c3
theorem ext_A_32_12_15_sok3 : IsConstantWeightCode 32 12 15 ext_A_32_12_15_s3 := ext_A_32_12_15_ok3
def ext_A_32_12_15_s2 : List Nat := ext_A_32_12_15_c2 ++ ext_A_32_12_15_s3
theorem ext_A_32_12_15_xs_2 : ∀ x ∈ ext_A_32_12_15_c2, ∀ y ∈ ext_A_32_12_15_s3, x ≠ y ∧ 12 ≤ hammingDistN 32 x y := by
  intro x hx y hy
  exact checkCross_sound 32 12 (by decide) (by decide) ext_A_32_12_15_c3 (fun u hu => (ext_A_32_12_15_ok3.1 u hu).1) ext_A_32_12_15_c2 (fun u hu => (ext_A_32_12_15_ok2.1 u hu).1) ext_A_32_12_15_x_2_3 x hx y hy
theorem ext_A_32_12_15_sok2 : IsConstantWeightCode 32 12 15 ext_A_32_12_15_s2 :=
  code_append_sound 32 12 15 ext_A_32_12_15_c2 ext_A_32_12_15_s3 ext_A_32_12_15_ok2 ext_A_32_12_15_sok3 ext_A_32_12_15_xs_2

def ext_A_32_12_15_s1 : List Nat := ext_A_32_12_15_c1 ++ ext_A_32_12_15_s2
theorem ext_A_32_12_15_xs_1 : ∀ x ∈ ext_A_32_12_15_c1, ∀ y ∈ ext_A_32_12_15_s2, x ≠ y ∧ 12 ≤ hammingDistN 32 x y := by
  intro x hx y hy
  rcases List.mem_append.mp hy with h2 | hrest2
  · exact checkCross_sound 32 12 (by decide) (by decide) ext_A_32_12_15_c2 (fun u hu => (ext_A_32_12_15_ok2.1 u hu).1) ext_A_32_12_15_c1 (fun u hu => (ext_A_32_12_15_ok1.1 u hu).1) ext_A_32_12_15_x_1_2 x hx y h2
  exact checkCross_sound 32 12 (by decide) (by decide) ext_A_32_12_15_c3 (fun u hu => (ext_A_32_12_15_ok3.1 u hu).1) ext_A_32_12_15_c1 (fun u hu => (ext_A_32_12_15_ok1.1 u hu).1) ext_A_32_12_15_x_1_3 x hx y hrest2
theorem ext_A_32_12_15_sok1 : IsConstantWeightCode 32 12 15 ext_A_32_12_15_s1 :=
  code_append_sound 32 12 15 ext_A_32_12_15_c1 ext_A_32_12_15_s2 ext_A_32_12_15_ok1 ext_A_32_12_15_sok2 ext_A_32_12_15_xs_1

def ext_A_32_12_15_s0 : List Nat := ext_A_32_12_15_c0 ++ ext_A_32_12_15_s1
theorem ext_A_32_12_15_xs_0 : ∀ x ∈ ext_A_32_12_15_c0, ∀ y ∈ ext_A_32_12_15_s1, x ≠ y ∧ 12 ≤ hammingDistN 32 x y := by
  intro x hx y hy
  rcases List.mem_append.mp hy with h1 | hrest1
  · exact checkCross_sound 32 12 (by decide) (by decide) ext_A_32_12_15_c1 (fun u hu => (ext_A_32_12_15_ok1.1 u hu).1) ext_A_32_12_15_c0 (fun u hu => (ext_A_32_12_15_ok0.1 u hu).1) ext_A_32_12_15_x_0_1 x hx y h1
  rcases List.mem_append.mp hrest1 with h2 | hrest2
  · exact checkCross_sound 32 12 (by decide) (by decide) ext_A_32_12_15_c2 (fun u hu => (ext_A_32_12_15_ok2.1 u hu).1) ext_A_32_12_15_c0 (fun u hu => (ext_A_32_12_15_ok0.1 u hu).1) ext_A_32_12_15_x_0_2 x hx y h2
  exact checkCross_sound 32 12 (by decide) (by decide) ext_A_32_12_15_c3 (fun u hu => (ext_A_32_12_15_ok3.1 u hu).1) ext_A_32_12_15_c0 (fun u hu => (ext_A_32_12_15_ok0.1 u hu).1) ext_A_32_12_15_x_0_3 x hx y hrest2
theorem ext_A_32_12_15_sok0 : IsConstantWeightCode 32 12 15 ext_A_32_12_15_s0 :=
  code_append_sound 32 12 15 ext_A_32_12_15_c0 ext_A_32_12_15_s1 ext_A_32_12_15_ok0 ext_A_32_12_15_sok1 ext_A_32_12_15_xs_0

set_option maxHeartbeats 800000 in
theorem checkCross_A_32_12_15_c0 :
    checkCross 12 baseWords_A_32_12_15 ext_A_32_12_15_c0 = true := rfl

set_option maxHeartbeats 800000 in
theorem checkCross_A_32_12_15_c1 :
    checkCross 12 baseWords_A_32_12_15 ext_A_32_12_15_c1 = true := rfl

set_option maxHeartbeats 800000 in
theorem checkCross_A_32_12_15_c2 :
    checkCross 12 baseWords_A_32_12_15 ext_A_32_12_15_c2 = true := rfl

set_option maxHeartbeats 800000 in
theorem checkCross_A_32_12_15_c3 :
    checkCross 12 baseWords_A_32_12_15 ext_A_32_12_15_c3 = true := rfl

theorem checkCross_A_32_12_15_s3 :
    checkCross 12 baseWords_A_32_12_15 ext_A_32_12_15_s3 = true := checkCross_A_32_12_15_c3

theorem checkCross_A_32_12_15_s2 :
    checkCross 12 baseWords_A_32_12_15 ext_A_32_12_15_s2 = true :=
  checkCross_append_left 12 baseWords_A_32_12_15 ext_A_32_12_15_c2 ext_A_32_12_15_s3 checkCross_A_32_12_15_c2 checkCross_A_32_12_15_s3

theorem checkCross_A_32_12_15_s1 :
    checkCross 12 baseWords_A_32_12_15 ext_A_32_12_15_s1 = true :=
  checkCross_append_left 12 baseWords_A_32_12_15 ext_A_32_12_15_c1 ext_A_32_12_15_s2 checkCross_A_32_12_15_c1 checkCross_A_32_12_15_s2

theorem checkCross_A_32_12_15_s0 :
    checkCross 12 baseWords_A_32_12_15 ext_A_32_12_15_s0 = true :=
  checkCross_append_left 12 baseWords_A_32_12_15 ext_A_32_12_15_c0 ext_A_32_12_15_s1 checkCross_A_32_12_15_c0 checkCross_A_32_12_15_s1

def code_A_32_12_15 : List Nat := baseWords_A_32_12_15 ++ ext_A_32_12_15_s0

theorem world_record_A_32_12_15 :
    ∃ C : List Nat, IsConstantWeightCode 32 12 15 C ∧ C.length = 638 ∧ 638 > 633 := by
  refine ⟨code_A_32_12_15, ?_, ?_, by decide⟩
  · exact bch_extension_sound 15 0x7036cf90 idxs_A_32_12_15 baseWords_A_32_12_15 ext_A_32_12_15_s0
      baseWords_eq_A_32_12_15 checkBase_A_32_12_15 ext_A_32_12_15_sok0 checkCross_A_32_12_15_s0
  · rfl


-- ============================================================
-- Record: A(32, 12, 13) >= 439 (beats 435, Brouwer=435)
-- ============================================================

def idxs_A_32_12_13 : List Nat :=
[
  0, 1, 7, 12, 17, 23, 26, 27, 29, 36, 37, 41, 51, 74, 76, 80,
  86, 87, 90, 92, 93, 99, 100, 111, 114, 115, 116, 120, 121, 126, 128, 129,
  135, 140, 144, 145, 151, 154, 155, 162, 164, 165, 169, 178, 180, 184, 190, 191,
  193, 202, 204, 205, 209, 219, 229, 232, 233, 238, 245, 255, 263, 266, 267, 279,
  285, 291, 297, 307, 312, 318, 326, 332, 342, 346, 347, 349, 354, 356, 357, 361,
  372, 373, 376, 382, 383, 384, 394, 406, 407, 418, 419, 421, 430, 434, 437, 440,
  441, 448, 454, 455, 459, 470, 471, 474, 476, 477, 485, 488, 489, 495, 500, 504,
  505, 511, 512, 523, 524, 528, 538, 548, 552, 553, 559, 562, 563, 565, 568, 575,
  577, 583, 586, 593, 598, 599, 603, 604, 605, 610, 612, 623, 629, 639, 640, 650,
  657, 662, 663, 666, 674, 675, 677, 680, 681, 692, 697, 703, 705, 710, 711, 715,
  716, 717, 727, 730, 738, 739, 740, 744, 750, 754, 756, 767, 769, 785, 794, 796,
  797, 802, 803, 814, 818, 819, 821, 824, 825, 831, 839, 843, 844, 848, 849, 854,
  859, 860, 866, 869, 872, 878, 879, 883, 888, 894, 895, 896, 897, 903, 906, 907,
  909, 912, 913, 924, 930, 932, 933, 947, 953, 960, 971, 972, 973, 976, 986, 996,
  1010, 1011, 1013, 1022, 1042, 1044, 1045, 1049, 1062, 1078, 1082, 1083, 1092, 1102, 1108, 1112,
  1113, 1119, 1130, 1137, 1143, 1146, 1155, 1161, 1173, 1177, 1190, 1196, 1200, 1207, 1218, 1224,
  1225, 1231, 1236, 1240, 1241, 1258, 1265, 1270, 1274, 1282, 1288, 1299, 1300, 1301, 1312, 1319,
  1324, 1334, 1340, 1347, 1352, 1362, 1365, 1368, 1374, 1375, 1377, 1387, 1389, 1398, 1402, 1403,
  1405, 1413, 1417, 1429, 1439, 1441, 1451, 1456, 1462, 1463, 1476, 1486, 1491, 1502, 1505, 1514,
  1517, 1531, 1551, 1554, 1556, 1567, 1569, 1596, 1597, 1602, 1603, 1609, 1614, 1624, 1625, 1630,
  1642, 1648, 1660, 1661, 1666, 1667, 1668, 1679, 1682, 1684, 1694, 1697, 1706, 1708, 1709, 1713,
  1730, 1731, 1743, 1749, 1759, 1760, 1771, 1772, 1777, 1787, 1788, 1789, 1795, 1797, 1806, 1812,
  1822, 1824, 1830, 1831, 1837, 1841, 1850, 1853, 1864, 1874, 1881, 1886, 1887, 1900, 1904, 1905,
  1911, 1914, 1915, 1922, 1924, 1925, 1939, 1958, 1964, 1974, 1979, 1981, 1989, 1999, 2002, 2003,
  2017, 2026, 2028, 2029, 2043
]

def baseWords_A_32_12_13 : List Nat :=
[
  0xb0b00be8, 0x26cc6548, 0x53c5028e, 0x5aa2c464, 0x410a8f5a, 0x3403e89c, 0x486d49b0, 0xde112710,
  0xab1840d6, 0x12cb61a4, 0x84b70f04, 0x6ea5c088, 0x967882d0, 0x36954116, 0x439c26d0, 0xce48034e,
  0xbb416488, 0x2d3d0a28, 0x5153ab04, 0x245accc2, 0xb226a262, 0xe8808a76, 0x0bf58310, 0x029245fa,
  0x193a0ec4, 0x8f466064, 0x6c336902, 0x8621a68e, 0x105dc82e, 0xf328c148, 0xe6364450, 0x704a2af0,
  0x05434d36, 0x0c248bdc, 0x81f0ae42, 0x178cc0e2, 0x6285a724, 0x1eeb0608, 0x889768a8, 0x314449da,
  0x444d2e1c, 0xd23140bc, 0x38238f30, 0x5682a3c8, 0x238bc40e, 0xc9990b82, 0xbc906c44, 0x2aec02e4,
  0x6974c844, 0x60130eae, 0x151a6968, 0x836607c8, 0x0eb22256, 0x91a98a1c, 0xcb0fa208, 0xb7610324,
  0x211d6d84, 0xc26864e2, 0xacc9481a, 0x33d2e050, 0xa4d0a31c, 0xd8be0230, 0x4ec26c90, 0xc316490e,
  0x5c0de144, 0x06abc950, 0x99b0611a, 0x616d2342, 0x680ae5a8, 0x1d03826e, 0x2b922f08, 0xb4898742,
  0x4c54c51a, 0xa6460a96, 0x303a6436, 0x453303f0, 0x89e94544, 0xfce02282, 0x6a9c4c22, 0x808e83ae,
  0x9b26c890, 0x0d5aa630, 0x7134071c, 0x043d60da, 0x92410e7a, 0x1123e5c2, 0x8e384d88, 0x03ec6816,
  0x959006b6, 0xc651e848, 0x502d86e8, 0x2524e12e, 0x2c4327c4, 0xa197025a, 0x42e20b3c, 0x3e8caa10,
  0xa8f0c4b0, 0x081d0776, 0x7d1460b0, 0xeb680e10, 0x017ac19c, 0x1ad28aa2, 0x8caee402, 0xf0c0452e,
  0x85c922e8, 0x13b54c48, 0x3c1a039a, 0x4074a2b6, 0xd608cc16, 0xa301abd0, 0xcda08728, 0x27b248a4,
  0xb1ce2604, 0xc4c741c2, 0x82cdce80, 0x8baa086a, 0x68df010c, 0xe50b2492, 0x7a108cd8, 0x20b6a4cc,
  0xcaa46b40, 0x5cd805e0, 0x29d16226, 0x32792918, 0xa40547b8, 0xd10c207e, 0xad628152, 0x4e178834,
  0x0d8f4294, 0x78862552, 0x04e8847e, 0x6a49a886, 0x893ca1e0, 0x1f40cf40, 0xf55200cc, 0x162709aa,
  0x805b670a, 0x4c8121be, 0x39884678, 0x30ef8092, 0xc832c2ca, 0x57296a80, 0xd44b8138, 0x4b502972,
  0x25f1058a, 0xc6840cec, 0x50f8624c, 0x2c96c360, 0x03398cb2, 0x9545e212, 0xe04c85d4, 0x9c2224f8,
  0x0a5e4a58, 0x11f60166, 0x6d98a04a, 0x1891c78c, 0x5b090d2c, 0xb87c044a, 0x2e006aea, 0xc412a566,
  0x2767ac00, 0xb11bc2a0, 0x49c680f8, 0x35a821d4, 0x1a076e06, 0x8c7b00a6, 0x6f0e09c0, 0x851cc64c,
  0xf015a18a, 0x7dc18414, 0x08c8e3d2, 0x01af2538, 0xe3a401b2, 0x8462eba0, 0x8d052d4a, 0xf80c4a8c,
  0x6e70242c, 0xa2aa6298, 0x34d60c38, 0x48b8ad14, 0xc56c888a, 0x5310e62a, 0x261981ec, 0x5a7720c0,
  0xcc0b4e60, 0xb90229a6, 0x8f9384c0, 0x65814b4c, 0x86f4422a, 0x0b2067b4, 0x9d5c0914, 0x7e290072,
  0x0247a15e, 0xe132a838, 0xbb94802c, 0x58e1894a, 0x248f2866, 0x51864fa0, 0xc7fa2100, 0x4a2e049e,
  0x4349c274, 0x3640a5b2, 0xa03ccb12, 0x235e20aa, 0xb5224e0a, 0xc02b29cc, 0xbc4588e0, 0x2a39e640,
  0x5f308186, 0x4498cab8, 0xd2e4a418, 0xae8a0534, 0xf42c2d20, 0x81254ae6, 0x17592446, 0x0596a992,
  0x9a8d01d8, 0x3a60c21e, 0x330704f4, 0xd0720d92, 0x460e6332, 0x5da6280c, 0xc2bd8046, 0x981ba852,
  0x8ad42586, 0x1ca84b26, 0x69a12ce0, 0x60c6ea0a, 0x0471c347, 0x7178a481, 0xe704ca21, 0x0d1605ad,
  0xc1cc4319, 0xa60aa90b, 0x4c186687, 0xda640827, 0x0f80ac27, 0x909b046d, 0x68464635, 0x825489b9,
  0x1428e719, 0x612180df, 0x32e06e21, 0x5c4142d9, 0x2948251f, 0x55268433, 0xa34d084d, 0x3c56a007,
  0xb1828599, 0x5b904a15, 0x974a0ca1, 0x0851a4eb, 0x85858175, 0x66f08813, 0x2c0f8459, 0xb3142c13,
  0x256842b3, 0x50612575, 0x3ec0098d, 0xd4d2c601, 0x42aea8a1, 0x64662199, 0x0ac70d61, 0xe9b20407,
  0x03a0cb8b, 0x94a288c7, 0x0bb9208d, 0x65180c75, 0x866d0513, 0x10116bb3, 0x43d0854d, 0xa0a58c2b,
  0xa9c24ac1, 0x511f0899, 0xce04a0d3, 0x1be004d3, 0x1287c239, 0xea5a8061, 0x092f8907, 0x7541282b,
  0x00484fed, 0x9634214d, 0xcc920959, 0x5389a113, 0x2680c6d5, 0x4821ea2d, 0xa23325a1, 0x344f4b01,
  0x41462cc7, 0x2151ce19, 0xcb430195, 0x4697240b, 0xd98c8c41, 0x832aa455, 0x1c310c1f, 0x729020e7,
  0x07994721, 0x91e52981, 0xae13420d, 0x3108ea47, 0x2aa0a179, 0x56ce0055, 0x9a1446e1, 0x9373800b,
  0x7006896d, 0x62c904b9, 0x2da44d11, 0x360c062f, 0x430561e9, 0x4a62a703, 0x10c48f17, 0x0b6cc429,
  0x9d10aa89, 0x48f40e89, 0xde886029, 0x4193c863, 0xa2e6c105, 0xb0294cd1, 0x26552271, 0xc5202b17,
  0x009dab49, 0xf840e911, 0x1252269d, 0x842e483d, 0x074ca385, 0x9130cd25, 0x7245c443, 0x7b2202a9,
  0x608a4997, 0x15832e51, 0x8a98861b, 0x4642c0af, 0x4f250645, 0x3a2c6183, 0xac500f23, 0x21842abd,
  0x1e724131, 0x880e2f91, 0x621ce01d, 0x9ac1a245, 0x05da0a0f, 0xc9004cbb, 0xc0678a51, 0x23128337,
  0x38bac809, 0xa7a16043, 0x44d46925, 0xd2a80785, 0x30a3230f, 0x45aa44c9, 0x4ccd8223, 0xb410c07b,
  0x2b0b6831, 0x71ad4025, 0x04a427e3, 0x92d84943, 0x0dc3e109, 0x8017c497, 0x8970027d, 0x6a050b1b,
  0x20fa0751, 0xd8274509, 0xd14083e3, 0x32358a85, 0xa449e425, 0x82816d1d, 0x0f554883, 0x99292623,
  0xec2041e5, 0x904ee0c9, 0x06328e69, 0xf0590217, 0x855065d1, 0x132c0b71, 0x01e386a5, 0x5222685b,
  0xcd39c011, 0x35e48249, 0x498a2365, 0x3c8344a3, 0x0a12e9c5, 0x9509418f, 0x8ea10ab1, 0x18dd6411,
  0xa8698389, 0xa10e4563, 0xd40722a5, 0x427b4c05, 0x50b4c1d1
]

theorem baseWords_eq_A_32_12_13 :
    idxs_A_32_12_13.map (fun m => 0xb0b00be8 ^^^ bchWord m) = baseWords_A_32_12_13 := rfl

theorem checkBase_A_32_12_13 :
    checkBchBaseIdxs 0xb0b00be8 13 idxs_A_32_12_13 = true := rfl

def ext_A_32_12_13_c0 : List Nat :=
[
  0x00bc550f, 0x03273293, 0x065c54b4, 0x084cb875, 0x09787b01, 0x099492c7, 0x100b93d5, 0x12603bc6,
  0x16913a2c, 0x19531558, 0x1db09870, 0x21dd9460, 0x2234187e, 0x28221dcb, 0x288d368a, 0x3041f368,
  0x37863121, 0x4405fca2, 0x4780127b, 0x4a1d9581, 0x508d5a52, 0x50ca3d09, 0x5740711c, 0x583838aa
]

theorem ext_A_32_12_13_v0 : checkValidList 32 13 ext_A_32_12_13_c0 = true := rfl
theorem ext_A_32_12_13_p0 : checkPairs 12 ext_A_32_12_13_c0 = true := rfl
theorem ext_A_32_12_13_ok0 : IsConstantWeightCode 32 12 13 ext_A_32_12_13_c0 :=
  direct_chunk_sound 32 12 13 (by decide) (by decide) ext_A_32_12_13_c0 ext_A_32_12_13_v0 ext_A_32_12_13_p0

def ext_A_32_12_13_c1 : List Nat :=
[
  0x5880b6b1, 0x60b3d214, 0x6119513a, 0x61289ba4, 0x63425c68, 0x74711e40, 0x774a9202, 0x809af131,
  0x8151389e, 0x89c4d922, 0x92569c44, 0x98651694, 0x9c027343, 0xa250f283, 0xa4b9b880, 0xa8075954,
  0xaa0390ba, 0xb4ea5060, 0xc1217658, 0xc17650a1, 0xc5039c0d, 0xc9143e24, 0xd4b11123, 0xe41c12e2
]

theorem ext_A_32_12_13_v1 : checkValidList 32 13 ext_A_32_12_13_c1 = true := rfl
theorem ext_A_32_12_13_p1 : checkPairs 12 ext_A_32_12_13_c1 = true := rfl
theorem ext_A_32_12_13_ok1 : IsConstantWeightCode 32 12 13 ext_A_32_12_13_c1 :=
  direct_chunk_sound 32 12 13 (by decide) (by decide) ext_A_32_12_13_c1 ext_A_32_12_13_v1 ext_A_32_12_13_p1

def ext_A_32_12_13_c2 : List Nat :=
[
  0xe5c43850, 0xfa925180
]

theorem ext_A_32_12_13_v2 : checkValidList 32 13 ext_A_32_12_13_c2 = true := rfl
theorem ext_A_32_12_13_p2 : checkPairs 12 ext_A_32_12_13_c2 = true := rfl
theorem ext_A_32_12_13_ok2 : IsConstantWeightCode 32 12 13 ext_A_32_12_13_c2 :=
  direct_chunk_sound 32 12 13 (by decide) (by decide) ext_A_32_12_13_c2 ext_A_32_12_13_v2 ext_A_32_12_13_p2

theorem ext_A_32_12_13_x_0_1 : checkCross 12 ext_A_32_12_13_c1 ext_A_32_12_13_c0 = true := rfl
theorem ext_A_32_12_13_x_0_2 : checkCross 12 ext_A_32_12_13_c2 ext_A_32_12_13_c0 = true := rfl
theorem ext_A_32_12_13_x_1_2 : checkCross 12 ext_A_32_12_13_c2 ext_A_32_12_13_c1 = true := rfl

def ext_A_32_12_13_s2 : List Nat := ext_A_32_12_13_c2
theorem ext_A_32_12_13_sok2 : IsConstantWeightCode 32 12 13 ext_A_32_12_13_s2 := ext_A_32_12_13_ok2
def ext_A_32_12_13_s1 : List Nat := ext_A_32_12_13_c1 ++ ext_A_32_12_13_s2
theorem ext_A_32_12_13_xs_1 : ∀ x ∈ ext_A_32_12_13_c1, ∀ y ∈ ext_A_32_12_13_s2, x ≠ y ∧ 12 ≤ hammingDistN 32 x y := by
  intro x hx y hy
  exact checkCross_sound 32 12 (by decide) (by decide) ext_A_32_12_13_c2 (fun u hu => (ext_A_32_12_13_ok2.1 u hu).1) ext_A_32_12_13_c1 (fun u hu => (ext_A_32_12_13_ok1.1 u hu).1) ext_A_32_12_13_x_1_2 x hx y hy
theorem ext_A_32_12_13_sok1 : IsConstantWeightCode 32 12 13 ext_A_32_12_13_s1 :=
  code_append_sound 32 12 13 ext_A_32_12_13_c1 ext_A_32_12_13_s2 ext_A_32_12_13_ok1 ext_A_32_12_13_sok2 ext_A_32_12_13_xs_1

def ext_A_32_12_13_s0 : List Nat := ext_A_32_12_13_c0 ++ ext_A_32_12_13_s1
theorem ext_A_32_12_13_xs_0 : ∀ x ∈ ext_A_32_12_13_c0, ∀ y ∈ ext_A_32_12_13_s1, x ≠ y ∧ 12 ≤ hammingDistN 32 x y := by
  intro x hx y hy
  rcases List.mem_append.mp hy with h1 | hrest1
  · exact checkCross_sound 32 12 (by decide) (by decide) ext_A_32_12_13_c1 (fun u hu => (ext_A_32_12_13_ok1.1 u hu).1) ext_A_32_12_13_c0 (fun u hu => (ext_A_32_12_13_ok0.1 u hu).1) ext_A_32_12_13_x_0_1 x hx y h1
  exact checkCross_sound 32 12 (by decide) (by decide) ext_A_32_12_13_c2 (fun u hu => (ext_A_32_12_13_ok2.1 u hu).1) ext_A_32_12_13_c0 (fun u hu => (ext_A_32_12_13_ok0.1 u hu).1) ext_A_32_12_13_x_0_2 x hx y hrest1
theorem ext_A_32_12_13_sok0 : IsConstantWeightCode 32 12 13 ext_A_32_12_13_s0 :=
  code_append_sound 32 12 13 ext_A_32_12_13_c0 ext_A_32_12_13_s1 ext_A_32_12_13_ok0 ext_A_32_12_13_sok1 ext_A_32_12_13_xs_0

set_option maxHeartbeats 800000 in
theorem checkCross_A_32_12_13_c0 :
    checkCross 12 baseWords_A_32_12_13 ext_A_32_12_13_c0 = true := rfl

set_option maxHeartbeats 800000 in
theorem checkCross_A_32_12_13_c1 :
    checkCross 12 baseWords_A_32_12_13 ext_A_32_12_13_c1 = true := rfl

set_option maxHeartbeats 800000 in
theorem checkCross_A_32_12_13_c2 :
    checkCross 12 baseWords_A_32_12_13 ext_A_32_12_13_c2 = true := rfl

theorem checkCross_A_32_12_13_s2 :
    checkCross 12 baseWords_A_32_12_13 ext_A_32_12_13_s2 = true := checkCross_A_32_12_13_c2

theorem checkCross_A_32_12_13_s1 :
    checkCross 12 baseWords_A_32_12_13 ext_A_32_12_13_s1 = true :=
  checkCross_append_left 12 baseWords_A_32_12_13 ext_A_32_12_13_c1 ext_A_32_12_13_s2 checkCross_A_32_12_13_c1 checkCross_A_32_12_13_s2

theorem checkCross_A_32_12_13_s0 :
    checkCross 12 baseWords_A_32_12_13 ext_A_32_12_13_s0 = true :=
  checkCross_append_left 12 baseWords_A_32_12_13 ext_A_32_12_13_c0 ext_A_32_12_13_s1 checkCross_A_32_12_13_c0 checkCross_A_32_12_13_s1

def code_A_32_12_13 : List Nat := baseWords_A_32_12_13 ++ ext_A_32_12_13_s0

theorem world_record_A_32_12_13 :
    ∃ C : List Nat, IsConstantWeightCode 32 12 13 C ∧ C.length = 439 ∧ 439 > 435 := by
  refine ⟨code_A_32_12_13, ?_, ?_, by decide⟩
  · exact bch_extension_sound 13 0xb0b00be8 idxs_A_32_12_13 baseWords_A_32_12_13 ext_A_32_12_13_s0
      baseWords_eq_A_32_12_13 checkBase_A_32_12_13 ext_A_32_12_13_sok0 checkCross_A_32_12_13_s0
  · rfl


-- ============================================================
-- Record: A(30, 12, 15) >= 309 (beats 304, Brouwer=304)
-- ============================================================

def dir_A_30_12_15_c0 : List Nat :=
[
  0x18d827c7, 0x00dbdc1e, 0x10c3f0e7, 0x0cddd780, 0x14de2c59, 0x0ad6c9d8, 0x1acee521, 0x02cd1ef8,
  0x0ecb1566, 0x09d346f4, 0x19cb6a0d, 0x11d0bd2d, 0x0dce9a4a, 0x05d54d6a, 0x15cd6193, 0x03de5332,
  0x0fd858ac, 0x1fc07455, 0x07c38f8c, 0x18599ab5, 0x0c5c6af2, 0x0447bdd2, 0x145f912b, 0x0a5774aa,
  0x1a4f5853, 0x12548f73, 0x1e5284ed, 0x06517f34, 0x164953cd, 0x0952fb86, 0x0d4f2738, 0x1d570bc1
]

theorem dir_A_30_12_15_v0 : checkValidList 30 15 dir_A_30_12_15_c0 = true := rfl
theorem dir_A_30_12_15_p0 : checkPairs 12 dir_A_30_12_15_c0 = true := rfl
theorem dir_A_30_12_15_ok0 : IsConstantWeightCode 30 12 15 dir_A_30_12_15_c0 :=
  direct_chunk_sound 30 12 15 (by decide) (by decide) dir_A_30_12_15_c0 dir_A_30_12_15_v0 dir_A_30_12_15_p0

def dir_A_30_12_15_c1 : List Nat :=
[
  0x154cdce1, 0x1b5c1599, 0x035fee40, 0x1347c2b9, 0x1f41c927, 0x074232fe, 0x175a1e07, 0x0c8d3e17,
  0x1c9512ee, 0x0496e937, 0x148ec5ce, 0x1a9e0cb6, 0x1285db96, 0x0983af63, 0x199b839a, 0x1d865f24,
  0x0585a4fd, 0x0b956d85, 0x1b8d417c, 0x038ebaa5, 0x1396965c, 0x0f88b13b, 0x1f909dc2, 0x0793661b,
  0x178b4ae2, 0x08115fdb, 0x1c14af9c, 0x140f78bc, 0x0a079d3d, 0x1a1fb1c4, 0x1e026d7a, 0x1619ba5a
]

theorem dir_A_30_12_15_v1 : checkValidList 30 15 dir_A_30_12_15_c1 = true := rfl
theorem dir_A_30_12_15_p1 : checkPairs 12 dir_A_30_12_15_c1 = true := rfl
theorem dir_A_30_12_15_ok1 : IsConstantWeightCode 30 12 15 dir_A_30_12_15_c1 :=
  direct_chunk_sound 30 12 15 (by decide) (by decide) dir_A_30_12_15_c1 dir_A_30_12_15_v1 dir_A_30_12_15_p1

def dir_A_30_12_15_c2 : List Nat :=
[
  0x191a3ee8, 0x1d07e256, 0x151c3576, 0x0b14d0f7, 0x1b0cfc0e, 0x030f07d7, 0x13172b2e, 0x0712db69,
  0x170af790, 0x08ef8987, 0x00f45ea7, 0x10ec725e, 0x0cf25539, 0x1cea79c0, 0x14f1aee0, 0x0af94b61,
  0x1ae16798, 0x12fab0b8, 0x16e76c06, 0x09fcc44d, 0x19e4e8b4, 0x01e7136d, 0x0de118f3, 0x1df9340a,
  0x15e2e32a, 0x0bea06ab, 0x1bf22a52, 0x03f1d18b, 0x07ec0d35, 0x17f421cc, 0x086e34f5, 0x0075e3d5
]

theorem dir_A_30_12_15_v2 : checkValidList 30 15 dir_A_30_12_15_c2 = true := rfl
theorem dir_A_30_12_15_p2 : checkPairs 12 dir_A_30_12_15_c2 = true := rfl
theorem dir_A_30_12_15_ok2 : IsConstantWeightCode 30 12 15 dir_A_30_12_15_c2 :=
  direct_chunk_sound 30 12 15 (by decide) (by decide) dir_A_30_12_15_c2 dir_A_30_12_15_v2 dir_A_30_12_15_p2

def dir_A_30_12_15_c3 : List Nat :=
[
  0x106dcf2c, 0x0c73e84b, 0x1c6bc4b2, 0x04683f6b, 0x0a78f613, 0x1a60daea, 0x127b0dca, 0x0e652aad,
  0x1e7d0654, 0x1666d174, 0x196555c6, 0x0166ae1f, 0x117e82e6, 0x1d788978, 0x057b72a1, 0x15635e58,
  0x1b739720, 0x03706cf9, 0x076db047, 0x18a74ce9, 0x10bc9bc9, 0x0ca2bcae, 0x1cba9057, 0x04b96b8e,
  0x14a14777, 0x0aa9a2f6, 0x1ab18e0f, 0x02b275d6, 0x12aa592f, 0x0eb47e48, 0x1eac52b1, 0x06afa968
]

theorem dir_A_30_12_15_v3 : checkValidList 30 15 dir_A_30_12_15_c3 = true := rfl
theorem dir_A_30_12_15_p3 : checkPairs 12 dir_A_30_12_15_c3 = true := rfl
theorem dir_A_30_12_15_ok3 : IsConstantWeightCode 30 12 15 dir_A_30_12_15_c3 :=
  direct_chunk_sound 30 12 15 (by decide) (by decide) dir_A_30_12_15_c3 dir_A_30_12_15_v3 dir_A_30_12_15_p3

def dir_A_30_12_15_c4 : List Nat :=
[
  0x16b78591, 0x09ac2dda, 0x11afd603, 0x0db1f164, 0x15b20abd, 0x1ba2c3c5, 0x13b914e5, 0x0fa73382,
  0x07bce4a2, 0x17a4c85b, 0x083edd62, 0x1826f19b, 0x103d26bb, 0x1c3b2d25, 0x0438d6fc, 0x1a30337d,
  0x122be45d, 0x0e35c33a, 0x163638e3, 0x1935bc51, 0x112e6b71, 0x1d2860ef, 0x052b9b36, 0x0b3b524e,
  0x1338a997, 0x0f268ef0, 0x1f3ea209, 0x073d59d0, 0x17257529, 0x2eb8249d, 0x2aa5f823, 0x32a603fa
]

theorem dir_A_30_12_15_v4 : checkValidList 30 15 dir_A_30_12_15_c4 = true := rfl
theorem dir_A_30_12_15_p4 : checkPairs 12 dir_A_30_12_15_c4 = true := rfl
theorem dir_A_30_12_15_ok4 : IsConstantWeightCode 30 12 15 dir_A_30_12_15_c4 :=
  direct_chunk_sound 30 12 15 (by decide) (by decide) dir_A_30_12_15_c4 dir_A_30_12_15_v4 dir_A_30_12_15_p4

def dir_A_30_12_15_c5 : List Nat :=
[
  0x22be2f03, 0x3cb6ca82, 0x34ad1da2, 0x24b5315b, 0x38ab163c, 0x28b33ac5, 0x20a8ede5, 0x37a8928e,
  0x3bae9910, 0x33b54e30, 0x23ad62c9, 0x3da58748, 0x35be5068, 0x25a67c91, 0x29a0770f, 0x31a38cd6,
  0x21bba02f, 0x3e21b516, 0x363a6236, 0x26224ecf, 0x3a3c69a8, 0x3227be88, 0x223f9271, 0x2c2f5b09,
  0x382aab4e, 0x283287b7, 0x30317c6e, 0x2f2ad425, 0x3b2f2462, 0x2b37089b, 0x3334f342, 0x3d243a3a
]

theorem dir_A_30_12_15_v5 : checkValidList 30 15 dir_A_30_12_15_c5 = true := rfl
theorem dir_A_30_12_15_p5 : checkPairs 12 dir_A_30_12_15_c5 = true := rfl
theorem dir_A_30_12_15_ok5 : IsConstantWeightCode 30 12 15 dir_A_30_12_15_c5 :=
  direct_chunk_sound 30 12 15 (by decide) (by decide) dir_A_30_12_15_c5 dir_A_30_12_15_v5 dir_A_30_12_15_p5

def dir_A_30_12_15_c6 : List Nat :=
[
  0x2d3c16c3, 0x2527c1e3, 0x3939e684, 0x2921ca7d, 0x213a1d5d, 0x2ee8cd0a, 0x26f31a2a, 0x2af511b4,
  0x22eec694, 0x3ce62315, 0x24e5d8cc, 0x28e3d352, 0x2ffb80c0, 0x27e057e0, 0x2ded4226, 0x25f69506,
  0x39e8b261, 0x29f09e98, 0x31f36541, 0x21eb49b8, 0x3e715c81, 0x2e697078, 0x366a8ba1, 0x2672a758,
  0x3a6c803f, 0x2a74acc6, 0x347c4947, 0x246465be, 0x387a42d9, 0x306195f9, 0x3f62114b, 0x2761ea92
]

theorem dir_A_30_12_15_v6 : checkValidList 30 15 dir_A_30_12_15_c6 = true := rfl
theorem dir_A_30_12_15_p6 : checkPairs 12 dir_A_30_12_15_c6 = true := rfl
theorem dir_A_30_12_15_ok6 : IsConstantWeightCode 30 12 15 dir_A_30_12_15_c6 :=
  direct_chunk_sound 30 12 15 (by decide) (by decide) dir_A_30_12_15_c6 dir_A_30_12_15_v6 dir_A_30_12_15_p6

def dir_A_30_12_15_c7 : List Nat :=
[
  0x2b67e10c, 0x33641ad5, 0x237c362c, 0x356f048d, 0x25772874, 0x39690f13, 0x297123ea, 0x3172d833,
  0x216af4ca, 0x2e97a624, 0x3a925663, 0x2a8a7a9a, 0x2291adba, 0x3c99483b, 0x34829f1b, 0x249ab3e2,
  0x289cb87c, 0x309f43a5, 0x20876f5c, 0x37871037, 0x3b811ba9, 0x2b993750, 0x339acc89, 0x3d8a05f1,
  0x3591d2d1, 0x2589fe28, 0x318c0e6f, 0x2e161b56, 0x3615e08f, 0x260dcc76, 0x3a13eb11, 0x2a0bc7e8
]

theorem dir_A_30_12_15_v7 : checkValidList 30 15 dir_A_30_12_15_c7 = true := rfl
theorem dir_A_30_12_15_p7 : checkPairs 12 dir_A_30_12_15_c7 = true := rfl
theorem dir_A_30_12_15_ok7 : IsConstantWeightCode 30 12 15 dir_A_30_12_15_c7 :=
  direct_chunk_sound 30 12 15 (by decide) (by decide) dir_A_30_12_15_c7 dir_A_30_12_15_v7 dir_A_30_12_15_p7

def dir_A_30_12_15_c8 : List Nat :=
[
  0x3c18f549, 0x380529f7, 0x2f05569c, 0x3706ad45, 0x271e81bc, 0x3b00a6db, 0x3d0bb883, 0x2d13947a,
  0x35106fa3, 0x3916643d, 0x310db31d, 0x21159fe4, 0x36c4b46a, 0x26dc9893, 0x2ada930d, 0x32d968d4,
  0x3cc9a1ac, 0x2cd18d55, 0x34d2768c, 0x24ca5a75, 0x38d47d12, 0x28cc51eb, 0x30cfaa32, 0x20d786cb,
  0x3fcc2e80, 0x2fd40279, 0x33ca251e, 0x23d209e7, 0x2dc2c09f, 0x35c13b46, 0x39c730d8, 0x29df1c21
]

theorem dir_A_30_12_15_v8 : checkValidList 30 15 dir_A_30_12_15_c8 = true := rfl
theorem dir_A_30_12_15_p8 : checkPairs 12 dir_A_30_12_15_c8 = true := rfl
theorem dir_A_30_12_15_ok8 : IsConstantWeightCode 30 12 15 dir_A_30_12_15_c8 :=
  direct_chunk_sound 30 12 15 (by decide) (by decide) dir_A_30_12_15_c8 dir_A_30_12_15_v8 dir_A_30_12_15_p8

def dir_A_30_12_15_c9 : List Nat :=
[
  0x2e46f2c1, 0x265d25e1, 0x3258d5a6, 0x2240f95f, 0x3c481cde, 0x244be707, 0x284dec99, 0x20563bb9,
  0x375644d2, 0x274e682b, 0x3b504f4c, 0x2b4863b5, 0x334b986c, 0x2353b495, 0x3d5b5114, 0x2558aacd,
  0x39468daa, 0x295ea153, 0x315d5a8a, 0x21457673, 0x2d9a6c46
]

theorem dir_A_30_12_15_v9 : checkValidList 30 15 dir_A_30_12_15_c9 = true := rfl
theorem dir_A_30_12_15_p9 : checkPairs 12 dir_A_30_12_15_c9 = true := rfl
theorem dir_A_30_12_15_ok9 : IsConstantWeightCode 30 12 15 dir_A_30_12_15_c9 :=
  direct_chunk_sound 30 12 15 (by decide) (by decide) dir_A_30_12_15_c9 dir_A_30_12_15_v9 dir_A_30_12_15_p9

theorem dir_A_30_12_15_x_0_1 : checkCross 12 dir_A_30_12_15_c1 dir_A_30_12_15_c0 = true := rfl
theorem dir_A_30_12_15_x_0_2 : checkCross 12 dir_A_30_12_15_c2 dir_A_30_12_15_c0 = true := rfl
theorem dir_A_30_12_15_x_0_3 : checkCross 12 dir_A_30_12_15_c3 dir_A_30_12_15_c0 = true := rfl
theorem dir_A_30_12_15_x_0_4 : checkCross 12 dir_A_30_12_15_c4 dir_A_30_12_15_c0 = true := rfl
theorem dir_A_30_12_15_x_0_5 : checkCross 12 dir_A_30_12_15_c5 dir_A_30_12_15_c0 = true := rfl
theorem dir_A_30_12_15_x_0_6 : checkCross 12 dir_A_30_12_15_c6 dir_A_30_12_15_c0 = true := rfl
theorem dir_A_30_12_15_x_0_7 : checkCross 12 dir_A_30_12_15_c7 dir_A_30_12_15_c0 = true := rfl
theorem dir_A_30_12_15_x_0_8 : checkCross 12 dir_A_30_12_15_c8 dir_A_30_12_15_c0 = true := rfl
theorem dir_A_30_12_15_x_0_9 : checkCross 12 dir_A_30_12_15_c9 dir_A_30_12_15_c0 = true := rfl
theorem dir_A_30_12_15_x_1_2 : checkCross 12 dir_A_30_12_15_c2 dir_A_30_12_15_c1 = true := rfl
theorem dir_A_30_12_15_x_1_3 : checkCross 12 dir_A_30_12_15_c3 dir_A_30_12_15_c1 = true := rfl
theorem dir_A_30_12_15_x_1_4 : checkCross 12 dir_A_30_12_15_c4 dir_A_30_12_15_c1 = true := rfl
theorem dir_A_30_12_15_x_1_5 : checkCross 12 dir_A_30_12_15_c5 dir_A_30_12_15_c1 = true := rfl
theorem dir_A_30_12_15_x_1_6 : checkCross 12 dir_A_30_12_15_c6 dir_A_30_12_15_c1 = true := rfl
theorem dir_A_30_12_15_x_1_7 : checkCross 12 dir_A_30_12_15_c7 dir_A_30_12_15_c1 = true := rfl
theorem dir_A_30_12_15_x_1_8 : checkCross 12 dir_A_30_12_15_c8 dir_A_30_12_15_c1 = true := rfl
theorem dir_A_30_12_15_x_1_9 : checkCross 12 dir_A_30_12_15_c9 dir_A_30_12_15_c1 = true := rfl
theorem dir_A_30_12_15_x_2_3 : checkCross 12 dir_A_30_12_15_c3 dir_A_30_12_15_c2 = true := rfl
theorem dir_A_30_12_15_x_2_4 : checkCross 12 dir_A_30_12_15_c4 dir_A_30_12_15_c2 = true := rfl
theorem dir_A_30_12_15_x_2_5 : checkCross 12 dir_A_30_12_15_c5 dir_A_30_12_15_c2 = true := rfl
theorem dir_A_30_12_15_x_2_6 : checkCross 12 dir_A_30_12_15_c6 dir_A_30_12_15_c2 = true := rfl
theorem dir_A_30_12_15_x_2_7 : checkCross 12 dir_A_30_12_15_c7 dir_A_30_12_15_c2 = true := rfl
theorem dir_A_30_12_15_x_2_8 : checkCross 12 dir_A_30_12_15_c8 dir_A_30_12_15_c2 = true := rfl
theorem dir_A_30_12_15_x_2_9 : checkCross 12 dir_A_30_12_15_c9 dir_A_30_12_15_c2 = true := rfl
theorem dir_A_30_12_15_x_3_4 : checkCross 12 dir_A_30_12_15_c4 dir_A_30_12_15_c3 = true := rfl
theorem dir_A_30_12_15_x_3_5 : checkCross 12 dir_A_30_12_15_c5 dir_A_30_12_15_c3 = true := rfl
theorem dir_A_30_12_15_x_3_6 : checkCross 12 dir_A_30_12_15_c6 dir_A_30_12_15_c3 = true := rfl
theorem dir_A_30_12_15_x_3_7 : checkCross 12 dir_A_30_12_15_c7 dir_A_30_12_15_c3 = true := rfl
theorem dir_A_30_12_15_x_3_8 : checkCross 12 dir_A_30_12_15_c8 dir_A_30_12_15_c3 = true := rfl
theorem dir_A_30_12_15_x_3_9 : checkCross 12 dir_A_30_12_15_c9 dir_A_30_12_15_c3 = true := rfl
theorem dir_A_30_12_15_x_4_5 : checkCross 12 dir_A_30_12_15_c5 dir_A_30_12_15_c4 = true := rfl
theorem dir_A_30_12_15_x_4_6 : checkCross 12 dir_A_30_12_15_c6 dir_A_30_12_15_c4 = true := rfl
theorem dir_A_30_12_15_x_4_7 : checkCross 12 dir_A_30_12_15_c7 dir_A_30_12_15_c4 = true := rfl
theorem dir_A_30_12_15_x_4_8 : checkCross 12 dir_A_30_12_15_c8 dir_A_30_12_15_c4 = true := rfl
theorem dir_A_30_12_15_x_4_9 : checkCross 12 dir_A_30_12_15_c9 dir_A_30_12_15_c4 = true := rfl
theorem dir_A_30_12_15_x_5_6 : checkCross 12 dir_A_30_12_15_c6 dir_A_30_12_15_c5 = true := rfl
theorem dir_A_30_12_15_x_5_7 : checkCross 12 dir_A_30_12_15_c7 dir_A_30_12_15_c5 = true := rfl
theorem dir_A_30_12_15_x_5_8 : checkCross 12 dir_A_30_12_15_c8 dir_A_30_12_15_c5 = true := rfl
theorem dir_A_30_12_15_x_5_9 : checkCross 12 dir_A_30_12_15_c9 dir_A_30_12_15_c5 = true := rfl
theorem dir_A_30_12_15_x_6_7 : checkCross 12 dir_A_30_12_15_c7 dir_A_30_12_15_c6 = true := rfl
theorem dir_A_30_12_15_x_6_8 : checkCross 12 dir_A_30_12_15_c8 dir_A_30_12_15_c6 = true := rfl
theorem dir_A_30_12_15_x_6_9 : checkCross 12 dir_A_30_12_15_c9 dir_A_30_12_15_c6 = true := rfl
theorem dir_A_30_12_15_x_7_8 : checkCross 12 dir_A_30_12_15_c8 dir_A_30_12_15_c7 = true := rfl
theorem dir_A_30_12_15_x_7_9 : checkCross 12 dir_A_30_12_15_c9 dir_A_30_12_15_c7 = true := rfl
theorem dir_A_30_12_15_x_8_9 : checkCross 12 dir_A_30_12_15_c9 dir_A_30_12_15_c8 = true := rfl

def dir_A_30_12_15_s9 : List Nat := dir_A_30_12_15_c9
theorem dir_A_30_12_15_sok9 : IsConstantWeightCode 30 12 15 dir_A_30_12_15_s9 := dir_A_30_12_15_ok9
def dir_A_30_12_15_s8 : List Nat := dir_A_30_12_15_c8 ++ dir_A_30_12_15_s9
theorem dir_A_30_12_15_xs_8 : ∀ x ∈ dir_A_30_12_15_c8, ∀ y ∈ dir_A_30_12_15_s9, x ≠ y ∧ 12 ≤ hammingDistN 30 x y := by
  intro x hx y hy
  exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_15_c9 (fun u hu => (dir_A_30_12_15_ok9.1 u hu).1) dir_A_30_12_15_c8 (fun u hu => (dir_A_30_12_15_ok8.1 u hu).1) dir_A_30_12_15_x_8_9 x hx y hy
theorem dir_A_30_12_15_sok8 : IsConstantWeightCode 30 12 15 dir_A_30_12_15_s8 :=
  code_append_sound 30 12 15 dir_A_30_12_15_c8 dir_A_30_12_15_s9 dir_A_30_12_15_ok8 dir_A_30_12_15_sok9 dir_A_30_12_15_xs_8

def dir_A_30_12_15_s7 : List Nat := dir_A_30_12_15_c7 ++ dir_A_30_12_15_s8
theorem dir_A_30_12_15_xs_7 : ∀ x ∈ dir_A_30_12_15_c7, ∀ y ∈ dir_A_30_12_15_s8, x ≠ y ∧ 12 ≤ hammingDistN 30 x y := by
  intro x hx y hy
  rcases List.mem_append.mp hy with h8 | hrest8
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_15_c8 (fun u hu => (dir_A_30_12_15_ok8.1 u hu).1) dir_A_30_12_15_c7 (fun u hu => (dir_A_30_12_15_ok7.1 u hu).1) dir_A_30_12_15_x_7_8 x hx y h8
  exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_15_c9 (fun u hu => (dir_A_30_12_15_ok9.1 u hu).1) dir_A_30_12_15_c7 (fun u hu => (dir_A_30_12_15_ok7.1 u hu).1) dir_A_30_12_15_x_7_9 x hx y hrest8
theorem dir_A_30_12_15_sok7 : IsConstantWeightCode 30 12 15 dir_A_30_12_15_s7 :=
  code_append_sound 30 12 15 dir_A_30_12_15_c7 dir_A_30_12_15_s8 dir_A_30_12_15_ok7 dir_A_30_12_15_sok8 dir_A_30_12_15_xs_7

def dir_A_30_12_15_s6 : List Nat := dir_A_30_12_15_c6 ++ dir_A_30_12_15_s7
theorem dir_A_30_12_15_xs_6 : ∀ x ∈ dir_A_30_12_15_c6, ∀ y ∈ dir_A_30_12_15_s7, x ≠ y ∧ 12 ≤ hammingDistN 30 x y := by
  intro x hx y hy
  rcases List.mem_append.mp hy with h7 | hrest7
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_15_c7 (fun u hu => (dir_A_30_12_15_ok7.1 u hu).1) dir_A_30_12_15_c6 (fun u hu => (dir_A_30_12_15_ok6.1 u hu).1) dir_A_30_12_15_x_6_7 x hx y h7
  rcases List.mem_append.mp hrest7 with h8 | hrest8
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_15_c8 (fun u hu => (dir_A_30_12_15_ok8.1 u hu).1) dir_A_30_12_15_c6 (fun u hu => (dir_A_30_12_15_ok6.1 u hu).1) dir_A_30_12_15_x_6_8 x hx y h8
  exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_15_c9 (fun u hu => (dir_A_30_12_15_ok9.1 u hu).1) dir_A_30_12_15_c6 (fun u hu => (dir_A_30_12_15_ok6.1 u hu).1) dir_A_30_12_15_x_6_9 x hx y hrest8
theorem dir_A_30_12_15_sok6 : IsConstantWeightCode 30 12 15 dir_A_30_12_15_s6 :=
  code_append_sound 30 12 15 dir_A_30_12_15_c6 dir_A_30_12_15_s7 dir_A_30_12_15_ok6 dir_A_30_12_15_sok7 dir_A_30_12_15_xs_6

def dir_A_30_12_15_s5 : List Nat := dir_A_30_12_15_c5 ++ dir_A_30_12_15_s6
theorem dir_A_30_12_15_xs_5 : ∀ x ∈ dir_A_30_12_15_c5, ∀ y ∈ dir_A_30_12_15_s6, x ≠ y ∧ 12 ≤ hammingDistN 30 x y := by
  intro x hx y hy
  rcases List.mem_append.mp hy with h6 | hrest6
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_15_c6 (fun u hu => (dir_A_30_12_15_ok6.1 u hu).1) dir_A_30_12_15_c5 (fun u hu => (dir_A_30_12_15_ok5.1 u hu).1) dir_A_30_12_15_x_5_6 x hx y h6
  rcases List.mem_append.mp hrest6 with h7 | hrest7
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_15_c7 (fun u hu => (dir_A_30_12_15_ok7.1 u hu).1) dir_A_30_12_15_c5 (fun u hu => (dir_A_30_12_15_ok5.1 u hu).1) dir_A_30_12_15_x_5_7 x hx y h7
  rcases List.mem_append.mp hrest7 with h8 | hrest8
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_15_c8 (fun u hu => (dir_A_30_12_15_ok8.1 u hu).1) dir_A_30_12_15_c5 (fun u hu => (dir_A_30_12_15_ok5.1 u hu).1) dir_A_30_12_15_x_5_8 x hx y h8
  exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_15_c9 (fun u hu => (dir_A_30_12_15_ok9.1 u hu).1) dir_A_30_12_15_c5 (fun u hu => (dir_A_30_12_15_ok5.1 u hu).1) dir_A_30_12_15_x_5_9 x hx y hrest8
theorem dir_A_30_12_15_sok5 : IsConstantWeightCode 30 12 15 dir_A_30_12_15_s5 :=
  code_append_sound 30 12 15 dir_A_30_12_15_c5 dir_A_30_12_15_s6 dir_A_30_12_15_ok5 dir_A_30_12_15_sok6 dir_A_30_12_15_xs_5

def dir_A_30_12_15_s4 : List Nat := dir_A_30_12_15_c4 ++ dir_A_30_12_15_s5
theorem dir_A_30_12_15_xs_4 : ∀ x ∈ dir_A_30_12_15_c4, ∀ y ∈ dir_A_30_12_15_s5, x ≠ y ∧ 12 ≤ hammingDistN 30 x y := by
  intro x hx y hy
  rcases List.mem_append.mp hy with h5 | hrest5
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_15_c5 (fun u hu => (dir_A_30_12_15_ok5.1 u hu).1) dir_A_30_12_15_c4 (fun u hu => (dir_A_30_12_15_ok4.1 u hu).1) dir_A_30_12_15_x_4_5 x hx y h5
  rcases List.mem_append.mp hrest5 with h6 | hrest6
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_15_c6 (fun u hu => (dir_A_30_12_15_ok6.1 u hu).1) dir_A_30_12_15_c4 (fun u hu => (dir_A_30_12_15_ok4.1 u hu).1) dir_A_30_12_15_x_4_6 x hx y h6
  rcases List.mem_append.mp hrest6 with h7 | hrest7
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_15_c7 (fun u hu => (dir_A_30_12_15_ok7.1 u hu).1) dir_A_30_12_15_c4 (fun u hu => (dir_A_30_12_15_ok4.1 u hu).1) dir_A_30_12_15_x_4_7 x hx y h7
  rcases List.mem_append.mp hrest7 with h8 | hrest8
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_15_c8 (fun u hu => (dir_A_30_12_15_ok8.1 u hu).1) dir_A_30_12_15_c4 (fun u hu => (dir_A_30_12_15_ok4.1 u hu).1) dir_A_30_12_15_x_4_8 x hx y h8
  exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_15_c9 (fun u hu => (dir_A_30_12_15_ok9.1 u hu).1) dir_A_30_12_15_c4 (fun u hu => (dir_A_30_12_15_ok4.1 u hu).1) dir_A_30_12_15_x_4_9 x hx y hrest8
theorem dir_A_30_12_15_sok4 : IsConstantWeightCode 30 12 15 dir_A_30_12_15_s4 :=
  code_append_sound 30 12 15 dir_A_30_12_15_c4 dir_A_30_12_15_s5 dir_A_30_12_15_ok4 dir_A_30_12_15_sok5 dir_A_30_12_15_xs_4

def dir_A_30_12_15_s3 : List Nat := dir_A_30_12_15_c3 ++ dir_A_30_12_15_s4
theorem dir_A_30_12_15_xs_3 : ∀ x ∈ dir_A_30_12_15_c3, ∀ y ∈ dir_A_30_12_15_s4, x ≠ y ∧ 12 ≤ hammingDistN 30 x y := by
  intro x hx y hy
  rcases List.mem_append.mp hy with h4 | hrest4
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_15_c4 (fun u hu => (dir_A_30_12_15_ok4.1 u hu).1) dir_A_30_12_15_c3 (fun u hu => (dir_A_30_12_15_ok3.1 u hu).1) dir_A_30_12_15_x_3_4 x hx y h4
  rcases List.mem_append.mp hrest4 with h5 | hrest5
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_15_c5 (fun u hu => (dir_A_30_12_15_ok5.1 u hu).1) dir_A_30_12_15_c3 (fun u hu => (dir_A_30_12_15_ok3.1 u hu).1) dir_A_30_12_15_x_3_5 x hx y h5
  rcases List.mem_append.mp hrest5 with h6 | hrest6
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_15_c6 (fun u hu => (dir_A_30_12_15_ok6.1 u hu).1) dir_A_30_12_15_c3 (fun u hu => (dir_A_30_12_15_ok3.1 u hu).1) dir_A_30_12_15_x_3_6 x hx y h6
  rcases List.mem_append.mp hrest6 with h7 | hrest7
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_15_c7 (fun u hu => (dir_A_30_12_15_ok7.1 u hu).1) dir_A_30_12_15_c3 (fun u hu => (dir_A_30_12_15_ok3.1 u hu).1) dir_A_30_12_15_x_3_7 x hx y h7
  rcases List.mem_append.mp hrest7 with h8 | hrest8
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_15_c8 (fun u hu => (dir_A_30_12_15_ok8.1 u hu).1) dir_A_30_12_15_c3 (fun u hu => (dir_A_30_12_15_ok3.1 u hu).1) dir_A_30_12_15_x_3_8 x hx y h8
  exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_15_c9 (fun u hu => (dir_A_30_12_15_ok9.1 u hu).1) dir_A_30_12_15_c3 (fun u hu => (dir_A_30_12_15_ok3.1 u hu).1) dir_A_30_12_15_x_3_9 x hx y hrest8
theorem dir_A_30_12_15_sok3 : IsConstantWeightCode 30 12 15 dir_A_30_12_15_s3 :=
  code_append_sound 30 12 15 dir_A_30_12_15_c3 dir_A_30_12_15_s4 dir_A_30_12_15_ok3 dir_A_30_12_15_sok4 dir_A_30_12_15_xs_3

def dir_A_30_12_15_s2 : List Nat := dir_A_30_12_15_c2 ++ dir_A_30_12_15_s3
theorem dir_A_30_12_15_xs_2 : ∀ x ∈ dir_A_30_12_15_c2, ∀ y ∈ dir_A_30_12_15_s3, x ≠ y ∧ 12 ≤ hammingDistN 30 x y := by
  intro x hx y hy
  rcases List.mem_append.mp hy with h3 | hrest3
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_15_c3 (fun u hu => (dir_A_30_12_15_ok3.1 u hu).1) dir_A_30_12_15_c2 (fun u hu => (dir_A_30_12_15_ok2.1 u hu).1) dir_A_30_12_15_x_2_3 x hx y h3
  rcases List.mem_append.mp hrest3 with h4 | hrest4
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_15_c4 (fun u hu => (dir_A_30_12_15_ok4.1 u hu).1) dir_A_30_12_15_c2 (fun u hu => (dir_A_30_12_15_ok2.1 u hu).1) dir_A_30_12_15_x_2_4 x hx y h4
  rcases List.mem_append.mp hrest4 with h5 | hrest5
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_15_c5 (fun u hu => (dir_A_30_12_15_ok5.1 u hu).1) dir_A_30_12_15_c2 (fun u hu => (dir_A_30_12_15_ok2.1 u hu).1) dir_A_30_12_15_x_2_5 x hx y h5
  rcases List.mem_append.mp hrest5 with h6 | hrest6
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_15_c6 (fun u hu => (dir_A_30_12_15_ok6.1 u hu).1) dir_A_30_12_15_c2 (fun u hu => (dir_A_30_12_15_ok2.1 u hu).1) dir_A_30_12_15_x_2_6 x hx y h6
  rcases List.mem_append.mp hrest6 with h7 | hrest7
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_15_c7 (fun u hu => (dir_A_30_12_15_ok7.1 u hu).1) dir_A_30_12_15_c2 (fun u hu => (dir_A_30_12_15_ok2.1 u hu).1) dir_A_30_12_15_x_2_7 x hx y h7
  rcases List.mem_append.mp hrest7 with h8 | hrest8
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_15_c8 (fun u hu => (dir_A_30_12_15_ok8.1 u hu).1) dir_A_30_12_15_c2 (fun u hu => (dir_A_30_12_15_ok2.1 u hu).1) dir_A_30_12_15_x_2_8 x hx y h8
  exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_15_c9 (fun u hu => (dir_A_30_12_15_ok9.1 u hu).1) dir_A_30_12_15_c2 (fun u hu => (dir_A_30_12_15_ok2.1 u hu).1) dir_A_30_12_15_x_2_9 x hx y hrest8
theorem dir_A_30_12_15_sok2 : IsConstantWeightCode 30 12 15 dir_A_30_12_15_s2 :=
  code_append_sound 30 12 15 dir_A_30_12_15_c2 dir_A_30_12_15_s3 dir_A_30_12_15_ok2 dir_A_30_12_15_sok3 dir_A_30_12_15_xs_2

def dir_A_30_12_15_s1 : List Nat := dir_A_30_12_15_c1 ++ dir_A_30_12_15_s2
theorem dir_A_30_12_15_xs_1 : ∀ x ∈ dir_A_30_12_15_c1, ∀ y ∈ dir_A_30_12_15_s2, x ≠ y ∧ 12 ≤ hammingDistN 30 x y := by
  intro x hx y hy
  rcases List.mem_append.mp hy with h2 | hrest2
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_15_c2 (fun u hu => (dir_A_30_12_15_ok2.1 u hu).1) dir_A_30_12_15_c1 (fun u hu => (dir_A_30_12_15_ok1.1 u hu).1) dir_A_30_12_15_x_1_2 x hx y h2
  rcases List.mem_append.mp hrest2 with h3 | hrest3
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_15_c3 (fun u hu => (dir_A_30_12_15_ok3.1 u hu).1) dir_A_30_12_15_c1 (fun u hu => (dir_A_30_12_15_ok1.1 u hu).1) dir_A_30_12_15_x_1_3 x hx y h3
  rcases List.mem_append.mp hrest3 with h4 | hrest4
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_15_c4 (fun u hu => (dir_A_30_12_15_ok4.1 u hu).1) dir_A_30_12_15_c1 (fun u hu => (dir_A_30_12_15_ok1.1 u hu).1) dir_A_30_12_15_x_1_4 x hx y h4
  rcases List.mem_append.mp hrest4 with h5 | hrest5
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_15_c5 (fun u hu => (dir_A_30_12_15_ok5.1 u hu).1) dir_A_30_12_15_c1 (fun u hu => (dir_A_30_12_15_ok1.1 u hu).1) dir_A_30_12_15_x_1_5 x hx y h5
  rcases List.mem_append.mp hrest5 with h6 | hrest6
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_15_c6 (fun u hu => (dir_A_30_12_15_ok6.1 u hu).1) dir_A_30_12_15_c1 (fun u hu => (dir_A_30_12_15_ok1.1 u hu).1) dir_A_30_12_15_x_1_6 x hx y h6
  rcases List.mem_append.mp hrest6 with h7 | hrest7
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_15_c7 (fun u hu => (dir_A_30_12_15_ok7.1 u hu).1) dir_A_30_12_15_c1 (fun u hu => (dir_A_30_12_15_ok1.1 u hu).1) dir_A_30_12_15_x_1_7 x hx y h7
  rcases List.mem_append.mp hrest7 with h8 | hrest8
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_15_c8 (fun u hu => (dir_A_30_12_15_ok8.1 u hu).1) dir_A_30_12_15_c1 (fun u hu => (dir_A_30_12_15_ok1.1 u hu).1) dir_A_30_12_15_x_1_8 x hx y h8
  exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_15_c9 (fun u hu => (dir_A_30_12_15_ok9.1 u hu).1) dir_A_30_12_15_c1 (fun u hu => (dir_A_30_12_15_ok1.1 u hu).1) dir_A_30_12_15_x_1_9 x hx y hrest8
theorem dir_A_30_12_15_sok1 : IsConstantWeightCode 30 12 15 dir_A_30_12_15_s1 :=
  code_append_sound 30 12 15 dir_A_30_12_15_c1 dir_A_30_12_15_s2 dir_A_30_12_15_ok1 dir_A_30_12_15_sok2 dir_A_30_12_15_xs_1

def dir_A_30_12_15_s0 : List Nat := dir_A_30_12_15_c0 ++ dir_A_30_12_15_s1
theorem dir_A_30_12_15_xs_0 : ∀ x ∈ dir_A_30_12_15_c0, ∀ y ∈ dir_A_30_12_15_s1, x ≠ y ∧ 12 ≤ hammingDistN 30 x y := by
  intro x hx y hy
  rcases List.mem_append.mp hy with h1 | hrest1
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_15_c1 (fun u hu => (dir_A_30_12_15_ok1.1 u hu).1) dir_A_30_12_15_c0 (fun u hu => (dir_A_30_12_15_ok0.1 u hu).1) dir_A_30_12_15_x_0_1 x hx y h1
  rcases List.mem_append.mp hrest1 with h2 | hrest2
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_15_c2 (fun u hu => (dir_A_30_12_15_ok2.1 u hu).1) dir_A_30_12_15_c0 (fun u hu => (dir_A_30_12_15_ok0.1 u hu).1) dir_A_30_12_15_x_0_2 x hx y h2
  rcases List.mem_append.mp hrest2 with h3 | hrest3
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_15_c3 (fun u hu => (dir_A_30_12_15_ok3.1 u hu).1) dir_A_30_12_15_c0 (fun u hu => (dir_A_30_12_15_ok0.1 u hu).1) dir_A_30_12_15_x_0_3 x hx y h3
  rcases List.mem_append.mp hrest3 with h4 | hrest4
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_15_c4 (fun u hu => (dir_A_30_12_15_ok4.1 u hu).1) dir_A_30_12_15_c0 (fun u hu => (dir_A_30_12_15_ok0.1 u hu).1) dir_A_30_12_15_x_0_4 x hx y h4
  rcases List.mem_append.mp hrest4 with h5 | hrest5
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_15_c5 (fun u hu => (dir_A_30_12_15_ok5.1 u hu).1) dir_A_30_12_15_c0 (fun u hu => (dir_A_30_12_15_ok0.1 u hu).1) dir_A_30_12_15_x_0_5 x hx y h5
  rcases List.mem_append.mp hrest5 with h6 | hrest6
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_15_c6 (fun u hu => (dir_A_30_12_15_ok6.1 u hu).1) dir_A_30_12_15_c0 (fun u hu => (dir_A_30_12_15_ok0.1 u hu).1) dir_A_30_12_15_x_0_6 x hx y h6
  rcases List.mem_append.mp hrest6 with h7 | hrest7
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_15_c7 (fun u hu => (dir_A_30_12_15_ok7.1 u hu).1) dir_A_30_12_15_c0 (fun u hu => (dir_A_30_12_15_ok0.1 u hu).1) dir_A_30_12_15_x_0_7 x hx y h7
  rcases List.mem_append.mp hrest7 with h8 | hrest8
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_15_c8 (fun u hu => (dir_A_30_12_15_ok8.1 u hu).1) dir_A_30_12_15_c0 (fun u hu => (dir_A_30_12_15_ok0.1 u hu).1) dir_A_30_12_15_x_0_8 x hx y h8
  exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_15_c9 (fun u hu => (dir_A_30_12_15_ok9.1 u hu).1) dir_A_30_12_15_c0 (fun u hu => (dir_A_30_12_15_ok0.1 u hu).1) dir_A_30_12_15_x_0_9 x hx y hrest8
theorem dir_A_30_12_15_sok0 : IsConstantWeightCode 30 12 15 dir_A_30_12_15_s0 :=
  code_append_sound 30 12 15 dir_A_30_12_15_c0 dir_A_30_12_15_s1 dir_A_30_12_15_ok0 dir_A_30_12_15_sok1 dir_A_30_12_15_xs_0

def code_A_30_12_15 : List Nat := dir_A_30_12_15_s0

theorem world_record_A_30_12_15 :
    ∃ C : List Nat, IsConstantWeightCode 30 12 15 C ∧ C.length = 309 ∧ 309 > 304 := by
  refine ⟨code_A_30_12_15, dir_A_30_12_15_sok0, rfl, by decide⟩


-- ============================================================
-- Record: A(30, 12, 14) >= 290 (beats 289, Brouwer=289)
-- ============================================================

def dir_A_30_12_14_c0 : List Nat :=
[
  0x048fe1d2, 0x2889eacc, 0x2e82f494, 0x2a8f1f04, 0x0284ff8a, 0x058c9b36, 0x2f818e70, 0x2b8c65e0,
  0x0387856e, 0x2c05bc2e, 0x280857be, 0x2e0349e6, 0x2a0ea276, 0x2d06c6ca, 0x290b2d5a, 0x070bd38c,
  0x2b0dd892, 0x3cccc432, 0x14c724bc, 0x38c12fa2, 0x10cacf2c, 0x16c1d174, 0x12cc3ae4, 0x15c45e58,
  0x39c25546, 0x11c9b5c8, 0x17c2ab90, 0x3bc4a08e, 0x3c4d7940, 0x144699ce, 0x104b725e, 0x3e4b8c88
]

theorem dir_A_30_12_14_v0 : checkValidList 30 14 dir_A_30_12_14_c0 = true := rfl
theorem dir_A_30_12_14_p0 : checkPairs 12 dir_A_30_12_14_c0 = true := rfl
theorem dir_A_30_12_14_ok0 : IsConstantWeightCode 30 12 14 dir_A_30_12_14_c0 :=
  direct_chunk_sound 30 12 14 (by decide) (by decide) dir_A_30_12_14_c0 dir_A_30_12_14_v0 dir_A_30_12_14_p0

def dir_A_30_12_14_c1 : List Nat :=
[
  0x3a466718, 0x124d8796, 0x3d4e03a4, 0x1545e32a, 0x3943e834, 0x174316e2, 0x1ca398b2, 0x34a8783c,
  0x18ae7322, 0x30a593ac, 0x1aa886ea, 0x32a36664, 0x1da0e256, 0x35ab02d8, 0x19ad09c6, 0x31a6e948,
  0x3429c54e, 0x182fce50, 0x30242ede, 0x362f3086, 0x1a293b98, 0x3222db16, 0x1d215f24, 0x192cb4b4,
  0x3127543a, 0x372c4a62, 0x1b2a417c, 0x3321a1f2, 0x24e0bd52, 0x08e6b64c, 0x20ed56c2, 0x0eeda814
]

theorem dir_A_30_12_14_v1 : checkValidList 30 14 dir_A_30_12_14_c1 = true := rfl
theorem dir_A_30_12_14_p1 : checkPairs 12 dir_A_30_12_14_c1 = true := rfl
theorem dir_A_30_12_14_ok1 : IsConstantWeightCode 30 12 14 dir_A_30_12_14_c1 :=
  direct_chunk_sound 30 12 14 (by decide) (by decide) dir_A_30_12_14_c1 dir_A_30_12_14_v1 dir_A_30_12_14_p1

def dir_A_30_12_14_c2 : List Nat :=
[
  0x26e6489a, 0x22eba30a, 0x0de82738, 0x09e5cca8, 0x21ee2c26, 0x0be33960, 0x0c6ae0ae, 0x08670b3e,
  0x206cebb0, 0x0e6c1566, 0x226a1e78, 0x0d699a4a, 0x25627ac4, 0x096471da, 0x216f9154, 0x27648f0c,
  0x2369649c, 0x0c9436f2, 0x0899dd62, 0x20923dec, 0x0e92c33a, 0x269923b4, 0x0a9f28aa, 0x0d974c16,
  0x259cac98, 0x099aa786, 0x279a5950, 0x0b9c524e, 0x2397b2c0, 0x241e6b0e, 0x0e137e48, 0x26189ec6
]

theorem dir_A_30_12_14_v2 : checkValidList 30 14 dir_A_30_12_14_c2 = true := rfl
theorem dir_A_30_12_14_p2 : checkPairs 12 dir_A_30_12_14_c2 = true := rfl
theorem dir_A_30_12_14_ok2 : IsConstantWeightCode 30 12 14 dir_A_30_12_14_c2 :=
  direct_chunk_sound 30 12 14 (by decide) (by decide) dir_A_30_12_14_c2 dir_A_30_12_14_v2 dir_A_30_12_14_p2

def dir_A_30_12_14_c3 : List Nat :=
[
  0x0a1e95d8, 0x22157556, 0x0d16f164, 0x251d11ea, 0x091b1af4, 0x2110fa7a, 0x271be422, 0x23160fb2,
  0x34d71312, 0x30daf882, 0x1eda0654, 0x32dc0d4a, 0x19d262e8, 0x31d98266, 0x1bd49720, 0x3456ae60,
  0x1850a57e, 0x305b45f0, 0x36505ba8, 0x1a5650b6, 0x325db038, 0x1d5e340a, 0x3555d484, 0x31583f14,
  0x1f58c1c2, 0x3753214c, 0x1b552a52, 0x14b84f92, 0x38be448c, 0x3ab8b144, 0x12b351ca, 0x3fb62030
]

theorem dir_A_30_12_14_v3 : checkValidList 30 14 dir_A_30_12_14_c3 = true := rfl
theorem dir_A_30_12_14_p3 : checkPairs 12 dir_A_30_12_14_c3 = true := rfl
theorem dir_A_30_12_14_ok3 : IsConstantWeightCode 30 12 14 dir_A_30_12_14_c3 :=
  direct_chunk_sound 30 12 14 (by decide) (by decide) dir_A_30_12_14_c3 dir_A_30_12_14_v3 dir_A_30_12_14_p3

def dir_A_30_12_14_c4 : List Nat :=
[
  0x13b02b2e, 0x3c32126e, 0x1439f2e0, 0x163f0728, 0x3a390c36, 0x1232ecb8, 0x3d31688a, 0x393c831a,
  0x11376394, 0x1331965c, 0x04f08afc, 0x28f681e2, 0x00fd616c, 0x2af0742a, 0x02fb94a4, 0x2df81096,
  0x05f3f018, 0x01fe1b88, 0x07f505d0, 0x03f8ee40, 0x2c7ad700, 0x0471378e, 0x28773c90, 0x007cdc1e,
  0x2e7c22c8, 0x0677c246, 0x2a71c958, 0x027a29d6, 0x05724d6a, 0x29744674, 0x0774b8a2, 0x03795332
]

theorem dir_A_30_12_14_v4 : checkValidList 30 14 dir_A_30_12_14_c4 = true := rfl
theorem dir_A_30_12_14_p4 : checkPairs 12 dir_A_30_12_14_c4 = true := rfl
theorem dir_A_30_12_14_ok4 : IsConstantWeightCode 30 12 14 dir_A_30_12_14_c4 :=
  direct_chunk_sound 30 12 14 (by decide) (by decide) dir_A_30_12_14_c4 dir_A_30_12_14_v4 dir_A_30_12_14_p4

def dir_A_30_12_14_c5 : List Nat :=
[
  0x2dd40a2b, 0x00d17bd1, 0x02d78e19, 0x06da6589, 0x2ed18507, 0x0153bc47, 0x29585cc9, 0x0355498f,
  0x2b5ea901, 0x0758a21f, 0x2f534291, 0x285b262d, 0x045d2d33, 0x0256336b, 0x2e503875, 0x119ac45b,
  0x399124d5, 0x139c3193, 0x1791da03, 0x38925e31, 0x1494552f, 0x1692a0e7, 0x3e994069, 0x111b7929,
  0x391099a7, 0x151692b9, 0x131d8ce1, 0x17106771, 0x3813e343, 0x1415e85d, 0x3c1e08d3, 0x121ef605
]

theorem dir_A_30_12_14_v5 : checkValidList 30 14 dir_A_30_12_14_c5 = true := rfl
theorem dir_A_30_12_14_p5 : checkPairs 12 dir_A_30_12_14_c5 = true := rfl
theorem dir_A_30_12_14_ok5 : IsConstantWeightCode 30 12 14 dir_A_30_12_14_c5 :=
  direct_chunk_sound 30 12 14 (by decide) (by decide) dir_A_30_12_14_c5 dir_A_30_12_14_v5 dir_A_30_12_14_p5

def dir_A_30_12_14_c6 : List Nat :=
[
  0x3a15168b, 0x16131d95, 0x18fd02b1, 0x1cf0e921, 0x317425a9, 0x3372d061, 0x1c715453, 0x1f22268d,
  0x1a7a4a0b, 0x367c4115, 0x25b0b625, 0x0bb048f3, 0x20be2751, 0x24b3ccc1, 0x0cb82c4f, 0x22b8d299,
  0x0ab33217, 0x26b53909, 0x213ce0c7, 0x25310b57, 0x233a150f, 0x0b31f581, 0x0f3c1e11, 0x203f9a23,
  0x08347aad, 0x243271b3, 0x0c39913d, 0x0a328f65, 0x2634847b, 0x21c2369b, 0x09c9d615, 0x0dc43d85
]

theorem dir_A_30_12_14_v6 : checkValidList 30 14 dir_A_30_12_14_c6 = true := rfl
theorem dir_A_30_12_14_p6 : checkPairs 12 dir_A_30_12_14_c6 = true := rfl
theorem dir_A_30_12_14_ok6 : IsConstantWeightCode 30 12 14 dir_A_30_12_14_c6 :=
  direct_chunk_sound 30 12 14 (by decide) (by decide) dir_A_30_12_14_c6 dir_A_30_12_14_v6 dir_A_30_12_14_p6

def dir_A_30_12_14_c7 : List Nat :=
[
  0x23c4c353, 0x27c928c3, 0x0fc2c84d, 0x20c14c7f, 0x08caacf1, 0x0cc74761, 0x0acc5939, 0x26ca5227,
  0x0ec1b2a9, 0x21438be9, 0x09486b67, 0x254e6079, 0x0d4580f7, 0x23457e21, 0x274895b1, 0x244d1a9d,
  0x0c46fa13, 0x0a4de44b, 0x0e400fdb, 0x1981137b, 0x35871865, 0x338c063d, 0x1f8a0d23, 0x1882699f,
  0x1c8f820f, 0x1a849c57, 0x36829749, 0x310b4e87, 0x3506a517, 0x1d0d4599, 0x1b065bc1, 0x370050df
]

theorem dir_A_30_12_14_v7 : checkValidList 30 14 dir_A_30_12_14_c7 = true := rfl
theorem dir_A_30_12_14_p7 : checkPairs 12 dir_A_30_12_14_c7 = true := rfl
theorem dir_A_30_12_14_ok7 : IsConstantWeightCode 30 12 14 dir_A_30_12_14_c7 :=
  direct_chunk_sound 30 12 14 (by decide) (by decide) dir_A_30_12_14_c7 dir_A_30_12_14_v7 dir_A_30_12_14_p7

def dir_A_30_12_14_c8 : List Nat :=
[
  0x1f0bb051, 0x1803d4ed, 0x320ec1ab, 0x36032a3b, 0x1e08cab5, 0x15e844e5, 0x10e6d591, 0x14eb3e01,
  0x3d621919, 0x3b690741, 0x106768e3, 0x386c886d, 0x146a8373, 0x12619d2b, 0x01ad6a1b, 0x29a68a95,
  0x2dab6105, 0x07a67443, 0x00ae10ff, 0x28a5f071, 0x2ca81be1, 0x02a8e537, 0x2aa305b9, 0x06a50ea7,
  0x012cd769, 0x05213cf9, 0x2b21c22f, 0x0727c931, 0x002fad8d, 0x2c29a693, 0x2a22b8cb, 0x0624b3d5
]

theorem dir_A_30_12_14_v8 : checkValidList 30 14 dir_A_30_12_14_c8 = true := rfl
theorem dir_A_30_12_14_p8 : checkPairs 12 dir_A_30_12_14_c8 = true := rfl
theorem dir_A_30_12_14_ok8 : IsConstantWeightCode 30 12 14 dir_A_30_12_14_c8 :=
  direct_chunk_sound 30 12 14 (by decide) (by decide) dir_A_30_12_14_c8 dir_A_30_12_14_v8 dir_A_30_12_14_p8

def dir_A_30_12_14_c9 : List Nat :=
[
  0x3240edc5, 0x3073809f
]

theorem dir_A_30_12_14_v9 : checkValidList 30 14 dir_A_30_12_14_c9 = true := rfl
theorem dir_A_30_12_14_p9 : checkPairs 12 dir_A_30_12_14_c9 = true := rfl
theorem dir_A_30_12_14_ok9 : IsConstantWeightCode 30 12 14 dir_A_30_12_14_c9 :=
  direct_chunk_sound 30 12 14 (by decide) (by decide) dir_A_30_12_14_c9 dir_A_30_12_14_v9 dir_A_30_12_14_p9

theorem dir_A_30_12_14_x_0_1 : checkCross 12 dir_A_30_12_14_c1 dir_A_30_12_14_c0 = true := rfl
theorem dir_A_30_12_14_x_0_2 : checkCross 12 dir_A_30_12_14_c2 dir_A_30_12_14_c0 = true := rfl
theorem dir_A_30_12_14_x_0_3 : checkCross 12 dir_A_30_12_14_c3 dir_A_30_12_14_c0 = true := rfl
theorem dir_A_30_12_14_x_0_4 : checkCross 12 dir_A_30_12_14_c4 dir_A_30_12_14_c0 = true := rfl
theorem dir_A_30_12_14_x_0_5 : checkCross 12 dir_A_30_12_14_c5 dir_A_30_12_14_c0 = true := rfl
theorem dir_A_30_12_14_x_0_6 : checkCross 12 dir_A_30_12_14_c6 dir_A_30_12_14_c0 = true := rfl
theorem dir_A_30_12_14_x_0_7 : checkCross 12 dir_A_30_12_14_c7 dir_A_30_12_14_c0 = true := rfl
theorem dir_A_30_12_14_x_0_8 : checkCross 12 dir_A_30_12_14_c8 dir_A_30_12_14_c0 = true := rfl
theorem dir_A_30_12_14_x_0_9 : checkCross 12 dir_A_30_12_14_c9 dir_A_30_12_14_c0 = true := rfl
theorem dir_A_30_12_14_x_1_2 : checkCross 12 dir_A_30_12_14_c2 dir_A_30_12_14_c1 = true := rfl
theorem dir_A_30_12_14_x_1_3 : checkCross 12 dir_A_30_12_14_c3 dir_A_30_12_14_c1 = true := rfl
theorem dir_A_30_12_14_x_1_4 : checkCross 12 dir_A_30_12_14_c4 dir_A_30_12_14_c1 = true := rfl
theorem dir_A_30_12_14_x_1_5 : checkCross 12 dir_A_30_12_14_c5 dir_A_30_12_14_c1 = true := rfl
theorem dir_A_30_12_14_x_1_6 : checkCross 12 dir_A_30_12_14_c6 dir_A_30_12_14_c1 = true := rfl
theorem dir_A_30_12_14_x_1_7 : checkCross 12 dir_A_30_12_14_c7 dir_A_30_12_14_c1 = true := rfl
theorem dir_A_30_12_14_x_1_8 : checkCross 12 dir_A_30_12_14_c8 dir_A_30_12_14_c1 = true := rfl
theorem dir_A_30_12_14_x_1_9 : checkCross 12 dir_A_30_12_14_c9 dir_A_30_12_14_c1 = true := rfl
theorem dir_A_30_12_14_x_2_3 : checkCross 12 dir_A_30_12_14_c3 dir_A_30_12_14_c2 = true := rfl
theorem dir_A_30_12_14_x_2_4 : checkCross 12 dir_A_30_12_14_c4 dir_A_30_12_14_c2 = true := rfl
theorem dir_A_30_12_14_x_2_5 : checkCross 12 dir_A_30_12_14_c5 dir_A_30_12_14_c2 = true := rfl
theorem dir_A_30_12_14_x_2_6 : checkCross 12 dir_A_30_12_14_c6 dir_A_30_12_14_c2 = true := rfl
theorem dir_A_30_12_14_x_2_7 : checkCross 12 dir_A_30_12_14_c7 dir_A_30_12_14_c2 = true := rfl
theorem dir_A_30_12_14_x_2_8 : checkCross 12 dir_A_30_12_14_c8 dir_A_30_12_14_c2 = true := rfl
theorem dir_A_30_12_14_x_2_9 : checkCross 12 dir_A_30_12_14_c9 dir_A_30_12_14_c2 = true := rfl
theorem dir_A_30_12_14_x_3_4 : checkCross 12 dir_A_30_12_14_c4 dir_A_30_12_14_c3 = true := rfl
theorem dir_A_30_12_14_x_3_5 : checkCross 12 dir_A_30_12_14_c5 dir_A_30_12_14_c3 = true := rfl
theorem dir_A_30_12_14_x_3_6 : checkCross 12 dir_A_30_12_14_c6 dir_A_30_12_14_c3 = true := rfl
theorem dir_A_30_12_14_x_3_7 : checkCross 12 dir_A_30_12_14_c7 dir_A_30_12_14_c3 = true := rfl
theorem dir_A_30_12_14_x_3_8 : checkCross 12 dir_A_30_12_14_c8 dir_A_30_12_14_c3 = true := rfl
theorem dir_A_30_12_14_x_3_9 : checkCross 12 dir_A_30_12_14_c9 dir_A_30_12_14_c3 = true := rfl
theorem dir_A_30_12_14_x_4_5 : checkCross 12 dir_A_30_12_14_c5 dir_A_30_12_14_c4 = true := rfl
theorem dir_A_30_12_14_x_4_6 : checkCross 12 dir_A_30_12_14_c6 dir_A_30_12_14_c4 = true := rfl
theorem dir_A_30_12_14_x_4_7 : checkCross 12 dir_A_30_12_14_c7 dir_A_30_12_14_c4 = true := rfl
theorem dir_A_30_12_14_x_4_8 : checkCross 12 dir_A_30_12_14_c8 dir_A_30_12_14_c4 = true := rfl
theorem dir_A_30_12_14_x_4_9 : checkCross 12 dir_A_30_12_14_c9 dir_A_30_12_14_c4 = true := rfl
theorem dir_A_30_12_14_x_5_6 : checkCross 12 dir_A_30_12_14_c6 dir_A_30_12_14_c5 = true := rfl
theorem dir_A_30_12_14_x_5_7 : checkCross 12 dir_A_30_12_14_c7 dir_A_30_12_14_c5 = true := rfl
theorem dir_A_30_12_14_x_5_8 : checkCross 12 dir_A_30_12_14_c8 dir_A_30_12_14_c5 = true := rfl
theorem dir_A_30_12_14_x_5_9 : checkCross 12 dir_A_30_12_14_c9 dir_A_30_12_14_c5 = true := rfl
theorem dir_A_30_12_14_x_6_7 : checkCross 12 dir_A_30_12_14_c7 dir_A_30_12_14_c6 = true := rfl
theorem dir_A_30_12_14_x_6_8 : checkCross 12 dir_A_30_12_14_c8 dir_A_30_12_14_c6 = true := rfl
theorem dir_A_30_12_14_x_6_9 : checkCross 12 dir_A_30_12_14_c9 dir_A_30_12_14_c6 = true := rfl
theorem dir_A_30_12_14_x_7_8 : checkCross 12 dir_A_30_12_14_c8 dir_A_30_12_14_c7 = true := rfl
theorem dir_A_30_12_14_x_7_9 : checkCross 12 dir_A_30_12_14_c9 dir_A_30_12_14_c7 = true := rfl
theorem dir_A_30_12_14_x_8_9 : checkCross 12 dir_A_30_12_14_c9 dir_A_30_12_14_c8 = true := rfl

def dir_A_30_12_14_s9 : List Nat := dir_A_30_12_14_c9
theorem dir_A_30_12_14_sok9 : IsConstantWeightCode 30 12 14 dir_A_30_12_14_s9 := dir_A_30_12_14_ok9
def dir_A_30_12_14_s8 : List Nat := dir_A_30_12_14_c8 ++ dir_A_30_12_14_s9
theorem dir_A_30_12_14_xs_8 : ∀ x ∈ dir_A_30_12_14_c8, ∀ y ∈ dir_A_30_12_14_s9, x ≠ y ∧ 12 ≤ hammingDistN 30 x y := by
  intro x hx y hy
  exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_14_c9 (fun u hu => (dir_A_30_12_14_ok9.1 u hu).1) dir_A_30_12_14_c8 (fun u hu => (dir_A_30_12_14_ok8.1 u hu).1) dir_A_30_12_14_x_8_9 x hx y hy
theorem dir_A_30_12_14_sok8 : IsConstantWeightCode 30 12 14 dir_A_30_12_14_s8 :=
  code_append_sound 30 12 14 dir_A_30_12_14_c8 dir_A_30_12_14_s9 dir_A_30_12_14_ok8 dir_A_30_12_14_sok9 dir_A_30_12_14_xs_8

def dir_A_30_12_14_s7 : List Nat := dir_A_30_12_14_c7 ++ dir_A_30_12_14_s8
theorem dir_A_30_12_14_xs_7 : ∀ x ∈ dir_A_30_12_14_c7, ∀ y ∈ dir_A_30_12_14_s8, x ≠ y ∧ 12 ≤ hammingDistN 30 x y := by
  intro x hx y hy
  rcases List.mem_append.mp hy with h8 | hrest8
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_14_c8 (fun u hu => (dir_A_30_12_14_ok8.1 u hu).1) dir_A_30_12_14_c7 (fun u hu => (dir_A_30_12_14_ok7.1 u hu).1) dir_A_30_12_14_x_7_8 x hx y h8
  exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_14_c9 (fun u hu => (dir_A_30_12_14_ok9.1 u hu).1) dir_A_30_12_14_c7 (fun u hu => (dir_A_30_12_14_ok7.1 u hu).1) dir_A_30_12_14_x_7_9 x hx y hrest8
theorem dir_A_30_12_14_sok7 : IsConstantWeightCode 30 12 14 dir_A_30_12_14_s7 :=
  code_append_sound 30 12 14 dir_A_30_12_14_c7 dir_A_30_12_14_s8 dir_A_30_12_14_ok7 dir_A_30_12_14_sok8 dir_A_30_12_14_xs_7

def dir_A_30_12_14_s6 : List Nat := dir_A_30_12_14_c6 ++ dir_A_30_12_14_s7
theorem dir_A_30_12_14_xs_6 : ∀ x ∈ dir_A_30_12_14_c6, ∀ y ∈ dir_A_30_12_14_s7, x ≠ y ∧ 12 ≤ hammingDistN 30 x y := by
  intro x hx y hy
  rcases List.mem_append.mp hy with h7 | hrest7
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_14_c7 (fun u hu => (dir_A_30_12_14_ok7.1 u hu).1) dir_A_30_12_14_c6 (fun u hu => (dir_A_30_12_14_ok6.1 u hu).1) dir_A_30_12_14_x_6_7 x hx y h7
  rcases List.mem_append.mp hrest7 with h8 | hrest8
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_14_c8 (fun u hu => (dir_A_30_12_14_ok8.1 u hu).1) dir_A_30_12_14_c6 (fun u hu => (dir_A_30_12_14_ok6.1 u hu).1) dir_A_30_12_14_x_6_8 x hx y h8
  exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_14_c9 (fun u hu => (dir_A_30_12_14_ok9.1 u hu).1) dir_A_30_12_14_c6 (fun u hu => (dir_A_30_12_14_ok6.1 u hu).1) dir_A_30_12_14_x_6_9 x hx y hrest8
theorem dir_A_30_12_14_sok6 : IsConstantWeightCode 30 12 14 dir_A_30_12_14_s6 :=
  code_append_sound 30 12 14 dir_A_30_12_14_c6 dir_A_30_12_14_s7 dir_A_30_12_14_ok6 dir_A_30_12_14_sok7 dir_A_30_12_14_xs_6

def dir_A_30_12_14_s5 : List Nat := dir_A_30_12_14_c5 ++ dir_A_30_12_14_s6
theorem dir_A_30_12_14_xs_5 : ∀ x ∈ dir_A_30_12_14_c5, ∀ y ∈ dir_A_30_12_14_s6, x ≠ y ∧ 12 ≤ hammingDistN 30 x y := by
  intro x hx y hy
  rcases List.mem_append.mp hy with h6 | hrest6
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_14_c6 (fun u hu => (dir_A_30_12_14_ok6.1 u hu).1) dir_A_30_12_14_c5 (fun u hu => (dir_A_30_12_14_ok5.1 u hu).1) dir_A_30_12_14_x_5_6 x hx y h6
  rcases List.mem_append.mp hrest6 with h7 | hrest7
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_14_c7 (fun u hu => (dir_A_30_12_14_ok7.1 u hu).1) dir_A_30_12_14_c5 (fun u hu => (dir_A_30_12_14_ok5.1 u hu).1) dir_A_30_12_14_x_5_7 x hx y h7
  rcases List.mem_append.mp hrest7 with h8 | hrest8
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_14_c8 (fun u hu => (dir_A_30_12_14_ok8.1 u hu).1) dir_A_30_12_14_c5 (fun u hu => (dir_A_30_12_14_ok5.1 u hu).1) dir_A_30_12_14_x_5_8 x hx y h8
  exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_14_c9 (fun u hu => (dir_A_30_12_14_ok9.1 u hu).1) dir_A_30_12_14_c5 (fun u hu => (dir_A_30_12_14_ok5.1 u hu).1) dir_A_30_12_14_x_5_9 x hx y hrest8
theorem dir_A_30_12_14_sok5 : IsConstantWeightCode 30 12 14 dir_A_30_12_14_s5 :=
  code_append_sound 30 12 14 dir_A_30_12_14_c5 dir_A_30_12_14_s6 dir_A_30_12_14_ok5 dir_A_30_12_14_sok6 dir_A_30_12_14_xs_5

def dir_A_30_12_14_s4 : List Nat := dir_A_30_12_14_c4 ++ dir_A_30_12_14_s5
theorem dir_A_30_12_14_xs_4 : ∀ x ∈ dir_A_30_12_14_c4, ∀ y ∈ dir_A_30_12_14_s5, x ≠ y ∧ 12 ≤ hammingDistN 30 x y := by
  intro x hx y hy
  rcases List.mem_append.mp hy with h5 | hrest5
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_14_c5 (fun u hu => (dir_A_30_12_14_ok5.1 u hu).1) dir_A_30_12_14_c4 (fun u hu => (dir_A_30_12_14_ok4.1 u hu).1) dir_A_30_12_14_x_4_5 x hx y h5
  rcases List.mem_append.mp hrest5 with h6 | hrest6
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_14_c6 (fun u hu => (dir_A_30_12_14_ok6.1 u hu).1) dir_A_30_12_14_c4 (fun u hu => (dir_A_30_12_14_ok4.1 u hu).1) dir_A_30_12_14_x_4_6 x hx y h6
  rcases List.mem_append.mp hrest6 with h7 | hrest7
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_14_c7 (fun u hu => (dir_A_30_12_14_ok7.1 u hu).1) dir_A_30_12_14_c4 (fun u hu => (dir_A_30_12_14_ok4.1 u hu).1) dir_A_30_12_14_x_4_7 x hx y h7
  rcases List.mem_append.mp hrest7 with h8 | hrest8
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_14_c8 (fun u hu => (dir_A_30_12_14_ok8.1 u hu).1) dir_A_30_12_14_c4 (fun u hu => (dir_A_30_12_14_ok4.1 u hu).1) dir_A_30_12_14_x_4_8 x hx y h8
  exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_14_c9 (fun u hu => (dir_A_30_12_14_ok9.1 u hu).1) dir_A_30_12_14_c4 (fun u hu => (dir_A_30_12_14_ok4.1 u hu).1) dir_A_30_12_14_x_4_9 x hx y hrest8
theorem dir_A_30_12_14_sok4 : IsConstantWeightCode 30 12 14 dir_A_30_12_14_s4 :=
  code_append_sound 30 12 14 dir_A_30_12_14_c4 dir_A_30_12_14_s5 dir_A_30_12_14_ok4 dir_A_30_12_14_sok5 dir_A_30_12_14_xs_4

def dir_A_30_12_14_s3 : List Nat := dir_A_30_12_14_c3 ++ dir_A_30_12_14_s4
theorem dir_A_30_12_14_xs_3 : ∀ x ∈ dir_A_30_12_14_c3, ∀ y ∈ dir_A_30_12_14_s4, x ≠ y ∧ 12 ≤ hammingDistN 30 x y := by
  intro x hx y hy
  rcases List.mem_append.mp hy with h4 | hrest4
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_14_c4 (fun u hu => (dir_A_30_12_14_ok4.1 u hu).1) dir_A_30_12_14_c3 (fun u hu => (dir_A_30_12_14_ok3.1 u hu).1) dir_A_30_12_14_x_3_4 x hx y h4
  rcases List.mem_append.mp hrest4 with h5 | hrest5
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_14_c5 (fun u hu => (dir_A_30_12_14_ok5.1 u hu).1) dir_A_30_12_14_c3 (fun u hu => (dir_A_30_12_14_ok3.1 u hu).1) dir_A_30_12_14_x_3_5 x hx y h5
  rcases List.mem_append.mp hrest5 with h6 | hrest6
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_14_c6 (fun u hu => (dir_A_30_12_14_ok6.1 u hu).1) dir_A_30_12_14_c3 (fun u hu => (dir_A_30_12_14_ok3.1 u hu).1) dir_A_30_12_14_x_3_6 x hx y h6
  rcases List.mem_append.mp hrest6 with h7 | hrest7
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_14_c7 (fun u hu => (dir_A_30_12_14_ok7.1 u hu).1) dir_A_30_12_14_c3 (fun u hu => (dir_A_30_12_14_ok3.1 u hu).1) dir_A_30_12_14_x_3_7 x hx y h7
  rcases List.mem_append.mp hrest7 with h8 | hrest8
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_14_c8 (fun u hu => (dir_A_30_12_14_ok8.1 u hu).1) dir_A_30_12_14_c3 (fun u hu => (dir_A_30_12_14_ok3.1 u hu).1) dir_A_30_12_14_x_3_8 x hx y h8
  exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_14_c9 (fun u hu => (dir_A_30_12_14_ok9.1 u hu).1) dir_A_30_12_14_c3 (fun u hu => (dir_A_30_12_14_ok3.1 u hu).1) dir_A_30_12_14_x_3_9 x hx y hrest8
theorem dir_A_30_12_14_sok3 : IsConstantWeightCode 30 12 14 dir_A_30_12_14_s3 :=
  code_append_sound 30 12 14 dir_A_30_12_14_c3 dir_A_30_12_14_s4 dir_A_30_12_14_ok3 dir_A_30_12_14_sok4 dir_A_30_12_14_xs_3

def dir_A_30_12_14_s2 : List Nat := dir_A_30_12_14_c2 ++ dir_A_30_12_14_s3
theorem dir_A_30_12_14_xs_2 : ∀ x ∈ dir_A_30_12_14_c2, ∀ y ∈ dir_A_30_12_14_s3, x ≠ y ∧ 12 ≤ hammingDistN 30 x y := by
  intro x hx y hy
  rcases List.mem_append.mp hy with h3 | hrest3
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_14_c3 (fun u hu => (dir_A_30_12_14_ok3.1 u hu).1) dir_A_30_12_14_c2 (fun u hu => (dir_A_30_12_14_ok2.1 u hu).1) dir_A_30_12_14_x_2_3 x hx y h3
  rcases List.mem_append.mp hrest3 with h4 | hrest4
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_14_c4 (fun u hu => (dir_A_30_12_14_ok4.1 u hu).1) dir_A_30_12_14_c2 (fun u hu => (dir_A_30_12_14_ok2.1 u hu).1) dir_A_30_12_14_x_2_4 x hx y h4
  rcases List.mem_append.mp hrest4 with h5 | hrest5
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_14_c5 (fun u hu => (dir_A_30_12_14_ok5.1 u hu).1) dir_A_30_12_14_c2 (fun u hu => (dir_A_30_12_14_ok2.1 u hu).1) dir_A_30_12_14_x_2_5 x hx y h5
  rcases List.mem_append.mp hrest5 with h6 | hrest6
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_14_c6 (fun u hu => (dir_A_30_12_14_ok6.1 u hu).1) dir_A_30_12_14_c2 (fun u hu => (dir_A_30_12_14_ok2.1 u hu).1) dir_A_30_12_14_x_2_6 x hx y h6
  rcases List.mem_append.mp hrest6 with h7 | hrest7
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_14_c7 (fun u hu => (dir_A_30_12_14_ok7.1 u hu).1) dir_A_30_12_14_c2 (fun u hu => (dir_A_30_12_14_ok2.1 u hu).1) dir_A_30_12_14_x_2_7 x hx y h7
  rcases List.mem_append.mp hrest7 with h8 | hrest8
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_14_c8 (fun u hu => (dir_A_30_12_14_ok8.1 u hu).1) dir_A_30_12_14_c2 (fun u hu => (dir_A_30_12_14_ok2.1 u hu).1) dir_A_30_12_14_x_2_8 x hx y h8
  exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_14_c9 (fun u hu => (dir_A_30_12_14_ok9.1 u hu).1) dir_A_30_12_14_c2 (fun u hu => (dir_A_30_12_14_ok2.1 u hu).1) dir_A_30_12_14_x_2_9 x hx y hrest8
theorem dir_A_30_12_14_sok2 : IsConstantWeightCode 30 12 14 dir_A_30_12_14_s2 :=
  code_append_sound 30 12 14 dir_A_30_12_14_c2 dir_A_30_12_14_s3 dir_A_30_12_14_ok2 dir_A_30_12_14_sok3 dir_A_30_12_14_xs_2

def dir_A_30_12_14_s1 : List Nat := dir_A_30_12_14_c1 ++ dir_A_30_12_14_s2
theorem dir_A_30_12_14_xs_1 : ∀ x ∈ dir_A_30_12_14_c1, ∀ y ∈ dir_A_30_12_14_s2, x ≠ y ∧ 12 ≤ hammingDistN 30 x y := by
  intro x hx y hy
  rcases List.mem_append.mp hy with h2 | hrest2
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_14_c2 (fun u hu => (dir_A_30_12_14_ok2.1 u hu).1) dir_A_30_12_14_c1 (fun u hu => (dir_A_30_12_14_ok1.1 u hu).1) dir_A_30_12_14_x_1_2 x hx y h2
  rcases List.mem_append.mp hrest2 with h3 | hrest3
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_14_c3 (fun u hu => (dir_A_30_12_14_ok3.1 u hu).1) dir_A_30_12_14_c1 (fun u hu => (dir_A_30_12_14_ok1.1 u hu).1) dir_A_30_12_14_x_1_3 x hx y h3
  rcases List.mem_append.mp hrest3 with h4 | hrest4
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_14_c4 (fun u hu => (dir_A_30_12_14_ok4.1 u hu).1) dir_A_30_12_14_c1 (fun u hu => (dir_A_30_12_14_ok1.1 u hu).1) dir_A_30_12_14_x_1_4 x hx y h4
  rcases List.mem_append.mp hrest4 with h5 | hrest5
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_14_c5 (fun u hu => (dir_A_30_12_14_ok5.1 u hu).1) dir_A_30_12_14_c1 (fun u hu => (dir_A_30_12_14_ok1.1 u hu).1) dir_A_30_12_14_x_1_5 x hx y h5
  rcases List.mem_append.mp hrest5 with h6 | hrest6
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_14_c6 (fun u hu => (dir_A_30_12_14_ok6.1 u hu).1) dir_A_30_12_14_c1 (fun u hu => (dir_A_30_12_14_ok1.1 u hu).1) dir_A_30_12_14_x_1_6 x hx y h6
  rcases List.mem_append.mp hrest6 with h7 | hrest7
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_14_c7 (fun u hu => (dir_A_30_12_14_ok7.1 u hu).1) dir_A_30_12_14_c1 (fun u hu => (dir_A_30_12_14_ok1.1 u hu).1) dir_A_30_12_14_x_1_7 x hx y h7
  rcases List.mem_append.mp hrest7 with h8 | hrest8
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_14_c8 (fun u hu => (dir_A_30_12_14_ok8.1 u hu).1) dir_A_30_12_14_c1 (fun u hu => (dir_A_30_12_14_ok1.1 u hu).1) dir_A_30_12_14_x_1_8 x hx y h8
  exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_14_c9 (fun u hu => (dir_A_30_12_14_ok9.1 u hu).1) dir_A_30_12_14_c1 (fun u hu => (dir_A_30_12_14_ok1.1 u hu).1) dir_A_30_12_14_x_1_9 x hx y hrest8
theorem dir_A_30_12_14_sok1 : IsConstantWeightCode 30 12 14 dir_A_30_12_14_s1 :=
  code_append_sound 30 12 14 dir_A_30_12_14_c1 dir_A_30_12_14_s2 dir_A_30_12_14_ok1 dir_A_30_12_14_sok2 dir_A_30_12_14_xs_1

def dir_A_30_12_14_s0 : List Nat := dir_A_30_12_14_c0 ++ dir_A_30_12_14_s1
theorem dir_A_30_12_14_xs_0 : ∀ x ∈ dir_A_30_12_14_c0, ∀ y ∈ dir_A_30_12_14_s1, x ≠ y ∧ 12 ≤ hammingDistN 30 x y := by
  intro x hx y hy
  rcases List.mem_append.mp hy with h1 | hrest1
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_14_c1 (fun u hu => (dir_A_30_12_14_ok1.1 u hu).1) dir_A_30_12_14_c0 (fun u hu => (dir_A_30_12_14_ok0.1 u hu).1) dir_A_30_12_14_x_0_1 x hx y h1
  rcases List.mem_append.mp hrest1 with h2 | hrest2
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_14_c2 (fun u hu => (dir_A_30_12_14_ok2.1 u hu).1) dir_A_30_12_14_c0 (fun u hu => (dir_A_30_12_14_ok0.1 u hu).1) dir_A_30_12_14_x_0_2 x hx y h2
  rcases List.mem_append.mp hrest2 with h3 | hrest3
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_14_c3 (fun u hu => (dir_A_30_12_14_ok3.1 u hu).1) dir_A_30_12_14_c0 (fun u hu => (dir_A_30_12_14_ok0.1 u hu).1) dir_A_30_12_14_x_0_3 x hx y h3
  rcases List.mem_append.mp hrest3 with h4 | hrest4
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_14_c4 (fun u hu => (dir_A_30_12_14_ok4.1 u hu).1) dir_A_30_12_14_c0 (fun u hu => (dir_A_30_12_14_ok0.1 u hu).1) dir_A_30_12_14_x_0_4 x hx y h4
  rcases List.mem_append.mp hrest4 with h5 | hrest5
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_14_c5 (fun u hu => (dir_A_30_12_14_ok5.1 u hu).1) dir_A_30_12_14_c0 (fun u hu => (dir_A_30_12_14_ok0.1 u hu).1) dir_A_30_12_14_x_0_5 x hx y h5
  rcases List.mem_append.mp hrest5 with h6 | hrest6
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_14_c6 (fun u hu => (dir_A_30_12_14_ok6.1 u hu).1) dir_A_30_12_14_c0 (fun u hu => (dir_A_30_12_14_ok0.1 u hu).1) dir_A_30_12_14_x_0_6 x hx y h6
  rcases List.mem_append.mp hrest6 with h7 | hrest7
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_14_c7 (fun u hu => (dir_A_30_12_14_ok7.1 u hu).1) dir_A_30_12_14_c0 (fun u hu => (dir_A_30_12_14_ok0.1 u hu).1) dir_A_30_12_14_x_0_7 x hx y h7
  rcases List.mem_append.mp hrest7 with h8 | hrest8
  · exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_14_c8 (fun u hu => (dir_A_30_12_14_ok8.1 u hu).1) dir_A_30_12_14_c0 (fun u hu => (dir_A_30_12_14_ok0.1 u hu).1) dir_A_30_12_14_x_0_8 x hx y h8
  exact checkCross_sound 30 12 (by decide) (by decide) dir_A_30_12_14_c9 (fun u hu => (dir_A_30_12_14_ok9.1 u hu).1) dir_A_30_12_14_c0 (fun u hu => (dir_A_30_12_14_ok0.1 u hu).1) dir_A_30_12_14_x_0_9 x hx y hrest8
theorem dir_A_30_12_14_sok0 : IsConstantWeightCode 30 12 14 dir_A_30_12_14_s0 :=
  code_append_sound 30 12 14 dir_A_30_12_14_c0 dir_A_30_12_14_s1 dir_A_30_12_14_ok0 dir_A_30_12_14_sok1 dir_A_30_12_14_xs_0

def code_A_30_12_14 : List Nat := dir_A_30_12_14_s0

theorem world_record_A_30_12_14 :
    ∃ C : List Nat, IsConstantWeightCode 30 12 14 C ∧ C.length = 290 ∧ 290 > 289 := by
  refine ⟨code_A_30_12_14, dir_A_30_12_14_sok0, rfl, by decide⟩


-- ============================================================
-- Record: A(32, 12, 11) >= 217 (beats 215, Brouwer=215)
-- ============================================================

def dir_A_32_12_11_c0 : List Nat :=
[
  0x0301abe0, 0xe3503500, 0x0007437c, 0xa001f0b8, 0x01df8018, 0x030e18ac, 0x0051c6a3, 0x01b00717,
  0x183037a0, 0xc00cc5e0, 0x1f3c0060, 0x02b0287c, 0x146180f4, 0x180f9d00, 0x1bd0c300, 0xe18a00d4,
  0xec5600a0, 0x02e606e0, 0x0c31c518, 0x0380c0db, 0x606030e3, 0x600e060f, 0xc07c1814, 0xd68018e0,
  0xa00a3e60, 0xc281c614, 0xcc00fb00, 0x003f70c0, 0x24945491, 0x2498624a, 0x24a48a45, 0x24a89132
]

theorem dir_A_32_12_11_v0 : checkValidList 32 11 dir_A_32_12_11_c0 = true := rfl
theorem dir_A_32_12_11_p0 : checkPairs 12 dir_A_32_12_11_c0 = true := rfl
theorem dir_A_32_12_11_ok0 : IsConstantWeightCode 32 12 11 dir_A_32_12_11_c0 :=
  direct_chunk_sound 32 12 11 (by decide) (by decide) dir_A_32_12_11_c0 dir_A_32_12_11_v0 dir_A_32_12_11_p0

def dir_A_32_12_11_c1 : List Nat :=
[
  0x24c52129, 0x24c90c86, 0x2513118a, 0x25190a31, 0x25224c52, 0x25286185, 0x2542a226, 0x25489449,
  0x2612a151, 0x26148c2a, 0x26231425, 0x26252292, 0x26424a89, 0x26445146, 0x28929229, 0x2894a186,
  0x28a30991, 0x28a5144a, 0x28c26445, 0x28c44a32, 0x29144949, 0x29185426, 0x2924a431, 0x29288a8a,
  0x29451285, 0x29492152, 0x2a130a46, 0x2a192489, 0x2a22612a, 0x2a285251, 0x2a429492, 0x2a488925
]

theorem dir_A_32_12_11_v1 : checkValidList 32 11 dir_A_32_12_11_c1 = true := rfl
theorem dir_A_32_12_11_p1 : checkPairs 12 dir_A_32_12_11_c1 = true := rfl
theorem dir_A_32_12_11_ok1 : IsConstantWeightCode 32 12 11 dir_A_32_12_11_c1 :=
  direct_chunk_sound 32 12 11 (by decide) (by decide) dir_A_32_12_11_c1 dir_A_32_12_11_v1 dir_A_32_12_11_p1

def dir_A_32_12_11_c2 : List Nat :=
[
  0x30932432, 0x30991145, 0x30a25286, 0x30a84c29, 0x30c2894a, 0x30c8a291, 0x31128c85, 0x31149252,
  0x31232249, 0x31250926, 0x31425131, 0x3144648a, 0x32146225, 0x32184992, 0x32249189, 0x3228a446,
  0x32450c51, 0x3249122a, 0x44928a92, 0x4498a425, 0x44a32146, 0x44a91289, 0x44c2542a, 0x44c84951,
  0x45125245, 0x45146132, 0x45228929, 0x45249486, 0x45432491, 0x45450a4a, 0x46150985, 0x46191452
]

theorem dir_A_32_12_11_v2 : checkValidList 32 11 dir_A_32_12_11_c2 = true := rfl
theorem dir_A_32_12_11_p2 : checkPairs 12 dir_A_32_12_11_c2 = true := rfl
theorem dir_A_32_12_11_ok2 : IsConstantWeightCode 32 12 11 dir_A_32_12_11_c2 :=
  direct_chunk_sound 32 12 11 (by decide) (by decide) dir_A_32_12_11_c2 dir_A_32_12_11_v2 dir_A_32_12_11_p2

def dir_A_32_12_11_c3 : List Nat :=
[
  0x46246449, 0x46284a26, 0x46449231, 0x4648a18a, 0x48952251, 0x4899092a, 0x48a45125, 0x48a86492,
  0x48c48c89, 0x48c89246, 0x4912a44a, 0x49189191, 0x49231232, 0x49290c45, 0x49424986, 0x49486229,
  0x4a124c31, 0x4a14528a, 0x4a22a285, 0x4a248952, 0x4a431149, 0x4a452426, 0x50926189, 0x50944c46,
  0x50a29451, 0x50a4a22a, 0x50c30a25, 0x50c51192, 0x51151429, 0x51192286, 0x51244a91, 0x5128514a
]

theorem dir_A_32_12_11_v3 : checkValidList 32 11 dir_A_32_12_11_c3 = true := rfl
theorem dir_A_32_12_11_p3 : checkPairs 12 dir_A_32_12_11_c3 = true := rfl
theorem dir_A_32_12_11_ok3 : IsConstantWeightCode 32 12 11 dir_A_32_12_11_c3 :=
  direct_chunk_sound 32 12 11 (by decide) (by decide) dir_A_32_12_11_c3 dir_A_32_12_11_v3 dir_A_32_12_11_p3

def dir_A_32_12_11_c4 : List Nat :=
[
  0x5144a145, 0x51488c32, 0x52129126, 0x52188a49, 0x52230c8a, 0x52292131, 0x52426252, 0x52485485,
  0xa180380f, 0xa2fa0003, 0xb871a800, 0x1e802e03, 0x028c3718, 0x7c014660, 0x84930c49, 0x84951226,
  0x84a26231, 0x84a4498a, 0x84c29185, 0x84c4a452, 0x8514a289, 0x85188946, 0x85251151, 0x8529242a,
  0x85444c25, 0x85485292, 0x86126486, 0x86185129, 0x8622924a, 0x86288c91, 0x86430932, 0x86492245
]

theorem dir_A_32_12_11_v4 : checkValidList 32 11 dir_A_32_12_11_c4 = true := rfl
theorem dir_A_32_12_11_p4 : checkPairs 12 dir_A_32_12_11_c4 = true := rfl
theorem dir_A_32_12_11_ok4 : IsConstantWeightCode 32 12 11 dir_A_32_12_11_c4 :=
  direct_chunk_sound 32 12 11 (by decide) (by decide) dir_A_32_12_11_c4 dir_A_32_12_11_v4 dir_A_32_12_11_p4

def dir_A_32_12_11_c5 : List Nat :=
[
  0x88925152, 0xd5860700, 0x88a28c26, 0x88a8a149, 0x88c3228a, 0x88c91431, 0x89132125, 0x89150c92,
  0x89225489, 0x89246246, 0x89428a51, 0x8944912a, 0x8a149445, 0x8a18a232, 0x8a250a29, 0x8a291186,
  0x8a446191, 0x8a484c4a, 0x90948931, 0x9098948a, 0x90a52485, 0x90a90a52, 0x90c45249, 0x90c86126,
  0x91124a2a, 0x91186451, 0x9122a192, 0x91289225, 0x91431446, 0x91490989, 0x92131291, 0x9215214a
]

theorem dir_A_32_12_11_v5 : checkValidList 32 11 dir_A_32_12_11_c5 = true := rfl
theorem dir_A_32_12_11_p5 : checkPairs 12 dir_A_32_12_11_c5 = true := rfl
theorem dir_A_32_12_11_ok5 : IsConstantWeightCode 32 12 11 dir_A_32_12_11_c5 :=
  direct_chunk_sound 32 12 11 (by decide) (by decide) dir_A_32_12_11_c5 dir_A_32_12_11_v5 dir_A_32_12_11_p5

def dir_A_32_12_11_c6 : List Nat :=
[
  0x92224945, 0x92245432, 0x9242a429, 0x92448a86, 0x606bc300, 0x6fe00018, 0x000be817, 0x0e8bc0a0,
  0x0d8005ec, 0x00617e0c, 0xa07003d8, 0x1c0628d8, 0x63876800, 0x74001d1c, 0x15ea3800, 0x00563b03,
  0x1c5a0614, 0x1f017014, 0xbc0cc00c, 0xf7018003, 0x1c674003, 0xc1f14060, 0x140a03e3, 0x88984a85,
  0xd800007f
]

theorem dir_A_32_12_11_v6 : checkValidList 32 11 dir_A_32_12_11_c6 = true := rfl
theorem dir_A_32_12_11_p6 : checkPairs 12 dir_A_32_12_11_c6 = true := rfl
theorem dir_A_32_12_11_ok6 : IsConstantWeightCode 32 12 11 dir_A_32_12_11_c6 :=
  direct_chunk_sound 32 12 11 (by decide) (by decide) dir_A_32_12_11_c6 dir_A_32_12_11_v6 dir_A_32_12_11_p6

theorem dir_A_32_12_11_x_0_1 : checkCross 12 dir_A_32_12_11_c1 dir_A_32_12_11_c0 = true := rfl
theorem dir_A_32_12_11_x_0_2 : checkCross 12 dir_A_32_12_11_c2 dir_A_32_12_11_c0 = true := rfl
theorem dir_A_32_12_11_x_0_3 : checkCross 12 dir_A_32_12_11_c3 dir_A_32_12_11_c0 = true := rfl
theorem dir_A_32_12_11_x_0_4 : checkCross 12 dir_A_32_12_11_c4 dir_A_32_12_11_c0 = true := rfl
theorem dir_A_32_12_11_x_0_5 : checkCross 12 dir_A_32_12_11_c5 dir_A_32_12_11_c0 = true := rfl
theorem dir_A_32_12_11_x_0_6 : checkCross 12 dir_A_32_12_11_c6 dir_A_32_12_11_c0 = true := rfl
theorem dir_A_32_12_11_x_1_2 : checkCross 12 dir_A_32_12_11_c2 dir_A_32_12_11_c1 = true := rfl
theorem dir_A_32_12_11_x_1_3 : checkCross 12 dir_A_32_12_11_c3 dir_A_32_12_11_c1 = true := rfl
theorem dir_A_32_12_11_x_1_4 : checkCross 12 dir_A_32_12_11_c4 dir_A_32_12_11_c1 = true := rfl
theorem dir_A_32_12_11_x_1_5 : checkCross 12 dir_A_32_12_11_c5 dir_A_32_12_11_c1 = true := rfl
theorem dir_A_32_12_11_x_1_6 : checkCross 12 dir_A_32_12_11_c6 dir_A_32_12_11_c1 = true := rfl
theorem dir_A_32_12_11_x_2_3 : checkCross 12 dir_A_32_12_11_c3 dir_A_32_12_11_c2 = true := rfl
theorem dir_A_32_12_11_x_2_4 : checkCross 12 dir_A_32_12_11_c4 dir_A_32_12_11_c2 = true := rfl
theorem dir_A_32_12_11_x_2_5 : checkCross 12 dir_A_32_12_11_c5 dir_A_32_12_11_c2 = true := rfl
theorem dir_A_32_12_11_x_2_6 : checkCross 12 dir_A_32_12_11_c6 dir_A_32_12_11_c2 = true := rfl
theorem dir_A_32_12_11_x_3_4 : checkCross 12 dir_A_32_12_11_c4 dir_A_32_12_11_c3 = true := rfl
theorem dir_A_32_12_11_x_3_5 : checkCross 12 dir_A_32_12_11_c5 dir_A_32_12_11_c3 = true := rfl
theorem dir_A_32_12_11_x_3_6 : checkCross 12 dir_A_32_12_11_c6 dir_A_32_12_11_c3 = true := rfl
theorem dir_A_32_12_11_x_4_5 : checkCross 12 dir_A_32_12_11_c5 dir_A_32_12_11_c4 = true := rfl
theorem dir_A_32_12_11_x_4_6 : checkCross 12 dir_A_32_12_11_c6 dir_A_32_12_11_c4 = true := rfl
theorem dir_A_32_12_11_x_5_6 : checkCross 12 dir_A_32_12_11_c6 dir_A_32_12_11_c5 = true := rfl

def dir_A_32_12_11_s6 : List Nat := dir_A_32_12_11_c6
theorem dir_A_32_12_11_sok6 : IsConstantWeightCode 32 12 11 dir_A_32_12_11_s6 := dir_A_32_12_11_ok6
def dir_A_32_12_11_s5 : List Nat := dir_A_32_12_11_c5 ++ dir_A_32_12_11_s6
theorem dir_A_32_12_11_xs_5 : ∀ x ∈ dir_A_32_12_11_c5, ∀ y ∈ dir_A_32_12_11_s6, x ≠ y ∧ 12 ≤ hammingDistN 32 x y := by
  intro x hx y hy
  exact checkCross_sound 32 12 (by decide) (by decide) dir_A_32_12_11_c6 (fun u hu => (dir_A_32_12_11_ok6.1 u hu).1) dir_A_32_12_11_c5 (fun u hu => (dir_A_32_12_11_ok5.1 u hu).1) dir_A_32_12_11_x_5_6 x hx y hy
theorem dir_A_32_12_11_sok5 : IsConstantWeightCode 32 12 11 dir_A_32_12_11_s5 :=
  code_append_sound 32 12 11 dir_A_32_12_11_c5 dir_A_32_12_11_s6 dir_A_32_12_11_ok5 dir_A_32_12_11_sok6 dir_A_32_12_11_xs_5

def dir_A_32_12_11_s4 : List Nat := dir_A_32_12_11_c4 ++ dir_A_32_12_11_s5
theorem dir_A_32_12_11_xs_4 : ∀ x ∈ dir_A_32_12_11_c4, ∀ y ∈ dir_A_32_12_11_s5, x ≠ y ∧ 12 ≤ hammingDistN 32 x y := by
  intro x hx y hy
  rcases List.mem_append.mp hy with h5 | hrest5
  · exact checkCross_sound 32 12 (by decide) (by decide) dir_A_32_12_11_c5 (fun u hu => (dir_A_32_12_11_ok5.1 u hu).1) dir_A_32_12_11_c4 (fun u hu => (dir_A_32_12_11_ok4.1 u hu).1) dir_A_32_12_11_x_4_5 x hx y h5
  exact checkCross_sound 32 12 (by decide) (by decide) dir_A_32_12_11_c6 (fun u hu => (dir_A_32_12_11_ok6.1 u hu).1) dir_A_32_12_11_c4 (fun u hu => (dir_A_32_12_11_ok4.1 u hu).1) dir_A_32_12_11_x_4_6 x hx y hrest5
theorem dir_A_32_12_11_sok4 : IsConstantWeightCode 32 12 11 dir_A_32_12_11_s4 :=
  code_append_sound 32 12 11 dir_A_32_12_11_c4 dir_A_32_12_11_s5 dir_A_32_12_11_ok4 dir_A_32_12_11_sok5 dir_A_32_12_11_xs_4

def dir_A_32_12_11_s3 : List Nat := dir_A_32_12_11_c3 ++ dir_A_32_12_11_s4
theorem dir_A_32_12_11_xs_3 : ∀ x ∈ dir_A_32_12_11_c3, ∀ y ∈ dir_A_32_12_11_s4, x ≠ y ∧ 12 ≤ hammingDistN 32 x y := by
  intro x hx y hy
  rcases List.mem_append.mp hy with h4 | hrest4
  · exact checkCross_sound 32 12 (by decide) (by decide) dir_A_32_12_11_c4 (fun u hu => (dir_A_32_12_11_ok4.1 u hu).1) dir_A_32_12_11_c3 (fun u hu => (dir_A_32_12_11_ok3.1 u hu).1) dir_A_32_12_11_x_3_4 x hx y h4
  rcases List.mem_append.mp hrest4 with h5 | hrest5
  · exact checkCross_sound 32 12 (by decide) (by decide) dir_A_32_12_11_c5 (fun u hu => (dir_A_32_12_11_ok5.1 u hu).1) dir_A_32_12_11_c3 (fun u hu => (dir_A_32_12_11_ok3.1 u hu).1) dir_A_32_12_11_x_3_5 x hx y h5
  exact checkCross_sound 32 12 (by decide) (by decide) dir_A_32_12_11_c6 (fun u hu => (dir_A_32_12_11_ok6.1 u hu).1) dir_A_32_12_11_c3 (fun u hu => (dir_A_32_12_11_ok3.1 u hu).1) dir_A_32_12_11_x_3_6 x hx y hrest5
theorem dir_A_32_12_11_sok3 : IsConstantWeightCode 32 12 11 dir_A_32_12_11_s3 :=
  code_append_sound 32 12 11 dir_A_32_12_11_c3 dir_A_32_12_11_s4 dir_A_32_12_11_ok3 dir_A_32_12_11_sok4 dir_A_32_12_11_xs_3

def dir_A_32_12_11_s2 : List Nat := dir_A_32_12_11_c2 ++ dir_A_32_12_11_s3
theorem dir_A_32_12_11_xs_2 : ∀ x ∈ dir_A_32_12_11_c2, ∀ y ∈ dir_A_32_12_11_s3, x ≠ y ∧ 12 ≤ hammingDistN 32 x y := by
  intro x hx y hy
  rcases List.mem_append.mp hy with h3 | hrest3
  · exact checkCross_sound 32 12 (by decide) (by decide) dir_A_32_12_11_c3 (fun u hu => (dir_A_32_12_11_ok3.1 u hu).1) dir_A_32_12_11_c2 (fun u hu => (dir_A_32_12_11_ok2.1 u hu).1) dir_A_32_12_11_x_2_3 x hx y h3
  rcases List.mem_append.mp hrest3 with h4 | hrest4
  · exact checkCross_sound 32 12 (by decide) (by decide) dir_A_32_12_11_c4 (fun u hu => (dir_A_32_12_11_ok4.1 u hu).1) dir_A_32_12_11_c2 (fun u hu => (dir_A_32_12_11_ok2.1 u hu).1) dir_A_32_12_11_x_2_4 x hx y h4
  rcases List.mem_append.mp hrest4 with h5 | hrest5
  · exact checkCross_sound 32 12 (by decide) (by decide) dir_A_32_12_11_c5 (fun u hu => (dir_A_32_12_11_ok5.1 u hu).1) dir_A_32_12_11_c2 (fun u hu => (dir_A_32_12_11_ok2.1 u hu).1) dir_A_32_12_11_x_2_5 x hx y h5
  exact checkCross_sound 32 12 (by decide) (by decide) dir_A_32_12_11_c6 (fun u hu => (dir_A_32_12_11_ok6.1 u hu).1) dir_A_32_12_11_c2 (fun u hu => (dir_A_32_12_11_ok2.1 u hu).1) dir_A_32_12_11_x_2_6 x hx y hrest5
theorem dir_A_32_12_11_sok2 : IsConstantWeightCode 32 12 11 dir_A_32_12_11_s2 :=
  code_append_sound 32 12 11 dir_A_32_12_11_c2 dir_A_32_12_11_s3 dir_A_32_12_11_ok2 dir_A_32_12_11_sok3 dir_A_32_12_11_xs_2

def dir_A_32_12_11_s1 : List Nat := dir_A_32_12_11_c1 ++ dir_A_32_12_11_s2
theorem dir_A_32_12_11_xs_1 : ∀ x ∈ dir_A_32_12_11_c1, ∀ y ∈ dir_A_32_12_11_s2, x ≠ y ∧ 12 ≤ hammingDistN 32 x y := by
  intro x hx y hy
  rcases List.mem_append.mp hy with h2 | hrest2
  · exact checkCross_sound 32 12 (by decide) (by decide) dir_A_32_12_11_c2 (fun u hu => (dir_A_32_12_11_ok2.1 u hu).1) dir_A_32_12_11_c1 (fun u hu => (dir_A_32_12_11_ok1.1 u hu).1) dir_A_32_12_11_x_1_2 x hx y h2
  rcases List.mem_append.mp hrest2 with h3 | hrest3
  · exact checkCross_sound 32 12 (by decide) (by decide) dir_A_32_12_11_c3 (fun u hu => (dir_A_32_12_11_ok3.1 u hu).1) dir_A_32_12_11_c1 (fun u hu => (dir_A_32_12_11_ok1.1 u hu).1) dir_A_32_12_11_x_1_3 x hx y h3
  rcases List.mem_append.mp hrest3 with h4 | hrest4
  · exact checkCross_sound 32 12 (by decide) (by decide) dir_A_32_12_11_c4 (fun u hu => (dir_A_32_12_11_ok4.1 u hu).1) dir_A_32_12_11_c1 (fun u hu => (dir_A_32_12_11_ok1.1 u hu).1) dir_A_32_12_11_x_1_4 x hx y h4
  rcases List.mem_append.mp hrest4 with h5 | hrest5
  · exact checkCross_sound 32 12 (by decide) (by decide) dir_A_32_12_11_c5 (fun u hu => (dir_A_32_12_11_ok5.1 u hu).1) dir_A_32_12_11_c1 (fun u hu => (dir_A_32_12_11_ok1.1 u hu).1) dir_A_32_12_11_x_1_5 x hx y h5
  exact checkCross_sound 32 12 (by decide) (by decide) dir_A_32_12_11_c6 (fun u hu => (dir_A_32_12_11_ok6.1 u hu).1) dir_A_32_12_11_c1 (fun u hu => (dir_A_32_12_11_ok1.1 u hu).1) dir_A_32_12_11_x_1_6 x hx y hrest5
theorem dir_A_32_12_11_sok1 : IsConstantWeightCode 32 12 11 dir_A_32_12_11_s1 :=
  code_append_sound 32 12 11 dir_A_32_12_11_c1 dir_A_32_12_11_s2 dir_A_32_12_11_ok1 dir_A_32_12_11_sok2 dir_A_32_12_11_xs_1

def dir_A_32_12_11_s0 : List Nat := dir_A_32_12_11_c0 ++ dir_A_32_12_11_s1
theorem dir_A_32_12_11_xs_0 : ∀ x ∈ dir_A_32_12_11_c0, ∀ y ∈ dir_A_32_12_11_s1, x ≠ y ∧ 12 ≤ hammingDistN 32 x y := by
  intro x hx y hy
  rcases List.mem_append.mp hy with h1 | hrest1
  · exact checkCross_sound 32 12 (by decide) (by decide) dir_A_32_12_11_c1 (fun u hu => (dir_A_32_12_11_ok1.1 u hu).1) dir_A_32_12_11_c0 (fun u hu => (dir_A_32_12_11_ok0.1 u hu).1) dir_A_32_12_11_x_0_1 x hx y h1
  rcases List.mem_append.mp hrest1 with h2 | hrest2
  · exact checkCross_sound 32 12 (by decide) (by decide) dir_A_32_12_11_c2 (fun u hu => (dir_A_32_12_11_ok2.1 u hu).1) dir_A_32_12_11_c0 (fun u hu => (dir_A_32_12_11_ok0.1 u hu).1) dir_A_32_12_11_x_0_2 x hx y h2
  rcases List.mem_append.mp hrest2 with h3 | hrest3
  · exact checkCross_sound 32 12 (by decide) (by decide) dir_A_32_12_11_c3 (fun u hu => (dir_A_32_12_11_ok3.1 u hu).1) dir_A_32_12_11_c0 (fun u hu => (dir_A_32_12_11_ok0.1 u hu).1) dir_A_32_12_11_x_0_3 x hx y h3
  rcases List.mem_append.mp hrest3 with h4 | hrest4
  · exact checkCross_sound 32 12 (by decide) (by decide) dir_A_32_12_11_c4 (fun u hu => (dir_A_32_12_11_ok4.1 u hu).1) dir_A_32_12_11_c0 (fun u hu => (dir_A_32_12_11_ok0.1 u hu).1) dir_A_32_12_11_x_0_4 x hx y h4
  rcases List.mem_append.mp hrest4 with h5 | hrest5
  · exact checkCross_sound 32 12 (by decide) (by decide) dir_A_32_12_11_c5 (fun u hu => (dir_A_32_12_11_ok5.1 u hu).1) dir_A_32_12_11_c0 (fun u hu => (dir_A_32_12_11_ok0.1 u hu).1) dir_A_32_12_11_x_0_5 x hx y h5
  exact checkCross_sound 32 12 (by decide) (by decide) dir_A_32_12_11_c6 (fun u hu => (dir_A_32_12_11_ok6.1 u hu).1) dir_A_32_12_11_c0 (fun u hu => (dir_A_32_12_11_ok0.1 u hu).1) dir_A_32_12_11_x_0_6 x hx y hrest5
theorem dir_A_32_12_11_sok0 : IsConstantWeightCode 32 12 11 dir_A_32_12_11_s0 :=
  code_append_sound 32 12 11 dir_A_32_12_11_c0 dir_A_32_12_11_s1 dir_A_32_12_11_ok0 dir_A_32_12_11_sok1 dir_A_32_12_11_xs_0

def code_A_32_12_11 : List Nat := dir_A_32_12_11_s0

theorem world_record_A_32_12_11 :
    ∃ C : List Nat, IsConstantWeightCode 32 12 11 C ∧ C.length = 217 ∧ 217 > 215 := by
  refine ⟨code_A_32_12_11, dir_A_32_12_11_sok0, rfl, by decide⟩


-- ============================================================
-- Record: A(29, 12, 14) >= 176 (beats 174, Brouwer=174)
-- ============================================================

def dir_A_29_12_14_c0 : List Nat :=
[
  0x102b63d3, 0x004cf75a, 0x005687e7, 0x0099aeb5, 0x00ad0fce, 0x10c37f44, 0x00f954f8, 0x11131d6b,
  0x013aee46, 0x015a1f9c, 0x1169c70d, 0x116690bb, 0x0186bec9, 0x11a1b25e, 0x01cfc2d4, 0x01e64f13,
  0x11f2a9d0, 0x123cc9e2, 0x02663ad6, 0x026fec30, 0x1272f268, 0x02759c8d, 0x1287e0a7, 0x10bc9555,
  0x12b42f38, 0x02c9e9c9, 0x02d38e5a, 0x02dd2176, 0x1304eb55, 0x030d3d93, 0x0323c99e, 0x13305697
]

theorem dir_A_29_12_14_v0 : checkValidList 29 14 dir_A_29_12_14_c0 = true := rfl
theorem dir_A_29_12_14_p0 : checkPairs 12 dir_A_29_12_14_c0 = true := rfl
theorem dir_A_29_12_14_ok0 : IsConstantWeightCode 29 12 14 dir_A_29_12_14_c0 :=
  direct_chunk_sound 29 12 14 (by decide) (by decide) dir_A_29_12_14_c0 dir_A_29_12_14_v0 dir_A_29_12_14_p0

def dir_A_29_12_14_c1 : List Nat :=
[
  0x034324fd, 0x037e6185, 0x138b5a31, 0x039f85a8, 0x13ac644b, 0x13cc8e26, 0x13e513e0, 0x03f1f502,
  0x140af8dc, 0x042dda17, 0x0430cfd9, 0x043e453e, 0x0479b3c4, 0x14cc34ad, 0x14df9860, 0x04e2d68e,
  0x04e5a4d3, 0x04eb391a, 0x0437aaaa, 0x15603e71, 0x0589cd72, 0x05939393, 0x05a079c7, 0x05a71cb4,
  0x0bc85565, 0x15ba02cd, 0x160996cb, 0x161a3b07, 0x16277588, 0x1647833c, 0x064e4e4d, 0x1660ad4e
]

theorem dir_A_29_12_14_v1 : checkValidList 29 14 dir_A_29_12_14_c1 = true := rfl
theorem dir_A_29_12_14_p1 : checkPairs 12 dir_A_29_12_14_c1 = true := rfl
theorem dir_A_29_12_14_ok1 : IsConstantWeightCode 29 12 14 dir_A_29_12_14_c1 :=
  direct_chunk_sound 29 12 14 (by decide) (by decide) dir_A_29_12_14_c1 dir_A_29_12_14_v1 dir_A_29_12_14_p1

def dir_A_29_12_14_c2 : List Nat :=
[
  0x0681671f, 0x168609db, 0x06bb4c83, 0x06e84bb4, 0x06fc830b, 0x1716b452, 0x15aee320, 0x1742cda1,
  0x075888d7, 0x176b5046, 0x07993c4c, 0x07ca27c2, 0x07e3aa05, 0x07e4d858, 0x1815a1f9, 0x18065bad,
  0x085bb42e, 0x18618fb2, 0x08686c9f, 0x087c8a7c, 0x189d4723, 0x08b4e396, 0x08e7c16a, 0x08f32789,
  0x091e4cf1, 0x09397934, 0x0943f853, 0x1964e4e4, 0x198275b2, 0x0991c4cf, 0x09982b5b, 0x09bf30c2
]

theorem dir_A_29_12_14_v2 : checkValidList 29 14 dir_A_29_12_14_c2 = true := rfl
theorem dir_A_29_12_14_p2 : checkPairs 12 dir_A_29_12_14_c2 = true := rfl
theorem dir_A_29_12_14_ok2 : IsConstantWeightCode 29 12 14 dir_A_29_12_14_c2 :=
  direct_chunk_sound 29 12 14 (by decide) (by decide) dir_A_29_12_14_c2 dir_A_29_12_14_v2 dir_A_29_12_14_p2

def dir_A_29_12_14_c3 : List Nat :=
[
  0x09c5ad1c, 0x19cb0987, 0x19d62235, 0x09f8da81, 0x0a055c7e, 0x0a16ed0b, 0x1a1867cc, 0x0a1f029f,
  0x0a714b47, 0x0ac4c6b9, 0x1ad038e3, 0x0ad75990, 0x0aed720c, 0x1b139ac4, 0x0b272726, 0x0b40b38f,
  0x1b4e3948, 0x0b5ac332, 0x0b5da641, 0x0b7405da, 0x0ba16ed0, 0x0bb58833, 0x1bf24c0c, 0x0c132dd6,
  0x0c34364f, 0x0c4eab91, 0x0c5a51cb, 0x1c73c095, 0x0e239571, 0x0c9bcb0c, 0x0c9c9c9a, 0x15554ec2
]

theorem dir_A_29_12_14_v3 : checkValidList 29 14 dir_A_29_12_14_c3 = true := rfl
theorem dir_A_29_12_14_p3 : checkPairs 12 dir_A_29_12_14_c3 = true := rfl
theorem dir_A_29_12_14_ok3 : IsConstantWeightCode 29 12 14 dir_A_29_12_14_c3 :=
  direct_chunk_sound 29 12 14 (by decide) (by decide) dir_A_29_12_14_c3 dir_A_29_12_14_v3 dir_A_29_12_14_p3

def dir_A_29_12_14_c4 : List Nat :=
[
  0x0cb25a72, 0x0cc11add, 0x1cc8e247, 0x1d028e1f, 0x0d0b7685, 0x072ca69c, 0x1d38a583, 0x0d62635c,
  0x0d6b8cc8, 0x0d769906, 0x0dad4199, 0x1dd09748, 0x0df90616, 0x0e2d28e5, 0x0e39e05a, 0x0e4dc586,
  0x0e50fe14, 0x1e590d19, 0x1e646133, 0x0e7e16a0, 0x0e85bb42, 0x1eb101ae, 0x0ed6a0cc, 0x0f26c2c3,
  0x0f285f0a, 0x0f323899, 0x0f8e6816, 0x1f936141, 0x0f940f85, 0x0fc7140b, 0x0fc9b0b0, 0x00b7685d
]

theorem dir_A_29_12_14_v4 : checkValidList 29 14 dir_A_29_12_14_c4 = true := rfl
theorem dir_A_29_12_14_p4 : checkPairs 12 dir_A_29_12_14_c4 = true := rfl
theorem dir_A_29_12_14_ok4 : IsConstantWeightCode 29 12 14 dir_A_29_12_14_c4 :=
  direct_chunk_sound 29 12 14 (by decide) (by decide) dir_A_29_12_14_c4 dir_A_29_12_14_v4 dir_A_29_12_14_p4

def dir_A_29_12_14_c5 : List Nat :=
[
  0x10d0d93e, 0x06b5c664, 0x0396534e, 0x050fa14f, 0x05557329, 0x05dae419, 0x069c72d1, 0x073f0b50,
  0x1aaa9398, 0x18a1fc29, 0x0937d618, 0x0cfc6d40, 0x1f1cd00d, 0x02aa986f, 0x1d0c13d6, 0x1c8f2658
]

theorem dir_A_29_12_14_v5 : checkValidList 29 14 dir_A_29_12_14_c5 = true := rfl
theorem dir_A_29_12_14_p5 : checkPairs 12 dir_A_29_12_14_c5 = true := rfl
theorem dir_A_29_12_14_ok5 : IsConstantWeightCode 29 12 14 dir_A_29_12_14_c5 :=
  direct_chunk_sound 29 12 14 (by decide) (by decide) dir_A_29_12_14_c5 dir_A_29_12_14_v5 dir_A_29_12_14_p5

theorem dir_A_29_12_14_x_0_1 : checkCross 12 dir_A_29_12_14_c1 dir_A_29_12_14_c0 = true := rfl
theorem dir_A_29_12_14_x_0_2 : checkCross 12 dir_A_29_12_14_c2 dir_A_29_12_14_c0 = true := rfl
theorem dir_A_29_12_14_x_0_3 : checkCross 12 dir_A_29_12_14_c3 dir_A_29_12_14_c0 = true := rfl
theorem dir_A_29_12_14_x_0_4 : checkCross 12 dir_A_29_12_14_c4 dir_A_29_12_14_c0 = true := rfl
theorem dir_A_29_12_14_x_0_5 : checkCross 12 dir_A_29_12_14_c5 dir_A_29_12_14_c0 = true := rfl
theorem dir_A_29_12_14_x_1_2 : checkCross 12 dir_A_29_12_14_c2 dir_A_29_12_14_c1 = true := rfl
theorem dir_A_29_12_14_x_1_3 : checkCross 12 dir_A_29_12_14_c3 dir_A_29_12_14_c1 = true := rfl
theorem dir_A_29_12_14_x_1_4 : checkCross 12 dir_A_29_12_14_c4 dir_A_29_12_14_c1 = true := rfl
theorem dir_A_29_12_14_x_1_5 : checkCross 12 dir_A_29_12_14_c5 dir_A_29_12_14_c1 = true := rfl
theorem dir_A_29_12_14_x_2_3 : checkCross 12 dir_A_29_12_14_c3 dir_A_29_12_14_c2 = true := rfl
theorem dir_A_29_12_14_x_2_4 : checkCross 12 dir_A_29_12_14_c4 dir_A_29_12_14_c2 = true := rfl
theorem dir_A_29_12_14_x_2_5 : checkCross 12 dir_A_29_12_14_c5 dir_A_29_12_14_c2 = true := rfl
theorem dir_A_29_12_14_x_3_4 : checkCross 12 dir_A_29_12_14_c4 dir_A_29_12_14_c3 = true := rfl
theorem dir_A_29_12_14_x_3_5 : checkCross 12 dir_A_29_12_14_c5 dir_A_29_12_14_c3 = true := rfl
theorem dir_A_29_12_14_x_4_5 : checkCross 12 dir_A_29_12_14_c5 dir_A_29_12_14_c4 = true := rfl

def dir_A_29_12_14_s5 : List Nat := dir_A_29_12_14_c5
theorem dir_A_29_12_14_sok5 : IsConstantWeightCode 29 12 14 dir_A_29_12_14_s5 := dir_A_29_12_14_ok5
def dir_A_29_12_14_s4 : List Nat := dir_A_29_12_14_c4 ++ dir_A_29_12_14_s5
theorem dir_A_29_12_14_xs_4 : ∀ x ∈ dir_A_29_12_14_c4, ∀ y ∈ dir_A_29_12_14_s5, x ≠ y ∧ 12 ≤ hammingDistN 29 x y := by
  intro x hx y hy
  exact checkCross_sound 29 12 (by decide) (by decide) dir_A_29_12_14_c5 (fun u hu => (dir_A_29_12_14_ok5.1 u hu).1) dir_A_29_12_14_c4 (fun u hu => (dir_A_29_12_14_ok4.1 u hu).1) dir_A_29_12_14_x_4_5 x hx y hy
theorem dir_A_29_12_14_sok4 : IsConstantWeightCode 29 12 14 dir_A_29_12_14_s4 :=
  code_append_sound 29 12 14 dir_A_29_12_14_c4 dir_A_29_12_14_s5 dir_A_29_12_14_ok4 dir_A_29_12_14_sok5 dir_A_29_12_14_xs_4

def dir_A_29_12_14_s3 : List Nat := dir_A_29_12_14_c3 ++ dir_A_29_12_14_s4
theorem dir_A_29_12_14_xs_3 : ∀ x ∈ dir_A_29_12_14_c3, ∀ y ∈ dir_A_29_12_14_s4, x ≠ y ∧ 12 ≤ hammingDistN 29 x y := by
  intro x hx y hy
  rcases List.mem_append.mp hy with h4 | hrest4
  · exact checkCross_sound 29 12 (by decide) (by decide) dir_A_29_12_14_c4 (fun u hu => (dir_A_29_12_14_ok4.1 u hu).1) dir_A_29_12_14_c3 (fun u hu => (dir_A_29_12_14_ok3.1 u hu).1) dir_A_29_12_14_x_3_4 x hx y h4
  exact checkCross_sound 29 12 (by decide) (by decide) dir_A_29_12_14_c5 (fun u hu => (dir_A_29_12_14_ok5.1 u hu).1) dir_A_29_12_14_c3 (fun u hu => (dir_A_29_12_14_ok3.1 u hu).1) dir_A_29_12_14_x_3_5 x hx y hrest4
theorem dir_A_29_12_14_sok3 : IsConstantWeightCode 29 12 14 dir_A_29_12_14_s3 :=
  code_append_sound 29 12 14 dir_A_29_12_14_c3 dir_A_29_12_14_s4 dir_A_29_12_14_ok3 dir_A_29_12_14_sok4 dir_A_29_12_14_xs_3

def dir_A_29_12_14_s2 : List Nat := dir_A_29_12_14_c2 ++ dir_A_29_12_14_s3
theorem dir_A_29_12_14_xs_2 : ∀ x ∈ dir_A_29_12_14_c2, ∀ y ∈ dir_A_29_12_14_s3, x ≠ y ∧ 12 ≤ hammingDistN 29 x y := by
  intro x hx y hy
  rcases List.mem_append.mp hy with h3 | hrest3
  · exact checkCross_sound 29 12 (by decide) (by decide) dir_A_29_12_14_c3 (fun u hu => (dir_A_29_12_14_ok3.1 u hu).1) dir_A_29_12_14_c2 (fun u hu => (dir_A_29_12_14_ok2.1 u hu).1) dir_A_29_12_14_x_2_3 x hx y h3
  rcases List.mem_append.mp hrest3 with h4 | hrest4
  · exact checkCross_sound 29 12 (by decide) (by decide) dir_A_29_12_14_c4 (fun u hu => (dir_A_29_12_14_ok4.1 u hu).1) dir_A_29_12_14_c2 (fun u hu => (dir_A_29_12_14_ok2.1 u hu).1) dir_A_29_12_14_x_2_4 x hx y h4
  exact checkCross_sound 29 12 (by decide) (by decide) dir_A_29_12_14_c5 (fun u hu => (dir_A_29_12_14_ok5.1 u hu).1) dir_A_29_12_14_c2 (fun u hu => (dir_A_29_12_14_ok2.1 u hu).1) dir_A_29_12_14_x_2_5 x hx y hrest4
theorem dir_A_29_12_14_sok2 : IsConstantWeightCode 29 12 14 dir_A_29_12_14_s2 :=
  code_append_sound 29 12 14 dir_A_29_12_14_c2 dir_A_29_12_14_s3 dir_A_29_12_14_ok2 dir_A_29_12_14_sok3 dir_A_29_12_14_xs_2

def dir_A_29_12_14_s1 : List Nat := dir_A_29_12_14_c1 ++ dir_A_29_12_14_s2
theorem dir_A_29_12_14_xs_1 : ∀ x ∈ dir_A_29_12_14_c1, ∀ y ∈ dir_A_29_12_14_s2, x ≠ y ∧ 12 ≤ hammingDistN 29 x y := by
  intro x hx y hy
  rcases List.mem_append.mp hy with h2 | hrest2
  · exact checkCross_sound 29 12 (by decide) (by decide) dir_A_29_12_14_c2 (fun u hu => (dir_A_29_12_14_ok2.1 u hu).1) dir_A_29_12_14_c1 (fun u hu => (dir_A_29_12_14_ok1.1 u hu).1) dir_A_29_12_14_x_1_2 x hx y h2
  rcases List.mem_append.mp hrest2 with h3 | hrest3
  · exact checkCross_sound 29 12 (by decide) (by decide) dir_A_29_12_14_c3 (fun u hu => (dir_A_29_12_14_ok3.1 u hu).1) dir_A_29_12_14_c1 (fun u hu => (dir_A_29_12_14_ok1.1 u hu).1) dir_A_29_12_14_x_1_3 x hx y h3
  rcases List.mem_append.mp hrest3 with h4 | hrest4
  · exact checkCross_sound 29 12 (by decide) (by decide) dir_A_29_12_14_c4 (fun u hu => (dir_A_29_12_14_ok4.1 u hu).1) dir_A_29_12_14_c1 (fun u hu => (dir_A_29_12_14_ok1.1 u hu).1) dir_A_29_12_14_x_1_4 x hx y h4
  exact checkCross_sound 29 12 (by decide) (by decide) dir_A_29_12_14_c5 (fun u hu => (dir_A_29_12_14_ok5.1 u hu).1) dir_A_29_12_14_c1 (fun u hu => (dir_A_29_12_14_ok1.1 u hu).1) dir_A_29_12_14_x_1_5 x hx y hrest4
theorem dir_A_29_12_14_sok1 : IsConstantWeightCode 29 12 14 dir_A_29_12_14_s1 :=
  code_append_sound 29 12 14 dir_A_29_12_14_c1 dir_A_29_12_14_s2 dir_A_29_12_14_ok1 dir_A_29_12_14_sok2 dir_A_29_12_14_xs_1

def dir_A_29_12_14_s0 : List Nat := dir_A_29_12_14_c0 ++ dir_A_29_12_14_s1
theorem dir_A_29_12_14_xs_0 : ∀ x ∈ dir_A_29_12_14_c0, ∀ y ∈ dir_A_29_12_14_s1, x ≠ y ∧ 12 ≤ hammingDistN 29 x y := by
  intro x hx y hy
  rcases List.mem_append.mp hy with h1 | hrest1
  · exact checkCross_sound 29 12 (by decide) (by decide) dir_A_29_12_14_c1 (fun u hu => (dir_A_29_12_14_ok1.1 u hu).1) dir_A_29_12_14_c0 (fun u hu => (dir_A_29_12_14_ok0.1 u hu).1) dir_A_29_12_14_x_0_1 x hx y h1
  rcases List.mem_append.mp hrest1 with h2 | hrest2
  · exact checkCross_sound 29 12 (by decide) (by decide) dir_A_29_12_14_c2 (fun u hu => (dir_A_29_12_14_ok2.1 u hu).1) dir_A_29_12_14_c0 (fun u hu => (dir_A_29_12_14_ok0.1 u hu).1) dir_A_29_12_14_x_0_2 x hx y h2
  rcases List.mem_append.mp hrest2 with h3 | hrest3
  · exact checkCross_sound 29 12 (by decide) (by decide) dir_A_29_12_14_c3 (fun u hu => (dir_A_29_12_14_ok3.1 u hu).1) dir_A_29_12_14_c0 (fun u hu => (dir_A_29_12_14_ok0.1 u hu).1) dir_A_29_12_14_x_0_3 x hx y h3
  rcases List.mem_append.mp hrest3 with h4 | hrest4
  · exact checkCross_sound 29 12 (by decide) (by decide) dir_A_29_12_14_c4 (fun u hu => (dir_A_29_12_14_ok4.1 u hu).1) dir_A_29_12_14_c0 (fun u hu => (dir_A_29_12_14_ok0.1 u hu).1) dir_A_29_12_14_x_0_4 x hx y h4
  exact checkCross_sound 29 12 (by decide) (by decide) dir_A_29_12_14_c5 (fun u hu => (dir_A_29_12_14_ok5.1 u hu).1) dir_A_29_12_14_c0 (fun u hu => (dir_A_29_12_14_ok0.1 u hu).1) dir_A_29_12_14_x_0_5 x hx y hrest4
theorem dir_A_29_12_14_sok0 : IsConstantWeightCode 29 12 14 dir_A_29_12_14_s0 :=
  code_append_sound 29 12 14 dir_A_29_12_14_c0 dir_A_29_12_14_s1 dir_A_29_12_14_ok0 dir_A_29_12_14_sok1 dir_A_29_12_14_xs_0

def code_A_29_12_14 : List Nat := dir_A_29_12_14_s0

theorem world_record_A_29_12_14 :
    ∃ C : List Nat, IsConstantWeightCode 29 12 14 C ∧ C.length = 176 ∧ 176 > 174 := by
  refine ⟨code_A_29_12_14, dir_A_29_12_14_sok0, rfl, by decide⟩


-- ============================================================
-- Record: A(29, 12, 13) >= 155 (beats 154, Brouwer=154)
-- ============================================================

def dir_A_29_12_13_c0 : List Nat :=
[
  0x1b2680bc, 0x164cda44, 0x18c387c2, 0x13bc5414, 0x027651e4, 0x09a60bc5, 0x19941663, 0x0844e72b,
  0x13632616, 0x02c32cab, 0x04529e4b, 0x0a724a3a, 0x08341cde, 0x0e64688d, 0x026ca55c, 0x110ec2cb,
  0x1f34e202, 0x08da285d, 0x0c93032f, 0x07295643, 0x01176d54, 0x11900dbd, 0x006b4ecc, 0x1fc02239,
  0x0be05d21, 0x0690f361, 0x021c5ea9, 0x15826f03, 0x11fa02f0, 0x1b0d3285, 0x07a92d84, 0x146083ed
]

theorem dir_A_29_12_13_v0 : checkValidList 29 13 dir_A_29_12_13_c0 = true := rfl
theorem dir_A_29_12_13_p0 : checkPairs 12 dir_A_29_12_13_c0 = true := rfl
theorem dir_A_29_12_13_ok0 : IsConstantWeightCode 29 12 13 dir_A_29_12_13_c0 :=
  direct_chunk_sound 29 12 13 (by decide) (by decide) dir_A_29_12_13_c0 dir_A_29_12_13_v0 dir_A_29_12_13_p0

def dir_A_29_12_13_c1 : List Nat :=
[
  0x155d1d01, 0x0544b29e, 0x06258e2e, 0x060e3c17, 0x149443d6, 0x1d330992, 0x1434b934, 0x00857a4f,
  0x059bc09c, 0x04a65e70, 0x0913768a, 0x18e74069, 0x10ec2e25, 0x1018ee1e, 0x06d14e15, 0x0c59f007,
  0x001bb539, 0x0c0dcc59, 0x1072e153, 0x0e3b6148, 0x1feb9000, 0x0c1738e1, 0x1a40579c, 0x017d6219,
  0x141acde0, 0x1059536a, 0x0c67c314, 0x03513bb0, 0x14213e99, 0x082ee866, 0x1c252547, 0x17858493
]

theorem dir_A_29_12_13_v1 : checkValidList 29 13 dir_A_29_12_13_c1 = true := rfl
theorem dir_A_29_12_13_p1 : checkPairs 12 dir_A_29_12_13_c1 = true := rfl
theorem dir_A_29_12_13_ok1 : IsConstantWeightCode 29 12 13 dir_A_29_12_13_c1 :=
  direct_chunk_sound 29 12 13 (by decide) (by decide) dir_A_29_12_13_c1 dir_A_29_12_13_v1 dir_A_29_12_13_p1

def dir_A_29_12_13_c2 : List Nat :=
[
  0x1d502ec4, 0x1bd24087, 0x0394bd0a, 0x177144a8, 0x05e23067, 0x0743590e, 0x068a07d9, 0x055e4626,
  0x07c762c0, 0x1a85d126, 0x0a02b1cf, 0x01c81f56, 0x1693a846, 0x1847bc0c, 0x185d48b4, 0x15c68958,
  0x0f1c0b1c, 0x0d3052b5, 0x1626d509, 0x0ab7cc80, 0x18823ab6, 0x1c2a8633, 0x144b31d4, 0x00f581ba,
  0x1d68405e, 0x04792c72, 0x0e2195f0, 0x16d21532, 0x1a1b1e50, 0x010d99ec, 0x19216b2c, 0x016796a1
]

theorem dir_A_29_12_13_v2 : checkValidList 29 13 dir_A_29_12_13_c2 = true := rfl
theorem dir_A_29_12_13_p2 : checkPairs 12 dir_A_29_12_13_c2 = true := rfl
theorem dir_A_29_12_13_ok2 : IsConstantWeightCode 29 12 13 dir_A_29_12_13_c2 :=
  direct_chunk_sound 29 12 13 (by decide) (by decide) dir_A_29_12_13_c2 dir_A_29_12_13_v2 dir_A_29_12_13_p2

def dir_A_29_12_13_c3 : List Nat :=
[
  0x16c8e18a, 0x042265be, 0x1281caf8, 0x0cc84ae3, 0x1a5aa324, 0x030a727c, 0x04cc513d, 0x1309295b,
  0x112570f2, 0x10335c27, 0x1348942f, 0x04bcaac8, 0x11e0f648, 0x12aa78c1, 0x0216a6f2, 0x121f058e,
  0x085e1393, 0x0a184577, 0x09dc45c8, 0x0f82c46a, 0x0534496b, 0x01b8e4a3, 0x0aa16393, 0x1537124c,
  0x04d6a585, 0x13229b62, 0x064f8163, 0x03b0825f, 0x1ac46c52, 0x0f760451, 0x1a30ac69, 0x1ebc01a1
]

theorem dir_A_29_12_13_v3 : checkValidList 29 13 dir_A_29_12_13_c3 = true := rfl
theorem dir_A_29_12_13_p3 : checkPairs 12 dir_A_29_12_13_c3 = true := rfl
theorem dir_A_29_12_13_ok3 : IsConstantWeightCode 29 12 13 dir_A_29_12_13_c3 :=
  direct_chunk_sound 29 12 13 (by decide) (by decide) dir_A_29_12_13_c3 dir_A_29_12_13_v3 dir_A_29_12_13_p3

def dir_A_29_12_13_c4 : List Nat :=
[
  0x18b62718, 0x195190d9, 0x12750ac3, 0x08f19a64, 0x0f9830d2, 0x037a8989, 0x038e49b2, 0x0b55206e,
  0x09d6f030, 0x1164cd86, 0x0aad3838, 0x12f1310d, 0x0a68be82, 0x1c9e580a, 0x10ad9351, 0x190ad915,
  0x0723e831, 0x0040fcf5, 0x08aad3a8, 0x160d6730, 0x0ee4134a, 0x00ef7502, 0x1989a474, 0x168434ec,
  0x0d4a1cb8, 0x0d0eb740, 0x18a9888f
]

theorem dir_A_29_12_13_v4 : checkValidList 29 13 dir_A_29_12_13_c4 = true := rfl
theorem dir_A_29_12_13_p4 : checkPairs 12 dir_A_29_12_13_c4 = true := rfl
theorem dir_A_29_12_13_ok4 : IsConstantWeightCode 29 12 13 dir_A_29_12_13_c4 :=
  direct_chunk_sound 29 12 13 (by decide) (by decide) dir_A_29_12_13_c4 dir_A_29_12_13_v4 dir_A_29_12_13_p4

theorem dir_A_29_12_13_x_0_1 : checkCross 12 dir_A_29_12_13_c1 dir_A_29_12_13_c0 = true := rfl
theorem dir_A_29_12_13_x_0_2 : checkCross 12 dir_A_29_12_13_c2 dir_A_29_12_13_c0 = true := rfl
theorem dir_A_29_12_13_x_0_3 : checkCross 12 dir_A_29_12_13_c3 dir_A_29_12_13_c0 = true := rfl
theorem dir_A_29_12_13_x_0_4 : checkCross 12 dir_A_29_12_13_c4 dir_A_29_12_13_c0 = true := rfl
theorem dir_A_29_12_13_x_1_2 : checkCross 12 dir_A_29_12_13_c2 dir_A_29_12_13_c1 = true := rfl
theorem dir_A_29_12_13_x_1_3 : checkCross 12 dir_A_29_12_13_c3 dir_A_29_12_13_c1 = true := rfl
theorem dir_A_29_12_13_x_1_4 : checkCross 12 dir_A_29_12_13_c4 dir_A_29_12_13_c1 = true := rfl
theorem dir_A_29_12_13_x_2_3 : checkCross 12 dir_A_29_12_13_c3 dir_A_29_12_13_c2 = true := rfl
theorem dir_A_29_12_13_x_2_4 : checkCross 12 dir_A_29_12_13_c4 dir_A_29_12_13_c2 = true := rfl
theorem dir_A_29_12_13_x_3_4 : checkCross 12 dir_A_29_12_13_c4 dir_A_29_12_13_c3 = true := rfl

def dir_A_29_12_13_s4 : List Nat := dir_A_29_12_13_c4
theorem dir_A_29_12_13_sok4 : IsConstantWeightCode 29 12 13 dir_A_29_12_13_s4 := dir_A_29_12_13_ok4
def dir_A_29_12_13_s3 : List Nat := dir_A_29_12_13_c3 ++ dir_A_29_12_13_s4
theorem dir_A_29_12_13_xs_3 : ∀ x ∈ dir_A_29_12_13_c3, ∀ y ∈ dir_A_29_12_13_s4, x ≠ y ∧ 12 ≤ hammingDistN 29 x y := by
  intro x hx y hy
  exact checkCross_sound 29 12 (by decide) (by decide) dir_A_29_12_13_c4 (fun u hu => (dir_A_29_12_13_ok4.1 u hu).1) dir_A_29_12_13_c3 (fun u hu => (dir_A_29_12_13_ok3.1 u hu).1) dir_A_29_12_13_x_3_4 x hx y hy
theorem dir_A_29_12_13_sok3 : IsConstantWeightCode 29 12 13 dir_A_29_12_13_s3 :=
  code_append_sound 29 12 13 dir_A_29_12_13_c3 dir_A_29_12_13_s4 dir_A_29_12_13_ok3 dir_A_29_12_13_sok4 dir_A_29_12_13_xs_3

def dir_A_29_12_13_s2 : List Nat := dir_A_29_12_13_c2 ++ dir_A_29_12_13_s3
theorem dir_A_29_12_13_xs_2 : ∀ x ∈ dir_A_29_12_13_c2, ∀ y ∈ dir_A_29_12_13_s3, x ≠ y ∧ 12 ≤ hammingDistN 29 x y := by
  intro x hx y hy
  rcases List.mem_append.mp hy with h3 | hrest3
  · exact checkCross_sound 29 12 (by decide) (by decide) dir_A_29_12_13_c3 (fun u hu => (dir_A_29_12_13_ok3.1 u hu).1) dir_A_29_12_13_c2 (fun u hu => (dir_A_29_12_13_ok2.1 u hu).1) dir_A_29_12_13_x_2_3 x hx y h3
  exact checkCross_sound 29 12 (by decide) (by decide) dir_A_29_12_13_c4 (fun u hu => (dir_A_29_12_13_ok4.1 u hu).1) dir_A_29_12_13_c2 (fun u hu => (dir_A_29_12_13_ok2.1 u hu).1) dir_A_29_12_13_x_2_4 x hx y hrest3
theorem dir_A_29_12_13_sok2 : IsConstantWeightCode 29 12 13 dir_A_29_12_13_s2 :=
  code_append_sound 29 12 13 dir_A_29_12_13_c2 dir_A_29_12_13_s3 dir_A_29_12_13_ok2 dir_A_29_12_13_sok3 dir_A_29_12_13_xs_2

def dir_A_29_12_13_s1 : List Nat := dir_A_29_12_13_c1 ++ dir_A_29_12_13_s2
theorem dir_A_29_12_13_xs_1 : ∀ x ∈ dir_A_29_12_13_c1, ∀ y ∈ dir_A_29_12_13_s2, x ≠ y ∧ 12 ≤ hammingDistN 29 x y := by
  intro x hx y hy
  rcases List.mem_append.mp hy with h2 | hrest2
  · exact checkCross_sound 29 12 (by decide) (by decide) dir_A_29_12_13_c2 (fun u hu => (dir_A_29_12_13_ok2.1 u hu).1) dir_A_29_12_13_c1 (fun u hu => (dir_A_29_12_13_ok1.1 u hu).1) dir_A_29_12_13_x_1_2 x hx y h2
  rcases List.mem_append.mp hrest2 with h3 | hrest3
  · exact checkCross_sound 29 12 (by decide) (by decide) dir_A_29_12_13_c3 (fun u hu => (dir_A_29_12_13_ok3.1 u hu).1) dir_A_29_12_13_c1 (fun u hu => (dir_A_29_12_13_ok1.1 u hu).1) dir_A_29_12_13_x_1_3 x hx y h3
  exact checkCross_sound 29 12 (by decide) (by decide) dir_A_29_12_13_c4 (fun u hu => (dir_A_29_12_13_ok4.1 u hu).1) dir_A_29_12_13_c1 (fun u hu => (dir_A_29_12_13_ok1.1 u hu).1) dir_A_29_12_13_x_1_4 x hx y hrest3
theorem dir_A_29_12_13_sok1 : IsConstantWeightCode 29 12 13 dir_A_29_12_13_s1 :=
  code_append_sound 29 12 13 dir_A_29_12_13_c1 dir_A_29_12_13_s2 dir_A_29_12_13_ok1 dir_A_29_12_13_sok2 dir_A_29_12_13_xs_1

def dir_A_29_12_13_s0 : List Nat := dir_A_29_12_13_c0 ++ dir_A_29_12_13_s1
theorem dir_A_29_12_13_xs_0 : ∀ x ∈ dir_A_29_12_13_c0, ∀ y ∈ dir_A_29_12_13_s1, x ≠ y ∧ 12 ≤ hammingDistN 29 x y := by
  intro x hx y hy
  rcases List.mem_append.mp hy with h1 | hrest1
  · exact checkCross_sound 29 12 (by decide) (by decide) dir_A_29_12_13_c1 (fun u hu => (dir_A_29_12_13_ok1.1 u hu).1) dir_A_29_12_13_c0 (fun u hu => (dir_A_29_12_13_ok0.1 u hu).1) dir_A_29_12_13_x_0_1 x hx y h1
  rcases List.mem_append.mp hrest1 with h2 | hrest2
  · exact checkCross_sound 29 12 (by decide) (by decide) dir_A_29_12_13_c2 (fun u hu => (dir_A_29_12_13_ok2.1 u hu).1) dir_A_29_12_13_c0 (fun u hu => (dir_A_29_12_13_ok0.1 u hu).1) dir_A_29_12_13_x_0_2 x hx y h2
  rcases List.mem_append.mp hrest2 with h3 | hrest3
  · exact checkCross_sound 29 12 (by decide) (by decide) dir_A_29_12_13_c3 (fun u hu => (dir_A_29_12_13_ok3.1 u hu).1) dir_A_29_12_13_c0 (fun u hu => (dir_A_29_12_13_ok0.1 u hu).1) dir_A_29_12_13_x_0_3 x hx y h3
  exact checkCross_sound 29 12 (by decide) (by decide) dir_A_29_12_13_c4 (fun u hu => (dir_A_29_12_13_ok4.1 u hu).1) dir_A_29_12_13_c0 (fun u hu => (dir_A_29_12_13_ok0.1 u hu).1) dir_A_29_12_13_x_0_4 x hx y hrest3
theorem dir_A_29_12_13_sok0 : IsConstantWeightCode 29 12 13 dir_A_29_12_13_s0 :=
  code_append_sound 29 12 13 dir_A_29_12_13_c0 dir_A_29_12_13_s1 dir_A_29_12_13_ok0 dir_A_29_12_13_sok1 dir_A_29_12_13_xs_0

def code_A_29_12_13 : List Nat := dir_A_29_12_13_s0

theorem world_record_A_29_12_13 :
    ∃ C : List Nat, IsConstantWeightCode 29 12 13 C ∧ C.length = 155 ∧ 155 > 154 := by
  refine ⟨code_A_29_12_13, dir_A_29_12_13_sok0, rfl, by decide⟩


-- ============================================================
-- Record: A(29, 12, 12) >= 129 (beats 121, Brouwer=121)
-- ============================================================

def dir_A_29_12_12_c0 : List Nat :=
[
  0x040deb90, 0x0c1e10cd, 0x0206f5c8, 0x0a150e95, 0x060b1e58, 0x0e18e505, 0x011b6133, 0x09089a6e,
  0x05168aa3, 0x0f038436, 0x0081bd72, 0x0892462f, 0x048c56e2, 0x028748ba, 0x068aa32a, 0x019adc41,
  0x0989271c, 0x0d84cc8c, 0x121c62a9, 0x07826691, 0x0f823944, 0x0040deb9, 0x085325e4, 0x044d3529,
  0x025411f3, 0x0a55d02c, 0x064bc0e1, 0x094844d7, 0x0556541a, 0x035d4a42, 0x1487b0a4, 0x00c163cb
]

theorem dir_A_29_12_12_v0 : checkValidList 29 12 dir_A_29_12_12_c0 = true := rfl
theorem dir_A_29_12_12_p0 : checkPairs 12 dir_A_29_12_12_c0 = true := rfl
theorem dir_A_29_12_12_ok0 : IsConstantWeightCode 29 12 12 dir_A_29_12_12_c0 :=
  direct_chunk_sound 29 12 12 (by decide) (by decide) dir_A_29_12_12_c0 dir_A_29_12_12_v0 dir_A_29_12_12_p0

def dir_A_29_12_12_c1 : List Nat :=
[
  0x08d29896, 0x04cc885b, 0x02c79603, 0x01da02f8, 0x0dc41235, 0x07d11ca0, 0x002f823d, 0x00167a74,
  0x042269ad, 0x0c90d358, 0x0a3a8ca8, 0x06249c65, 0x0134e30e, 0x09dc7180, 0x0539089e, 0x033216c6,
  0x0f2c060b, 0x08bdc412, 0x0cb02f82, 0x02a8ca87, 0x06a52117, 0x09a6a521, 0x0ba050e9, 0x07be4024,
  0x006f5c84, 0x0462b714, 0x08744d49, 0x0a4b090f, 0x0a7a5211, 0x066442dc, 0x0b613322, 0x04e30a66
]

theorem dir_A_29_12_12_v1 : checkValidList 29 12 dir_A_29_12_12_c1 = true := rfl
theorem dir_A_29_12_12_p1 : checkPairs 12 dir_A_29_12_12_c1 = true := rfl
theorem dir_A_29_12_12_ok1 : IsConstantWeightCode 29 12 12 dir_A_29_12_12_c1 :=
  direct_chunk_sound 29 12 12 (by decide) (by decide) dir_A_29_12_12_c1 dir_A_29_12_12_v1 dir_A_29_12_12_p1

def dir_A_29_12_12_c2 : List Nat :=
[
  0x02e8143e, 0x01f580c5, 0x0deb9008, 0x0be08e50, 0x127e2502, 0x1c66c007, 0x1078d0ca, 0x13654431,
  0x19704aa4, 0x14f48628, 0x11e20c8b, 0x1633102b, 0x1a2d00e6, 0x10380e73, 0x17287118, 0x13259a88,
  0x152e84d0, 0x1930941d, 0x11236f40, 0x0b0db051, 0x14b45891, 0x18aa485c, 0x08b93825, 0x11a2d232,
  0x16b98940, 0x1c49423a, 0x1844a9aa, 0x134ac60c, 0x1d522309, 0x1541d854, 0x05681bc1, 0x1c4c2e44
]

theorem dir_A_29_12_12_v2 : checkValidList 29 12 dir_A_29_12_12_c2 = true := rfl
theorem dir_A_29_12_12_p2 : checkPairs 12 dir_A_29_12_12_c2 = true := rfl
theorem dir_A_29_12_12_ok2 : IsConstantWeightCode 29 12 12 dir_A_29_12_12_c2 :=
  direct_chunk_sound 29 12 12 (by decide) (by decide) dir_A_29_12_12_c2 dir_A_29_12_12_v2 dir_A_29_12_12_p2

def dir_A_29_12_12_c3 : List Nat :=
[
  0x1ac3e110, 0x12d01a4d, 0x14db0415, 0x18c514d8, 0x1bd88023, 0x15c06526, 0x161c9216, 0x1a0282db,
  0x12117986, 0x1c099c83, 0x18047713, 0x10178c4e, 0x1f140878, 0x130a18b5, 0x03118769, 0x191f1620,
  0x1290c4f4, 0x1c8821f1, 0x1885ca61, 0x1166116c, 0x1d9340c2, 0x118d500f, 0x015c8d34, 0x0ab72248,
  0x0903d385, 0x0740b08f, 0x0670e832, 0x11840bd6, 0x0c2e1932, 0x0c21744e, 0x1a425c62, 0x1151a692
]

theorem dir_A_29_12_12_v3 : checkValidList 29 12 dir_A_29_12_12_c3 = true := rfl
theorem dir_A_29_12_12_p3 : checkPairs 12 dir_A_29_12_12_c3 = true := rfl
theorem dir_A_29_12_12_ok3 : IsConstantWeightCode 29 12 12 dir_A_29_12_12_c3 :=
  direct_chunk_sound 29 12 12 (by decide) (by decide) dir_A_29_12_12_c3 dir_A_29_12_12_v3 dir_A_29_12_12_p3

def dir_A_29_12_12_c4 : List Nat :=
[
  0x1e0017ac
]

theorem dir_A_29_12_12_v4 : checkValidList 29 12 dir_A_29_12_12_c4 = true := rfl
theorem dir_A_29_12_12_p4 : checkPairs 12 dir_A_29_12_12_c4 = true := rfl
theorem dir_A_29_12_12_ok4 : IsConstantWeightCode 29 12 12 dir_A_29_12_12_c4 :=
  direct_chunk_sound 29 12 12 (by decide) (by decide) dir_A_29_12_12_c4 dir_A_29_12_12_v4 dir_A_29_12_12_p4

theorem dir_A_29_12_12_x_0_1 : checkCross 12 dir_A_29_12_12_c1 dir_A_29_12_12_c0 = true := rfl
theorem dir_A_29_12_12_x_0_2 : checkCross 12 dir_A_29_12_12_c2 dir_A_29_12_12_c0 = true := rfl
theorem dir_A_29_12_12_x_0_3 : checkCross 12 dir_A_29_12_12_c3 dir_A_29_12_12_c0 = true := rfl
theorem dir_A_29_12_12_x_0_4 : checkCross 12 dir_A_29_12_12_c4 dir_A_29_12_12_c0 = true := rfl
theorem dir_A_29_12_12_x_1_2 : checkCross 12 dir_A_29_12_12_c2 dir_A_29_12_12_c1 = true := rfl
theorem dir_A_29_12_12_x_1_3 : checkCross 12 dir_A_29_12_12_c3 dir_A_29_12_12_c1 = true := rfl
theorem dir_A_29_12_12_x_1_4 : checkCross 12 dir_A_29_12_12_c4 dir_A_29_12_12_c1 = true := rfl
theorem dir_A_29_12_12_x_2_3 : checkCross 12 dir_A_29_12_12_c3 dir_A_29_12_12_c2 = true := rfl
theorem dir_A_29_12_12_x_2_4 : checkCross 12 dir_A_29_12_12_c4 dir_A_29_12_12_c2 = true := rfl
theorem dir_A_29_12_12_x_3_4 : checkCross 12 dir_A_29_12_12_c4 dir_A_29_12_12_c3 = true := rfl

def dir_A_29_12_12_s4 : List Nat := dir_A_29_12_12_c4
theorem dir_A_29_12_12_sok4 : IsConstantWeightCode 29 12 12 dir_A_29_12_12_s4 := dir_A_29_12_12_ok4
def dir_A_29_12_12_s3 : List Nat := dir_A_29_12_12_c3 ++ dir_A_29_12_12_s4
theorem dir_A_29_12_12_xs_3 : ∀ x ∈ dir_A_29_12_12_c3, ∀ y ∈ dir_A_29_12_12_s4, x ≠ y ∧ 12 ≤ hammingDistN 29 x y := by
  intro x hx y hy
  exact checkCross_sound 29 12 (by decide) (by decide) dir_A_29_12_12_c4 (fun u hu => (dir_A_29_12_12_ok4.1 u hu).1) dir_A_29_12_12_c3 (fun u hu => (dir_A_29_12_12_ok3.1 u hu).1) dir_A_29_12_12_x_3_4 x hx y hy
theorem dir_A_29_12_12_sok3 : IsConstantWeightCode 29 12 12 dir_A_29_12_12_s3 :=
  code_append_sound 29 12 12 dir_A_29_12_12_c3 dir_A_29_12_12_s4 dir_A_29_12_12_ok3 dir_A_29_12_12_sok4 dir_A_29_12_12_xs_3

def dir_A_29_12_12_s2 : List Nat := dir_A_29_12_12_c2 ++ dir_A_29_12_12_s3
theorem dir_A_29_12_12_xs_2 : ∀ x ∈ dir_A_29_12_12_c2, ∀ y ∈ dir_A_29_12_12_s3, x ≠ y ∧ 12 ≤ hammingDistN 29 x y := by
  intro x hx y hy
  rcases List.mem_append.mp hy with h3 | hrest3
  · exact checkCross_sound 29 12 (by decide) (by decide) dir_A_29_12_12_c3 (fun u hu => (dir_A_29_12_12_ok3.1 u hu).1) dir_A_29_12_12_c2 (fun u hu => (dir_A_29_12_12_ok2.1 u hu).1) dir_A_29_12_12_x_2_3 x hx y h3
  exact checkCross_sound 29 12 (by decide) (by decide) dir_A_29_12_12_c4 (fun u hu => (dir_A_29_12_12_ok4.1 u hu).1) dir_A_29_12_12_c2 (fun u hu => (dir_A_29_12_12_ok2.1 u hu).1) dir_A_29_12_12_x_2_4 x hx y hrest3
theorem dir_A_29_12_12_sok2 : IsConstantWeightCode 29 12 12 dir_A_29_12_12_s2 :=
  code_append_sound 29 12 12 dir_A_29_12_12_c2 dir_A_29_12_12_s3 dir_A_29_12_12_ok2 dir_A_29_12_12_sok3 dir_A_29_12_12_xs_2

def dir_A_29_12_12_s1 : List Nat := dir_A_29_12_12_c1 ++ dir_A_29_12_12_s2
theorem dir_A_29_12_12_xs_1 : ∀ x ∈ dir_A_29_12_12_c1, ∀ y ∈ dir_A_29_12_12_s2, x ≠ y ∧ 12 ≤ hammingDistN 29 x y := by
  intro x hx y hy
  rcases List.mem_append.mp hy with h2 | hrest2
  · exact checkCross_sound 29 12 (by decide) (by decide) dir_A_29_12_12_c2 (fun u hu => (dir_A_29_12_12_ok2.1 u hu).1) dir_A_29_12_12_c1 (fun u hu => (dir_A_29_12_12_ok1.1 u hu).1) dir_A_29_12_12_x_1_2 x hx y h2
  rcases List.mem_append.mp hrest2 with h3 | hrest3
  · exact checkCross_sound 29 12 (by decide) (by decide) dir_A_29_12_12_c3 (fun u hu => (dir_A_29_12_12_ok3.1 u hu).1) dir_A_29_12_12_c1 (fun u hu => (dir_A_29_12_12_ok1.1 u hu).1) dir_A_29_12_12_x_1_3 x hx y h3
  exact checkCross_sound 29 12 (by decide) (by decide) dir_A_29_12_12_c4 (fun u hu => (dir_A_29_12_12_ok4.1 u hu).1) dir_A_29_12_12_c1 (fun u hu => (dir_A_29_12_12_ok1.1 u hu).1) dir_A_29_12_12_x_1_4 x hx y hrest3
theorem dir_A_29_12_12_sok1 : IsConstantWeightCode 29 12 12 dir_A_29_12_12_s1 :=
  code_append_sound 29 12 12 dir_A_29_12_12_c1 dir_A_29_12_12_s2 dir_A_29_12_12_ok1 dir_A_29_12_12_sok2 dir_A_29_12_12_xs_1

def dir_A_29_12_12_s0 : List Nat := dir_A_29_12_12_c0 ++ dir_A_29_12_12_s1
theorem dir_A_29_12_12_xs_0 : ∀ x ∈ dir_A_29_12_12_c0, ∀ y ∈ dir_A_29_12_12_s1, x ≠ y ∧ 12 ≤ hammingDistN 29 x y := by
  intro x hx y hy
  rcases List.mem_append.mp hy with h1 | hrest1
  · exact checkCross_sound 29 12 (by decide) (by decide) dir_A_29_12_12_c1 (fun u hu => (dir_A_29_12_12_ok1.1 u hu).1) dir_A_29_12_12_c0 (fun u hu => (dir_A_29_12_12_ok0.1 u hu).1) dir_A_29_12_12_x_0_1 x hx y h1
  rcases List.mem_append.mp hrest1 with h2 | hrest2
  · exact checkCross_sound 29 12 (by decide) (by decide) dir_A_29_12_12_c2 (fun u hu => (dir_A_29_12_12_ok2.1 u hu).1) dir_A_29_12_12_c0 (fun u hu => (dir_A_29_12_12_ok0.1 u hu).1) dir_A_29_12_12_x_0_2 x hx y h2
  rcases List.mem_append.mp hrest2 with h3 | hrest3
  · exact checkCross_sound 29 12 (by decide) (by decide) dir_A_29_12_12_c3 (fun u hu => (dir_A_29_12_12_ok3.1 u hu).1) dir_A_29_12_12_c0 (fun u hu => (dir_A_29_12_12_ok0.1 u hu).1) dir_A_29_12_12_x_0_3 x hx y h3
  exact checkCross_sound 29 12 (by decide) (by decide) dir_A_29_12_12_c4 (fun u hu => (dir_A_29_12_12_ok4.1 u hu).1) dir_A_29_12_12_c0 (fun u hu => (dir_A_29_12_12_ok0.1 u hu).1) dir_A_29_12_12_x_0_4 x hx y hrest3
theorem dir_A_29_12_12_sok0 : IsConstantWeightCode 29 12 12 dir_A_29_12_12_s0 :=
  code_append_sound 29 12 12 dir_A_29_12_12_c0 dir_A_29_12_12_s1 dir_A_29_12_12_ok0 dir_A_29_12_12_sok1 dir_A_29_12_12_xs_0

def code_A_29_12_12 : List Nat := dir_A_29_12_12_s0

theorem world_record_A_29_12_12 :
    ∃ C : List Nat, IsConstantWeightCode 29 12 12 C ∧ C.length = 129 ∧ 129 > 121 := by
  refine ⟨code_A_29_12_12, dir_A_29_12_12_sok0, rfl, by decide⟩


-- ============================================================
-- Record: A(28, 12, 11) >= 71 (beats 65, Brouwer=65)
-- ============================================================

def dir_A_28_12_11_c0 : List Nat :=
[
  0x1518743, 0x2739190, 0xc63025a, 0x98c4a1a, 0x4df0b00, 0x80293cd, 0x2a6c072, 0x184d6a1,
  0x1662913, 0x841b634, 0x3474524, 0x0b9128b, 0x4c0b0d3, 0x35c920c, 0xc54ac0a, 0x428bb18,
  0x9756280, 0xce45510, 0x7e2a600, 0x507b884, 0x6051317, 0x61a258c, 0x2443fc0, 0x0c489bc,
  0x2ca7814, 0x14a506b, 0x30460dd, 0x901e929, 0x73c4403, 0x1dc2470, 0x92d9051, 0x8761864
]

theorem dir_A_28_12_11_v0 : checkValidList 28 11 dir_A_28_12_11_c0 = true := rfl
theorem dir_A_28_12_11_p0 : checkPairs 12 dir_A_28_12_11_c0 = true := rfl
theorem dir_A_28_12_11_ok0 : IsConstantWeightCode 28 12 11 dir_A_28_12_11_c0 :=
  direct_chunk_sound 28 12 11 (by decide) (by decide) dir_A_28_12_11_c0 dir_A_28_12_11_v0 dir_A_28_12_11_p0

def dir_A_28_12_11_c1 : List Nat :=
[
  0x43486d4, 0x6506266, 0xa1451aa, 0xa3828d2, 0x112a2ba, 0x230b469, 0x00a0f76, 0x22b6341,
  0x1250cea, 0x8a34986, 0x7498832, 0x942ccd0, 0x26846b8, 0xa60da03, 0x1097592, 0x03da126,
  0xb20851e, 0xad02319, 0x8974449, 0x32819a5, 0x026760e, 0xf023170, 0xc2027a3, 0xd4c01c6,
  0x06b8c0d, 0xa0f8682, 0x1e1314c, 0xc095ae0, 0x2d20ca3, 0xf411489, 0x011d85e, 0x47049c9
]

theorem dir_A_28_12_11_v1 : checkValidList 28 11 dir_A_28_12_11_c1 = true := rfl
theorem dir_A_28_12_11_p1 : checkPairs 12 dir_A_28_12_11_c1 = true := rfl
theorem dir_A_28_12_11_ok1 : IsConstantWeightCode 28 12 11 dir_A_28_12_11_c1 :=
  direct_chunk_sound 28 12 11 (by decide) (by decide) dir_A_28_12_11_c1 dir_A_28_12_11_v1 dir_A_28_12_11_p1

def dir_A_28_12_11_c2 : List Nat :=
[
  0xb9180e4, 0x4336c30, 0xc8c302d, 0x483952a, 0x91a3e01, 0xe888d41, 0x592c115
]

theorem dir_A_28_12_11_v2 : checkValidList 28 11 dir_A_28_12_11_c2 = true := rfl
theorem dir_A_28_12_11_p2 : checkPairs 12 dir_A_28_12_11_c2 = true := rfl
theorem dir_A_28_12_11_ok2 : IsConstantWeightCode 28 12 11 dir_A_28_12_11_c2 :=
  direct_chunk_sound 28 12 11 (by decide) (by decide) dir_A_28_12_11_c2 dir_A_28_12_11_v2 dir_A_28_12_11_p2

theorem dir_A_28_12_11_x_0_1 : checkCross 12 dir_A_28_12_11_c1 dir_A_28_12_11_c0 = true := rfl
theorem dir_A_28_12_11_x_0_2 : checkCross 12 dir_A_28_12_11_c2 dir_A_28_12_11_c0 = true := rfl
theorem dir_A_28_12_11_x_1_2 : checkCross 12 dir_A_28_12_11_c2 dir_A_28_12_11_c1 = true := rfl

def dir_A_28_12_11_s2 : List Nat := dir_A_28_12_11_c2
theorem dir_A_28_12_11_sok2 : IsConstantWeightCode 28 12 11 dir_A_28_12_11_s2 := dir_A_28_12_11_ok2
def dir_A_28_12_11_s1 : List Nat := dir_A_28_12_11_c1 ++ dir_A_28_12_11_s2
theorem dir_A_28_12_11_xs_1 : ∀ x ∈ dir_A_28_12_11_c1, ∀ y ∈ dir_A_28_12_11_s2, x ≠ y ∧ 12 ≤ hammingDistN 28 x y := by
  intro x hx y hy
  exact checkCross_sound 28 12 (by decide) (by decide) dir_A_28_12_11_c2 (fun u hu => (dir_A_28_12_11_ok2.1 u hu).1) dir_A_28_12_11_c1 (fun u hu => (dir_A_28_12_11_ok1.1 u hu).1) dir_A_28_12_11_x_1_2 x hx y hy
theorem dir_A_28_12_11_sok1 : IsConstantWeightCode 28 12 11 dir_A_28_12_11_s1 :=
  code_append_sound 28 12 11 dir_A_28_12_11_c1 dir_A_28_12_11_s2 dir_A_28_12_11_ok1 dir_A_28_12_11_sok2 dir_A_28_12_11_xs_1

def dir_A_28_12_11_s0 : List Nat := dir_A_28_12_11_c0 ++ dir_A_28_12_11_s1
theorem dir_A_28_12_11_xs_0 : ∀ x ∈ dir_A_28_12_11_c0, ∀ y ∈ dir_A_28_12_11_s1, x ≠ y ∧ 12 ≤ hammingDistN 28 x y := by
  intro x hx y hy
  rcases List.mem_append.mp hy with h1 | hrest1
  · exact checkCross_sound 28 12 (by decide) (by decide) dir_A_28_12_11_c1 (fun u hu => (dir_A_28_12_11_ok1.1 u hu).1) dir_A_28_12_11_c0 (fun u hu => (dir_A_28_12_11_ok0.1 u hu).1) dir_A_28_12_11_x_0_1 x hx y h1
  exact checkCross_sound 28 12 (by decide) (by decide) dir_A_28_12_11_c2 (fun u hu => (dir_A_28_12_11_ok2.1 u hu).1) dir_A_28_12_11_c0 (fun u hu => (dir_A_28_12_11_ok0.1 u hu).1) dir_A_28_12_11_x_0_2 x hx y hrest1
theorem dir_A_28_12_11_sok0 : IsConstantWeightCode 28 12 11 dir_A_28_12_11_s0 :=
  code_append_sound 28 12 11 dir_A_28_12_11_c0 dir_A_28_12_11_s1 dir_A_28_12_11_ok0 dir_A_28_12_11_sok1 dir_A_28_12_11_xs_0

def code_A_28_12_11 : List Nat := dir_A_28_12_11_s0

theorem world_record_A_28_12_11 :
    ∃ C : List Nat, IsConstantWeightCode 28 12 11 C ∧ C.length = 71 ∧ 71 > 65 := by
  refine ⟨code_A_28_12_11, dir_A_28_12_11_sok0, rfl, by decide⟩


-- ============================================================
-- Record: A(27, 12, 11) >= 58 (beats 54, Brouwer=54)
-- ============================================================

def dir_A_27_12_11_c0 : List Nat :=
[
  0x011a7aa, 0x658c914, 0x222e847, 0x23420f9, 0x21f2b40, 0x2d2b828, 0x007d91a, 0x51b9121,
  0x18728a3, 0x2a05a9c, 0x2b60626, 0x526e428, 0x4a9aa24, 0x0b83cc2, 0x1ec2918, 0x1210c7e,
  0x0e141cb, 0x08a627a, 0x1889716, 0x5142e94, 0x41271cc, 0x580c0f5, 0x02cd2a3, 0x2c4e492,
  0x145b270, 0x30ba09c, 0x1917419, 0x4bf4090, 0x03a8e19, 0x2465649, 0x4648f42, 0x05e3017
]

theorem dir_A_27_12_11_v0 : checkValidList 27 11 dir_A_27_12_11_c0 = true := rfl
theorem dir_A_27_12_11_p0 : checkPairs 12 dir_A_27_12_11_c0 = true := rfl
theorem dir_A_27_12_11_ok0 : IsConstantWeightCode 27 12 11 dir_A_27_12_11_c0 :=
  direct_chunk_sound 27 12 11 (by decide) (by decide) dir_A_27_12_11_c0 dir_A_27_12_11_v0 dir_A_27_12_11_p0

def dir_A_27_12_11_c1 : List Nat :=
[
  0x3c91845, 0x6259415, 0x07519a4, 0x3a691c0, 0x0636714, 0x6412a1b, 0x153ccc0, 0x4c21d91,
  0x70c48ca, 0x570909a, 0x4944b29, 0x40b06c7, 0x3203f21, 0x3794228, 0x20955f0, 0x0486cad,
  0x5f22241, 0x3124393, 0x0dc82cc, 0x5425a26, 0x691d242, 0x344812f, 0x4cd142a, 0x13c4545,
  0x688a549, 0x66a21a2
]

theorem dir_A_27_12_11_v1 : checkValidList 27 11 dir_A_27_12_11_c1 = true := rfl
theorem dir_A_27_12_11_p1 : checkPairs 12 dir_A_27_12_11_c1 = true := rfl
theorem dir_A_27_12_11_ok1 : IsConstantWeightCode 27 12 11 dir_A_27_12_11_c1 :=
  direct_chunk_sound 27 12 11 (by decide) (by decide) dir_A_27_12_11_c1 dir_A_27_12_11_v1 dir_A_27_12_11_p1

theorem dir_A_27_12_11_x_0_1 : checkCross 12 dir_A_27_12_11_c1 dir_A_27_12_11_c0 = true := rfl

def dir_A_27_12_11_s1 : List Nat := dir_A_27_12_11_c1
theorem dir_A_27_12_11_sok1 : IsConstantWeightCode 27 12 11 dir_A_27_12_11_s1 := dir_A_27_12_11_ok1
def dir_A_27_12_11_s0 : List Nat := dir_A_27_12_11_c0 ++ dir_A_27_12_11_s1
theorem dir_A_27_12_11_xs_0 : ∀ x ∈ dir_A_27_12_11_c0, ∀ y ∈ dir_A_27_12_11_s1, x ≠ y ∧ 12 ≤ hammingDistN 27 x y := by
  intro x hx y hy
  exact checkCross_sound 27 12 (by decide) (by decide) dir_A_27_12_11_c1 (fun u hu => (dir_A_27_12_11_ok1.1 u hu).1) dir_A_27_12_11_c0 (fun u hu => (dir_A_27_12_11_ok0.1 u hu).1) dir_A_27_12_11_x_0_1 x hx y hy
theorem dir_A_27_12_11_sok0 : IsConstantWeightCode 27 12 11 dir_A_27_12_11_s0 :=
  code_append_sound 27 12 11 dir_A_27_12_11_c0 dir_A_27_12_11_s1 dir_A_27_12_11_ok0 dir_A_27_12_11_sok1 dir_A_27_12_11_xs_0

def code_A_27_12_11 : List Nat := dir_A_27_12_11_s0

theorem world_record_A_27_12_11 :
    ∃ C : List Nat, IsConstantWeightCode 27 12 11 C ∧ C.length = 58 ∧ 58 > 54 := by
  refine ⟨code_A_27_12_11, dir_A_27_12_11_sok0, rfl, by decide⟩


-- ============================================================
-- Broken-Model Negative Controls (5 Independent Failure Modes)
-- ============================================================

theorem neg_ctrl_duplicate_word :
    ¬ IsConstantWeightCode 32 12 15 [0x7036cf90, 0x7036cf90] := by
  intro ⟨_, hpw⟩
  have hne : (0x7036cf90 : Nat) ≠ 0x7036cf90 :=
    ((List.pairwise_cons.mp hpw).1 0x7036cf90 (List.mem_cons_self ..)).1
  exact hne rfl

theorem neg_ctrl_wrong_weight :
    ¬ IsConstantWeightCode 32 12 15 [0x7036cf91] := by
  intro ⟨hv, _⟩
  have hw := (hv 0x7036cf91 (List.mem_cons_self ..)).2
  have hbad : weightN 32 0x7036cf91 = 16 := by
    rw [weightN_eq_popcount32_of_lt 32 0x7036cf91 (by decide) (by decide)]
    rfl
  omega

theorem neg_ctrl_distance_violation :
    ¬ IsConstantWeightCode 32 12 15 [0x7036cf90, 0x7036cf81] := by
  intro ⟨_, hpw⟩
  have hd : 12 ≤ hammingDistN 32 0x7036cf90 0x7036cf81 :=
    ((List.pairwise_cons.mp hpw).1 0x7036cf81 (List.mem_cons_self ..)).2
  have h2 : hammingDistN 32 0x7036cf90 0x7036cf81 = 2 := by
    unfold hammingDistN
    rw [weightN_eq_popcount32_of_lt 32 (0x7036cf90 ^^^ 0x7036cf81) (by decide) (by decide)]
    rfl
  omega

theorem neg_ctrl_out_of_range_bit :
    ¬ IsConstantWeightCode 32 12 15 [0x17036cf90] := by
  intro ⟨hv, _⟩
  have hlt := (hv 0x17036cf90 (List.mem_cons_self ..)).1
  have hge : 2 ^ 32 ≤ 0x17036cf90 := by decide
  omega

theorem neg_ctrl_corrupted_champion_word :
    ¬ IsConstantWeightCode 32 12 15 (0x7036cf91 :: code_A_32_12_15) := by
  intro ⟨hv, _⟩
  have hw := (hv 0x7036cf91 (List.mem_cons_self ..)).2
  have hbad : weightN 32 0x7036cf91 = 16 := by
    rw [weightN_eq_popcount32_of_lt 32 0x7036cf91 (by decide) (by decide)]
    rfl
  omega

end BrouwerCwcD12Wave2WorldRecords

#print axioms BrouwerCwcD12Wave2WorldRecords.hammingDist_add_two_overlap
#print axioms BrouwerCwcD12Wave2WorldRecords.xor_coset_isometry
#print axioms BrouwerCwcD12Wave2WorldRecords.bch32_min_weight
#print axioms BrouwerCwcD12Wave2WorldRecords.bch_extension_sound
#print axioms BrouwerCwcD12Wave2WorldRecords.direct_chunk_sound

#print axioms BrouwerCwcD12Wave2WorldRecords.world_record_A_32_12_15

#print axioms BrouwerCwcD12Wave2WorldRecords.world_record_A_32_12_13

#print axioms BrouwerCwcD12Wave2WorldRecords.world_record_A_30_12_15

#print axioms BrouwerCwcD12Wave2WorldRecords.world_record_A_30_12_14

#print axioms BrouwerCwcD12Wave2WorldRecords.world_record_A_32_12_11

#print axioms BrouwerCwcD12Wave2WorldRecords.world_record_A_29_12_14

#print axioms BrouwerCwcD12Wave2WorldRecords.world_record_A_29_12_13

#print axioms BrouwerCwcD12Wave2WorldRecords.world_record_A_29_12_12

#print axioms BrouwerCwcD12Wave2WorldRecords.world_record_A_28_12_11

#print axioms BrouwerCwcD12Wave2WorldRecords.world_record_A_27_12_11

#print axioms BrouwerCwcD12Wave2WorldRecords.neg_ctrl_duplicate_word

#print axioms BrouwerCwcD12Wave2WorldRecords.neg_ctrl_wrong_weight

#print axioms BrouwerCwcD12Wave2WorldRecords.neg_ctrl_distance_violation

#print axioms BrouwerCwcD12Wave2WorldRecords.neg_ctrl_out_of_range_bit

#print axioms BrouwerCwcD12Wave2WorldRecords.neg_ctrl_corrupted_champion_word
