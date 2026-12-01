/-
  MatMulUBSparse.lean
  Standalone Official Lean 4.36.0 Pure-Kernel Sparse Verifier Bridge (Zero Mathlib, Standard Core Axioms Only).
  Provides:
    1. Polymorphic fixed-depth binary trie `BinTrie α d` (`get`, `modify`, `allPred`) with exact soundness.
    2. `evalSparse` linear-combination evaluator & universal Kronecker / Oblique-Projection sparse-list bridges:
       - `evalSparse_kronSp`
       - `evalSparse_projUSp`
       - `evalSparse_projWSp`
    3. Pure-kernel checkers (verified via `rfl` / kernel reduction only):
       - `accumBrent_sound`: certifies base atoms (`IsBrentDecompZ m n p R D U V W`) in < 0.2s!
       - `accumKRRow_sound`: certifies Khatri-Rao nullspace equation `hN` for row `s` in one 2D trie pass!
       - `accumZeroRow_sound`: certifies dropped-term elimination equation `hZero` for dropped `r`!
       - `checkPiE_sound`: certifies oblique projection `Pi * E = dPi * I`!
       - `checkKept_sound`: certifies `(kept, idxOf)` bijection invariants `hLeft`, `hRight`!
-/
import MatMulUBSoundness

namespace MatMulUB

/-! ## 1. Polymorphic Fixed-Depth Binary Trie `BinTrie` -/

inductive BinTrie (α : Type) : Nat → Type where
  | empty : ∀ {d}, BinTrie α d
  | leaf : α → BinTrie α 0
  | node : ∀ {d}, BinTrie α d → BinTrie α d → BinTrie α (d + 1)

def BinTrie.get {α : Type} (z : α) : ∀ {d : Nat}, BinTrie α d → Nat → α
  | _, .empty, _ => z
  | 0, .leaf v, _ => v
  | _ + 1, .node l r, k =>
      if k % 2 = 0 then l.get z (k / 2) else r.get z (k / 2)

def BinTrie.modify {α : Type} (z : α) (f : α → α) : ∀ {d : Nat}, BinTrie α d → Nat → BinTrie α d
  | 0, .empty, _ => .leaf (f z)
  | 0, .leaf v, _ => .leaf (f v)
  | _ + 1, .empty, k =>
      if k % 2 = 0 then .node (BinTrie.empty.modify z f (k / 2)) .empty
      else .node .empty (BinTrie.empty.modify z f (k / 2))
  | _ + 1, .node l r, k =>
      if k % 2 = 0 then .node (l.modify z f (k / 2)) r
      else .node l (r.modify z f (k / 2))

def BinTrie.allPred {α : Type} (p : α → Bool) : ∀ {d : Nat}, BinTrie α d → Bool
  | _, .empty => true
  | 0, .leaf v => p v
  | _ + 1, .node l r => l.allPred p && r.allPred p

theorem BinTrie.get_empty {α : Type} (z : α) {d : Nat} (k : Nat) :
    (BinTrie.empty (α := α) (d := d)).get z k = z := rfl

private theorem nat_div2_lt {k d : Nat} (h : k < 2 ^ (d + 1)) : k / 2 < 2 ^ d := by
  have hp : 2 ^ (d + 1) = 2 ^ d * 2 := Nat.pow_succ 2 d
  omega

private theorem nat_eq_of_mod2_div2 {a b : Nat} (hm : a % 2 = b % 2) (hd : a / 2 = b / 2) : a = b := by
  omega

theorem BinTrie.get_modify {α : Type} (z : α) (f : α → α) :
    ∀ {d : Nat} (t : BinTrie α d) (k k' : Nat),
      k < 2 ^ d → k' < 2 ^ d →
      (t.modify z f k).get z k' = if k' = k then f (t.get z k') else t.get z k'
  | 0, .empty, k, k', hk, hk' => by
      have h1 : k = 0 := by simp at hk; omega
      have h2 : k' = 0 := by simp at hk'; omega
      subst h1; subst h2
      simp [BinTrie.modify, BinTrie.get]
  | 0, .leaf v, k, k', hk, hk' => by
      have h1 : k = 0 := by simp at hk; omega
      have h2 : k' = 0 := by simp at hk'; omega
      subst h1; subst h2
      simp [BinTrie.modify, BinTrie.get]
  | d + 1, .empty, k, k', hk, hk' => by
      have hkd : k / 2 < 2 ^ d := nat_div2_lt hk
      have hk'd : k' / 2 < 2 ^ d := nat_div2_lt hk'
      by_cases hkm : k % 2 = 0
      · simp only [BinTrie.modify, hkm, ite_true, BinTrie.get]
        by_cases hk'm : k' % 2 = 0
        · simp only [hk'm, ite_true]
          rw [BinTrie.get_modify z f .empty (k / 2) (k' / 2) hkd hk'd]
          by_cases hdiv : k' / 2 = k / 2
          · have heq : k' = k := nat_eq_of_mod2_div2 (by omega) hdiv
            simp only [heq, ite_true, BinTrie.get_empty]
          · have hne : k' ≠ k := fun h => hdiv (congrArg (· / 2) h)
            simp only [hdiv, hne, ite_false, BinTrie.get_empty]
        · have hne : k' ≠ k := fun h => hk'm (h ▸ hkm)
          simp only [hk'm, hne, ite_false]
      · simp only [BinTrie.modify, hkm, ite_false, BinTrie.get]
        by_cases hk'm : k' % 2 = 0
        · have hne : k' ≠ k := fun h => hkm (h ▸ hk'm)
          simp only [hk'm, hne, ite_true, ite_false]
        · simp only [hk'm, ite_false]
          rw [BinTrie.get_modify z f .empty (k / 2) (k' / 2) hkd hk'd]
          by_cases hdiv : k' / 2 = k / 2
          · have heq : k' = k := nat_eq_of_mod2_div2 (by omega) hdiv
            simp only [heq, ite_true, BinTrie.get_empty]
          · have hne : k' ≠ k := fun h => hdiv (congrArg (· / 2) h)
            simp only [hdiv, hne, ite_false, BinTrie.get_empty]
  | d + 1, .node l r, k, k', hk, hk' => by
      have hkd : k / 2 < 2 ^ d := nat_div2_lt hk
      have hk'd : k' / 2 < 2 ^ d := nat_div2_lt hk'
      by_cases hkm : k % 2 = 0
      · simp only [BinTrie.modify, hkm, ite_true, BinTrie.get]
        by_cases hk'm : k' % 2 = 0
        · simp only [hk'm, ite_true]
          rw [BinTrie.get_modify z f l (k / 2) (k' / 2) hkd hk'd]
          by_cases hdiv : k' / 2 = k / 2
          · have heq : k' = k := nat_eq_of_mod2_div2 (by omega) hdiv
            simp only [heq, ite_true]
          · have hne : k' ≠ k := fun h => hdiv (congrArg (· / 2) h)
            simp only [hdiv, hne, ite_false]
        · have hne : k' ≠ k := fun h => hk'm (h ▸ hkm)
          simp only [hk'm, hne, ite_false]
      · simp only [BinTrie.modify, hkm, ite_false, BinTrie.get]
        by_cases hk'm : k' % 2 = 0
        · have hne : k' ≠ k := fun h => hkm (h ▸ hk'm)
          simp only [hk'm, hne, ite_true, ite_false]
        · simp only [hk'm, ite_false]
          rw [BinTrie.get_modify z f r (k / 2) (k' / 2) hkd hk'd]
          by_cases hdiv : k' / 2 = k / 2
          · have heq : k' = k := nat_eq_of_mod2_div2 (by omega) hdiv
            simp only [heq, ite_true]
          · have hne : k' ≠ k := fun h => hdiv (congrArg (· / 2) h)
            simp only [hdiv, hne, ite_false]

theorem BinTrie.allPred_sound {α : Type} {z : α} {p : α → Bool} (hz : p z = true) :
    ∀ {d : Nat} {t : BinTrie α d}, t.allPred p = true → ∀ k, p (t.get z k) = true
  | _, .empty, _, _ => hz
  | 0, .leaf _, h, _ => h
  | _ + 1, .node l r, h, k => by
      simp only [BinTrie.allPred, Bool.and_eq_true] at h
      simp only [BinTrie.get]
      by_cases hm : k % 2 = 0
      · simp only [hm, ite_true]; exact BinTrie.allPred_sound hz h.1 (k / 2)
      · simp only [hm, ite_false]; exact BinTrie.allPred_sound hz h.2 (k / 2)

abbrev IntTrie (d : Nat) := BinTrie Int d
abbrev IntTrie2 (dA dB : Nat) := BinTrie (IntTrie dB) dA

def IntTrie.add {d : Nat} (t : IntTrie d) (k : Nat) (v : Int) : IntTrie d :=
  if v == 0 then t else t.modify 0 (fun x => x + v) k

theorem IntTrie.get_add {d : Nat} (t : IntTrie d) (k k' : Nat)
    (hk : k < 2 ^ d) (hk' : k' < 2 ^ d) (v : Int) :
    (t.add k v).get 0 k' = t.get 0 k' + (if k' = k then v else 0) := by
  simp only [IntTrie.add]
  by_cases hv : v = 0
  · subst hv
    simp only [beq_self_eq_true, ite_true, ite_self, Int.add_zero]
  · have hbeq : (v == 0) = false := beq_false_of_ne hv
    simp only [hbeq, Bool.false_eq_true, ite_false]
    rw [BinTrie.get_modify 0 (fun x => x + v) t k k' hk hk']
    by_cases he : k' = k
    · simp only [he, ite_true]
    · simp only [he, ite_false, Int.add_zero]

def IntTrie.allZero {d : Nat} (t : IntTrie d) : Bool :=
  t.allPred (fun x => x == 0)

theorem IntTrie.allZero_sound {d : Nat} {t : IntTrie d} (h : t.allZero = true) :
    ∀ k, t.get 0 k = 0 := by
  intro k
  have h1 := BinTrie.allPred_sound (z := (0 : Int)) (p := fun x => x == 0) rfl h k
  exact beq_iff_eq.mp h1

def IntTrie2.allZero {dA dB : Nat} (t : IntTrie2 dA dB) : Bool :=
  t.allPred IntTrie.allZero

theorem IntTrie2.allZero_sound {dA dB : Nat} {t : IntTrie2 dA dB} (h : t.allZero = true) :
    ∀ a b, (t.get .empty a).get 0 b = 0 := by
  intro a b
  have h1 := BinTrie.allPred_sound (z := (BinTrie.empty : IntTrie dB)) (p := IntTrie.allZero) rfl h a
  exact IntTrie.allZero_sound h1 b

/-! ## 2. Sparse List Evaluator `evalSparse` & Universal Algebraic Bridges -/

def evalSparse : List (Nat × Int) → Nat → Int
  | [], _ => 0
  | (i, v) :: rest, idx => (if idx = i then v else 0) + evalSparse rest idx

theorem evalSparse_append (xs ys : List (Nat × Int)) (idx : Nat) :
    evalSparse (xs ++ ys) idx = evalSparse xs idx + evalSparse ys idx := by
  induction xs with
  | nil => simp [evalSparse]
  | cons p rest ih =>
      simp only [List.cons_append, evalSparse, ih, Int.add_assoc]

theorem evalSparse_map_scale (c : Int) (xs : List (Nat × Int)) (idx : Nat) :
    evalSparse (xs.map fun p => (p.1, c * p.2)) idx = c * evalSparse xs idx := by
  induction xs with
  | nil => simp [evalSparse]
  | cons p rest ih =>
      simp only [List.map_cons, evalSparse, ih, Int.mul_add]
      by_cases h : idx = p.1
      · simp only [h, ite_true]
      · simp only [h, ite_false, Int.mul_zero]

def listSumInt : List (Nat × Int) → (Nat → Int) → Int
  | [], _ => 0
  | (i, v) :: rest, f => v * f i + listSumInt rest f

theorem sumFin_evalSparse_mul {R : Nat} (xs : List (Nat × Int)) (f : Fin R → Int)
    (hBnd : ∀ p ∈ xs, p.1 < R) :
    sumFin R (fun r => evalSparse xs r.val * f r) =
    listSumInt xs (fun i => if h : i < R then f ⟨i, h⟩ else 0) := by
  induction xs with
  | nil =>
      simp only [evalSparse, Int.zero_mul, sumFin_zero, listSumInt]
  | cons p rest ih =>
      have hp : p.1 < R := hBnd p (List.mem_cons_self ..)
      have hrest : ∀ q ∈ rest, q.1 < R := fun q hq => hBnd q (List.mem_cons_of_mem p hq)
      simp only [evalSparse, listSumInt]
      have hsplit : ∀ r : Fin R,
          ((if r.val = p.1 then p.2 else 0) + evalSparse rest r.val) * f r =
          (if r = ⟨p.1, hp⟩ then p.2 * f r else 0) + evalSparse rest r.val * f r := by
        intro r
        rw [Int.add_mul]
        congr 1
        by_cases h : r = ⟨p.1, hp⟩
        · subst h; simp only [ite_true]
        · have hv : r.val ≠ p.1 := fun heq => h (Fin.ext heq)
          simp only [h, hv, ite_false, Int.zero_mul]
      rw [sumFin_congr hsplit, sumFin_add, sumFin_delta_left ⟨p.1, hp⟩ (fun r => p.2 * f r), ih hrest]
      simp only [dite_eq_left, hp]

def validKeys (bound : Nat) (xs : List (Nat × Int)) : Bool :=
  xs.all (fun p => decide (p.1 < bound))

theorem validKeys_sound {bound : Nat} {xs : List (Nat × Int)} (h : validKeys bound xs = true) :
    ∀ p ∈ xs, p.1 < bound := by
  intro p hp
  have h1 := List.all_eq_true.mp h p hp
  exact of_decide_eq_true h1

/-! ### 2a. Kronecker Sparse List Bridge (`kronSp`) -/

def kronSp (n1 m2 n2 : Nat) (sp1 sp2 : List (Nat × Int)) : List (Nat × Int) :=
  sp1.flatMap fun (idx1, v1) =>
    let i1 := idx1 / n1
    let j1 := idx1 % n1
    sp2.map fun (idx2, v2) =>
      let i2 := idx2 / n2
      let j2 := idx2 % n2
      ((i1 * m2 + i2) * (n1 * n2) + (j1 * n2 + j2), v1 * v2)

private theorem kron_key_iff {m1 n1 m2 n2 i j idx1 idx2 : Nat}
    (hm2 : 0 < m2) (hn2 : 0 < n2) (_hi : i < m1 * m2) (hj : j < n1 * n2)
    (h1 : idx1 < m1 * n1) (h2 : idx2 < m2 * n2) :
    (i * (n1 * n2) + j = ((idx1 / n1) * m2 + idx2 / n2) * (n1 * n2) + ((idx1 % n1) * n2 + idx2 % n2)) ↔
    (i / m2 * n1 + j / n2 = idx1 ∧ i % m2 * n2 + j % n2 = idx2) := by
  have hn1 : 0 < n1 := by
    cases n1 with
    | zero => simp at h1
    | succ k => exact Nat.succ_pos k
  have h_j1 : idx1 % n1 < n1 := Nat.mod_lt idx1 hn1
  have h_j2 : idx2 % n2 < n2 := Nat.mod_lt idx2 hn2
  have h_i2 : idx2 / n2 < m2 := div_lt_of_lt_mul_right h2
  have h_jm2 : i % m2 < m2 := Nat.mod_lt i hm2
  have h_jn2 : j % n2 < n2 := Nat.mod_lt j hn2
  have h_jd : j / n2 < n1 := div_lt_of_lt_mul_right hj
  have h_rhs_j : (idx1 % n1) * n2 + idx2 % n2 < n1 * n2 := by
    have hle : idx1 % n1 + 1 ≤ n1 := h_j1
    have hmul : (idx1 % n1 + 1) * n2 ≤ n1 * n2 := Nat.mul_le_mul_right n2 hle
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  constructor
  · intro heq
    have hdiv : i = (idx1 / n1) * m2 + idx2 / n2 := by
      have hd := congrArg (· / (n1 * n2)) heq
      have hpos : 0 < n1 * n2 := Nat.mul_pos hn1 hn2
      rw [Nat.mul_comm i (n1 * n2), Nat.mul_add_div hpos, Nat.div_eq_of_lt hj, Nat.add_zero] at hd
      rw [Nat.mul_comm ((idx1 / n1) * m2 + idx2 / n2) (n1 * n2), Nat.mul_add_div hpos,
          Nat.div_eq_of_lt h_rhs_j, Nat.add_zero] at hd
      exact hd
    have hmod : j = (idx1 % n1) * n2 + idx2 % n2 := by
      have hm := congrArg (· % (n1 * n2)) heq
      rw [Nat.mul_comm i (n1 * n2), Nat.mul_add_mod, Nat.mod_eq_of_lt hj] at hm
      rw [Nat.mul_comm ((idx1 / n1) * m2 + idx2 / n2) (n1 * n2), Nat.mul_add_mod,
          Nat.mod_eq_of_lt h_rhs_j] at hm
      exact hm
    have hi_div : i / m2 = idx1 / n1 := by
      rw [hdiv, Nat.mul_comm (idx1 / n1) m2, Nat.mul_add_div hm2, Nat.div_eq_of_lt h_i2, Nat.add_zero]
    have hi_mod : i % m2 = idx2 / n2 := by
      rw [hdiv, Nat.mul_comm (idx1 / n1) m2, Nat.mul_add_mod, Nat.mod_eq_of_lt h_i2]
    have hj_div : j / n2 = idx1 % n1 := by
      rw [hmod, Nat.mul_comm (idx1 % n1) n2, Nat.mul_add_div hn2, Nat.div_eq_of_lt h_j2, Nat.add_zero]
    have hj_mod : j % n2 = idx2 % n2 := by
      rw [hmod, Nat.mul_comm (idx1 % n1) n2, Nat.mul_add_mod, Nat.mod_eq_of_lt h_j2]
    constructor
    · rw [hi_div, hj_div, Nat.mul_comm (idx1 / n1) n1, Nat.div_add_mod]
    · rw [hi_mod, hj_mod, Nat.mul_comm (idx2 / n2) n2, Nat.div_add_mod]
  · rintro ⟨h_a, h_b⟩
    have hi_div : i / m2 = idx1 / n1 := by
      rw [← h_a, Nat.mul_comm (i / m2) n1, Nat.mul_add_div hn1, Nat.div_eq_of_lt h_jd, Nat.add_zero]
    have hj_div : j / n2 = idx1 % n1 := by
      rw [← h_a, Nat.mul_comm (i / m2) n1, Nat.mul_add_mod, Nat.mod_eq_of_lt h_jd]
    have hi_mod : i % m2 = idx2 / n2 := by
      rw [← h_b, Nat.mul_comm (i % m2) n2, Nat.mul_add_div hn2, Nat.div_eq_of_lt h_jn2, Nat.add_zero]
    have hj_mod : j % n2 = idx2 % n2 := by
      rw [← h_b, Nat.mul_comm (i % m2) n2, Nat.mul_add_mod, Nat.mod_eq_of_lt h_jn2]
    have hi_eq : i = (idx1 / n1) * m2 + idx2 / n2 := by
      rw [← hi_div, ← hi_mod, Nat.mul_comm (i / m2) m2, Nat.div_add_mod]
    have hj_eq : j = (idx1 % n1) * n2 + idx2 % n2 := by
      rw [← hj_div, ← hj_mod, Nat.mul_comm (j / n2) n2, Nat.div_add_mod]
    rw [hi_eq, hj_eq]

theorem evalSparse_kronSp {m1 n1 m2 n2 : Nat} (hm2 : 0 < m2) (hn2 : 0 < n2)
    (sp1 sp2 : List (Nat × Int))
    (h1 : ∀ p ∈ sp1, p.1 < m1 * n1) (h2 : ∀ p ∈ sp2, p.1 < m2 * n2)
    (i : Fin (m1 * m2)) (j : Fin (n1 * n2)) :
    evalSparse (kronSp n1 m2 n2 sp1 sp2) (i.val * (n1 * n2) + j.val) =
    evalSparse sp1 ((i.val / m2) * n1 + j.val / n2) *
    evalSparse sp2 ((i.val % m2) * n2 + j.val % n2) := by
  induction sp1 with
  | nil => simp [kronSp, evalSparse]
  | cons p1 rest1 ih1 =>
      have hp1 : p1.1 < m1 * n1 := h1 p1 (List.mem_cons_self ..)
      have hrest1 : ∀ q ∈ rest1, q.1 < m1 * n1 := fun q hq => h1 q (List.mem_cons_of_mem p1 hq)
      simp only [kronSp, List.flatMap_cons, evalSparse_append, evalSparse, Int.add_mul]
      rw [← ih1 hrest1]
      congr 1
      clear ih1 hrest1 h1 rest1
      induction sp2 with
      | nil => simp [evalSparse]
      | cons p2 rest2 ih2 =>
          have hp2 : p2.1 < m2 * n2 := h2 p2 (List.mem_cons_self ..)
          have hrest2 : ∀ q ∈ rest2, q.1 < m2 * n2 := fun q hq => h2 q (List.mem_cons_of_mem p2 hq)
          simp only [List.map_cons, evalSparse, Int.mul_add]
          rw [ih2 hrest2]
          congr 1
          have hiff := kron_key_iff hm2 hn2 i.isLt j.isLt hp1 hp2
          by_cases hA : (i.val / m2) * n1 + j.val / n2 = p1.1
          · by_cases hB : (i.val % m2) * n2 + j.val % n2 = p2.1
            · have hK := hiff.mpr ⟨hA, hB⟩
              simp only [hK, hA, hB, ite_true]
            · have hK : ¬ (i.val * (n1 * n2) + j.val =
                  ((p1.1 / n1) * m2 + p2.1 / n2) * (n1 * n2) + ((p1.1 % n1) * n2 + p2.1 % n2)) :=
                fun hk => hB (hiff.mp hk).2
              simp only [hK, hA, hB, ite_true, ite_false, Int.mul_zero]
          · have hK : ¬ (i.val * (n1 * n2) + j.val =
                ((p1.1 / n1) * m2 + p2.1 / n2) * (n1 * n2) + ((p1.1 % n1) * n2 + p2.1 % n2)) :=
              fun hk => hA (hiff.mp hk).1
            simp only [hK, hA, ite_false, Int.zero_mul]

/-! ### 2b. Oblique Projection Sparse List Bridges (`projUSp`, `projWSp`) -/

def projUSp (n0 : Nat) (eRowSp : Nat → List (Nat × Int)) (u0Sp : List (Nat × Int)) : List (Nat × Int) :=
  u0Sp.flatMap fun (idx, uval) =>
    let i := idx / n0
    let j := idx % n0
    (eRowSp i).map fun (a, eia) => (a * n0 + j, eia * uval)

theorem evalSparse_projUSp {m0 m1 n0 : Nat} (hn0 : 0 < n0)
    (eRowSp : Nat → List (Nat × Int)) (u0Sp : List (Nat × Int))
    (hu : ∀ p ∈ u0Sp, p.1 < m0 * n0)
    (he : ∀ i < m0, ∀ q ∈ eRowSp i, q.1 < m1)
    (a : Fin m1) (j : Fin n0) :
    evalSparse (projUSp n0 eRowSp u0Sp) (a.val * n0 + j.val) =
    sumFin m0 (fun i => evalSparse (eRowSp i.val) a.val * evalSparse u0Sp (i.val * n0 + j.val)) := by
  induction u0Sp with
  | nil =>
      simp only [projUSp, List.flatMap_nil, evalSparse, Int.mul_zero, sumFin_zero]
  | cons p rest ih =>
      have hp : p.1 < m0 * n0 := hu p (List.mem_cons_self ..)
      have hrest : ∀ q ∈ rest, q.1 < m0 * n0 := fun q hq => hu q (List.mem_cons_of_mem p hq)
      simp only [projUSp, List.flatMap_cons, evalSparse_append]
      change evalSparse _ _ + evalSparse (projUSp n0 eRowSp rest) (a.val * n0 + j.val) = _
      rw [ih hrest]
      have hsplit : ∀ i : Fin m0,
          evalSparse (eRowSp i.val) a.val * evalSparse (p :: rest) (i.val * n0 + j.val) =
          (if i = ⟨p.1 / n0, div_lt_of_lt_mul_right hp⟩ then
            evalSparse (eRowSp i.val) a.val * (if j.val = p.1 % n0 then p.2 else 0)
           else 0) +
          evalSparse (eRowSp i.val) a.val * evalSparse rest (i.val * n0 + j.val) := by
        intro i
        simp only [evalSparse, Int.mul_add]
        congr 1
        have hjm : p.1 % n0 < n0 := Nat.mod_lt p.1 hn0
        by_cases hi : i = ⟨p.1 / n0, div_lt_of_lt_mul_right hp⟩
        · subst hi
          by_cases hj : j.val = p.1 % n0
          · have hkey : (p.1 / n0) * n0 + p.1 % n0 = p.1 := by
              rw [Nat.mul_comm (p.1 / n0) n0, Nat.div_add_mod]
            simp only [hj, hkey, ite_true]
          · have hkey : (p.1 / n0) * n0 + j.val ≠ p.1 := by
              intro hk
              have hm := congrArg (· % n0) hk
              rw [Nat.mul_comm (p.1 / n0) n0, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt] at hm
              exact hj hm
            simp only [hkey, hj, ite_true, ite_false, Int.mul_zero]
        · have hkey : i.val * n0 + j.val ≠ p.1 := by
            intro hk
            have hd := congrArg (· / n0) hk
            rw [Nat.mul_comm i.val n0, Nat.mul_add_div hn0, Nat.div_eq_of_lt j.isLt, Nat.add_zero] at hd
            exact hi (Fin.ext hd)
          simp only [hi, hkey, ite_false, Int.mul_zero]
      rw [sumFin_congr hsplit, sumFin_add,
          sumFin_delta_left ⟨p.1 / n0, div_lt_of_lt_mul_right hp⟩
            (fun i => evalSparse (eRowSp i.val) a.val * (if j.val = p.1 % n0 then p.2 else 0))]
      congr 1
      have hi0 : p.1 / n0 < m0 := div_lt_of_lt_mul_right hp
      have he0 := he (p.1 / n0) hi0
      clear ih hrest hu hsplit
      generalize hL : eRowSp (p.1 / n0) = L at he0 ⊢
      clear hL
      induction L with
      | nil => simp [evalSparse]
      | cons q qrest ihq =>
          have hq : q.1 < m1 := he0 q (List.mem_cons_self ..)
          have hqrest : ∀ x ∈ qrest, x.1 < m1 := fun x hx => he0 x (List.mem_cons_of_mem q hx)
          simp only [List.map_cons, evalSparse, Int.add_mul]
          rw [ihq hqrest]
          congr 1
          have hjm : p.1 % n0 < n0 := Nat.mod_lt p.1 hn0
          by_cases ha : a.val = q.1
          · by_cases hj : j.val = p.1 % n0
            · simp only [ha, hj, ite_true]
            · have hne : a.val * n0 + j.val ≠ q.1 * n0 + p.1 % n0 := by
                intro hk
                have hm := congrArg (· % n0) hk
                rw [Nat.mul_comm a.val n0, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt,
                    Nat.mul_comm q.1 n0, Nat.mul_add_mod, Nat.mod_eq_of_lt hjm] at hm
                exact hj hm
              simp only [hne, ite_false]
              simp only [hj, ite_false, Int.mul_zero]
          · have hne : a.val * n0 + j.val ≠ q.1 * n0 + p.1 % n0 := by
              intro hk
              have hd := congrArg (· / n0) hk
              rw [Nat.mul_comm a.val n0, Nat.mul_add_div hn0, Nat.div_eq_of_lt j.isLt, Nat.add_zero,
                  Nat.mul_comm q.1 n0, Nat.mul_add_div hn0, Nat.div_eq_of_lt hjm, Nat.add_zero] at hd
              exact ha hd
            simp only [ha, hne, ite_false, Int.zero_mul]

def projWSp (m0 m1 : Nat) (piColSp : Nat → List (Nat × Int)) (w0Sp : List (Nat × Int)) : List (Nat × Int) :=
  w0Sp.flatMap fun (idx, wval) =>
    let k := idx / m0
    let i := idx % m0
    (piColSp i).map fun (b, pbi) => (k * m1 + b, wval * pbi)

theorem evalSparse_projWSp {m0 m1 p0 : Nat} (hm0 : 0 < m0) (hm1 : 0 < m1)
    (piColSp : Nat → List (Nat × Int)) (w0Sp : List (Nat × Int))
    (hw : ∀ p ∈ w0Sp, p.1 < p0 * m0)
    (hpi : ∀ i < m0, ∀ q ∈ piColSp i, q.1 < m1)
    (k : Fin p0) (b : Fin m1) :
    evalSparse (projWSp m0 m1 piColSp w0Sp) (k.val * m1 + b.val) =
    sumFin m0 (fun i => evalSparse w0Sp (k.val * m0 + i.val) * evalSparse (piColSp i.val) b.val) := by
  induction w0Sp with
  | nil =>
      simp only [projWSp, List.flatMap_nil, evalSparse, Int.zero_mul, sumFin_zero]
  | cons p rest ih =>
      have hp : p.1 < p0 * m0 := hw p (List.mem_cons_self ..)
      have hrest : ∀ q ∈ rest, q.1 < p0 * m0 := fun q hq => hw q (List.mem_cons_of_mem p hq)
      simp only [projWSp, List.flatMap_cons, evalSparse_append]
      change evalSparse _ _ + evalSparse (projWSp m0 m1 piColSp rest) (k.val * m1 + b.val) = _
      rw [ih hrest]
      have him : p.1 % m0 < m0 := Nat.mod_lt p.1 hm0
      have hsplit : ∀ i : Fin m0,
          evalSparse (p :: rest) (k.val * m0 + i.val) * evalSparse (piColSp i.val) b.val =
          (if i = ⟨p.1 % m0, him⟩ then
            (if k.val = p.1 / m0 then p.2 else 0) * evalSparse (piColSp i.val) b.val
           else 0) +
          evalSparse rest (k.val * m0 + i.val) * evalSparse (piColSp i.val) b.val := by
        intro i
        simp only [evalSparse, Int.add_mul]
        congr 1
        by_cases hi : i = ⟨p.1 % m0, him⟩
        · subst hi
          by_cases hk : k.val = p.1 / m0
          · have hkey : (p.1 / m0) * m0 + p.1 % m0 = p.1 := by
              rw [Nat.mul_comm (p.1 / m0) m0, Nat.div_add_mod]
            simp only [hk, hkey, ite_true]
          · have hkey : k.val * m0 + p.1 % m0 ≠ p.1 := by
              intro heq
              have hd := congrArg (· / m0) heq
              rw [Nat.mul_comm k.val m0, Nat.mul_add_div hm0, Nat.div_eq_of_lt him, Nat.add_zero] at hd
              exact hk hd
            simp only [hkey, hk, ite_true, ite_false, Int.zero_mul]
        · have hkey : k.val * m0 + i.val ≠ p.1 := by
            intro heq
            have hm := congrArg (· % m0) heq
            rw [Nat.mul_comm k.val m0, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt] at hm
            exact hi (Fin.ext hm)
          simp only [hi, hkey, ite_false, Int.zero_mul]
      rw [sumFin_congr hsplit, sumFin_add,
          sumFin_delta_left ⟨p.1 % m0, him⟩
            (fun i => (if k.val = p.1 / m0 then p.2 else 0) * evalSparse (piColSp i.val) b.val)]
      congr 1
      have hpi0 := hpi (p.1 % m0) him
      clear ih hrest hw hsplit
      generalize hL : piColSp (p.1 % m0) = L at hpi0 ⊢
      clear hL
      induction L with
      | nil => simp [evalSparse]
      | cons q qrest ihq =>
          have hq : q.1 < m1 := hpi0 q (List.mem_cons_self ..)
          have hqrest : ∀ x ∈ qrest, x.1 < m1 := fun x hx => hpi0 x (List.mem_cons_of_mem q hx)
          simp only [List.map_cons, evalSparse, Int.mul_add]
          rw [ihq hqrest]
          congr 1
          by_cases hk : k.val = p.1 / m0
          · by_cases hb : b.val = q.1
            · simp only [hk, hb, ite_true]
            · have hne : k.val * m1 + b.val ≠ (p.1 / m0) * m1 + q.1 := by
                intro heq
                have hm := congrArg (· % m1) heq
                rw [Nat.mul_comm k.val m1, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt,
                    Nat.mul_comm (p.1 / m0) m1, Nat.mul_add_mod, Nat.mod_eq_of_lt hq] at hm
                exact hb hm
              simp only [hne, ite_false]
              simp only [hb, ite_false, Int.mul_zero]
          · have hne : k.val * m1 + b.val ≠ (p.1 / m0) * m1 + q.1 := by
              intro heq
              have hd := congrArg (· / m1) heq
              rw [Nat.mul_comm k.val m1, Nat.mul_add_div hm1, Nat.div_eq_of_lt b.isLt, Nat.add_zero,
                  Nat.mul_comm (p.1 / m0) m1, Nat.mul_add_div hm1, Nat.div_eq_of_lt hq, Nat.add_zero] at hd
              exact hk hd
            simp only [hk, hne, ite_false, Int.zero_mul]

/-! ## 3. Pure-Kernel `BinTrie` Accumulator Soundness Theorems -/

def accumScaledPairs {d : Nat} (t : IntTrie d) (c : Int) (xs : List (Nat × Int)) : IntTrie d :=
  if c == 0 then t else xs.foldl (fun acc p => acc.add p.1 (c * p.2)) t

theorem get_accumScaledPairs {d : Nat} (t : IntTrie d) (c : Int) (xs : List (Nat × Int))
    (hBnd : ∀ p ∈ xs, p.1 < 2 ^ d) (k : Nat) (hk : k < 2 ^ d) :
    (accumScaledPairs t c xs).get 0 k = t.get 0 k + c * evalSparse xs k := by
  simp only [accumScaledPairs]
  by_cases hc : c = 0
  · subst hc; simp only [beq_self_eq_true, ite_true, Int.zero_mul, Int.add_zero]
  · have hbf : (c == 0) = false := beq_false_of_ne hc
    simp only [hbf, Bool.false_eq_true, ite_false]
    induction xs generalizing t with
    | nil => simp [evalSparse]
    | cons p rest ih =>
        have hp : p.1 < 2 ^ d := hBnd p (List.mem_cons_self ..)
        have hrest : ∀ q ∈ rest, q.1 < 2 ^ d := fun q hq => hBnd q (List.mem_cons_of_mem p hq)
        simp only [List.foldl_cons, evalSparse, Int.mul_add]
        rw [ih (t.add p.1 (c * p.2)) hrest, IntTrie.get_add t p.1 k hp hk (c * p.2), Int.add_assoc]
        congr 1
        by_cases h : k = p.1
        · simp only [h, ite_true]
        · simp only [h, ite_false, Int.mul_zero]

/-! ### 3a. 2D Khatri-Rao Nullspace Checker (`accumKRRow_sound`) -/

def accumKRRow (dA dB : Nat) (nRow : List (Nat × Int))
    (uSp vSp : Nat → List (Nat × Int)) : IntTrie2 dA dB :=
  nRow.foldl (fun acc p =>
    (uSp p.1).foldl (fun acc2 q =>
      let nua := p.2 * q.2
      if nua == 0 then acc2
      else acc2.modify .empty (fun bt => accumScaledPairs bt nua (vSp p.1)) q.1) acc) .empty

private theorem get_accumKR_u {dA dB : Nat} (t : IntTrie2 dA dB) (nr : Int)
    (uL vL : List (Nat × Int))
    (hu : ∀ q ∈ uL, q.1 < 2 ^ dA) (hv : ∀ w ∈ vL, w.1 < 2 ^ dB)
    (a b : Nat) (ha : a < 2 ^ dA) (hb : b < 2 ^ dB) :
    ((uL.foldl (fun acc2 q =>
        let nua := nr * q.2
        if nua == 0 then acc2
        else acc2.modify .empty (fun bt => accumScaledPairs bt nua vL) q.1) t).get .empty a).get 0 b =
    (t.get .empty a).get 0 b + nr * (evalSparse uL a * evalSparse vL b) := by
  induction uL generalizing t with
  | nil => simp [evalSparse]
  | cons q rest ih =>
      have hq : q.1 < 2 ^ dA := hu q (List.mem_cons_self ..)
      have hrest : ∀ x ∈ rest, x.1 < 2 ^ dA := fun x hx => hu x (List.mem_cons_of_mem q hx)
      simp only [List.foldl_cons, evalSparse, Int.add_mul, Int.mul_add]
      by_cases h0 : nr * q.2 = 0
      · have hbt : (nr * q.2 == 0) = true := beq_iff_eq.mpr h0
        simp only [hbt, ite_true]
        rw [ih t hrest]
        by_cases haq : a = q.1
        · simp only [haq, ite_true]
          have hz : nr * (q.2 * evalSparse vL b) = 0 := by rw [← Int.mul_assoc, h0, Int.zero_mul]
          rw [hz, Int.zero_add]
        · simp only [haq, ite_false, Int.zero_mul, Int.mul_zero, Int.zero_add]
      · have hbf : (nr * q.2 == 0) = false := beq_false_of_ne h0
        simp only [hbf, Bool.false_eq_true, ite_false]
        rw [ih _ hrest, BinTrie.get_modify .empty _ t q.1 a hq ha]
        by_cases haq : a = q.1
        · subst haq
          simp only [ite_true]
          rw [get_accumScaledPairs (t.get .empty q.1) (nr * q.2) vL hv b hb, Int.add_assoc, Int.mul_assoc]
        · simp only [haq, ite_false, Int.zero_mul, Int.mul_zero, Int.zero_add]

theorem accumKRRow_sound {R m n p dA dB : Nat}
    (nRow : List (Nat × Int)) (uSp vSp : Nat → List (Nat × Int))
    (hN : ∀ q ∈ nRow, q.1 < R)
    (hU : ∀ q ∈ nRow, ∀ x ∈ uSp q.1, x.1 < 2 ^ dA)
    (hV : ∀ q ∈ nRow, ∀ y ∈ vSp q.1, y.1 < 2 ^ dB)
    (hmn : m * n ≤ 2 ^ dA) (hnp : n * p ≤ 2 ^ dB)
    (hZero : (accumKRRow dA dB nRow uSp vSp).allZero = true) :
    ∀ (i1 : Fin m) (j1 j2 : Fin n) (k1 : Fin p),
      sumFin R (fun r => evalSparse nRow r.val *
        (evalSparse (uSp r.val) (i1.val * n + j1.val) *
         evalSparse (vSp r.val) (j2.val * p + k1.val))) = 0 := by
  intro i1 j1 j2 k1
  let a := i1.val * n + j1.val
  let b := j2.val * p + k1.val
  have ha : a < 2 ^ dA := by
    have h1 : i1.val * n + j1.val < m * n := by
      have hle : (i1.val + 1) * n ≤ m * n := Nat.mul_le_mul_right n i1.isLt
      rw [Nat.add_mul, Nat.one_mul] at hle
      have := j1.isLt; omega
    omega
  have hb : b < 2 ^ dB := by
    have h1 : j2.val * p + k1.val < n * p := by
      have hle : (j2.val + 1) * p ≤ n * p := Nat.mul_le_mul_right p j2.isLt
      rw [Nat.add_mul, Nat.one_mul] at hle
      have := k1.isLt; omega
    omega
  have hsum := sumFin_evalSparse_mul nRow
    (fun r => evalSparse (uSp r.val) a * evalSparse (vSp r.val) b) hN
  rw [hsum]
  have hget0 := IntTrie2.allZero_sound hZero a b
  suffices hfold : ∀ (t : IntTrie2 dA dB) (rows : List (Nat × Int)),
      (∀ q ∈ rows, q.1 < R) →
      (∀ q ∈ rows, ∀ x ∈ uSp q.1, x.1 < 2 ^ dA) →
      (∀ q ∈ rows, ∀ y ∈ vSp q.1, y.1 < 2 ^ dB) →
      ((rows.foldl (fun acc q =>
          (uSp q.1).foldl (fun acc2 x =>
            let nua := q.2 * x.2
            if nua == 0 then acc2
            else acc2.modify .empty (fun bt => accumScaledPairs bt nua (vSp q.1)) x.1) acc) t).get .empty a).get 0 b =
      (t.get .empty a).get 0 b +
        listSumInt rows (fun i => if _ : i < R then evalSparse (uSp i) a * evalSparse (vSp i) b else 0) by
    have hres := hfold .empty nRow hN hU hV
    simp only [accumKRRow] at hget0
    rw [hget0, BinTrie.get_empty, BinTrie.get_empty, Int.zero_add] at hres
    exact hres.symm
  intro t rows hrN hrU hrV
  induction rows generalizing t with
  | nil => simp [listSumInt]
  | cons q rest ih =>
      have hqN : q.1 < R := hrN q (List.mem_cons_self ..)
      have hqU := hrU q (List.mem_cons_self ..)
      have hqV := hrV q (List.mem_cons_self ..)
      have hrestN : ∀ x ∈ rest, x.1 < R := fun x hx => hrN x (List.mem_cons_of_mem q hx)
      have hrestU : ∀ x ∈ rest, ∀ y ∈ uSp x.1, y.1 < 2 ^ dA := fun x hx => hrU x (List.mem_cons_of_mem q hx)
      have hrestV : ∀ x ∈ rest, ∀ y ∈ vSp x.1, y.1 < 2 ^ dB := fun x hx => hrV x (List.mem_cons_of_mem q hx)
      simp only [List.foldl_cons, listSumInt, hqN, dite_eq_left]
      rw [ih _ hrestN hrestU hrestV, get_accumKR_u t q.2 (uSp q.1) (vSp q.1) hqU hqV a b ha hb, Int.add_assoc]

/-! ### 3b. 1D Dropped-Term Zero-Elimination Checker (`accumZeroRow_sound`) -/

def accumZeroRow (d : Nat) (dX : Int) (wR : List (Nat × Int))
    (nCol : List (Nat × Int)) (xSp : Nat → List (Nat × Int)) : IntTrie d :=
  let t0 := accumScaledPairs .empty dX wR
  nCol.foldl (fun acc p => accumScaledPairs acc (-p.2) (xSp p.1)) t0

theorem accumZeroRow_sound {nu p m d : Nat} {dX : Int}
    (wR : List (Nat × Int)) (nCol : List (Nat × Int)) (xSp : Nat → List (Nat × Int))
    (N_fn : Fin nu → Int)
    (hMatch : ∀ s : Fin nu, N_fn s = evalSparse nCol s.val)
    (hCol : ∀ q ∈ nCol, q.1 < nu)
    (hWR : ∀ q ∈ wR, q.1 < 2 ^ d)
    (hX : ∀ q ∈ nCol, ∀ y ∈ xSp q.1, y.1 < 2 ^ d)
    (hpm : p * m ≤ 2 ^ d)
    (hZero : (accumZeroRow d dX wR nCol xSp).allZero = true) :
    ∀ (k : Fin p) (i : Fin m),
      dX * evalSparse wR (k.val * m + i.val) -
      sumFin nu (fun s => N_fn s * evalSparse (xSp s.val) (k.val * m + i.val)) = 0 := by
  intro k i
  let c := k.val * m + i.val
  have hc : c < 2 ^ d := by
    have h1 : k.val * m + i.val < p * m := by
      have hle : (k.val + 1) * m ≤ p * m := Nat.mul_le_mul_right m k.isLt
      rw [Nat.add_mul, Nat.one_mul] at hle
      have := i.isLt; omega
    omega
  have hcongr : ∀ s : Fin nu, N_fn s * evalSparse (xSp s.val) c =
      evalSparse nCol s.val * evalSparse (xSp s.val) c := fun s => by rw [hMatch s]
  rw [sumFin_congr hcongr, sumFin_evalSparse_mul nCol (fun s => evalSparse (xSp s.val) c) hCol]
  have hget0 := IntTrie.allZero_sound hZero c
  suffices hfold : ∀ (t : IntTrie d) (col : List (Nat × Int)),
      (∀ q ∈ col, q.1 < nu) →
      (∀ q ∈ col, ∀ y ∈ xSp q.1, y.1 < 2 ^ d) →
      (col.foldl (fun acc q => accumScaledPairs acc (-q.2) (xSp q.1)) t).get 0 c =
      t.get 0 c - listSumInt col (fun s => if _ : s < nu then evalSparse (xSp s) c else 0) by
    have hres := hfold (accumScaledPairs .empty dX wR) nCol hCol hX
    simp only [accumZeroRow] at hget0
    rw [hget0, get_accumScaledPairs .empty dX wR hWR c hc, BinTrie.get_empty, Int.zero_add] at hres
    exact hres.symm
  intro t col hcN hcX
  induction col generalizing t with
  | nil => simp [listSumInt]
  | cons q rest ih =>
      have hqN : q.1 < nu := hcN q (List.mem_cons_self ..)
      have hqX := hcX q (List.mem_cons_self ..)
      have hrestN : ∀ x ∈ rest, x.1 < nu := fun x hx => hcN x (List.mem_cons_of_mem q hx)
      have hrestX : ∀ x ∈ rest, ∀ y ∈ xSp x.1, y.1 < 2 ^ d := fun x hx => hcX x (List.mem_cons_of_mem q hx)
      simp only [List.foldl_cons, listSumInt, hqN, dite_eq_left]
      rw [ih _ hrestN hrestX, get_accumScaledPairs t (-q.2) (xSp q.1) hqX c hc, Int.neg_mul]
      omega

/-! ### 3c. Fast Pure-Kernel Base-Atom Brent Checker (`accumBrent_sound`) -/

def accumBrentStep {d : Nat} (m n p : Nat) (t : IntTrie d)
    (uL vL wL : List (Nat × Int)) : IntTrie d :=
  uL.foldl (fun acc1 (a, ua) =>
    let i1 := a / n; let j1 := a % n
    vL.foldl (fun acc2 (b, vb) =>
      let j2 := b / p; let k1 := b % p
      let uavb := ua * vb
      wL.foldl (fun acc3 (c, wc) =>
        let k2 := c / m; let i2 := c % m
        let key := ((((i1 * m + i2) * n + j1) * n + j2) * p + k1) * p + k2
        acc3.add key (uavb * wc)) acc2) acc1) t

def subBrentDiag {d : Nat} (m n p : Nat) (D : Int) (t : IntTrie d) : IntTrie d :=
  (List.range m).foldl (fun acc1 i =>
    (List.range n).foldl (fun acc2 j =>
      (List.range p).foldl (fun acc3 k =>
        let key := ((((i * m + i) * n + j) * n + j) * p + k) * p + k
        acc3.add key (-D)) acc2) acc1) t

def accumBrent (d m n p R : Nat) (D : Int)
    (uSp vSp wSp : Nat → List (Nat × Int)) : IntTrie d :=
  let t1 := (List.range R).foldl (fun acc r => accumBrentStep m n p acc (uSp r) (vSp r) (wSp r)) .empty
  subBrentDiag m n p D t1

private theorem brent_key_lt {m n p i1 i2 j1 j2 k1 k2 : Nat}
    (hi1 : i1 < m) (hi2 : i2 < m) (hj1 : j1 < n) (hj2 : j2 < n) (hk1 : k1 < p) (hk2 : k2 < p) :
    ((((i1 * m + i2) * n + j1) * n + j2) * p + k1) * p + k2 < m * m * n * n * p * p := by
  have h1 : i1 * m + i2 < m * m := by
    have hle : (i1 + 1) * m ≤ m * m := Nat.mul_le_mul_right m hi1
    rw [Nat.add_mul, Nat.one_mul] at hle; omega
  have h2 : (i1 * m + i2) * n + j1 < m * m * n := by
    have hle : (i1 * m + i2 + 1) * n ≤ m * m * n := Nat.mul_le_mul_right n h1
    rw [Nat.add_mul, Nat.one_mul] at hle; omega
  have h3 : ((i1 * m + i2) * n + j1) * n + j2 < m * m * n * n := by
    have hle : ((i1 * m + i2) * n + j1 + 1) * n ≤ m * m * n * n := Nat.mul_le_mul_right n h2
    rw [Nat.add_mul, Nat.one_mul] at hle; omega
  have h4 : (((i1 * m + i2) * n + j1) * n + j2) * p + k1 < m * m * n * n * p := by
    have hle : (((i1 * m + i2) * n + j1) * n + j2 + 1) * p ≤ m * m * n * n * p := Nat.mul_le_mul_right p h3
    rw [Nat.add_mul, Nat.one_mul] at hle; omega
  have h5 : ((((i1 * m + i2) * n + j1) * n + j2) * p + k1) * p + k2 < m * m * n * n * p * p := by
    have hle : ((((i1 * m + i2) * n + j1) * n + j2) * p + k1 + 1) * p ≤ m * m * n * n * p * p := Nat.mul_le_mul_right p h4
    rw [Nat.add_mul, Nat.one_mul] at hle; omega
  exact h5

private theorem brent_key_inj {m n p i1 i2 j1 j2 k1 k2 i1' i2' j1' j2' k1' k2' : Nat}
    (hi2 : i2 < m) (hi2' : i2' < m) (hj1 : j1 < n) (hj1' : j1' < n)
    (hj2 : j2 < n) (hj2' : j2' < n) (hk1 : k1 < p) (hk1' : k1' < p)
    (hk2 : k2 < p) (hk2' : k2' < p)
    (h : ((((i1 * m + i2) * n + j1) * n + j2) * p + k1) * p + k2 =
         ((((i1' * m + i2') * n + j1') * n + j2') * p + k1') * p + k2') :
    i1 = i1' ∧ i2 = i2' ∧ j1 = j1' ∧ j2 = j2' ∧ k1 = k1' ∧ k2 = k2' := by
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) hi2
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hj1
  have hp : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le _) hk1
  have strip : ∀ {d x x' y y' : Nat}, 0 < d → y < d → y' < d → x * d + y = x' * d + y' → x = x' ∧ y = y' := by
    intro d x x' y y' hd hy hy' heq
    have h1 := congrArg (· / d) heq
    have h2 := congrArg (· % d) heq
    rw [Nat.mul_comm x d, Nat.mul_add_div hd, Nat.div_eq_of_lt hy, Nat.add_zero,
        Nat.mul_comm x' d, Nat.mul_add_div hd, Nat.div_eq_of_lt hy', Nat.add_zero] at h1
    rw [Nat.mul_comm x d, Nat.mul_add_mod, Nat.mod_eq_of_lt hy,
        Nat.mul_comm x' d, Nat.mul_add_mod, Nat.mod_eq_of_lt hy'] at h2
    exact ⟨h1, h2⟩
  obtain ⟨h, ek2⟩ := strip hp hk2 hk2' h
  obtain ⟨h, ek1⟩ := strip hp hk1 hk1' h
  obtain ⟨h, ej2⟩ := strip hn hj2 hj2' h
  obtain ⟨h, ej1⟩ := strip hn hj1 hj1' h
  obtain ⟨ei1, ei2⟩ := strip hm hi2 hi2' h
  exact ⟨ei1, ei2, ej1, ej2, ek1, ek2⟩

private theorem get_accumBrentStep {d m n p : Nat} (hm : 0 < m) (hn : 0 < n) (hp : 0 < p)
    (hd : m * m * n * n * p * p ≤ 2 ^ d) (t : IntTrie d)
    (uL vL wL : List (Nat × Int))
    (hu : ∀ x ∈ uL, x.1 < m * n) (hv : ∀ x ∈ vL, x.1 < n * p) (hw : ∀ x ∈ wL, x.1 < p * m)
    (i1 i2 : Fin m) (j1 j2 : Fin n) (k1 k2 : Fin p) :
    (accumBrentStep m n p t uL vL wL).get 0
      (((((i1.val * m + i2.val) * n + j1.val) * n + j2.val) * p + k1.val) * p + k2.val) =
    t.get 0 (((((i1.val * m + i2.val) * n + j1.val) * n + j2.val) * p + k1.val) * p + k2.val) +
    evalSparse uL (i1.val * n + j1.val) *
    evalSparse vL (j2.val * p + k1.val) *
    evalSparse wL (k2.val * m + i2.val) := by
  let K := ((((i1.val * m + i2.val) * n + j1.val) * n + j2.val) * p + k1.val) * p + k2.val
  have hK : K < 2 ^ d := Nat.lt_of_lt_of_le (brent_key_lt i1.isLt i2.isLt j1.isLt j2.isLt k1.isLt k2.isLt) hd
  have hW : ∀ (t3 : IntTrie d) (a b : Nat) (uavb : Int) (ws : List (Nat × Int)),
      a < m * n → b < n * p → (∀ x ∈ ws, x.1 < p * m) →
      (ws.foldl (fun acc3 q =>
        acc3.add ((((((a / n) * m + q.1 % m) * n + a % n) * n + b / p) * p + b % p) * p + q.1 / m) (uavb * q.2)) t3).get 0 K =
      t3.get 0 K +
      (if i1.val * n + j1.val = a ∧ j2.val * p + k1.val = b then uavb * evalSparse ws (k2.val * m + i2.val) else 0) := by
    intro t3 a b uavb ws ha hb hws
    induction ws generalizing t3 with
    | nil => simp [evalSparse]
    | cons q qrest ihw =>
        have hq : q.1 < p * m := hws q (List.mem_cons_self ..)
        have hqrest : ∀ x ∈ qrest, x.1 < p * m := fun x hx => hws x (List.mem_cons_of_mem q hx)
        have hkq : ((((((a / n) * m + q.1 % m) * n + a % n) * n + b / p) * p + b % p) * p + q.1 / m) < 2 ^ d :=
          Nat.lt_of_lt_of_le (brent_key_lt (div_lt_of_lt_mul_right ha) (Nat.mod_lt q.1 hm)
            (Nat.mod_lt a hn) (div_lt_of_lt_mul_right hb) (Nat.mod_lt b hp) (div_lt_of_lt_mul_right hq)) hd
        simp only [List.foldl_cons, evalSparse, Int.mul_add]
        rw [ihw _ hqrest, IntTrie.get_add t3 _ K hkq hK (uavb * q.2), Int.add_assoc]
        congr 1
        by_cases hAB : i1.val * n + j1.val = a ∧ j2.val * p + k1.val = b
        · simp only [hAB]
          have ea1 : i1.val = a / n := by
            rw [← hAB.1, Nat.mul_comm i1.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt j1.isLt, Nat.add_zero]
          have ej1 : j1.val = a % n := by
            rw [← hAB.1, Nat.mul_comm i1.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt j1.isLt]
          have ej2 : j2.val = b / p := by
            rw [← hAB.2, Nat.mul_comm j2.val p, Nat.mul_add_div hp, Nat.div_eq_of_lt k1.isLt, Nat.add_zero]
          have ek1 : k1.val = b % p := by
            rw [← hAB.2, Nat.mul_comm j2.val p, Nat.mul_add_mod, Nat.mod_eq_of_lt k1.isLt]
          by_cases hC : k2.val * m + i2.val = q.1
          · have ek2 : k2.val = q.1 / m := by
              rw [← hC, Nat.mul_comm k2.val m, Nat.mul_add_div hm, Nat.div_eq_of_lt i2.isLt, Nat.add_zero]
            have ei2 : i2.val = q.1 % m := by
              rw [← hC, Nat.mul_comm k2.val m, Nat.mul_add_mod, Nat.mod_eq_of_lt i2.isLt]
            have hKe : K = ((((((a / n) * m + q.1 % m) * n + a % n) * n + b / p) * p + b % p) * p + q.1 / m) := by
              dsimp only [K]; rw [ea1, ei2, ej1, ej2, ek1, ek2]
            simp only [hKe, hC, and_self, ite_true]
          · have hKne : K ≠ ((((((a / n) * m + q.1 % m) * n + a % n) * n + b / p) * p + b % p) * p + q.1 / m) := by
              intro hke
              have hinj := brent_key_inj i2.isLt (Nat.mod_lt q.1 hm) j1.isLt (Nat.mod_lt a hn)
                j2.isLt (div_lt_of_lt_mul_right hb) k1.isLt (Nat.mod_lt b hp)
                k2.isLt (div_lt_of_lt_mul_right hq) hke
              apply hC
              rw [hinj.2.2.2.2.2, hinj.2.1, Nat.mul_comm (q.1 / m) m, Nat.div_add_mod]
            simp only [hKne, hC, and_self, ite_true, ite_false, Int.mul_zero, Int.zero_add]
        · have hKne : K ≠ ((((((a / n) * m + q.1 % m) * n + a % n) * n + b / p) * p + b % p) * p + q.1 / m) := by
            intro hke
            have hinj := brent_key_inj i2.isLt (Nat.mod_lt q.1 hm) j1.isLt (Nat.mod_lt a hn)
              j2.isLt (div_lt_of_lt_mul_right hb) k1.isLt (Nat.mod_lt b hp)
              k2.isLt (div_lt_of_lt_mul_right hq) hke
            apply hAB
            exact ⟨by rw [hinj.1, hinj.2.2.1, Nat.mul_comm (a / n) n, Nat.div_add_mod],
                   by rw [hinj.2.2.2.1, hinj.2.2.2.2.1, Nat.mul_comm (b / p) p, Nat.div_add_mod]⟩
          simp only [hAB, hKne, ite_false, Int.zero_add]
  have hV : ∀ (t2 : IntTrie d) (a : Nat) (ua : Int) (vs : List (Nat × Int)),
      a < m * n → (∀ x ∈ vs, x.1 < n * p) →
      (vs.foldl (fun acc2 q =>
        wL.foldl (fun acc3 r =>
          acc3.add ((((((a / n) * m + r.1 % m) * n + a % n) * n + q.1 / p) * p + q.1 % p) * p + r.1 / m) ((ua * q.2) * r.2)) acc2) t2).get 0 K =
      t2.get 0 K +
      (if i1.val * n + j1.val = a then ua * evalSparse vs (j2.val * p + k1.val) * evalSparse wL (k2.val * m + i2.val) else 0) := by
    intro t2 a ua vs ha hvs
    induction vs generalizing t2 with
    | nil => simp [evalSparse]
    | cons q qrest ihv =>
        have hq : q.1 < n * p := hvs q (List.mem_cons_self ..)
        have hqrest : ∀ x ∈ qrest, x.1 < n * p := fun x hx => hvs x (List.mem_cons_of_mem q hx)
        simp only [List.foldl_cons, evalSparse, Int.mul_add, Int.add_mul]
        rw [ihv _ hqrest, hW t2 a q.1 (ua * q.2) wL ha hq hw, Int.add_assoc]
        congr 1
        by_cases hA : i1.val * n + j1.val = a
        · by_cases hB : j2.val * p + k1.val = q.1
          · simp only [hA, hB, and_self, ite_true]
          · simp only [hA, hB, and_false, ite_true, ite_false, Int.mul_zero, Int.zero_mul, Int.zero_add]
        · simp only [hA, false_and, ite_false, Int.zero_add]
  simp only [accumBrentStep]
  induction uL generalizing t with
  | nil => simp [evalSparse]
  | cons q qrest ihu =>
      have hq : q.1 < m * n := hu q (List.mem_cons_self ..)
      have hqrest : ∀ x ∈ qrest, x.1 < m * n := fun x hx => hu x (List.mem_cons_of_mem q hx)
      simp only [List.foldl_cons, evalSparse, Int.add_mul]
      rw [ihu _ hqrest, hV t q.1 q.2 vL hq hv, Int.add_assoc]
      congr 1
      by_cases hA : i1.val * n + j1.val = q.1
      · simp only [hA, ite_true]
      · simp only [hA, ite_false, Int.zero_mul, Int.zero_add]

private theorem foldl_range_step {α : Type} (n : Nat) (f : α → Nat → α) (init : α) :
    (List.range (n + 1)).foldl f init = f ((List.range n).foldl f init) n := by
  rw [List.range_succ, List.foldl_append]
  rfl

private theorem ite_t {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp only [h, ite_true]

private theorem ite_f {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := by simp only [h, ite_false]

private theorem get_subBrentDiag {d m n p : Nat} (D : Int)
    (hd : m * m * n * n * p * p ≤ 2 ^ d) (t : IntTrie d)
    (i1 i2 : Fin m) (j1 j2 : Fin n) (k1 k2 : Fin p) :
    (subBrentDiag m n p D t).get 0
      (((((i1.val * m + i2.val) * n + j1.val) * n + j2.val) * p + k1.val) * p + k2.val) =
    t.get 0 (((((i1.val * m + i2.val) * n + j1.val) * n + j2.val) * p + k1.val) * p + k2.val) -
    (if i1 = i2 ∧ j1 = j2 ∧ k1 = k2 then D else 0) := by
  let K := ((((i1.val * m + i2.val) * n + j1.val) * n + j2.val) * p + k1.val) * p + k2.val
  have hK : K < 2 ^ d := Nat.lt_of_lt_of_le (brent_key_lt i1.isLt i2.isLt j1.isLt j2.isLt k1.isLt k2.isLt) hd
  have hP : ∀ (P' : Nat) (hP' : P' ≤ p) (t3 : IntTrie d) (i j : Nat),
      i < m → j < n →
      ((List.range P').foldl (fun acc3 k =>
        acc3.add (((((i * m + i) * n + j) * n + j) * p + k) * p + k) (-D)) t3).get 0 K =
      t3.get 0 K - (if i1.val = i ∧ i2.val = i ∧ j1.val = j ∧ j2.val = j ∧ k1.val = k2.val ∧ k1.val < P' then D else 0) := by
    intro P' hP' t3 i j hi hj
    induction P' with
    | zero => simp
    | succ P' ihp =>
        rw [foldl_range_step]
        have hP'lt : P' < p := Nat.lt_of_lt_of_le (Nat.lt_succ_self P') hP'
        have hkp : (((((i * m + i) * n + j) * n + j) * p + P') * p + P') < 2 ^ d :=
          Nat.lt_of_lt_of_le (brent_key_lt hi hi hj hj hP'lt hP'lt) hd
        rw [IntTrie.get_add _ _ K hkp hK (-D), ihp (Nat.le_of_lt hP'lt)]
        by_cases hmatch : i1.val = i ∧ i2.val = i ∧ j1.val = j ∧ j2.val = j ∧ k1.val = k2.val
        · by_cases hlt : k1.val < P'
          · have hlt1 : k1.val < P' + 1 := Nat.lt_succ_of_lt hlt
            have hne : K ≠ (((((i * m + i) * n + j) * n + j) * p + P') * p + P') := by
              intro hke
              have hinj := brent_key_inj i2.isLt hi j1.isLt hj j2.isLt hj k1.isLt hP'lt k2.isLt hP'lt hke
              omega
            have hc1 : i1.val = i ∧ i2.val = i ∧ j1.val = j ∧ j2.val = j ∧ k1.val = k2.val ∧ k1.val < P' :=
              ⟨hmatch.1, hmatch.2.1, hmatch.2.2.1, hmatch.2.2.2.1, hmatch.2.2.2.2, hlt⟩
            have hc2 : i1.val = i ∧ i2.val = i ∧ j1.val = j ∧ j2.val = j ∧ k1.val = k2.val ∧ k1.val < P' + 1 :=
              ⟨hmatch.1, hmatch.2.1, hmatch.2.2.1, hmatch.2.2.2.1, hmatch.2.2.2.2, hlt1⟩
            rw [ite_f hne, ite_t hc1, ite_t hc2, Int.add_zero]
          · by_cases heq : k1.val = P'
            · have hlt1 : k1.val < P' + 1 := by omega
              have hKe : K = (((((i * m + i) * n + j) * n + j) * p + P') * p + P') := by
                dsimp only [K]; rw [hmatch.1, hmatch.2.1, hmatch.2.2.1, hmatch.2.2.2.1, ← hmatch.2.2.2.2, heq]
              have hc1 : ¬ (i1.val = i ∧ i2.val = i ∧ j1.val = j ∧ j2.val = j ∧ k1.val = k2.val ∧ k1.val < P') :=
                fun x => hlt x.2.2.2.2.2
              have hc2 : i1.val = i ∧ i2.val = i ∧ j1.val = j ∧ j2.val = j ∧ k1.val = k2.val ∧ k1.val < P' + 1 :=
                ⟨hmatch.1, hmatch.2.1, hmatch.2.2.1, hmatch.2.2.2.1, hmatch.2.2.2.2, hlt1⟩
              rw [ite_t hKe, ite_f hc1, ite_t hc2, Int.sub_zero]
              omega
            · have hlt1 : ¬ (k1.val < P' + 1) := by omega
              have hne : K ≠ (((((i * m + i) * n + j) * n + j) * p + P') * p + P') := by
                intro hke
                have hinj := brent_key_inj i2.isLt hi j1.isLt hj j2.isLt hj k1.isLt hP'lt k2.isLt hP'lt hke
                exact heq hinj.2.2.2.2.1
              have hc1 : ¬ (i1.val = i ∧ i2.val = i ∧ j1.val = j ∧ j2.val = j ∧ k1.val = k2.val ∧ k1.val < P') :=
                fun x => hlt x.2.2.2.2.2
              have hc2 : ¬ (i1.val = i ∧ i2.val = i ∧ j1.val = j ∧ j2.val = j ∧ k1.val = k2.val ∧ k1.val < P' + 1) :=
                fun x => hlt1 x.2.2.2.2.2
              rw [ite_f hne, ite_f hc1, ite_f hc2, Int.add_zero]
        · have hne : K ≠ (((((i * m + i) * n + j) * n + j) * p + P') * p + P') := by
            intro hke
            have hinj := brent_key_inj i2.isLt hi j1.isLt hj j2.isLt hj k1.isLt hP'lt k2.isLt hP'lt hke
            exact hmatch ⟨hinj.1, hinj.2.1, hinj.2.2.1, hinj.2.2.2.1, hinj.2.2.2.2.1.trans hinj.2.2.2.2.2.symm⟩
          have h1 : ¬ (i1.val = i ∧ i2.val = i ∧ j1.val = j ∧ j2.val = j ∧ k1.val = k2.val ∧ k1.val < P') :=
            fun x => hmatch ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1⟩
          have h2 : ¬ (i1.val = i ∧ i2.val = i ∧ j1.val = j ∧ j2.val = j ∧ k1.val = k2.val ∧ k1.val < P' + 1) :=
            fun x => hmatch ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1⟩
          rw [ite_f hne, ite_f h1, ite_f h2, Int.add_zero]
  have hN : ∀ (N' : Nat) (hN' : N' ≤ n) (t2 : IntTrie d) (i : Nat), i < m →
      ((List.range N').foldl (fun acc2 j =>
        (List.range p).foldl (fun acc3 k =>
          acc3.add (((((i * m + i) * n + j) * n + j) * p + k) * p + k) (-D)) acc2) t2).get 0 K =
      t2.get 0 K - (if i1.val = i ∧ i2.val = i ∧ j1.val = j2.val ∧ j1.val < N' ∧ k1.val = k2.val then D else 0) := by
    intro N' hN' t2 i hi
    induction N' with
    | zero => simp
    | succ N' ihn =>
        rw [foldl_range_step]
        have hN'lt : N' < n := Nat.lt_of_lt_of_le (Nat.lt_succ_self N') hN'
        rw [hP p (Nat.le_refl p) _ i N' hi hN'lt, ihn (Nat.le_of_lt hN'lt)]
        by_cases hbase : i1.val = i ∧ i2.val = i ∧ j1.val = j2.val ∧ k1.val = k2.val
        · have hk1lt : k1.val < p := k1.isLt
          by_cases hlt : j1.val < N'
          · have hc1 : i1.val = i ∧ i2.val = i ∧ j1.val = j2.val ∧ j1.val < N' ∧ k1.val = k2.val :=
              ⟨hbase.1, hbase.2.1, hbase.2.2.1, hlt, hbase.2.2.2⟩
            have hc2 : ¬ (i1.val = i ∧ i2.val = i ∧ j1.val = N' ∧ j2.val = N' ∧ k1.val = k2.val ∧ k1.val < p) :=
              fun x => by have := x.2.2.1; omega
            have hc3 : i1.val = i ∧ i2.val = i ∧ j1.val = j2.val ∧ j1.val < N' + 1 ∧ k1.val = k2.val :=
              ⟨hbase.1, hbase.2.1, hbase.2.2.1, Nat.lt_succ_of_lt hlt, hbase.2.2.2⟩
            rw [ite_t hc1, ite_f hc2, ite_t hc3, Int.sub_zero]
          · by_cases heq : j1.val = N'
            · have hc1 : ¬ (i1.val = i ∧ i2.val = i ∧ j1.val = j2.val ∧ j1.val < N' ∧ k1.val = k2.val) :=
                fun x => hlt x.2.2.2.1
              have hc2 : i1.val = i ∧ i2.val = i ∧ j1.val = N' ∧ j2.val = N' ∧ k1.val = k2.val ∧ k1.val < p :=
                ⟨hbase.1, hbase.2.1, heq, hbase.2.2.1.symm.trans heq, hbase.2.2.2, hk1lt⟩
              have hc3 : i1.val = i ∧ i2.val = i ∧ j1.val = j2.val ∧ j1.val < N' + 1 ∧ k1.val = k2.val :=
                ⟨hbase.1, hbase.2.1, hbase.2.2.1, by omega, hbase.2.2.2⟩
              rw [ite_f hc1, ite_t hc2, ite_t hc3, Int.sub_zero]
            · have hc1 : ¬ (i1.val = i ∧ i2.val = i ∧ j1.val = j2.val ∧ j1.val < N' ∧ k1.val = k2.val) :=
                fun x => hlt x.2.2.2.1
              have hc2 : ¬ (i1.val = i ∧ i2.val = i ∧ j1.val = N' ∧ j2.val = N' ∧ k1.val = k2.val ∧ k1.val < p) :=
                fun x => heq x.2.2.1
              have hc3 : ¬ (i1.val = i ∧ i2.val = i ∧ j1.val = j2.val ∧ j1.val < N' + 1 ∧ k1.val = k2.val) :=
                fun x => by have := x.2.2.2.1; omega
              rw [ite_f hc1, ite_f hc2, ite_f hc3, Int.sub_zero]
        · have h1 : ¬ (i1.val = i ∧ i2.val = i ∧ j1.val = j2.val ∧ j1.val < N' ∧ k1.val = k2.val) :=
            fun x => hbase ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.2⟩
          have h2 : ¬ (i1.val = i ∧ i2.val = i ∧ j1.val = N' ∧ j2.val = N' ∧ k1.val = k2.val ∧ k1.val < p) :=
            fun x => hbase ⟨x.1, x.2.1, x.2.2.1.trans x.2.2.2.1.symm, x.2.2.2.2.1⟩
          have h3 : ¬ (i1.val = i ∧ i2.val = i ∧ j1.val = j2.val ∧ j1.val < N' + 1 ∧ k1.val = k2.val) :=
            fun x => hbase ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.2⟩
          rw [ite_f h1, ite_f h2, ite_f h3, Int.sub_zero]
  have hM : ∀ (M' : Nat) (hM' : M' ≤ m),
      ((List.range M').foldl (fun acc1 i =>
        (List.range n).foldl (fun acc2 j =>
          (List.range p).foldl (fun acc3 k =>
            acc3.add (((((i * m + i) * n + j) * n + j) * p + k) * p + k) (-D)) acc2) acc1) t).get 0 K =
      t.get 0 K - (if i1.val = i2.val ∧ i1.val < M' ∧ j1.val = j2.val ∧ k1.val = k2.val then D else 0) := by
    intro M' hM'
    induction M' with
    | zero => simp
    | succ M' ihm =>
        rw [foldl_range_step]
        have hM'lt : M' < m := Nat.lt_of_lt_of_le (Nat.lt_succ_self M') hM'
        rw [hN n (Nat.le_refl n) _ M' hM'lt, ihm (Nat.le_of_lt hM'lt)]
        by_cases hbase : i1.val = i2.val ∧ j1.val = j2.val ∧ k1.val = k2.val
        · have hj1lt : j1.val < n := j1.isLt
          by_cases hlt : i1.val < M'
          · have hc1 : i1.val = i2.val ∧ i1.val < M' ∧ j1.val = j2.val ∧ k1.val = k2.val :=
              ⟨hbase.1, hlt, hbase.2.1, hbase.2.2⟩
            have hc2 : ¬ (i1.val = M' ∧ i2.val = M' ∧ j1.val = j2.val ∧ j1.val < n ∧ k1.val = k2.val) :=
              fun x => by have := x.1; omega
            have hc3 : i1.val = i2.val ∧ i1.val < M' + 1 ∧ j1.val = j2.val ∧ k1.val = k2.val :=
              ⟨hbase.1, Nat.lt_succ_of_lt hlt, hbase.2.1, hbase.2.2⟩
            rw [ite_t hc1, ite_f hc2, ite_t hc3, Int.sub_zero]
          · by_cases heq : i1.val = M'
            · have hc1 : ¬ (i1.val = i2.val ∧ i1.val < M' ∧ j1.val = j2.val ∧ k1.val = k2.val) :=
                fun x => hlt x.2.1
              have hc2 : i1.val = M' ∧ i2.val = M' ∧ j1.val = j2.val ∧ j1.val < n ∧ k1.val = k2.val :=
                ⟨heq, hbase.1.symm.trans heq, hbase.2.1, hj1lt, hbase.2.2⟩
              have hc3 : i1.val = i2.val ∧ i1.val < M' + 1 ∧ j1.val = j2.val ∧ k1.val = k2.val :=
                ⟨hbase.1, by omega, hbase.2.1, hbase.2.2⟩
              rw [ite_f hc1, ite_t hc2, ite_t hc3, Int.sub_zero]
            · have hc1 : ¬ (i1.val = i2.val ∧ i1.val < M' ∧ j1.val = j2.val ∧ k1.val = k2.val) :=
                fun x => hlt x.2.1
              have hc2 : ¬ (i1.val = M' ∧ i2.val = M' ∧ j1.val = j2.val ∧ j1.val < n ∧ k1.val = k2.val) :=
                fun x => heq x.1
              have hc3 : ¬ (i1.val = i2.val ∧ i1.val < M' + 1 ∧ j1.val = j2.val ∧ k1.val = k2.val) :=
                fun x => by have := x.2.1; omega
              rw [ite_f hc1, ite_f hc2, ite_f hc3, Int.sub_zero]
        · have h1 : ¬ (i1.val = i2.val ∧ i1.val < M' ∧ j1.val = j2.val ∧ k1.val = k2.val) :=
            fun x => hbase ⟨x.1, x.2.2.1, x.2.2.2⟩
          have h2 : ¬ (i1.val = M' ∧ i2.val = M' ∧ j1.val = j2.val ∧ j1.val < n ∧ k1.val = k2.val) :=
            fun x => hbase ⟨x.1.trans x.2.1.symm, x.2.2.1, x.2.2.2.2⟩
          have h3 : ¬ (i1.val = i2.val ∧ i1.val < M' + 1 ∧ j1.val = j2.val ∧ k1.val = k2.val) :=
            fun x => hbase ⟨x.1, x.2.2.1, x.2.2.2⟩
          rw [ite_f h1, ite_f h2, ite_f h3, Int.sub_zero]
  have hres := hM m (Nat.le_refl m)
  simp only [subBrentDiag]
  rw [hres]
  by_cases h : i1 = i2 ∧ j1 = j2 ∧ k1 = k2
  · have h' : i1.val = i2.val ∧ i1.val < m ∧ j1.val = j2.val ∧ k1.val = k2.val :=
      ⟨congrArg Fin.val h.1, i1.isLt, congrArg Fin.val h.2.1, congrArg Fin.val h.2.2⟩
    rw [ite_t h, ite_t h']
  · have h' : ¬ (i1.val = i2.val ∧ i1.val < m ∧ j1.val = j2.val ∧ k1.val = k2.val) :=
      fun x => h ⟨Fin.ext x.1, Fin.ext x.2.2.1, Fin.ext x.2.2.2⟩
    rw [ite_f h, ite_f h']

theorem accumBrent_sound {d m n p R : Nat} {D : Int}
    (hm : 0 < m) (hn : 0 < n) (hp : 0 < p) (hd : m * m * n * n * p * p ≤ 2 ^ d)
    (uSp vSp wSp : Nat → List (Nat × Int))
    (hU : ∀ r < R, ∀ x ∈ uSp r, x.1 < m * n)
    (hV : ∀ r < R, ∀ x ∈ vSp r, x.1 < n * p)
    (hW : ∀ r < R, ∀ x ∈ wSp r, x.1 < p * m)
    (hZero : (accumBrent d m n p R D uSp vSp wSp).allZero = true) :
    IsBrentDecompZ m n p R D
      (fun r i j => evalSparse (uSp r.val) (i.val * n + j.val))
      (fun r j k => evalSparse (vSp r.val) (j.val * p + k.val))
      (fun r k i => evalSparse (wSp r.val) (k.val * m + i.val)) := by
  intro i1 i2 j1 j2 k1 k2
  let K := ((((i1.val * m + i2.val) * n + j1.val) * n + j2.val) * p + k1.val) * p + k2.val
  have hget0 := IntTrie.allZero_sound hZero K
  simp only [accumBrent] at hget0
  rw [get_subBrentDiag D hd _ i1 i2 j1 j2 k1 k2] at hget0
  suffices hR : ∀ (R' : Nat) (hR' : R' ≤ R),
      ((List.range R').foldl (fun acc r => accumBrentStep m n p acc (uSp r) (vSp r) (wSp r)) .empty).get 0 K =
      sumFin R' (fun r =>
        evalSparse (uSp r.val) (i1.val * n + j1.val) *
        evalSparse (vSp r.val) (j2.val * p + k1.val) *
        evalSparse (wSp r.val) (k2.val * m + i2.val)) by
    rw [hR R (Nat.le_refl R)] at hget0
    exact Int.sub_eq_zero.mp hget0
  intro R' hR'
  induction R' with
  | zero => simp [sumFin, BinTrie.get_empty]
  | succ R' ih =>
      rw [foldl_range_step]
      have hlt : R' < R := Nat.lt_of_lt_of_le (Nat.lt_succ_self R') hR'
      rw [get_accumBrentStep hm hn hp hd _ (uSp R') (vSp R') (wSp R') (hU R' hlt) (hV R' hlt) (hW R' hlt) i1 i2 j1 j2 k1 k2,
          ih (Nat.le_of_lt hlt)]
      rfl

/-! ### 3d. Simple Pure-Kernel Checkers for `Pi * E = dPi * I` and `(kept, idxOf)` -/

def checkPiE (m m' : Nat) (dPi : Int) (Pi : Fin m' → Fin m → Int) (E : Fin m → Fin m' → Int) : Bool :=
  checkAllFin m' fun a =>
  checkAllFin m' fun b =>
    decide (sumFin m (fun i => Pi a i * E i b) = if a = b then dPi else 0)

theorem checkPiE_sound {m m' : Nat} {dPi : Int}
    {Pi : Fin m' → Fin m → Int} {E : Fin m → Fin m' → Int}
    (h : checkPiE m m' dPi Pi E = true) :
    ∀ a b : Fin m', sumFin m (fun i => Pi a i * E i b) = if a = b then dPi else 0 := by
  intro a b
  exact of_decide_eq_true (checkAllFin_sound (checkAllFin_sound h a) b)

def checkKeptLeft {R R' : Nat} (kept : Fin R' → Fin R) (idxOf : Fin R → Option (Fin R')) : Bool :=
  checkAllFin R' fun a => decide (idxOf (kept a) = some a)

theorem checkKeptLeft_sound {R R' : Nat} {kept : Fin R' → Fin R} {idxOf : Fin R → Option (Fin R')}
    (h : checkKeptLeft kept idxOf = true) :
    ∀ a : Fin R', idxOf (kept a) = some a :=
  fun a => of_decide_eq_true (checkAllFin_sound h a)

def checkKeptRight {R R' : Nat} (kept : Fin R' → Fin R) (idxOf : Fin R → Option (Fin R')) : Bool :=
  checkAllFin R fun r =>
    match idxOf r with
    | none => true
    | some a => decide (kept a = r)

theorem checkKeptRight_sound {R R' : Nat} {kept : Fin R' → Fin R} {idxOf : Fin R → Option (Fin R')}
    (h : checkKeptRight kept idxOf = true) :
    ∀ (r : Fin R) (a : Fin R'), idxOf r = some a → kept a = r := by
  intro r a hr
  have h1 := checkAllFin_sound h r
  rw [hr] at h1
  exact of_decide_eq_true h1

/-! ### 3e. Compositional Key-Bound Propagation Helpers -/

theorem kronSp_keys_lt {m1 n1 m2 n2 : Nat} {sp1 sp2 : List (Nat × Int)}
    (h1 : ∀ p ∈ sp1, p.1 < m1 * n1) (h2 : ∀ p ∈ sp2, p.1 < m2 * n2) :
    ∀ p ∈ kronSp n1 m2 n2 sp1 sp2, p.1 < (m1 * m2) * (n1 * n2) := by
  intro p hp
  simp only [kronSp, List.mem_flatMap, List.mem_map] at hp
  rcases hp with ⟨q1, hq1, q2, hq2, rfl⟩
  have h1q := h1 q1 hq1
  have h2q := h2 q2 hq2
  have hn1 : 0 < n1 := by cases n1 with | zero => simp at h1q | succ k => exact Nat.succ_pos k
  have hn2 : 0 < n2 := by cases n2 with | zero => simp at h2q | succ k => exact Nat.succ_pos k
  have hi1 : q1.1 / n1 < m1 := div_lt_of_lt_mul_right h1q
  have hj1 : q1.1 % n1 < n1 := Nat.mod_lt q1.1 hn1
  have hi2 : q2.1 / n2 < m2 := div_lt_of_lt_mul_right h2q
  have hj2 : q2.1 % n2 < n2 := Nat.mod_lt q2.1 hn2
  have hi : q1.1 / n1 * m2 + q2.1 / n2 < m1 * m2 := by
    have hle : (q1.1 / n1 + 1) * m2 ≤ m1 * m2 := Nat.mul_le_mul_right m2 hi1
    rw [Nat.add_mul, Nat.one_mul] at hle; omega
  have hj : q1.1 % n1 * n2 + q2.1 % n2 < n1 * n2 := by
    have hle : (q1.1 % n1 + 1) * n2 ≤ n1 * n2 := Nat.mul_le_mul_right n2 hj1
    rw [Nat.add_mul, Nat.one_mul] at hle; omega
  have htot : (q1.1 / n1 * m2 + q2.1 / n2 + 1) * (n1 * n2) ≤ (m1 * m2) * (n1 * n2) :=
    Nat.mul_le_mul_right (n1 * n2) hi
  rw [Nat.add_mul, Nat.one_mul] at htot
  omega

theorem projUSp_keys_lt {m0 m1 n0 : Nat} {eRowSp : Nat → List (Nat × Int)} {u0Sp : List (Nat × Int)}
    (hu : ∀ p ∈ u0Sp, p.1 < m0 * n0) (he : ∀ i < m0, ∀ q ∈ eRowSp i, q.1 < m1) :
    ∀ p ∈ projUSp n0 eRowSp u0Sp, p.1 < m1 * n0 := by
  intro p hp
  simp only [projUSp, List.mem_flatMap, List.mem_map] at hp
  rcases hp with ⟨q, hq, x, hx, rfl⟩
  have hqu := hu q hq
  have hn0 : 0 < n0 := by cases n0 with | zero => simp at hqu | succ k => exact Nat.succ_pos k
  have hi : q.1 / n0 < m0 := div_lt_of_lt_mul_right hqu
  have hj : q.1 % n0 < n0 := Nat.mod_lt q.1 hn0
  have ha : x.1 < m1 := he (q.1 / n0) hi x hx
  have hle : (x.1 + 1) * n0 ≤ m1 * n0 := Nat.mul_le_mul_right n0 ha
  rw [Nat.add_mul, Nat.one_mul] at hle
  omega

theorem projWSp_keys_lt {m0 m1 p0 : Nat} {piColSp : Nat → List (Nat × Int)} {w0Sp : List (Nat × Int)}
    (hw : ∀ p ∈ w0Sp, p.1 < p0 * m0) (hpi : ∀ i < m0, ∀ q ∈ piColSp i, q.1 < m1) :
    ∀ p ∈ projWSp m0 m1 piColSp w0Sp, p.1 < p0 * m1 := by
  intro p hp
  simp only [projWSp, List.mem_flatMap, List.mem_map] at hp
  rcases hp with ⟨q, hq, x, hx, rfl⟩
  have hqw := hw q hq
  have hm0 : 0 < m0 := by cases m0 with | zero => simp at hqw | succ k => exact Nat.succ_pos k
  have hk : q.1 / m0 < p0 := div_lt_of_lt_mul_right hqw
  have hi : q.1 % m0 < m0 := Nat.mod_lt q.1 hm0
  have hb : x.1 < m1 := hpi (q.1 % m0) hi x hx
  have hle : (q.1 / m0 + 1) * m1 ≤ p0 * m1 := Nat.mul_le_mul_right m1 hk
  rw [Nat.add_mul, Nat.one_mul] at hle
  omega

theorem map_scale_keys_lt {bound : Nat} {c : Int} {xs : List (Nat × Int)}
    (h : ∀ p ∈ xs, p.1 < bound) :
    ∀ p ∈ xs.map (fun q => (q.1, c * q.2)), p.1 < bound := by
  intro p hp
  simp only [List.mem_map] at hp
  rcases hp with ⟨q, hq, rfl⟩
  exact h q hq

#print axioms accumKRRow_sound
#print axioms accumZeroRow_sound
#print axioms accumBrent_sound
#print axioms evalSparse_kronSp
#print axioms evalSparse_projUSp
#print axioms evalSparse_projWSp
#print axioms checkPiE_sound
#print axioms checkKeptLeft_sound
#print axioms checkKeptRight_sound

end MatMulUB
