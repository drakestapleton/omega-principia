/-
  ProductPartitionCore.lean
  Zero-semantic-gap Lean 4.36.0 formalization of binary constant-weight codes
  A(n, 4, w) >= M via kernel-checked BitTrie partitions and product-partition assembly.

  - Pure Lean 4.36.0 Init (zero Mathlib, zero external dependencies).
  - Pure kernel reduction only (zero gaps, zero external oracles, zero custom axioms).
  - Every component partition is verified directly at the codeword level inside the Lean kernel.
-/

namespace AndwRecords

/-- A binary word of length `n`. -/
abbrev Word (n : Nat) := Fin n → Bool

/-- Exact Hamming weight of a binary word of length `n`. -/
def hammingWeight {n : Nat} (u : Word n) : Nat :=
  (List.finRange n).countP (fun i => u i)

/-- Exact Hamming distance between two binary words of length `n`. -/
def hammingDist {n : Nat} (u v : Word n) : Nat :=
  (List.finRange n).countP (fun i => u i != v i)

/-- Number of coordinates where both words are `true`. -/
def commonOnes {n : Nat} (u v : Word n) : Nat :=
  (List.finRange n).countP (fun i => u i && v i)

/-- Canonical exact statement of a binary constant-weight code lower bound A(n, d, w) >= M:
    there exists an explicit enumeration `f : Fin M → Word n` whose M codewords all have
    exact Hamming weight `w` and pairwise Hamming distance >= `d` (which implies injectivity
    for d >= 1). -/
def HasConstantWeightCode (n d w M : Nat) : Prop :=
  ∃ f : Fin M → Word n,
    (∀ a : Fin M, hammingWeight (f a) = w) ∧
    (∀ a b : Fin M, a ≠ b → hammingDist (f a) (f b) ≥ d)

/-! ### 1. Basic Word Operations and Hamming Arithmetic -/

def tailWord {n : Nat} (u : Word (n + 1)) : Word n :=
  fun i => u i.succ

def consWord {n : Nat} (b : Bool) (u : Word n) : Word (n + 1) :=
  fun i => match i with
    | ⟨0, _⟩ => b
    | ⟨j + 1, h⟩ => u ⟨j, Nat.lt_of_succ_lt_succ h⟩

def compWord {n : Nat} (u : Word n) : Word n :=
  fun i => !u i

def concatWord {n1 n2 : Nat} (u : Word n1) (v : Word n2) : Word (n1 + n2) :=
  fun i =>
    if h : i.val < n1 then u ⟨i.val, h⟩
    else v ⟨i.val - n1, by omega⟩

theorem finRange_countP_succ (n : Nat) (p : Fin (n + 1) → Bool) :
    (List.finRange (n + 1)).countP p =
      (if p 0 then 1 else 0) + (List.finRange n).countP (fun i => p i.succ) := by
  rw [List.finRange_succ, List.countP_cons, List.countP_map]
  cases p 0 <;> simp [Nat.add_comm] <;> rfl

theorem hammingWeight_zero (u : Word 0) : hammingWeight u = 0 := rfl

theorem hammingWeight_succ {n : Nat} (u : Word (n + 1)) :
    hammingWeight u = (if u 0 then 1 else 0) + hammingWeight (tailWord u) :=
  finRange_countP_succ n (fun i => u i)

theorem hammingDist_zero (u v : Word 0) : hammingDist u v = 0 := rfl

theorem hammingDist_succ {n : Nat} (u v : Word (n + 1)) :
    hammingDist u v =
      (if (u 0 != v 0) then 1 else 0) + hammingDist (tailWord u) (tailWord v) :=
  finRange_countP_succ n (fun i => u i != v i)

theorem commonOnes_succ {n : Nat} (u v : Word (n + 1)) :
    commonOnes u v =
      (if (u 0 && v 0) then 1 else 0) + commonOnes (tailWord u) (tailWord v) :=
  finRange_countP_succ n (fun i => u i && v i)

theorem hammingDist_self {n : Nat} (u : Word n) : hammingDist u u = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [hammingDist_succ]
    simp [ih]

theorem hammingDist_symm {n : Nat} (u v : Word n) : hammingDist u v = hammingDist v u := by
  unfold hammingDist
  congr 1
  funext i
  cases u i <;> cases v i <;> rfl

theorem hammingDist_eq_zero_imp {n : Nat} {u v : Word n} (h : hammingDist u v = 0) : u = v := by
  induction n with
  | zero =>
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    rw [hammingDist_succ] at h
    have h0 : u 0 = v 0 := by
      cases hu : u 0 <;> cases hv : v 0 <;> simp [hu, hv] at h ⊢
    have ht : tailWord u = tailWord v := ih (by rw [h0] at h; simp at h; exact h)
    funext i
    match i with
    | ⟨0, _⟩ => exact h0
    | ⟨j + 1, hj⟩ => exact congrFun ht ⟨j, Nat.lt_of_succ_lt_succ hj⟩

theorem hammingDist_pos_of_ne {n : Nat} {u v : Word n} (h : u ≠ v) : hammingDist u v ≥ 1 := by
  cases hd : hammingDist u v with
  | zero => exact absurd (hammingDist_eq_zero_imp hd) h
  | succ k => omega

theorem hammingDist_add_two_commonOnes {n : Nat} (u v : Word n) :
    hammingDist u v + 2 * commonOnes u v = hammingWeight u + hammingWeight v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [hammingDist_succ, commonOnes_succ, hammingWeight_succ u, hammingWeight_succ v]
    have htail := ih (tailWord u) (tailWord v)
    cases u 0 <;> cases v 0 <;> simp <;> omega

theorem commonOnes_le_left {n : Nat} (u v : Word n) : commonOnes u v ≤ hammingWeight u := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    rw [commonOnes_succ, hammingWeight_succ u]
    have htail := ih (tailWord u) (tailWord v)
    cases u 0 <;> cases v 0 <;> simp <;> omega

theorem commonOnes_le_right {n : Nat} (u v : Word n) : commonOnes u v ≤ hammingWeight v := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    rw [commonOnes_succ, hammingWeight_succ v]
    have htail := ih (tailWord u) (tailWord v)
    cases u 0 <;> cases v 0 <;> simp <;> omega

theorem same_weight_dist_ge_2 {n k : Nat} {u v : Word n}
    (hu : hammingWeight u = k) (hv : hammingWeight v = k) (hne : u ≠ v) :
    hammingDist u v ≥ 2 := by
  have h1 := hammingDist_pos_of_ne hne
  have h2 := hammingDist_add_two_commonOnes u v
  omega

theorem same_weight_dist_ge_4 {n k : Nat} {u v : Word n}
    (hu : hammingWeight u = k) (hv : hammingWeight v = k) (hne : u ≠ v)
    (hne2 : hammingDist u v ≠ 2) : hammingDist u v ≥ 4 := by
  have h1 := hammingDist_pos_of_ne hne
  have h2 := hammingDist_add_two_commonOnes u v
  omega

theorem same_parity_diff_weight_dist_ge_2 {n : Nat} {u v : Word n}
    (hpar : hammingWeight u % 2 = hammingWeight v % 2)
    (hne : hammingWeight u ≠ hammingWeight v) :
    hammingDist u v ≥ 2 := by
  have hsum := hammingDist_add_two_commonOnes u v
  have hl := commonOnes_le_left u v
  have hr := commonOnes_le_right u v
  omega

theorem hammingWeight_comp {n : Nat} (u : Word n) :
    hammingWeight u + hammingWeight (compWord u) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [hammingWeight_succ u, hammingWeight_succ (compWord u)]
    have ht : tailWord (compWord u) = compWord (tailWord u) := rfl
    rw [ht]
    have htail := ih (tailWord u)
    have h0 : compWord u 0 = !u 0 := rfl
    rw [h0]
    cases u 0 <;> simp <;> omega

theorem hammingDist_comp {n : Nat} (u v : Word n) :
    hammingDist (compWord u) (compWord v) = hammingDist u v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [hammingDist_succ (compWord u) (compWord v), hammingDist_succ u v]
    have htu : tailWord (compWord u) = compWord (tailWord u) := rfl
    have htv : tailWord (compWord v) = compWord (tailWord v) := rfl
    have h0u : compWord u 0 = !u 0 := rfl
    have h0v : compWord v 0 = !v 0 := rfl
    rw [htu, htv, h0u, h0v, ih]
    cases u 0 <;> cases v 0 <;> simp

theorem compWord_injective {n : Nat} {u v : Word n} (h : compWord u = compWord v) : u = v := by
  funext i
  have hi := congrFun h i
  unfold compWord at hi
  cases hu : u i <;> cases hv : v i <;> simp [hu, hv] at hi ⊢

/-- Helper: countP over `List.finRange` splits cleanly across `n1 + n2`. -/
theorem countP_finRange_eq_range (n : Nat) (p : Fin n → Bool) :
    (List.finRange n).countP p =
      (List.range n).countP (fun k => if h : k < n then p ⟨k, h⟩ else false) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [finRange_countP_succ, List.range_succ_eq_map, List.countP_cons, List.countP_map]
    have h0 : (if h : 0 < n + 1 then p ⟨0, h⟩ else false) = p 0 := by simp
    rw [h0, ih (fun i => p i.succ)]
    have hfun : (fun k : Nat => (if h : k + 1 < n + 1 then p ⟨k + 1, h⟩ else false)) =
                (fun k : Nat => if h : k < n then p (Fin.succ ⟨k, h⟩) else false) := by
      funext k
      by_cases hk : k < n
      · have hk1 : k + 1 < n + 1 := Nat.succ_lt_succ hk
        simp [hk, hk1, Fin.succ]
      · have hk1 : ¬ (k + 1 < n + 1) := by omega
        simp [hk, hk1]
    have hcomp : ((fun k => if h : k < n + 1 then p ⟨k, h⟩ else false) ∘ Nat.succ) =
                 (fun k => if h : k + 1 < n + 1 then p ⟨k + 1, h⟩ else false) := rfl
    rw [hcomp, hfun]
    cases p 0 <;> simp [Nat.add_comm]

theorem list_range_add_split (n1 n2 : Nat) :
    List.range (n1 + n2) = List.range n1 ++ (List.range n2).map (fun j => n1 + j) := by
  induction n2 with
  | zero => simp
  | succ n2 ih =>
    rw [← Nat.add_assoc, List.range_succ, List.range_succ, List.map_append, List.map_singleton,
        ← List.append_assoc, ih]

theorem countP_finRange_add (n1 n2 : Nat) (p : Fin (n1 + n2) → Bool) :
    (List.finRange (n1 + n2)).countP p =
      (List.finRange n1).countP (fun i => p ⟨i.val, by omega⟩) +
      (List.finRange n2).countP (fun j => p ⟨n1 + j.val, by omega⟩) := by
  rw [countP_finRange_eq_range (n1 + n2), countP_finRange_eq_range n1, countP_finRange_eq_range n2]
  rw [list_range_add_split, List.countP_append, List.countP_map]
  congr 1
  · apply List.countP_congr
    intro k hk
    rw [List.mem_range] at hk
    have hlt : k < n1 + n2 := by omega
    simp [hk, hlt]
  · apply List.countP_congr
    intro j hj
    rw [List.mem_range] at hj
    have hlt : n1 + j < n1 + n2 := by omega
    simp [Function.comp, hj, hlt]

theorem hammingWeight_concat {n1 n2 : Nat} (u : Word n1) (v : Word n2) :
    hammingWeight (concatWord u v) = hammingWeight u + hammingWeight v := by
  unfold hammingWeight
  rw [countP_finRange_add]
  congr 1
  · congr 1
    funext i
    unfold concatWord
    simp [i.isLt]
  · congr 1
    funext j
    unfold concatWord
    have hnot : ¬ (n1 + j.val < n1) := by omega
    simp [hnot]

theorem hammingDist_concat {n1 n2 : Nat} (u1 u2 : Word n1) (v1 v2 : Word n2) :
    hammingDist (concatWord u1 v1) (concatWord u2 v2) = hammingDist u1 u2 + hammingDist v1 v2 := by
  unfold hammingDist
  rw [countP_finRange_add]
  congr 1
  · congr 1
    funext i
    unfold concatWord
    simp [i.isLt]
  · congr 1
    funext j
    unfold concatWord
    have hnot : ¬ (n1 + j.val < n1) := by omega
    simp [hnot]

/-! ### 2. BitTrie Representation and Kernel-Checked Soundness -/

/-- A pruned binary trie storing a color `c : Nat` (`0` = uncolored, `1..K` = color classes)
    at depth `n` for binary words of length `n`. -/
inductive BitTrie where
  | empty : BitTrie
  | leaf (c : Nat) : BitTrie
  | node (l r : BitTrie) : BitTrie

def lookup : (n : Nat) → BitTrie → Word n → Nat
  | _, .empty, _ => 0
  | 0, .leaf c, _ => c
  | _ + 1, .leaf _, _ => 0
  | 0, .node _ _, _ => 0
  | n + 1, .node l r, u =>
    if u 0 then lookup n r (tailWord u) else lookup n l (tailWord u)

def checkDist0 : BitTrie → BitTrie → Bool
  | .empty, _ => true
  | _, .empty => true
  | .leaf c1, .leaf c2 => c1 == 0 || c1 != c2
  | .node a0 a1, .node b0 b1 => checkDist0 a0 b0 && checkDist0 a1 b1
  | _, _ => false

def checkDist1 : BitTrie → BitTrie → Bool
  | .empty, _ => true
  | _, .empty => true
  | .node a0 a1, .node b0 b1 =>
    checkDist1 a0 b0 && checkDist1 a1 b1 && checkDist0 a1 b0 && checkDist0 a0 b1
  | _, _ => false

def checkDist2 : BitTrie → Bool
  | .empty => true
  | .leaf _ => true
  | .node l r => checkDist2 l && checkDist2 r && checkDist1 l r

def checkWeight : Nat → Nat → BitTrie → Bool
  | _, _, .empty => true
  | 0, 0, .leaf _ => true
  | 0, _ + 1, .leaf c => c == 0
  | d + 1, 0, .node l r => checkWeight d 0 l && (match r with | .empty => true | _ => false)
  | d + 1, k + 1, .node l r => checkWeight d (k + 1) l && checkWeight d k r
  | _, _, _ => false

def countColor (c : Nat) : BitTrie → Nat
  | .empty => 0
  | .leaf v => if v == c then 1 else 0
  | .node l r => countColor c l + countColor c r

def collectColor (c : Nat) : (n : Nat) → BitTrie → List (Word n)
  | _, .empty => []
  | 0, .leaf v => if v == c then [fun i => Fin.elim0 i] else []
  | _ + 1, .leaf _ => []
  | 0, .node _ _ => []
  | n + 1, .node l r =>
    (collectColor c n l).map (consWord false) ++ (collectColor c n r).map (consWord true)

theorem checkDist0_sound : ∀ (n : Nat) (a b : BitTrie) (u : Word n),
    checkDist0 a b = true → lookup n a u ≠ 0 → lookup n a u ≠ lookup n b u := by
  intro n
  induction n with
  | zero =>
    intro a b u hchk hnz
    cases a <;> cases b <;> simp [checkDist0, lookup] at hchk hnz ⊢
    case leaf.empty => exact hnz
    case leaf.leaf c1 c2 =>
      rcases hchk with h0 | hne
      · exact absurd h0 hnz
      · exact hne
  | succ n ih =>
    intro a b u hchk hnz
    cases a <;> cases b <;> simp [checkDist0, lookup] at hchk hnz ⊢
    case node.empty => exact hnz
    case node.node a0 a1 b0 b1 =>
      rcases hchk with ⟨h0, h1⟩
      cases hu : u 0 <;> simp [hu] at hnz ⊢
      · exact ih a0 b0 (tailWord u) h0 hnz
      · exact ih a1 b1 (tailWord u) h1 hnz

theorem checkDist1_sound : ∀ (n : Nat) (a b : BitTrie) (u v : Word n),
    checkDist1 a b = true → hammingDist u v = 1 →
    lookup n a u ≠ 0 → lookup n a u ≠ lookup n b v := by
  intro n
  induction n with
  | zero =>
    intro a b u v _ hdist _
    rw [hammingDist_zero] at hdist
    omega
  | succ n ih =>
    intro a b u v hchk hdist hnz
    cases a <;> cases b <;> simp [checkDist1, lookup] at hchk hnz ⊢
    case node.empty => exact hnz
    case node.node a0 a1 b0 b1 =>
      rcases hchk with ⟨⟨⟨h10, h11⟩, h010⟩, h001⟩
      rw [hammingDist_succ] at hdist
      cases hu : u 0 <;> cases hv : v 0 <;> simp [hu, hv] at hdist hnz ⊢
      · exact ih a0 b0 (tailWord u) (tailWord v) h10 hdist hnz
      · have ht := hammingDist_eq_zero_imp (by omega : hammingDist (tailWord u) (tailWord v) = 0)
        rw [← ht]
        exact checkDist0_sound n a0 b1 (tailWord u) h001 hnz
      · have ht := hammingDist_eq_zero_imp (by omega : hammingDist (tailWord u) (tailWord v) = 0)
        rw [← ht]
        exact checkDist0_sound n a1 b0 (tailWord u) h010 hnz
      · exact ih a1 b1 (tailWord u) (tailWord v) h11 hdist hnz

theorem checkDist2_sound : ∀ (n : Nat) (t : BitTrie) (u v : Word n),
    checkDist2 t = true → hammingDist u v = 2 →
    lookup n t u ≠ 0 → lookup n t u ≠ lookup n t v := by
  intro n
  induction n with
  | zero =>
    intro t u v _ hdist _
    rw [hammingDist_zero] at hdist
    omega
  | succ n ih =>
    intro t u v hchk hdist hnz
    cases t <;> simp [checkDist2, lookup] at hchk hnz ⊢
    case node l r =>
      rcases hchk with ⟨⟨hl, hr⟩, h1⟩
      rw [hammingDist_succ] at hdist
      cases hu : u 0 <;> cases hv : v 0 <;> simp [hu, hv] at hdist hnz ⊢
      · exact ih l (tailWord u) (tailWord v) hl hdist hnz
      · exact checkDist1_sound n l r (tailWord u) (tailWord v) h1 (by omega) hnz
      · have hsym : hammingDist (tailWord v) (tailWord u) = 1 := by
          rw [hammingDist_symm]; omega
        intro heq
        have hnzv : lookup n l (tailWord v) ≠ 0 := by rw [← heq]; exact hnz
        exact checkDist1_sound n l r (tailWord v) (tailWord u) h1 hsym hnzv heq.symm
      · exact ih r (tailWord u) (tailWord v) hr hdist hnz

theorem checkWeight_sound : ∀ (n k : Nat) (t : BitTrie) (u : Word n),
    checkWeight n k t = true → lookup n t u ≠ 0 → hammingWeight u = k := by
  intro n
  induction n with
  | zero =>
    intro k t u hchk hnz
    cases k <;> cases t <;> simp [checkWeight, lookup, hammingWeight_zero] at hchk hnz ⊢
    case succ.leaf => exact absurd hchk hnz
  | succ n ih =>
    intro k t u hchk hnz
    cases k with
    | zero =>
      cases t <;> simp [checkWeight, lookup] at hchk hnz ⊢
      case node l r =>
        rcases hchk with ⟨hl, hr⟩
        cases r with
        | empty =>
          cases hu : u 0
          · simp [hu] at hnz
            rw [hammingWeight_succ, hu]
            simp [ih 0 l (tailWord u) hl hnz]
          · simp [hu, lookup] at hnz
        | leaf _ => simp at hr
        | node _ _ => simp at hr
    | succ k =>
      cases t <;> simp [checkWeight, lookup] at hchk hnz ⊢
      case node l r =>
        rcases hchk with ⟨hl, hr⟩
        rw [hammingWeight_succ]
        cases hu : u 0 <;> simp [hu] at hnz ⊢
        · exact ih (k + 1) l (tailWord u) hl hnz
        · have ht := ih k r (tailWord u) hr hnz; omega

theorem collectColor_length : ∀ (n k c : Nat) (t : BitTrie),
    checkWeight n k t = true → (collectColor c n t).length = countColor c t := by
  intro n
  induction n with
  | zero =>
    intro k c t hchk
    cases k <;> cases t <;> simp [checkWeight, collectColor, countColor] at hchk ⊢
    · split <;> rfl
    · split <;> rfl
  | succ n ih =>
    intro k c t hchk
    cases k with
    | zero =>
      cases t <;> simp [checkWeight, collectColor, countColor] at hchk ⊢
      case node l r =>
        rcases hchk with ⟨hl, hr⟩
        cases r with
        | empty => simp [collectColor, countColor, ih 0 c l hl]
        | leaf _ => simp at hr
        | node _ _ => simp at hr
    | succ k =>
      cases t <;> simp [checkWeight, collectColor, countColor] at hchk ⊢
      case node l r =>
        rcases hchk with ⟨hl, hr⟩
        rw [ih (k + 1) c l hl, ih k c r hr]

theorem consWord_injective {n : Nat} {b1 b2 : Bool} {u1 u2 : Word n}
    (h : consWord b1 u1 = consWord b2 u2) : b1 = b2 ∧ u1 = u2 := by
  constructor
  · exact congrFun h 0
  · funext i
    exact congrFun h i.succ

theorem lookup_consWord {n : Nat} (b : Bool) (l r : BitTrie) (u : Word n) :
    lookup (n + 1) (.node l r) (consWord b u) = if b then lookup n r u else lookup n l u := by
  have h0 : consWord b u 0 = b := rfl
  have ht : tailWord (consWord b u) = u := by funext i; rfl
  simp [lookup, h0, ht]

theorem mem_collectColor_lookup : ∀ (n c : Nat) (t : BitTrie) (u : Word n),
    u ∈ collectColor c n t → lookup n t u = c := by
  intro n
  induction n with
  | zero =>
    intro c t u hmem
    cases t <;> simp [collectColor] at hmem
    case leaf v =>
      simp [lookup, hmem.1]
  | succ n ih =>
    intro c t u hmem
    cases t <;> simp [collectColor] at hmem
    case node l r =>
      rcases hmem with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · rw [lookup_consWord]; simp [ih c l x hx]
      · rw [lookup_consWord]; simp [ih c r x hx]

theorem nodup_map_of_inj {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y)
    {l : List α} (h : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    constructor
    · intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨y, hy, hxy⟩
      exact h.1 (hinj y x hxy ▸ hy)
    · exact ih h.2

theorem collectColor_nodup : ∀ (n c : Nat) (t : BitTrie), (collectColor c n t).Nodup := by
  intro n
  induction n with
  | zero =>
    intro c t
    cases t <;> simp [collectColor]
    case leaf v =>
      split <;> simp
  | succ n ih =>
    intro c t
    cases t <;> simp [collectColor]
    case node l r =>
      rw [List.nodup_append]
      refine ⟨nodup_map_of_inj (fun x y h => (consWord_injective h).2) (ih c l),
              nodup_map_of_inj (fun x y h => (consWord_injective h).2) (ih c r), ?_⟩
      intro a ha b hb hab
      rw [List.mem_map] at ha hb
      rcases ha with ⟨x, _, rfl⟩
      rcases hb with ⟨y, _, rfl⟩
      have hb0 := (consWord_injective hab).1
      cases hb0

theorem nodup_get_injective {α : Type} {l : List α} (hnd : l.Nodup) {i j : Fin l.length}
    (heq : l.get i = l.get j) : i = j := by
  induction l with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨0, _⟩, ⟨j + 1, hj⟩ =>
      simp only [List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ] at heq
      have hmem : xs[j]'(Nat.lt_of_succ_lt_succ hj) ∈ xs := List.getElem_mem _
      rw [← heq] at hmem
      exact absurd hmem hnd.1
    | ⟨i + 1, hi⟩, ⟨0, _⟩ =>
      simp only [List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ] at heq
      have hmem : xs[i]'(Nat.lt_of_succ_lt_succ hi) ∈ xs := List.getElem_mem _
      rw [heq] at hmem
      exact absurd hmem hnd.1
    | ⟨i + 1, hi⟩, ⟨j + 1, hj⟩ =>
      simp only [List.get_eq_getElem, List.getElem_cons_succ] at heq
      have hsub := ih hnd.2 (i := ⟨i, Nat.lt_of_succ_lt_succ hi⟩) (j := ⟨j, Nat.lt_of_succ_lt_succ hj⟩)
        (by simpa [List.get_eq_getElem] using heq)
      have hv : i = j := congrArg Fin.val hsub
      exact Fin.ext (by simp [hv])

/-! ### 3. CodePartition Interface and Generic Product-Partition Soundness -/

/-- A verified family of pairwise-disjoint d >= 4 constant-weight codes of length `n` and weight `k`,
    with class sizes given by `sizes`. -/
structure CodePartition (n k : Nat) (sizes : List Nat) where
  classes : (r : Fin sizes.length) → Fin (sizes.get r) → Word n
  weight_eq : ∀ r a, hammingWeight (classes r a) = k
  intra_dist : ∀ r a b, a ≠ b → hammingDist (classes r a) (classes r b) ≥ 4
  inter_disj : ∀ r1 r2 a b, r1 ≠ r2 → classes r1 a ≠ classes r2 b

theorem bitTrie_class_len (n k K : Nat) (t : BitTrie) (sizes : List Nat)
    (hw : checkWeight n k t = true)
    (hc : (List.range K).map (fun i => countColor (i + 1) t) = sizes)
    (r : Fin sizes.length) :
    (collectColor (r.val + 1) n t).length = sizes.get r := by
  have h1 : (collectColor (r.val + 1) n t).length = countColor (r.val + 1) t :=
    collectColor_length n k (r.val + 1) t hw
  have hlenEq : K = sizes.length := by
    have := congrArg List.length hc
    simpa using this
  have hrK : r.val < K := by omega
  have h2 : sizes.get r = countColor (r.val + 1) t := by
    have hget : sizes[r.val]'(r.isLt) =
        ((List.range K).map (fun i => countColor (i + 1) t))[r.val]'(by simp; exact hrK) := by
      subst hc; rfl
    simpa [List.getElem_map, List.getElem_range] using hget
  omega

/-- Build a zero-gap `CodePartition` directly from a kernel-checked `BitTrie`. -/
def partitionOfBitTrie (n k K : Nat) (t : BitTrie) (sizes : List Nat)
    (hw : checkWeight n k t = true)
    (hd : checkDist2 t = true)
    (hc : (List.range K).map (fun i => countColor (i + 1) t) = sizes) :
    CodePartition n k sizes where
  classes := fun r a =>
    (collectColor (r.val + 1) n t).get ⟨a.val, by rw [bitTrie_class_len n k K t sizes hw hc r]; exact a.isLt⟩
  weight_eq := fun r a => by
    have hmem := List.get_mem (collectColor (r.val + 1) n t)
      ⟨a.val, by rw [bitTrie_class_len n k K t sizes hw hc r]; exact a.isLt⟩
    have hlu := mem_collectColor_lookup n (r.val + 1) t _ hmem
    exact checkWeight_sound n k t _ hw (by omega)
  intra_dist := fun r a b hab => by
    let ia : Fin (collectColor (r.val + 1) n t).length :=
      ⟨a.val, by rw [bitTrie_class_len n k K t sizes hw hc r]; exact a.isLt⟩
    let ib : Fin (collectColor (r.val + 1) n t).length :=
      ⟨b.val, by rw [bitTrie_class_len n k K t sizes hw hc r]; exact b.isLt⟩
    have hnd := collectColor_nodup n (r.val + 1) t
    have hne : (collectColor (r.val + 1) n t).get ia ≠ (collectColor (r.val + 1) n t).get ib := by
      intro heq
      have heqi : ia = ib := nodup_get_injective hnd heq
      exact hab (Fin.ext (by simpa [ia, ib] using congrArg Fin.val heqi))
    have hlua := mem_collectColor_lookup n (r.val + 1) t _ (List.get_mem _ ia)
    have hlub := mem_collectColor_lookup n (r.val + 1) t _ (List.get_mem _ ib)
    have hwa := checkWeight_sound n k t _ hw (by rw [hlua]; exact Nat.succ_ne_zero _)
    have hwb := checkWeight_sound n k t _ hw (by rw [hlub]; exact Nat.succ_ne_zero _)
    have hne2 : hammingDist ((collectColor (r.val + 1) n t).get ia)
                            ((collectColor (r.val + 1) n t).get ib) ≠ 2 := by
      intro hd2
      have hdiff := checkDist2_sound n t _ _ hd hd2 (by rw [hlua]; exact Nat.succ_ne_zero _)
      rw [hlua, hlub] at hdiff
      exact hdiff rfl
    exact same_weight_dist_ge_4 hwa hwb hne hne2
  inter_disj := fun r1 r2 a b hne heq => by
    have hlu1 := mem_collectColor_lookup n (r1.val + 1) t _
      (List.get_mem _ ⟨a.val, by rw [bitTrie_class_len n k K t sizes hw hc r1]; exact a.isLt⟩)
    have hlu2 := mem_collectColor_lookup n (r2.val + 1) t _
      (List.get_mem _ ⟨b.val, by rw [bitTrie_class_len n k K t sizes hw hc r2]; exact b.isLt⟩)
    rw [heq] at hlu1
    have hv : r1.val = r2.val := by omega
    exact hne (Fin.ext hv)

/-- Complement symmetry: any partition of J(n, k) gives a partition of J(n, n - k) with identical sizes. -/
def CodePartition.complement {n k : Nat} {sizes : List Nat} (_hk : k ≤ n)
    (P : CodePartition n k sizes) : CodePartition n (n - k) sizes where
  classes := fun r a => compWord (P.classes r a)
  weight_eq := fun r a => by
    have h := hammingWeight_comp (P.classes r a)
    have hw := P.weight_eq r a
    omega
  intra_dist := fun r a b hab => by
    rw [hammingDist_comp]
    exact P.intra_dist r a b hab
  inter_disj := fun r1 r2 a b hne heq =>
    P.inter_disj r1 r2 a b hne (compWord_injective heq)

/-- Algebraic trivial partition of weight 0: 1 class of size 1. -/
def triv0Partition (n : Nat) : CodePartition n 0 [1] where
  classes := fun _ _ => fun _ => false
  weight_eq := fun _ _ => by
    unfold hammingWeight
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [finRange_countP_succ]
      simp [ih]
  intra_dist := fun r a b hab => by
    cases r with | mk rv hlt =>
      have hrv : rv = 0 := by simp only [List.length_cons, List.length_nil] at hlt; omega
      subst hrv
      have ha : a.val < 1 := a.isLt
      have hb : b.val < 1 := b.isLt
      exact absurd (Fin.ext (by omega)) hab
  inter_disj := fun r1 r2 _ _ hne => by
    have h1 : r1.val < 1 := r1.isLt
    have h2 : r2.val < 1 := r2.isLt
    exact absurd (Fin.ext (by omega)) hne

/-- Algebraic trivial partition of weight 1: n classes of size 1. -/
def triv1Partition (n : Nat) : CodePartition n 1 (List.replicate n 1) where
  classes := fun r _ => fun i => i.val == r.val
  weight_eq := fun r _ => by
    have hr : r.val < n := by have := r.isLt; simp at this; exact this
    unfold hammingWeight
    have hcount : ∀ (m v : Nat),
        (List.finRange m).countP (fun i => i.val == v) = if v < m then 1 else 0 := by
      intro m
      induction m with
      | zero => intro v; simp [List.finRange]
      | succ m ih =>
        intro v
        rw [finRange_countP_succ]
        cases v with
        | zero =>
          have h0 : (List.finRange m).countP (fun i => (Fin.succ i).val == 0) = 0 := by
            have hfalse : (fun i : Fin m => (Fin.succ i).val == 0) = (fun _ => false) := by
              funext i; simp [Fin.succ]
            rw [hfalse]
            induction (List.finRange m) with
            | nil => rfl
            | cons _ xs ihx => rw [List.countP_cons]; simp [ihx]
          rw [h0]; simp
        | succ v =>
          have h2 : (fun i : Fin m => (Fin.succ i).val == v + 1) = (fun i : Fin m => i.val == v) := by
            funext i; simp [Fin.succ]
          rw [h2, ih v]
          have h0 : ((0 : Fin (m + 1)).val == v + 1) = false := rfl
          rw [h0]
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          split <;> split <;> omega
    rw [hcount n r.val]
    simp [hr]
  intra_dist := fun r a b hab => by
    have ha : a.val = 0 := by have := a.isLt; simp at this; exact this
    have hb : b.val = 0 := by have := b.isLt; simp at this; exact this
    exact absurd (Fin.ext (by omega)) hab
  inter_disj := fun r1 r2 _ _ hne heq => by
    have hr1 : r1.val < n := by have := r1.isLt; simp at this; exact this
    have h0 := congrFun heq ⟨r1.val, hr1⟩
    simp at h0
    exact hne (Fin.ext h0)

/-! ### 4. Product Layer and Multi-Layer Assembly into HasConstantWeightCode -/

/-- Dot product of two class-size lists. -/
def dotSizes : List Nat → List Nat → Nat
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dotSizes as bs

/-- An explicit list of codewords for one product layer (k1, k2) with left weight k1 and right weight k2. -/
structure VerifiedLayer (n1 n2 k1 k2 M : Nat) where
  code : Fin M → Word (n1 + n2)
  left_wt : ∀ a, hammingWeight (fun i : Fin n1 => code a ⟨i.val, by omega⟩) = k1
  right_wt : ∀ a, hammingWeight (fun j : Fin n2 => code a ⟨n1 + j.val, by omega⟩) = k2
  dist_ge_4 : ∀ a b, a ≠ b → hammingDist (code a) (code b) ≥ 4

/-- Helper: concatenate two indexed families `Fin M1 → α` and `Fin M2 → α` into `Fin (M1 + M2) → α`. -/
def appendFin {α : Type} {M1 M2 : Nat} (f1 : Fin M1 → α) (f2 : Fin M2 → α) : Fin (M1 + M2) → α :=
  fun i =>
    if h : i.val < M1 then f1 ⟨i.val, h⟩
    else f2 ⟨i.val - M1, by omega⟩

/-- Decoded coordinates inside a product layer indexed by `dotSizes s1 s2`. -/
structure DotCoord (s1 s2 : List Nat) where
  r : Nat
  hr1 : r < s1.length
  hr2 : r < s2.length
  a : Fin (s1.get ⟨r, hr1⟩)
  b : Fin (s2.get ⟨r, hr2⟩)

def shiftDot {a b : Nat} {as bs : List Nat} (d : DotCoord as bs) : DotCoord (a :: as) (b :: bs) :=
  { r := d.r + 1
    hr1 := Nat.succ_lt_succ d.hr1
    hr2 := Nat.succ_lt_succ d.hr2
    a := d.a
    b := d.b }

theorem shiftDot_inj {a b : Nat} {as bs : List Nat} {d1 d2 : DotCoord as bs}
    (h : shiftDot (a := a) (b := b) d1 = shiftDot (a := a) (b := b) d2) : d1 = d2 := by
  cases d1; cases d2
  unfold shiftDot at h
  injection h with hr ha hb
  have hr' : _ = _ := Nat.succ.inj hr
  subst hr'
  cases ha; cases hb
  rfl

def decodeDot : (s1 s2 : List Nat) → Fin (dotSizes s1 s2) → DotCoord s1 s2
  | [], _, i => Fin.elim0 i
  | _ :: _, [], i => Fin.elim0 i
  | a :: as, b :: bs, i =>
    if hi : i.val < a * b then
      if hb : b = 0 then
        False.elim (by have : i.val < a * 0 := hb ▸ hi; omega)
      else
        have hpos : 0 < b := Nat.pos_of_ne_zero hb
        { r := 0
          hr1 := Nat.zero_lt_succ _
          hr2 := Nat.zero_lt_succ _
          a := ⟨i.val / b, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi)⟩
          b := ⟨i.val % b, Nat.mod_lt i.val hpos⟩ }
    else
      shiftDot (decodeDot as bs ⟨i.val - a * b, by
        have hlt : i.val < a * b + dotSizes as bs := i.isLt
        omega⟩)

theorem decodeDot_injective : ∀ (s1 s2 : List Nat) (i j : Fin (dotSizes s1 s2)),
    decodeDot s1 s2 i = decodeDot s1 s2 j → i = j := by
  intro s1
  induction s1 with
  | nil => intro s2 i; exact Fin.elim0 i
  | cons a as ih =>
    intro s2
    cases s2 with
    | nil => intro i; exact Fin.elim0 i
    | cons b bs =>
      intro i j heq
      unfold decodeDot at heq
      by_cases hi : i.val < a * b <;> by_cases hj : j.val < a * b
      · simp only [hi, hj, ↓reduceDIte] at heq
        by_cases hb : b = 0
        · have : i.val < a * 0 := hb ▸ hi; omega
        · simp only [hb, ↓reduceDIte] at heq
          have ha : i.val / b = j.val / b := congrArg (fun c => c.a.val) heq
          have hmod : i.val % b = j.val % b := congrArg (fun c => c.b.val) heq
          have hdi := Nat.div_add_mod i.val b
          have hdj := Nat.div_add_mod j.val b
          exact Fin.ext (by rw [← hdi, ← hdj, ha, hmod])
      · simp only [hi, hj, ↓reduceDIte] at heq
        by_cases hb : b = 0
        · have : i.val < a * 0 := hb ▸ hi; omega
        · simp only [hb, ↓reduceDIte] at heq
          have hr := congrArg DotCoord.r heq
          exact absurd hr (Nat.zero_ne_add_one _)
      · simp only [hi, hj, ↓reduceDIte] at heq
        by_cases hb : b = 0
        · have : j.val < a * 0 := hb ▸ hj; omega
        · simp only [hb, ↓reduceDIte] at heq
          have hr := congrArg DotCoord.r heq
          exact absurd hr.symm (Nat.zero_ne_add_one _)
      · simp only [hi, hj, ↓reduceDIte] at heq
        have hsub := shiftDot_inj heq
        have hfin := ih bs _ _ hsub
        have hval := congrArg Fin.val hfin
        simp at hval
        exact Fin.ext (by omega)

/-- Build a `VerifiedLayer` from two `CodePartition`s by pairing their color classes r = 0, 1, ... -/
def buildLayer {n1 n2 k1 k2 : Nat} {s1 s2 : List Nat}
    (P1 : CodePartition n1 k1 s1) (P2 : CodePartition n2 k2 s2) :
    VerifiedLayer n1 n2 k1 k2 (dotSizes s1 s2) where
  code := fun i =>
    let d := decodeDot s1 s2 i
    concatWord (P1.classes ⟨d.r, d.hr1⟩ d.a) (P2.classes ⟨d.r, d.hr2⟩ d.b)
  left_wt := fun i => by
    dsimp only
    let d := decodeDot s1 s2 i
    have hfn : (fun q : Fin n1 =>
        concatWord (P1.classes ⟨d.r, d.hr1⟩ d.a) (P2.classes ⟨d.r, d.hr2⟩ d.b) ⟨q.val, by omega⟩) =
        P1.classes ⟨d.r, d.hr1⟩ d.a := by
      funext q; unfold concatWord; simp [q.isLt]
    rw [hfn]
    exact P1.weight_eq ⟨d.r, d.hr1⟩ d.a
  right_wt := fun i => by
    dsimp only
    let d := decodeDot s1 s2 i
    have hfn : (fun q : Fin n2 =>
        concatWord (P1.classes ⟨d.r, d.hr1⟩ d.a) (P2.classes ⟨d.r, d.hr2⟩ d.b) ⟨n1 + q.val, by omega⟩) =
        P2.classes ⟨d.r, d.hr2⟩ d.b := by
      funext q; unfold concatWord
      have hnot : ¬ (n1 + q.val < n1) := by omega
      simp [hnot]
    rw [hfn]
    exact P2.weight_eq ⟨d.r, d.hr2⟩ d.b
  dist_ge_4 := fun i j hij => by
    dsimp only
    rw [hammingDist_concat]
    have hdne : decodeDot s1 s2 i ≠ decodeDot s1 s2 j :=
      fun heq => hij (decodeDot_injective s1 s2 i j heq)
    generalize hdi : decodeDot s1 s2 i = di at hdne ⊢
    generalize hdj : decodeDot s1 s2 j = dj at hdne ⊢
    cases di with | mk r1 hr11 hr12 a1 b1 =>
    cases dj with | mk r2 hr21 hr22 a2 b2 =>
    dsimp only
    by_cases hreq : r1 = r2
    · subst hreq
      by_cases haeq : a1 = a2
      · subst haeq
        have hbne : b1 ≠ b2 := fun h => by subst h; exact hdne rfl
        have h2 := P2.intra_dist ⟨r1, hr12⟩ b1 b2 hbne
        omega
      · have h1 := P1.intra_dist ⟨r1, hr11⟩ a1 a2 haeq
        omega
    · have hu : P1.classes ⟨r1, hr11⟩ a1 ≠ P1.classes ⟨r2, hr21⟩ a2 :=
        P1.inter_disj ⟨r1, hr11⟩ ⟨r2, hr21⟩ a1 a2 (fun h => hreq (congrArg Fin.val h))
      have hv : P2.classes ⟨r1, hr12⟩ b1 ≠ P2.classes ⟨r2, hr22⟩ b2 :=
        P2.inter_disj ⟨r1, hr12⟩ ⟨r2, hr22⟩ b1 b2 (fun h => hreq (congrArg Fin.val h))
      have hd1 := same_weight_dist_ge_2 (P1.weight_eq _ a1) (P1.weight_eq _ a2) hu
      have hd2 := same_weight_dist_ge_2 (P2.weight_eq _ b1) (P2.weight_eq _ b2) hv
      omega

/-- A verified union of same-parity product layers with total weight `w` and distinct left weights in `k1s`. -/
structure VerifiedUnion (n1 n2 w par : Nat) (k1s : List Nat) (M : Nat) where
  code : Fin M → Word (n1 + n2)
  weight_eq : ∀ a, hammingWeight (code a) = w
  left_wt_mem : ∀ a, hammingWeight (fun i : Fin n1 => code a ⟨i.val, by omega⟩) ∈ k1s
  left_wt_par : ∀ a, hammingWeight (fun i : Fin n1 => code a ⟨i.val, by omega⟩) % 2 = par
  dist_ge_4 : ∀ a b, a ≠ b → hammingDist (code a) (code b) ≥ 4

def emptyUnion (n1 n2 w par : Nat) : VerifiedUnion n1 n2 w par [] 0 where
  code := fun i => Fin.elim0 i
  weight_eq := fun i => Fin.elim0 i
  left_wt_mem := fun i => Fin.elim0 i
  left_wt_par := fun i => Fin.elim0 i
  dist_ge_4 := fun i => Fin.elim0 i

theorem word_split_weight {n1 n2 : Nat} (u : Word (n1 + n2)) :
    hammingWeight u =
      hammingWeight (fun i : Fin n1 => u ⟨i.val, by omega⟩) +
      hammingWeight (fun j : Fin n2 => u ⟨n1 + j.val, by omega⟩) := by
  unfold hammingWeight
  exact countP_finRange_add n1 n2 (fun i => u i)

theorem word_split_dist {n1 n2 : Nat} (u v : Word (n1 + n2)) :
    hammingDist u v =
      hammingDist (fun i : Fin n1 => u ⟨i.val, by omega⟩) (fun i : Fin n1 => v ⟨i.val, by omega⟩) +
      hammingDist (fun j : Fin n2 => u ⟨n1 + j.val, by omega⟩) (fun j : Fin n2 => v ⟨n1 + j.val, by omega⟩) := by
  unfold hammingDist
  exact countP_finRange_add n1 n2 (fun i => u i != v i)

/-- Prepend a verified layer `(k1, k2)` with fresh left weight `k1 ∉ k1s` and same parity `par`
    to a verified multi-layer union. -/
def addLayer {n1 n2 w par k1 k2 M1 M2 : Nat} {k1s : List Nat}
    (L : VerifiedLayer n1 n2 k1 k2 M1)
    (U : VerifiedUnion n1 n2 w par k1s M2)
    (hw : k1 + k2 = w)
    (hpar : k1 % 2 = par)
    (hfresh : k1 ∉ k1s) :
    VerifiedUnion n1 n2 w par (k1 :: k1s) (M1 + M2) where
  code := appendFin L.code U.code
  weight_eq := fun a => by
    unfold appendFin
    split
    · rw [word_split_weight, L.left_wt, L.right_wt, hw]
    · exact U.weight_eq _
  left_wt_mem := fun a => by
    unfold appendFin
    split
    · rw [L.left_wt]
      exact List.Mem.head k1s
    · exact List.Mem.tail k1 (U.left_wt_mem _)
  left_wt_par := fun a => by
    unfold appendFin
    split
    · rw [L.left_wt]; exact hpar
    · exact U.left_wt_par _
  dist_ge_4 := fun a b hab => by
    unfold appendFin
    by_cases ha : a.val < M1 <;> by_cases hb : b.val < M1
    · simp only [ha, hb, ↓reduceDIte]
      exact L.dist_ge_4 ⟨a.val, ha⟩ ⟨b.val, hb⟩ (fun h => hab (Fin.ext (by simpa using congrArg Fin.val h)))
    · simp only [ha, hb, ↓reduceDIte]
      rw [word_split_dist]
      let la : Fin M1 := ⟨a.val, ha⟩
      let ub : Fin M2 := ⟨b.val - M1, by omega⟩
      have hlw_a := L.left_wt la
      have hrw_a := L.right_wt la
      have hlw_b_mem := U.left_wt_mem ub
      have hlw_b_par := U.left_wt_par ub
      have htot_b := U.weight_eq ub
      rw [word_split_weight] at htot_b
      have hlw_ne : hammingWeight (fun i : Fin n1 => L.code la ⟨i.val, by omega⟩) ≠
                    hammingWeight (fun i : Fin n1 => U.code ub ⟨i.val, by omega⟩) := by
        rw [hlw_a]
        intro heq
        rw [heq] at hfresh
        exact hfresh hlw_b_mem
      have hlw_par : hammingWeight (fun i : Fin n1 => L.code la ⟨i.val, by omega⟩) % 2 =
                     hammingWeight (fun i : Fin n1 => U.code ub ⟨i.val, by omega⟩) % 2 := by
        rw [hlw_a, hpar, hlw_b_par]
      have hrw_ne : hammingWeight (fun j : Fin n2 => L.code la ⟨n1 + j.val, by omega⟩) ≠
                    hammingWeight (fun j : Fin n2 => U.code ub ⟨n1 + j.val, by omega⟩) := by
        omega
      have hrw_par : hammingWeight (fun j : Fin n2 => L.code la ⟨n1 + j.val, by omega⟩) % 2 =
                     hammingWeight (fun j : Fin n2 => U.code ub ⟨n1 + j.val, by omega⟩) % 2 := by
        omega
      have hd1 := same_parity_diff_weight_dist_ge_2 hlw_par hlw_ne
      have hd2 := same_parity_diff_weight_dist_ge_2 hrw_par hrw_ne
      exact Nat.add_le_add hd1 hd2
    · simp only [ha, hb, ↓reduceDIte]
      rw [word_split_dist]
      let ua : Fin M2 := ⟨a.val - M1, by omega⟩
      let lb : Fin M1 := ⟨b.val, hb⟩
      have hlw_b := L.left_wt lb
      have hrw_b := L.right_wt lb
      have hlw_a_mem := U.left_wt_mem ua
      have hlw_a_par := U.left_wt_par ua
      have htot_a := U.weight_eq ua
      rw [word_split_weight] at htot_a
      have hlw_ne : hammingWeight (fun i : Fin n1 => U.code ua ⟨i.val, by omega⟩) ≠
                    hammingWeight (fun i : Fin n1 => L.code lb ⟨i.val, by omega⟩) := by
        rw [hlw_b]
        intro heq
        rw [← heq] at hfresh
        exact hfresh hlw_a_mem
      have hlw_par : hammingWeight (fun i : Fin n1 => U.code ua ⟨i.val, by omega⟩) % 2 =
                     hammingWeight (fun i : Fin n1 => L.code lb ⟨i.val, by omega⟩) % 2 := by
        rw [hlw_b, hpar, hlw_a_par]
      have hrw_ne : hammingWeight (fun j : Fin n2 => U.code ua ⟨n1 + j.val, by omega⟩) ≠
                    hammingWeight (fun j : Fin n2 => L.code lb ⟨n1 + j.val, by omega⟩) := by
        omega
      have hrw_par : hammingWeight (fun j : Fin n2 => U.code ua ⟨n1 + j.val, by omega⟩) % 2 =
                     hammingWeight (fun j : Fin n2 => L.code lb ⟨n1 + j.val, by omega⟩) % 2 := by
        omega
      have hd1 := same_parity_diff_weight_dist_ge_2 hlw_par hlw_ne
      have hd2 := same_parity_diff_weight_dist_ge_2 hrw_par hrw_ne
      exact Nat.add_le_add hd1 hd2
    · simp only [ha, hb, ↓reduceDIte]
      exact U.dist_ge_4 ⟨a.val - M1, by omega⟩ ⟨b.val - M1, by omega⟩
        (fun h => hab (Fin.ext (by have := congrArg Fin.val h; simp at this; omega)))

/-- Extract the canonical zero-gap `HasConstantWeightCode (n1 + n2) 4 w M` witness from a `VerifiedUnion`. -/
theorem VerifiedUnion.toHasConstantWeightCode {n1 n2 w par M : Nat} {k1s : List Nat}
    (U : VerifiedUnion n1 n2 w par k1s M) :
    HasConstantWeightCode (n1 + n2) 4 w M :=
  ⟨U.code, U.weight_eq, U.dist_ge_4⟩

theorem hasConstantWeightCode_cast {n n' d w M M' : Nat}
    (hn : n = n') (hM : M = M') (h : HasConstantWeightCode n d w M) :
    HasConstantWeightCode n' d w M' := by
  subst hn; subst hM; exact h

/-! ### 5. Broken-Model Negative Controls (Adversarial Sanity Checks) -/

/-- Broken model 1: two weight-2 words of length 4 at Hamming distance 2 (1100 and 1010)
    assigned the same color 1 MUST be rejected by `checkDist2`. -/
def badTrieDist2 : BitTrie :=
  .node
    .empty
    (.node
      (.node .empty (.node (.leaf 1) .empty))
      (.node (.node (.leaf 1) .empty) .empty))

theorem neg_ctrl_1_dist2_collision_rejected : checkDist2 badTrieDist2 = false := rfl

/-- Broken model 2: a weight-3 word (1110) placed inside a claimed (n=4, k=2) BitTrie
    MUST be rejected by `checkWeight 4 2`. -/
def badTrieWeight : BitTrie :=
  .node
    .empty
    (.node .empty (.node .empty (.node (.leaf 1) .empty)))

theorem neg_ctrl_2_wrong_weight_rejected : checkWeight 4 2 badTrieWeight = false := rfl

/-- Broken model 3: a valid (n=4, k=2, d=4) BitTrie of size 2 ({1100, 0011}) has count 2 != 3. -/
def goodTrie42 : BitTrie :=
  .node
    (.node (.node .empty (.node .empty (.leaf 1))) .empty)
    (.node .empty (.node (.node (.leaf 1) .empty) .empty))

theorem neg_ctrl_3_overstated_count_rejected :
    checkWeight 4 2 goodTrie42 = true ∧
    checkDist2 goodTrie42 = true ∧
    countColor 1 goodTrie42 ≠ 3 := by
  refine ⟨rfl, rfl, ?_⟩
  decide

/-- Broken model 4 (end-to-end semantic impossibility): `HasConstantWeightCode 4 4 2 3` is False! -/
theorem neg_ctrl_4_impossible_A442_ge_3 : ¬ HasConstantWeightCode 4 4 2 3 := by
  rintro ⟨f, hwt, hdist⟩
  have hcomp : ∀ (u v : Word 4), hammingDist u v ≥ 4 → ∀ i : Fin 4, u i = !v i := by
    intro u v hd i
    have hle : ∀ (m : Nat) (p : Fin m → Bool), (List.finRange m).countP p ≤ m := by
      intro m p
      induction m with
      | zero => exact Nat.le_refl 0
      | succ m ih =>
        rw [finRange_countP_succ]
        have := ih (fun j => p j.succ)
        cases p 0 <;> simp <;> omega
    have hall : ∀ (m : Nat) (p : Fin m → Bool), (List.finRange m).countP p ≥ m → ∀ j : Fin m, p j = true := by
      intro m
      induction m with
      | zero => intro _ _ j; exact Fin.elim0 j
      | succ m ih =>
        intro p hge j
        rw [finRange_countP_succ] at hge
        have htail_le := hle m (fun x => p x.succ)
        have hp0 : p 0 = true := by
          cases hb : p 0
          · rw [hb] at hge; simp at hge; omega
          · rfl
        have htail_ge : (List.finRange m).countP (fun x => p x.succ) ≥ m := by
          rw [hp0] at hge; simp at hge; omega
        match j with
        | ⟨0, _⟩ => exact hp0
        | ⟨k + 1, hk⟩ => exact ih (fun x => p x.succ) htail_ge ⟨k, Nat.lt_of_succ_lt_succ hk⟩
    have hi := hall 4 (fun j => u j != v j) hd i
    cases hu : u i <;> cases hv : v i <;> simp [hu, hv] at hi ⊢
  have h01 := hcomp (f 0) (f 1) (hdist 0 1 (by decide))
  have h02 := hcomp (f 0) (f 2) (hdist 0 2 (by decide))
  have h12_eq : f 1 = f 2 := by
    funext i
    have a := h01 i
    have b := h02 i
    cases h1 : f 1 i <;> cases h2 : f 2 i
    · rfl
    · rw [h1] at a; rw [h2] at b; rw [a] at b; cases b
    · rw [h1] at a; rw [h2] at b; rw [a] at b; cases b
    · rfl
  have h12_d := hdist 1 2 (by decide)
  rw [h12_eq, hammingDist_self] at h12_d
  omega

/-! ### 6. Compact BitTrie Constructors for Component Modules -/

namespace TrieDSL
abbrev E : BitTrie := BitTrie.empty
abbrev N : BitTrie → BitTrie → BitTrie := BitTrie.node
abbrev C1  : BitTrie := BitTrie.leaf 1
abbrev C2  : BitTrie := BitTrie.leaf 2
abbrev C3  : BitTrie := BitTrie.leaf 3
abbrev C4  : BitTrie := BitTrie.leaf 4
abbrev C5  : BitTrie := BitTrie.leaf 5
abbrev C6  : BitTrie := BitTrie.leaf 6
abbrev C7  : BitTrie := BitTrie.leaf 7
abbrev C8  : BitTrie := BitTrie.leaf 8
abbrev C9  : BitTrie := BitTrie.leaf 9
abbrev C10 : BitTrie := BitTrie.leaf 10
abbrev C11 : BitTrie := BitTrie.leaf 11
abbrev C12 : BitTrie := BitTrie.leaf 12
abbrev C13 : BitTrie := BitTrie.leaf 13
abbrev C14 : BitTrie := BitTrie.leaf 14
abbrev C15 : BitTrie := BitTrie.leaf 15
end TrieDSL

end AndwRecords
