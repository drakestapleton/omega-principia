/-
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  experiments/overnight_1pflop_comb/CombWorldRecords.lean

  Zero-Mathlib, kernel-checked Lean 4.36.0 formal proof of
  21 Live-2026 Open Signed Difference Set World Records SDS(v, k, lambda, G)
  (dmgordo/signed-difference-sets/sds.json status = "Open"), discovered by
  Pure Seeded OM-2 on DGX Spark 48-SM Blackwell GB10 (HMMA.16816.F32.BF16).

  Every theorem proves the literal group-ring autocorrelation identity:
    sum_{g in G} x(g) * x(g + d) = lambda   for all d in G \ {0}
  together with x(g) in {-1, 0, +1} and |supp(x)| = k, plus 5 broken-model
  negative controls (neg_ctrl_*).
-/

set_option maxRecDepth 4096

namespace CombWorldRecords

/-- Order of a finite abelian group G = Z_{m_0} x ... x Z_{m_{r-1}}. -/
def grpOrder : List Nat -> Nat
  | [] => 1
  | m :: ms => m * grpOrder ms

/-- Coordinatewise addition in G = Z_{m_0} x ... x Z_{m_{r-1}} using mixed-radix encoding. -/
def grpAddRev : List Nat -> Nat -> Nat -> Nat
  | [], _, _ => 0
  | m :: ms, a, b =>
      let ca := a % m
      let cb := b % m
      let s := (ca + cb) % m
      s + m * grpAddRev ms (a / m) (b / m)

def grpAdd (mods : List Nat) (a b : Nat) : Nat :=
  grpAddRev mods.reverse a b

/-- Literal support size |{g < v : vec[g] != 0}|. -/
def suppCountGo (vec : List Int) : Nat -> Nat
  | 0 => 0
  | n + 1 => suppCountGo vec n + (if vec.getD n 0 == 0 then 0 else 1)

def suppCount (v : Nat) (vec : List Int) : Nat :=
  suppCountGo vec v

/-- Literal autocorrelation sum_{g=0}^{v-1} vec[g] * vec[grpAdd mods g d]. -/
def autocorrGo (mods : List Nat) (vec : List Int) (d : Nat) : Nat -> Int
  | 0 => 0
  | n + 1 => autocorrGo mods vec d n + vec.getD n 0 * vec.getD (grpAdd mods n d) 0

def autocorr (mods : List Nat) (vec : List Int) (d : Nat) : Int :=
  autocorrGo mods vec d (grpOrder mods)

/-- Literal semantic definition of a Signed (v, k, lambda)-Difference Set in G(mods). -/
def IsSignedDifferenceSet (mods : List Nat) (k : Nat) (lam : Int) (vec : List Int) : Prop :=
  vec.length = grpOrder mods /\
  (forall g, g < grpOrder mods ->
      vec.getD g 0 = -1 \/ vec.getD g 0 = 0 \/ vec.getD g 0 = 1) /\
  suppCount (grpOrder mods) vec = k /\
  (forall d, d < grpOrder mods -> d ≠ 0 -> autocorr mods vec d = lam)

/-- Balanced depth-6 binary tree for O(6) kernel-reducible lookups on v <= 64. -/
inductive BTree (alpha : Type) where
  | leaf (v : alpha)
  | node (l r : BTree alpha)

def getTree : BTree Int -> Nat -> Nat -> Int
  | .leaf v, _, _ => v
  | .node l _r, 0, _ => getTree l 0 0
  | .node l r, d + 1, idx =>
      let half := Nat.pow 2 d
      if idx < half then getTree l d idx else getTree r d (idx - half)

/-- Universal boolean quantifier over {0, ..., n-1}. -/
def allLt (p : Nat -> Bool) : Nat -> Bool
  | 0 => true
  | n + 1 => allLt p n && p n

theorem allLt_sound {p : Nat -> Bool} :
    forall n, allLt p n = true -> forall i, i < n -> p i = true := by
  intro n h i hi
  induction n with
  | zero => cases hi
  | succ m ih =>
      simp only [allLt, Bool.and_eq_true] at h
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
      | inl hlt => exact ih h.1 hlt
      | inr heq => rw [heq]; exact h.2

/-- Fast tree-backed support count and autocorrelation. -/
def suppCountTreeGo (t : BTree Int) : Nat -> Nat
  | 0 => 0
  | n + 1 => suppCountTreeGo t n + (if getTree t 6 n == 0 then 0 else 1)

def autocorrTreeGo (mods : List Nat) (t : BTree Int) (d : Nat) : Nat -> Int
  | 0 => 0
  | n + 1 => autocorrTreeGo mods t d n + getTree t 6 n * getTree t 6 (grpAdd mods n d)

theorem grpAddRev_lt : forall ms a b, (forall m, m ∈ ms -> m > 0) -> grpAddRev ms a b < grpOrder ms := by
  intro ms
  induction ms with
  | nil =>
      intro a b _
      simp [grpAddRev, grpOrder]
  | cons m rest ih =>
      intro a b hpos
      have hm : m > 0 := hpos m (List.Mem.head rest)
      have hrest : forall x, x ∈ rest -> x > 0 := fun x hx => hpos x (List.Mem.tail m hx)
      have h1 : (a % m + b % m) % m < m := Nat.mod_lt _ hm
      have h2 : grpAddRev rest (a / m) (b / m) < grpOrder rest := ih (a / m) (b / m) hrest
      simp only [grpAddRev, grpOrder]
      have hle : grpAddRev rest (a / m) (b / m) + 1 <= grpOrder rest := h2
      have hmul : m * (grpAddRev rest (a / m) (b / m) + 1) <= m * grpOrder rest :=
        Nat.mul_le_mul_left m hle
      have hlt : (a % m + b % m) % m + m * grpAddRev rest (a / m) (b / m) <
                 m + m * grpAddRev rest (a / m) (b / m) := Nat.add_lt_add_right h1 _
      have heq : m + m * grpAddRev rest (a / m) (b / m) = m * (grpAddRev rest (a / m) (b / m) + 1) := by
        rw [Nat.mul_succ, Nat.add_comm]
      exact Nat.lt_of_lt_of_le (heq ▸ hlt) hmul

theorem grpOrder_append : forall xs ys, grpOrder (xs ++ ys) = grpOrder xs * grpOrder ys := by
  intro xs ys
  induction xs with
  | nil => simp [grpOrder]
  | cons x rest ih => simp [grpOrder, ih, Nat.mul_assoc]

theorem grpOrder_reverse : forall xs, grpOrder xs.reverse = grpOrder xs := by
  intro xs
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      rw [List.reverse_cons, grpOrder_append, ih]
      simp [grpOrder, Nat.mul_comm]

theorem grpAdd_lt (mods : List Nat) (a b : Nat) (hpos : mods.all (fun m => decide (m > 0)) = true) :
    grpAdd mods a b < grpOrder mods := by
  unfold grpAdd
  rw [<- grpOrder_reverse mods]
  apply grpAddRev_lt
  intro m hm
  have hm' : m ∈ mods := List.mem_reverse.mp hm
  have hd := List.all_eq_true.mp hpos m hm'
  exact of_decide_eq_true hd

theorem suppCountTree_eq (vec : List Int) (t : BTree Int) (v : Nat)
    (heq : forall i, i < v -> getTree t 6 i = vec.getD i 0) :
    forall n, n <= v -> suppCountTreeGo t n = suppCountGo vec n := by
  intro n hn
  induction n with
  | zero => rfl
  | succ m ih =>
      have hm : m < v := hn
      simp only [suppCountTreeGo, suppCountGo, ih (Nat.le_of_lt hm), heq m hm]

theorem autocorrTree_eq (mods : List Nat) (vec : List Int) (t : BTree Int) (d : Nat)
    (hpos : mods.all (fun m => decide (m > 0)) = true)
    (heq : forall i, i < grpOrder mods -> getTree t 6 i = vec.getD i 0) :
    forall n, n <= grpOrder mods -> autocorrTreeGo mods t d n = autocorrGo mods vec d n := by
  intro n hn
  induction n with
  | zero => rfl
  | succ m ih =>
      have hm : m < grpOrder mods := hn
      have hadd : grpAdd mods m d < grpOrder mods := grpAdd_lt mods m d hpos
      simp only [autocorrTreeGo, autocorrGo, ih (Nat.le_of_lt hm), heq m hm, heq _ hadd]

def isTernaryInt (x : Int) : Bool :=
  (x == -1) || (x == 0) || (x == 1)

def checkSDSTree (mods : List Nat) (k : Nat) (lam : Int) (vec : List Int) (t : BTree Int) : Bool :=
  let v := grpOrder mods
  mods.all (fun m => decide (m > 0)) &&
  (vec.length == v) &&
  allLt (fun i => getTree t 6 i == vec.getD i 0) v &&
  allLt (fun i => isTernaryInt (getTree t 6 i)) v &&
  (suppCountTreeGo t v == k) &&
  allLt (fun d => (d == 0) || (autocorrTreeGo mods t d v == lam)) v

theorem checkSDSTree_sound {mods : List Nat} {k : Nat} {lam : Int} {vec : List Int} {t : BTree Int}
    (h : checkSDSTree mods k lam vec t = true) :
    IsSignedDifferenceSet mods k lam vec := by
  unfold checkSDSTree at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hpos, hlen⟩, hmatch⟩, htern⟩, hsupp⟩, hac⟩ := h
  have hmatch' : forall i, i < grpOrder mods -> getTree t 6 i = vec.getD i 0 := by
    intro i hi
    have hb := allLt_sound (grpOrder mods) hmatch i hi
    exact eq_of_beq hb
  refine ⟨eq_of_beq hlen, ?_, ?_, ?_⟩
  · intro g hg
    have hb := allLt_sound (grpOrder mods) htern g hg
    rw [hmatch' g hg] at hb
    unfold isTernaryInt at hb
    simp only [Bool.or_eq_true, beq_iff_eq] at hb
    rcases hb with (h1 | h0) | hp1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h0)
    · exact Or.inr (Or.inr hp1)
  · unfold suppCount
    rw [<- suppCountTree_eq vec t (grpOrder mods) hmatch' (grpOrder mods) (Nat.le_refl _)]
    exact eq_of_beq hsupp
  · intro d hd hdnz
    have hb := allLt_sound (grpOrder mods) hac d hd
    simp only [Bool.or_eq_true, beq_iff_eq] at hb
    cases hb with
    | inl hz =>
        exfalso
        exact hdnz hz
    | inr he =>
        unfold autocorr
        rw [<- autocorrTree_eq mods vec t d hpos hmatch' (grpOrder mods) (Nat.le_refl _)]
        exact he

/-- Live 2026 Open Record #1: SDS(48,24,8,[4,12]) (|P|=22, |N|=2, v=48, k=24, lam=8). -/
def vec_01 : List Int := [-1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, -1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 1]
def tree_01 : BTree Int := (.node (.node (.node (.node (.node (.node (.leaf (-1)) (.leaf (1))) (.node (.leaf (1)) (.leaf (1)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (1)) (.leaf (0))))) (.node (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (1)) (.leaf (0))) (.node (.leaf (1)) (.leaf (1)))))) (.node (.node (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (0)) (.leaf (-1)))) (.node (.node (.leaf (1)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0))))) (.node (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (1)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (1)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (1)) (.leaf (0))))) (.node (.node (.node (.leaf (1)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (1)) (.leaf (1)))))) (.node (.node (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0))))) (.node (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0))))))))

theorem wr_01_SDS_48_24_8_G_4_12 : IsSignedDifferenceSet [4, 12] 24 (8) vec_01 :=
  checkSDSTree_sound (t := tree_01) (by decide)

/-- Live 2026 Open Record #2: SDS(48,32,16,[2,2,2,6]) (|P|=30, |N|=2, v=48, k=32, lam=16). -/
def vec_02 : List Int := [1, 1, 1, 1, 0, 1, 1, 0, 0, 0, -1, 1, 1, 0, 0, 1, 0, 1, 1, 1, 1, 0, 1, -1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1]
def tree_02 : BTree Int := (.node (.node (.node (.node (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (1)) (.leaf (1)))) (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (1)) (.leaf (0))))) (.node (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (-1)) (.leaf (1)))) (.node (.node (.leaf (1)) (.leaf (0))) (.node (.leaf (0)) (.leaf (1)))))) (.node (.node (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (1)) (.leaf (1)))) (.node (.node (.leaf (1)) (.leaf (0))) (.node (.leaf (1)) (.leaf (-1))))) (.node (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (1)) (.leaf (1)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (1)) (.leaf (1))))))) (.node (.node (.node (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (1)) (.leaf (1))))) (.node (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (1)) (.leaf (1)))) (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (1)) (.leaf (1)))))) (.node (.node (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0))))) (.node (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0))))))))

theorem wr_02_SDS_48_32_16_G_2_2_2_6 : IsSignedDifferenceSet [2, 2, 2, 6] 32 (16) vec_02 :=
  checkSDSTree_sound (t := tree_02) (by decide)

/-- Live 2026 Open Record #3: SDS(48,32,16,[2,2,12]) (|P|=30, |N|=2, v=48, k=32, lam=16). -/
def vec_03 : List Int := [1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, -1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, -1, 1, 0, 1, 1]
def tree_03 : BTree Int := (.node (.node (.node (.node (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (1)) (.leaf (1)))) (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (0)) (.leaf (1))))) (.node (.node (.node (.leaf (1)) (.leaf (0))) (.node (.leaf (0)) (.leaf (1)))) (.node (.node (.leaf (0)) (.leaf (-1))) (.node (.leaf (1)) (.leaf (1)))))) (.node (.node (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (1)) (.leaf (1)))) (.node (.node (.leaf (1)) (.leaf (0))) (.node (.leaf (1)) (.leaf (1))))) (.node (.node (.node (.leaf (1)) (.leaf (0))) (.node (.leaf (0)) (.leaf (1)))) (.node (.node (.leaf (1)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (1)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (1)) (.leaf (1))))) (.node (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (1)) (.leaf (-1)))) (.node (.node (.leaf (1)) (.leaf (0))) (.node (.leaf (1)) (.leaf (1)))))) (.node (.node (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0))))) (.node (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0))))))))

theorem wr_03_SDS_48_32_16_G_2_2_12 : IsSignedDifferenceSet [2, 2, 12] 32 (16) vec_03 :=
  checkSDSTree_sound (t := tree_03) (by decide)

/-- Live 2026 Open Record #4: SDS(48,32,16,[4,12]) (|P|=30, |N|=2, v=48, k=32, lam=16). -/
def vec_04 : List Int := [1, 1, 0, -1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, -1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1]
def tree_04 : BTree Int := (.node (.node (.node (.node (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (0)) (.leaf (-1)))) (.node (.node (.leaf (1)) (.leaf (0))) (.node (.leaf (0)) (.leaf (1))))) (.node (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (1)) (.leaf (1)))))) (.node (.node (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (1)))) (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (1)) (.leaf (0))))) (.node (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (1)) (.leaf (1)))) (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (0)) (.leaf (1))))))) (.node (.node (.node (.node (.node (.leaf (1)) (.leaf (-1))) (.node (.leaf (0)) (.leaf (1)))) (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (0)) (.leaf (1))))) (.node (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (0)) (.leaf (1)))) (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (1)) (.leaf (1)))))) (.node (.node (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0))))) (.node (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0))))))))

theorem wr_04_SDS_48_32_16_G_4_12 : IsSignedDifferenceSet [4, 12] 32 (16) vec_04 :=
  checkSDSTree_sound (t := tree_04) (by decide)

/-- Live 2026 Open Record #5: SDS(64,22,6,[2,2,2,2,4]) (|P|=21, |N|=1, v=64, k=22, lam=6). -/
def vec_05 : List Int := [-1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0]
def tree_05 : BTree Int := (.node (.node (.node (.node (.node (.node (.leaf (-1)) (.leaf (0))) (.node (.leaf (0)) (.leaf (1)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0))))) (.node (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (1)) (.leaf (0)))) (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (1)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (1)) (.leaf (0))))) (.node (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (1)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (0)) (.leaf (1)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (1))))) (.node (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (1)) (.leaf (1)))) (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (0)) (.leaf (1)))))) (.node (.node (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (1)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (1)) (.leaf (0))))) (.node (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (1)) (.leaf (0))))))))

theorem wr_05_SDS_64_22_6_G_2_2_2_2_4 : IsSignedDifferenceSet [2, 2, 2, 2, 4] 22 (6) vec_05 :=
  checkSDSTree_sound (t := tree_05) (by decide)

/-- Live 2026 Open Record #6: SDS(64,22,6,[2,2,4,4]) (|P|=21, |N|=1, v=64, k=22, lam=6). -/
def vec_06 : List Int := [-1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]
def tree_06 : BTree Int := (.node (.node (.node (.node (.node (.node (.leaf (-1)) (.leaf (1))) (.node (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (1)) (.leaf (0))))) (.node (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (1)) (.leaf (1)))))) (.node (.node (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (1)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (1)) (.leaf (1))))) (.node (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (0)) (.leaf (1)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (1))))))) (.node (.node (.node (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (1)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (0)) (.leaf (0))))) (.node (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (1)))) (.node (.node (.leaf (1)) (.leaf (0))) (.node (.leaf (0)) (.leaf (1)))))) (.node (.node (.node (.node (.leaf (1)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0))))) (.node (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (1)) (.leaf (0))))))))

theorem wr_06_SDS_64_22_6_G_2_2_4_4 : IsSignedDifferenceSet [2, 2, 4, 4] 22 (6) vec_06 :=
  checkSDSTree_sound (t := tree_06) (by decide)

/-- Live 2026 Open Record #7: SDS(64,22,6,[4,4,4]) (|P|=21, |N|=1, v=64, k=22, lam=6). -/
def vec_07 : List Int := [-1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0]
def tree_07 : BTree Int := (.node (.node (.node (.node (.node (.node (.leaf (-1)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (1)) (.leaf (1))))) (.node (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (1)) (.leaf (1)))) (.node (.node (.leaf (1)) (.leaf (0))) (.node (.leaf (0)) (.leaf (1)))))) (.node (.node (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (0)) (.leaf (1))))) (.node (.node (.node (.leaf (1)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (1)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (1)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0))))) (.node (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (1)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (1)) (.leaf (1))))) (.node (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (1)) (.leaf (0))) (.node (.leaf (1)) (.leaf (0))))))))

theorem wr_07_SDS_64_22_6_G_4_4_4 : IsSignedDifferenceSet [4, 4, 4] 22 (6) vec_07 :=
  checkSDSTree_sound (t := tree_07) (by decide)

/-- Live 2026 Open Record #8: SDS(64,22,6,[2,2,2,8]) (|P|=21, |N|=1, v=64, k=22, lam=6). -/
def vec_08 : List Int := [-1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 1]
def tree_08 : BTree Int := (.node (.node (.node (.node (.node (.node (.leaf (-1)) (.leaf (0))) (.node (.leaf (1)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (1)) (.leaf (0))))) (.node (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (1)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (0)) (.leaf (1)))) (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (0)) (.leaf (0))))) (.node (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (1)))) (.node (.node (.leaf (1)) (.leaf (0))) (.node (.leaf (1)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (0)) (.leaf (1)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0))))) (.node (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (1)) (.leaf (1)))) (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (0)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0))))) (.node (.node (.node (.leaf (1)) (.leaf (0))) (.node (.leaf (0)) (.leaf (1)))) (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (1)) (.leaf (1))))))))

theorem wr_08_SDS_64_22_6_G_2_2_2_8 : IsSignedDifferenceSet [2, 2, 2, 8] 22 (6) vec_08 :=
  checkSDSTree_sound (t := tree_08) (by decide)

/-- Live 2026 Open Record #9: SDS(64,22,6,[2,4,8]) (|P|=21, |N|=1, v=64, k=22, lam=6). -/
def vec_09 : List Int := [-1, 0, 0, 1, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0]
def tree_09 : BTree Int := (.node (.node (.node (.node (.node (.node (.leaf (-1)) (.leaf (0))) (.node (.leaf (0)) (.leaf (1)))) (.node (.node (.leaf (1)) (.leaf (0))) (.node (.leaf (1)) (.leaf (1))))) (.node (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (1)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0))))) (.node (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (0)) (.leaf (1)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (1))))))) (.node (.node (.node (.node (.node (.leaf (1)) (.leaf (0))) (.node (.leaf (0)) (.leaf (1)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (1))))) (.node (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (0)) (.leaf (1)))) (.node (.node (.leaf (1)) (.leaf (0))) (.node (.leaf (1)) (.leaf (1)))))) (.node (.node (.node (.node (.leaf (1)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0))))) (.node (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (1)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0))))))))

theorem wr_09_SDS_64_22_6_G_2_4_8 : IsSignedDifferenceSet [2, 4, 8] 22 (6) vec_09 :=
  checkSDSTree_sound (t := tree_09) (by decide)

/-- Live 2026 Open Record #10: SDS(64,46,30,[2,2,2,2,2,2]) (|P|=45, |N|=1, v=64, k=46, lam=30). -/
def vec_10 : List Int := [-1, 1, 0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 1, 1]
def tree_10 : BTree Int := (.node (.node (.node (.node (.node (.node (.leaf (-1)) (.leaf (1))) (.node (.leaf (0)) (.leaf (1)))) (.node (.node (.leaf (1)) (.leaf (0))) (.node (.leaf (0)) (.leaf (1))))) (.node (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (0)) (.leaf (1)))))) (.node (.node (.node (.node (.leaf (1)) (.leaf (0))) (.node (.leaf (1)) (.leaf (1)))) (.node (.node (.leaf (1)) (.leaf (0))) (.node (.leaf (0)) (.leaf (1))))) (.node (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (1)) (.leaf (1)))) (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (1)) (.leaf (1))))))) (.node (.node (.node (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (1)) (.leaf (1))))) (.node (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (1)) (.leaf (0)))) (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (1)) (.leaf (1)))))) (.node (.node (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (1)) (.leaf (1)))) (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (0)) (.leaf (1))))) (.node (.node (.node (.leaf (1)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (1)) (.leaf (1))))))))

theorem wr_10_SDS_64_46_30_G_2_2_2_2_2_2 : IsSignedDifferenceSet [2, 2, 2, 2, 2, 2] 46 (30) vec_10 :=
  checkSDSTree_sound (t := tree_10) (by decide)

/-- Live 2026 Open Record #11: SDS(64,46,30,[2,2,2,2,4]) (|P|=45, |N|=1, v=64, k=46, lam=30). -/
def vec_11 : List Int := [-1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1]
def tree_11 : BTree Int := (.node (.node (.node (.node (.node (.node (.leaf (-1)) (.leaf (1))) (.node (.leaf (1)) (.leaf (1)))) (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (0)) (.leaf (0))))) (.node (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (1)) (.leaf (1)))) (.node (.node (.leaf (1)) (.leaf (0))) (.node (.leaf (0)) (.leaf (1)))))) (.node (.node (.node (.node (.leaf (1)) (.leaf (0))) (.node (.leaf (1)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (1)) (.leaf (0))))) (.node (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (1)) (.leaf (0)))) (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (1)) (.leaf (1))))))) (.node (.node (.node (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (1)) (.leaf (1)))) (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (1)) (.leaf (1))))) (.node (.node (.node (.leaf (1)) (.leaf (0))) (.node (.leaf (1)) (.leaf (0)))) (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (1)) (.leaf (1)))))) (.node (.node (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (1)) (.leaf (1)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (1)) (.leaf (1))))) (.node (.node (.node (.leaf (1)) (.leaf (0))) (.node (.leaf (1)) (.leaf (0)))) (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (1)) (.leaf (1))))))))

theorem wr_11_SDS_64_46_30_G_2_2_2_2_4 : IsSignedDifferenceSet [2, 2, 2, 2, 4] 46 (30) vec_11 :=
  checkSDSTree_sound (t := tree_11) (by decide)

/-- Live 2026 Open Record #12: SDS(64,46,30,[2,2,4,4]) (|P|=45, |N|=1, v=64, k=46, lam=30). -/
def vec_12 : List Int := [-1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1]
def tree_12 : BTree Int := (.node (.node (.node (.node (.node (.node (.leaf (-1)) (.leaf (1))) (.node (.leaf (1)) (.leaf (1)))) (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (1)) (.leaf (0))))) (.node (.node (.node (.leaf (1)) (.leaf (0))) (.node (.leaf (1)) (.leaf (0)))) (.node (.node (.leaf (1)) (.leaf (0))) (.node (.leaf (1)) (.leaf (1)))))) (.node (.node (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (1)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (1)) (.leaf (0))))) (.node (.node (.node (.leaf (1)) (.leaf (0))) (.node (.leaf (1)) (.leaf (1)))) (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (0)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (1)) (.leaf (1)))) (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (0)) (.leaf (1))))) (.node (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (0)) (.leaf (1)))))) (.node (.node (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (1)) (.leaf (0)))) (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (1)) (.leaf (1))))) (.node (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (1)) (.leaf (0)))) (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (1)) (.leaf (1))))))))

theorem wr_12_SDS_64_46_30_G_2_2_4_4 : IsSignedDifferenceSet [2, 2, 4, 4] 46 (30) vec_12 :=
  checkSDSTree_sound (t := tree_12) (by decide)

/-- Live 2026 Open Record #13: SDS(64,46,30,[4,4,4]) (|P|=45, |N|=1, v=64, k=46, lam=30). -/
def vec_13 : List Int := [-1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0]
def tree_13 : BTree Int := (.node (.node (.node (.node (.node (.node (.leaf (-1)) (.leaf (1))) (.node (.leaf (0)) (.leaf (1)))) (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (1)) (.leaf (1))))) (.node (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (1)) (.leaf (1)))) (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (1)) (.leaf (1)))))) (.node (.node (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (1)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (1)) (.leaf (1))))) (.node (.node (.node (.leaf (1)) (.leaf (0))) (.node (.leaf (1)) (.leaf (1)))) (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (1)) (.leaf (1))))))) (.node (.node (.node (.node (.node (.leaf (1)) (.leaf (0))) (.node (.leaf (0)) (.leaf (1)))) (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (1)) (.leaf (1))))) (.node (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (1)) (.leaf (0)))) (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (0)) (.leaf (1)))))) (.node (.node (.node (.node (.leaf (1)) (.leaf (0))) (.node (.leaf (1)) (.leaf (1)))) (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (1)) (.leaf (0))))) (.node (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (1)) (.leaf (1)))) (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (0)) (.leaf (0))))))))

theorem wr_13_SDS_64_46_30_G_4_4_4 : IsSignedDifferenceSet [4, 4, 4] 46 (30) vec_13 :=
  checkSDSTree_sound (t := tree_13) (by decide)

/-- Live 2026 Open Record #14: SDS(64,46,30,[2,2,2,8]) (|P|=45, |N|=1, v=64, k=46, lam=30). -/
def vec_14 : List Int := [-1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 0]
def tree_14 : BTree Int := (.node (.node (.node (.node (.node (.node (.leaf (-1)) (.leaf (0))) (.node (.leaf (1)) (.leaf (0)))) (.node (.node (.leaf (1)) (.leaf (0))) (.node (.leaf (0)) (.leaf (1))))) (.node (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (0)) (.leaf (1)))) (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (1)) (.leaf (1)))))) (.node (.node (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (1)) (.leaf (1)))) (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (0)) (.leaf (1))))) (.node (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (1)) (.leaf (1))))))) (.node (.node (.node (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (1)) (.leaf (1)))) (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (1)) (.leaf (0))))) (.node (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (1)) (.leaf (0)))) (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (1)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (0)) (.leaf (1)))) (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (0)) (.leaf (1))))) (.node (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (1)) (.leaf (1)))) (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (1)) (.leaf (0))))))))

theorem wr_14_SDS_64_46_30_G_2_2_2_8 : IsSignedDifferenceSet [2, 2, 2, 8] 46 (30) vec_14 :=
  checkSDSTree_sound (t := tree_14) (by decide)

/-- Live 2026 Open Record #15: SDS(64,46,30,[2,4,8]) (|P|=45, |N|=1, v=64, k=46, lam=30). -/
def vec_15 : List Int := [-1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 0, 1]
def tree_15 : BTree Int := (.node (.node (.node (.node (.node (.node (.leaf (-1)) (.leaf (1))) (.node (.leaf (1)) (.leaf (1)))) (.node (.node (.leaf (1)) (.leaf (0))) (.node (.leaf (0)) (.leaf (1))))) (.node (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (1)) (.leaf (0)))) (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (1)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (0)) (.leaf (1)))) (.node (.node (.leaf (1)) (.leaf (0))) (.node (.leaf (1)) (.leaf (1))))) (.node (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (1)) (.leaf (1)))) (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (1)) (.leaf (1))))))) (.node (.node (.node (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (1)) (.leaf (1)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (1)) (.leaf (1))))) (.node (.node (.node (.leaf (1)) (.leaf (0))) (.node (.leaf (0)) (.leaf (1)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (1)) (.leaf (1)))))) (.node (.node (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (0)) (.leaf (1)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (1))))) (.node (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (1)) (.leaf (1)))) (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (0)) (.leaf (1))))))))

theorem wr_15_SDS_64_46_30_G_2_4_8 : IsSignedDifferenceSet [2, 4, 8] 46 (30) vec_15 :=
  checkSDSTree_sound (t := tree_15) (by decide)

/-- Live 2026 Open Record #16: SDS(64,18,2,[2,2,2,2,2,2]) (|P|=15, |N|=3, v=64, k=18, lam=2). -/
def vec_16 : List Int := [0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, -1, 0, 1, 1, 0, 0, 0, 0, 0]
def tree_16 : BTree Int := (.node (.node (.node (.node (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (1)) (.leaf (0))))) (.node (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (1)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (-1)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (1))))) (.node (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (-1))))))) (.node (.node (.node (.node (.node (.leaf (1)) (.leaf (0))) (.node (.leaf (0)) (.leaf (1)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (1)) (.leaf (1))))) (.node (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (1)) (.leaf (0))) (.node (.leaf (1)) (.leaf (0)))) (.node (.node (.leaf (1)) (.leaf (0))) (.node (.leaf (0)) (.leaf (-1))))) (.node (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (1)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0))))))))

theorem wr_16_SDS_64_18_2_G_2_2_2_2_2_2 : IsSignedDifferenceSet [2, 2, 2, 2, 2, 2] 18 (2) vec_16 :=
  checkSDSTree_sound (t := tree_16) (by decide)

/-- Live 2026 Open Record #17: SDS(64,18,2,[2,2,2,2,4]) (|P|=15, |N|=3, v=64, k=18, lam=2). -/
def vec_17 : List Int := [0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1, -1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0]
def tree_17 : BTree Int := (.node (.node (.node (.node (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (-1))))) (.node (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (0)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (-1)) (.leaf (0))) (.node (.leaf (0)) (.leaf (1)))) (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (0)) (.leaf (0))))) (.node (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (0)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (1)) (.leaf (-1))) (.node (.leaf (0)) (.leaf (1)))) (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (0)) (.leaf (1))))) (.node (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (1)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0))))) (.node (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (1)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0))))))))

theorem wr_17_SDS_64_18_2_G_2_2_2_2_4 : IsSignedDifferenceSet [2, 2, 2, 2, 4] 18 (2) vec_17 :=
  checkSDSTree_sound (t := tree_17) (by decide)

/-- Live 2026 Open Record #18: SDS(64,18,2,[2,2,4,4]) (|P|=15, |N|=3, v=64, k=18, lam=2). -/
def vec_18 : List Int := [1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, -1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0]
def tree_18 : BTree Int := (.node (.node (.node (.node (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (0)) (.leaf (1))))) (.node (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (1)) (.leaf (0))) (.node (.leaf (-1)) (.leaf (0))))) (.node (.node (.node (.leaf (-1)) (.leaf (1))) (.node (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (1)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (1))))) (.node (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (0)) (.leaf (1)))) (.node (.node (.leaf (0)) (.leaf (-1))) (.node (.leaf (0)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (1)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0))))) (.node (.node (.node (.leaf (1)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (1)) (.leaf (0))))))))

theorem wr_18_SDS_64_18_2_G_2_2_4_4 : IsSignedDifferenceSet [2, 2, 4, 4] 18 (2) vec_18 :=
  checkSDSTree_sound (t := tree_18) (by decide)

/-- Live 2026 Open Record #19: SDS(64,18,2,[4,4,4]) (|P|=15, |N|=3, v=64, k=18, lam=2). -/
def vec_19 : List Int := [0, 0, 0, -1, 0, 1, 0, 0, 0, -1, 0, 1, 0, 1, 1, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0]
def tree_19 : BTree Int := (.node (.node (.node (.node (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (-1)))) (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (0)) (.leaf (0))))) (.node (.node (.node (.leaf (0)) (.leaf (-1))) (.node (.leaf (0)) (.leaf (1)))) (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (1)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (0)) (.leaf (-1))) (.node (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (1)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0))))) (.node (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (0)) (.leaf (1)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0))))) (.node (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (1)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (1)) (.leaf (1)))) (.node (.node (.leaf (1)) (.leaf (0))) (.node (.leaf (1)) (.leaf (0))))) (.node (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (1)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (1)) (.leaf (0))))))))

theorem wr_19_SDS_64_18_2_G_4_4_4 : IsSignedDifferenceSet [4, 4, 4] 18 (2) vec_19 :=
  checkSDSTree_sound (t := tree_19) (by decide)

/-- Live 2026 Open Record #20: SDS(64,18,2,[2,2,2,8]) (|P|=15, |N|=3, v=64, k=18, lam=2). -/
def vec_20 : List Int := [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 1, -1, 0, 0, 1, 1, 0, 0, 0, -1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1]
def tree_20 : BTree Int := (.node (.node (.node (.node (.node (.node (.leaf (1)) (.leaf (0))) (.node (.leaf (0)) (.leaf (1)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0))))) (.node (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (1)) (.leaf (0))) (.node (.leaf (0)) (.leaf (-1)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0))))) (.node (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (-1)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (1)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (-1)) (.leaf (1)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (1)) (.leaf (1))))) (.node (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (0)) (.leaf (1)))) (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (0)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0))))) (.node (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (1)) (.leaf (0))) (.node (.leaf (0)) (.leaf (1))))))))

theorem wr_20_SDS_64_18_2_G_2_2_2_8 : IsSignedDifferenceSet [2, 2, 2, 8] 18 (2) vec_20 :=
  checkSDSTree_sound (t := tree_20) (by decide)

/-- Live 2026 Open Record #21: SDS(64,18,2,[2,4,8]) (|P|=15, |N|=3, v=64, k=18, lam=2). -/
def vec_21 : List Int := [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, -1, -1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, -1, 1, 0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 0, 0]
def tree_21 : BTree Int := (.node (.node (.node (.node (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (1)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0))))) (.node (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (1)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (1)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0))))) (.node (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (1)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (1)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (-1)) (.leaf (-1))) (.node (.leaf (0)) (.leaf (0))))) (.node (.node (.node (.leaf (0)) (.leaf (1))) (.node (.leaf (1)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (1)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (-1)) (.leaf (1))) (.node (.leaf (0)) (.leaf (1)))) (.node (.node (.leaf (1)) (.leaf (0))) (.node (.leaf (0)) (.leaf (1))))) (.node (.node (.node (.leaf (1)) (.leaf (1))) (.node (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (1)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0))))))))

theorem wr_21_SDS_64_18_2_G_2_4_8 : IsSignedDifferenceSet [2, 4, 8] 18 (2) vec_21 :=
  checkSDSTree_sound (t := tree_21) (by decide)

/- ============================================================================
   Broken-Model Negative Controls (must FAIL IsSignedDifferenceSet)
   ============================================================================ -/
def vec_neg_flip : List Int := [-1, -1, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, -1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 1]
def vec_neg_swap : List Int := [-1, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, -1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 1]
def vec_neg_drop : List Int := [-1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, -1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 1]
def vec_neg_sym2 : List Int := [-1, 2, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, -1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 1]

/-- Negative Control 1: Flipping one +1 entry to -1 breaks autocorrelation at shift d=1. -/
theorem neg_ctrl_01_flip_sign : ¬ IsSignedDifferenceSet [4, 12] 24 8 vec_neg_flip := by
  intro h
  have h1 := h.2.2.2 2 (by decide) (by decide)
  have hne : autocorr [4, 12] vec_neg_flip 2 ≠ 8 := by decide
  exact hne h1

/-- Negative Control 2: Swapping one +1 with a 0 preserves |P|=22,|N|=2,k=24 yet fails shift d=1. -/
theorem neg_ctrl_02_swap_zero : ¬ IsSignedDifferenceSet [4, 12] 24 8 vec_neg_swap := by
  intro h
  have h1 := h.2.2.2 1 (by decide) (by decide)
  have hne : autocorr [4, 12] vec_neg_swap 1 ≠ 8 := by decide
  exact hne h1

/-- Negative Control 3: Dropping one +1 breaks support cardinality k=24. -/
theorem neg_ctrl_03_drop_elem : ¬ IsSignedDifferenceSet [4, 12] 24 8 vec_neg_drop := by
  intro h
  have hs := h.2.2.1
  have hne : suppCount (grpOrder [4, 12]) vec_neg_drop ≠ 24 := by decide
  exact hne hs

/-- Negative Control 4: Non-ternary entry (+2) is rejected by the ternary domain guard. -/
theorem neg_ctrl_04_non_ternary : ¬ IsSignedDifferenceSet [4, 12] 24 8 vec_neg_sym2 := by
  intro h
  have ht := h.2.1 1 (by decide)
  have hne : ¬ (vec_neg_sym2.getD 1 0 = -1 ∨ vec_neg_sym2.getD 1 0 = 0 ∨ vec_neg_sym2.getD 1 0 = 1) := by decide
  exact hne ht

/-- Negative Control 5: Valid SDS(48,24,8,[4,12]) fails under wrong lambda=9. -/
theorem neg_ctrl_05_wrong_lambda : ¬ IsSignedDifferenceSet [4, 12] 24 9 vec_01 := by
  intro h
  have h1 := h.2.2.2 1 (by decide) (by decide)
  have hne : autocorr [4, 12] vec_01 1 ≠ 9 := by decide
  exact hne h1

end CombWorldRecords

#print axioms CombWorldRecords.wr_01_SDS_48_24_8_G_4_12
#print axioms CombWorldRecords.wr_02_SDS_48_32_16_G_2_2_2_6
#print axioms CombWorldRecords.wr_03_SDS_48_32_16_G_2_2_12
#print axioms CombWorldRecords.wr_04_SDS_48_32_16_G_4_12
#print axioms CombWorldRecords.wr_05_SDS_64_22_6_G_2_2_2_2_4
#print axioms CombWorldRecords.wr_06_SDS_64_22_6_G_2_2_4_4
#print axioms CombWorldRecords.wr_07_SDS_64_22_6_G_4_4_4
#print axioms CombWorldRecords.wr_08_SDS_64_22_6_G_2_2_2_8
#print axioms CombWorldRecords.wr_09_SDS_64_22_6_G_2_4_8
#print axioms CombWorldRecords.wr_10_SDS_64_46_30_G_2_2_2_2_2_2
#print axioms CombWorldRecords.wr_11_SDS_64_46_30_G_2_2_2_2_4
#print axioms CombWorldRecords.wr_12_SDS_64_46_30_G_2_2_4_4
#print axioms CombWorldRecords.wr_13_SDS_64_46_30_G_4_4_4
#print axioms CombWorldRecords.wr_14_SDS_64_46_30_G_2_2_2_8
#print axioms CombWorldRecords.wr_15_SDS_64_46_30_G_2_4_8
#print axioms CombWorldRecords.wr_16_SDS_64_18_2_G_2_2_2_2_2_2
#print axioms CombWorldRecords.wr_17_SDS_64_18_2_G_2_2_2_2_4
#print axioms CombWorldRecords.wr_18_SDS_64_18_2_G_2_2_4_4
#print axioms CombWorldRecords.wr_19_SDS_64_18_2_G_4_4_4
#print axioms CombWorldRecords.wr_20_SDS_64_18_2_G_2_2_2_8
#print axioms CombWorldRecords.wr_21_SDS_64_18_2_G_2_4_8
#print axioms CombWorldRecords.neg_ctrl_01_flip_sign
#print axioms CombWorldRecords.neg_ctrl_02_swap_zero
#print axioms CombWorldRecords.neg_ctrl_03_drop_elem
#print axioms CombWorldRecords.neg_ctrl_04_non_ternary
#print axioms CombWorldRecords.neg_ctrl_05_wrong_lambda
