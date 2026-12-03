/-
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
experiments/math_8h_comb/lean/CoveringArrayDerivedFiberW26.lean
Wave 26 — General Zero-Mathlib Structural Theorems for Strength-3 Covering Arrays:
Constructive Derived-Array Fiber Recursion (CAN(3,k,v) >= v * CAN(2,k-1,v)),
Exact Fiber Partition Sum, Pigeonhole Minimum-Fiber Theorem, and the
Universal Cubic Packing Lower Bound (N >= v^3 for every CA(N; 3, k, v) with k >= 3).
Zero Mathlib, 0 sorry, 0 native_decide, standard core axioms only.
-/

namespace CoveringArrayDerivedFiberW26

def IsCoveringArray1V (N k v : Nat) (rows : List (List Nat)) : Prop :=
  rows.length = N ∧
  (∀ r, r < N → (rows.getD r []).length = k ∧
    ∀ c, c < k → (rows.getD r []).getD c v < v) ∧
  (∀ c0, c0 < k → ∀ p0, p0 < v →
    ∃ r, r < N ∧ (rows.getD r []).getD c0 v = p0)

def IsCoveringArray2V (N k v : Nat) (rows : List (List Nat)) : Prop :=
  rows.length = N ∧
  (∀ r, r < N → (rows.getD r []).length = k ∧
    ∀ c, c < k → (rows.getD r []).getD c v < v) ∧
  (∀ c0 c1, c0 < c1 → c1 < k → ∀ p0 p1, p0 < v → p1 < v →
    ∃ r, r < N ∧
      (rows.getD r []).getD c0 v = p0 ∧
      (rows.getD r []).getD c1 v = p1)

def IsCoveringArray3V (N k v : Nat) (rows : List (List Nat)) : Prop :=
  rows.length = N ∧
  (∀ r, r < N → (rows.getD r []).length = k ∧
    ∀ c, c < k → (rows.getD r []).getD c v < v) ∧
  (∀ c0 c1 c2, c0 < c1 → c1 < c2 → c2 < k →
    ∀ p0 p1 p2, p0 < v → p1 < v → p2 < v →
    ∃ r, r < N ∧
      (rows.getD r []).getD c0 v = p0 ∧
      (rows.getD r []).getD c1 v = p1 ∧
      (rows.getD r []).getD c2 v = p2)

/-- The column-0 fiber of symbol `a` with column 0 stripped (`List.tail`). -/
def col0Fiber (v a : Nat) (rows : List (List Nat)) : List (List Nat) :=
  (rows.filter (fun row => row.getD 0 v == a)).map List.tail

/-- Helper: every element of `rows` at index `r < rows.length` is a member of `rows`. -/
private theorem getD_mem_of_lt {α : Type} (l : List α) (d : α) (r : Nat) (hr : r < l.length) :
    l.getD r d ∈ l := by
  induction l generalizing r with
  | nil => cases hr
  | cons h t ih =>
    cases r with
    | zero => simp [List.getD]
    | succ j =>
      simp only [List.getD_cons_succ]
      exact List.mem_cons_of_mem h (ih j (Nat.lt_of_succ_lt_succ hr))

/-- Helper: every member of `l` occurs at some index `r < l.length`. -/
private theorem exists_getD_of_mem {α : Type} (l : List α) (d x : α) (hx : x ∈ l) :
    ∃ r, r < l.length ∧ l.getD r d = x := by
  induction l with
  | nil => cases hx
  | cons h t ih =>
    cases hx with
    | head => exact ⟨0, Nat.zero_lt_succ _, by simp [List.getD]⟩
    | tail _ hmem =>
      obtain ⟨j, hj, hget⟩ := ih hmem
      refine ⟨j + 1, Nat.succ_lt_succ hj, ?_⟩
      rw [List.getD_cons_succ]
      exact hget

/-- Helper: `row.tail.getD c v = row.getD (c + 1) v` whenever `row` is non-empty. -/
private theorem getD_tail_eq (row : List Nat) (c v : Nat) (h : 0 < row.length) :
    row.tail.getD c v = row.getD (c + 1) v := by
  cases row with
  | nil => cases h
  | cons hd tl => rfl

/--
**Theorem 1 (Constructive Derived-Array Fiber Recursion, `t = 3 -> t = 2`)**:
For every `N, k, v` with `k >= 1`, every `CA(N; 3, k, v)`, and every symbol `a < v`,
the column-0 fiber `col0Fiber v a rows` is a valid strength-2 covering array
`CA(N_a; 2, k - 1, v)` where `N_a = (col0Fiber v a rows).length`.
-/
theorem ca3_fiber_is_ca2
    (N k v a : Nat) (rows : List (List Nat))
    (hk : 1 ≤ k) (ha : a < v)
    (hca : IsCoveringArray3V N k v rows) :
    IsCoveringArray2V (col0Fiber v a rows).length (k - 1) v (col0Fiber v a rows) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro r hr
    have hmem : (col0Fiber v a rows).getD r [] ∈ col0Fiber v a rows :=
      getD_mem_of_lt (col0Fiber v a rows) [] r hr
    simp only [col0Fiber, List.mem_map, List.mem_filter, beq_iff_eq] at hmem
    obtain ⟨orig, ⟨horig_mem, _⟩, htail⟩ := hmem
    obtain ⟨idx, hidx, hget⟩ := exists_getD_of_mem rows [] orig horig_mem
    have hidxN : idx < N := by rw [← hca.1]; exact hidx
    have hrow := hca.2.1 idx hidxN
    rw [hget] at hrow
    have htail' : (col0Fiber v a rows).getD r [] = orig.tail := htail.symm
    rw [htail']
    refine ⟨?_, ?_⟩
    · simp only [List.length_tail, hrow.1]
    · intro c hc
      have hpos : 0 < orig.length := by omega
      rw [getD_tail_eq orig c v hpos]
      exact hrow.2 (c + 1) (by omega)
  · intro c0 c1 hc01 hc1k p0 p1 hp0 hp1
    have hc0' : 0 < c0 + 1 := Nat.zero_lt_succ c0
    have hc1' : c0 + 1 < c1 + 1 := Nat.succ_lt_succ hc01
    have hc2' : c1 + 1 < k := by omega
    obtain ⟨r, hr, h0, h1, h2⟩ := hca.2.2 0 (c0 + 1) (c1 + 1) hc0' hc1' hc2' a p0 p1 ha hp0 hp1
    have hr_len : r < rows.length := by rw [hca.1]; exact hr
    let row := rows.getD r []
    have hrow_mem : row ∈ rows := getD_mem_of_lt rows [] r hr_len
    have hrow_len : row.length = k := (hca.2.1 r hr).1
    have hfilt : row ∈ rows.filter (fun x => x.getD 0 v == a) := by
      simp only [List.mem_filter, beq_iff_eq]
      exact ⟨hrow_mem, h0⟩
    have hmap : row.tail ∈ col0Fiber v a rows := by
      simp only [col0Fiber, List.mem_map]
      exact ⟨row, hfilt, rfl⟩
    obtain ⟨j, hj, hgetj⟩ := exists_getD_of_mem (col0Fiber v a rows) [] row.tail hmap
    refine ⟨j, hj, ?_, ?_⟩
    · rw [hgetj, getD_tail_eq row c0 v (by omega)]; exact h1
    · rw [hgetj, getD_tail_eq row c1 v (by omega)]; exact h2

/--
**Theorem 2 (Constructive Derived-Array Fiber Recursion, `t = 2 -> t = 1`)**:
For every `N, k, v` with `k >= 1`, every `CA(N; 2, k, v)`, and every symbol `a < v`,
the column-0 fiber `col0Fiber v a rows` is a valid strength-1 covering array
`CA(N_a; 1, k - 1, v)`.
-/
theorem ca2_fiber_is_ca1
    (N k v a : Nat) (rows : List (List Nat))
    (hk : 1 ≤ k) (ha : a < v)
    (hca : IsCoveringArray2V N k v rows) :
    IsCoveringArray1V (col0Fiber v a rows).length (k - 1) v (col0Fiber v a rows) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro r hr
    have hmem : (col0Fiber v a rows).getD r [] ∈ col0Fiber v a rows :=
      getD_mem_of_lt (col0Fiber v a rows) [] r hr
    simp only [col0Fiber, List.mem_map, List.mem_filter, beq_iff_eq] at hmem
    obtain ⟨orig, ⟨horig_mem, _⟩, htail⟩ := hmem
    obtain ⟨idx, hidx, hget⟩ := exists_getD_of_mem rows [] orig horig_mem
    have hidxN : idx < N := by rw [← hca.1]; exact hidx
    have hrow := hca.2.1 idx hidxN
    rw [hget] at hrow
    have htail' : (col0Fiber v a rows).getD r [] = orig.tail := htail.symm
    rw [htail']
    refine ⟨?_, ?_⟩
    · simp only [List.length_tail, hrow.1]
    · intro c hc
      rw [getD_tail_eq orig c v (by omega)]
      exact hrow.2 (c + 1) (by omega)
  · intro c0 hc0k p0 hp0
    obtain ⟨r, hr, h0, h1⟩ := hca.2.2 0 (c0 + 1) (Nat.zero_lt_succ c0) (by omega) a p0 ha hp0
    have hr_len : r < rows.length := by rw [hca.1]; exact hr
    let row := rows.getD r []
    have hrow_mem : row ∈ rows := getD_mem_of_lt rows [] r hr_len
    have hrow_len : row.length = k := (hca.2.1 r hr).1
    have hfilt : row ∈ rows.filter (fun x => x.getD 0 v == a) := by
      simp only [List.mem_filter, beq_iff_eq]
      exact ⟨hrow_mem, h0⟩
    have hmap : row.tail ∈ col0Fiber v a rows := by
      simp only [col0Fiber, List.mem_map]
      exact ⟨row, hfilt, rfl⟩
    obtain ⟨j, hj, hgetj⟩ := exists_getD_of_mem (col0Fiber v a rows) [] row.tail hmap
    refine ⟨j, hj, ?_⟩
    rw [hgetj, getD_tail_eq row c0 v (by omega)]
    exact h1

/-- Sum of fiber lengths over `a = 0, 1, ..., m - 1`. -/
def fiberLenSum (v : Nat) (rows : List (List Nat)) : Nat → Nat
  | 0 => 0
  | m + 1 => fiberLenSum v rows m + (col0Fiber v m rows).length

private theorem filter_len_cons (p : List Nat → Bool) (h : List Nat) (t : List (List Nat)) :
    ((h :: t).filter p).length = (if p h then 1 else 0) + (t.filter p).length := by
  cases hp : p h <;> simp [List.filter, hp, Nat.add_comm]

private theorem fiberLenSum_cons (v m : Nat) (h : List Nat) (t : List (List Nat)) :
    fiberLenSum v (h :: t) m =
      (if h.getD 0 v < m then 1 else 0) + fiberLenSum v t m := by
  induction m with
  | zero => simp [fiberLenSum]
  | succ j ih =>
    change fiberLenSum v (h :: t) j + (((h :: t).filter (fun row => row.getD 0 v == j)).map List.tail).length = _
    rw [ih, List.length_map, filter_len_cons]
    change (if h.getD 0 v < j then 1 else 0) + fiberLenSum v t j +
        ((if (h.getD 0 v == j) then 1 else 0) + (t.filter (fun row => row.getD 0 v == j)).length) =
      (if h.getD 0 v < j + 1 then 1 else 0) +
        (fiberLenSum v t j + ((t.filter (fun row => row.getD 0 v == j)).map List.tail).length)
    rw [List.length_map]
    generalize hx : h.getD 0 v = x
    by_cases hlt : x < j
    · have hne : (x == j) = false := by simp only [beq_eq_false_iff_ne]; omega
      have hlt2 : x < j + 1 := by omega
      simp [hlt, hne, hlt2]; omega
    · by_cases heq : x = j
      · have hbe : (x == j) = true := by simp [heq]
        have hlt2 : x < j + 1 := by omega
        simp [hlt, hbe, hlt2]; omega
      · have hne : (x == j) = false := by simp only [beq_eq_false_iff_ne]; omega
        have hlt2 : ¬ (x < j + 1) := by omega
        simp [hlt, hne, hlt2]

/--
**Theorem 3 (Exact Fiber Partition Sum)**:
If every row has column-0 entry `< v`, then the sum of all `v` column-0 fiber sizes
equals `rows.length`.
-/
theorem fiberLenSum_eq_length (v : Nat) (rows : List (List Nat))
    (hdom : ∀ r, r < rows.length → (rows.getD r []).getD 0 v < v) :
    fiberLenSum v rows v = rows.length := by
  induction rows with
  | nil =>
    have h0 : ∀ m, fiberLenSum v [] m = 0 := by
      intro m; induction m with
      | zero => rfl
      | succ j ih => simp [fiberLenSum, col0Fiber, ih]
    exact h0 v
  | cons h t ih =>
    rw [fiberLenSum_cons]
    have hh : h.getD 0 v < v := by
      have := hdom 0 (Nat.zero_lt_succ _)
      simpa [List.getD] using this
    have ht : ∀ r, r < t.length → (t.getD r []).getD 0 v < v := by
      intro r hr
      have := hdom (r + 1) (Nat.succ_lt_succ hr)
      simpa [List.getD_cons_succ] using this
    split
    · rw [ih ht]; simp only [List.length_cons]; omega
    · contradiction

/-- Helper: if a sum of `m` terms is `>= m * B`, some term is `>= B`, and conversely
if every term is `>= B`, the sum is `>= m * B`. -/
private theorem fiberLenSum_ge_mul (v B : Nat) (rows : List (List Nat)) (m : Nat)
    (hall : ∀ a, a < m → B ≤ (col0Fiber v a rows).length) :
    m * B ≤ fiberLenSum v rows m := by
  induction m with
  | zero => simp [fiberLenSum]
  | succ j ih =>
    simp only [fiberLenSum]
    have h1 := ih (fun a ha => hall a (Nat.lt_succ_of_lt ha))
    have h2 := hall j (Nat.lt_succ_self j)
    have hmul : (j + 1) * B = j * B + B := Nat.succ_mul j B
    omega

/-- Helper: pigeonhole — if `fiberLenSum v rows m <= S` and `m > 0`, there exists `a < m`
with `m * (col0Fiber v a rows).length <= S`. -/
private theorem exists_min_fiber (v : Nat) (rows : List (List Nat)) (m : Nat) (hm : 0 < m) :
    ∃ a, a < m ∧ m * (col0Fiber v a rows).length ≤ fiberLenSum v rows m := by
  induction m with
  | zero => cases hm
  | succ j ih =>
    cases j with
    | zero =>
      refine ⟨0, Nat.zero_lt_succ 0, ?_⟩
      simp [fiberLenSum]
    | succ j' =>
      obtain ⟨a0, ha0, hle0⟩ := ih (Nat.zero_lt_succ j')
      by_cases hcmp : (col0Fiber v a0 rows).length ≤ (col0Fiber v (j' + 1) rows).length
      · refine ⟨a0, Nat.lt_succ_of_lt ha0, ?_⟩
        change (j' + 1 + 1) * (col0Fiber v a0 rows).length ≤
          fiberLenSum v rows (j' + 1) + (col0Fiber v (j' + 1) rows).length
        rw [Nat.succ_mul]
        omega
      · refine ⟨j' + 1, Nat.lt_succ_self (j' + 1), ?_⟩
        change (j' + 1 + 1) * (col0Fiber v (j' + 1) rows).length ≤
          fiberLenSum v rows (j' + 1) + (col0Fiber v (j' + 1) rows).length
        have hlt : (col0Fiber v (j' + 1) rows).length < (col0Fiber v a0 rows).length :=
          Nat.lt_of_not_ge hcmp
        have hmul1 : (j' + 1) * (col0Fiber v (j' + 1) rows).length ≤
            (j' + 1) * (col0Fiber v a0 rows).length :=
          Nat.mul_le_mul_left (j' + 1) (Nat.le_of_lt hlt)
        rw [Nat.succ_mul]
        omega

/--
**Theorem 4 (Pigeonhole Minimum-Fiber Recursion Theorem)**:
For every `CA(N; 3, k, v)` with `k >= 1` and `v >= 1`, there exists a symbol `a < v`
whose derived column-0 fiber is a `CA(N_a; 2, k - 1, v)` satisfying `v * N_a <= N`.
-/
theorem ca3_pigeonhole_min_fiber
    (N k v : Nat) (rows : List (List Nat))
    (hk : 1 ≤ k) (hv : 1 ≤ v)
    (hca : IsCoveringArray3V N k v rows) :
    ∃ a, a < v ∧
      v * (col0Fiber v a rows).length ≤ N ∧
      IsCoveringArray2V (col0Fiber v a rows).length (k - 1) v (col0Fiber v a rows) := by
  have hdom : ∀ r, r < rows.length → (rows.getD r []).getD 0 v < v := by
    intro r hr
    have hrN : r < N := by rw [← hca.1]; exact hr
    exact (hca.2.1 r hrN).2 0 (by omega)
  have hsum : fiberLenSum v rows v = N := by
    rw [fiberLenSum_eq_length v rows hdom, hca.1]
  obtain ⟨a, ha, hle⟩ := exists_min_fiber v rows v hv
  rw [hsum] at hle
  exact ⟨a, ha, hle, ca3_fiber_is_ca2 N k v a rows hk ha hca⟩

/--
**Theorem 5 (Strength-1 Lower Bound `N >= v`)**:
Every `CA(N; 1, k, v)` with `k >= 1` has `v <= N`.
-/
theorem ca1_lower_bound_v
    (N k v : Nat) (rows : List (List Nat))
    (hk : 1 ≤ k) (hca : IsCoveringArray1V N k v rows) :
    v ≤ N := by
  have hdom : ∀ r, r < rows.length → (rows.getD r []).getD 0 v < v := by
    intro r hr
    have hrN : r < N := by rw [← hca.1]; exact hr
    exact (hca.2.1 r hrN).2 0 (by omega)
  have hsum : fiberLenSum v rows v = N := by
    rw [fiberLenSum_eq_length v rows hdom, hca.1]
  have hall : ∀ a, a < v → 1 ≤ (col0Fiber v a rows).length := by
    intro a ha
    obtain ⟨r, hr, h0⟩ := hca.2.2 0 (by omega) a ha
    have hr_len : r < rows.length := by rw [hca.1]; exact hr
    let row := rows.getD r []
    have hmem : row ∈ rows := getD_mem_of_lt rows [] r hr_len
    have hfilt : row ∈ rows.filter (fun x => x.getD 0 v == a) := by
      simp only [List.mem_filter, beq_iff_eq]; exact ⟨hmem, h0⟩
    have hmap : row.tail ∈ col0Fiber v a rows := by
      simp only [col0Fiber, List.mem_map]; exact ⟨row, hfilt, rfl⟩
    cases hf : col0Fiber v a rows with
    | nil => rw [hf] at hmap; cases hmap
    | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)
  have hge := fiberLenSum_ge_mul v 1 rows v hall
  rw [hsum, Nat.mul_one] at hge
  exact hge

/--
**Theorem 6 (Strength-2 Quadratic Lower Bound `N >= v^2`)**:
Every `CA(N; 2, k, v)` with `k >= 2` has `v * v <= N`.
-/
theorem ca2_lower_bound_v2
    (N k v : Nat) (rows : List (List Nat))
    (hk : 2 ≤ k) (hca : IsCoveringArray2V N k v rows) :
    v * v ≤ N := by
  have hdom : ∀ r, r < rows.length → (rows.getD r []).getD 0 v < v := by
    intro r hr
    have hrN : r < N := by rw [← hca.1]; exact hr
    exact (hca.2.1 r hrN).2 0 (by omega)
  have hsum : fiberLenSum v rows v = N := by
    rw [fiberLenSum_eq_length v rows hdom, hca.1]
  have hall : ∀ a, a < v → v ≤ (col0Fiber v a rows).length := by
    intro a ha
    have h1 := ca2_fiber_is_ca1 N k v a rows (by omega) ha hca
    exact ca1_lower_bound_v (col0Fiber v a rows).length (k - 1) v (col0Fiber v a rows) (by omega) h1
  have hge := fiberLenSum_ge_mul v v rows v hall
  rw [hsum] at hge
  exact hge

/--
**Theorem 7 (Universal Cubic Packing Lower Bound `N >= v^3`)**:
Every `CA(N; 3, k, v)` with `k >= 3` has `v * v * v <= N`.
-/
theorem ca3_lower_bound_v3
    (N k v : Nat) (rows : List (List Nat))
    (hk : 3 ≤ k) (hca : IsCoveringArray3V N k v rows) :
    v * v * v ≤ N := by
  have hdom : ∀ r, r < rows.length → (rows.getD r []).getD 0 v < v := by
    intro r hr
    have hrN : r < N := by rw [← hca.1]; exact hr
    exact (hca.2.1 r hrN).2 0 (by omega)
  have hsum : fiberLenSum v rows v = N := by
    rw [fiberLenSum_eq_length v rows hdom, hca.1]
  have hall : ∀ a, a < v → v * v ≤ (col0Fiber v a rows).length := by
    intro a ha
    have h2 := ca3_fiber_is_ca2 N k v a rows (by omega) ha hca
    exact ca2_lower_bound_v2 (col0Fiber v a rows).length (k - 1) v (col0Fiber v a rows) (by omega) h2
  have hge := fiberLenSum_ge_mul v (v * v) rows v hall
  rw [hsum, ← Nat.mul_assoc] at hge
  exact hge

/-! ### Four Adversarial Negative Controls (Zero Axioms) -/

theorem neg_ctrl_subcubic_ca3_impossible :
    ¬ ∃ rows, IsCoveringArray3V 2743 19 14 rows := by
  intro ⟨rows, hca⟩
  have hlb := ca3_lower_bound_v3 2743 19 14 rows (by decide) hca
  omega

theorem neg_ctrl_empty_fiber_breaks_ca2 :
    ¬ IsCoveringArray2V 0 18 14 [] := by
  intro hca
  obtain ⟨r, hr, _⟩ := hca.2.2 0 1 (by decide) (by decide) 0 0 (by decide) (by decide)
  cases hr

theorem neg_ctrl_subquad_ca2_impossible :
    ¬ ∃ rows, IsCoveringArray2V 195 18 14 rows := by
  intro ⟨rows, hca⟩
  have hlb := ca2_lower_bound_v2 195 18 14 rows (by decide) hca
  omega

theorem neg_ctrl_wrong_length_rejected :
    ¬ IsCoveringArray3V 5238 19 14 [] := by
  intro hca
  have h := hca.1
  cases h

#print axioms ca3_fiber_is_ca2
#print axioms ca2_fiber_is_ca1
#print axioms fiberLenSum_eq_length
#print axioms ca3_pigeonhole_min_fiber
#print axioms ca1_lower_bound_v
#print axioms ca2_lower_bound_v2
#print axioms ca3_lower_bound_v3
#print axioms neg_ctrl_subcubic_ca3_impossible
#print axioms neg_ctrl_empty_fiber_breaks_ca2
#print axioms neg_ctrl_subquad_ca2_impossible
#print axioms neg_ctrl_wrong_length_rejected

end CoveringArrayDerivedFiberW26
