import FlagAlgebraCore

/-!
# Exact Integer SDD-Cholesky & Kronecker C-GMP PSD Certification Engine

Zero Mathlib, zero `sorry`, zero `native_decide`, standard core axioms only.

Proves:
1. `sdd_quad_nonneg`: Every symmetric diagonally dominant integer matrix `R`
   (`∀ i < N, ∑_{j ≠ i} |R i j| ≤ R i i`) is positive semidefinite over `Int`.
2. `cholesky_sdd_psd`: If `K > 0` and `R i j = K * K * M i j - ∑_{k < N} L i k * L j k`
   is symmetric diagonally dominant, then `M` is positive semidefinite over `Int`.
3. `kronecker_dot_eq`: Exact base-`B` Kronecker substitution identity reducing an `O(C)`
   inner product to ONE single kernel C-GMP `Nat.mul` + `Nat.div` + `Nat.mod` with zero carry.
-/

namespace FlagAlgebra

/-! ## Section 1: Basic `Int` and `listSum` Helpers -/

theorem int_abs_pair_sq (r a b : Int) :
    0 ≤ (Int.natAbs r : Int) * (a * a) + (Int.natAbs r : Int) * (b * b) + 2 * (r * a * b) := by
  by_cases hr : 0 ≤ r
  · have habs : (Int.natAbs r : Int) = r := by omega
    rw [habs]
    have hsq : 0 ≤ (a + b) * (a + b) := int_sq_nonneg (a + b)
    have hmul : 0 ≤ r * ((a + b) * (a + b)) := Int.mul_nonneg hr hsq
    have h1 : (a + b) * (a + b) = a * a + b * b + 2 * (a * b) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]
      omega
    have h2 : r * (2 * (a * b)) = 2 * (r * a * b) := by
      rw [← Int.mul_assoc r 2, Int.mul_comm r 2, Int.mul_assoc 2 r, Int.mul_assoc]
    rw [h1, Int.mul_add, Int.mul_add, h2] at hmul
    exact hmul
  · have hr' : 0 ≤ -r := by omega
    have habs : (Int.natAbs r : Int) = -r := by omega
    rw [habs]
    have hsq : 0 ≤ (a - b) * (a - b) := int_sq_nonneg (a - b)
    have hmul : 0 ≤ (-r) * ((a - b) * (a - b)) := Int.mul_nonneg hr' hsq
    have h1 : (a - b) * (a - b) = a * a + b * b - 2 * (a * b) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]
      omega
    have h2 : (-r) * (2 * (a * b)) = -(2 * (r * a * b)) := by
      rw [Int.neg_mul, ← Int.mul_assoc r 2, Int.mul_comm r 2, Int.mul_assoc 2 r, Int.mul_assoc]
    rw [h1, Int.mul_sub, Int.mul_add, h2] at hmul
    omega

theorem listSum_nonneg {α : Type} (l : List α) (f : α → Int) (hf : ∀ a ∈ l, 0 ≤ f a) :
    0 ≤ listSum l f := by
  induction l with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp only [listSum]
    have hx := hf x (List.mem_cons_self ..)
    have hxs := ih (fun a ha => hf a (List.mem_cons_of_mem _ ha))
    omega

theorem listSum_range_diag_split (N : Nat) (i : Nat) (hi : i < N) (f : Nat → Int) :
    listSum (List.range N) f = f i + listSum (List.range N) (fun j => if j == i then 0 else f j) := by
  have haux : ∀ (l : List Nat), l.Nodup → i ∈ l →
      listSum l f = f i + listSum l (fun j => if j == i then 0 else f j) := by
    intro l hnd hmem
    induction l with
    | nil => cases hmem
    | cons x xs ih =>
      simp only [listSum]
      rw [List.nodup_cons] at hnd
      rcases List.mem_cons.mp hmem with hxi | hmem_xs
      · subst hxi
        simp only [beq_self_eq_true, ↓reduceIte]
        have hrest : listSum xs (fun j => if j == i then 0 else f j) = listSum xs f := by
          apply listSum_congr
          intro a ha
          have hne : a ≠ i := fun heq => hnd.1 (heq ▸ ha)
          have hbf : (a == i) = false := beq_false_of_ne hne
          simp [hbf]
        rw [hrest]; omega
      · have hne : x ≠ i := fun heq => hnd.1 (heq ▸ hmem_xs)
        have hbeq : (x == i) = false := beq_false_of_ne hne
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        have hxs := ih hnd.2 hmem_xs
        omega
  exact haux (List.range N) List.nodup_range (List.mem_range.mpr hi)

/-! ## Section 2: Symmetric Diagonally Dominant Matrices Are PSD -/

theorem sdd_quad_nonneg (N : Nat) (R : Nat → Nat → Int)
    (hsym : ∀ i, i < N → ∀ j, j < N → R i j = R j i)
    (hsdd : ∀ i, i < N →
      listSum (List.range N) (fun j => if j == i then 0 else (Int.natAbs (R i j) : Int)) ≤ R i i)
    (x : Nat → Int) :
    0 ≤ listSum (List.range N) (fun i => listSum (List.range N) (fun j => R i j * x i * x j)) := by
  let Q := listSum (List.range N) (fun i => listSum (List.range N) (fun j => R i j * x i * x j))
  let offSq := listSum (List.range N) (fun i =>
    listSum (List.range N) (fun j =>
      if j == i then 0
      else (Int.natAbs (R i j) : Int) * (x i * x i) +
           (Int.natAbs (R i j) : Int) * (x j * x j) + 2 * (R i j * x i * x j)))
  have hoff_nn : 0 ≤ offSq := by
    apply listSum_nonneg; intro i _
    apply listSum_nonneg; intro j _
    split
    · omega
    · exact int_abs_pair_sq (R i j) (x i) (x j)
  let diagEx := listSum (List.range N) (fun i =>
    (R i i - listSum (List.range N) (fun j => if j == i then 0 else (Int.natAbs (R i j) : Int))) * (x i * x i))
  have hdiag_nn : 0 ≤ diagEx := by
    apply listSum_nonneg; intro i hi
    have hi' : i < N := List.mem_range.mp hi
    have hm : 0 ≤ R i i - listSum (List.range N) (fun j => if j == i then 0 else (Int.natAbs (R i j) : Int)) := by
      have := hsdd i hi'; omega
    exact Int.mul_nonneg hm (int_sq_nonneg (x i))
  let A1 := listSum (List.range N) (fun i =>
    listSum (List.range N) (fun j => if j == i then 0 else (Int.natAbs (R i j) : Int) * (x i * x i)))
  let A2 := listSum (List.range N) (fun i =>
    listSum (List.range N) (fun j => if j == i then 0 else (Int.natAbs (R i j) : Int) * (x j * x j)))
  let Boff := listSum (List.range N) (fun i =>
    listSum (List.range N) (fun j => if j == i then 0 else 2 * (R i j * x i * x j)))
  have hoff_eq : offSq = A1 + A2 + Boff := by
    have hinner : ∀ i ∈ List.range N,
        listSum (List.range N) (fun j =>
          if j == i then 0
          else (Int.natAbs (R i j) : Int) * (x i * x i) +
               (Int.natAbs (R i j) : Int) * (x j * x j) + 2 * (R i j * x i * x j)) =
        listSum (List.range N) (fun j => if j == i then 0 else (Int.natAbs (R i j) : Int) * (x i * x i)) +
        listSum (List.range N) (fun j => if j == i then 0 else (Int.natAbs (R i j) : Int) * (x j * x j)) +
        listSum (List.range N) (fun j => if j == i then 0 else 2 * (R i j * x i * x j)) := by
      intro i _
      rw [← listSum_add, ← listSum_add]
      apply listSum_congr; intro j _; split <;> omega
    calc offSq
        = listSum (List.range N) (fun i =>
            (listSum (List.range N) (fun j => if j == i then 0 else (Int.natAbs (R i j) : Int) * (x i * x i)) +
             listSum (List.range N) (fun j => if j == i then 0 else (Int.natAbs (R i j) : Int) * (x j * x j))) +
            listSum (List.range N) (fun j => if j == i then 0 else 2 * (R i j * x i * x j))) :=
          listSum_congr (List.range N) _ _ hinner
      _ = A1 + A2 + Boff := by rw [listSum_add, listSum_add]
  have hA1_eq_A2 : A1 = A2 := by
    change listSum (List.range N) (fun i =>
        listSum (List.range N) (fun j => if j == i then 0 else (Int.natAbs (R i j) : Int) * (x i * x i))) =
      listSum (List.range N) (fun i =>
        listSum (List.range N) (fun j => if j == i then 0 else (Int.natAbs (R i j) : Int) * (x j * x j)))
    rw [listSum_comm (List.range N) (List.range N)
      (fun i j => if j == i then 0 else (Int.natAbs (R i j) : Int) * (x i * x i))]
    apply listSum_congr; intro j hj
    apply listSum_congr; intro i hi
    have hi' := List.mem_range.mp hi
    have hj' := List.mem_range.mp hj
    by_cases hij : i = j
    · subst hij; simp
    · have h1 : (j == i) = false := beq_false_of_ne (Ne.symm hij)
      have h2 : (i == j) = false := beq_false_of_ne hij
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
      rw [hsym i hi' j hj']
  have hdiag_split : diagEx = listSum (List.range N) (fun i => R i i * (x i * x i)) - A1 := by
    have h1 : ∀ i ∈ List.range N,
        (R i i - listSum (List.range N) (fun j => if j == i then 0 else (Int.natAbs (R i j) : Int))) * (x i * x i) =
        R i i * (x i * x i) -
        listSum (List.range N) (fun j => if j == i then 0 else (Int.natAbs (R i j) : Int) * (x i * x i)) := by
      intro i _
      rw [Int.sub_mul, ← listSum_mul_right]
      congr 1
      apply listSum_congr; intro j _; split <;> simp
    calc diagEx = listSum (List.range N) (fun i =>
          R i i * (x i * x i) -
          listSum (List.range N) (fun j => if j == i then 0 else (Int.natAbs (R i j) : Int) * (x i * x i))) :=
        listSum_congr (List.range N) _ _ h1
      _ = listSum (List.range N) (fun i => R i i * (x i * x i)) - A1 := listSum_sub ..
  have h2Q : 2 * Q = 2 * listSum (List.range N) (fun i => R i i * (x i * x i)) + Boff := by
    have hsplitQ : Q = listSum (List.range N) (fun i => R i i * (x i * x i)) +
        listSum (List.range N) (fun i => listSum (List.range N) (fun j => if j == i then 0 else R i j * x i * x j)) := by
      rw [← listSum_add]
      apply listSum_congr; intro i hi
      have hs := listSum_range_diag_split N i (List.mem_range.mp hi) (fun j => R i j * x i * x j)
      rw [hs, Int.mul_assoc (R i i)]
    rw [hsplitQ, Int.mul_add]
    congr 1
    rw [← listSum_mul_left]
    apply listSum_congr; intro i _
    rw [← listSum_mul_left]
    apply listSum_congr; intro j _
    split <;> omega
  have hfinal : 2 * Q = offSq + 2 * diagEx := by omega
  omega

/-! ## Section 3: Exact Integer Cholesky + SDD Residual -> PSD -/

theorem cholesky_sdd_psd (N : Nat) (K : Int) (hK : 0 < K)
    (M L : Nat → Nat → Int)
    (hsymM : ∀ i, i < N → ∀ j, j < N → M i j = M j i)
    (hsdd : ∀ i, i < N →
      listSum (List.range N) (fun j =>
        if j == i then 0
        else (Int.natAbs (K * K * M i j - listSum (List.range N) (fun k => L i k * L j k)) : Int)) ≤
      K * K * M i i - listSum (List.range N) (fun k => L i k * L i k))
    (x : Nat → Int) :
    0 ≤ listSum (List.range N) (fun i => listSum (List.range N) (fun j => M i j * x i * x j)) := by
  let R : Nat → Nat → Int := fun i j => K * K * M i j - listSum (List.range N) (fun k => L i k * L j k)
  have hsymR : ∀ i, i < N → ∀ j, j < N → R i j = R j i := by
    intro i hi j hj
    simp only [R]
    rw [hsymM i hi j hj]
    congr 1
    apply listSum_congr; intro k _
    exact Int.mul_comm (L i k) (L j k)
  have hR_nn : 0 ≤ listSum (List.range N) (fun i => listSum (List.range N) (fun j => R i j * x i * x j)) :=
    sdd_quad_nonneg N R hsymR hsdd x
  let sumSq := listSum (List.range N) (fun k =>
    (listSum (List.range N) (fun i => L i k * x i)) * (listSum (List.range N) (fun j => L j k * x j)))
  have hsq_nn : 0 ≤ sumSq := by
    apply listSum_nonneg; intro k _
    exact int_sq_nonneg (listSum (List.range N) (fun i => L i k * x i))
  have hsumSq_eq : sumSq = listSum (List.range N) (fun i =>
      listSum (List.range N) (fun j =>
        (listSum (List.range N) (fun k => L i k * L j k)) * x i * x j)) := by
    have h1 : sumSq = listSum (List.range N) (fun k =>
        listSum (List.range N) (fun i =>
          listSum (List.range N) (fun j => L i k * L j k * x i * x j))) := by
      apply listSum_congr; intro k _
      rw [← listSum_mul_right]
      apply listSum_congr; intro i _
      rw [← listSum_mul_left]
      apply listSum_congr; intro j _
      calc L i k * x i * (L j k * x j)
          = L i k * (x i * (L j k * x j)) := Int.mul_assoc ..
        _ = L i k * (L j k * (x i * x j)) := by
            rw [← Int.mul_assoc (x i), Int.mul_comm (x i) (L j k), Int.mul_assoc]
        _ = L i k * L j k * (x i * x j) := (Int.mul_assoc ..).symm
        _ = L i k * L j k * x i * x j := (Int.mul_assoc ..).symm
    rw [h1, listSum_comm (List.range N) (List.range N)]
    apply listSum_congr; intro i _
    rw [listSum_comm (List.range N) (List.range N)]
    apply listSum_congr; intro j _
    rw [← listSum_mul_right, ← listSum_mul_right]
  let Q := listSum (List.range N) (fun i => listSum (List.range N) (fun j => M i j * x i * x j))
  have hK2Q : K * K * Q = sumSq +
      listSum (List.range N) (fun i => listSum (List.range N) (fun j => R i j * x i * x j)) := by
    rw [hsumSq_eq, ← listSum_add, ← listSum_mul_left]
    apply listSum_congr; intro i _
    rw [← listSum_add, ← listSum_mul_left]
    apply listSum_congr; intro j _
    simp only [R]
    have h1 : (K * K * M i j - listSum (List.range N) (fun k => L i k * L j k)) * x i * x j =
        K * K * (M i j * x i * x j) - (listSum (List.range N) (fun k => L i k * L j k)) * x i * x j := by
      rw [Int.sub_mul, Int.sub_mul, Int.mul_assoc (K * K), Int.mul_assoc (K * K)]
    omega
  have hK2_pos : 0 < K * K := Int.mul_pos hK hK
  have hK2Q_nn : 0 ≤ K * K * Q := by omega
  by_cases hq : 0 ≤ Q
  · exact hq
  · have hpos : 0 < K * K * (-Q) := Int.mul_pos hK2_pos (by omega)
    have hneg : K * K * (-Q) = -(K * K * Q) := Int.mul_neg ..
    omega

/-! ## Section 4: Kronecker Base-`B` Substitution Identity (Zero-Carry C-GMP Dot Product) -/

def sumNat : List Nat → (Nat → Nat) → Nat
  | [], _ => 0
  | x :: xs, f => f x + sumNat xs f

theorem sumNat_add (l : List Nat) (f g : Nat → Nat) :
    sumNat l (fun x => f x + g x) = sumNat l f + sumNat l g := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [sumNat]; rw [ih]; omega

theorem sumNat_mul_left (l : List Nat) (c : Nat) (f : Nat → Nat) :
    c * sumNat l f = sumNat l (fun x => c * f x) := by
  induction l with
  | nil => simp [sumNat]
  | cons x xs ih => simp only [sumNat, Nat.mul_add]; rw [ih]

theorem sumNat_mul_right (l : List Nat) (f : Nat → Nat) (c : Nat) :
    sumNat l f * c = sumNat l (fun x => f x * c) := by
  induction l with
  | nil => simp [sumNat]
  | cons x xs ih => simp only [sumNat, Nat.add_mul]; rw [ih]

theorem sumNat_le (l : List Nat) (f g : Nat → Nat) (h : ∀ x ∈ l, f x ≤ g x) :
    sumNat l f ≤ sumNat l g := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [sumNat]
    exact Nat.add_le_add (h x (List.mem_cons_self ..)) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem sumNat_const (l : List Nat) (c : Nat) : sumNat l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp [sumNat]
  | cons x xs ih => simp only [sumNat, List.length_cons, Nat.add_mul, Nat.one_mul]; rw [ih]; omega

theorem sumNat_congr_mem (l : List Nat) (f g : Nat → Nat) (h : ∀ x ∈ l, f x = g x) :
    sumNat l f = sumNat l g := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [sumNat]; rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem sumNat_range_succ (n : Nat) (f : Nat → Nat) :
    sumNat (List.range (n + 1)) f = sumNat (List.range n) f + f n := by
  rw [List.range_succ]
  have happ : ∀ (l1 l2 : List Nat), sumNat (l1 ++ l2) f = sumNat l1 f + sumNat l2 f := by
    intro l1 l2; induction l1 with
    | nil => simp [sumNat]
    | cons x xs ih => simp only [List.cons_append, sumNat]; rw [ih]; omega
  rw [happ]; simp [sumNat]

theorem sumNat_geom_lt (B : Nat) (hB : 2 ≤ B) : ∀ (m : Nat),
    sumNat (List.range m) (fun s => (B - 1) * B ^ s) < B ^ m
  | 0 => by simp [sumNat]
  | m + 1 => by
    rw [sumNat_range_succ]
    have ih := sumNat_geom_lt B hB m
    have hpow : B ^ (m + 1) = B * B ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    have h1 : (B - 1) * B ^ m + B ^ m = B * B ^ m := by
      have hBsplit : (B - 1) + 1 = B := by omega
      calc (B - 1) * B ^ m + B ^ m
          = (B - 1) * B ^ m + 1 * B ^ m := by rw [Nat.one_mul]
        _ = ((B - 1) + 1) * B ^ m := (Nat.add_mul (B - 1) 1 (B ^ m)).symm
        _ = B * B ^ m := by rw [hBsplit]
    omega

/-- Exact Kronecker dot-product theorem in base `B`:
    Given `C ≥ 1`, `a b : Nat → Nat` with `a k < D`, `b k < D` for `k < C`, and `C * (D * D) < B`:
    `((∑_{k<C} a k * B^k) * (∑_{k<C} b k * B^(C-1-k))) / B^(C-1) % B = ∑_{k<C} a k * b k`. -/
theorem kronecker_dot_eq (C B D : Nat) (hC : 0 < C) (hB : 2 ≤ B)
    (hCD : C * (D * D) < B)
    (a b : Nat → Nat) (ha : ∀ k, k < C → a k < D) (hb : ∀ k, k < C → b k < D) :
    ((sumNat (List.range C) (fun k => a k * B ^ k)) *
     (sumNat (List.range C) (fun k => b k * B ^ (C - 1 - k)))) / B ^ (C - 1) % B =
    sumNat (List.range C) (fun k => a k * b k) := by
  let U := sumNat (List.range C) (fun k => a k * B ^ k)
  let V := sumNat (List.range C) (fun j => b j * B ^ (C - 1 - j))
  let Low := sumNat (List.range C) (fun k =>
    sumNat (List.range C) (fun j => if k < j then a k * b j * B ^ (C - 1 - (j - k)) else 0))
  let Mid := sumNat (List.range C) (fun k => a k * b k)
  let HighQ := sumNat (List.range C) (fun k =>
    sumNat (List.range C) (fun j => if j < k then a k * b j * B ^ (k - j - 1) else 0))
  have hUV : U * V = Low + Mid * B ^ (C - 1) + HighQ * B ^ C := by
    have hexp : U * V = sumNat (List.range C) (fun k =>
        sumNat (List.range C) (fun j => (a k * B ^ k) * (b j * B ^ (C - 1 - j)))) := by
      dsimp only [U, V]
      rw [sumNat_mul_right]
      apply sumNat_congr_mem; intro k _
      rw [sumNat_mul_left]
    rw [hexp]
    have hsplit : ∀ k ∈ List.range C,
        sumNat (List.range C) (fun j => (a k * B ^ k) * (b j * B ^ (C - 1 - j))) =
        sumNat (List.range C) (fun j => if k < j then a k * b j * B ^ (C - 1 - (j - k)) else 0) +
        (a k * b k) * B ^ (C - 1) +
        (sumNat (List.range C) (fun j => if j < k then a k * b j * B ^ (k - j - 1) else 0)) * B ^ C := by
      intro k hk
      have hk' := List.mem_range.mp hk
      rw [sumNat_mul_right]
      have hmid_single : (a k * b k) * B ^ (C - 1) =
          sumNat (List.range C) (fun j => if k == j then (a k * b j) * B ^ (C - 1) else 0) := by
        have haux : ∀ (l : List Nat), l.Nodup → k ∈ l →
            sumNat l (fun j => if k == j then (a k * b j) * B ^ (C - 1) else 0) = (a k * b k) * B ^ (C - 1) := by
          intro l hnd hmem; induction l with
          | nil => cases hmem
          | cons x xs ih =>
            simp only [sumNat]; rw [List.nodup_cons] at hnd
            rcases List.mem_cons.mp hmem with hkx | hxs
            · subst hkx
              simp only [beq_self_eq_true, ↓reduceIte]
              have hz : sumNat xs (fun j => if k == j then a k * b j * B ^ (C - 1) else 0) = 0 := by
                have := sumNat_congr_mem xs
                  (fun j => if k == j then a k * b j * B ^ (C - 1) else 0) (fun _ => 0) (fun y hy => by
                  have hbf : (k == y) = false := beq_false_of_ne (fun heq => hnd.1 (heq ▸ hy))
                  rw [hbf]; rfl)
                rw [this, sumNat_const]; omega
              omega
            · have hbf : (k == x) = false := beq_false_of_ne (fun heq => hnd.1 (heq ▸ hxs))
              simp only [hbf, Bool.false_eq_true, ↓reduceIte]; rw [ih hnd.2 hxs]; omega
        exact (haux (List.range C) List.nodup_range hk).symm
      rw [hmid_single, ← sumNat_add, ← sumNat_add]
      apply sumNat_congr_mem; intro j hj
      have hj' := List.mem_range.mp hj
      have hcomm : (a k * B ^ k) * (b j * B ^ (C - 1 - j)) = (a k * b j) * (B ^ k * B ^ (C - 1 - j)) := by
        have h2 : B ^ k * (b j * B ^ (C - 1 - j)) = b j * (B ^ k * B ^ (C - 1 - j)) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (B ^ k) (b j), Nat.mul_assoc]
        rw [Nat.mul_assoc (a k), h2, ← Nat.mul_assoc]
      rw [hcomm, ← Nat.pow_add]
      by_cases hlt : k < j
      · have hne : (k == j) = false := beq_false_of_ne (by omega)
        have hgt : ¬(j < k) := by omega
        simp only [hlt, hne, hgt, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.add_zero]
        have hexp_eq : k + (C - 1 - j) = C - 1 - (j - k) := by omega
        rw [hexp_eq]
      · by_cases heq : k = j
        · subst heq
          simp only [Nat.lt_irrefl, beq_self_eq_true, ↓reduceIte, Nat.zero_add, Nat.zero_mul, Nat.add_zero]
          have hexp_eq : k + (C - 1 - k) = C - 1 := by omega
          rw [hexp_eq]
        · have hgt : j < k := by omega
          have hne : (k == j) = false := beq_false_of_ne heq
          simp only [hlt, hne, hgt, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          rw [Nat.mul_assoc (a k * b j), ← Nat.pow_add]
          have hexp_eq : k + (C - 1 - j) = (k - j - 1) + C := by omega
          rw [hexp_eq]
    rw [sumNat_congr_mem (List.range C) _ _ hsplit, sumNat_add, sumNat_add,
        ← sumNat_mul_right (List.range C) (fun k => a k * b k),
        ← sumNat_mul_right (List.range C) (fun k => sumNat (List.range C) (fun j => if j < k then a k * b j * B ^ (k - j - 1) else 0))]
  have hLow_lt : Low < B ^ (C - 1) := by
    have hLow_le : Low ≤ sumNat (List.range (C - 1)) (fun s => (B - 1) * B ^ s) := by
      have hterm : Low = sumNat (List.range (C - 1)) (fun s =>
          sumNat (List.range C) (fun k =>
            sumNat (List.range C) (fun j =>
              if k < j ∧ C - 1 - (j - k) = s then a k * b j * B ^ s else 0))) := by
        have hswap : ∀ (l1 l2 : List Nat) (g : Nat → Nat → Nat),
            sumNat l1 (fun x => sumNat l2 (fun y => g x y)) =
            sumNat l2 (fun y => sumNat l1 (fun x => g x y)) := by
          intro l1 l2 g; induction l1 with
          | nil =>
            simp only [sumNat]
            have hz := sumNat_const l2 0
            simpa using hz.symm
          | cons x xs ih =>
            simp only [sumNat]; rw [ih, ← sumNat_add]
        rw [hswap (List.range (C - 1)) (List.range C)]
        apply sumNat_congr_mem; intro k hk
        rw [hswap (List.range (C - 1)) (List.range C)]
        apply sumNat_congr_mem; intro j hj
        have hk' := List.mem_range.mp hk
        have hj' := List.mem_range.mp hj
        by_cases hlt : k < j
        · simp only [hlt, ↓reduceIte, true_and]
          let s0 := C - 1 - (j - k)
          have hs0 : s0 < C - 1 := by omega
          have hpick : ∀ (l : List Nat), l.Nodup → s0 ∈ l →
              sumNat l (fun s => if s0 = s then a k * b j * B ^ s else 0) = a k * b j * B ^ s0 := by
            intro l hnd hmem; induction l with
            | nil => cases hmem
            | cons x xs ih =>
              simp only [sumNat]; rw [List.nodup_cons] at hnd
              rcases List.mem_cons.mp hmem with hsx | hxs
              · have hxe : x = s0 := hsx.symm
                rw [hxe]
                simp only [↓reduceIte]
                have hz := sumNat_congr_mem xs (fun s => if s0 = s then a k * b j * B ^ s else 0) (fun _ => 0)
                  (fun y hy => by have : s0 ≠ y := fun h => hnd.1 (hxe ▸ h ▸ hy); simp [this])
                rw [hz, sumNat_const]; omega
              · have hne : s0 ≠ x := fun h => hnd.1 (h ▸ hxs)
                simp only [hne, ↓reduceIte]; rw [ih hnd.2 hxs]; omega
          exact (hpick (List.range (C - 1)) List.nodup_range (List.mem_range.mpr hs0)).symm
        · simp only [hlt, false_and, ↓reduceIte]
          rw [sumNat_const]; omega
      rw [hterm]
      apply sumNat_le; intro s hs
      have hs' := List.mem_range.mp hs
      have hrow : ∀ k ∈ List.range C,
          sumNat (List.range C) (fun j =>
            if k < j ∧ C - 1 - (j - k) = s then a k * b j * B ^ s else 0) ≤
          (D * D) * B ^ s := by
        intro k hk
        have hk' := List.mem_range.mp hk
        let j0 := k + (C - 1 - s)
        have huniq : ∀ j ∈ List.range C,
            (if k < j ∧ C - 1 - (j - k) = s then a k * b j * B ^ s else 0) ≤
            (if j = j0 then (D * D) * B ^ s else 0) := by
          intro j hj
          have hj' := List.mem_range.mp hj
          by_cases hcond : k < j ∧ C - 1 - (j - k) = s
          · have hjeq : j = j0 := by omega
            have h1 : a k * b j ≤ D * D := Nat.mul_le_mul (Nat.le_of_lt (ha k hk')) (Nat.le_of_lt (hb j hj'))
            have h2 := Nat.mul_le_mul_right (B ^ s) h1
            simp only [hcond]
            simp only [hjeq, ↓reduceIte]
            exact hjeq ▸ h2
          · simp only [hcond, ↓reduceIte]; exact Nat.zero_le _
        have hle1 := sumNat_le (List.range C) _ _ huniq
        have hsing : ∀ (l : List Nat), l.Nodup →
            sumNat l (fun j => if j = j0 then (D * D) * B ^ s else 0) ≤ (D * D) * B ^ s := by
          intro l hnd; induction l with
          | nil => simp [sumNat]
          | cons x xs ih =>
            simp only [sumNat]; rw [List.nodup_cons] at hnd
            by_cases hxj : x = j0
            · rw [hxj]; simp only [↓reduceIte]
              have hz := sumNat_congr_mem xs (fun j => if j = j0 then D * D * B ^ s else 0) (fun _ => 0)
                (fun y hy => by have : y ≠ j0 := fun h => hnd.1 (hxj ▸ h ▸ hy); simp [this])
              rw [hz, sumNat_const]; omega
            · simp only [hxj, ↓reduceIte, Nat.zero_add]; exact ih hnd.2
        exact Nat.le_trans hle1 (hsing (List.range C) List.nodup_range)
      have htot := sumNat_le (List.range C) _ (fun _ => (D * D) * B ^ s) hrow
      rw [sumNat_const, List.length_range, ← Nat.mul_assoc] at htot
      exact Nat.le_trans htot (Nat.mul_le_mul_right (B ^ s) (by omega))
    exact Nat.lt_of_le_of_lt hLow_le (sumNat_geom_lt B hB (C - 1))
  have hMid_lt : Mid < B := by
    have hle : Mid ≤ sumNat (List.range C) (fun _ => D * D) :=
      sumNat_le (List.range C) _ _ (fun k hk =>
        Nat.mul_le_mul (Nat.le_of_lt (ha k (List.mem_range.mp hk))) (Nat.le_of_lt (hb k (List.mem_range.mp hk))))
    rw [sumNat_const, List.length_range] at hle
    omega
  have hBpow_pos : 0 < B ^ (C - 1) := Nat.pow_pos (by omega)
  have hBC : B ^ C = B * B ^ (C - 1) := by
    have hCeq : C = (C - 1) + 1 := by omega
    calc B ^ C = B ^ ((C - 1) + 1) := congrArg (B ^ ·) hCeq
      _ = B ^ (C - 1) * B := Nat.pow_succ B (C - 1)
      _ = B * B ^ (C - 1) := Nat.mul_comm ..
  change (U * V) / B ^ (C - 1) % B = Mid
  rw [hUV, hBC]
  have hrearr : Low + Mid * B ^ (C - 1) + HighQ * (B * B ^ (C - 1)) =
      Low + (Mid + HighQ * B) * B ^ (C - 1) := by
    rw [Nat.add_mul, Nat.mul_assoc HighQ B, Nat.add_assoc]
  rw [hrearr, Nat.add_mul_div_right _ _ hBpow_pos, Nat.div_eq_of_lt hLow_lt, Nat.zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hMid_lt]

/-! ## Section 5: Pure-Kernel `rfl` Kronecker-SDD Bridge (Arbitrary Multi-Chunk `N = nChunks * C`) -/

/-- Signed `Nat` decoder from `(isNeg, mag)` to `Int`. -/
def snToInt (s : Bool × Nat) : Int :=
  if s.1 then -(s.2 : Int) else (s.2 : Int)

/-- Unpack the `k`-th digit of a base-`B` number `u`. -/
def unpackDigit (B : Nat) (u k : Nat) : Nat := (u / B ^ k) % B

/-- Check that `u` is a valid base-`B` packed `C`-tuple with every digit `< D`,
    `v` is its exact reverse-packed base-`B` `Nat`, and accumulate signed sum `∑ (d - OFF)`. -/
def unpackVerifyChunk (B D : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, u, v, _, vAcc, sumAcc => Nat.beq u 0 && Nat.beq v vAcc && Nat.beq sumAcc sumAcc
  | rem + 1, u, v, pow, vAcc, sumAcc =>
    let d := Nat.mod u B
    if Nat.blt d D then
      unpackVerifyChunk B D rem (Nat.div u B) v (Nat.div pow B)
        (Nat.add vAcc (Nat.mul d pow)) (Nat.add sumAcc d)
    else false

/-- Extract exact sum of digits `∑_{t < C} (u / B^t % B)` while verifying `u < B^C`, digits `< D`,
    and `v = ∑_{t < C} d_t * B^(C-1-t)`. Returns `some (∑ d_t)` on pass, `none` on fail. -/
def verifyChunkPack (B D : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Option Nat
  | 0, u, v, _, vAcc, sAcc =>
    if (u == 0) && (v == vAcc) then some sAcc else none
  | rem + 1, u, v, pow, vAcc, sAcc =>
    let d := u % B
    if d < D then
      verifyChunkPack B D rem (u / B) v (pow / B) (vAcc + d * pow) (sAcc + d)
    else none

theorem sumNat_range_shift (m : Nat) (f : Nat → Nat) :
    sumNat (List.range (m + 1)) f = f 0 + sumNat (List.range m) (fun k => f (k + 1)) := by
  induction m with
  | zero => simp [List.range_succ, sumNat]
  | succ m ih =>
    rw [sumNat_range_succ, ih, sumNat_range_succ]; omega

theorem verifyChunkPack_sound (B D : Nat) (hB : 2 ≤ B) (hDB : D ≤ B) :
    ∀ (rem u v pow vAcc sAcc : Nat),
      (rem > 0 → pow = B ^ (rem - 1)) →
      verifyChunkPack B D rem u v pow vAcc sAcc = some sOut →
      (∀ k, k < rem → unpackDigit B u k < D) ∧
      u = sumNat (List.range rem) (fun k => unpackDigit B u k * B ^ k) ∧
      v = vAcc + sumNat (List.range rem) (fun k => unpackDigit B u k * B ^ (rem - 1 - k)) ∧
      sOut = sAcc + sumNat (List.range rem) (fun k => unpackDigit B u k)
  | 0, u, v, _, vAcc, sAcc, _, h => by
    simp only [verifyChunkPack] at h
    split at h
    · rename_i hcond
      cases h
      have h1 := Bool.and_eq_true_iff.mp hcond
      have hu : u = 0 := by simpa using h1.1
      have hv : v = vAcc := by simpa using h1.2
      refine ⟨fun k hk => by omega, ?_, ?_, ?_⟩
      · simp [sumNat, hu]
      · simp [sumNat, hv]
      · simp [sumNat]
    · cases h
  | rem + 1, u, v, pow, vAcc, sAcc, hpow, h => by
    have hpow_eq : pow = B ^ rem := by
      have := hpow (by omega); simpa using this
    subst hpow_eq
    simp only [verifyChunkPack] at h
    split at h
    · rename_i hd
      have hBpos : 0 < B := by omega
      have hpow_next : rem > 0 → B ^ rem / B = B ^ (rem - 1) := by
        intro hr
        have h1 : rem = (rem - 1) + 1 := by omega
        calc B ^ rem / B = B ^ ((rem - 1) + 1) / B := congrArg (fun e => B ^ e / B) h1
          _ = (B ^ (rem - 1) * B) / B := by rw [Nat.pow_succ]
          _ = B ^ (rem - 1) := Nat.mul_div_cancel _ hBpos
      have ih := verifyChunkPack_sound B D hB hDB rem (u / B) v (B ^ rem / B)
        (vAcc + (u % B) * B ^ rem) (sAcc + u % B) hpow_next h
      rcases ih with ⟨hdig, hu_eq, hv_eq, hs_eq⟩
      have hdig_shift : ∀ k, unpackDigit B (u / B) k = unpackDigit B u (k + 1) := by
        intro k
        simp only [unpackDigit, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm B (B ^ k)]
      have hdig0 : unpackDigit B u 0 = u % B := by simp [unpackDigit]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro k hk
        cases k with
        | zero => rw [hdig0]; exact hd
        | succ k' => rw [← hdig_shift k']; exact hdig k' (by omega)
      · rw [sumNat_range_shift, hdig0, Nat.pow_zero, Nat.mul_one]
        have hrest : sumNat (List.range rem) (fun k => unpackDigit B u (k + 1) * B ^ (k + 1)) =
            B * (u / B) := by
          have h1 : sumNat (List.range rem) (fun k => unpackDigit B u (k + 1) * B ^ (k + 1)) =
              sumNat (List.range rem) (fun k => B * (unpackDigit B (u / B) k * B ^ k)) := by
            apply sumNat_congr_mem; intro k _
            rw [hdig_shift k, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ B]
          rw [h1, ← sumNat_mul_left, ← hu_eq]
        rw [hrest, Nat.add_comm]
        exact (Nat.div_add_mod u B).symm
      · rw [hv_eq, sumNat_range_shift, hdig0]
        have hsub0 : rem + 1 - 1 - 0 = rem := by omega
        rw [hsub0]
        have hrest : sumNat (List.range rem) (fun k => unpackDigit B (u / B) k * B ^ (rem - 1 - k)) =
            sumNat (List.range rem) (fun k => unpackDigit B u (k + 1) * B ^ (rem + 1 - 1 - (k + 1))) := by
          apply sumNat_congr_mem; intro k hk
          have hk' := List.mem_range.mp hk
          rw [hdig_shift k]
          have : rem - 1 - k = rem + 1 - 1 - (k + 1) := by omega
          rw [this]
        rw [hrest]; omega
      · rw [hs_eq, sumNat_range_shift, hdig0]
        have hrest : sumNat (List.range rem) (fun k => unpackDigit B (u / B) k) =
            sumNat (List.range rem) (fun k => unpackDigit B u (k + 1)) := by
          apply sumNat_congr_mem; intro k _; exact hdig_shift k
        rw [hrest]; omega
    · cases h

/-- Verify a whole row of `nChunks` chunks of size `C`, matching signed row sum `S_row` (`snToInt s = ∑ (d - OFF)`). -/
def verifyRowChunks (C B OFF : Nat) : List Nat → List Nat → Nat → Nat → Bool × Nat → Bool
  | [], [], totN, sAcc, s =>
    let sInt := snToInt s
    let expected : Int := (sAcc : Int) - (totN * OFF : Int)
    decide (sInt = expected)
  | u :: us, v :: vs, totN, sAcc, s =>
    match verifyChunkPack B (2 * OFF) C u v (B ^ (C - 1)) 0 0 with
    | none => false
    | some cs => verifyRowChunks C B OFF us vs (totN + C) (sAcc + cs) s
  | _, _, _, _, _ => false

/-- Multi-chunk Kronecker inner product: sums `((u_ch * v_ch) / B^(C-1)) % B` across all chunks! -/
def kronDotChunks (B_CM1 B : Nat) : List Nat → List Nat → Nat → Nat
  | u :: us, v :: vs, acc =>
    kronDotChunks B_CM1 B us vs (acc + (u * v) / B_CM1 % B)
  | _, _, acc => acc

theorem kronDotChunks_acc (B_CM1 B : Nat) (us vs : List Nat) (acc : Nat) :
    kronDotChunks B_CM1 B us vs acc = acc + kronDotChunks B_CM1 B us vs 0 := by
  induction us generalizing vs acc with
  | nil => cases vs <;> simp [kronDotChunks]
  | cons u us ih =>
    cases vs with
    | nil => simp [kronDotChunks]
    | cons v vs =>
      simp only [kronDotChunks]
      rw [ih vs (acc + (u * v) / B_CM1 % B), ih vs (0 + (u * v) / B_CM1 % B)]
      omega

/-- Exact `Int` inner product of two `List Nat` chunks of offset-`OFF` base-`B` digits,
    equating `kronDotChunks` to `∑_{k < N} L_i(k) * L_j(k) + OFF * (S_i + S_j) + N * OFF^2`! -/
theorem kronDotChunks_eq_shifted_dot (C B OFF : Nat) (hC : 0 < C) (hB : 2 ≤ B)
    (hOFF : 2 * OFF ≤ B) (hCB : C * ((2 * OFF) * (2 * OFF)) < B) :
    ∀ (us vs : List Nat), us.length = vs.length →
      (∀ idx, idx < us.length →
        ∃ (ai bj : Nat → Nat),
          (∀ k, k < C → ai k < 2 * OFF) ∧
          (∀ k, k < C → bj k < 2 * OFF) ∧
          us.getD idx 0 = sumNat (List.range C) (fun k => ai k * B ^ k) ∧
          vs.getD idx 0 = sumNat (List.range C) (fun k => bj k * B ^ (C - 1 - k))) →
      (kronDotChunks (B ^ (C - 1)) B us vs 0 : Int) =
      listSum (List.range (us.length * C)) (fun k =>
        ((unpackDigit B (us.getD (k / C) 0) (k % C) : Int) - (OFF : Int)) *
        ((unpackDigit B (vs.getD (k / C) 0) (C - 1 - k % C) : Int) - (OFF : Int))) +
      (OFF : Int) *
        (listSum (List.range (us.length * C)) (fun k => (unpackDigit B (us.getD (k / C) 0) (k % C) : Int) - (OFF : Int)) +
         listSum (List.range (us.length * C)) (fun k => (unpackDigit B (vs.getD (k / C) 0) (C - 1 - k % C) : Int) - (OFF : Int))) +
      ((us.length * C : Nat) : Int) * ((OFF : Int) * (OFF : Int)) := by
  have h1chunk : ∀ (u v : Nat) (ai bj : Nat → Nat),
      (∀ k, k < C → ai k < 2 * OFF) →
      (∀ k, k < C → bj k < 2 * OFF) →
      u = sumNat (List.range C) (fun k => ai k * B ^ k) →
      v = sumNat (List.range C) (fun k => bj k * B ^ (C - 1 - k)) →
      (((u * v) / B ^ (C - 1) % B : Nat) : Int) =
      listSum (List.range C) (fun k => ((ai k : Int) - (OFF : Int)) * ((bj k : Int) - (OFF : Int))) +
      (OFF : Int) * (listSum (List.range C) (fun k => (ai k : Int) - (OFF : Int)) +
                     listSum (List.range C) (fun k => (bj k : Int) - (OFF : Int))) +
      (C : Int) * ((OFF : Int) * (OFF : Int)) := by
    intro u v ai bj hai hbj hu hv
    rw [hu, hv, kronecker_dot_eq C B (2 * OFF) hC hB hCB ai bj hai hbj]
    have hsumCast : ∀ (l : List Nat) (f : Nat → Nat), (sumNat l f : Int) = listSum l (fun k => (f k : Int)) := by
      intro l f; induction l with
      | nil => rfl
      | cons x xs ih => simp only [sumNat, listSum, Int.natCast_add]; rw [ih]
    rw [hsumCast]
    have hC_const : (C : Int) * ((OFF : Int) * (OFF : Int)) =
        listSum (List.range C) (fun _ => (OFF : Int) * (OFF : Int)) := by
      rw [listSum_const, List.length_range]
    rw [hC_const, ← listSum_add, ← listSum_mul_left, ← listSum_add, ← listSum_add]
    apply listSum_congr; intro k _
    have h1 : ((ai k : Int) - (OFF : Int)) * ((bj k : Int) - (OFF : Int)) =
        (ai k : Int) * (bj k : Int) - (OFF : Int) * (ai k : Int) - (OFF : Int) * (bj k : Int) + (OFF : Int) * (OFF : Int) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (ai k : Int) (OFF : Int)]
      omega
    have h2 : (OFF : Int) * ((ai k : Int) - (OFF : Int) + ((bj k : Int) - (OFF : Int))) =
        (OFF : Int) * (ai k : Int) + (OFF : Int) * (bj k : Int) - 2 * ((OFF : Int) * (OFF : Int)) := by
      rw [Int.mul_add, Int.mul_sub, Int.mul_sub]
      omega
    have h3 : ((ai k * bj k : Nat) : Int) = (ai k : Int) * (bj k : Int) := Int.natCast_mul ..
    rw [h3, h1, h2]; omega
  have hunpack_fwd : ∀ (f : Nat → Nat), (∀ k, k < C → f k < B) →
      ∀ k, k < C → unpackDigit B (sumNat (List.range C) (fun t => f t * B ^ t)) k = f k := by
    intro f hf k hk
    have hsplit : sumNat (List.range C) (fun t => f t * B ^ t) =
        sumNat (List.range k) (fun t => f t * B ^ t) + f k * B ^ k +
        sumNat (List.range (C - 1 - k)) (fun t => f (k + 1 + t) * B ^ t) * B ^ (k + 1) := by
      have hrange_app : ∀ (a b : Nat) (g : Nat → Nat),
          sumNat (List.range (a + b)) g = sumNat (List.range a) g + sumNat (List.range b) (fun t => g (a + t)) := by
        intro a b g; induction b with
        | zero => simp [sumNat]
        | succ b ih =>
          rw [← Nat.add_assoc, sumNat_range_succ, ih, sumNat_range_succ]; omega
      have hCeq : C = (k + 1) + (C - 1 - k) := by omega
      have hlhs : sumNat (List.range C) (fun t => f t * B ^ t) =
          sumNat (List.range k) (fun t => f t * B ^ t) + f k * B ^ k +
          sumNat (List.range (C - 1 - k)) (fun t => f (k + 1 + t) * B ^ (k + 1 + t)) := by
        calc sumNat (List.range C) (fun t => f t * B ^ t)
            = sumNat (List.range ((k + 1) + (C - 1 - k))) (fun t => f t * B ^ t) := by rw [← hCeq]
          _ = sumNat (List.range (k + 1)) (fun t => f t * B ^ t) +
              sumNat (List.range (C - 1 - k)) (fun t => f (k + 1 + t) * B ^ (k + 1 + t)) :=
              hrange_app (k + 1) (C - 1 - k) (fun t => f t * B ^ t)
          _ = sumNat (List.range k) (fun t => f t * B ^ t) + f k * B ^ k +
              sumNat (List.range (C - 1 - k)) (fun t => f (k + 1 + t) * B ^ (k + 1 + t)) := by
              rw [sumNat_range_succ]
      rw [hlhs]
      congr 1
      rw [sumNat_mul_right]
      apply sumNat_congr_mem; intro t _
      rw [Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm t (k + 1)]
    have hlow_lt : sumNat (List.range k) (fun t => f t * B ^ t) < B ^ k := by
      have hle : sumNat (List.range k) (fun t => f t * B ^ t) ≤
          sumNat (List.range k) (fun t => (B - 1) * B ^ t) :=
        sumNat_le (List.range k) _ _ (fun t ht =>
          Nat.mul_le_mul_right (B ^ t) (by have := hf t (by have := List.mem_range.mp ht; omega); omega))
      exact Nat.lt_of_le_of_lt hle (sumNat_geom_lt B hB k)
    simp only [unpackDigit]
    rw [hsplit, Nat.pow_succ B k]
    have hBpos : 0 < B ^ k := Nat.pow_pos (by omega)
    have hrearr : sumNat (List.range k) (fun t => f t * B ^ t) + f k * B ^ k +
        sumNat (List.range (C - 1 - k)) (fun t => f (k + 1 + t) * B ^ t) * (B ^ k * B) =
        sumNat (List.range k) (fun t => f t * B ^ t) +
        (f k + sumNat (List.range (C - 1 - k)) (fun t => f (k + 1 + t) * B ^ t) * B) * B ^ k := by
      rw [Nat.add_mul, Nat.mul_comm (B ^ k) B, ← Nat.mul_assoc, Nat.add_assoc]
    rw [hrearr, Nat.add_mul_div_right _ _ hBpos, Nat.div_eq_of_lt hlow_lt, Nat.zero_add,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hf k hk)]
  -- Helper: unpackDigit on reversed sum recovers bj k at position (C - 1 - k)!
  have hunpack_rev : ∀ (f : Nat → Nat), (∀ k, k < C → f k < B) →
      ∀ k, k < C → unpackDigit B (sumNat (List.range C) (fun t => f t * B ^ (C - 1 - t))) (C - 1 - k) = f k := by
    intro f hf k hk
    have hrev_eq : sumNat (List.range C) (fun t => f t * B ^ (C - 1 - t)) =
        sumNat (List.range C) (fun s => f (C - 1 - s) * B ^ s) := by
      have haux : ∀ (m : Nat) (g : Nat → Nat),
          sumNat (List.range m) g = sumNat (List.range m) (fun s => g (m - 1 - s)) := by
        intro m g; induction m with
        | zero => simp [sumNat]
        | succ m ih =>
          rw [sumNat_range_succ, sumNat_range_shift]
          have h0 : m + 1 - 1 - 0 = m := by omega
          rw [h0, Nat.add_comm]
          congr 1
          rw [ih]
          apply sumNat_congr_mem; intro s hs
          have hs' := List.mem_range.mp hs
          have : m - 1 - s = m + 1 - 1 - (s + 1) := by omega
          rw [this]
      rw [haux C (fun t => f t * B ^ (C - 1 - t))]
      apply sumNat_congr_mem; intro s hs
      have hs' := List.mem_range.mp hs
      have h1 : C - 1 - (C - 1 - s) = s := by omega
      rw [h1]
    rw [hrev_eq]
    have hfk := hunpack_fwd (fun s => f (C - 1 - s)) (fun s hs => hf (C - 1 - s) (by omega)) (C - 1 - k) (by omega)
    have h2 : C - 1 - (C - 1 - k) = k := by omega
    rw [h2] at hfk
    exact hfk
  -- Now prove by induction on us, vs!
  intro us
  induction us with
  | nil =>
    intro vs hlen _
    cases vs with
    | nil => simp [kronDotChunks, listSum]
    | cons _ _ => simp at hlen
  | cons u us ih =>
    intro vs hlen hchunks
    cases vs with
    | nil => simp at hlen
    | cons v vs =>
      simp only [List.length_cons] at hlen ⊢
      have hlen_tail : us.length = vs.length := by omega
      -- Apply head chunk (idx = 0)
      rcases hchunks 0 (by simp) with ⟨a0, b0, ha0, hb0, hu0, hv0⟩
      simp only [List.getD_cons_zero] at hu0 hv0
      have hhead := h1chunk u v a0 b0 ha0 hb0 hu0 hv0
      have htail := ih vs hlen_tail (fun idx hidx => by
        rcases hchunks (idx + 1) (by simp; omega) with ⟨ai, bj, hai, hbj, hui, hvj⟩
        simp only [List.getD_cons_succ] at hui hvj
        exact ⟨ai, bj, hai, hbj, hui, hvj⟩)
      -- Split range ((us.length + 1) * C) = range C ++ range (us.length * C) shifted by C!
      have hls_split : ∀ (f : Nat → Int),
          listSum (List.range ((us.length + 1) * C)) f =
          listSum (List.range C) f + listSum (List.range (us.length * C)) (fun k => f (C + k)) := by
        intro f
        have hlen_eq : (us.length + 1) * C = C + us.length * C := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
        rw [hlen_eq]
        have haux : ∀ (a b : Nat) (g : Nat → Int),
            listSum (List.range (a + b)) g = listSum (List.range a) g + listSum (List.range b) (fun t => g (a + t)) := by
          intro a b g; induction b with
          | zero => simp [listSum]
          | succ b ihb =>
            have h1 : a + (b + 1) = (a + b) + 1 := by omega
            have happ : ∀ (l1 l2 : List Nat), listSum (l1 ++ l2) g = listSum l1 g + listSum l2 g := by
              intro l1 l2; induction l1 with
              | nil => simp [listSum]
              | cons x xs ih1 => simp only [List.cons_append, listSum]; rw [ih1]; omega
            rw [h1, List.range_succ, happ, ihb, List.range_succ]
            have happ2 : ∀ (l1 l2 : List Nat) (h : Nat → Int), listSum (l1 ++ l2) h = listSum l1 h + listSum l2 h := by
              intro l1 l2 h; induction l1 with
              | nil => simp [listSum]
              | cons x xs ih1 => simp only [List.cons_append, listSum]; rw [ih1]; omega
            rw [happ2]; simp [listSum]; omega
        exact haux C (us.length * C) f
      -- Simplify kronDotChunks on u :: us, v :: vs
      simp only [kronDotChunks]
      rw [kronDotChunks_acc, Int.natCast_add, Nat.zero_add, hhead, htail]
      -- Match the head C terms and tail us.length * C terms!
      rw [hls_split, hls_split, hls_split]
      have hdiv0 : ∀ k, k < C → k / C = 0 ∧ k % C = k := fun k hk =>
        ⟨Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk⟩
      have hdiv_shift : ∀ k, (C + k) / C = k / C + 1 ∧ (C + k) % C = k % C := fun k =>
        ⟨by rw [Nat.add_div_left _ hC, Nat.add_comm], by rw [Nat.add_mod_left]⟩
      have hhead_dot : listSum (List.range C) (fun k => ((a0 k : Int) - (OFF : Int)) * ((b0 k : Int) - (OFF : Int))) =
          listSum (List.range C) (fun k =>
            ((unpackDigit B ((u :: us).getD (k / C) 0) (k % C) : Int) - (OFF : Int)) *
            ((unpackDigit B ((v :: vs).getD (k / C) 0) (C - 1 - k % C) : Int) - (OFF : Int))) := by
        apply listSum_congr; intro k hk
        have hk' := List.mem_range.mp hk
        rcases hdiv0 k hk' with ⟨hd, hm⟩
        rw [hd, hm, List.getD_cons_zero, List.getD_cons_zero, hu0, hv0,
            hunpack_fwd a0 (fun t ht => Nat.lt_of_lt_of_le (ha0 t ht) hOFF) k hk',
            hunpack_rev b0 (fun t ht => Nat.lt_of_lt_of_le (hb0 t ht) hOFF) k hk']
      have hhead_sa : listSum (List.range C) (fun k => (a0 k : Int) - (OFF : Int)) =
          listSum (List.range C) (fun k => (unpackDigit B ((u :: us).getD (k / C) 0) (k % C) : Int) - (OFF : Int)) := by
        apply listSum_congr; intro k hk
        have hk' := List.mem_range.mp hk
        rcases hdiv0 k hk' with ⟨hd, hm⟩
        rw [hd, hm, List.getD_cons_zero, hu0,
            hunpack_fwd a0 (fun t ht => Nat.lt_of_lt_of_le (ha0 t ht) hOFF) k hk']
      have hhead_sb : listSum (List.range C) (fun k => (b0 k : Int) - (OFF : Int)) =
          listSum (List.range C) (fun k => (unpackDigit B ((v :: vs).getD (k / C) 0) (C - 1 - k % C) : Int) - (OFF : Int)) := by
        apply listSum_congr; intro k hk
        have hk' := List.mem_range.mp hk
        rcases hdiv0 k hk' with ⟨hd, hm⟩
        rw [hd, hm, List.getD_cons_zero, hv0,
            hunpack_rev b0 (fun t ht => Nat.lt_of_lt_of_le (hb0 t ht) hOFF) k hk']
      have htail_dot : listSum (List.range (us.length * C)) (fun k =>
            ((unpackDigit B (us.getD (k / C) 0) (k % C) : Int) - (OFF : Int)) *
            ((unpackDigit B (vs.getD (k / C) 0) (C - 1 - k % C) : Int) - (OFF : Int))) =
          listSum (List.range (us.length * C)) (fun k =>
            ((unpackDigit B ((u :: us).getD ((C + k) / C) 0) ((C + k) % C) : Int) - (OFF : Int)) *
            ((unpackDigit B ((v :: vs).getD ((C + k) / C) 0) (C - 1 - (C + k) % C) : Int) - (OFF : Int))) := by
        apply listSum_congr; intro k _
        rcases hdiv_shift k with ⟨hd, hm⟩
        rw [hd, hm, List.getD_cons_succ, List.getD_cons_succ]
      have htail_sa : listSum (List.range (us.length * C)) (fun k =>
            (unpackDigit B (us.getD (k / C) 0) (k % C) : Int) - (OFF : Int)) =
          listSum (List.range (us.length * C)) (fun k =>
            (unpackDigit B ((u :: us).getD ((C + k) / C) 0) ((C + k) % C) : Int) - (OFF : Int)) := by
        apply listSum_congr; intro k _
        rcases hdiv_shift k with ⟨hd, hm⟩
        rw [hd, hm, List.getD_cons_succ]
      have htail_sb : listSum (List.range (us.length * C)) (fun k =>
            (unpackDigit B (vs.getD (k / C) 0) (C - 1 - k % C) : Int) - (OFF : Int)) =
          listSum (List.range (us.length * C)) (fun k =>
            (unpackDigit B ((v :: vs).getD ((C + k) / C) 0) (C - 1 - (C + k) % C) : Int) - (OFF : Int)) := by
        apply listSum_congr; intro k _
        rcases hdiv_shift k with ⟨hd, hm⟩
        rw [hd, hm, List.getD_cons_succ]
      rw [hhead_dot, hhead_sa, hhead_sb, htail_dot, htail_sa, htail_sb]
      have hmul_c : (((us.length + 1) * C : Nat) : Int) * ((OFF : Int) * (OFF : Int)) =
          (C : Int) * ((OFF : Int) * (OFF : Int)) + ((us.length * C : Nat) : Int) * ((OFF : Int) * (OFF : Int)) := by
        have h1 : (us.length + 1) * C = C + us.length * C := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
        rw [h1, Int.natCast_add, Int.add_mul]
      rw [hmul_c]
      simp only [Int.mul_add]
      omega

#print axioms sdd_quad_nonneg
#print axioms cholesky_sdd_psd
#print axioms kronecker_dot_eq
#print axioms verifyChunkPack_sound
#print axioms kronDotChunks_eq_shifted_dot

end FlagAlgebra
