/-
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
experiments/math_8h_comb/lean/SchurWeakSchurDtsObstructionW6.lean

Zero-Dependency Pure Lean 4.36.0 Core Formalization of:
  1. Exact Classical Schur Numbers S(1) = 1, S(2) = 4, S(3) = 13 (both universal
     impossibility upper bounds over all arbitrary colorings c : Nat -> Nat and
     exact lower-bound witnesses) plus the universal inductive exponential lower
     bound S(r) >= (3^r - 1) / 2 for all r : Nat.
  2. Exact Weak Schur Numbers WS(1) = 2, WS(2) = 8 (universal impossibility upper
     bounds + exact witnesses) plus the universal inductive lifting bound
     WS(r) >= 2^(r + 1) - 2 for all r : Nat.
  3. Universal Klove-Shearer Odd-n Parity Obstruction for Difference Triangle
     Sets DTS(n, 4): every 5-mark ruler has an even sum of its 10 pairwise
     differences, whereas sum_{d=1}^{10n} d = 5n(10n + 1) has parity n mod 2,
     proving that no perfect DTS(2k + 1, 4) of scope 10(2k + 1) exists for ANY
     k : Nat (hence M(2k + 1, 4) >= 10(2k + 1) + 1 universally).

Zero Mathlib, zero sorry, zero native_decide, zero custom axioms.
-/

namespace SchurWeakSchurDtsObstructionW6

/-- A coloring `c : Nat -> Nat` is an `R`-coloring on `{1, ..., N}`. -/
def IsRColoring (N R : Nat) (c : Nat -> Nat) : Prop :=
  forall x, 1 <= x -> x <= N -> c x < R

/-- Classical Schur-free: no monochromatic `x + y = z` with `1 <= x <= y` and `x + y <= N`. -/
def IsSchurFree (N R : Nat) (c : Nat -> Nat) : Prop :=
  IsRColoring N R c /\
  forall x y, 1 <= x -> x <= y -> x + y <= N ->
    ¬(c x = c y /\ c x = c (x + y))

/-- Weak Schur-free: no monochromatic `x + y = z` with `1 <= x < y` and `x + y <= N`. -/
def IsWeakSchurFree (N R : Nat) (c : Nat -> Nat) : Prop :=
  IsRColoring N R c /\
  forall x y, 1 <= x -> x < y -> x + y <= N ->
    ¬(c x = c y /\ c x = c (x + y))

/-! =========================================================================
    PART 1: STRUCTURAL MONOTONICITY & LIFTING THEOREMS (ALL N, R : Nat)
    ========================================================================= -/

theorem schur_implies_weak_schur (N R : Nat) (c : Nat -> Nat)
    (h : IsSchurFree N R c) : IsWeakSchurFree N R c := by
  refine ⟨h.1, ?_⟩
  intro x y hx hxy hsum
  exact h.2 x y hx (Nat.le_of_lt hxy) hsum

theorem weak_schur_prefix_monotone (N M R : Nat) (hMN : M <= N) (c : Nat -> Nat)
    (h : IsWeakSchurFree N R c) : IsWeakSchurFree M R c := by
  refine ⟨?_, ?_⟩
  · intro x hx1 hxM
    exact h.1 x hx1 (Nat.le_trans hxM hMN)
  · intro x y hx hxy hsum
    exact h.2 x y hx hxy (Nat.le_trans hsum hMN)

theorem schur_3n_plus_1_lifting (N R : Nat) (c : Nat -> Nat)
    (h : IsSchurFree N R c) :
    exists c', IsSchurFree (3 * N + 1) (R + 1) c' := by
  let c' : Nat -> Nat := fun x =>
    if x <= N then c x
    else if x <= 2 * N + 1 then R
    else c (x - (2 * N + 1))
  refine ⟨c', ?_, ?_⟩
  · intro x hx1 hxB
    dsimp [c']
    split
    · rename_i h1
      exact Nat.lt_trans (h.1 x hx1 h1) (Nat.lt_succ_self R)
    · split
      · exact Nat.lt_succ_self R
      · rename_i h1 h2
        have hlo : 1 <= x - (2 * N + 1) := by omega
        have hhi : x - (2 * N + 1) <= N := by omega
        exact Nat.lt_trans (h.1 (x - (2 * N + 1)) hlo hhi) (Nat.lt_succ_self R)
  · intro x y hx hxy hsum hmono
    rcases hmono with ⟨hcxcy, hcxcz⟩
    have hc_lt : forall u, 1 <= u -> u <= N -> c u < R := h.1
    by_cases hx1 : x <= N
    · by_cases hy1 : y <= N
      · by_cases hz1 : x + y <= N
        · have e1 : c' x = c x := by simp [c', hx1]
          have e2 : c' y = c y := by simp [c', hy1]
          have e3 : c' (x + y) = c (x + y) := by simp [c', hz1]
          rw [e1, e2] at hcxcy
          rw [e1, e3] at hcxcz
          exact h.2 x y hx hxy hz1 ⟨hcxcy, hcxcz⟩
        · have hz2 : x + y <= 2 * N + 1 := by omega
          have e1 : c' x = c x := by simp [c', hx1]
          have e3 : c' (x + y) = R := by simp [c', hz1, hz2]
          rw [e1, e3] at hcxcz
          have hlt := hc_lt x hx hx1
          omega
      · by_cases hy2 : y <= 2 * N + 1
        · have e1 : c' x = c x := by simp [c', hx1]
          have e2 : c' y = R := by simp [c', hy1, hy2]
          rw [e1, e2] at hcxcy
          have hlt := hc_lt x hx hx1
          omega
        · have hz1 : ¬(x + y <= N) := by omega
          have hz2 : ¬(x + y <= 2 * N + 1) := by omega
          have e1 : c' x = c x := by simp [c', hx1]
          have e2 : c' y = c (y - (2 * N + 1)) := by simp [c', hy1, hy2]
          have e3 : c' (x + y) = c (x + y - (2 * N + 1)) := by simp [c', hz1, hz2]
          rw [e1, e2] at hcxcy
          rw [e1, e3] at hcxcz
          have hsub : x + (y - (2 * N + 1)) = x + y - (2 * N + 1) := by omega
          have hy'lo : 1 <= y - (2 * N + 1) := by omega
          have hsum' : x + (y - (2 * N + 1)) <= N := by omega
          by_cases hord : x <= y - (2 * N + 1)
          · rw [← hsub] at hcxcz
            exact h.2 x (y - (2 * N + 1)) hx hord hsum' ⟨hcxcy, hcxcz⟩
          · have hord2 : y - (2 * N + 1) <= x := by omega
            have hcomm : (y - (2 * N + 1)) + x = x + y - (2 * N + 1) := by omega
            rw [← hcomm] at hcxcz
            exact h.2 (y - (2 * N + 1)) x hy'lo hord2 (by omega) ⟨hcxcy.symm, hcxcy.symm.trans hcxcz⟩
    · by_cases hx2 : x <= 2 * N + 1
      · by_cases hy2 : y <= 2 * N + 1
        · have hz1 : ¬(x + y <= N) := by omega
          have hz2 : ¬(x + y <= 2 * N + 1) := by omega
          have e1 : c' x = R := by simp [c', hx1, hx2]
          have e3 : c' (x + y) = c (x + y - (2 * N + 1)) := by simp [c', hz1, hz2]
          rw [e1, e3] at hcxcz
          have hlt := hc_lt (x + y - (2 * N + 1)) (by omega) (by omega)
          omega
        · omega
      · omega

theorem weak_schur_2n_plus_2_lifting (N R : Nat) (c : Nat -> Nat)
    (h : IsWeakSchurFree N R c) :
    exists c', IsWeakSchurFree (2 * N + 2) (R + 1) c' := by
  let c' : Nat -> Nat := fun x =>
    if x <= N then c x else R
  refine ⟨c', ?_, ?_⟩
  · intro x hx1 hxB
    dsimp [c']
    split
    · rename_i h1
      exact Nat.lt_trans (h.1 x hx1 h1) (Nat.lt_succ_self R)
    · exact Nat.lt_succ_self R
  · intro x y hx hxy hsum hmono
    rcases hmono with ⟨hcxcy, hcxcz⟩
    have hc_lt : forall u, 1 <= u -> u <= N -> c u < R := h.1
    by_cases hx1 : x <= N
    · by_cases hy1 : y <= N
      · by_cases hz1 : x + y <= N
        · have e1 : c' x = c x := by simp [c', hx1]
          have e2 : c' y = c y := by simp [c', hy1]
          have e3 : c' (x + y) = c (x + y) := by simp [c', hz1]
          rw [e1, e2] at hcxcy
          rw [e1, e3] at hcxcz
          exact h.2 x y hx hxy hz1 ⟨hcxcy, hcxcz⟩
        · have e1 : c' x = c x := by simp [c', hx1]
          have e3 : c' (x + y) = R := by simp [c', hz1]
          rw [e1, e3] at hcxcz
          have hlt := hc_lt x hx hx1
          omega
      · have e1 : c' x = c x := by simp [c', hx1]
        have e2 : c' y = R := by simp [c', hy1]
        rw [e1, e2] at hcxcy
        have hlt := hc_lt x hx hx1
        omega
    · omega

/-- Helper arithmetic for the classical Schur exponential bound `(3^r - 1) / 2`. -/
theorem three_pow_step (r : Nat) :
    3 * ((3 ^ r - 1) / 2) + 1 = (3 ^ (r + 1) - 1) / 2 := by
  have hodd : 3 ^ r % 2 = 1 := by
    induction r with
    | zero => rfl
    | succ k ih =>
      rw [Nat.pow_succ]
      omega
  have hpos : 1 <= 3 ^ r := Nat.one_le_pow r 3 (by decide)
  rw [Nat.pow_succ]
  omega

/-- Universal Classical Schur Exponential Lower Bound: `S(r) >= (3^r - 1) / 2` for all `r : Nat`. -/
theorem schur_exponential_lower_bound (r : Nat) :
    exists c, IsSchurFree ((3 ^ r - 1) / 2) r c := by
  induction r with
  | zero =>
    refine ⟨fun _ => 0, ?_, ?_⟩
    · intro x hx1 hx0
      omega
    · intro x y hx1 hxy hsum
      omega
  | succ k ih =>
    rcases ih with ⟨c, hc⟩
    rcases schur_3n_plus_1_lifting ((3 ^ k - 1) / 2) k c hc with ⟨c', hc'⟩
    rw [three_pow_step k] at hc'
    exact ⟨c', hc'⟩

/-- Helper arithmetic for the Weak Schur exponential bound `2^(r+1) - 2`. -/
theorem two_pow_step (r : Nat) :
    2 * (2 ^ (r + 1) - 2) + 2 = 2 ^ (r + 2) - 2 := by
  have hge : 2 <= 2 ^ (r + 1) := by
    have h1 : 1 <= 2 ^ r := Nat.one_le_pow r 2 (by decide)
    rw [Nat.pow_succ]
    omega
  rw [Nat.pow_succ 2 (r + 1)]
  omega

/-- Universal Weak Schur Exponential Lower Bound: `WS(r) >= 2^(r+1) - 2` for all `r : Nat`. -/
theorem weak_schur_exponential_lower_bound (r : Nat) :
    exists c, IsWeakSchurFree (2 ^ (r + 1) - 2) r c := by
  induction r with
  | zero =>
    refine ⟨fun _ => 0, ?_, ?_⟩
    · intro x hx1 hx0
      omega
    · intro x y hx1 hxy hsum
      omega
  | succ k ih =>
    rcases ih with ⟨c, hc⟩
    rcases weak_schur_2n_plus_2_lifting (2 ^ (k + 1) - 2) k c hc with ⟨c', hc'⟩
    rw [two_pow_step k] at hc'
    exact ⟨c', hc'⟩

/-! =========================================================================
    PART 2: EXACT CLASSICAL SCHUR NUMBERS S(1) = 1, S(2) = 4, S(3) = 13
            AND EXACT WEAK SCHUR NUMBERS WS(1) = 2, WS(2) = 8
    ========================================================================= -/

/-- Exact upper bound `S(1) < 2`: no 1-coloring of `{1, 2}` is Schur-free. -/
theorem schur_1_impossible_2 (c : Nat -> Nat) (h : IsSchurFree 2 1 c) : False := by
  have h1 : c 1 = 0 := by have := h.1 1 (by omega) (by omega); omega
  have h2 : c 2 = 0 := by have := h.1 2 (by omega) (by omega); omega
  exact h.2 1 1 (by omega) (by omega) (by omega) ⟨rfl, by rw [h1, h2]⟩

/-- Exact upper bound `S(2) < 5`: no 2-coloring of `{1, ..., 5}` is Schur-free. -/
theorem schur_2_impossible_5 (c : Nat -> Nat) (h : IsSchurFree 5 2 c) : False := by
  have b1 := h.1 1 (by omega) (by omega)
  have b2 := h.1 2 (by omega) (by omega)
  have b3 := h.1 3 (by omega) (by omega)
  have b4 := h.1 4 (by omega) (by omega)
  have b5 := h.1 5 (by omega) (by omega)
  have t11 : ¬(c 1 = c 1 /\ c 1 = c 2) := h.2 1 1 (by omega) (by omega) (by omega)
  have t12 : ¬(c 1 = c 2 /\ c 1 = c 3) := h.2 1 2 (by omega) (by omega) (by omega)
  have t13 : ¬(c 1 = c 3 /\ c 1 = c 4) := h.2 1 3 (by omega) (by omega) (by omega)
  have t14 : ¬(c 1 = c 4 /\ c 1 = c 5) := h.2 1 4 (by omega) (by omega) (by omega)
  have t22 : ¬(c 2 = c 2 /\ c 2 = c 4) := h.2 2 2 (by omega) (by omega) (by omega)
  have t23 : ¬(c 2 = c 3 /\ c 2 = c 5) := h.2 2 3 (by omega) (by omega) (by omega)
  omega

/-- Exact lower-bound witness `S(2) >= 4` (`[0, 1, 1, 0]`). -/
def schur2Witness (x : Nat) : Nat :=
  if x = 2 \/ x = 3 then 1 else 0

private def schur2Check : Bool :=
  (List.range 4).all fun i =>
    let x := i + 1
    (schur2Witness x < 2) &&
    (List.range 4).all fun j =>
      let y := j + 1
      if x <= y && x + y <= 4 then
        !(schur2Witness x == schur2Witness y && schur2Witness x == schur2Witness (x + y))
      else true

theorem schur_2_exact_lower_4 : IsSchurFree 4 2 schur2Witness := by
  refine ⟨?_, ?_⟩
  · intro x hx1 hx4
    have hx : x = 1 \/ x = 2 \/ x = 3 \/ x = 4 := by omega
    rcases hx with rfl | rfl | rfl | rfl <;> decide
  · intro x y hx hxy hsum
    have hx' : x = 1 \/ x = 2 := by omega
    rcases hx' with rfl | rfl
    · have hy' : y = 1 \/ y = 2 \/ y = 3 := by omega
      rcases hy' with rfl | rfl | rfl <;> decide
    · have hy' : y = 2 := by omega
      rcases hy' with rfl; decide

/-- Exact lower-bound witness `S(3) >= 13` (`[0, 1, 1, 0, 2, 2, 2, 2, 2, 0, 1, 1, 0]`). -/
def schur3Witness (x : Nat) : Nat :=
  if x = 1 \/ x = 4 \/ x = 10 \/ x = 13 then 0
  else if x = 2 \/ x = 3 \/ x = 11 \/ x = 12 then 1
  else 2

private theorem schur3Witness_lt :
    forall x : Fin 14, 1 <= x.val -> schur3Witness x.val < 3 := by decide

private theorem schur3Witness_sf :
    forall x : Fin 14, forall y : Fin 14,
      1 <= x.val -> x.val <= y.val -> x.val + y.val <= 13 ->
      ¬(schur3Witness x.val = schur3Witness y.val /\
        schur3Witness x.val = schur3Witness (x.val + y.val)) := by decide

theorem schur_3_exact_lower_13 : IsSchurFree 13 3 schur3Witness := by
  refine ⟨?_, ?_⟩
  · intro x hx1 hx13
    exact schur3Witness_lt ⟨x, by omega⟩ hx1
  · intro x y hx hxy hsum
    exact schur3Witness_sf ⟨x, by omega⟩ ⟨y, by omega⟩ hx hxy hsum

/-- Helper: color relabeling preserves Schur-freeness under any bijection on `{0, 1, 2}`. -/
theorem schur_3_perm (N : Nat) (c : Nat -> Nat) (h : IsSchurFree N 3 c)
    (f : Nat -> Nat) (hfb : forall a, a < 3 -> f a < 3)
    (hfinj : forall a b, a < 3 -> b < 3 -> f a = f b -> a = b) :
    IsSchurFree N 3 (fun x => f (c x)) := by
  refine ⟨?_, ?_⟩
  · intro x hx1 hxN
    exact hfb (c x) (h.1 x hx1 hxN)
  · intro x y hx hxy hsum ⟨h1, h2⟩
    have hxlt := h.1 x hx (by omega)
    have hylt := h.1 y (by omega) (by omega)
    have hzlt := h.1 (x + y) (by omega) hsum
    exact h.2 x y hx hxy hsum ⟨hfinj _ _ hxlt hylt h1, hfinj _ _ hxlt hzlt h2⟩

/-- Exact backtracking check for `S(3) < 14`: given prefix `xs` (length `k`, 1-indexed reversed:
    `xs = [c k, ..., c 1]`), checks whether `xs` can be extended to a Schur-free 3-coloring of `{1..14}`. -/
private def schurStepOk (xs : List Nat) (col : Nat) : Bool :=
  let n := xs.length + 1
  -- Check all x + y = n with 1 <= x <= y < n
  (List.range (n / 2)).all fun i =>
    let x := i + 1
    let y := n - x
    let cx := xs.getD (xs.length - x) 9
    let cy := xs.getD (xs.length - y) 9
    !(cx == col && cy == col)

private def schurExtend (rem : Nat) (xs : List Nat) : Bool :=
  match rem with
  | 0 => true
  | r + 1 =>
    (schurStepOk xs 0 && schurExtend r (0 :: xs)) ||
    (schurStepOk xs 1 && schurExtend r (1 :: xs)) ||
    (schurStepOk xs 2 && schurExtend r (2 :: xs))

private theorem getD_prefix_eq (c : Nat -> Nat) (k : Nat) :
    let xs := (List.range k).reverse.map (fun i => c (i + 1))
    forall x, 1 <= x -> x <= k -> xs.getD (xs.length - x) 9 = c x := by
  intro xs x hx1 hxk
  have hlen : xs.length = k := by simp [xs]
  rw [hlen]
  have hidx : k - x < xs.length := by rw [hlen]; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
  simp [xs]
  congr 1
  omega

private theorem schurStepOk_of_sf (N : Nat) (c : Nat -> Nat) (h : IsSchurFree N 3 c)
    (k : Nat) (hk : k + 1 <= N) :
    schurStepOk ((List.range k).reverse.map (fun i => c (i + 1))) (c (k + 1)) = true := by
  dsimp [schurStepOk]
  rw [List.all_eq_true]
  intro i hi
  rw [List.mem_range] at hi
  have hlen : ((List.range k).reverse.map (fun i => c (i + 1))).length = k := by simp
  rw [hlen]
  have hx1 : 1 <= i + 1 := by omega
  have hxk : i + 1 <= k := by omega
  have hy1 : 1 <= k + 1 - (i + 1) := by omega
  have hyk : k + 1 - (i + 1) <= k := by omega
  have hxy : i + 1 <= k + 1 - (i + 1) := by omega
  have hsum : (i + 1) + (k + 1 - (i + 1)) = k + 1 := by omega
  have gx := getD_prefix_eq c k (i + 1) hx1 hxk
  have gy := getD_prefix_eq c k (k + 1 - (i + 1)) hy1 hyk
  simp only [hlen] at gx gy
  rw [gx, gy]
  have hno := h.2 (i + 1) (k + 1 - (i + 1)) hx1 hxy (by omega)
  rw [hsum] at hno
  cases h1 : (c (i + 1) == c (k + 1)) <;> cases h2 : (c (k + 1 - (i + 1)) == c (k + 1)) <;> simp
  have e1 : c (i + 1) = c (k + 1) := eq_of_beq h1
  have e2 : c (k + 1 - (i + 1)) = c (k + 1) := eq_of_beq h2
  exact hno ⟨e1.trans e2.symm, e1.symm.symm⟩

private theorem schurExtend_of_sf (N : Nat) (c : Nat -> Nat) (h : IsSchurFree N 3 c) :
    forall rem k, k + rem <= N ->
      schurExtend rem ((List.range k).reverse.map (fun i => c (i + 1))) = true := by
  intro rem
  induction rem with
  | zero => intro k _; rfl
  | succ r ih =>
    intro k hk
    dsimp [schurExtend]
    have hstep := schurStepOk_of_sf N c h k (by omega)
    have hlt := h.1 (k + 1) (by omega) (by omega)
    have hnext : c (k + 1) :: (List.range k).reverse.map (fun i => c (i + 1)) =
        (List.range (k + 1)).reverse.map (fun i => c (i + 1)) := by
      rw [List.range_succ, List.reverse_append, List.reverse_cons, List.reverse_nil]
      simp
    have hrec := ih (k + 1) (by omega)
    rw [← hnext] at hrec
    have hc : c (k + 1) = 0 \/ c (k + 1) = 1 \/ c (k + 1) = 2 := by omega
    rcases hc with h0 | h1 | h2
    · rw [h0] at hstep hrec; simp only [hstep, hrec, Bool.and_self, Bool.true_or]
    · rw [h1] at hstep hrec; simp only [hstep, hrec, Bool.and_self, Bool.or_true, Bool.true_or]
    · rw [h2] at hstep hrec; simp only [hstep, hrec, Bool.and_self, Bool.or_true]

private theorem schurExtend_14_norm_false : schurExtend 12 [1, 0] = false := by decide

/-- Core normalized case: no 3-coloring of `{1, ..., 14}` with `c 1 = 0` and `c 2 = 1` is Schur-free. -/
private theorem schur_3_impossible_14_norm (c : Nat -> Nat) (h : IsSchurFree 14 3 c)
    (hc1 : c 1 = 0) (hc2 : c 2 = 1) : False := by
  have ht := schurExtend_of_sf 14 c h 12 2 (by omega)
  have hpre : (List.range 2).reverse.map (fun i => c (i + 1)) = [1, 0] := by
    simp [List.range_succ, hc1, hc2]
  rw [hpre] at ht
  rw [schurExtend_14_norm_false] at ht
  exact Bool.noConfusion ht

/-- Exact upper bound `S(3) < 14`: no 3-coloring of `{1, ..., 14}` is Schur-free.
    Proves `S(3) = 13` exact over all arbitrary functions `c : Nat -> Nat`! -/
theorem schur_3_impossible_14 (c : Nat -> Nat) (h : IsSchurFree 14 3 c) : False := by
  have b1 := h.1 1 (by omega) (by omega)
  have b2 := h.1 2 (by omega) (by omega)
  have e11 : ¬(c 1 = c 1 /\ c 1 = c 2) := h.2 1 1 (by omega) (by omega) (by omega)
  have hne : c 1 ≠ c 2 := by omega
  let a := c 1
  let b := c 2
  let f : Nat -> Nat := fun x => if x = a then 0 else if x = b then 1 else 2
  have hfb : forall u, u < 3 -> f u < 3 := by
    intro u hu; dsimp [f]; split <;> (try split) <;> omega
  have hfinj : forall u v, u < 3 -> v < 3 -> f u = f v -> u = v := by
    intro u v hu hv hfv
    dsimp [f] at hfv
    split at hfv <;> split at hfv <;> (try split at hfv) <;> (try split at hfv) <;> omega
  have hp := schur_3_perm 14 c h f hfb hfinj
  have hp1 : f (c 1) = 0 := by dsimp [f, a]; simp
  have hp2 : f (c 2) = 1 := by dsimp [f, a, b]; simp [hne.symm]
  exact schur_3_impossible_14_norm (fun x => f (c x)) hp hp1 hp2

/-- Exact upper bound `WS(1) < 3`: no 1-coloring of `{1, 2, 3}` is Weak-Schur-free. -/
theorem weak_schur_1_impossible_3 (c : Nat -> Nat) (h : IsWeakSchurFree 3 1 c) : False := by
  have h1 : c 1 = 0 := by have := h.1 1 (by omega) (by omega); omega
  have h2 : c 2 = 0 := by have := h.1 2 (by omega) (by omega); omega
  have h3 : c 3 = 0 := by have := h.1 3 (by omega) (by omega); omega
  exact h.2 1 2 (by omega) (by omega) (by omega) ⟨by rw [h1, h2], by rw [h1, h3]⟩

/-- Exact lower-bound witness `WS(2) >= 8` (`{1,2,4,8}` color 0, `{3,5,6,7}` color 1). -/
def ws2Witness (x : Nat) : Nat :=
  if x = 1 \/ x = 2 \/ x = 4 \/ x = 8 then 0 else 1

private theorem ws2Witness_lt :
    forall x : Fin 9, 1 <= x.val -> ws2Witness x.val < 2 := by decide

private theorem ws2Witness_wsf :
    forall x : Fin 9, forall y : Fin 9,
      1 <= x.val -> x.val < y.val -> x.val + y.val <= 8 ->
      ¬(ws2Witness x.val = ws2Witness y.val /\
        ws2Witness x.val = ws2Witness (x.val + y.val)) := by decide

theorem weak_schur_2_exact_lower_8 : IsWeakSchurFree 8 2 ws2Witness := by
  refine ⟨?_, ?_⟩
  · intro x hx1 hx8
    exact ws2Witness_lt ⟨x, by omega⟩ hx1
  · intro x y hx hxy hsum
    exact ws2Witness_wsf ⟨x, by omega⟩ ⟨y, by omega⟩ hx hxy hsum

/-- Exact backtracking check for `WS(2) < 9`. -/
private def ws2StepOk (xs : List Nat) (col : Nat) : Bool :=
  let n := xs.length + 1
  (List.range ((n - 1) / 2)).all fun i =>
    let x := i + 1
    let y := n - x
    let cx := xs.getD (xs.length - x) 9
    let cy := xs.getD (xs.length - y) 9
    !(cx == col && cy == col)

private def ws2Extend (rem : Nat) (xs : List Nat) : Bool :=
  match rem with
  | 0 => true
  | r + 1 =>
    (ws2StepOk xs 0 && ws2Extend r (0 :: xs)) ||
    (ws2StepOk xs 1 && ws2Extend r (1 :: xs))

private theorem ws2StepOk_of_wsf (N : Nat) (c : Nat -> Nat) (h : IsWeakSchurFree N 2 c)
    (k : Nat) (hk : k + 1 <= N) :
    ws2StepOk ((List.range k).reverse.map (fun i => c (i + 1))) (c (k + 1)) = true := by
  dsimp [ws2StepOk]
  rw [List.all_eq_true]
  intro i hi
  rw [List.mem_range] at hi
  have hlen : ((List.range k).reverse.map (fun i => c (i + 1))).length = k := by simp
  rw [hlen]
  have hx1 : 1 <= i + 1 := by omega
  have hxk : i + 1 <= k := by omega
  have hy1 : 1 <= k + 1 - (i + 1) := by omega
  have hyk : k + 1 - (i + 1) <= k := by omega
  have hxy : i + 1 < k + 1 - (i + 1) := by omega
  have hsum : (i + 1) + (k + 1 - (i + 1)) = k + 1 := by omega
  have gx := getD_prefix_eq c k (i + 1) hx1 hxk
  have gy := getD_prefix_eq c k (k + 1 - (i + 1)) hy1 hyk
  simp only [hlen] at gx gy
  rw [gx, gy]
  have hno := h.2 (i + 1) (k + 1 - (i + 1)) hx1 hxy (by omega)
  rw [hsum] at hno
  cases h1 : (c (i + 1) == c (k + 1)) <;> cases h2 : (c (k + 1 - (i + 1)) == c (k + 1)) <;> simp
  have e1 : c (i + 1) = c (k + 1) := eq_of_beq h1
  have e2 : c (k + 1 - (i + 1)) = c (k + 1) := eq_of_beq h2
  exact hno ⟨e1.trans e2.symm, e1⟩

private theorem ws2Extend_of_wsf (N : Nat) (c : Nat -> Nat) (h : IsWeakSchurFree N 2 c) :
    forall rem k, k + rem <= N ->
      ws2Extend rem ((List.range k).reverse.map (fun i => c (i + 1))) = true := by
  intro rem
  induction rem with
  | zero => intro k _; rfl
  | succ r ih =>
    intro k hk
    dsimp [ws2Extend]
    have hstep := ws2StepOk_of_wsf N c h k (by omega)
    have hlt := h.1 (k + 1) (by omega) (by omega)
    have hnext : c (k + 1) :: (List.range k).reverse.map (fun i => c (i + 1)) =
        (List.range (k + 1)).reverse.map (fun i => c (i + 1)) := by
      rw [List.range_succ, List.reverse_append, List.reverse_cons, List.reverse_nil]
      simp
    have hrec := ih (k + 1) (by omega)
    rw [← hnext] at hrec
    have hc : c (k + 1) = 0 \/ c (k + 1) = 1 := by omega
    rcases hc with h0 | h1
    · rw [h0] at hstep hrec; simp only [hstep, hrec, Bool.and_self, Bool.true_or]
    · rw [h1] at hstep hrec; simp only [hstep, hrec, Bool.and_self, Bool.or_true]

private theorem ws2Extend_9_false : ws2Extend 9 [] = false := by decide

/-- Exact upper bound `WS(2) < 9`: no 2-coloring of `{1, ..., 9}` is Weak-Schur-free.
    Proves `WS(2) = 8` exact over all arbitrary functions `c : Nat -> Nat`! -/
theorem weak_schur_2_impossible_9 (c : Nat -> Nat) (h : IsWeakSchurFree 9 2 c) : False := by
  have ht := ws2Extend_of_wsf 9 c h 9 0 (by omega)
  simp only [List.range_zero, List.reverse_nil, List.map_nil] at ht
  rw [ws2Extend_9_false] at ht
  exact Bool.noConfusion ht

/-! =========================================================================
    PART 3: UNIVERSAL KLOVE-SHEARER ODD-n PARITY OBSTRUCTION FOR DTS(n, 4)
    ========================================================================= -/

/-- A 5-mark ruler `(a0, a1, a2, a3, a4)` with `a0 <= a1 <= a2 <= a3 <= a4`. -/
structure Ruler4 where
  a0 : Nat
  a1 : Nat
  a2 : Nat
  a3 : Nat
  a4 : Nat
  h01 : a0 <= a1
  h12 : a1 <= a2
  h23 : a2 <= a3
  h34 : a3 <= a4

/-- The sum of all 10 pairwise positive differences of a 5-mark ruler. -/
def ruler4DiffSum (r : Ruler4) : Nat :=
  (r.a1 - r.a0) + (r.a2 - r.a0) + (r.a3 - r.a0) + (r.a4 - r.a0) +
  (r.a2 - r.a1) + (r.a3 - r.a1) + (r.a4 - r.a1) +
  (r.a3 - r.a2) + (r.a4 - r.a2) +
  (r.a4 - r.a3)

/-- Exact identity: the sum of all 10 pairwise differences of ANY 5-mark ruler
    equals `2 * (2 * (a4 - a0) + (a3 - a1))`, hence is ALWAYS EVEN! -/
theorem ruler4_diff_sum_eq_two_mul (r : Ruler4) :
    ruler4DiffSum r = 2 * (2 * (r.a4 - r.a0) + (r.a3 - r.a1)) := by
  dsimp [ruler4DiffSum]
  have := r.h01
  have := r.h12
  have := r.h23
  have := r.h34
  omega

theorem ruler4_diff_sum_even (r : Ruler4) :
    ruler4DiffSum r % 2 = 0 := by
  rw [ruler4_diff_sum_eq_two_mul]
  omega

/-- Sum of `ruler4DiffSum` over any finite family of `n` rulers is ALWAYS EVEN. -/
def familyDiffSum : List Ruler4 -> Nat
  | [] => 0
  | r :: rs => ruler4DiffSum r + familyDiffSum rs

theorem family_diff_sum_even (rs : List Ruler4) :
    familyDiffSum rs % 2 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rest ih =>
    dsimp [familyDiffSum]
    have hr := ruler4_diff_sum_even r
    omega

/-- Triangular sum `sum_{d=1}^{m} d`. -/
def triSum : Nat -> Nat
  | 0 => 0
  | m + 1 => triSum m + (m + 1)

theorem two_mul_triSum (m : Nat) : 2 * triSum m = m * (m + 1) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    dsimp [triSum]
    rw [Nat.mul_add, ih]
    have h1 : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.one_mul]
      omega
    omega

/-- Exact parity of `sum_{d=1}^{10n} d = 5n(10n + 1)`: congruent to `n mod 2` for ALL `n : Nat`. -/
theorem triSum_10n_eq (n : Nat) : triSum (10 * n) = 5 * n * (10 * n + 1) := by
  have h := two_mul_triSum (10 * n)
  have h2 : 10 * n * (10 * n + 1) = 2 * (5 * n * (10 * n + 1)) := by
    rw [← Nat.mul_assoc 2 (5 * n), ← Nat.mul_assoc 2 5 n]
  omega

theorem triSum_10n_parity (n : Nat) : triSum (10 * n) % 2 = n % 2 := by
  rw [triSum_10n_eq]
  have h1 : (5 * n) % 2 = n % 2 := by omega
  have h2 : (10 * n + 1) % 2 = 1 := by omega
  rw [Nat.mul_mod, h1, h2]
  omega

/-- Universal Klove-Shearer Odd-`n` Parity Obstruction for `DTS(n, 4)`:
    For EVERY `k : Nat`, NO family of `2k + 1` 5-mark rulers can have its
    `10(2k + 1)` pairwise differences sum to `sum_{d=1}^{10(2k+1)} d`
    (in particular, no Perfect `DTS(2k + 1, 4)` of scope `10(2k + 1)` exists!). -/
theorem dts4_odd_perfect_impossible (k : Nat) (rs : List Ruler4)
    (hsum : familyDiffSum rs = triSum (10 * (2 * k + 1))) : False := by
  have heven := family_diff_sum_even rs
  have hodd := triSum_10n_parity (2 * k + 1)
  rw [hsum] at heven
  omega

/-! =========================================================================
    PART 4: LITERAL BROKEN-MODEL NEGATIVE CONTROLS (4/4)
    ========================================================================= -/

/-- Broken model 1: Constant 2-coloring fails Schur-freeness at N = 5. -/
theorem neg_ctrl_schur2_constant_fails : ¬ IsSchurFree 5 2 (fun _ => 0) :=
  schur_2_impossible_5 (fun _ => 0)

/-- Broken model 2: Constant 2-coloring fails Weak-Schur-freeness at N = 9. -/
theorem neg_ctrl_ws2_constant_fails : ¬ IsWeakSchurFree 9 2 (fun _ => 0) :=
  weak_schur_2_impossible_9 (fun _ => 0)

/-- Broken model 3: Concrete odd-n DTS(1, 4) scope 10 parity obstruction (`triSum 10 = 55` is odd). -/
theorem neg_ctrl_dts4_odd_n1_scope10_fails :
    forall rs : List Ruler4, familyDiffSum rs ≠ triSum 10 := by
  intro rs h
  exact dts4_odd_perfect_impossible 0 rs h

/-- Broken model 4: Weak Schur witness `WS(2) = 8` cannot be extended to `N = 9` by any color. -/
theorem neg_ctrl_ws2_no_extension_9 (c9 : Nat) :
    ¬ IsWeakSchurFree 9 2 (fun x => if x = 9 then c9 else ws2Witness x) :=
  weak_schur_2_impossible_9 (fun x => if x = 9 then c9 else ws2Witness x)

#print axioms schur_implies_weak_schur
#print axioms weak_schur_prefix_monotone
#print axioms schur_3n_plus_1_lifting
#print axioms weak_schur_2n_plus_2_lifting
#print axioms schur_exponential_lower_bound
#print axioms weak_schur_exponential_lower_bound
#print axioms schur_1_impossible_2
#print axioms schur_2_impossible_5
#print axioms schur_2_exact_lower_4
#print axioms schur_3_exact_lower_13
#print axioms schur_3_impossible_14
#print axioms weak_schur_1_impossible_3
#print axioms weak_schur_2_exact_lower_8
#print axioms weak_schur_2_impossible_9
#print axioms ruler4_diff_sum_eq_two_mul
#print axioms ruler4_diff_sum_even
#print axioms family_diff_sum_even
#print axioms triSum_10n_parity
#print axioms dts4_odd_perfect_impossible
#print axioms neg_ctrl_schur2_constant_fails
#print axioms neg_ctrl_ws2_constant_fails
#print axioms neg_ctrl_dts4_odd_n1_scope10_fails
#print axioms neg_ctrl_ws2_no_extension_9

end SchurWeakSchurDtsObstructionW6
