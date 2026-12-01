-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
-- proofs/Matmul4x4CliffAndCoreLaw.lean
-- Formal Lean 4 proofs (zero Mathlib, zero sorry, zero native_decide, standard core axioms only) for:
--   1. Exactness of degree-1 column elimination (unit_prop_col_deg1_exact)
--   2. Exactness of degree-2 column contraction / row XOR (equiv_merge_col_deg2_exact)
--   3. Mod-4 +-aligned flip lift preservation (mod4_pm_aligned_flip_preserves_lift)
--   4. Contrapositive: 1-flip LIFTS -> BLOCKED cliff forces partial mod-4 sign conflict
--      (flip_cliff_forces_partial_sign_conflict)
--   5. Disjoint-support merge lift preservation & contrapositive merge-cliff sign-conflict law
--      (disjoint_merge_preserves_lift_if_aligned, merge_cliff_forces_sign_conflict)
--   6. Two broken-model negative controls
--      (neg_ctrl_deg2_drop_loses_unsat, neg_ctrl_partial_sign_conflict_blocks_merge)

namespace Matmul4x4CliffAndCoreLaw

/-! ### Part 1: Exactness of Degree-1 & Degree-2 Column Contraction over F_2 (`Bool` / `xor`) -/

def xorRow : {m : Nat} → (Fin m → Bool) → (Fin m → Bool) → Bool
  | 0, _, _ => false
  | m + 1, r, x =>
    xor (xorRow (fun i : Fin m => r i.castSucc) (fun i : Fin m => x i.castSucc))
        (and (r (Fin.last m)) (x (Fin.last m)))

private theorem xorRow_update {m : Nat} (r x : Fin m → Bool) (c : Fin m) (b : Bool) :
    xorRow r (fun j => if j = c then b else x j) =
      xor (xorRow r x) (xor (and (r c) (x c)) (and (r c) b)) := by
  induction m with
  | zero => exact Fin.elim0 c
  | succ k ih =>
    unfold xorRow
    refine Fin.lastCases ?_ ?_ c
    · have hcast : (fun i : Fin k => if i.castSucc = Fin.last k then b else x i.castSucc) =
                   (fun i : Fin k => x i.castSucc) := by
        funext i
        have hne : i.castSucc ≠ Fin.last k := fun h => Nat.ne_of_lt i.isLt (congrArg Fin.val h)
        simp [hne]
      rw [hcast]
      simp only [↓reduceIte]
      cases xorRow (fun i : Fin k => r i.castSucc) (fun i : Fin k => x i.castSucc) <;>
        cases r (Fin.last k) <;> cases x (Fin.last k) <;> cases b <;> rfl
    · intro c0
      have hne : Fin.last k ≠ c0.castSucc := fun h => Nat.ne_of_lt c0.isLt (congrArg Fin.val h).symm
      have hcast : (fun i : Fin k => if i.castSucc = c0.castSucc then b else x i.castSucc) =
                   (fun i : Fin k => if i = c0 then b else x i.castSucc) := by
        funext i
        by_cases h : i = c0
        · subst h; simp
        · have h2 : i.castSucc ≠ c0.castSucc := fun heq => h (Fin.castSucc_inj.mp heq)
          simp [h, h2]
      rw [hcast, ih (fun i => r i.castSucc) (fun i => x i.castSucc) c0]
      simp only [hne, ↓reduceIte]
      cases xorRow (fun i : Fin k => r i.castSucc) (fun i : Fin k => x i.castSucc) <;>
        cases r c0.castSucc <;> cases x c0.castSucc <;> cases b <;>
        cases r (Fin.last k) <;> cases x (Fin.last k) <;> rfl

private theorem xorRow_xor_left {m : Nat} (r1 r2 x : Fin m → Bool) :
    xorRow (fun j => xor (r1 j) (r2 j)) x = xor (xorRow r1 x) (xorRow r2 x) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    unfold xorRow
    dsimp only
    rw [ih (fun i => r1 i.castSucc) (fun i => r2 i.castSucc) (fun i => x i.castSucc)]
    cases xorRow (fun i : Fin k => r1 i.castSucc) (fun i : Fin k => x i.castSucc) <;>
      cases xorRow (fun i : Fin k => r2 i.castSucc) (fun i : Fin k => x i.castSucc) <;>
      cases r1 (Fin.last k) <;> cases r2 (Fin.last k) <;> cases x (Fin.last k) <;> rfl

/-- Theorem 1: Eliminating a row r0 that contains a degree-1 column c (M r0 c = true,
    and M r c = false for all r ≠ r0) preserves satisfiability exactly over F_2. -/
theorem unit_prop_col_deg1_exact {n m : Nat}
    (M : Fin n → Fin m → Bool) (rhs : Fin n → Bool)
    (r0 : Fin n) (c : Fin m)
    (h_one : M r0 c = true)
    (h_deg1 : ∀ r : Fin n, r ≠ r0 → M r c = false) :
    (∃ x : Fin m → Bool, ∀ r : Fin n, xorRow (M r) x = rhs r) ↔
    (∃ x : Fin m → Bool, ∀ r : Fin n, r ≠ r0 → xorRow (M r) x = rhs r) := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, fun r _ => hx r⟩
  · rintro ⟨x, hx⟩
    let b : Bool := xor (x c) (xor (xorRow (M r0) x) (rhs r0))
    refine ⟨fun j => if j = c then b else x j, fun r => ?_⟩
    rw [xorRow_update]
    by_cases hr : r = r0
    · subst hr
      rw [h_one]
      dsimp only [b]
      cases x c <;> cases xorRow (M r) x <;> cases rhs r <;> rfl
    · rw [h_deg1 r hr]
      simp [hx r hr]

/-- Theorem 2: Contracting a degree-2 column c incident to exactly two distinct rows r0 ≠ r1
    (replacing {r0, r1} by their XOR super-row r0 ⊕ r1, where column c cancels)
    preserves satisfiability exactly over F_2. -/
theorem equiv_merge_col_deg2_exact {n m : Nat}
    (M : Fin n → Fin m → Bool) (rhs : Fin n → Bool)
    (r0 r1 : Fin n) (c : Fin m)
    (h_neq : r0 ≠ r1)
    (h_c0 : M r0 c = true)
    (h_c1 : M r1 c = true)
    (h_deg2 : ∀ r : Fin n, r ≠ r0 → r ≠ r1 → M r c = false) :
    (∃ x : Fin m → Bool, ∀ r : Fin n, xorRow (M r) x = rhs r) ↔
    (∃ x : Fin m → Bool,
      xorRow (fun j => xor (M r0 j) (M r1 j)) x = xor (rhs r0) (rhs r1) ∧
      (∀ r : Fin n, r ≠ r0 → r ≠ r1 → xorRow (M r) x = rhs r)) := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_, fun r _ _ => hx r⟩
    rw [xorRow_xor_left, hx r0, hx r1]
  · rintro ⟨x, hxor, hrest⟩
    let b : Bool := xor (x c) (xor (xorRow (M r0) x) (rhs r0))
    refine ⟨fun j => if j = c then b else x j, fun r => ?_⟩
    rw [xorRow_update]
    by_cases hr0 : r = r0
    · subst hr0
      rw [h_c0]
      dsimp only [b]
      cases x c <;> cases xorRow (M r) x <;> cases rhs r <;> rfl
    · by_cases hr1 : r = r1
      · subst hr1
        rw [h_c1]
        rw [xorRow_xor_left] at hxor
        dsimp only [b]
        generalize h1 : xorRow (M r0) x = a1 at hxor ⊢
        generalize h2 : xorRow (M r) x = a2 at hxor ⊢
        generalize h3 : rhs r0 = b1 at hxor ⊢
        generalize h4 : rhs r = b2 at hxor ⊢
        cases x c <;> cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp_all
      · rw [h_deg2 r hr0 hr1]
        simp [hrest r hr0 hr1]

/-! ### Part 2: Mod-4 Sign-Alignment & Forced Sign-Conflict Cliff Laws (`Fin 4`) -/

abbrev Vec4 (d : Nat) := Fin d → Fin 4

def rank1Sum {d : Nat} (u v w : Vec4 d) (a b c : Fin d) : Fin 4 :=
  u a * v b * w c

private theorem fin4_sub_mod2 : ∀ (x y : Fin 4), (x - y).val % 2 = (x + y).val % 2 := by
  decide

private theorem fin4_flip_eq :
    ∀ (u v1 v2 w1 w2 : Fin 4),
      u * (v1 + v2) * w1 + u * v2 * (w2 - w1) = u * v1 * w1 + u * v2 * w2 := by
  decide

private theorem fin4_flip_neg :
    ∀ (u1 u2 v1 v2 w1 w2 : Fin 4),
      u1 + u2 = 0 →
      u1 * (v1 - v2) * w1 + u2 * v2 * (w2 - w1) = u1 * v1 * w1 + u2 * v2 * w2 := by
  decide

private theorem fin4_prod_neg_r :
    ∀ (v1 v2 w1 w2 : Fin 4), v1 = v2 → w1 + w2 = 0 → v2 * w2 + v1 * w1 = 0 := by
  decide

private theorem fin4_prod_neg_l :
    ∀ (v1 v2 w1 w2 : Fin 4), v1 + v2 = 0 → w1 = w2 → v2 * w2 + v1 * w1 = 0 := by
  decide

private theorem fin4_prod_neg_both :
    ∀ (v1 v2 w1 w2 : Fin 4), v1 + v2 = 0 → w1 + w2 = 0 → v2 * w2 = v1 * w1 := by
  decide

private theorem fin4_merge_pos :
    ∀ (u1 u2 v1 v2 w1 w2 : Fin 4),
      v2 * w2 = v1 * w1 →
      (u1 + u2) * v1 * w1 = u1 * v1 * w1 + u2 * v2 * w2 := by
  decide

private theorem fin4_merge_neg :
    ∀ (u1 u2 v1 v2 w1 w2 : Fin 4),
      v2 * w2 + v1 * w1 = 0 →
      (u1 - u2) * v1 * w1 = u1 * v1 * w1 + u2 * v2 * w2 := by
  decide

/-- Theorem 3: Over Z/4Z (`Fin 4`), if two rank-1 terms share a factor up to global sign
    (U_i = U_j OR U_i = -U_j mod 4), then flipping them along U preserves the exact mod-4
    tensor sum at every coordinate (a, b, c). -/
theorem mod4_pm_aligned_flip_preserves_lift {d : Nat}
    (ui uj vi vj wi wj : Vec4 d)
    (h_align : (∀ a, ui a = uj a) ∨ (∀ a, ui a + uj a = 0)) :
    ∃ (vi' wj' : Vec4 d),
      (∀ b, (vi' b).val % 2 = (vi b + vj b).val % 2) ∧
      (∀ c, (wj' c).val % 2 = (wj c + wi c).val % 2) ∧
      (∀ a b c,
        rank1Sum ui vi' wi a b c + rank1Sum uj vj wj' a b c =
        rank1Sum ui vi wi a b c + rank1Sum uj vj wj a b c) := by
  rcases h_align with h_eq | h_neg
  · refine ⟨fun b => vi b + vj b, fun c => wj c - wi c,
      fun _ => rfl, fun c => fin4_sub_mod2 (wj c) (wi c), fun a b c => ?_⟩
    unfold rank1Sum
    rw [← h_eq a]
    exact fin4_flip_eq (ui a) (vi b) (vj b) (wi c) (wj c)
  · refine ⟨fun b => vi b - vj b, fun c => wj c - wi c,
      fun b => fin4_sub_mod2 (vi b) (vj b), fun c => fin4_sub_mod2 (wj c) (wi c), fun a b c => ?_⟩
    unfold rank1Sum
    exact fin4_flip_neg (ui a) (uj a) (vi b) (vj b) (wi c) (wj c) (h_neg a)

/-- Theorem 4 (Contrapositive Flip-Cliff Law): If a 1-flip move along shared factor U
    turns a mod-4 liftable scheme into a mod-4 blocked scheme (no matching mod-4 lift
    exists for the flipped pair), then EVERY mod-4 lift of the pre-flip scheme must have
    a forced partial mod-4 sign conflict: BOTH U_i ≠ U_j AND U_i ≠ -U_j (mod 4). -/
theorem flip_cliff_forces_partial_sign_conflict {d : Nat}
    (ui uj vi vj wi wj : Vec4 d)
    (h_blocked : ¬ ∃ (vi' wj' : Vec4 d),
      (∀ b, (vi' b).val % 2 = (vi b + vj b).val % 2) ∧
      (∀ c, (wj' c).val % 2 = (wj c + wi c).val % 2) ∧
      (∀ a b c,
        rank1Sum ui vi' wi a b c + rank1Sum uj vj wj' a b c =
        rank1Sum ui vi wi a b c + rank1Sum uj vj wj a b c)) :
    ¬ (∀ a, ui a = uj a) ∧ ¬ (∀ a, ui a + uj a = 0) := by
  constructor
  · intro h_eq
    exact h_blocked (mod4_pm_aligned_flip_preserves_lift ui uj vi vj wi wj (Or.inl h_eq))
  · intro h_neg
    exact h_blocked (mod4_pm_aligned_flip_preserves_lift ui uj vi vj wi wj (Or.inr h_neg))

/-- Theorem 5 (Disjoint-Support Merge Preservation): Over Z/4Z (`Fin 4`), if two terms
    (ui, vi, wi) and (uj, vj, wj) are +-aligned on BOTH V and W, then merging them into
    a single rank-1 term (ui ± uj, vi, wi) preserves the exact mod-4 tensor sum at every
    coordinate (a, b, c) and agrees mod 2 with ui + uj. -/
theorem disjoint_merge_preserves_lift_if_aligned {d : Nat}
    (ui uj vi vj wi wj : Vec4 d)
    (h_v : (∀ b, vi b = vj b) ∨ (∀ b, vi b + vj b = 0))
    (h_w : (∀ c, wi c = wj c) ∨ (∀ c, wi c + wj c = 0)) :
    ∃ (u_m : Vec4 d),
      (∀ a, (u_m a).val % 2 = (ui a + uj a).val % 2) ∧
      (∀ a b c,
        rank1Sum u_m vi wi a b c =
        rank1Sum ui vi wi a b c + rank1Sum uj vj wj a b c) := by
  have h_same_sign :
      (∀ b c, vj b * wj c = vi b * wi c) ∨ (∀ b c, vj b * wj c + vi b * wi c = 0) := by
    rcases h_v with hv_eq | hv_neg <;> rcases h_w with hw_eq | hw_neg
    · left; intro b c; rw [← hv_eq b, ← hw_eq c]
    · right; intro b c; exact fin4_prod_neg_r (vi b) (vj b) (wi c) (wj c) (hv_eq b) (hw_neg c)
    · right; intro b c; exact fin4_prod_neg_l (vi b) (vj b) (wi c) (wj c) (hv_neg b) (hw_eq c)
    · left; intro b c; exact fin4_prod_neg_both (vi b) (vj b) (wi c) (wj c) (hv_neg b) (hw_neg c)
  rcases h_same_sign with hpos | hneg
  · refine ⟨fun a => ui a + uj a, fun _ => rfl, fun a b c => ?_⟩
    unfold rank1Sum
    exact fin4_merge_pos (ui a) (uj a) (vi b) (vj b) (wi c) (wj c) (hpos b c)
  · refine ⟨fun a => ui a - uj a, fun a => fin4_sub_mod2 (ui a) (uj a), fun a b c => ?_⟩
    unfold rank1Sum
    exact fin4_merge_neg (ui a) (uj a) (vi b) (vj b) (wi c) (wj c) (hneg b c)

/-- Theorem 6 (Contrapositive Merge-Cliff Law — matches Step 3 empirical cliffs):
    If merging two terms (t, j) into one rank-1 term destroys mod-4 liftability,
    then EVERY mod-4 lift of the pre-merge scheme must fail +-alignment on V OR W. -/
theorem merge_cliff_forces_sign_conflict {d : Nat}
    (ui uj vi vj wi wj : Vec4 d)
    (h_blocked : ¬ ∃ (u_m : Vec4 d),
      (∀ a, (u_m a).val % 2 = (ui a + uj a).val % 2) ∧
      (∀ a b c,
        rank1Sum u_m vi wi a b c =
        rank1Sum ui vi wi a b c + rank1Sum uj vj wj a b c)) :
    ¬ (((∀ b, vi b = vj b) ∨ (∀ b, vi b + vj b = 0)) ∧
       ((∀ c, wi c = wj c) ∨ (∀ c, wi c + wj c = 0))) := by
  rintro ⟨hv, hw⟩
  exact h_blocked (disjoint_merge_preserves_lift_if_aligned ui uj vi vj wi wj hv hw)

/-! ### Part 3: Broken-Model Negative Controls -/

/-- Negative Control 1: Dropping a degree-2 row instead of XOR-merging it is UNSOUND
    (it turns an UNSAT system {x0 = 0, x0 = 1} into a SAT system {x0 = 0}). -/
theorem neg_ctrl_deg2_drop_loses_unsat :
    let M : Fin 2 → Fin 1 → Bool := fun _ _ => true
    let rhs : Fin 2 → Bool := fun r => if r.val = 0 then false else true
    (¬ ∃ x : Fin 1 → Bool, ∀ r : Fin 2, xorRow (M r) x = rhs r) ∧
    (∃ x : Fin 1 → Bool, xorRow (M ⟨0, by decide⟩) x = rhs ⟨0, by decide⟩) := by
  constructor
  · rintro ⟨x, hx⟩
    have h0 : xorRow (fun _ : Fin 1 => true) x = false := hx ⟨0, by decide⟩
    have h1 : xorRow (fun _ : Fin 1 => true) x = true := hx ⟨1, by decide⟩
    exact Bool.false_ne_true (h0.symm.trans h1)
  · exact ⟨fun _ => false, by decide⟩

private theorem fin4_ne_1_and_3 : ∀ (x : Fin 4), ¬ (x * 1 * 1 = 1 ∧ x * 1 * 1 = 3) := by
  decide

/-- Negative Control 2: Partial mod-4 sign conflict (W_i = (1, 1), W_j = (1, 3), which
    agree mod 2 as (1, 1)) genuinely blocks any single-term merge (u_m, V, W_i) over Fin 4. -/
theorem neg_ctrl_partial_sign_conflict_blocks_merge :
    let ui : Vec4 2 := fun a => if a.val = 0 then 1 else 0
    let uj : Vec4 2 := fun a => if a.val = 1 then 1 else 0
    let vi : Vec4 2 := fun _ => 1
    let vj : Vec4 2 := fun _ => 1
    let wi : Vec4 2 := fun _ => 1
    let wj : Vec4 2 := fun c => if c.val = 0 then 1 else 3
    (∀ c, (wi c).val % 2 = (wj c).val % 2) ∧
    ¬ ∃ (u_m : Vec4 2),
      ∀ a b c, rank1Sum u_m vi wi a b c =
        rank1Sum ui vi wi a b c + rank1Sum uj vj wj a b c := by
  refine ⟨by decide, ?_⟩
  · rintro ⟨u_m, hu⟩
    have h0 : u_m ⟨1, by decide⟩ * 1 * 1 = 1 := hu ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
    have h1 : u_m ⟨1, by decide⟩ * 1 * 1 = 3 := hu ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩
    exact fin4_ne_1_and_3 (u_m ⟨1, by decide⟩) ⟨h0, h1⟩

#print axioms unit_prop_col_deg1_exact
#print axioms equiv_merge_col_deg2_exact
#print axioms mod4_pm_aligned_flip_preserves_lift
#print axioms flip_cliff_forces_partial_sign_conflict
#print axioms disjoint_merge_preserves_lift_if_aligned
#print axioms merge_cliff_forces_sign_conflict
#print axioms neg_ctrl_deg2_drop_loses_unsat
#print axioms neg_ctrl_partial_sign_conflict_blocks_merge

end Matmul4x4CliffAndCoreLaw
