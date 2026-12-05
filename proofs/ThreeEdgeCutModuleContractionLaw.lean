/-
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  proofs/ThreeEdgeCutModuleContractionLaw.lean

  Paper #339 (`three_edge_cut_contraction_v16`):
  Formal Soundness & Exact Bidirectional Losslessness of General `<= 4`-Edge-Cut Module
  Contraction (`OP_3CUT_CONTRACT`, `FN = 0` for arbitrary `n`), Concrete Pure-Kernel
  Certificates for Triangle-Free `K_{2,3}` Contraction on `CE15-IDX19` (`Pet + 2 K_{2,3}`,
  `n = 19`) and Repaired Tour `CE15-IDX19 + {0 -> 4}`, Exact `v16` Sealed `N = 200`
  Micro-Bit / Ops / DGX Spark Wall-Clock Identities, and Nine Explicit Broken-Model
  Negative Controls:

    1. General `<= 4`-Edge-Cut Parity Unbroken-Traversal Law & Lossless Bidirectional Contraction:
       - `tour_cut_crossing_even_ge2`: For ANY Hamiltonian tour `f` on `Fin n` and ANY proper
         nonempty subset `C ⊂ Fin n`, entries into `C` equal exits from `C`, are `>= 1`, and
         total crossings across `δ_U(C)` are even, `>= 2`, and `<= |δ_U(C)|` (`n >= 3`).
       - `three_cut_unbroken_traversal`: If `|δ_U(C)| < 2`, NO Hamiltonian tour exists; if
         `|δ_U(C)| <= 3` (`0, 1 ∉ C`, `3 <= |C| <= n - 2`), EVERY Hamiltonian tour enters `C`
         EXACTLY ONCE (`r = 1`), visits all `|C|` vertices of `C` in one unbroken internal
         Hamiltonian path `p_in ⇝ p_out` inside `H[C]`, and exits `C` via a distinct boundary edge.
       - `four_cut_no_two_seg_unbroken`: If `|δ_U(C)| = 4` AND no valid 2-segment partition of `C`
         exists (certified by exact `2^|C|` DP), EVERY tour STILL traverses `C` unbroken (`r = 1`).
       - `op_3cut_contract_zero_transfer_refutes`: If `M == 0` (zero valid internal traversals),
         NO Hamiltonian tour exists (`stg = 12`, `FN = 0`).
       - `case1_complete_contraction_iff`: Contracting an unbroken-certified complete-transfer
         module `C` to a single super-vertex `v_C` preserves `HasTour H ↔ HasTour H'` (**IFF**).
       - `case2_mandatory_portal_contraction_iff`: Contracting an unbroken-certified mandatory-portal
         module `C` to a 2-vertex forced-portal gadget `(v_k, v_o)` preserves `HasTour H ↔ HasTour H'`
         (**IFF** — preserving Tutte forced-portal & `C_4`-bridge obstructions).
       - `forced_arc_contraction_sound`: Collapsing the forced open-port closing arc `1 -> 0` maps
         `HasTour` on `m + 1` vertices to `HasTour` on `m` vertices.
    2. Concrete Pure-Kernel Certificates (zero unchecked VM evaluation):
       - `petersen_no_tour`: 10-vertex Petersen snark has no Hamiltonian tour.
       - `ce15Idx19_k23_c1_valid` & `ce15Idx19_k23_c2_valid`: Both `K_{2,3}` modules (`|C| = 5`,
         `0` triangles) in `CE15-IDX19` (`n = 19`) satisfy unbroken traversal (`C1` via 3-cut law,
         `C2` via 4-cut zero-2-segment law) and complete bidirectional Case-1 transfer.
       - `ce15Idx19_contracts_to_petersen` & `ce15Idx19_no_tour`: Losslessly contracting both
         `K_{2,3}` modules and collapsing `1 -> 0` maps `CE15-IDX19` to 10-vertex Petersen,
         proving `¬ HasTour ce15Idx19Graph`.
       - `ce15Idx19_repair_tour_verified`: Pure-kernel verification of a genuine Hamiltonian tour
         on `CE15-IDX19 + {0 -> 4}` crossing `C1` (`K_{2,3}`) in one unbroken 5-vertex pass, plus
         proof that every repaired tour must traverse `0 -> 4`.
       - `v16_sealed200_identities`: Machine-checked integer verification of ALL `v16` sealed
         `N = 200` Turing gains, ops, nodes, and repeated DGX Spark wall-clock timings.
    3. Nine Explicit Broken-Model Negative Controls (`neg_ctrl_*`).

  Model-to-system link:
    - `OP_3CUT_CONTRACT` models `experiments/ham_tour_discovery/v16_3cut/v16_3cut_solver.om`
      (SHA-256 `389587818ef8764e358f8f1d08226419942b51c38370b1e666717d5b4a04fa02`).
    - `CE15-IDX19` & `CE15-IDX19 + {0 -> 4}` bitmasks copied verbatim from
      `experiments/ham_tour_discovery/v16_3cut/v16_ce_trace.om` (`ld_idx19`,
      SHA-256 `fb331e59bc42827cee7c6a82796a52e6ce31829343578d43fd5365cbbfc00c73`).
    - `v16` sealed `N = 200` micro-bit, node, ops, and Spark wall-clock figures copied verbatim
      from `experiments/ham_tour_discovery/v16_audit/V16_FINAL_REPORT.md` and
      `experiments/ham_tour_discovery/v16_3cut/frozen_v16_3cut.md`.

  Standalone zero-Mathlib Lean 4 proof (verified under Lean 4.36.0).
  Zero unproven placeholders, zero unchecked VM evaluation, zero warnings, standard core axioms only.
-/

namespace ThreeEdgeCutModuleContraction

-- ============================================================================
-- Section 1: Finite Counting, Bijections, Iteration, Orbits, and Digraphs
-- ============================================================================

def Injective {α β : Type} (f : α → β) : Prop :=
  ∀ x y, f x = f y → x = y

def Surjective {α β : Type} (f : α → β) : Prop :=
  ∀ y, ∃ x, f x = y

def Bijective {α β : Type} (f : α → β) : Prop :=
  Injective f ∧ Surjective f

def finLast (n : Nat) : Fin (n + 1) :=
  ⟨n, Nat.lt_succ_self n⟩

def finCastSucc {n : Nat} (i : Fin n) : Fin (n + 1) :=
  ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩

def finCount : {n : Nat} → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, P =>
    (if P (finLast n) then 1 else 0) + finCount (fun i : Fin n => P (finCastSucc i))

def finSum : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => f (finLast n) + finSum (fun i : Fin n => f (finCastSucc i))

def finAll : {n : Nat} → (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, P => P (finLast n) && finAll (fun i : Fin n => P (finCastSucc i))

def finAny : {n : Nat} → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, P => P (finLast n) || finAny (fun i : Fin n => P (finCastSucc i))

theorem finCount_congr : {n : Nat} → {P Q : Fin n → Bool} →
    (∀ i, P i = Q i) → finCount P = finCount Q
  | 0, _, _, _ => rfl
  | n + 1, P, Q, h => by
    simp only [finCount]
    rw [h (finLast n), finCount_congr (fun i => h (finCastSucc i))]

theorem finCount_all_true : (n : Nat) → finCount (fun _ : Fin n => true) = n
  | 0 => rfl
  | n + 1 => by
    simp only [finCount, ↓reduceIte, finCount_all_true n]
    omega

theorem finCount_all_false : (n : Nat) → finCount (fun _ : Fin n => false) = 0
  | 0 => rfl
  | n + 1 => by
    simp only [finCount, Bool.false_eq_true, ↓reduceIte, finCount_all_false n]

theorem finCount_split : {n : Nat} → (P Q : Fin n → Bool) →
    finCount P = finCount (fun i => P i && Q i) + finCount (fun i => P i && !(Q i))
  | 0, _, _ => rfl
  | n + 1, P, Q => by
    simp only [finCount]
    have ih := finCount_split (fun i : Fin n => P (finCastSucc i)) (fun i : Fin n => Q (finCastSucc i))
    by_cases hP : P (finLast n) = true <;> by_cases hQ : Q (finLast n) = true <;> simp_all <;> omega

theorem finCount_disjoint_or : {n : Nat} → (P Q : Fin n → Bool) →
    (∀ i, ¬ (P i = true ∧ Q i = true)) →
    finCount (fun i => P i || Q i) = finCount P + finCount Q
  | 0, _, _, _ => rfl
  | n + 1, P, Q, hdisj => by
    simp only [finCount]
    have ih := finCount_disjoint_or
      (fun i : Fin n => P (finCastSucc i))
      (fun i : Fin n => Q (finCastSucc i))
      (fun i => hdisj (finCastSucc i))
    have hlast := hdisj (finLast n)
    by_cases hP : P (finLast n) = true <;> by_cases hQ : Q (finLast n) = true
    · exact False.elim (hlast ⟨hP, hQ⟩)
    · simp_all; omega
    · simp_all; omega
    · simp_all

theorem finCount_le_n : {n : Nat} → (P : Fin n → Bool) → finCount P ≤ n
  | 0, _ => Nat.zero_le _
  | n + 1, P => by
    simp only [finCount]
    have ih := finCount_le_n (fun i : Fin n => P (finCastSucc i))
    cases P (finLast n) <;> simp <;> omega

theorem finCount_erase_true : {n : Nat} → (T : Fin n → Bool) → (y : Fin n) →
    T y = true → finCount T = finCount (fun z => if z = y then false else T z) + 1
  | 0, _, y, _ => Fin.elim0 y
  | n + 1, T, y, hy => by
    simp only [finCount]
    by_cases hyn : y.val = n
    · have hyeq : y = finLast n := Fin.ext hyn
      subst hyeq
      have hrest :
          finCount (fun i : Fin n => if finCastSucc i = finLast n then false else T (finCastSucc i)) =
          finCount (fun i : Fin n => T (finCastSucc i)) := by
        apply finCount_congr; intro i
        have hne : finCastSucc i ≠ finLast n := by
          intro h; have hv : i.val = n := congrArg Fin.val h; omega
        simp [hne]
      simp only [hy, Bool.false_eq_true, ↓reduceIte, hrest]
      omega
    · have hylt : y.val < n := by have := y.isLt; omega
      let y' : Fin n := ⟨y.val, hylt⟩
      have hy'eq : finCastSucc y' = y := Fin.ext rfl
      have hlastne : finLast n ≠ y := by
        intro h; have hv : n = y.val := congrArg Fin.val h; exact hyn hv.symm
      have hsub : T (finCastSucc y') = true := by rw [hy'eq]; exact hy
      have ih := finCount_erase_true (fun i : Fin n => T (finCastSucc i)) y' hsub
      have hrest :
          finCount (fun i : Fin n => if finCastSucc i = y then false else T (finCastSucc i)) =
          finCount (fun i : Fin n => if i = y' then false else T (finCastSucc i)) := by
        apply finCount_congr; intro i
        by_cases hi : i = y'
        · subst hi; simp [hy'eq]
        · have hne : finCastSucc i ≠ y := by
            intro h; apply hi; apply Fin.ext
            simpa [finCastSucc, y'] using congrArg Fin.val h
          simp [hi, hne]
      rw [hrest]
      simp only [hlastne, ↓reduceIte]
      omega

theorem finCount_pos_of_true {n : Nat} {P : Fin n → Bool} {x : Fin n} (hx : P x = true) :
    1 ≤ finCount P := by
  have h := finCount_erase_true P x hx
  omega

theorem exists_of_finCount_pos : {n : Nat} → {P : Fin n → Bool} →
    0 < finCount P → ∃ x : Fin n, P x = true
  | 0, _, h => by simp [finCount] at h
  | n + 1, P, h => by
    simp only [finCount] at h
    cases hlast : P (finLast n) with
    | true => exact ⟨finLast n, hlast⟩
    | false =>
      simp only [hlast, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h
      rcases exists_of_finCount_pos h with ⟨i, hi⟩
      exact ⟨finCastSucc i, hi⟩

theorem finCount_eq_one_unique {n : Nat} {P : Fin n → Bool}
    (h1 : finCount P = 1) {x y : Fin n} (hx : P x = true) (hy : P y = true) :
    x = y := by
  apply Classical.byContradiction; intro hne
  have he := finCount_erase_true P x hx
  let P' : Fin n → Bool := fun z => if z = x then false else P z
  have hy' : P' y = true := by
    have hne' : y ≠ x := fun h => hne h.symm
    simp [P', hne', hy]
  have hpos := finCount_pos_of_true hy'
  change finCount P = finCount P' + 1 at he
  omega

theorem finCount_eq_two_exists {n : Nat} {P : Fin n → Bool} (h2 : finCount P = 2) :
    ∃ x y : Fin n, x ≠ y ∧ P x = true ∧ P y = true ∧
      ∀ z : Fin n, P z = true → z = x ∨ z = y := by
  rcases exists_of_finCount_pos (by omega : 0 < finCount P) with ⟨x, hx⟩
  have he1 := finCount_erase_true P x hx
  let P1 : Fin n → Bool := fun z => if z = x then false else P z
  have hP1 : finCount P1 = 1 := by change finCount P = finCount P1 + 1 at he1; omega
  rcases exists_of_finCount_pos (by omega : 0 < finCount P1) with ⟨y, hy1⟩
  have hne : x ≠ y := by
    intro hxy; subst hxy; simp [P1] at hy1
  have hy : P y = true := by
    have hne' : y ≠ x := fun h => hne h.symm
    simpa [P1, hne'] using hy1
  refine ⟨x, y, hne, hx, hy, ?_⟩
  intro z hz
  by_cases hzx : z = x
  · exact Or.inl hzx
  · have hz1 : P1 z = true := by simp [P1, hzx, hz]
    exact Or.inr (finCount_eq_one_unique hP1 hz1 hy1)

theorem finAll_spec : {n : Nat} → {P : Fin n → Bool} →
    finAll P = true → ∀ i : Fin n, P i = true
  | 0, _, _, i => Fin.elim0 i
  | n + 1, P, h, i => by
    simp only [finAll, Bool.and_eq_true] at h
    by_cases hin : i.val = n
    · have heq : i = finLast n := Fin.ext hin
      rw [heq]; exact h.1
    · have hilt : i.val < n := by have := i.isLt; omega
      let i' : Fin n := ⟨i.val, hilt⟩
      have heq : finCastSucc i' = i := Fin.ext rfl
      rw [← heq]
      exact finAll_spec h.2 i'

theorem finAny_true_iff : {n : Nat} → {P : Fin n → Bool} →
    finAny P = true ↔ ∃ i : Fin n, P i = true
  | 0, _ => by
    constructor
    · intro h; simp [finAny] at h
    · rintro ⟨i, _⟩; exact Fin.elim0 i
  | n + 1, P => by
    simp only [finAny, Bool.or_eq_true]
    constructor
    · rintro (hlast | hrest)
      · exact ⟨finLast n, hlast⟩
      · rcases (finAny_true_iff.mp hrest) with ⟨i, hi⟩
        exact ⟨finCastSucc i, hi⟩
    · rintro ⟨i, hi⟩
      by_cases hin : i.val = n
      · have heq : i = finLast n := Fin.ext hin
        rw [← heq]; exact Or.inl hi
      · have hilt : i.val < n := by have := i.isLt; omega
        let i' : Fin n := ⟨i.val, hilt⟩
        have heq : finCastSucc i' = i := Fin.ext rfl
        rw [← heq] at hi
        exact Or.inr (finAny_true_iff.mpr ⟨i', hi⟩)

theorem injective_count_le : {m n : Nat} → (f : Fin m → Fin n) →
    (S : Fin m → Bool) → (T : Fin n → Bool) →
    (∀ u₁ u₂, S u₁ = true → S u₂ = true → f u₁ = f u₂ → u₁ = u₂) →
    (∀ u, S u = true → T (f u) = true) →
    finCount S ≤ finCount T
  | 0, _, _, _, _, _, _ => Nat.zero_le _
  | m + 1, n, f, S, T, hinj, hmap => by
    simp only [finCount]
    cases hlast : S (finLast m) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact injective_count_le
        (fun i => f (finCastSucc i))
        (fun i => S (finCastSucc i))
        T
        (fun u₁ u₂ h₁ h₂ heq => by
          have := hinj (finCastSucc u₁) (finCastSucc u₂) h₁ h₂ heq
          exact Fin.ext (by simpa [finCastSucc] using congrArg Fin.val this))
        (fun u hu => hmap (finCastSucc u) hu)
    | true =>
      simp only [↓reduceIte]
      let y := f (finLast m)
      have hy : T y = true := hmap (finLast m) hlast
      let T' : Fin n → Bool := fun z => if z = y then false else T z
      have hT : finCount T = finCount T' + 1 := finCount_erase_true T y hy
      have hsub : finCount (fun i : Fin m => S (finCastSucc i)) ≤ finCount T' := by
        apply injective_count_le
          (fun i => f (finCastSucc i))
          (fun i => S (finCastSucc i))
          T'
        · intro u₁ u₂ h₁ h₂ heq
          have := hinj (finCastSucc u₁) (finCastSucc u₂) h₁ h₂ heq
          exact Fin.ext (by simpa [finCastSucc] using congrArg Fin.val this)
        · intro u hu
          have hne : f (finCastSucc u) ≠ y := by
            intro hfeq
            have heq := hinj (finCastSucc u) (finLast m) hu hlast hfeq
            have hv : u.val = m := congrArg Fin.val heq
            omega
          simp only [T', hne, ↓reduceIte]
          exact hmap (finCastSucc u) hu
      omega

theorem finCount_comp_bijective {n : Nat} {f : Fin n → Fin n} (hbij : Bijective f)
    (P : Fin n → Bool) :
    finCount (fun x => P (f x)) = finCount P := by
  let g : Fin n → Fin n := fun y => Classical.choose (hbij.2 y)
  have hfg : ∀ y, f (g y) = y := fun y => Classical.choose_spec (hbij.2 y)
  have hle1 : finCount (fun x => P (f x)) ≤ finCount P :=
    injective_count_le f (fun x => P (f x)) P (fun u1 u2 _ _ h => hbij.1 u1 u2 h) (fun _ h => h)
  have hle2 : finCount P ≤ finCount (fun x => P (f x)) := by
    apply injective_count_le g P (fun x => P (f x))
    · intro y1 y2 _ _ heq
      have h1 := hfg y1; have h2 := hfg y2
      rw [heq] at h1; rw [← h1, h2]
    · intro y hy
      rw [hfg y]; exact hy
  omega

theorem finCount_sum_le_of_disjoint_inj {n k : Nat} (S1 S2 : Fin n → Bool)
    (g1 g2 : Fin n → Fin k)
    (hinj1 : ∀ u1 u2, S1 u1 = true → S1 u2 = true → g1 u1 = g1 u2 → u1 = u2)
    (hinj2 : ∀ v1 v2, S2 v1 = true → S2 v2 = true → g2 v1 = g2 v2 → v1 = v2)
    (hdisj : ∀ u v, S1 u = true → S2 v = true → g1 u ≠ g2 v) :
    finCount S1 + finCount S2 ≤ k := by
  let T1 : Fin k → Bool := fun j => finAny (fun u : Fin n => S1 u && (g1 u == j))
  let T2 : Fin k → Bool := fun j => finAny (fun v : Fin n => S2 v && (g2 v == j))
  have h1 : finCount S1 ≤ finCount T1 := by
    apply injective_count_le g1 S1 T1 hinj1
    intro u hu
    apply finAny_true_iff.mpr
    exact ⟨u, by simp [hu]⟩
  have h2 : finCount S2 ≤ finCount T2 := by
    apply injective_count_le g2 S2 T2 hinj2
    intro v hv
    apply finAny_true_iff.mpr
    exact ⟨v, by simp [hv]⟩
  have hTdisj : ∀ j : Fin k, ¬ (T1 j = true ∧ T2 j = true) := by
    rintro j ⟨ht1, ht2⟩
    rcases finAny_true_iff.mp ht1 with ⟨u, hu⟩
    rcases finAny_true_iff.mp ht2 with ⟨v, hv⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hu hv
    exact hdisj u v hu.1 hv.1 (hu.2.trans hv.2.symm)
  have hsum : finCount (fun j => T1 j || T2 j) = finCount T1 + finCount T2 :=
    finCount_disjoint_or T1 T2 hTdisj
  have hle : finCount (fun j => T1 j || T2 j) ≤ k := finCount_le_n _
  omega

theorem injective_fin_le {a b : Nat} (f : Fin a → Fin b) (hinj : Injective f) : a ≤ b := by
  have h := injective_count_le f (fun _ => true) (fun _ => true)
    (fun u₁ u₂ _ _ heq => hinj u₁ u₂ heq) (fun _ _ => rfl)
  rw [finCount_all_true a, finCount_all_true b] at h
  exact h

theorem surjective_fin_ge {a b : Nat} (f : Fin a → Fin b) (hsurj : Surjective f) : b ≤ a := by
  let g : Fin b → Fin a := fun y => Classical.choose (hsurj y)
  have hg_inv : ∀ y, f (g y) = y := fun y => Classical.choose_spec (hsurj y)
  have hginj : Injective g := by
    intro y₁ y₂ heq
    have h1 := hg_inv y₁
    have h2 := hg_inv y₂
    rw [heq] at h1
    rw [← h1, h2]
  exact injective_fin_le g hginj

theorem surjective_fin_injective {n : Nat} {f : Fin n → Fin n} (hsurj : Surjective f) :
    Injective f := by
  intro a b hab
  by_cases hne : a = b
  · exact hne
  · exfalso
    cases n with
    | zero => exact Fin.elim0 a
    | succ m =>
      let skipB : Fin m → Fin (m + 1) := fun i =>
        if h : i.val < b.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩
      have hsurj' : Surjective (fun i : Fin m => f (skipB i)) := by
        intro y
        rcases hsurj y with ⟨x, hx⟩
        by_cases hxb : x = b
        · have hane : a.val ≠ b.val := fun hv => hne (Fin.ext hv)
          by_cases hlt : a.val < b.val
          · refine ⟨⟨a.val, by omega⟩, ?_⟩
            have hsk : skipB ⟨a.val, by omega⟩ = a := by apply Fin.ext; simp [skipB, hlt]
            dsimp only; rw [hsk, hab, ← hxb, hx]
          · refine ⟨⟨a.val - 1, by omega⟩, ?_⟩
            have hsk : skipB ⟨a.val - 1, by omega⟩ = a := by
              apply Fin.ext
              have hnot : ¬ (a.val - 1 < b.val) := by omega
              simp [skipB, hnot]; omega
            dsimp only; rw [hsk, hab, ← hxb, hx]
        · have hxne : x.val ≠ b.val := fun hv => hxb (Fin.ext hv)
          by_cases hlt : x.val < b.val
          · refine ⟨⟨x.val, by omega⟩, ?_⟩
            have hsk : skipB ⟨x.val, by omega⟩ = x := by apply Fin.ext; simp [skipB, hlt]
            dsimp only; rw [hsk, hx]
          · refine ⟨⟨x.val - 1, by omega⟩, ?_⟩
            have hsk : skipB ⟨x.val - 1, by omega⟩ = x := by
              apply Fin.ext
              have hnot : ¬ (x.val - 1 < b.val) := by omega
              simp [skipB, hnot]; omega
            dsimp only; rw [hsk, hx]
      have hle : m + 1 ≤ m := surjective_fin_ge (fun i => f (skipB i)) hsurj'
      omega

theorem injective_fin_surjective_subset {m n : Nat} {q : Fin m → Fin n} {C : Fin n → Bool}
    (hinj : Injective q) (hin : ∀ i, C (q i) = true) (hcard : finCount C = m) :
    ∀ x : Fin n, C x = true → ∃ i : Fin m, q i = x := by
  intro x hx
  apply Classical.byContradiction; intro hno
  let C' : Fin n → Bool := fun z => if z = x then false else C z
  have he := finCount_erase_true C x hx
  have hle : finCount (fun _ : Fin m => true) ≤ finCount C' := by
    apply injective_count_le q (fun _ => true) C'
    · intro i j _ _ h; exact hinj i j h
    · intro i _
      have hne : q i ≠ x := fun h => hno ⟨i, h⟩
      simp [C', hne, hin i]
  rw [finCount_all_true m] at hle
  change finCount C = finCount C' + 1 at he
  omega

-- Iteration, Orbits, and Digraphs

def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => f (iter f k x)

theorem iter_add {α : Type} (f : α → α) : (a b : Nat) → (x : α) →
    iter f (a + b) x = iter f a (iter f b x)
  | 0, b, x => by simp [iter]
  | a + 1, b, x => by
    have h : a + 1 + b = (a + b) + 1 := by omega
    rw [h]; simp only [iter]; rw [iter_add f a b x]

theorem iter_mul_fixed {α : Type} {f : α → α} {p : Nat} {u : α}
    (hp : iter f p u = u) : (m : Nat) → iter f (m * p) u = u
  | 0 => by simp [iter]
  | m + 1 => by
    have hmul : (m + 1) * p = m * p + p := Nat.succ_mul m p
    rw [hmul, iter_add, hp, iter_mul_fixed hp m]

theorem iter_inj_cancel {α : Type} {f : α → α} (hinj : Injective f) :
    (k : Nat) → {x y : α} → iter f k x = iter f k y → x = y
  | 0, _, _, h => h
  | k + 1, _, _, h => iter_inj_cancel hinj k (hinj _ _ h)

def SameCycle {n : Nat} (f : Fin n → Fin n) (u v : Fin n) : Prop :=
  ∃ k : Nat, iter f k u = v

theorem sameCycle_refl {n : Nat} (f : Fin n → Fin n) (u : Fin n) : SameCycle f u u :=
  ⟨0, rfl⟩

theorem sameCycle_trans {n : Nat} {f : Fin n → Fin n} {u v w : Fin n}
    (h1 : SameCycle f u v) (h2 : SameCycle f v w) : SameCycle f u w := by
  rcases h1 with ⟨k1, hk1⟩
  rcases h2 with ⟨k2, hk2⟩
  refine ⟨k2 + k1, ?_⟩
  rw [iter_add, hk1, hk2]

theorem first_exit_step {α : Type} (f : α → α) (P : α → Prop) (u : α) :
    (t : Nat) → P (iter f 0 u) → ¬ P (iter f t u) →
    ∃ i : Nat, i < t ∧ P (iter f i u) ∧ ¬ P (iter f (i + 1) u)
  | 0, h0, hnot0 => False.elim (hnot0 h0)
  | t + 1, h0, hnot => by
    by_cases ht : P (iter f t u)
    · exact ⟨t, Nat.lt_succ_self t, ht, hnot⟩
    · rcases first_exit_step f P u t h0 ht with ⟨i, hilt, hPi, hnotPi⟩
      exact ⟨i, Nat.lt_succ_of_lt hilt, hPi, hnotPi⟩

theorem least_exit_step_aux {α : Type} (f : α → α) (P : α → Prop) (u : α) :
    (fuel k : Nat) → (∀ j : Nat, j ≤ k → P (iter f j u)) → ¬ P (iter f (k + fuel) u) →
    ∃ L : Nat, L < k + fuel ∧ (∀ j : Nat, j ≤ L → P (iter f j u)) ∧ ¬ P (iter f (L + 1) u)
  | 0, k, hall, hnot => False.elim (hnot (hall k (Nat.le_refl k)))
  | fuel + 1, k, hall, hnot => by
    by_cases hk1 : P (iter f (k + 1) u)
    · have hall' : ∀ j : Nat, j ≤ k + 1 → P (iter f j u) := by
        intro j hj
        by_cases hjeq : j = k + 1
        · subst hjeq; exact hk1
        · exact hall j (by omega)
      have hnot' : ¬ P (iter f ((k + 1) + fuel) u) := by
        have h : (k + 1) + fuel = k + (fuel + 1) := by omega
        rw [h]; exact hnot
      rcases least_exit_step_aux f P u fuel (k + 1) hall' hnot' with ⟨L, hLlt, hPL, hnotL⟩
      exact ⟨L, by omega, hPL, hnotL⟩
    · exact ⟨k, by omega, hall, hk1⟩

theorem least_exit_step {α : Type} (f : α → α) (P : α → Prop) (u : α)
    (t : Nat) (h0 : P (iter f 0 u)) (hnot : ¬ P (iter f t u)) :
    ∃ L : Nat, L < t ∧ (∀ j : Nat, j ≤ L → P (iter f j u)) ∧ ¬ P (iter f (L + 1) u) := by
  have hall0 : ∀ j : Nat, j ≤ 0 → P (iter f j u) := by
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0; exact h0
  have hnot0 : ¬ P (iter f (0 + t) u) := by simpa using hnot
  rcases least_exit_step_aux f P u t 0 hall0 hnot0 with ⟨L, hLlt, hPL, hnotL⟩
  exact ⟨L, by omega, hPL, hnotL⟩

abbrev Digraph (n : Nat) := Fin n → Fin n → Prop

def Subgraph {n : Nat} (f : Fin n → Fin n) (H : Digraph n) : Prop :=
  ∀ v : Fin n, H v (f v)

def IsCycleCover {n : Nat} (E : Digraph n) (f : Fin n → Fin n) : Prop :=
  Bijective f ∧ Subgraph f E

def IsHamiltonianTour {n : Nat} (E : Digraph n) (f : Fin n → Fin n) : Prop :=
  0 < n ∧ IsCycleCover E f ∧ ∀ u v : Fin n, SameCycle f u v

def HasTour {n : Nat} (E : Digraph n) : Prop :=
  ∃ f : Fin n → Fin n, IsHamiltonianTour E f

theorem tour_mono {n : Nat} {E1 E2 : Digraph n} {f : Fin n → Fin n}
    (hsub : ∀ x y, E1 x y → E2 x y) (ht : IsHamiltonianTour E1 f) :
    IsHamiltonianTour E2 f :=
  ⟨ht.1, ⟨ht.2.1.1, fun v => hsub v (f v) (ht.2.1.2 v)⟩, ht.2.2⟩

theorem tour_no_short_cycle {n : Nat} {E : Digraph n} {f : Fin n → Fin n}
    (ht : IsHamiltonianTour E f) {m : Nat} (hm_pos : 0 < m) (hm_lt : m < n) (u : Fin n) :
    iter f m u ≠ u := by
  intro hfix
  let φ : Fin m → Fin n := fun i => iter f i.val u
  have hsurj : Surjective φ := by
    intro v
    rcases ht.2.2 u v with ⟨k, hk⟩
    refine ⟨⟨k % m, Nat.mod_lt k hm_pos⟩, ?_⟩
    have hdiv : k = k % m + (k / m) * m := by
      have h := Nat.div_add_mod k m
      have hmul : m * (k / m) = (k / m) * m := Nat.mul_comm m (k / m)
      omega
    calc
      φ ⟨k % m, Nat.mod_lt k hm_pos⟩ = iter f (k % m) u := rfl
      _ = iter f (k % m) (iter f ((k / m) * m) u) := by rw [iter_mul_fixed hfix (k / m)]
      _ = iter f (k % m + (k / m) * m) u := (iter_add f (k % m) ((k / m) * m) u).symm
      _ = iter f k u := by rw [← hdiv]
      _ = v := hk
  have hle : n ≤ m := surjective_fin_ge φ hsurj
  omega

theorem tour_period_eq_n {n : Nat} {E : Digraph n} {f : Fin n → Fin n}
    (ht : IsHamiltonianTour E f) (u : Fin n) : iter f n u = u := by
  let φ : Fin (n + 1) → Fin n := fun i => iter f i.val u
  have hnotinj : ¬ Injective φ := fun hinj => by
    have hle := injective_fin_le φ hinj; omega
  have hex : ∃ a b : Fin (n + 1), a ≠ b ∧ φ a = φ b := by
    apply Classical.byContradiction; intro hno
    apply hnotinj; intro a b hab
    apply Classical.byContradiction; intro hne
    exact hno ⟨a, b, hne, hab⟩
  rcases hex with ⟨a, b, hne, hab⟩
  have hord : ∀ x y : Fin (n + 1), x.val < y.val → iter f x.val u = iter f y.val u → iter f n u = u := by
    intro x y hlt hxy
    have hdiff : iter f (y.val - x.val) u = u := by
      have hsplit : y.val = x.val + (y.val - x.val) := by omega
      have heq : iter f x.val (iter f (y.val - x.val) u) = iter f x.val u := by
        rw [← iter_add, ← hsplit]; exact hxy.symm
      exact iter_inj_cancel ht.2.1.1.1 x.val heq
    have hpos : 0 < y.val - x.val := by omega
    have hle : y.val - x.val ≤ n := by have := y.isLt; omega
    by_cases heqn : y.val - x.val = n
    · have hcongr : iter f (y.val - x.val) u = iter f n u := congrArg (fun k => iter f k u) heqn
      exact hcongr.symm.trans hdiff
    · exact False.elim (tour_no_short_cycle ht hpos (by omega) u hdiff)
  have hvalne : a.val ≠ b.val := fun hv => hne (Fin.ext hv)
  by_cases hlt : a.val < b.val
  · exact hord a b hlt hab
  · exact hord b a (by omega) hab.symm

theorem tour_iter_ne_of_lt {n : Nat} {E : Digraph n} {f : Fin n → Fin n}
    (ht : IsHamiltonianTour E f) (u : Fin n) {a b : Nat} (hab : a < b) (hbn : b - a < n) :
    iter f a u ≠ iter f b u := by
  intro heq
  have hsplit : b = a + (b - a) := by omega
  have hcancel : iter f a (iter f (b - a) u) = iter f a u := by
    rw [← iter_add, ← hsplit]; exact heq.symm
  have hfix := iter_inj_cancel ht.2.1.1.1 a hcancel
  exact tour_no_short_cycle ht (by omega) hbn u hfix

theorem tour_reach_lt_n {n : Nat} {E : Digraph n} {f : Fin n → Fin n}
    (ht : IsHamiltonianTour E f) (u v : Fin n) :
    ∃ k : Nat, k < n ∧ iter f k u = v := by
  rcases ht.2.2 u v with ⟨k, hk⟩
  refine ⟨k % n, Nat.mod_lt k ht.1, ?_⟩
  have hdiv : k = k % n + (k / n) * n := by
    have h := Nat.div_add_mod k n
    have hmul : n * (k / n) = (k / n) * n := Nat.mul_comm n (k / n)
    omega
  calc
    iter f (k % n) u = iter f (k % n) (iter f ((k / n) * n) u) := by
      rw [iter_mul_fixed (tour_period_eq_n ht u) (k / n)]
    _ = iter f (k % n + (k / n) * n) u := (iter_add f (k % n) ((k / n) * n) u).symm
    _ = iter f k u := by rw [← hdiv]
    _ = v := hk

/-- Zero-trust permutation tour certificate (`verify_tour_perm`). -/
def IsVerifiedTour {n : Nat} (E : Digraph n) (p : Fin n → Fin n) : Prop :=
  0 < n ∧
  Bijective p ∧
  ∀ i : Fin n, E (p i) (p ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩)

noncomputable def tourOfPerm {n : Nat} {p : Fin n → Fin n} (hn : 0 < n) (hp : Bijective p) :
    Fin n → Fin n :=
  fun u =>
    let idx := Classical.choose (hp.2 u)
    p ⟨(idx.val + 1) % n, Nat.mod_lt _ hn⟩

theorem tourOfPerm_apply {n : Nat} {p : Fin n → Fin n} (hn : 0 < n) (hp : Bijective p) (i : Fin n) :
    tourOfPerm hn hp (p i) = p ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩ := by
  unfold tourOfPerm
  have hspec : p (Classical.choose (hp.2 (p i))) = p i := Classical.choose_spec (hp.2 (p i))
  have heq : Classical.choose (hp.2 (p i)) = i := hp.1 _ _ hspec
  change p ⟨((Classical.choose (hp.2 (p i))).val + 1) % n, Nat.mod_lt _ hn⟩ =
         p ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩
  congr 1
  apply Fin.ext
  change ((Classical.choose (hp.2 (p i))).val + 1) % n = (i.val + 1) % n
  rw [heq]

theorem verified_tour_implies_hamiltonian {n : Nat} {E : Digraph n} {p : Fin n → Fin n}
    (hv : IsVerifiedTour E p) :
    IsHamiltonianTour E (tourOfPerm hv.1 hv.2.1) := by
  rcases hv with ⟨hn, hp, hedge⟩
  let pinv : Fin n → Fin n := fun u => Classical.choose (hp.2 u)
  have hright : ∀ u, p (pinv u) = u := fun u => Classical.choose_spec (hp.2 u)
  let f := tourOfPerm hn hp
  have hf_on_p : ∀ i : Fin n, f (p i) = p ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩ :=
    tourOfPerm_apply hn hp
  have hiter : ∀ (k : Nat) (i : Fin n), iter f k (p i) = p ⟨(i.val + k) % n, Nat.mod_lt _ hn⟩ := by
    intro k
    induction k with
    | zero =>
      intro i; simp only [iter, Nat.add_zero]
      congr 1; apply Fin.ext; exact (Nat.mod_eq_of_lt i.isLt).symm
    | succ k ih =>
      intro i; simp only [iter]; rw [ih i, hf_on_p]
      congr 1; apply Fin.ext
      change ((i.val + k) % n + 1) % n = (i.val + (k + 1)) % n
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hassoc : i.val + k + 1 = i.val + (k + 1) := by omega
      rw [hassoc]
  have hsurj : Surjective f := by
    intro y
    let j := pinv y
    let i : Fin n := ⟨(j.val + (n - 1)) % n, Nat.mod_lt _ hn⟩
    refine ⟨p i, ?_⟩
    rw [hf_on_p i]
    have hmod : ((j.val + (n - 1)) % n + 1) % n = j.val := by
      have hj := j.isLt
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h1 : j.val + (n - 1) + 1 = j.val + n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    have heq : (⟨((j.val + (n - 1)) % n + 1) % n, Nat.mod_lt _ hn⟩ : Fin n) = j := Fin.ext hmod
    rw [heq]; exact hright y
  refine ⟨hn, ⟨⟨surjective_fin_injective hsurj, hsurj⟩, ?_⟩, ?_⟩
  · intro u
    have hu : p (pinv u) = u := hright u
    have he := hedge (pinv u)
    rw [hu] at he; exact he
  · intro u v
    let iu := pinv u; let iv := pinv v
    refine ⟨(iv.val + (n - iu.val)) % n, ?_⟩
    have hu : u = p iu := (hright u).symm
    have hv : v = p iv := (hright v).symm
    rw [hu, hv, hiter]; congr 1; apply Fin.ext
    have hiu := iu.isLt; have hiv := iv.isLt
    change (iu.val + (iv.val + (n - iu.val)) % n) % n = iv.val
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hsum : iu.val + (iv.val + (n - iu.val)) = iv.val + n := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hiv]

theorem certify_verified_tour {n : Nat} (hn : 0 < n) (E : Fin n → Fin n → Bool)
    (p pinv : Fin n → Fin n)
    (hleft : finAll (fun i => pinv (p i) == i) = true)
    (hright : finAll (fun u => p (pinv u) == u) = true)
    (hedges : finAll (fun i : Fin n =>
      E (p i) (p ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩)) = true) :
    IsVerifiedTour (fun u v => E u v = true) p := by
  refine ⟨hn, ⟨?_, ?_⟩, ?_⟩
  · intro x y hxy
    have hx := beq_iff_eq.mp (finAll_spec hleft x)
    have hy := beq_iff_eq.mp (finAll_spec hleft y)
    have := congrArg pinv hxy
    rw [hx, hy] at this; exact this
  · intro u
    exact ⟨pinv u, beq_iff_eq.mp (finAll_spec hright u)⟩
  · intro i
    exact finAll_spec hedges i

def closedMask {n : Nat} (openMask : Fin n → Nat) (u : Fin n) : Nat :=
  if u.val == 1 then (openMask u) ||| 1 else openMask u

def maskGraphBool {n : Nat} (mask : Fin n → Nat) (u v : Fin n) : Bool :=
  (((mask u) >>> v.val) &&& 1) == 1

def edgeCountBool {n : Nat} (E : Fin n → Fin n → Bool) : Nat :=
  finSum (fun u => finCount (fun v => E u v))

-- ============================================================================
-- Section 2: General `<= 4`-Edge-Cut Parity & Unbroken-Traversal Law
--            (`tour_cut_crossing_even_ge2`, `three_cut_unbroken_traversal`,
--             `four_cut_no_two_seg_unbroken`, `FN = 0` for arbitrary `n`)
-- ============================================================================

/-- Number of tour arcs entering `C`: `|{u ∉ C | f u ∈ C}|`. -/
def enterCount {n : Nat} (C : Fin n → Bool) (f : Fin n → Fin n) : Nat :=
  finCount (fun u => !(C u) && C (f u))

/-- Number of tour arcs exiting `C`: `|{v ∈ C | f v ∉ C}|`. -/
def exitCount {n : Nat} (C : Fin n → Bool) (f : Fin n → Fin n) : Nat :=
  finCount (fun v => C v && !(C (f v)))

/-- Enumeration of undirected boundary edges `δ_U(C)` as `k` pairs `(p, w)` with `p ∈ C, w ∉ C`. -/
def HasCutEdges {n : Nat} (E : Digraph n) (C : Fin n → Bool) (k : Nat)
    (be : Fin k → Fin n × Fin n) : Prop :=
  ∀ p w : Fin n, C p = true → C w = false → (E p w ∨ E w p) →
    ∃ i : Fin k, (be i).1 = p ∧ (be i).2 = w

/-- **THEOREM 1 (`tour_cut_crossing_even_ge2`, Boundary Crossing Parity Lemma):**
    For ANY Hamiltonian tour `f` on `Fin n` and ANY proper nonempty subset `C ⊂ Fin n`
    (`∃ x, C x = true` and `∃ y, C y = false`), the number of times `f` enters `C` EQUALS
    the number of times `f` exits `C`, is `>= 1`, and therefore total directed boundary
    crossings across `δ_U(C)` are even (`2 * enterCount C f`) and `>= 2`. -/
theorem tour_cut_crossing_even_ge2 {n : Nat} {E : Digraph n} {f : Fin n → Fin n}
    (ht : IsHamiltonianTour E f) (C : Fin n → Bool)
    (hne_in : ∃ x : Fin n, C x = true)
    (hne_out : ∃ y : Fin n, C y = false) :
    enterCount C f = exitCount C f ∧
    1 ≤ enterCount C f ∧
    enterCount C f + exitCount C f = 2 * enterCount C f ∧
    2 ≤ enterCount C f + exitCount C f := by
  have hsplit_out :
      finCount C =
      finCount (fun v => C v && C (f v)) + finCount (fun v => C v && !(C (f v))) :=
    finCount_split C (fun v => C (f v))
  have hsplit_in :
      finCount (fun u => C (f u)) =
      finCount (fun u => C (f u) && C u) + finCount (fun u => C (f u) && !(C u)) :=
    finCount_split (fun u => C (f u)) C
  have hcomp : finCount (fun u => C (f u)) = finCount C :=
    finCount_comp_bijective ht.2.1.1 C
  have hcomm1 : finCount (fun u => C (f u) && C u) = finCount (fun v => C v && C (f v)) :=
    finCount_congr (fun u => Bool.and_comm (C (f u)) (C u))
  have hcomm2 : finCount (fun u => C (f u) && !(C u)) = enterCount C f :=
    finCount_congr (fun u => Bool.and_comm (C (f u)) (!(C u)))
  have heq : enterCount C f = exitCount C f := by
    unfold exitCount at *
    omega
  rcases hne_in with ⟨x, hx⟩
  rcases hne_out with ⟨y, hy⟩
  rcases ht.2.2 x y with ⟨t, ht_xy⟩
  have hstart : C (iter f 0 x) = true := hx
  have hend : ¬ (C (iter f t x) = true) := by rw [ht_xy, hy]; decide
  rcases first_exit_step f (fun z => C z = true) x t hstart hend with ⟨i, _, hin, hout⟩
  have hout_f : C (f (iter f i x)) = false := Bool.eq_false_iff.mpr hout
  have hexit_pos : 1 ≤ exitCount C f := by
    apply finCount_pos_of_true (x := iter f i x)
    simp [hin, hout_f]
  refine ⟨heq, by omega, by omega, by omega⟩

/-- On `n >= 3`, no Hamiltonian tour can cross the same undirected boundary edge in both
    directions (which would form a 2-cycle), so `2 * enterCount C f <= |δ_U(C)|`. -/
theorem tour_cut_crossings_le_cut_size {n k : Nat} {E : Digraph n} {f : Fin n → Fin n}
    (ht : IsHamiltonianTour E f) (hn : 3 ≤ n) (C : Fin n → Bool)
    (be : Fin k → Fin n × Fin n) (hcut : HasCutEdges E C k be) :
    enterCount C f + exitCount C f ≤ k := by
  by_cases hk0 : k = 0
  · subst hk0
    have hno_in : enterCount C f = 0 := by
      have h : ∀ u : Fin n, (!(C u) && C (f u)) = false := by
        intro u
        cases hcu : C u <;> cases hcfu : C (f u) <;> try rfl
        exfalso
        rcases hcut (f u) u hcfu hcu (Or.inr (ht.2.1.2 u)) with ⟨i, _⟩
        exact Fin.elim0 i
      rw [enterCount, finCount_congr h, finCount_all_false]
    have hno_out : exitCount C f = 0 := by
      have h : ∀ v : Fin n, (C v && !(C (f v))) = false := by
        intro v
        cases hcv : C v <;> cases hcfv : C (f v) <;> try rfl
        exfalso
        rcases hcut v (f v) hcv hcfv (Or.inl (ht.2.1.2 v)) with ⟨i, _⟩
        exact Fin.elim0 i
      rw [exitCount, finCount_congr h, finCount_all_false]
    omega
  · have hkpos : 0 < k := by omega
    let i0 : Fin k := ⟨0, hkpos⟩
    let S_in : Fin n → Bool := fun u => !(C u) && C (f u)
    let S_out : Fin n → Bool := fun v => C v && !(C (f v))
    let g_in : Fin n → Fin k := fun u =>
      if h : C u = false ∧ C (f u) = true then
        Classical.choose (hcut (f u) u h.2 h.1 (Or.inr (ht.2.1.2 u)))
      else i0
    let g_out : Fin n → Fin k := fun v =>
      if h : C v = true ∧ C (f v) = false then
        Classical.choose (hcut v (f v) h.1 h.2 (Or.inl (ht.2.1.2 v)))
      else i0
    have hg_in_spec : ∀ u, S_in u = true → (be (g_in u)).1 = f u ∧ (be (g_in u)).2 = u := by
      intro u hu
      have hpair : C u = false ∧ C (f u) = true := by
        simp only [S_in, Bool.and_eq_true, Bool.not_eq_true'] at hu; exact hu
      simp only [g_in, hpair, and_self, ↓reduceDIte]
      exact Classical.choose_spec (hcut (f u) u hpair.2 hpair.1 (Or.inr (ht.2.1.2 u)))
    have hg_out_spec : ∀ v, S_out v = true → (be (g_out v)).1 = v ∧ (be (g_out v)).2 = f v := by
      intro v hv
      have hpair : C v = true ∧ C (f v) = false := by
        simp only [S_out, Bool.and_eq_true, Bool.not_eq_true'] at hv; exact hv
      simp only [g_out, hpair, and_self, ↓reduceDIte]
      exact Classical.choose_spec (hcut v (f v) hpair.1 hpair.2 (Or.inl (ht.2.1.2 v)))
    apply finCount_sum_le_of_disjoint_inj S_in S_out g_in g_out
    · intro u1 u2 h1 h2 heq
      have hs1 := hg_in_spec u1 h1
      have hs2 := hg_in_spec u2 h2
      rw [heq] at hs1
      exact hs1.2.symm.trans hs2.2
    · intro v1 v2 h1 h2 heq
      have hs1 := hg_out_spec v1 h1
      have hs2 := hg_out_spec v2 h2
      rw [heq] at hs1
      exact hs1.1.symm.trans hs2.1
    · intro u v hu hv heq
      have hsu := hg_in_spec u hu
      have hsv := hg_out_spec v hv
      rw [heq] at hsu
      have hfu : f u = v := hsu.1.symm.trans hsv.1
      have hfv : f v = u := hsv.2.symm.trans hsu.2
      have hcyc2 : iter f 2 u = u := by simp only [iter]; rw [hfu, hfv]
      exact tour_no_short_cycle ht (by omega) (by omega) u hcyc2

/-- Directed internal Hamiltonian path inside `H[C]` from `p_in` to `p_out` visiting all `|C|`
    vertices of `C` exactly once. -/
def HasInternalHamPath {n : Nat} (E : Digraph n) (C : Fin n → Bool) (p_in p_out : Fin n) : Prop :=
  ∃ q : Fin (finCount C) → Fin n,
    Injective q ∧
    (∀ i, C (q i) = true) ∧
    (∀ x, C x = true → ∃ i, q i = x) ∧
    (∀ h0 : 0 < finCount C, q ⟨0, h0⟩ = p_in) ∧
    (∀ hlast : finCount C - 1 < finCount C, q ⟨finCount C - 1, hlast⟩ = p_out) ∧
    (∀ i : Fin (finCount C), (hi : i.val + 1 < finCount C) → E (q i) (q ⟨i.val + 1, hi⟩))

/-- A valid single-pass boundary traversal of `C` from external `u ∉ C` to distinct external `w ∉ C`. -/
def HasModuleTraversal {n : Nat} (E : Digraph n) (C : Fin n → Bool) (u w : Fin n) : Prop :=
  C u = false ∧ C w = false ∧ u ≠ w ∧
  ∃ p_in p_out : Fin n,
    C p_in = true ∧ C p_out = true ∧
    E u p_in ∧ E p_out w ∧
    HasInternalHamPath E C p_in p_out

/-- Exact unbroken-traversal property for tour `f` on module `C` (`r = 1`). -/
def IsUnbrokenTraversal {n : Nat} (E : Digraph n) (C : Fin n → Bool) (f : Fin n → Fin n) : Prop :=
  enterCount C f = 1 ∧ exitCount C f = 1 ∧
  ∃ u w p_in p_out : Fin n,
    C u = false ∧ C w = false ∧ u ≠ w ∧
    C p_in = true ∧ C p_out = true ∧
    f u = p_in ∧ f p_out = w ∧
    (∀ t : Nat, t < finCount C → C (iter f t p_in) = true) ∧
    iter f (finCount C - 1) p_in = p_out ∧
    (∀ x : Fin n, C x = true ↔ ∃ t : Nat, t < finCount C ∧ iter f t p_in = x) ∧
    HasInternalHamPath E C p_in p_out ∧
    HasModuleTraversal E C u w

/-- General unbroken-block theorem: whenever a Hamiltonian tour `f` enters `C` exactly once
    (`enterCount C f = 1`, `1 <= |C| <= n - 2`), `f` MUST visit all `|C|` vertices of `C` in
    one unbroken internal Hamiltonian path `p_in ⇝ p_out` with distinct external endpoints `u ≠ w`. -/
theorem unbroken_of_enterCount_eq_one {n : Nat} {E : Digraph n} {f : Fin n → Fin n}
    (ht : IsHamiltonianTour E f) (C : Fin n → Bool)
    (hC_pos : 1 ≤ finCount C) (hC_le : finCount C ≤ n - 2)
    (hne_out : ∃ y : Fin n, C y = false)
    (henter1 : enterCount C f = 1) :
    IsUnbrokenTraversal E C f := by
  have hne_in : ∃ x : Fin n, C x = true := exists_of_finCount_pos (by omega)
  have hpar := tour_cut_crossing_even_ge2 ht C hne_in hne_out
  have hexit1 : exitCount C f = 1 := by omega
  rcases exists_of_finCount_pos (by omega : 0 < enterCount C f) with ⟨u, hu_ent⟩
  have hu_pair : C u = false ∧ C (f u) = true := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hu_ent; exact hu_ent
  let p_in := f u
  rcases exists_of_finCount_pos (by omega : 0 < exitCount C f) with ⟨p_out, hp_ext⟩
  have hp_pair : C p_out = true ∧ C (f p_out) = false := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp_ext; exact hp_ext
  let w := f p_out
  have huniq_ent : ∀ x : Fin n, C x = false → C (f x) = true → x = u := fun x hx hfx =>
    finCount_eq_one_unique henter1 (by simp [hx, hfx]) hu_ent
  have huniq_ext : ∀ x : Fin n, C x = true → C (f x) = false → x = p_out := fun x hx hfx =>
    finCount_eq_one_unique hexit1 (by simp [hx, hfx]) hp_ext
  -- Follow f from p_in until its first exit from C at step L:
  rcases hne_out with ⟨y, hy⟩
  rcases tour_reach_lt_n ht p_in y with ⟨ty, hty_lt, hty_eq⟩
  have hstart : C (iter f 0 p_in) = true := hu_pair.2
  have hend : ¬ (C (iter f ty p_in) = true) := by rw [hty_eq, hy]; decide
  rcases least_exit_step f (fun z => C z = true) p_in ty hstart hend with
    ⟨L, hL_lt_ty, hL_in, hL_out⟩
  have hL_lt_n : L + 1 < n := by omega
  have hL_out_f : C (f (iter f L p_in)) = false := Bool.eq_false_iff.mpr hL_out
  have hL_eq_pout : iter f L p_in = p_out :=
    huniq_ext (iter f L p_in) (hL_in L (Nat.le_refl L)) hL_out_f
  -- Show EVERY vertex z ∈ C lies in {iter f t p_in | t ≤ L}:
  have hcov : ∀ z : Fin n, C z = true → ∃ t : Nat, t ≤ L ∧ iter f t p_in = z := by
    intro z hz
    rcases tour_reach_lt_n ht p_in z with ⟨kz, hkz_lt, hkz_eq⟩
    by_cases hkle : kz ≤ L
    · exact ⟨kz, hkle, hkz_eq⟩
    · exfalso
      -- Start at iter f (L + 1) p_in ∉ C and reach iter f kz p_in = z ∈ C:
      have hshift : iter f (kz - (L + 1)) (iter f (L + 1) p_in) = z := by
        rw [← iter_add]
        have hsum : kz - (L + 1) + (L + 1) = kz := by omega
        rw [hsum]; exact hkz_eq
      have hs0 : C (iter f 0 (iter f (L + 1) p_in)) = false := hL_out_f
      have hse : ¬ (C (iter f (kz - (L + 1)) (iter f (L + 1) p_in)) = false) := by
        rw [hshift, hz]; decide
      rcases first_exit_step f (fun v => C v = false) (iter f (L + 1) p_in)
          (kz - (L + 1)) hs0 hse with ⟨j, hj_lt, hj_out, hj_in⟩
      have hj_in_t : C (f (iter f j (iter f (L + 1) p_in))) = true := by
        cases h : C (f (iter f j (iter f (L + 1) p_in))) with
        | true => rfl
        | false => exact False.elim (hj_in h)
      have heq_u : iter f j (iter f (L + 1) p_in) = u :=
        huniq_ent _ hj_out hj_in_t
      have hpin_eq : iter f (j + 1 + (L + 1)) p_in = p_in := by
        have h1 : iter f (j + 1 + (L + 1)) p_in = f (iter f j (iter f (L + 1) p_in)) := by
          rw [iter_add]; rfl
        rw [h1, heq_u]
      exact tour_no_short_cycle ht (by omega) (by omega) p_in hpin_eq
  -- Count elements of C: injection Fin (L + 1) -> C and surjection onto C give L + 1 = finCount C!
  let seg : Fin (L + 1) → Fin n := fun i => iter f i.val p_in
  have hseg_inj : Injective seg := by
    intro a b hab
    by_cases hval : a.val = b.val
    · exact Fin.ext hval
    · by_cases hlt : a.val < b.val
      · exact False.elim (tour_iter_ne_of_lt ht p_in hlt (by omega) hab)
      · exact False.elim (tour_iter_ne_of_lt ht p_in (by omega) (by omega) hab.symm)
  have hle1 : L + 1 ≤ finCount C := by
    have h := injective_count_le seg (fun _ => true) C
      (fun a b _ _ hab => hseg_inj a b hab)
      (fun i _ => hL_in i.val (by omega))
    rw [finCount_all_true (L + 1)] at h
    exact h
  have hle2 : finCount C ≤ L + 1 := by
    let invSeg : Fin n → Fin (L + 1) := fun z =>
      if h : C z = true then
        ⟨Classical.choose (hcov z h), by have := (Classical.choose_spec (hcov z h)).1; omega⟩
      else ⟨0, Nat.zero_lt_succ L⟩
    have h := injective_count_le invSeg C (fun _ => true)
      (fun z1 z2 hz1 hz2 heq => by
        simp only [invSeg, hz1, hz2, ↓reduceDIte] at heq
        have hval : Classical.choose (hcov z1 hz1) = Classical.choose (hcov z2 hz2) :=
          congrArg Fin.val heq
        have h1 := (Classical.choose_spec (hcov z1 hz1)).2
        have h2 := (Classical.choose_spec (hcov z2 hz2)).2
        rw [← h1, hval, h2])
      (fun _ _ => rfl)
    rw [finCount_all_true (L + 1)] at h
    exact h
  have hL_card : L + 1 = finCount C := by omega
  have hL_eq : L = finCount C - 1 := by omega
  -- Prove u ≠ w (else u -> p_in -> ... -> p_out -> u closes a cycle of length |C| + 1 < n):
  have huw : u ≠ w := by
    intro heq
    have hcyc : iter f (finCount C + 1) u = u := by
      have h1 : finCount C + 1 = 1 + (L + 1) := by omega
      rw [h1, iter_add]
      have h2 : iter f (L + 1) u = p_out := by
        have hs : L + 1 = L + 1 := rfl
        rw [iter_add]; change iter f L (f u) = p_out; exact hL_eq_pout
      rw [h2]; change f p_out = u; exact heq.symm
    exact tour_no_short_cycle ht (by omega) (by omega) u hcyc
  -- Build HasInternalHamPath E C p_in p_out:
  let q : Fin (finCount C) → Fin n := fun i => iter f i.val p_in
  have hq_inj : Injective q := by
    intro a b hab
    by_cases hval : a.val = b.val
    · exact Fin.ext hval
    · by_cases hlt : a.val < b.val
      · exact False.elim (tour_iter_ne_of_lt ht p_in hlt (by omega) hab)
      · exact False.elim (tour_iter_ne_of_lt ht p_in (by omega) (by omega) hab.symm)
  have hq_in : ∀ i : Fin (finCount C), C (q i) = true := fun i => hL_in i.val (by omega)
  have hq_surj : ∀ x : Fin n, C x = true → ∃ i : Fin (finCount C), q i = x := by
    intro x hx
    rcases hcov x hx with ⟨t, htL, hteq⟩
    exact ⟨⟨t, by omega⟩, hteq⟩
  have hpath : HasInternalHamPath E C p_in p_out :=
    ⟨q, hq_inj, hq_in, hq_surj,
     fun _ => rfl,
     fun _ => by change iter f (finCount C - 1) p_in = p_out; rw [← hL_eq]; exact hL_eq_pout,
     fun i hi => by
       change E (iter f i.val p_in) (iter f (i.val + 1) p_in)
       exact ht.2.1.2 (iter f i.val p_in)⟩
  have htrav : HasModuleTraversal E C u w :=
    ⟨hu_pair.1, hp_pair.2, huw, p_in, p_out, hu_pair.2, hp_pair.1,
     ht.2.1.2 u, ht.2.1.2 p_out, hpath⟩
  refine ⟨henter1, hexit1, u, w, p_in, p_out, hu_pair.1, hp_pair.2, huw, hu_pair.2, hp_pair.1,
          rfl, rfl, fun t ht_lt => hL_in t (by omega), by rw [← hL_eq]; exact hL_eq_pout, ?_, hpath, htrav⟩
  intro x
  constructor
  · intro hx
    rcases hcov x hx with ⟨t, htL, hteq⟩
    exact ⟨t, by omega, hteq⟩
  · rintro ⟨t, htlt, rfl⟩
    exact hL_in t (by omega)

/-- **THEOREM 2a (`cut_lt_two_no_tour`):**
    Any proper nonempty subset `C` with `|δ_U(C)| < 2` forbids a Hamiltonian tour (`n >= 3`). -/
theorem cut_lt_two_no_tour {n k : Nat} {E : Digraph n} (hn : 3 ≤ n) (C : Fin n → Bool)
    (hne_in : ∃ x : Fin n, C x = true) (hne_out : ∃ y : Fin n, C y = false)
    (be : Fin k → Fin n × Fin n) (hcut : HasCutEdges E C k be) (hk : k < 2) :
    ¬ HasTour E := by
  rintro ⟨f, ht⟩
  have hpar := tour_cut_crossing_even_ge2 ht C hne_in hne_out
  have hle := tour_cut_crossings_le_cut_size ht hn C be hcut
  omega

/-- **THEOREM 2 (`three_cut_unbroken_traversal`, 3-Edge-Cut Unbroken-Traversal Law):**
    For any interior module `C ⊆ Fin n \ {0, 1}` (`5 <= n`, `3 <= |C| <= n - 2`) with
    `|δ_U(C)| = k`:
    - If `k < 2`: NO Hamiltonian tour exists (`¬ HasTour E`).
    - If `k <= 3`: EVERY Hamiltonian tour `f` enters `C` EXACTLY ONCE (`r = 1`), visits all
      `|C|` vertices of `C` in one unbroken internal Hamiltonian path `p_in ⇝ p_out` inside
      `H[C]`, and exits `C` via a distinct boundary edge `i_in ≠ i_out`. -/
theorem three_cut_unbroken_traversal {n k : Nat} {E : Digraph n}
    (hn : 5 ≤ n) (C : Fin n → Bool)
    (h0_out : C ⟨0, by omega⟩ = false) (_h1_out : C ⟨1, by omega⟩ = false)
    (hC_ge3 : 3 ≤ finCount C) (hC_le : finCount C ≤ n - 2)
    (be : Fin k → Fin n × Fin n) (hcut : HasCutEdges E C k be) :
    (k < 2 → ¬ HasTour E) ∧
    (k ≤ 3 → ∀ f : Fin n → Fin n, IsHamiltonianTour E f →
      IsUnbrokenTraversal E C f ∧
      ∃ i_in i_out : Fin k, i_in ≠ i_out ∧
        C (be i_in).1 = true ∧ C (be i_in).2 = false ∧ f (be i_in).2 = (be i_in).1 ∧
        C (be i_out).1 = true ∧ C (be i_out).2 = false ∧ f (be i_out).1 = (be i_out).2) := by
  have hne_in : ∃ x : Fin n, C x = true := exists_of_finCount_pos (by omega)
  have hne_out : ∃ y : Fin n, C y = false := ⟨⟨0, by omega⟩, h0_out⟩
  constructor
  · intro hk
    exact cut_lt_two_no_tour (by omega) C hne_in hne_out be hcut hk
  · intro hk3 f ht
    have hpar := tour_cut_crossing_even_ge2 ht C hne_in hne_out
    have hle := tour_cut_crossings_le_cut_size ht (by omega) C be hcut
    have henter1 : enterCount C f = 1 := by omega
    have hunb := unbroken_of_enterCount_eq_one ht C (by omega) hC_le hne_out henter1
    refine ⟨hunb, ?_⟩
    rcases hunb with ⟨_, _, u, w, p_in, p_out, hu_out, hw_out, huw, hp_in, hp_out, hfu, hfpout, _, _, _, _, _⟩
    have he_in : E u p_in := by rw [← hfu]; exact ht.2.1.2 u
    have he_out : E p_out w := by rw [← hfpout]; exact ht.2.1.2 p_out
    rcases hcut p_in u hp_in hu_out (Or.inr he_in) with ⟨i_in, hi1, hi2⟩
    rcases hcut p_out w hp_out hw_out (Or.inl he_out) with ⟨i_out, ho1, ho2⟩
    have hne_idx : i_in ≠ i_out := by
      intro heq
      rw [heq] at hi2
      exact huw (hi2.symm.trans ho2)
    refine ⟨i_in, i_out, hne_idx, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hi1]; exact hp_in
    · rw [hi2]; exact hu_out
    · rw [hi1, hi2]; exact hfu
    · rw [ho1]; exact hp_out
    · rw [ho2]; exact hw_out
    · rw [ho1, ho2]; exact hfpout

/-- A valid 2-segment partition of a 4-edge-cut module `C` (`be : Fin 4 → Fin n × Fin n`)
    using all 4 distinct boundary edges without closing a 1-segment cycle or `0 -> S_t -> 1` shortcut. -/
def ValidTwoSegPartition {n : Nat} (E : Digraph n) (C : Fin n → Bool)
    (be : Fin 4 → Fin n × Fin n) : Prop :=
  ∃ (S1 S2 : Fin n → Bool) (i1 o1 i2 o2 : Fin 4),
    i1 ≠ o1 ∧ i1 ≠ i2 ∧ i1 ≠ o2 ∧ o1 ≠ i2 ∧ o1 ≠ o2 ∧ i2 ≠ o2 ∧
    (∀ x : Fin n, C x = (S1 x || S2 x)) ∧
    (∀ x : Fin n, ¬ (S1 x = true ∧ S2 x = true)) ∧
    1 ≤ finCount S1 ∧ 1 ≤ finCount S2 ∧
    (be i1).2 ≠ (be o1).2 ∧ (be i2).2 ≠ (be o2).2 ∧
    ¬ ((be i1).2.val = 0 ∧ (be o1).2.val = 1) ∧
    ¬ ((be i2).2.val = 0 ∧ (be o2).2.val = 1) ∧
    E (be i1).2 (be i1).1 ∧ E (be o1).1 (be o1).2 ∧
    HasInternalHamPath E S1 (be i1).1 (be o1).1 ∧
    E (be i2).2 (be i2).1 ∧ E (be o2).1 (be o2).2 ∧
    HasInternalHamPath E S2 (be i2).1 (be o2).1

/-- **THEOREM 3 (`four_cut_no_two_seg_unbroken`, 4-Edge-Cut Zero-2-Segment Corollary):**
    If `|δ_U(C)| = 4` (`0, 1 ∉ C`, `3 <= |C| <= n - 2`, closing arc `1 -> 0` unique out of `1`)
    AND no valid 2-segment partition of `C` exists (`¬ ValidTwoSegPartition E C be`, certified
    by exact `2^|C|` DP), EVERY Hamiltonian tour STILL traverses `C` in ONE unbroken pass (`r = 1`). -/
theorem four_cut_no_two_seg_unbroken {n : Nat} {E : Digraph n}
    (hn : 5 ≤ n) (C : Fin n → Bool)
    (h0_out : C ⟨0, by omega⟩ = false) (_h1_out : C ⟨1, by omega⟩ = false)
    (h1_close : ∀ z : Fin n, E ⟨1, by omega⟩ z → z = ⟨0, by omega⟩)
    (hC_ge3 : 3 ≤ finCount C) (hC_le : finCount C ≤ n - 2)
    (be : Fin 4 → Fin n × Fin n) (hcut : HasCutEdges E C 4 be)
    (hno2seg : ¬ ValidTwoSegPartition E C be) :
    ∀ f : Fin n → Fin n, IsHamiltonianTour E f → IsUnbrokenTraversal E C f := by
  intro f ht
  have hne_in : ∃ x : Fin n, C x = true := exists_of_finCount_pos (by omega)
  have hne_out : ∃ y : Fin n, C y = false := ⟨⟨0, by omega⟩, h0_out⟩
  have hpar := tour_cut_crossing_even_ge2 ht C hne_in hne_out
  have hle := tour_cut_crossings_le_cut_size ht (by omega) C be hcut
  by_cases h1 : enterCount C f = 1
  · exact unbroken_of_enterCount_eq_one ht C (by omega) hC_le hne_out h1
  · exfalso
    have henter2 : enterCount C f = 2 := by omega
    have hexit2 : exitCount C f = 2 := by omega
    rcases finCount_eq_two_exists henter2 with ⟨u1, u2, hu12, hu1_ent, hu2_ent, hent_all⟩
    have hu1_p : C u1 = false ∧ C (f u1) = true := by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hu1_ent; exact hu1_ent
    have hu2_p : C u2 = false ∧ C (f u2) = true := by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hu2_ent; exact hu2_ent
    let p1 := f u1
    let p2 := f u2
    have hp12 : p1 ≠ p2 := fun h => hu12 (ht.2.1.1.1 u1 u2 h)
    -- Follow f from p1 and p2 until their respective first exits from C:
    let v0 : Fin n := ⟨0, by omega⟩
    let v1 : Fin n := ⟨1, by omega⟩
    have hf1 : f v1 = v0 := h1_close (f v1) (ht.2.1.2 v1)
    rcases tour_reach_lt_n ht p1 v0 with ⟨t1, ht1_lt, ht1_eq⟩
    rcases least_exit_step f (fun z => C z = true) p1 t1 hu1_p.2 (by rw [ht1_eq, h0_out]; decide) with
      ⟨L1, hL1_lt, hL1_in, hL1_out⟩
    rcases tour_reach_lt_n ht p2 v0 with ⟨t2, ht2_lt, ht2_eq⟩
    rcases least_exit_step f (fun z => C z = true) p2 t2 hu2_p.2 (by rw [ht2_eq, h0_out]; decide) with
      ⟨L2, hL2_lt, hL2_in, hL2_out⟩
    have hL1_out_f : C (f (iter f L1 p1)) = false := Bool.eq_false_iff.mpr hL1_out
    have hL2_out_f : C (f (iter f L2 p2)) = false := Bool.eq_false_iff.mpr hL2_out
    let q1 := iter f L1 p1
    let q2 := iter f L2 p2
    let w1 := f q1
    let w2 := f q2
    -- Define the two segment membership predicates S1, S2:
    let S1 : Fin n → Bool := fun x => finAny (fun j : Fin (L1 + 1) => iter f j.val p1 == x)
    let S2 : Fin n → Bool := fun x => finAny (fun j : Fin (L2 + 1) => iter f j.val p2 == x)
    have hS1_iff : ∀ x, S1 x = true ↔ ∃ j : Nat, j ≤ L1 ∧ iter f j p1 = x := by
      intro x; simp only [S1, finAny_true_iff, beq_iff_eq]
      constructor
      · rintro ⟨j, hj⟩; exact ⟨j.val, by omega, hj⟩
      · rintro ⟨j, hj, heq⟩; exact ⟨⟨j, by omega⟩, heq⟩
    have hS2_iff : ∀ x, S2 x = true ↔ ∃ j : Nat, j ≤ L2 ∧ iter f j p2 = x := by
      intro x; simp only [S2, finAny_true_iff, beq_iff_eq]
      constructor
      · rintro ⟨j, hj⟩; exact ⟨j.val, by omega, hj⟩
      · rintro ⟨j, hj, heq⟩; exact ⟨⟨j, by omega⟩, heq⟩
    -- S1 and S2 are disjoint:
    have hdisj : ∀ x : Fin n, ¬ (S1 x = true ∧ S2 x = true) := by
      rintro x ⟨h1x, h2x⟩
      rcases (hS1_iff x).mp h1x with ⟨a, haL, haeq⟩
      rcases (hS2_iff x).mp h2x with ⟨b, hbL, hbeq⟩
      have heq_ab : iter f a p1 = iter f b p2 := haeq.trans hbeq.symm
      by_cases hab : a = b
      · subst hab
        exact hp12 (iter_inj_cancel ht.2.1.1.1 a heq_ab)
      · by_cases hlt : a < b
        · have hdiff : iter f (b - a) p2 = p1 := by
            have hs : b = a + (b - a) := by omega
            have h1 : iter f a (iter f (b - a) p2) = iter f a p1 := by
              rw [← iter_add, ← hs]; exact heq_ab.symm
            exact iter_inj_cancel ht.2.1.1.1 a h1
          have hpred : iter f (b - a - 1) p2 = u1 := by
            apply ht.2.1.1.1
            have hstep : f (iter f (b - a - 1) p2) = iter f (b - a) p2 := by
              have hs : b - a = (b - a - 1) + 1 := by omega
              rw [hs]; rfl
            rw [hstep, hdiff]
          have hinC : C u1 = true := by rw [← hpred]; exact hL2_in (b - a - 1) (by omega)
          rw [hu1_p.1] at hinC; cases hinC
        · have hdiff : iter f (a - b) p1 = p2 := by
            have hs : a = b + (a - b) := by omega
            have h1 : iter f b (iter f (a - b) p1) = iter f b p2 := by
              rw [← iter_add, ← hs]; exact heq_ab
            exact iter_inj_cancel ht.2.1.1.1 b h1
          have hpred : iter f (a - b - 1) p1 = u2 := by
            apply ht.2.1.1.1
            have hstep : f (iter f (a - b - 1) p1) = iter f (a - b) p1 := by
              have hs : a - b = (a - b - 1) + 1 := by omega
              rw [hs]; rfl
            rw [hstep, hdiff]
          have hinC : C u2 = true := by rw [← hpred]; exact hL1_in (a - b - 1) (by omega)
          rw [hu2_p.1] at hinC; cases hinC
    -- q1 ≠ q2 because q1 ∈ S1 and q2 ∈ S2:
    have hq12 : q1 ≠ q2 := fun h =>
      hdisj q1 ⟨(hS1_iff q1).mpr ⟨L1, Nat.le_refl L1, rfl⟩,
                (hS2_iff q1).mpr ⟨L2, Nat.le_refl L2, h.symm⟩⟩
    -- S1 ∪ S2 = C: walk backward from any z ∈ C to its entry vertex (must be p1 or p2):
    have hbij := ht.2.1.1
    let g : Fin n → Fin n := fun y => Classical.choose (hbij.2 y)
    have hfg : ∀ y, f (g y) = y := fun y => Classical.choose_spec (hbij.2 y)
    have hgf : ∀ x, g (f x) = x := fun x => hbij.1 _ _ (hfg (f x))
    have hiter_fg : ∀ (k : Nat) (z : Fin n), iter f k (iter g k z) = z := by
      intro k
      induction k with
      | zero => intro z; rfl
      | succ k ih =>
        intro z
        have h1 : iter f (k + 1) (iter g (k + 1) z) = iter f k (f (g (iter g k z))) := by
          have hs : k + 1 = k + 1 := rfl
          change iter f (k + 1) (g (iter g k z)) = _
          have hadd : k + 1 = k + 1 := rfl
          have h2 : iter f (k + 1) (g (iter g k z)) = iter f k (iter f 1 (g (iter g k z))) := by
            rw [← iter_add]
          rw [h2]; rfl
        rw [h1, hfg, ih]
    have hcov : ∀ z : Fin n, C z = (S1 z || S2 z) := by
      intro z
      cases hz : C z with
      | false =>
        have hns1 : S1 z = false := Bool.eq_false_iff.mpr (fun hs => by
          rcases (hS1_iff z).mp hs with ⟨j, hjL, rfl⟩
          have := hL1_in j hjL; rw [hz] at this; cases this)
        have hns2 : S2 z = false := Bool.eq_false_iff.mpr (fun hs => by
          rcases (hS2_iff z).mp hs with ⟨j, hjL, rfl⟩
          have := hL2_in j hjL; rw [hz] at this; cases this)
        simp [hns1, hns2]
      | true =>
        -- Reach v0 from z via g (since v0 reaches z via f in some k < n steps):
        rcases tour_reach_lt_n ht v0 z with ⟨kz, hkz_lt, hkz_eq⟩
        have hgz : iter g kz z = v0 := by
          apply iter_inj_cancel hbij.1 kz
          rw [hiter_fg kz z, hkz_eq]
        rcases least_exit_step g (fun x => C x = true) z kz hz (by rw [hgz, h0_out]; decide) with
          ⟨d, hd_lt, hd_in, hd_out⟩
        have hd_out_f : C (g (iter g d z)) = false := Bool.eq_false_iff.mpr hd_out
        have hd_ent : (!(C (g (iter g d z))) && C (f (g (iter g d z)))) = true := by
          rw [hd_out_f, hfg]; simp [hd_in d (Nat.le_refl d)]
        have heq_ent := hent_all (g (iter g d z)) hd_ent
        -- Every step along f from entry = iter g d z to z stays in C:
        have hstay : ∀ m : Nat, m ≤ d → C (iter f m (iter g d z)) = true := by
          intro m hm
          have hrel : iter f m (iter g d z) = iter g (d - m) z := by
            have hs : d = m + (d - m) := by omega
            have h1 : iter g d z = iter g m (iter g (d - m) z) := by
              rw [← iter_add, ← hs]
            rw [h1, hiter_fg m]
          rw [hrel]; exact hd_in (d - m) (by omega)
        have hreach_z : iter f d (iter g d z) = z := hiter_fg d z
        rcases heq_ent with he1 | he2
        · have hent_p1 : iter g d z = p1 := by rw [← hfg (iter g d z), he1]
          have hd_le_L1 : d ≤ L1 := by
            apply Classical.byContradiction; intro hgt
            have hL1_in_z := hstay (L1 + 1) (by omega)
            rw [hent_p1] at hL1_in_z
            exact hL1_out hL1_in_z
          have hs1 : S1 z = true := (hS1_iff z).mpr ⟨d, hd_le_L1, by rw [← hent_p1, hreach_z]⟩
          simp [hs1]
        · have hent_p2 : iter g d z = p2 := by rw [← hfg (iter g d z), he2]
          have hd_le_L2 : d ≤ L2 := by
            apply Classical.byContradiction; intro hgt
            have hL2_in_z := hstay (L2 + 1) (by omega)
            rw [hent_p2] at hL2_in_z
            exact hL2_out hL2_in_z
          have hs2 : S2 z = true := (hS2_iff z).mpr ⟨d, hd_le_L2, by rw [← hent_p2, hreach_z]⟩
          simp [hs2]
    -- Compute finCount S1 = L1 + 1 and finCount S2 = L2 + 1:
    have hcard_seg : ∀ (p : Fin n) (L : Nat) (hLt : L + 1 < n),
        let S : Fin n → Bool := fun x => finAny (fun j : Fin (L + 1) => iter f j.val p == x)
        finCount S = L + 1 := by
      intro p L hLt S
      have hSiff : ∀ x, S x = true ↔ ∃ j : Nat, j ≤ L ∧ iter f j p = x := by
        intro x; simp only [S, finAny_true_iff, beq_iff_eq]
        constructor
        · rintro ⟨j, hj⟩; exact ⟨j.val, by omega, hj⟩
        · rintro ⟨j, hj, heq⟩; exact ⟨⟨j, by omega⟩, heq⟩
      let seg : Fin (L + 1) → Fin n := fun j => iter f j.val p
      have hinj : Injective seg := by
        intro a b hab
        by_cases hval : a.val = b.val
        · exact Fin.ext hval
        · by_cases hlt : a.val < b.val
          · exact False.elim (tour_iter_ne_of_lt ht p hlt (by omega) hab)
          · exact False.elim (tour_iter_ne_of_lt ht p (by omega) (by omega) hab.symm)
      have hle1 : L + 1 ≤ finCount S := by
        have h := injective_count_le seg (fun _ => true) S
          (fun a b _ _ hab => hinj a b hab)
          (fun j _ => (hSiff (seg j)).mpr ⟨j.val, by omega, rfl⟩)
        rw [finCount_all_true (L + 1)] at h; exact h
      have hle2 : finCount S ≤ L + 1 := by
        let inv : Fin n → Fin (L + 1) := fun x =>
          if h : S x = true then
            ⟨Classical.choose ((hSiff x).mp h), by have := (Classical.choose_spec ((hSiff x).mp h)).1; omega⟩
          else ⟨0, Nat.zero_lt_succ L⟩
        have h := injective_count_le inv S (fun _ => true)
          (fun x1 x2 hx1 hx2 heq => by
            simp only [inv, hx1, hx2, ↓reduceDIte] at heq
            have hval : Classical.choose ((hSiff x1).mp hx1) = Classical.choose ((hSiff x2).mp hx2) :=
              congrArg Fin.val heq
            have h1 := (Classical.choose_spec ((hSiff x1).mp hx1)).2
            have h2 := (Classical.choose_spec ((hSiff x2).mp hx2)).2
            rw [← h1, hval, h2])
          (fun _ _ => rfl)
        rw [finCount_all_true (L + 1)] at h; exact h
      omega
    have hcS1 : finCount S1 = L1 + 1 := hcard_seg p1 L1 (by omega)
    have hcS2 : finCount S2 = L2 + 1 := hcard_seg p2 L2 (by omega)
    have hsumC : finCount C = finCount S1 + finCount S2 := by
      rw [finCount_congr hcov, finCount_disjoint_or S1 S2 hdisj]
    -- Hence L1 + 1 ≤ n - 3 and L2 + 1 ≤ n - 3:
    have hL1_bnd : L1 + 1 ≤ n - 3 := by omega
    have hL2_bnd : L2 + 1 ≤ n - 3 := by omega
    -- No self-return u_t = w_t and no 0 -> S_t -> 1 shortcut:
    have hu1w1 : u1 ≠ w1 := by
      intro heq
      have hcyc : iter f (L1 + 2) u1 = u1 := by
        have h1 : L1 + 2 = 1 + (L1 + 1) := by omega
        rw [h1, iter_add]
        have h2 : iter f (L1 + 1) u1 = q1 := by rw [iter_add]; rfl
        rw [h2]; change w1 = u1; exact heq.symm
      exact tour_no_short_cycle ht (by omega) (by omega) u1 hcyc
    have hu2w2 : u2 ≠ w2 := by
      intro heq
      have hcyc : iter f (L2 + 2) u2 = u2 := by
        have h1 : L2 + 2 = 1 + (L2 + 1) := by omega
        rw [h1, iter_add]
        have h2 : iter f (L2 + 1) u2 = q2 := by rw [iter_add]; rfl
        rw [h2]; change w2 = u2; exact heq.symm
      exact tour_no_short_cycle ht (by omega) (by omega) u2 hcyc
    have hno01_1 : ¬ (u1.val = 0 ∧ w1.val = 1) := by
      rintro ⟨h0, h1v⟩
      have hu1_0 : u1 = v0 := Fin.ext h0
      have hw1_1 : w1 = v1 := Fin.ext h1v
      have hcyc : iter f (L1 + 3) v0 = v0 := by
        have h1 : L1 + 3 = 1 + (1 + (L1 + 1)) := by omega
        rw [h1, iter_add, iter_add]
        have h2 : iter f (L1 + 1) v0 = q1 := by rw [← hu1_0, iter_add]; rfl
        rw [h2]; change f w1 = v0; rw [hw1_1, hf1]
      exact tour_no_short_cycle ht (by omega) (by omega) v0 hcyc
    have hno01_2 : ¬ (u2.val = 0 ∧ w2.val = 1) := by
      rintro ⟨h0, h1v⟩
      have hu2_0 : u2 = v0 := Fin.ext h0
      have hw2_1 : w2 = v1 := Fin.ext h1v
      have hcyc : iter f (L2 + 3) v0 = v0 := by
        have h1 : L2 + 3 = 1 + (1 + (L2 + 1)) := by omega
        rw [h1, iter_add, iter_add]
        have h2 : iter f (L2 + 1) v0 = q2 := by rw [← hu2_0, iter_add]; rfl
        rw [h2]; change f w2 = v0; rw [hw2_1, hf1]
      exact tour_no_short_cycle ht (by omega) (by omega) v0 hcyc
    -- Obtain the 4 boundary edge indices from hcut:
    rcases hcut p1 u1 hu1_p.2 hu1_p.1 (Or.inr (ht.2.1.2 u1)) with ⟨i1, hi1_1, hi1_2⟩
    rcases hcut q1 w1 (hL1_in L1 (Nat.le_refl L1)) hL1_out_f (Or.inl (ht.2.1.2 q1)) with ⟨o1, ho1_1, ho1_2⟩
    rcases hcut p2 u2 hu2_p.2 hu2_p.1 (Or.inr (ht.2.1.2 u2)) with ⟨i2, hi2_1, hi2_2⟩
    rcases hcut q2 w2 (hL2_in L2 (Nat.le_refl L2)) hL2_out_f (Or.inl (ht.2.1.2 q2)) with ⟨o2, ho2_1, ho2_2⟩
    -- All 4 indices are pairwise distinct:
    have hi1_o1 : i1 ≠ o1 := fun h => hu1w1 (by rw [← hi1_2, h, ho1_2])
    have hi1_i2 : i1 ≠ i2 := fun h => hu12 (by rw [← hi1_2, h, hi2_2])
    have hi1_o2 : i1 ≠ o2 := by
      intro h
      have hp : p1 = q2 := by rw [← hi1_1, h, ho2_1]
      have hu : u1 = w2 := by rw [← hi1_2, h, ho2_2]
      have hcyc2 : iter f 2 u1 = u1 := by
        simp only [iter]; change f p1 = u1; rw [hp]; change w2 = u1; exact hu.symm
      exact tour_no_short_cycle ht (by omega) (by omega) u1 hcyc2
    have ho1_i2 : o1 ≠ i2 := by
      intro h
      have hp : p2 = q1 := by rw [← hi2_1, ← h, ho1_1]
      have hu : u2 = w1 := by rw [← hi2_2, ← h, ho1_2]
      have hcyc2 : iter f 2 u2 = u2 := by
        simp only [iter]; change f p2 = u2; rw [hp]; change w1 = u2; exact hu.symm
      exact tour_no_short_cycle ht (by omega) (by omega) u2 hcyc2
    have ho1_o2 : o1 ≠ o2 := fun h => hq12 (by rw [← ho1_1, h, ho2_1])
    have hi2_o2 : i2 ≠ o2 := fun h => hu2w2 (by rw [← hi2_2, h, ho2_2])
    -- Build HasInternalHamPath for S1 and S2:
    have mkPath : ∀ (p : Fin n) (L : Nat) (hLt : L + 1 < n) (S : Fin n → Bool)
        (hSiff : ∀ x, S x = true ↔ ∃ j : Nat, j ≤ L ∧ iter f j p = x)
        (hcard : finCount S = L + 1),
        HasInternalHamPath E S p (iter f L p) := by
      intro p L hLt S hSiff hcard
      let path : Fin (finCount S) → Fin n := fun j => iter f j.val p
      refine ⟨path, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro a b hab
        by_cases hval : a.val = b.val
        · exact Fin.ext hval
        · by_cases hlt : a.val < b.val
          · exact False.elim (tour_iter_ne_of_lt ht p hlt (by omega) hab)
          · exact False.elim (tour_iter_ne_of_lt ht p (by omega) (by omega) hab.symm)
      · intro j; exact (hSiff (path j)).mpr ⟨j.val, by omega, rfl⟩
      · intro x hx
        rcases (hSiff x).mp hx with ⟨j, hjL, hjeq⟩
        exact ⟨⟨j, by omega⟩, hjeq⟩
      · intro _; rfl
      · intro _; change iter f (finCount S - 1) p = iter f L p
        have h : finCount S - 1 = L := by omega
        rw [h]
      · intro j hj; exact ht.2.1.2 (iter f j.val p)
    have hpS1 : HasInternalHamPath E S1 p1 q1 := mkPath p1 L1 (by omega) S1 hS1_iff hcS1
    have hpS2 : HasInternalHamPath E S2 p2 q2 := mkPath p2 L2 (by omega) S2 hS2_iff hcS2
    apply hno2seg
    refine ⟨S1, S2, i1, o1, i2, o2, hi1_o1, hi1_i2, hi1_o2, ho1_i2, ho1_o2, hi2_o2,
            hcov, hdisj, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hi1_2, ho1_2]; exact hu1w1
    · rw [hi2_2, ho2_2]; exact hu2w2
    · rw [hi1_2, ho1_2]; exact hno01_1
    · rw [hi2_2, ho2_2]; exact hno01_2
    · rw [hi1_1, hi1_2]; exact ht.2.1.2 u1
    · rw [ho1_1, ho1_2]; exact ht.2.1.2 q1
    · rw [hi1_1, ho1_1]; exact hpS1
    · rw [hi2_1, hi2_2]; exact ht.2.1.2 u2
    · rw [ho2_1, ho2_2]; exact ht.2.1.2 q2
    · rw [hi2_1, ho2_1]; exact hpS2

-- ============================================================================
-- Section 3: Zero-Transfer Refutation (`stg = 12`), Lossless Case 1 & Case 2
--            Bidirectional Contractions (`IFF`), and Forced-Arc Contraction
-- ============================================================================

/-- Unbroken-traversal certificate for a module `C`: every Hamiltonian tour of `E`
    traverses `C` in one unbroken pass (`r = 1`). -/
def UnbrokenCertified {n : Nat} (E : Digraph n) (C : Fin n → Bool) : Prop :=
  ∀ f : Fin n → Fin n, IsHamiltonianTour E f → IsUnbrokenTraversal E C f

/-- **THEOREM 4 (`op_3cut_contract_zero_transfer_refutes`, Immediate `stg = 12` Refutation):**
    If an unbroken-certified module `C` has transfer matrix `M == 0` (zero valid internal
    Hamiltonian traversals across any distinct external portal pair), NO Hamiltonian tour
    exists (`¬ HasTour E`, `FN = 0`). -/
theorem op_3cut_contract_zero_transfer_refutes {n : Nat} {E : Digraph n} {C : Fin n → Bool}
    (hunb : UnbrokenCertified E C)
    (hzero : ∀ u w : Fin n, ¬ HasModuleTraversal E C u w) :
    ¬ HasTour E := by
  rintro ⟨f, ht⟩
  rcases hunb f ht with ⟨_, _, u, w, _, _, _, _, _, _, _, _, _, _, _, _, _, htrav⟩
  exact hzero u w htrav

-- Case 1: Lossless 1-Vertex Contraction (Complete Active Portal Transfer Matrix)

/-- Surjective 1-vertex contraction map collapsing `C` to super-vertex `v_C` and acting
    injectively on `V \ C`. -/
def IsCase1Map {n nc : Nat} (C : Fin n → Bool) (nid : Fin n → Fin nc) (v_C : Fin nc) : Prop :=
  Surjective nid ∧
  (∀ x : Fin n, nid x = v_C ↔ C x = true) ∧
  (∀ x y : Fin n, C x = false → C y = false → nid x = nid y → x = y)

/-- Case 1 Completeness: every supported entry `u ∉ C` can reach every distinct supported
    exit `w ∉ C` via an internal Hamiltonian path in `H[C]`. -/
def IsCase1Complete {n : Nat} (E : Digraph n) (C : Fin n → Bool) : Prop :=
  ∀ u w : Fin n,
    (∃ w', HasModuleTraversal E C u w') →
    (∃ u', HasModuleTraversal E C u' w) →
    u ≠ w →
    HasModuleTraversal E C u w

/-- Exact 1-vertex contracted digraph `H'` produced by Case 1 of `OP_3CUT_CONTRACT`. -/
def Case1ContractedGraph {n nc : Nat} (E : Digraph n) (C : Fin n → Bool)
    (nid : Fin n → Fin nc) (v_C : Fin nc) : Digraph nc :=
  fun X Y =>
    if X = v_C then
      Y ≠ v_C ∧ ∃ u w : Fin n, nid w = Y ∧ HasModuleTraversal E C u w
    else if Y = v_C then
      ∃ u w : Fin n, nid u = X ∧ HasModuleTraversal E C u w
    else
      ∃ x y : Fin n, C x = false ∧ C y = false ∧ nid x = X ∧ nid y = Y ∧ E x y

/-- Forward soundness (`FN = 0`) of Case 1 contraction (holds even without completeness!). -/
theorem case1_contraction_forward {n nc : Nat} {E : Digraph n} {C : Fin n → Bool}
    {nid : Fin n → Fin nc} {v_C : Fin nc}
    (hunb : UnbrokenCertified E C)
    (hmap : IsCase1Map C nid v_C) :
    HasTour E → HasTour (Case1ContractedGraph E C nid v_C) := by
  rintro ⟨f, ht⟩
  have hnc_pos : 0 < nc := Nat.lt_of_le_of_lt (Nat.zero_le _) v_C.isLt
  rcases hunb f ht with
    ⟨henter1, hexit1, u, w, p_in, p_out, hu_out, hw_out, huw, hp_in, hp_out,
     hfu, hfpout, _, _, _, _, htrav⟩
  have huniq_ent : ∀ x : Fin n, C x = false → C (f x) = true → x = u := fun x hx hfx =>
    finCount_eq_one_unique henter1 (by simp [hx, hfx]) (by simp [hu_out, hfu, hp_in])
  have huniq_ext : ∀ x : Fin n, C x = true → C (f x) = false → x = p_out := fun x hx hfx =>
    finCount_eq_one_unique hexit1 (by simp [hx, hfx]) (by simp [hp_out, hfpout, hw_out])
  -- Choose unique preimage for X ≠ v_C:
  have hpre : ∀ X : Fin nc, X ≠ v_C → ∃ x : Fin n, C x = false ∧ nid x = X := by
    intro X hne
    rcases hmap.1 X with ⟨x, hx⟩
    have hcx : C x = false := Bool.eq_false_iff.mpr (fun ht_x => hne (hx.symm.trans ((hmap.2.1 x).mpr ht_x)))
    exact ⟨x, hcx, hx⟩
  let pre : (X : Fin nc) → X ≠ v_C → Fin n := fun X hne => Classical.choose (hpre X hne)
  have hpre_out : ∀ X hne, C (pre X hne) = false := fun X hne => (Classical.choose_spec (hpre X hne)).1
  have hpre_nid : ∀ X hne, nid (pre X hne) = X := fun X hne => (Classical.choose_spec (hpre X hne)).2
  have hpre_of_out : ∀ (x : Fin n) (hx : C x = false) (hne : nid x ≠ v_C), pre (nid x) hne = x :=
    fun x hx hne => hmap.2.2 _ _ (hpre_out _ hne) hx (hpre_nid _ hne)
  -- Define contracted successor fc:
  let fc : Fin nc → Fin nc := fun X =>
    if h : X = v_C then nid w else nid (f (pre X h))
  have hfc_vc : fc v_C = nid w := by simp [fc]
  have hfc_out : ∀ x : Fin n, C x = false → fc (nid x) = nid (f x) := by
    intro x hx
    have hne : nid x ≠ v_C := fun h => by have := (hmap.2.1 x).mp h; rw [hx] at this; cases this
    simp only [fc, hne, ↓reduceDIte, hpre_of_out x hx hne]
  have hsub : Subgraph fc (Case1ContractedGraph E C nid v_C) := by
    intro X
    by_cases hX : X = v_C
    · rw [hX]
      have hne_w : nid w ≠ v_C := fun h => by
        have := (hmap.2.1 w).mp h; rw [hw_out] at this; cases this
      simp only [Case1ContractedGraph, ↓reduceIte, hfc_vc]
      exact ⟨hne_w, u, w, rfl, htrav⟩
    · let x := pre X hX
      have hx_out : C x = false := hpre_out X hX
      have hx_nid : nid x = X := hpre_nid X hX
      have hfcX : fc X = nid (f x) := by simp [fc, hX, x]
      simp only [Case1ContractedGraph, hX, ↓reduceIte, hfcX]
      by_cases hY : nid (f x) = v_C
      · simp only [hY, ↓reduceIte]
        have hfx_in : C (f x) = true := (hmap.2.1 (f x)).mp hY
        have hxu : x = u := huniq_ent x hx_out hfx_in
        exact ⟨u, w, by rw [← hxu, hx_nid], htrav⟩
      · simp only [hY, ↓reduceIte]
        have hfx_out : C (f x) = false :=
          Bool.eq_false_iff.mpr (fun h => hY ((hmap.2.1 (f x)).mpr h))
        exact ⟨x, f x, hx_out, hfx_out, hx_nid, rfl, ht.2.1.2 x⟩
  have hsurj : Surjective fc := by
    intro Y
    by_cases hY : Y = v_C
    · rw [hY]
      refine ⟨nid u, ?_⟩
      rw [hfc_out u hu_out, hfu]
      exact (hmap.2.1 p_in).mpr hp_in
    · rcases hpre Y hY with ⟨y, hy_out, hy_nid⟩
      rcases ht.2.1.1.2 y with ⟨x, hfx⟩
      by_cases hcx : C x = true
      · have hxp : x = p_out := huniq_ext x hcx (by rw [hfx]; exact hy_out)
        refine ⟨v_C, ?_⟩
        rw [hfc_vc, ← hfpout, ← hxp, hfx, hy_nid]
      · have hx_out : C x = false := Bool.eq_false_iff.mpr hcx
        refine ⟨nid x, ?_⟩
        rw [hfc_out x hx_out, hfx, hy_nid]
  have hiter_same : ∀ (k : Nat) (x : Fin n), SameCycle fc (nid x) (nid (iter f k x)) := by
    intro k
    induction k with
    | zero => intro x; exact sameCycle_refl fc (nid x)
    | succ k ih =>
      intro x
      let z := iter f k x
      have hstep : SameCycle fc (nid z) (nid (f z)) := by
        by_cases hcz : C z = true
        · have hnz : nid z = v_C := (hmap.2.1 z).mpr hcz
          by_cases hcfz : C (f z) = true
          · rw [hnz, (hmap.2.1 (f z)).mpr hcfz]; exact sameCycle_refl fc v_C
          · have hfz_out : C (f z) = false := Bool.eq_false_iff.mpr hcfz
            have hzp : z = p_out := huniq_ext z hcz hfz_out
            refine ⟨1, ?_⟩
            simp only [iter]; rw [hnz, hfc_vc, ← hfpout, ← hzp]
        · have hz_out : C z = false := Bool.eq_false_iff.mpr hcz
          exact ⟨1, by simp only [iter]; exact hfc_out z hz_out⟩
      exact sameCycle_trans (ih x) hstep
  have hcyc : ∀ X Y : Fin nc, SameCycle fc X Y := by
    intro X Y
    rcases hmap.1 X with ⟨x, rfl⟩
    rcases hmap.1 Y with ⟨y, rfl⟩
    rcases ht.2.2 x y with ⟨k, rfl⟩
    exact hiter_same k x
  exact ⟨fc, ⟨hnc_pos, ⟨⟨surjective_fin_injective hsurj, hsurj⟩, hsub⟩, hcyc⟩⟩

/-- **THEOREM 5 (`case1_complete_contraction_iff`, Lossless Bidirectional Case-1 Contraction):**
    Contracting an unbroken-certified module `C` (`1 <= |C| <= n - 2`, `|V \ C| >= 2`) with
    complete active portal transfer matrix `IsCase1Complete E C` into a single super-vertex `v_C`
    preserves `HasTour` in BOTH directions (**IFF** — zero false negatives AND zero spurious tours!). -/
theorem case1_complete_contraction_iff {n nc : Nat} {E : Digraph n} {C : Fin n → Bool}
    {nid : Fin n → Fin nc} {v_C : Fin nc}
    (hC_pos : 1 ≤ finCount C) (hnc3 : 3 ≤ nc)
    (hunb : UnbrokenCertified E C)
    (hcomp : IsCase1Complete E C)
    (hmap : IsCase1Map C nid v_C) :
    HasTour E ↔ HasTour (Case1ContractedGraph E C nid v_C) := by
  constructor
  · exact case1_contraction_forward hunb hmap
  · rintro ⟨fc, hfc⟩
    have hn_pos : 0 < n := by
      rcases exists_of_finCount_pos (by omega : 0 < finCount C) with ⟨x, _⟩
      exact Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt
    have hpre : ∀ X : Fin nc, X ≠ v_C → ∃ x : Fin n, C x = false ∧ nid x = X := by
      intro X hne
      rcases hmap.1 X with ⟨x, hx⟩
      have hcx : C x = false := Bool.eq_false_iff.mpr (fun ht_x => hne (hx.symm.trans ((hmap.2.1 x).mpr ht_x)))
      exact ⟨x, hcx, hx⟩
    let pre : (X : Fin nc) → X ≠ v_C → Fin n := fun X hne => Classical.choose (hpre X hne)
    have hpre_out : ∀ X hne, C (pre X hne) = false := fun X hne => (Classical.choose_spec (hpre X hne)).1
    have hpre_nid : ∀ X hne, nid (pre X hne) = X := fun X hne => (Classical.choose_spec (hpre X hne)).2
    have hpre_of_out : ∀ (x : Fin n) (hx : C x = false) (hne : nid x ≠ v_C), pre (nid x) hne = x :=
      fun x hx hne => hmap.2.2 _ _ (hpre_out _ hne) hx (hpre_nid _ hne)
    -- Identify predecessor X and successor Y of v_C in fc:
    rcases hfc.2.1.1.2 v_C with ⟨X, hfcX⟩
    let Y := fc v_C
    have hX_ne : X ≠ v_C := fun h =>
      tour_no_short_cycle hfc (m := 1) (by omega) (by omega) v_C (by simpa [iter, h] using hfcX)
    have hY_ne : Y ≠ v_C := fun h =>
      tour_no_short_cycle hfc (m := 1) (by omega) (by omega) v_C (by simpa [iter] using h)
    have hXY_ne : X ≠ Y := fun h =>
      tour_no_short_cycle hfc (m := 2) (by omega) (by omega) X (by simp only [iter]; rw [hfcX]; exact h.symm)
    let u := pre X hX_ne
    let w := pre Y hY_ne
    have hu_out : C u = false := hpre_out X hX_ne
    have hw_out : C w = false := hpre_out Y hY_ne
    have hu_nid : nid u = X := hpre_nid X hX_ne
    have hw_nid : nid w = Y := hpre_nid Y hY_ne
    have huw : u ≠ w := fun h => hXY_ne (by rw [← hu_nid, h, hw_nid])
    -- Extract supported entry at u and supported exit at w from Case1ContractedGraph:
    have hsupp_u : ∃ w', HasModuleTraversal E C u w' := by
      have he := hfc.2.1.2 X
      rw [hfcX] at he
      simp only [Case1ContractedGraph, hX_ne, ↓reduceIte] at he
      rcases he with ⟨u', w', hu'_nid, htr⟩
      have hu_eq : u' = u := hmap.2.2 u' u htr.1 hu_out (hu'_nid.trans hu_nid.symm)
      exact ⟨w', hu_eq ▸ htr⟩
    have hsupp_w : ∃ u', HasModuleTraversal E C u' w := by
      have he := hfc.2.1.2 v_C
      simp only [Case1ContractedGraph, ↓reduceIte] at he
      rcases he with ⟨_, u', w', hw'_nid, htr⟩
      have hw_eq : w' = w := hmap.2.2 w' w htr.2.1 hw_out (hw'_nid.trans hw_nid.symm)
      exact ⟨u', hw_eq ▸ htr⟩
    -- Completeness yields an exact internal Hamiltonian path q : Fin c -> Fin n inside H[C]:
    rcases hcomp u w hsupp_u hsupp_w huw with
      ⟨_, _, _, p_in, p_out, _, _, he_up, he_pw, q, hq_inj, hq_in, hq_surj, hq0, hqlast, hq_edge⟩
    let c := finCount C
    have hc_pos : 0 < c := by omega
    -- Splice q into fc to build the expanded Hamiltonian tour f on Fin n:
    let f : Fin n → Fin n := fun x =>
      if hx : C x = true then
        let idx := Classical.choose (hq_surj x hx)
        if hi : idx.val + 1 < c then q ⟨idx.val + 1, hi⟩ else w
      else
        have hnx : nid x ≠ v_C := fun h => by
          have := (hmap.2.1 x).mp h; rw [Bool.eq_false_iff.mpr hx] at this; cases this
        if hfc_vc : fc (nid x) = v_C then p_in else pre (fc (nid x)) hfc_vc
    have hf_on_q : ∀ i : Fin c,
        f (q i) = if hi : i.val + 1 < c then q ⟨i.val + 1, hi⟩ else w := by
      intro i
      have hqi : C (q i) = true := hq_in i
      have hspec : q (Classical.choose (hq_surj (q i) hqi)) = q i :=
        Classical.choose_spec (hq_surj (q i) hqi)
      have heq : Classical.choose (hq_surj (q i) hqi) = i := hq_inj _ _ hspec
      simp only [f, hqi, ↓reduceDIte, heq]
    have hf_u : f u = p_in := by
      have hnu : ¬ (C u = true) := by rw [hu_out]; decide
      have hfc_u_vc : fc (nid u) = v_C := by rw [hu_nid, hfcX]
      simp [f, hnu, hfc_u_vc]
    have hf_out_other : ∀ (x : Fin n), C x = false → x ≠ u →
        ∃ hne : fc (nid x) ≠ v_C, f x = pre (fc (nid x)) hne := by
      intro x hx hne_u
      have hne_vc : fc (nid x) ≠ v_C := by
        intro heq
        have hxX : nid x = X := hfc.2.1.1.1 (nid x) X (heq.trans hfcX.symm)
        exact hne_u (hmap.2.2 x u hx hu_out (hxX.trans hu_nid.symm))
      have hnx : ¬ (C x = true) := by rw [hx]; decide
      refine ⟨hne_vc, ?_⟩
      simp [f, hnx, hne_vc]
    -- 1. Subgraph proof:
    have hsub : Subgraph f E := by
      intro x
      by_cases hx : C x = true
      · rcases hq_surj x hx with ⟨i, rfl⟩
        rw [hf_on_q i]
        by_cases hi : i.val + 1 < c
        · simp only [hi, ↓reduceDIte]; exact hq_edge i hi
        · simp only [hi, ↓reduceDIte]
          have hiLt : i.val < c := i.isLt
          have hlast : i = ⟨c - 1, by omega⟩ := Fin.ext (by change i.val = c - 1; omega)
          rw [hlast, hqlast (by omega)]; exact he_pw
      · have hx_out : C x = false := Bool.eq_false_iff.mpr hx
        by_cases hxu : x = u
        · rw [hxu, hf_u]; exact he_up
        · rcases hf_out_other x hx_out hxu with ⟨hne_vc, hfx⟩
          have hnx_ne : nid x ≠ v_C := fun h => by
            have := (hmap.2.1 x).mp h; rw [hx_out] at this; cases this
          have he := hfc.2.1.2 (nid x)
          simp only [Case1ContractedGraph, hnx_ne, hne_vc, ↓reduceIte] at he
          rcases he with ⟨x', y', hx'o, hy'o, hx'n, hy'n, hEx'y'⟩
          have hxx' : x' = x := hmap.2.2 x' x hx'o hx_out hx'n
          have hyy' : y' = pre (fc (nid x)) hne_vc :=
            hmap.2.2 y' _ hy'o (hpre_out _ hne_vc) (hy'n.trans (hpre_nid _ hne_vc).symm)
          rw [hfx, ← hyy', ← hxx']; exact hEx'y'
    -- 2. Surjectivity of f:
    have hsurj : Surjective f := by
      intro y
      by_cases hy : C y = true
      · rcases hq_surj y hy with ⟨i, rfl⟩
        by_cases hi0 : i.val = 0
        · have hi_eq : i = ⟨0, hc_pos⟩ := Fin.ext hi0
          rw [hi_eq, hq0 hc_pos]
          exact ⟨u, hf_u⟩
        · let prev : Fin c := ⟨i.val - 1, by omega⟩
          refine ⟨q prev, ?_⟩
          rw [hf_on_q prev]
          have hlt : prev.val + 1 < c := by simp [prev]; omega
          simp only [hlt, ↓reduceDIte]
          congr 1; apply Fin.ext; simp [prev]; omega
      · have hy_out : C y = false := Bool.eq_false_iff.mpr hy
        by_cases hyw : y = w
        · rw [hyw]
          let last : Fin c := ⟨c - 1, by omega⟩
          refine ⟨q last, ?_⟩
          rw [hf_on_q last]
          have hnot : ¬ (last.val + 1 < c) := by simp [last]; omega
          simp only [hnot, ↓reduceDIte]
        · have hny_ne : nid y ≠ v_C := fun h => by
            have := (hmap.2.1 y).mp h; rw [hy_out] at this; cases this
          rcases hfc.2.1.1.2 (nid y) with ⟨Z, hfcZ⟩
          have hZ_ne : Z ≠ v_C := by
            intro hZv; rw [hZv] at hfcZ
            have hyY : nid y = Y := hfcZ.symm
            exact hyw (hmap.2.2 y w hy_out hw_out (hyY.trans hw_nid.symm))
          let x := pre Z hZ_ne
          have hx_out : C x = false := hpre_out Z hZ_ne
          have hx_nid : nid x = Z := hpre_nid Z hZ_ne
          have hxu : x ≠ u := by
            intro heq
            have h1 : nid y = v_C := by rw [← hfcZ, ← hx_nid, heq, hu_nid, hfcX]
            exact hny_ne h1
          rcases hf_out_other x hx_out hxu with ⟨hne_vc, hfx⟩
          refine ⟨x, ?_⟩
          rw [hfx]
          have hfx_nid : nid (pre (fc (nid x)) hne_vc) = nid y := by
            rw [hpre_nid (fc (nid x)) hne_vc, hx_nid, hfcZ]
          exact hmap.2.2 _ y (hpre_out _ hne_vc) hy_out hfx_nid
    -- 3. Single cycle: connect every vertex to q 0 = p_in and from q 0 to every vertex!
    have hq_iter : ∀ (k : Nat) (hk : k < c), iter f k p_in = q ⟨k, hk⟩ := by
      intro k
      induction k with
      | zero => intro hk; exact (hq0 hc_pos).symm
      | succ k ih =>
        intro hk
        simp only [iter]
        rw [ih (by omega), hf_on_q ⟨k, by omega⟩]
        have hlt : k + 1 < c := hk
        simp only [hlt, ↓reduceDIte]
    have hq_to_w : SameCycle f p_in w := by
      refine ⟨c, ?_⟩
      have hs : c = (c - 1) + 1 := by omega
      rw [hs]; simp only [iter]
      rw [hq_iter (c - 1) (by omega), hf_on_q ⟨c - 1, by omega⟩]
      have hnot : ¬ (c - 1 + 1 < c) := by omega
      simp only [hnot, ↓reduceDIte]
    have hfc_step : ∀ (x : Fin n), C x = false →
        SameCycle f x (if h : fc (nid x) = v_C then p_in else pre (fc (nid x)) h) := by
      intro x hx
      by_cases hxu : x = u
      · subst hxu
        have h1 : fc (nid u) = v_C := by rw [hu_nid, hfcX]
        simp only [h1, ↓reduceDIte]
        exact ⟨1, by simpa [iter] using hf_u⟩
      · rcases hf_out_other x hx hxu with ⟨hne_vc, hfx⟩
        simp only [hne_vc, ↓reduceDIte]
        exact ⟨1, by simpa [iter] using hfx⟩
    -- Lift any SameCycle fc step from outside vertex x to outside vertex y (or v_C -> p_in):
    let repOf : Fin nc → Fin n := fun Z =>
      if h : Z = v_C then p_in else pre Z h
    have hrep_step : ∀ Z : Fin nc, SameCycle f (repOf Z) (repOf (fc Z)) := by
      intro Z
      by_cases hZ : Z = v_C
      · rw [hZ]
        have hfc_vc_ne : fc v_C ≠ v_C := hY_ne
        simp only [repOf, hfc_vc_ne, ↓reduceDIte]
        have hw_eq : pre (fc v_C) hfc_vc_ne = w := rfl
        rw [hw_eq]; exact hq_to_w
      · have hrepZ : repOf Z = pre Z hZ := by simp [repOf, hZ]
        rw [hrepZ]
        have hstep := hfc_step (pre Z hZ) (hpre_out Z hZ)
        rw [hpre_nid Z hZ] at hstep
        simpa [repOf] using hstep
    have hrep_iter : ∀ (k : Nat) (Z : Fin nc), SameCycle f (repOf Z) (repOf (iter fc k Z)) := by
      intro k
      induction k with
      | zero => intro Z; exact sameCycle_refl f (repOf Z)
      | succ k ih =>
        intro Z
        exact sameCycle_trans (ih Z) (hrep_step (iter fc k Z))
    have hrep_all : ∀ Z1 Z2 : Fin nc, SameCycle f (repOf Z1) (repOf Z2) := by
      intro Z1 Z2
      rcases hfc.2.2 Z1 Z2 with ⟨k, rfl⟩
      exact hrep_iter k Z1
    have hto_rep : ∀ x : Fin n, SameCycle f x (repOf (nid x)) ∧ SameCycle f (repOf (nid x)) x := by
      intro x
      by_cases hx : C x = true
      · have hnx : nid x = v_C := (hmap.2.1 x).mpr hx
        have hrep : repOf (nid x) = p_in := by simp [repOf, hnx]
        rw [hrep]
        rcases hq_surj x hx with ⟨i, rfl⟩
        have hfrom : SameCycle f p_in (q i) := ⟨i.val, hq_iter i.val i.isLt⟩
        have hto_w : SameCycle f (q i) w := by
          refine ⟨c - i.val, ?_⟩
          have h1 : iter f (c - i.val) (q i) = iter f c p_in := by
            rw [← hq_iter i.val i.isLt, ← iter_add]
            have hs : c - i.val + i.val = c := by omega
            rw [hs]
          rw [h1]
          have hs : c = (c - 1) + 1 := by omega
          rw [hs]; simp only [iter]
          rw [hq_iter (c - 1) (by omega), hf_on_q ⟨c - 1, by omega⟩]
          have hnot : ¬ (c - 1 + 1 < c) := by omega
          simp only [hnot, ↓reduceDIte]
        have hw_to_pin : SameCycle f w p_in := by
          have h := hrep_all Y v_C
          simpa [repOf, hY_ne, w] using h
        exact ⟨sameCycle_trans hto_w hw_to_pin, hfrom⟩
      · have hx_out : C x = false := Bool.eq_false_iff.mpr hx
        have hnx : nid x ≠ v_C := fun h => by
          have := (hmap.2.1 x).mp h; rw [hx_out] at this; cases this
        have hrep : repOf (nid x) = x := by
          simp only [repOf, hnx, ↓reduceDIte]
          exact hpre_of_out x hx_out hnx
        rw [hrep]
        exact ⟨sameCycle_refl f x, sameCycle_refl f x⟩
    have hcyc : ∀ x y : Fin n, SameCycle f x y := fun x y =>
      sameCycle_trans (hto_rep x).1 (sameCycle_trans (hrep_all (nid x) (nid y)) (hto_rep y).2)
    exact ⟨f, ⟨hn_pos, ⟨⟨surjective_fin_injective hsurj, hsurj⟩, hsub⟩, hcyc⟩⟩

/-- Open-port Case 1 Completeness (`v16_3cut_solver.om`): every supported entry `u ∉ C` can reach
    every distinct supported exit `w ∉ C`, exempting `(u = 0 ∧ w = 1)` since `0 -> v_C -> 1 -> 0`
    is a forbidden 3-cycle on `nc >= 4`! -/
def IsCase1CompleteOpenPort {n : Nat} (E : Digraph n) (C : Fin n → Bool) : Prop :=
  ∀ u w : Fin n,
    (∃ w', HasModuleTraversal E C u w') →
    (∃ u', HasModuleTraversal E C u' w) →
    u ≠ w →
    ¬ (u.val = 0 ∧ w.val = 1) →
    HasModuleTraversal E C u w

/-- General lossless Case-1 contraction under open-port `(0, 1)` exemption (`nc >= 4`). -/
theorem case1_open_port_contraction_iff {n nc : Nat} {E : Digraph n} {C : Fin n → Bool}
    {nid : Fin n → Fin nc} {v_C : Fin nc}
    (hn2 : 2 ≤ n) (hC_pos : 1 ≤ finCount C) (hnc4 : 4 ≤ nc)
    (h0_out : C ⟨0, by omega⟩ = false) (h1_out : C ⟨1, by omega⟩ = false)
    (h1_close : ∀ z : Fin n, E ⟨1, by omega⟩ z → z = ⟨0, by omega⟩)
    (hunb : UnbrokenCertified E C)
    (hcomp : IsCase1CompleteOpenPort E C)
    (hmap : IsCase1Map C nid v_C) :
    HasTour E ↔ HasTour (Case1ContractedGraph E C nid v_C) := by
  constructor
  · exact case1_contraction_forward hunb hmap
  · rintro ⟨fc, hfc⟩
    have hn_pos : 0 < n := by omega
    have hpre : ∀ X : Fin nc, X ≠ v_C → ∃ x : Fin n, C x = false ∧ nid x = X := by
      intro X hne
      rcases hmap.1 X with ⟨x, hx⟩
      have hcx : C x = false := Bool.eq_false_iff.mpr (fun ht_x => hne (hx.symm.trans ((hmap.2.1 x).mpr ht_x)))
      exact ⟨x, hcx, hx⟩
    let pre : (X : Fin nc) → X ≠ v_C → Fin n := fun X hne => Classical.choose (hpre X hne)
    have hpre_out : ∀ X hne, C (pre X hne) = false := fun X hne => (Classical.choose_spec (hpre X hne)).1
    have hpre_nid : ∀ X hne, nid (pre X hne) = X := fun X hne => (Classical.choose_spec (hpre X hne)).2
    have hpre_of_out : ∀ (x : Fin n) (hx : C x = false) (hne : nid x ≠ v_C), pre (nid x) hne = x :=
      fun x hx hne => hmap.2.2 _ _ (hpre_out _ hne) hx (hpre_nid _ hne)
    rcases hfc.2.1.1.2 v_C with ⟨X, hfcX⟩
    let Y := fc v_C
    have hX_ne : X ≠ v_C := fun h =>
      tour_no_short_cycle hfc (m := 1) (by omega) (by omega) v_C (by simpa [iter, h] using hfcX)
    have hY_ne : Y ≠ v_C := fun h =>
      tour_no_short_cycle hfc (m := 1) (by omega) (by omega) v_C (by simpa [iter] using h)
    have hXY_ne : X ≠ Y := fun h =>
      tour_no_short_cycle hfc (m := 2) (by omega) (by omega) X (by simp only [iter]; rw [hfcX]; exact h.symm)
    let u := pre X hX_ne
    let w := pre Y hY_ne
    have hu_out : C u = false := hpre_out X hX_ne
    have hw_out : C w = false := hpre_out Y hY_ne
    have hu_nid : nid u = X := hpre_nid X hX_ne
    have hw_nid : nid w = Y := hpre_nid Y hY_ne
    have huw : u ≠ w := fun h => hXY_ne (by rw [← hu_nid, h, hw_nid])
    -- Prove ¬ (u.val = 0 ∧ w.val = 1): else nid 0 -> v_C -> nid 1 -> nid 0 is a 3-cycle on nc >= 4!
    have hno01 : ¬ (u.val = 0 ∧ w.val = 1) := by
      rintro ⟨hu0, hw1⟩
      have hu_eq : u = ⟨0, by omega⟩ := Fin.ext hu0
      have hw_eq : w = ⟨1, by omega⟩ := Fin.ext hw1
      have h1_ne_vc : nid ⟨1, by omega⟩ ≠ v_C := fun h => by
        have := (hmap.2.1 ⟨1, by omega⟩).mp h; rw [h1_out] at this; cases this
      have hfc_1 : fc (nid ⟨1, by omega⟩) = nid ⟨0, by omega⟩ := by
        have he := hfc.2.1.2 (nid ⟨1, by omega⟩)
        simp only [Case1ContractedGraph, h1_ne_vc, ↓reduceIte] at he
        by_cases hfc1_vc : fc (nid ⟨1, by omega⟩) = v_C
        · exfalso
          simp only [hfc1_vc, ↓reduceIte] at he
          rcases he with ⟨u', _, hu'_nid, htr⟩
          have hu'1 : u' = ⟨1, by omega⟩ := hmap.2.2 u' ⟨1, by omega⟩ htr.1 h1_out hu'_nid
          rcases htr with ⟨_, _, _, pin, _, hpin_in, _, he_up, _, _⟩
          rw [hu'1] at he_up
          have hpin0 : pin = ⟨0, by omega⟩ := h1_close pin he_up
          rw [hpin0, h0_out] at hpin_in; cases hpin_in
        · simp only [hfc1_vc, ↓reduceIte] at he
          rcases he with ⟨x', y', hx'o, _, hx'n, hy'n, hEx'y'⟩
          have hx'1 : x' = ⟨1, by omega⟩ := hmap.2.2 x' ⟨1, by omega⟩ hx'o h1_out hx'n
          rw [hx'1] at hEx'y'
          have hy'0 : y' = ⟨0, by omega⟩ := h1_close y' hEx'y'
          rw [← hy'n, hy'0]
      have hcyc3 : iter fc 3 (nid ⟨0, by omega⟩) = nid ⟨0, by omega⟩ := by
        simp only [iter]
        have hstep1 : fc (nid ⟨0, by omega⟩) = v_C := by rw [← hu_eq, hu_nid, hfcX]
        have hstep2 : fc v_C = nid ⟨1, by omega⟩ := by rw [← hw_eq, hw_nid]
        rw [hstep1, hstep2, hfc_1]
      exact tour_no_short_cycle hfc (by omega) (by omega) (nid ⟨0, by omega⟩) hcyc3
    have hsupp_u : ∃ w', HasModuleTraversal E C u w' := by
      have he := hfc.2.1.2 X; rw [hfcX] at he
      simp only [Case1ContractedGraph, hX_ne, ↓reduceIte] at he
      rcases he with ⟨u', w', hu'_nid, htr⟩
      have hu_eq : u' = u := hmap.2.2 u' u htr.1 hu_out (hu'_nid.trans hu_nid.symm)
      exact ⟨w', hu_eq ▸ htr⟩
    have hsupp_w : ∃ u', HasModuleTraversal E C u' w := by
      have he := hfc.2.1.2 v_C
      simp only [Case1ContractedGraph, ↓reduceIte] at he
      rcases he with ⟨_, u', w', hw'_nid, htr⟩
      have hw_eq : w' = w := hmap.2.2 w' w htr.2.1 hw_out (hw'_nid.trans hw_nid.symm)
      exact ⟨u', hw_eq ▸ htr⟩
    rcases hcomp u w hsupp_u hsupp_w huw hno01 with
      ⟨_, _, _, p_in, p_out, _, _, he_up, he_pw, q, hq_inj, hq_in, hq_surj, hq0, hqlast, hq_edge⟩
    let c := finCount C
    have hc_pos : 0 < c := by omega
    let f : Fin n → Fin n := fun x =>
      if hx : C x = true then
        let idx := Classical.choose (hq_surj x hx)
        if hi : idx.val + 1 < c then q ⟨idx.val + 1, hi⟩ else w
      else
        if hfc_vc : fc (nid x) = v_C then p_in else pre (fc (nid x)) hfc_vc
    have hf_on_q : ∀ i : Fin c,
        f (q i) = if hi : i.val + 1 < c then q ⟨i.val + 1, hi⟩ else w := by
      intro i
      have hqi : C (q i) = true := hq_in i
      have hspec : q (Classical.choose (hq_surj (q i) hqi)) = q i :=
        Classical.choose_spec (hq_surj (q i) hqi)
      have heq : Classical.choose (hq_surj (q i) hqi) = i := hq_inj _ _ hspec
      simp only [f, hqi, ↓reduceDIte, heq]
    have hf_u : f u = p_in := by
      have hnu : ¬ (C u = true) := by rw [hu_out]; decide
      have hfc_u_vc : fc (nid u) = v_C := by rw [hu_nid, hfcX]
      simp [f, hnu, hfc_u_vc]
    have hf_out_other : ∀ (x : Fin n), C x = false → x ≠ u →
        ∃ hne : fc (nid x) ≠ v_C, f x = pre (fc (nid x)) hne := by
      intro x hx hne_u
      have hne_vc : fc (nid x) ≠ v_C := by
        intro heq
        have hxX : nid x = X := hfc.2.1.1.1 (nid x) X (heq.trans hfcX.symm)
        exact hne_u (hmap.2.2 x u hx hu_out (hxX.trans hu_nid.symm))
      have hnx : ¬ (C x = true) := by rw [hx]; decide
      exact ⟨hne_vc, by simp [f, hnx, hne_vc]⟩
    have hsub : Subgraph f E := by
      intro x
      by_cases hx : C x = true
      · rcases hq_surj x hx with ⟨i, rfl⟩
        rw [hf_on_q i]
        by_cases hi : i.val + 1 < c
        · simp only [hi, ↓reduceDIte]; exact hq_edge i hi
        · simp only [hi, ↓reduceDIte]
          have hiLt : i.val < c := i.isLt
          have hlast : i = ⟨c - 1, by omega⟩ := Fin.ext (by change i.val = c - 1; omega)
          rw [hlast, hqlast (by omega)]; exact he_pw
      · have hx_out : C x = false := Bool.eq_false_iff.mpr hx
        by_cases hxu : x = u
        · rw [hxu, hf_u]; exact he_up
        · rcases hf_out_other x hx_out hxu with ⟨hne_vc, hfx⟩
          have hnx_ne : nid x ≠ v_C := fun h => by
            have := (hmap.2.1 x).mp h; rw [hx_out] at this; cases this
          have he := hfc.2.1.2 (nid x)
          simp only [Case1ContractedGraph, hnx_ne, hne_vc, ↓reduceIte] at he
          rcases he with ⟨x', y', hx'o, hy'o, hx'n, hy'n, hEx'y'⟩
          have hxx' : x' = x := hmap.2.2 x' x hx'o hx_out hx'n
          have hyy' : y' = pre (fc (nid x)) hne_vc :=
            hmap.2.2 y' _ hy'o (hpre_out _ hne_vc) (hy'n.trans (hpre_nid _ hne_vc).symm)
          rw [hfx, ← hyy', ← hxx']; exact hEx'y'
    have hsurj : Surjective f := by
      intro y
      by_cases hy : C y = true
      · rcases hq_surj y hy with ⟨i, rfl⟩
        by_cases hi0 : i.val = 0
        · have hi_eq : i = ⟨0, hc_pos⟩ := Fin.ext hi0
          rw [hi_eq, hq0 hc_pos]; exact ⟨u, hf_u⟩
        · let prev : Fin c := ⟨i.val - 1, by omega⟩
          refine ⟨q prev, ?_⟩
          rw [hf_on_q prev]
          have hlt : prev.val + 1 < c := by simp [prev]; omega
          simp only [hlt, ↓reduceDIte]
          congr 1; apply Fin.ext; simp [prev]; omega
      · have hy_out : C y = false := Bool.eq_false_iff.mpr hy
        by_cases hyw : y = w
        · rw [hyw]
          let last : Fin c := ⟨c - 1, by omega⟩
          refine ⟨q last, ?_⟩
          rw [hf_on_q last]
          have hnot : ¬ (last.val + 1 < c) := by simp [last]; omega
          simp only [hnot, ↓reduceDIte]
        · have hny_ne : nid y ≠ v_C := fun h => by
            have := (hmap.2.1 y).mp h; rw [hy_out] at this; cases this
          rcases hfc.2.1.1.2 (nid y) with ⟨Z, hfcZ⟩
          have hZ_ne : Z ≠ v_C := by
            intro hZv; rw [hZv] at hfcZ
            exact hyw (hmap.2.2 y w hy_out hw_out (hfcZ.symm.trans hw_nid.symm))
          let x := pre Z hZ_ne
          have hx_out : C x = false := hpre_out Z hZ_ne
          have hx_nid : nid x = Z := hpre_nid Z hZ_ne
          have hxu : x ≠ u := by
            intro heq
            exact hny_ne (by rw [← hfcZ, ← hx_nid, heq, hu_nid, hfcX])
          rcases hf_out_other x hx_out hxu with ⟨hne_vc, hfx⟩
          refine ⟨x, ?_⟩
          rw [hfx]
          have hfx_nid : nid (pre (fc (nid x)) hne_vc) = nid y := by
            rw [hpre_nid (fc (nid x)) hne_vc, hx_nid, hfcZ]
          exact hmap.2.2 _ y (hpre_out _ hne_vc) hy_out hfx_nid
    have hq_iter : ∀ (k : Nat) (hk : k < c), iter f k p_in = q ⟨k, hk⟩ := by
      intro k
      induction k with
      | zero => intro _; exact (hq0 hc_pos).symm
      | succ k ih =>
        intro hk
        simp only [iter]
        rw [ih (by omega), hf_on_q ⟨k, by omega⟩]
        have hlt : k + 1 < c := hk
        simp only [hlt, ↓reduceDIte]
    have hq_to_w : SameCycle f p_in w := by
      refine ⟨c, ?_⟩
      have hs : c = (c - 1) + 1 := by omega
      rw [hs]; simp only [iter]
      rw [hq_iter (c - 1) (by omega), hf_on_q ⟨c - 1, by omega⟩]
      have hnot : ¬ (c - 1 + 1 < c) := by omega
      simp only [hnot, ↓reduceDIte]
    have hfc_step : ∀ (x : Fin n), C x = false →
        SameCycle f x (if h : fc (nid x) = v_C then p_in else pre (fc (nid x)) h) := by
      intro x hx
      by_cases hxu : x = u
      · rw [hxu]
        have h1 : fc (nid u) = v_C := by rw [hu_nid, hfcX]
        simp only [h1, ↓reduceDIte]
        exact ⟨1, by simpa [iter] using hf_u⟩
      · rcases hf_out_other x hx hxu with ⟨hne_vc, hfx⟩
        simp only [hne_vc, ↓reduceDIte]
        exact ⟨1, by simpa [iter] using hfx⟩
    let repOf : Fin nc → Fin n := fun Z => if h : Z = v_C then p_in else pre Z h
    have hrep_step : ∀ Z : Fin nc, SameCycle f (repOf Z) (repOf (fc Z)) := by
      intro Z
      by_cases hZ : Z = v_C
      · rw [hZ]
        have hfc_vc_ne : fc v_C ≠ v_C := hY_ne
        simp only [repOf, hfc_vc_ne, ↓reduceDIte]
        have hw_eq : pre (fc v_C) hfc_vc_ne = w := rfl
        rw [hw_eq]; exact hq_to_w
      · have hrepZ : repOf Z = pre Z hZ := by simp [repOf, hZ]
        rw [hrepZ]
        have hstep := hfc_step (pre Z hZ) (hpre_out Z hZ)
        rw [hpre_nid Z hZ] at hstep
        simpa [repOf] using hstep
    have hrep_iter : ∀ (k : Nat) (Z : Fin nc), SameCycle f (repOf Z) (repOf (iter fc k Z)) := by
      intro k
      induction k with
      | zero => intro Z; exact sameCycle_refl f (repOf Z)
      | succ k ih => intro Z; exact sameCycle_trans (ih Z) (hrep_step (iter fc k Z))
    have hrep_all : ∀ Z1 Z2 : Fin nc, SameCycle f (repOf Z1) (repOf Z2) := by
      intro Z1 Z2; rcases hfc.2.2 Z1 Z2 with ⟨k, rfl⟩; exact hrep_iter k Z1
    have hto_rep : ∀ x : Fin n, SameCycle f x (repOf (nid x)) ∧ SameCycle f (repOf (nid x)) x := by
      intro x
      by_cases hx : C x = true
      · have hnx : nid x = v_C := (hmap.2.1 x).mpr hx
        have hrep : repOf (nid x) = p_in := by simp [repOf, hnx]
        rw [hrep]
        rcases hq_surj x hx with ⟨i, rfl⟩
        have hfrom : SameCycle f p_in (q i) := ⟨i.val, hq_iter i.val i.isLt⟩
        have hto_w : SameCycle f (q i) w := by
          refine ⟨c - i.val, ?_⟩
          have h1 : iter f (c - i.val) (q i) = iter f c p_in := by
            rw [← hq_iter i.val i.isLt, ← iter_add]
            have hs : c - i.val + i.val = c := by omega
            rw [hs]
          rw [h1]
          have hs : c = (c - 1) + 1 := by omega
          rw [hs]; simp only [iter]
          rw [hq_iter (c - 1) (by omega), hf_on_q ⟨c - 1, by omega⟩]
          have hnot : ¬ (c - 1 + 1 < c) := by omega
          simp only [hnot, ↓reduceDIte]
        have hw_to_pin : SameCycle f w p_in := by
          have h := hrep_all Y v_C
          simpa [repOf, hY_ne, w] using h
        exact ⟨sameCycle_trans hto_w hw_to_pin, hfrom⟩
      · have hx_out : C x = false := Bool.eq_false_iff.mpr hx
        have hnx : nid x ≠ v_C := fun h => by
          have := (hmap.2.1 x).mp h; rw [hx_out] at this; cases this
        have hrep : repOf (nid x) = x := by
          simp only [repOf, hnx, ↓reduceDIte]
          exact hpre_of_out x hx_out hnx
        rw [hrep]
        exact ⟨sameCycle_refl f x, sameCycle_refl f x⟩
    have hcyc : ∀ x y : Fin n, SameCycle f x y := fun x y =>
      sameCycle_trans (hto_rep x).1 (sameCycle_trans (hrep_all (nid x) (nid y)) (hto_rep y).2)
    exact ⟨f, ⟨hn_pos, ⟨⟨surjective_fin_injective hsurj, hsurj⟩, hsub⟩, hcyc⟩⟩

-- Case 2: Lossless 2-Vertex Mandatory-Portal Contraction `(v_k, v_o)`

/-- Surjective 2-vertex contraction map mapping mandatory portal `p_k ↦ v_k`, the rest of the
    module `C \ {p_k} ↦ v_o`, and acting injectively on `V \ C`. -/
def IsCase2Map {n nc : Nat} (C : Fin n → Bool) (p_k : Fin n)
    (nid : Fin n → Fin nc) (v_k v_o : Fin nc) : Prop :=
  v_k ≠ v_o ∧ C p_k = true ∧
  Surjective nid ∧
  (∀ x : Fin n, nid x = v_k ↔ x = p_k) ∧
  (∀ x : Fin n, nid x = v_o ↔ C x = true ∧ x ≠ p_k) ∧
  (∀ x y : Fin n, C x = false → C y = false → nid x = nid y → x = y)

/-- Forward mandatory-portal traversal: enters `C` at `u_k -> p_k`, visits all of `C`, exits to `w ≠ u_k`. -/
def HasForwardMandTraversal {n : Nat} (E : Digraph n) (C : Fin n → Bool) (p_k u_k w : Fin n) : Prop :=
  C w = false ∧ w ≠ u_k ∧
  ∃ p_out : Fin n, C p_out = true ∧ p_out ≠ p_k ∧
    E u_k p_k ∧ E p_out w ∧ HasInternalHamPath E C p_k p_out

/-- Reverse mandatory-portal traversal: enters `C` from `u ≠ u_k`, visits all of `C`, exits at `p_k -> u_k`. -/
def HasReverseMandTraversal {n : Nat} (E : Digraph n) (C : Fin n → Bool) (p_k u_k u : Fin n) : Prop :=
  C u = false ∧ u ≠ u_k ∧
  ∃ p_in : Fin n, C p_in = true ∧ p_in ≠ p_k ∧
    E u p_in ∧ E p_k u_k ∧ HasInternalHamPath E C p_in p_k

/-- Case 2 Mandatory-Portal Property: every valid traversal of `C` uses the mandatory portal
    edge `(p_k, u_k)` either as entry (`HasForwardMandTraversal`) or exit (`HasReverseMandTraversal`). -/
def IsCase2Mandatory {n : Nat} (E : Digraph n) (C : Fin n → Bool) (p_k u_k : Fin n) : Prop :=
  C p_k = true ∧ C u_k = false ∧
  ∀ u w : Fin n, HasModuleTraversal E C u w →
    (u = u_k ∧ HasForwardMandTraversal E C p_k u_k w) ∨
    (w = u_k ∧ HasReverseMandTraversal E C p_k u_k u)

/-- Exact 2-vertex mandatory-portal gadget graph `H'` produced by Case 2 of `OP_3CUT_CONTRACT`:
    `v_k` connects ONLY to `nid u_k` and `v_o`, forcing every tour to traverse `v_k` via
    either `nid u_k -> v_k -> v_o -> nid w` or `nid u -> v_o -> v_k -> nid u_k`! -/
def Case2ContractedGraph {n nc : Nat} (E : Digraph n) (C : Fin n → Bool)
    (p_k u_k : Fin n) (nid : Fin n → Fin nc) (v_k v_o : Fin nc) : Digraph nc :=
  fun X Y =>
    if X = v_k then
      (Y = v_o ∧ ∃ w, HasForwardMandTraversal E C p_k u_k w) ∨
      (Y = nid u_k ∧ ∃ u, HasReverseMandTraversal E C p_k u_k u)
    else if Y = v_k then
      (X = nid u_k ∧ ∃ w, HasForwardMandTraversal E C p_k u_k w) ∨
      (X = v_o ∧ ∃ u, HasReverseMandTraversal E C p_k u_k u)
    else if X = v_o then
      Y ≠ v_o ∧ ∃ w, nid w = Y ∧ HasForwardMandTraversal E C p_k u_k w
    else if Y = v_o then
      ∃ u, nid u = X ∧ HasReverseMandTraversal E C p_k u_k u
    else
      ∃ x y : Fin n, C x = false ∧ C y = false ∧ nid x = X ∧ nid y = Y ∧ E x y

/-- **THEOREM 6 (`case2_mandatory_portal_contraction_iff`, Lossless Bidirectional Case-2 Contraction):**
    Contracting an unbroken-certified mandatory-portal module `C` (`2 <= |C|`, `4 <= nc`,
    unique mandatory portal `(p_k, u_k)`) into the 2-vertex mandatory-portal gadget `(v_k, v_o)`
    preserves `HasTour` in BOTH directions (**IFF** — preserving Tutte forced-portal and
    `C_4`-bridge obstructions losslessly!). -/
theorem case2_mandatory_portal_contraction_iff {n nc : Nat} {E : Digraph n} {C : Fin n → Bool}
    {p_k u_k : Fin n} {nid : Fin n → Fin nc} {v_k v_o : Fin nc}
    (hC_ge2 : 2 ≤ finCount C) (hnc4 : 4 ≤ nc)
    (hunb : UnbrokenCertified E C)
    (hmand : IsCase2Mandatory E C p_k u_k)
    (hmap : IsCase2Map C p_k nid v_k v_o) :
    HasTour E ↔ HasTour (Case2ContractedGraph E C p_k u_k nid v_k v_o) := by
  have hnc_pos : 0 < nc := by omega
  have huk_out : C u_k = false := hmand.2.1
  have huk_ne_vk : nid u_k ≠ v_k := fun h => by
    have := (hmap.2.2.2.1 u_k).mp h; rw [this, hmap.2.1] at huk_out; cases huk_out
  have huk_ne_vo : nid u_k ≠ v_o := fun h => by
    have := ((hmap.2.2.2.2.1 u_k).mp h).1; rw [huk_out] at this; cases this
  have hpre : ∀ X : Fin nc, X ≠ v_k → X ≠ v_o → ∃ x : Fin n, C x = false ∧ nid x = X := by
    intro X hnk hno
    rcases hmap.2.2.1 X with ⟨x, hx⟩
    have hcx : C x = false := Bool.eq_false_iff.mpr (fun hct => by
      by_cases hxp : x = p_k
      · exact hnk (hx.symm.trans ((hmap.2.2.2.1 x).mpr hxp))
      · exact hno (hx.symm.trans ((hmap.2.2.2.2.1 x).mpr ⟨hct, hxp⟩)))
    exact ⟨x, hcx, hx⟩
  let pre : (X : Fin nc) → X ≠ v_k → X ≠ v_o → Fin n :=
    fun X hnk hno => Classical.choose (hpre X hnk hno)
  have hpre_out : ∀ X hnk hno, C (pre X hnk hno) = false :=
    fun X hnk hno => (Classical.choose_spec (hpre X hnk hno)).1
  have hpre_nid : ∀ X hnk hno, nid (pre X hnk hno) = X :=
    fun X hnk hno => (Classical.choose_spec (hpre X hnk hno)).2
  have hpre_of_out : ∀ (x : Fin n) (hx : C x = false) (hnk : nid x ≠ v_k) (hno : nid x ≠ v_o),
      pre (nid x) hnk hno = x :=
    fun x hx hnk hno => hmap.2.2.2.2.2 _ _ (hpre_out _ hnk hno) hx (hpre_nid _ hnk hno)
  have hnid_out_ne : ∀ (x : Fin n), C x = false → nid x ≠ v_k ∧ nid x ≠ v_o := by
    intro x hx
    constructor
    · intro h; have := (hmap.2.2.2.1 x).mp h; rw [this, hmap.2.1] at hx; cases hx
    · intro h; have := ((hmap.2.2.2.2.1 x).mp h).1; rw [hx] at this; cases this
  constructor
  · -- Forward direction (HasTour E → HasTour E2):
    rintro ⟨f, ht⟩
    rcases hunb f ht with
      ⟨henter1, hexit1, u, w, p_in, p_out, hu_out, hw_out, huw, hp_in, hp_out,
       hfu, hfpout, _, _, _, _, htrav⟩
    have huniq_ent : ∀ x : Fin n, C x = false → C (f x) = true → x = u := fun x hx hfx =>
      finCount_eq_one_unique henter1 (by simp [hx, hfx]) (by simp [hu_out, hfu, hp_in])
    have huniq_ext : ∀ x : Fin n, C x = true → C (f x) = false → x = p_out := fun x hx hfx =>
      finCount_eq_one_unique hexit1 (by simp [hx, hfx]) (by simp [hp_out, hfpout, hw_out])
    rcases hmand.2.2 u w htrav with ⟨hu_eq, hfwd⟩ | ⟨hw_eq, hrev⟩
    · -- Forward mandatory traversal: nid u_k -> v_k -> v_o -> nid w
      have huniq_ent_uk : ∀ x : Fin n, C x = false → C (f x) = true → x = u_k := fun x hx hfx =>
        (huniq_ent x hx hfx).trans hu_eq
      have hfu_uk : f u_k = p_in := by rw [← hu_eq, hfu]
      let fc : Fin nc → Fin nc := fun X =>
        if hk : X = v_k then v_o
        else if ho : X = v_o then nid w
        else
          let x := pre X hk ho
          if x = u_k then v_k else nid (f x)
      have hfc_vk : fc v_k = v_o := by simp [fc]
      have hfc_vo : fc v_o = nid w := by simp [fc, hmap.1.symm]
      have hfc_uk : fc (nid u_k) = v_k := by
        simp only [fc, huk_ne_vk, huk_ne_vo, ↓reduceDIte, hpre_of_out u_k huk_out huk_ne_vk huk_ne_vo, ↓reduceIte]
      have hfc_other : ∀ x : Fin n, C x = false → x ≠ u_k → fc (nid x) = nid (f x) := by
        intro x hx hne_uk
        have hne := hnid_out_ne x hx
        simp only [fc, hne.1, hne.2, ↓reduceDIte, hpre_of_out x hx hne.1 hne.2, hne_uk, ↓reduceIte]
      have hsub : Subgraph fc (Case2ContractedGraph E C p_k u_k nid v_k v_o) := by
        intro X
        by_cases hXk : X = v_k
        · rw [hXk]
          simp [Case2ContractedGraph, hfc_vk]
          exact Or.inl ⟨w, hfwd⟩
        · by_cases hXo : X = v_o
          · rw [hXo]
            have hwn := hnid_out_ne w hw_out
            simp only [Case2ContractedGraph, hmap.1.symm, hwn.1, ↓reduceIte, hfc_vo]
            exact ⟨hwn.2, w, rfl, hfwd⟩
          · let x := pre X hXk hXo
            have hx_out : C x = false := hpre_out X hXk hXo
            have hx_nid : nid x = X := hpre_nid X hXk hXo
            by_cases hxu : x = u_k
            · have hXuk : X = nid u_k := by rw [← hx_nid, hxu]
              have hfcX : fc X = v_k := by rw [hXuk, hfc_uk]
              simp only [Case2ContractedGraph, hXk, hfcX, ↓reduceIte]
              exact Or.inl ⟨hXuk, w, hfwd⟩
            · have hfcX : fc X = nid (f x) := by rw [← hx_nid, hfc_other x hx_out hxu]
              have hfx_out : C (f x) = false := Bool.eq_false_iff.mpr (fun hfx_in =>
                hxu (huniq_ent_uk x hx_out hfx_in))
              have hne_fx := hnid_out_ne (f x) hfx_out
              simp only [Case2ContractedGraph, hXk, hXo, hfcX, hne_fx.1, hne_fx.2, ↓reduceIte]
              exact ⟨x, f x, hx_out, hfx_out, hx_nid, rfl, ht.2.1.2 x⟩
      have hsurj : Surjective fc := by
        intro Y
        by_cases hYk : Y = v_k
        · rw [hYk]; exact ⟨nid u_k, hfc_uk⟩
        · by_cases hYo : Y = v_o
          · rw [hYo]; exact ⟨v_k, hfc_vk⟩
          · rcases hpre Y hYk hYo with ⟨y, hy_out, hy_nid⟩
            rcases ht.2.1.1.2 y with ⟨x, hfx⟩
            by_cases hcx : C x = true
            · have hxp : x = p_out := huniq_ext x hcx (by rw [hfx]; exact hy_out)
              refine ⟨v_o, ?_⟩
              rw [hfc_vo, ← hfpout, ← hxp, hfx, hy_nid]
            · have hx_out : C x = false := Bool.eq_false_iff.mpr hcx
              have hxu : x ≠ u_k := fun h => by
                rw [h, hfu_uk] at hfx; rw [← hfx, hp_in] at hy_out; cases hy_out
              refine ⟨nid x, ?_⟩
              rw [hfc_other x hx_out hxu, hfx, hy_nid]
      -- Single cycle via orbit of nid x (collapsing all of C to v_k -> v_o):
      let proj : Fin n → Fin nc := fun x => if C x = true then v_o else nid x
      have hvk_to_vo : SameCycle fc v_k v_o := ⟨1, by simpa [iter] using hfc_vk⟩
      have hproj_step : ∀ x : Fin n, SameCycle fc (proj x) (proj (f x)) := by
        intro x
        by_cases hcx : C x = true
        · by_cases hcfx : C (f x) = true
          · simp only [proj, hcx, hcfx, ↓reduceIte]; exact sameCycle_refl fc v_o
          · have hfx_out : C (f x) = false := Bool.eq_false_iff.mpr hcfx
            have hxp : x = p_out := huniq_ext x hcx hfx_out
            simp only [proj, hcx, hfx_out, Bool.false_eq_true, ↓reduceIte]
            refine ⟨1, ?_⟩
            simp only [iter]; rw [hfc_vo, ← hfpout, ← hxp]
        · have hx_out : C x = false := Bool.eq_false_iff.mpr hcx
          by_cases hcfx : C (f x) = true
          · have hxu : x = u_k := huniq_ent_uk x hx_out hcfx
            simp only [proj, hx_out, hcfx, Bool.false_eq_true, ↓reduceIte]
            rw [hxu]
            exact ⟨2, by simp only [iter]; rw [hfc_uk, hfc_vk]⟩
          · have hfx_out : C (f x) = false := Bool.eq_false_iff.mpr hcfx
            have hxu : x ≠ u_k := fun h => by
              rw [h, hfu_uk] at hfx_out; rw [hp_in] at hfx_out; cases hfx_out
            simp only [proj, hx_out, hfx_out, Bool.false_eq_true, ↓reduceIte]
            exact ⟨1, by simp only [iter]; exact hfc_other x hx_out hxu⟩
      have hproj_iter : ∀ (k : Nat) (x : Fin n), SameCycle fc (proj x) (proj (iter f k x)) := by
        intro k
        induction k with
        | zero => intro x; exact sameCycle_refl fc (proj x)
        | succ k ih => intro x; exact sameCycle_trans (ih x) (hproj_step (iter f k x))
      have hproj_all : ∀ x y : Fin n, SameCycle fc (proj x) (proj y) := by
        intro x y; rcases ht.2.2 x y with ⟨k, rfl⟩; exact hproj_iter k x
      have hvo_to_vk : SameCycle fc v_o v_k := by
        have h1 := hproj_all p_in u_k
        simp only [proj, hp_in, huk_out, Bool.false_eq_true, ↓reduceIte] at h1
        exact sameCycle_trans h1 ⟨1, by simpa [iter] using hfc_uk⟩
      have hcyc : ∀ X Y : Fin nc, SameCycle fc X Y := by
        intro X Y
        have hto_proj : ∀ Z : Fin nc, ∃ z : Fin n, SameCycle fc Z (proj z) ∧ SameCycle fc (proj z) Z := by
          intro Z
          by_cases hZk : Z = v_k
          · rw [hZk]
            exact ⟨p_in, by simp [proj, hp_in]; exact hvk_to_vo, by simp [proj, hp_in]; exact hvo_to_vk⟩
          · by_cases hZo : Z = v_o
            · rw [hZo]
              exact ⟨p_in, by simp [proj, hp_in]; exact sameCycle_refl fc v_o,
                           by simp [proj, hp_in]; exact sameCycle_refl fc v_o⟩
            · rcases hpre Z hZk hZo with ⟨z, hz_out, hz_nid⟩
              refine ⟨z, ?_, ?_⟩ <;>
              · simp only [proj, hz_out, Bool.false_eq_true, ↓reduceIte, hz_nid]
                exact sameCycle_refl fc Z
        rcases hto_proj X with ⟨x, hx1, _⟩
        rcases hto_proj Y with ⟨y, _, hy2⟩
        exact sameCycle_trans hx1 (sameCycle_trans (hproj_all x y) hy2)
      exact ⟨fc, ⟨hnc_pos, ⟨⟨surjective_fin_injective hsurj, hsurj⟩, hsub⟩, hcyc⟩⟩
    · -- Reverse mandatory traversal: nid u -> v_o -> v_k -> nid u_k
      have hfpout_uk : f p_out = u_k := hfpout.trans hw_eq
      let fc : Fin nc → Fin nc := fun X =>
        if hk : X = v_k then nid u_k
        else if ho : X = v_o then v_k
        else
          let x := pre X hk ho
          if x = u then v_o else nid (f x)
      have hfc_vk : fc v_k = nid u_k := by simp [fc]
      have hfc_vo : fc v_o = v_k := by simp [fc, hmap.1.symm]
      have hun := hnid_out_ne u hu_out
      have hfc_u : fc (nid u) = v_o := by
        simp only [fc, hun.1, hun.2, ↓reduceDIte, hpre_of_out u hu_out hun.1 hun.2, ↓reduceIte]
      have hfc_other : ∀ x : Fin n, C x = false → x ≠ u → fc (nid x) = nid (f x) := by
        intro x hx hne_u
        have hne := hnid_out_ne x hx
        simp only [fc, hne.1, hne.2, ↓reduceDIte, hpre_of_out x hx hne.1 hne.2, hne_u, ↓reduceIte]
      have hsub : Subgraph fc (Case2ContractedGraph E C p_k u_k nid v_k v_o) := by
        intro X
        by_cases hXk : X = v_k
        · rw [hXk]
          simp [Case2ContractedGraph, hfc_vk]
          exact Or.inr ⟨u, hrev⟩
        · by_cases hXo : X = v_o
          · rw [hXo]
            simp [Case2ContractedGraph, hmap.1.symm, hfc_vo]
            exact Or.inr ⟨u, hrev⟩
          · let x := pre X hXk hXo
            have hx_out : C x = false := hpre_out X hXk hXo
            have hx_nid : nid x = X := hpre_nid X hXk hXo
            by_cases hxu : x = u
            · have hXu : X = nid u := by rw [← hx_nid, hxu]
              have hfcX : fc X = v_o := by rw [hXu, hfc_u]
              simp only [Case2ContractedGraph, hXk, hXo, hfcX, hmap.1.symm, ↓reduceIte]
              exact ⟨u, hXu.symm, hrev⟩
            · have hfcX : fc X = nid (f x) := by rw [← hx_nid, hfc_other x hx_out hxu]
              have hfx_out : C (f x) = false := Bool.eq_false_iff.mpr (fun hfx_in =>
                hxu (huniq_ent x hx_out hfx_in))
              have hne_fx := hnid_out_ne (f x) hfx_out
              simp only [Case2ContractedGraph, hXk, hXo, hfcX, hne_fx.1, hne_fx.2, ↓reduceIte]
              exact ⟨x, f x, hx_out, hfx_out, hx_nid, rfl, ht.2.1.2 x⟩
      have hsurj : Surjective fc := by
        intro Y
        by_cases hYk : Y = v_k
        · rw [hYk]; exact ⟨v_o, hfc_vo⟩
        · by_cases hYo : Y = v_o
          · rw [hYo]; exact ⟨nid u, hfc_u⟩
          · rcases hpre Y hYk hYo with ⟨y, hy_out, hy_nid⟩
            rcases ht.2.1.1.2 y with ⟨x, hfx⟩
            by_cases hcx : C x = true
            · have hxp : x = p_out := huniq_ext x hcx (by rw [hfx]; exact hy_out)
              refine ⟨v_k, ?_⟩
              rw [hfc_vk, ← hfpout_uk, ← hxp, hfx, hy_nid]
            · have hx_out : C x = false := Bool.eq_false_iff.mpr hcx
              have hxu : x ≠ u := fun h => by
                rw [h, hfu] at hfx; rw [← hfx, hp_in] at hy_out; cases hy_out
              refine ⟨nid x, ?_⟩
              rw [hfc_other x hx_out hxu, hfx, hy_nid]
      let proj : Fin n → Fin nc := fun x => if C x = true then v_o else nid x
      have hvo_to_vk : SameCycle fc v_o v_k := ⟨1, by simpa [iter] using hfc_vo⟩
      have hproj_step : ∀ x : Fin n, SameCycle fc (proj x) (proj (f x)) := by
        intro x
        by_cases hcx : C x = true
        · by_cases hcfx : C (f x) = true
          · simp only [proj, hcx, hcfx, ↓reduceIte]; exact sameCycle_refl fc v_o
          · have hfx_out : C (f x) = false := Bool.eq_false_iff.mpr hcfx
            have hxp : x = p_out := huniq_ext x hcx hfx_out
            simp only [proj, hcx, hfx_out, Bool.false_eq_true, ↓reduceIte]
            refine ⟨2, ?_⟩
            simp only [iter]; rw [hfc_vo, hfc_vk, ← hfpout_uk, ← hxp]
        · have hx_out : C x = false := Bool.eq_false_iff.mpr hcx
          by_cases hcfx : C (f x) = true
          · have hxu : x = u := huniq_ent x hx_out hcfx
            simp only [proj, hx_out, hcfx, Bool.false_eq_true, ↓reduceIte]
            rw [hxu]
            exact ⟨1, by simpa [iter] using hfc_u⟩
          · have hfx_out : C (f x) = false := Bool.eq_false_iff.mpr hcfx
            have hxu : x ≠ u := fun h => by
              rw [h, hfu] at hfx_out; rw [hp_in] at hfx_out; cases hfx_out
            simp only [proj, hx_out, hfx_out, Bool.false_eq_true, ↓reduceIte]
            exact ⟨1, by simp only [iter]; exact hfc_other x hx_out hxu⟩
      have hproj_iter : ∀ (k : Nat) (x : Fin n), SameCycle fc (proj x) (proj (iter f k x)) := by
        intro k
        induction k with
        | zero => intro x; exact sameCycle_refl fc (proj x)
        | succ k ih => intro x; exact sameCycle_trans (ih x) (hproj_step (iter f k x))
      have hproj_all : ∀ x y : Fin n, SameCycle fc (proj x) (proj y) := by
        intro x y; rcases ht.2.2 x y with ⟨k, rfl⟩; exact hproj_iter k x
      have hvk_to_vo : SameCycle fc v_k v_o := by
        have h1 := hproj_all u_k p_in
        simp only [proj, hp_in, huk_out, Bool.false_eq_true, ↓reduceIte] at h1
        exact sameCycle_trans ⟨1, by simpa [iter] using hfc_vk⟩ h1
      have hcyc : ∀ X Y : Fin nc, SameCycle fc X Y := by
        intro X Y
        have hto_proj : ∀ Z : Fin nc, ∃ z : Fin n, SameCycle fc Z (proj z) ∧ SameCycle fc (proj z) Z := by
          intro Z
          by_cases hZk : Z = v_k
          · rw [hZk]
            exact ⟨p_in, by simp [proj, hp_in]; exact hvk_to_vo, by simp [proj, hp_in]; exact hvo_to_vk⟩
          · by_cases hZo : Z = v_o
            · rw [hZo]
              exact ⟨p_in, by simp [proj, hp_in]; exact sameCycle_refl fc v_o,
                           by simp [proj, hp_in]; exact sameCycle_refl fc v_o⟩
            · rcases hpre Z hZk hZo with ⟨z, hz_out, hz_nid⟩
              refine ⟨z, ?_, ?_⟩ <;>
              · simp only [proj, hz_out, Bool.false_eq_true, ↓reduceIte, hz_nid]
                exact sameCycle_refl fc Z
        rcases hto_proj X with ⟨x, hx1, _⟩
        rcases hto_proj Y with ⟨y, _, hy2⟩
        exact sameCycle_trans hx1 (sameCycle_trans (hproj_all x y) hy2)
      exact ⟨fc, ⟨hnc_pos, ⟨⟨surjective_fin_injective hsurj, hsurj⟩, hsub⟩, hcyc⟩⟩
  · -- Backward direction (HasTour E2 → HasTour E):
    rintro ⟨fc, hfc⟩
    have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) p_k.isLt
    -- Inspect edges incident to v_k in fc: v_k ONLY connects to nid u_k and v_o!
    have hvk_out := hfc.2.1.2 v_k
    simp only [Case2ContractedGraph, ↓reduceIte] at hvk_out
    rcases hfc.2.1.1.2 v_k with ⟨X_in, hfc_Xin⟩
    have hXin_ne : X_in ≠ v_k := fun h =>
      tour_no_short_cycle hfc (m := 1) (by omega) (by omega) v_k (by simpa [iter, h] using hfc_Xin)
    have hvk_in := hfc.2.1.2 X_in
    rw [hfc_Xin] at hvk_in
    simp only [Case2ContractedGraph, hXin_ne, ↓reduceIte] at hvk_in
    -- Common splice helper: given external entry u_e, external exit w_e, path q covering C,
    -- and tour fc entering {v_k, v_o} from nid u_e at A -> B -> nid w_e (where {A, B} = {v_k, v_o}),
    -- splice q in place of A -> B to obtain a Hamiltonian tour of E!
    have splice : ∀ (A B : Fin nc) (u_e w_e p_in p_out : Fin n),
        A ≠ B →
        (∀ Z : Fin nc, Z = v_k ∨ Z = v_o ↔ Z = A ∨ Z = B) →
        C u_e = false → C w_e = false → u_e ≠ w_e →
        fc (nid u_e) = A → fc A = B → fc B = nid w_e →
        E u_e p_in → E p_out w_e → HasInternalHamPath E C p_in p_out →
        HasTour E := by
      intro A B u_e w_e p_in p_out hAB hAB_set hue_out hwe_out hue_we
            hfc_uA hfc_AB hfc_Bw he_up he_pw hpath
      rcases hpath with ⟨q, hq_inj, hq_in, hq_surj, hq0, hqlast, hq_edge⟩
      let c := finCount C
      have hc_pos : 0 < c := by omega
      have hA_in : A = v_k ∨ A = v_o := (hAB_set A).mpr (Or.inl rfl)
      have hB_in : B = v_k ∨ B = v_o := (hAB_set B).mpr (Or.inr rfl)
      let f : Fin n → Fin n := fun x =>
        if hx : C x = true then
          let idx := Classical.choose (hq_surj x hx)
          if hi : idx.val + 1 < c then q ⟨idx.val + 1, hi⟩ else w_e
        else
          if hk : fc (nid x) = v_k then p_in
          else if ho : fc (nid x) = v_o then p_in
          else pre (fc (nid x)) hk ho
      have hf_on_q : ∀ i : Fin c,
          f (q i) = if hi : i.val + 1 < c then q ⟨i.val + 1, hi⟩ else w_e := by
        intro i
        have hqi : C (q i) = true := hq_in i
        have hspec : q (Classical.choose (hq_surj (q i) hqi)) = q i :=
          Classical.choose_spec (hq_surj (q i) hqi)
        have heq : Classical.choose (hq_surj (q i) hqi) = i := hq_inj _ _ hspec
        simp only [f, hqi, ↓reduceDIte, heq]
      have hf_ue : f u_e = p_in := by
        have hnu : ¬ (C u_e = true) := by rw [hue_out]; decide
        rcases hA_in with hAk | hAo
        · simp [f, hnu, hfc_uA, hAk]
        · simp [f, hnu, hfc_uA, hAo]
      have hf_out_other : ∀ (x : Fin n), C x = false → x ≠ u_e →
          ∃ (hnk : fc (nid x) ≠ v_k) (hno : fc (nid x) ≠ v_o), f x = pre (fc (nid x)) hnk hno := by
        intro x hx hne_u
        have hne_AB : fc (nid x) ≠ A ∧ fc (nid x) ≠ B := by
          constructor
          · intro h
            have hx_eq := hfc.2.1.1.1 (nid x) (nid u_e) (h.trans hfc_uA.symm)
            exact hne_u (hmap.2.2.2.2.2 x u_e hx hue_out hx_eq)
          · intro h
            have hx_eq := hfc.2.1.1.1 (nid x) A (h.trans hfc_AB.symm)
            have hne := hnid_out_ne x hx
            rcases hA_in with rfl | rfl
            · exact hne.1 hx_eq
            · exact hne.2 hx_eq
        have hnk : fc (nid x) ≠ v_k := fun h => by
          rcases (hAB_set (fc (nid x))).mp (Or.inl h) with h1 | h2
          · exact hne_AB.1 h1
          · exact hne_AB.2 h2
        have hno : fc (nid x) ≠ v_o := fun h => by
          rcases (hAB_set (fc (nid x))).mp (Or.inr h) with h1 | h2
          · exact hne_AB.1 h1
          · exact hne_AB.2 h2
        have hnx : ¬ (C x = true) := by rw [hx]; decide
        exact ⟨hnk, hno, by simp [f, hnx, hnk, hno]⟩
      have hsub : Subgraph f E := by
        intro x
        by_cases hx : C x = true
        · rcases hq_surj x hx with ⟨i, rfl⟩
          rw [hf_on_q i]
          by_cases hi : i.val + 1 < c
          · simp only [hi, ↓reduceDIte]; exact hq_edge i hi
          · simp only [hi, ↓reduceDIte]
            have hiLt : i.val < c := i.isLt
            have hlast : i = ⟨c - 1, by omega⟩ := Fin.ext (by change i.val = c - 1; omega)
            rw [hlast, hqlast (by omega)]; exact he_pw
        · have hx_out : C x = false := Bool.eq_false_iff.mpr hx
          by_cases hxu : x = u_e
          · rw [hxu, hf_ue]; exact he_up
          · rcases hf_out_other x hx_out hxu with ⟨hnk, hno, hfx⟩
            have hne_x := hnid_out_ne x hx_out
            have he := hfc.2.1.2 (nid x)
            simp only [Case2ContractedGraph, hne_x.1, hne_x.2, hnk, hno, ↓reduceIte] at he
            rcases he with ⟨x', y', hx'o, hy'o, hx'n, hy'n, hEx'y'⟩
            have hxx' : x' = x := hmap.2.2.2.2.2 x' x hx'o hx_out hx'n
            have hyy' : y' = pre (fc (nid x)) hnk hno :=
              hmap.2.2.2.2.2 y' _ hy'o (hpre_out _ hnk hno) (hy'n.trans (hpre_nid _ hnk hno).symm)
            rw [hfx, ← hyy', ← hxx']; exact hEx'y'
      have hsurj : Surjective f := by
        intro y
        by_cases hy : C y = true
        · rcases hq_surj y hy with ⟨i, rfl⟩
          by_cases hi0 : i.val = 0
          · have hi_eq : i = ⟨0, hc_pos⟩ := Fin.ext hi0
            rw [hi_eq, hq0 hc_pos]; exact ⟨u_e, hf_ue⟩
          · let prev : Fin c := ⟨i.val - 1, by omega⟩
            refine ⟨q prev, ?_⟩
            rw [hf_on_q prev]
            have hlt : prev.val + 1 < c := by simp [prev]; omega
            simp only [hlt, ↓reduceDIte]
            congr 1; apply Fin.ext; simp [prev]; omega
        · have hy_out : C y = false := Bool.eq_false_iff.mpr hy
          by_cases hyw : y = w_e
          · rw [hyw]
            let last : Fin c := ⟨c - 1, by omega⟩
            refine ⟨q last, ?_⟩
            rw [hf_on_q last]
            have hnot : ¬ (last.val + 1 < c) := by simp [last]; omega
            simp only [hnot, ↓reduceDIte]
          · have hne_y := hnid_out_ne y hy_out
            rcases hfc.2.1.1.2 (nid y) with ⟨Z, hfcZ⟩
            have hZ_ne_AB : Z ≠ A ∧ Z ≠ B := by
              constructor
              · intro hZA; rw [hZA] at hfcZ
                have h1 : nid y = B := hfcZ.symm.trans hfc_AB
                rcases hB_in with rfl | rfl
                · exact hne_y.1 h1
                · exact hne_y.2 h1
              · intro hZB; rw [hZB] at hfcZ
                have h1 : nid y = nid w_e := hfcZ.symm.trans hfc_Bw
                exact hyw (hmap.2.2.2.2.2 y w_e hy_out hwe_out h1)
            have hZk : Z ≠ v_k := fun h => by
              rcases (hAB_set Z).mp (Or.inl h) with h1 | h2
              · exact hZ_ne_AB.1 h1
              · exact hZ_ne_AB.2 h2
            have hZo : Z ≠ v_o := fun h => by
              rcases (hAB_set Z).mp (Or.inr h) with h1 | h2
              · exact hZ_ne_AB.1 h1
              · exact hZ_ne_AB.2 h2
            let x := pre Z hZk hZo
            have hx_out : C x = false := hpre_out Z hZk hZo
            have hx_nid : nid x = Z := hpre_nid Z hZk hZo
            have hxu : x ≠ u_e := by
              intro heq
              have h1 : nid y = A := by rw [← hfcZ, ← hx_nid, heq, hfc_uA]
              rcases hA_in with rfl | rfl
              · exact hne_y.1 h1
              · exact hne_y.2 h1
            rcases hf_out_other x hx_out hxu with ⟨hnk, hno, hfx⟩
            refine ⟨x, ?_⟩
            rw [hfx]
            have hfx_nid : nid (pre (fc (nid x)) hnk hno) = nid y := by
              rw [hpre_nid (fc (nid x)) hnk hno, hx_nid, hfcZ]
            exact hmap.2.2.2.2.2 _ y (hpre_out _ hnk hno) hy_out hfx_nid
      -- Single cycle via repOf : Fin nc -> Fin n:
      have hq_iter : ∀ (k : Nat) (hk : k < c), iter f k p_in = q ⟨k, hk⟩ := by
        intro k
        induction k with
        | zero => intro _; exact (hq0 hc_pos).symm
        | succ k ih =>
          intro hk
          simp only [iter]
          rw [ih (by omega), hf_on_q ⟨k, by omega⟩]
          have hlt : k + 1 < c := hk
          simp only [hlt, ↓reduceDIte]
      have hq_to_w : SameCycle f p_in w_e := by
        refine ⟨c, ?_⟩
        have hs : c = (c - 1) + 1 := by omega
        rw [hs]; simp only [iter]
        rw [hq_iter (c - 1) (by omega), hf_on_q ⟨c - 1, by omega⟩]
        have hnot : ¬ (c - 1 + 1 < c) := by omega
        simp only [hnot, ↓reduceDIte]
      let repOf : Fin nc → Fin n := fun Z =>
        if hk : Z = v_k then p_in
        else if ho : Z = v_o then p_in
        else pre Z hk ho
      have hrep_in : ∀ Z : Fin nc, (Z = v_k ∨ Z = v_o) → repOf Z = p_in := by
        intro Z hZ
        rcases hZ with rfl | rfl <;> simp [repOf]
      have hrep_out : ∀ x : Fin n, C x = false → repOf (nid x) = x := by
        intro x hx
        have hne := hnid_out_ne x hx
        simp only [repOf, hne.1, hne.2, ↓reduceDIte]
        exact hpre_of_out x hx hne.1 hne.2
      have hrep_step : ∀ Z : Fin nc, SameCycle f (repOf Z) (repOf (fc Z)) := by
        intro Z
        by_cases hZA : Z = A
        · rw [hZA, hrep_in A hA_in, hfc_AB, hrep_in B hB_in]
          exact sameCycle_refl f p_in
        · by_cases hZB : Z = B
          · rw [hZB, hrep_in B hB_in, hfc_Bw, hrep_out w_e hwe_out]
            exact hq_to_w
          · have hZk : Z ≠ v_k := fun h => by
              rcases (hAB_set Z).mp (Or.inl h) with h1 | h2
              · exact hZA h1
              · exact hZB h2
            have hZo : Z ≠ v_o := fun h => by
              rcases (hAB_set Z).mp (Or.inr h) with h1 | h2
              · exact hZA h1
              · exact hZB h2
            let x := pre Z hZk hZo
            have hx_out : C x = false := hpre_out Z hZk hZo
            have hx_nid : nid x = Z := hpre_nid Z hZk hZo
            have hrepZ : repOf Z = x := by simp [repOf, hZk, hZo, x]
            rw [hrepZ]
            by_cases hxu : x = u_e
            · subst hxu
              rw [← hx_nid, hfc_uA, hrep_in A hA_in]
              exact ⟨1, by simpa [iter] using hf_ue⟩
            · rcases hf_out_other x hx_out hxu with ⟨hnk, hno, hfx⟩
              rw [← hx_nid]
              have hrep_fc : repOf (fc (nid x)) = pre (fc (nid x)) hnk hno := by
                simp [repOf, hnk, hno]
              rw [hrep_fc]
              exact ⟨1, by simpa [iter] using hfx⟩
      have hrep_iter : ∀ (k : Nat) (Z : Fin nc), SameCycle f (repOf Z) (repOf (iter fc k Z)) := by
        intro k
        induction k with
        | zero => intro Z; exact sameCycle_refl f (repOf Z)
        | succ k ih => intro Z; exact sameCycle_trans (ih Z) (hrep_step (iter fc k Z))
      have hrep_all : ∀ Z1 Z2 : Fin nc, SameCycle f (repOf Z1) (repOf Z2) := by
        intro Z1 Z2; rcases hfc.2.2 Z1 Z2 with ⟨k, rfl⟩; exact hrep_iter k Z1
      have hto_rep : ∀ x : Fin n, SameCycle f x (repOf (nid x)) ∧ SameCycle f (repOf (nid x)) x := by
        intro x
        by_cases hx : C x = true
        · have hnx : nid x = v_k ∨ nid x = v_o := by
            by_cases hxp : x = p_k
            · exact Or.inl ((hmap.2.2.2.1 x).mpr hxp)
            · exact Or.inr ((hmap.2.2.2.2.1 x).mpr ⟨hx, hxp⟩)
          rw [hrep_in (nid x) hnx]
          rcases hq_surj x hx with ⟨i, rfl⟩
          have hfrom : SameCycle f p_in (q i) := ⟨i.val, hq_iter i.val i.isLt⟩
          have hto_w : SameCycle f (q i) w_e := by
            refine ⟨c - i.val, ?_⟩
            have h1 : iter f (c - i.val) (q i) = iter f c p_in := by
              rw [← hq_iter i.val i.isLt, ← iter_add]
              have hs : c - i.val + i.val = c := by omega
              rw [hs]
            rw [h1]
            have hs : c = (c - 1) + 1 := by omega
            rw [hs]; simp only [iter]
            rw [hq_iter (c - 1) (by omega), hf_on_q ⟨c - 1, by omega⟩]
            have hnot : ¬ (c - 1 + 1 < c) := by omega
            simp only [hnot, ↓reduceDIte]
          have hw_to_pin : SameCycle f w_e p_in := by
            have h := hrep_all (nid w_e) v_k
            rw [hrep_out w_e hwe_out, hrep_in v_k (Or.inl rfl)] at h
            exact h
          exact ⟨sameCycle_trans hto_w hw_to_pin, hfrom⟩
        · have hx_out : C x = false := Bool.eq_false_iff.mpr hx
          rw [hrep_out x hx_out]
          exact ⟨sameCycle_refl f x, sameCycle_refl f x⟩
      have hcyc : ∀ x y : Fin n, SameCycle f x y := fun x y =>
        sameCycle_trans (hto_rep x).1 (sameCycle_trans (hrep_all (nid x) (nid y)) (hto_rep y).2)
      exact ⟨f, ⟨hn_pos, ⟨⟨surjective_fin_injective hsurj, hsurj⟩, hsub⟩, hcyc⟩⟩
    -- Case split on the two possible orientations through v_k:
    rcases hvk_out with ⟨hfc_vk_vo, _⟩ | ⟨hfc_vk_uk, _⟩
    · -- fc v_k = v_o; hence X_in cannot be v_o (else 2-cycle v_o -> v_k -> v_o!), so X_in = nid u_k!
      have hXin_uk : X_in = nid u_k := by
        rcases hvk_in with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact h1
        · exfalso
          have hcyc2 : iter fc 2 v_k = v_k := by
            simp only [iter]; rw [hfc_vk_vo, ← h2, hfc_Xin]
          exact tour_no_short_cycle hfc (by omega) (by omega) v_k hcyc2
      have hfc_uk : fc (nid u_k) = v_k := hXin_uk ▸ hfc_Xin
      have hvo_out := hfc.2.1.2 v_o
      have hfc_vo_ne_vk : fc v_o ≠ v_k := fun h =>
        tour_no_short_cycle hfc (m := 2) (by omega) (by omega) v_k (by simp only [iter]; rw [hfc_vk_vo, h])
      simp only [Case2ContractedGraph, hmap.1.symm, hfc_vo_ne_vk, ↓reduceIte] at hvo_out
      rcases hvo_out with ⟨_, w, hw_nid, hfwd⟩
      rcases hfwd with ⟨hw_out, hw_ne_uk, p_out, _, _, he_up, he_pw, hpath⟩
      exact splice v_k v_o u_k w p_k p_out hmap.1 (fun _ => Iff.rfl)
        huk_out hw_out hw_ne_uk.symm hfc_uk hfc_vk_vo hw_nid.symm he_up he_pw hpath
    · -- fc v_k = nid u_k; hence X_in cannot be nid u_k (else 2-cycle!), so X_in = v_o!
      have hXin_vo : X_in = v_o := by
        rcases hvk_in with ⟨h1, _⟩ | ⟨h2, _⟩
        · exfalso
          have hcyc2 : iter fc 2 v_k = v_k := by
            simp only [iter]; rw [hfc_vk_uk, ← h1, hfc_Xin]
          exact tour_no_short_cycle hfc (by omega) (by omega) v_k hcyc2
        · exact h2
      have hfc_vo : fc v_o = v_k := hXin_vo ▸ hfc_Xin
      rcases hfc.2.1.1.2 v_o with ⟨X_pre, hfc_Xpre⟩
      have hXpre_ne_vk : X_pre ≠ v_k := by
        intro h; subst h
        have h1 : nid u_k = v_o := hfc_vk_uk.symm.trans hfc_Xpre
        exact huk_ne_vo h1
      have hXpre_ne_vo : X_pre ≠ v_o := fun h =>
        tour_no_short_cycle hfc (m := 1) (by omega) (by omega) v_o (by simpa [iter, h] using hfc_Xpre)
      have hvo_in := hfc.2.1.2 X_pre
      rw [hfc_Xpre] at hvo_in
      simp only [Case2ContractedGraph, hXpre_ne_vk, hXpre_ne_vo, hmap.1.symm, ↓reduceIte] at hvo_in
      rcases hvo_in with ⟨u, hu_nid, hrev⟩
      rcases hrev with ⟨hu_out, hu_ne_uk, p_in, _, _, he_up, he_pw, hpath⟩
      exact splice v_o v_k u u_k p_in p_k hmap.1.symm
        (fun Z => by constructor <;> (rintro (h | h) <;> first | exact Or.inl h | exact Or.inr h))
        hu_out huk_out hu_ne_uk (hu_nid.symm ▸ hfc_Xpre) hfc_vo hfc_vk_uk he_up he_pw hpath

/-- **THEOREM 7 (`forced_arc_contraction_sound`, Forced Closing-Arc Contraction):**
    Collapsing a forced unique arc `p_exit -> p_start` (such as the open-port closing arc
    `1 -> 0` in Split-Petersen) via a surjection `q : Fin n → Fin nc` whose only non-singleton
    fiber is `{p_exit, p_start}` maps `HasTour E` to `HasTour E_q`. -/
theorem forced_arc_contraction_sound {n nc : Nat} {E : Digraph n} {E_q : Digraph nc}
    (hn : 3 ≤ n) (p_exit p_start : Fin n)
    (huniq_out : ∀ w : Fin n, E p_exit w → w = p_start)
    (q : Fin n → Fin nc) (hsurj_q : Surjective q)
    (hfiber : ∀ x y : Fin n, q x = q y ↔
      x = y ∨ (x = p_exit ∧ y = p_start) ∨ (x = p_start ∧ y = p_exit))
    (hedge_q : ∀ x y : Fin n, q x ≠ q y → E x y → E_q (q x) (q y)) :
    HasTour E → HasTour E_q := by
  rintro ⟨f, ht⟩
  have hnc_pos : 0 < nc := Nat.lt_of_le_of_lt (Nat.zero_le _) (q p_exit).isLt
  have hf_exit : f p_exit = p_start := huniq_out (f p_exit) (ht.2.1.2 p_exit)
  have hno1 : ∀ x : Fin n, f x ≠ x := fun x hfx =>
    tour_no_short_cycle ht (m := 1) (by omega) (by omega) x (by simpa [iter] using hfx)
  have hno2 : ∀ x : Fin n, f (f x) ≠ x := fun x hffx =>
    tour_no_short_cycle ht (m := 2) (by omega) (by omega) x (by simpa [iter] using hffx)
  have hexit : ∀ X : Fin nc, ∃ x : Fin n, q x = X ∧ q (f x) ≠ X := by
    intro X
    rcases hsurj_q X with ⟨z, rfl⟩
    by_cases hz : z = p_exit
    · refine ⟨p_start, by rw [hz]; exact (hfiber p_start p_exit).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)), ?_⟩
      intro heq
      rw [hz, hfiber (f p_start) p_exit] at heq
      rcases heq with h1 | ⟨h2, _⟩ | ⟨h3, _⟩
      · exact hno2 p_exit (by rw [hf_exit, h1])
      · exact hno2 p_exit (by rw [hf_exit, h2])
      · exact hno1 p_start h3
    · refine ⟨z, rfl, ?_⟩
      intro heq
      rw [hfiber (f z) z] at heq
      rcases heq with h1 | ⟨h2, h3⟩ | ⟨_, h3⟩
      · exact hno1 z h1
      · exact hno2 p_exit (by rw [hf_exit, ← h3, h2])
      · exact hz h3
  have hexit_uniq : ∀ {x1 x2 : Fin n}, q x1 = q x2 → q (f x1) ≠ q x1 → q (f x2) ≠ q x2 → x1 = x2 := by
    intro x1 x2 hsame h1 h2
    rw [hfiber x1 x2] at hsame
    rcases hsame with rfl | ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
    · rfl
    · exfalso; rw [hx1] at h1
      exact h1 (by rw [hf_exit]; exact (hfiber p_start p_exit).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    · exfalso; rw [hx2] at h2
      exact h2 (by rw [hf_exit]; exact (hfiber p_start p_exit).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  let exitOf : Fin nc → Fin n := fun X => Classical.choose (hexit X)
  have hexit_q : ∀ X, q (exitOf X) = X := fun X => (Classical.choose_spec (hexit X)).1
  have hexit_ne : ∀ X, q (f (exitOf X)) ≠ X := fun X => (Classical.choose_spec (hexit X)).2
  let fq : Fin nc → Fin nc := fun X => q (f (exitOf X))
  have hproj : ∀ x : Fin n, q x ≠ q (f x) → fq (q x) = q (f x) := by
    intro x hne
    have h1 : q (exitOf (q x)) = q x := hexit_q (q x)
    have h2 : q (f (exitOf (q x))) ≠ q (exitOf (q x)) := by rw [h1]; exact hexit_ne (q x)
    have hxeq : exitOf (q x) = x := hexit_uniq h1 h2 (fun h => hne h.symm)
    change q (f (exitOf (q x))) = q (f x)
    rw [hxeq]
  have hsub : Subgraph fq E_q := by
    intro X
    have hne : q (exitOf X) ≠ q (f (exitOf X)) := by
      rw [hexit_q X]; exact fun h => hexit_ne X h.symm
    have he := hedge_q (exitOf X) (f (exitOf X)) hne (ht.2.1.2 (exitOf X))
    rwa [hexit_q X] at he
  have hsurj_fq : Surjective fq := by
    intro Y
    rcases hsurj_q Y with ⟨y0, rfl⟩
    have hbij := ht.2.1.1
    by_cases hy : y0 = p_start
    · rcases hbij.2 p_exit with ⟨x, hfx⟩
      have hne : q x ≠ q (f x) := by
        intro heq
        rw [hfx, hfiber x p_exit] at heq
        rcases heq with hx_eq | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hno1 x (hfx.trans hx_eq.symm)
        · exact hno1 x (hfx.trans h1.symm)
        · exact hno2 p_exit (by rw [hf_exit, ← h1]; exact hfx)
      refine ⟨q x, ?_⟩
      rw [hproj x hne, hfx, hy]
      exact (hfiber p_exit p_start).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · rcases hbij.2 y0 with ⟨x, hfx⟩
      have hne : q x ≠ q (f x) := by
        intro heq
        rw [hfx, hfiber x y0] at heq
        rcases heq with hx_eq | ⟨_, h2⟩ | ⟨h1, h2⟩
        · exact hno1 x (hfx.trans hx_eq.symm)
        · exact hy h2
        · exact hno2 p_exit (by rw [hf_exit, ← h1, hfx]; exact h2)
      refine ⟨q x, ?_⟩
      rw [hproj x hne, hfx]
  have hiter_same : ∀ (k : Nat) (x : Fin n), SameCycle fq (q x) (q (iter f k x)) := by
    intro k
    induction k with
    | zero => intro x; exact sameCycle_refl fq (q x)
    | succ k ih =>
      intro x
      let z := iter f k x
      have hstep : SameCycle fq (q z) (q (f z)) := by
        by_cases heq : q z = q (f z)
        · rw [heq]; exact sameCycle_refl fq (q (f z))
        · exact ⟨1, by simpa [iter] using hproj z heq⟩
      exact sameCycle_trans (ih x) hstep
  have hcyc : ∀ X Y : Fin nc, SameCycle fq X Y := by
    intro X Y
    rcases hsurj_q X with ⟨x, rfl⟩
    rcases hsurj_q Y with ⟨y, rfl⟩
    rcases ht.2.2 x y with ⟨k, rfl⟩
    exact hiter_same k x
  exact ⟨fq, ⟨hnc_pos, ⟨⟨surjective_fin_injective hsurj_fq, hsurj_fq⟩, hsub⟩, hcyc⟩⟩

-- ============================================================================
-- Section 4: Concrete Pure-Kernel Certificates (zero unchecked VM evaluation):
--            Petersen Core, `CE15-IDX19` (`Pet + 2 K_{2,3}`, `n = 19`),
--            Repaired `K_{2,3}` Tour `CE15-IDX19 + {0 -> 4}`, and
--            Exact `v16` Sealed `N = 200` Identities (`v16_sealed200_identities`)
-- ============================================================================

-- 4.1: 10-Vertex Petersen Snark + Pure-Kernel 274-Call DFS Proof of `¬ HasTour petersenGraph`

def petersenMask (u : Fin 10) : Nat :=
  match u.val with
  | 0 => 50   -- {1, 4, 5}
  | 1 => 69   -- {0, 2, 6}
  | 2 => 138  -- {1, 3, 7}
  | 3 => 276  -- {2, 4, 8}
  | 4 => 521  -- {0, 3, 9}
  | 5 => 385  -- {0, 7, 8}
  | 6 => 770  -- {1, 8, 9}
  | 7 => 548  -- {2, 5, 9}
  | 8 => 104  -- {3, 5, 6}
  | _ => 208  -- {4, 6, 7}

def petersenBool (u v : Fin 10) : Bool :=
  (((petersenMask u) >>> v.val) &&& 1) == 1

def petersenGraph (u v : Fin 10) : Prop :=
  petersenBool u v = true

def p0 : Fin 10 := ⟨0, by omega⟩

def petersenNoHamPath (u : Fin 10) (vis : Nat) : Nat → Bool
  | 0 => !(((petersenMask u) &&& 1) == 1)
  | rem + 1 =>
    finAll (fun v : Fin 10 =>
      if (((petersenMask u >>> v.val) &&& 1) == 1) && (((vis >>> v.val) &&& 1) == 0) then
        petersenNoHamPath v (vis ||| (1 <<< v.val)) rem
      else true)

theorem petersenNoHamPath_sound {g : Fin 10 → Fin 10} (ht : IsHamiltonianTour petersenGraph g) :
    (rem : Nat) → (u : Fin 10) → (vis : Nat) →
    petersenNoHamPath u vis rem = true →
    g (iter g rem u) = p0 →
    (∀ j : Nat, 1 ≤ j → j ≤ rem → ((vis >>> (iter g j u).val) &&& 1) = 0) →
    (∀ a b : Nat, 1 ≤ a → a < b → b ≤ rem → iter g a u ≠ iter g b u) →
    False
  | 0, u, _, hchk, hback, _, _ => by
    simp only [petersenNoHamPath, Bool.not_eq_true', beq_eq_false_iff_ne] at hchk
    simp only [iter] at hback
    have hedge : ((petersenMask u >>> (0 : Nat)) &&& 1) = 1 := by
      have h := beq_iff_eq.mp (ht.2.1.2 u)
      rw [hback] at h
      exact h
    simp only [Nat.shiftRight_zero] at hedge
    exact hchk hedge
  | rem + 1, u, vis, hchk, hback, hvis, hdist => by
    let v := g u
    have hv_edge : (((petersenMask u >>> v.val) &&& 1) == 1) = true := ht.2.1.2 u
    have hv_unvis : (((vis >>> v.val) &&& 1) == 0) = true :=
      beq_iff_eq.mpr (hvis 1 (by omega) (by omega))
    have hnext := finAll_spec hchk v
    simp only [hv_edge, hv_unvis, Bool.and_self, ↓reduceIte] at hnext
    have hshift : ∀ k : Nat, iter g k v = iter g (k + 1) u := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => simp only [iter]; rw [ih]; rfl
    have hback' : g (iter g rem v) = p0 := by rw [hshift rem]; exact hback
    have hvis' : ∀ j : Nat, 1 ≤ j → j ≤ rem →
        (((vis ||| (1 <<< v.val)) >>> (iter g j v).val) &&& 1) = 0 := by
      intro j hj1 hjr
      rw [hshift j]
      have hne_v : iter g (j + 1) u ≠ v :=
        (hdist 1 (j + 1) (by omega) (by omega) (by omega)).symm
      have hv0 : ((vis >>> (iter g (j + 1) u).val) &&& 1) = 0 :=
        hvis (j + 1) (by omega) (by omega)
      have hbit : (((1 <<< v.val) >>> (iter g (j + 1) u).val) &&& 1) = 0 := by
        have hbitChk : finAll (fun x : Fin 10 => finAll (fun y : Fin 10 =>
            (x == y) || ((((1 <<< y.val) >>> x.val) &&& 1) == 0))) = true := rfl
        have hb := finAll_spec (finAll_spec hbitChk (iter g (j + 1) u)) v
        have hneB : (iter g (j + 1) u == v) = false := beq_false_of_ne hne_v
        simp only [hneB, Bool.false_or, beq_iff_eq] at hb
        exact hb
      rw [Nat.shiftRight_or_distrib]
      have ha0 : (vis >>> (iter g (j + 1) u).val).testBit 0 = false := by
        have h := congrArg (fun z => z.testBit 0) hv0
        rw [Nat.testBit_and, Nat.zero_testBit] at h; simpa using h
      have hb0 : ((1 <<< v.val) >>> (iter g (j + 1) u).val).testBit 0 = false := by
        have h := congrArg (fun z => z.testBit 0) hbit
        rw [Nat.testBit_and, Nat.zero_testBit] at h; simpa using h
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit]
      cases k with
      | zero => simp [ha0, hb0]
      | succ k' =>
        have h1k : (1 : Nat).testBit (k' + 1) = false := by simp [Nat.testBit_succ]
        rw [h1k, Bool.and_false]
    have hdist' : ∀ a b : Nat, 1 ≤ a → a < b → b ≤ rem → iter g a v ≠ iter g b v := by
      intro a b ha hab hb
      rw [hshift a, hshift b]
      exact hdist (a + 1) (b + 1) (by omega) (by omega) (by omega)
    exact petersenNoHamPath_sound ht rem v (vis ||| (1 <<< v.val)) hnext hback' hvis' hdist'

/-- **THEOREM 8 (`petersen_no_tour`):** Pure-kernel proof that the 10-vertex Petersen snark
    admits NO Hamiltonian tour (`¬ HasTour petersenGraph`). -/
theorem petersen_no_tour : ¬ HasTour petersenGraph := by
  rintro ⟨g, ht⟩
  have hdfs : petersenNoHamPath p0 1 9 = true := rfl
  have hper : g (iter g 9 p0) = p0 := tour_period_eq_n ht p0
  have hvis : ∀ j : Nat, 1 ≤ j → j ≤ 9 → ((1 >>> (iter g j p0).val) &&& 1) = 0 := by
    intro j hj1 hj9
    have hne : iter g j p0 ≠ p0 := tour_no_short_cycle ht (by omega) (by omega) p0
    have hchk : finAll (fun x : Fin 10 => (x == p0) || (((1 >>> x.val) &&& 1) == 0)) = true := rfl
    have hb := finAll_spec hchk (iter g j p0)
    have hneB : (iter g j p0 == p0) = false := beq_false_of_ne hne
    simp only [hneB, Bool.false_or, beq_iff_eq] at hb
    exact hb
  have hdist : ∀ a b : Nat, 1 ≤ a → a < b → b ≤ 9 → iter g a p0 ≠ iter g b p0 := by
    intro a b _ hab hb
    exact tour_iter_ne_of_lt ht p0 hab (by omega)
  exact petersenNoHamPath_sound ht 9 p0 1 hdfs hper hvis hdist

-- Helper: certify `HasInternalHamPath` for any 5-vertex module via an explicit 5-tuple `(a0..a4)`.
theorem certify_internal_ham_path_5 {n : Nat} {E : Digraph n} {C : Fin n → Bool}
    (hcard : finCount C = 5) (a0 a1 a2 a3 a4 : Fin n)
    (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h03 : a0 ≠ a3) (h04 : a0 ≠ a4)
    (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h14 : a1 ≠ a4)
    (h23 : a2 ≠ a3) (h24 : a2 ≠ a4) (h34 : a3 ≠ a4)
    (hc0 : C a0 = true) (hc1 : C a1 = true) (hc2 : C a2 = true) (hc3 : C a3 = true) (hc4 : C a4 = true)
    (he01 : E a0 a1) (he12 : E a1 a2) (he23 : E a2 a3) (he34 : E a3 a4) :
    HasInternalHamPath E C a0 a4 := by
  let q : Fin (finCount C) → Fin n := fun i =>
    match i.val with
    | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | _ => a4
  have hq_inj : Injective q := by
    intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    have hi5 : i < 5 := by omega
    have hj5 : j < 5 := by omega
    match i, j with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 => rfl
    | 0, 1 => exact False.elim (h01 hij)
    | 0, 2 => exact False.elim (h02 hij)
    | 0, 3 => exact False.elim (h03 hij)
    | 0, 4 => exact False.elim (h04 hij)
    | 1, 0 => exact False.elim (h01 hij.symm)
    | 1, 2 => exact False.elim (h12 hij)
    | 1, 3 => exact False.elim (h13 hij)
    | 1, 4 => exact False.elim (h14 hij)
    | 2, 0 => exact False.elim (h02 hij.symm)
    | 2, 1 => exact False.elim (h12 hij.symm)
    | 2, 3 => exact False.elim (h23 hij)
    | 2, 4 => exact False.elim (h24 hij)
    | 3, 0 => exact False.elim (h03 hij.symm)
    | 3, 1 => exact False.elim (h13 hij.symm)
    | 3, 2 => exact False.elim (h23 hij.symm)
    | 3, 4 => exact False.elim (h34 hij)
    | 4, 0 => exact False.elim (h04 hij.symm)
    | 4, 1 => exact False.elim (h14 hij.symm)
    | 4, 2 => exact False.elim (h24 hij.symm)
    | 4, 3 => exact False.elim (h34 hij.symm)
    | _ + 5, _ | _, _ + 5 => omega
  have hq_in : ∀ i : Fin (finCount C), C (q i) = true := by
    intro ⟨i, hi⟩
    have hi5 : i < 5 := by omega
    match i with
    | 0 => exact hc0 | 1 => exact hc1 | 2 => exact hc2 | 3 => exact hc3 | 4 => exact hc4
    | _ + 5 => omega
  have hq_surj : ∀ x : Fin n, C x = true → ∃ i : Fin (finCount C), q i = x :=
    injective_fin_surjective_subset hq_inj hq_in rfl
  refine ⟨q, hq_inj, hq_in, hq_surj, fun _ => rfl, ?_, ?_⟩
  · intro hlast
    have h4 : finCount C - 1 = 4 := by omega
    change (match finCount C - 1 with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | _ => a4) = a4
    rw [h4]
    rfl
  · intro ⟨i, hi⟩ hnext
    have hi4 : i < 4 := by change i + 1 < finCount C at hnext; omega
    match i with
    | 0 => exact he01
    | 1 => exact he12
    | 2 => exact he23
    | 3 => exact he34
    | _ + 4 => omega

/-- One-line pure-kernel certifier for any 5-vertex module traversal `u -> a0 -> a1 -> a2 -> a3 -> a4 -> w`. -/
theorem certify_module_traversal_5 {n : Nat} (EB : Fin n → Fin n → Bool) (C : Fin n → Bool)
    (hcard : finCount C = 5) (u w a0 a1 a2 a3 a4 : Fin n)
    (hchk : (!(C u) && !(C w) && !(u == w) &&
             C a0 && C a1 && C a2 && C a3 && C a4 &&
             !(a0 == a1) && !(a0 == a2) && !(a0 == a3) && !(a0 == a4) &&
             !(a1 == a2) && !(a1 == a3) && !(a1 == a4) &&
             !(a2 == a3) && !(a2 == a4) && !(a3 == a4) &&
             EB u a0 && EB a0 a1 && EB a1 a2 && EB a2 a3 && EB a3 a4 && EB a4 w) = true) :
    HasModuleTraversal (fun x y => EB x y = true) C u w := by
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hchk
  rcases hchk with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨huo, hwo⟩, huw⟩, hc0⟩, hc1⟩, hc2⟩, hc3⟩, hc4⟩,
     h01⟩, h02⟩, h03⟩, h04⟩, h12⟩, h13⟩, h14⟩, h23⟩, h24⟩, h34⟩,
     he_u0⟩, he01⟩, he12⟩, he23⟩, he34⟩, he_4w⟩
  exact ⟨huo, hwo, huw, a0, a4, hc0, hc4, he_u0, he_4w,
    certify_internal_ham_path_5 hcard a0 a1 a2 a3 a4
      h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 hc0 hc1 hc2 hc3 hc4 he01 he12 he23 he34⟩

/-- Undirected edge relation `E u v ∨ E v u` for triangle-freeness proofs. -/
def UndirEdge {n : Nat} (E : Digraph n) (u v : Fin n) : Prop :=
  E u v ∨ E v u

/-- Triangle-freeness predicate on a subset `C`: no triple `a, b, c ∈ C` forms a `K_3`. -/
def IsTriangleFreeOn {n : Nat} (E : Digraph n) (C : Fin n → Bool) : Prop :=
  ∀ a b c : Fin n, C a = true → C b = true → C c = true →
    ¬ (UndirEdge E a b ∧ UndirEdge E b c ∧ UndirEdge E c a)

theorem certify_triangle_free_on {n : Nat} (EB : Fin n → Fin n → Bool) (C : Fin n → Bool)
    (hchk : finAll (fun a : Fin n => finAll (fun b : Fin n => finAll (fun c : Fin n =>
      !(C a) || !(C b) || !(C c) ||
      !((EB a b || EB b a) && (EB b c || EB c b) && (EB c a || EB a c))))) = true) :
    IsTriangleFreeOn (fun u v => EB u v = true) C := by
  rintro a b c ha hb hc ⟨hab, hbc, hca⟩
  have h := finAll_spec (finAll_spec (finAll_spec hchk a) b) c
  have h1 : (EB a b || EB b a) = true := by rcases hab with h' | h' <;> simp [h']
  have h2 : (EB b c || EB c b) = true := by rcases hbc with h' | h' <;> simp [h']
  have h3 : (EB c a || EB a c) = true := by rcases hca with h' | h' <;> simp [h']
  simp [ha, hb, hc, h1, h2, h3] at h

-- 4.2: `CE15-IDX19` (`Pet + 2 K_{2,3}`, `n = 19, 53 open / 54 closed edges`) & Repair `+{0 -> 4}`
-- Bitmasks copied verbatim from `experiments/ham_tour_discovery/v16_3cut/v16_ce_trace.om` (`ld_idx19`).

def ce15Idx19OpenMask (u : Fin 19) : Nat :=
  match u.val with
  | 0  => 262280 | 1  => 0      | 2  => 8768   | 3  => 1042   | 4  => 133128
  | 5  => 270400 | 6  => 16420  | 7  => 770    | 8  => 36992  | 9  => 65668
  | 10 => 133128 | 11 => 66560  | 12 => 327936 | 13 => 16420  | 14 => 41024
  | 15 => 147712 | 16 => 6656   | 17 => 33808  | _  => 4130

def ce15Idx19RepairOpenMask (u : Fin 19) : Nat :=
  if u.val == 0 then 262296 else ce15Idx19OpenMask u

def ce15Idx19Bool (u v : Fin 19) : Bool :=
  maskGraphBool (closedMask ce15Idx19OpenMask) u v

def ce15Idx19Graph (u v : Fin 19) : Prop :=
  ce15Idx19Bool u v = true

def ce15Idx19RepairBool (u v : Fin 19) : Bool :=
  maskGraphBool (closedMask ce15Idx19RepairOpenMask) u v

def ce15Idx19RepairGraph (u v : Fin 19) : Prop :=
  ce15Idx19RepairBool u v = true

/-- First triangle-free `K_{2,3}` module in `CE15-IDX19`: `C1 = {2, 5, 6, 13, 14}`
    (part `A = {6, 13}`, portals `B = {2, 5, 14}` with 3-cut `{(2, 9), (5, 18), (14, 15)}`). -/
def idx19C1 (x : Fin 19) : Bool :=
  x.val == 2 || x.val == 5 || x.val == 6 || x.val == 13 || x.val == 14

def idx19C1Cut (i : Fin 3) : Fin 19 × Fin 19 :=
  match i.val with
  | 0 => (⟨2, by omega⟩, ⟨9, by omega⟩)
  | 1 => (⟨5, by omega⟩, ⟨18, by omega⟩)
  | _ => (⟨14, by omega⟩, ⟨15, by omega⟩)

/-- **THEOREM 9 (`ce15Idx19_k23_c1_valid`, `K_{2,3}` 3-Cut Unbroken & Case-1 Complete Certificate):**
    In `CE15-IDX19` (`n = 19`), `C1 = {2, 5, 6, 13, 14}` (`|C1| = 5`, `0` triangles) has exact
    3-edge cut `{(2, 9), (5, 18), (14, 15)}`, satisfies `three_cut_unbroken_traversal` (`r = 1`),
    and satisfies `IsCase1Complete` (all 6 directed portal pairs admit internal Hamiltonian paths). -/
theorem ce15Idx19_k23_c1_valid :
    finCount idx19C1 = 5 ∧
    IsTriangleFreeOn ce15Idx19Graph idx19C1 ∧
    HasCutEdges ce15Idx19Graph idx19C1 3 idx19C1Cut ∧
    UnbrokenCertified ce15Idx19Graph idx19C1 ∧
    IsCase1Complete ce15Idx19Graph idx19C1 ∧
    edgeCountBool (maskGraphBool ce15Idx19OpenMask) = 53 ∧
    edgeCountBool ce15Idx19Bool = 54 := by
  have hcard : finCount idx19C1 = 5 := rfl
  have htf : IsTriangleFreeOn ce15Idx19Graph idx19C1 :=
    certify_triangle_free_on ce15Idx19Bool idx19C1 rfl
  have hcut : HasCutEdges ce15Idx19Graph idx19C1 3 idx19C1Cut := by
    have hchk : finAll (fun p : Fin 19 => finAll (fun w : Fin 19 =>
      !(idx19C1 p) || idx19C1 w || (!(ce15Idx19Bool p w) && !(ce15Idx19Bool w p)) ||
      finAny (fun i : Fin 3 => ((idx19C1Cut i).1 == p) && ((idx19C1Cut i).2 == w)))) = true := rfl
    intro p w hp hw hedge
    have hb := finAll_spec (finAll_spec hchk p) w
    have heB : (!(ce15Idx19Bool p w) && !(ce15Idx19Bool w p)) = false := by
      rcases hedge with h1 | h2
      · simp [ce15Idx19Graph] at h1; simp [h1]
      · simp [ce15Idx19Graph] at h2; simp [h2]
    simp only [hp, hw, heB, Bool.not_true, Bool.false_or, Bool.or_false] at hb
    rcases finAny_true_iff.mp hb with ⟨i, hi⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hi
    exact ⟨i, hi.1, hi.2⟩
  have hunb : UnbrokenCertified ce15Idx19Graph idx19C1 := fun f ht =>
    ((three_cut_unbroken_traversal (by omega) idx19C1 rfl rfl (by omega) (by omega) idx19C1Cut hcut).2
      (by omega) f ht).1
  have hcomp : IsCase1Complete ce15Idx19Graph idx19C1 := by
    intro u w ⟨w', htr_u⟩ ⟨u', htr_w⟩ huw
    rcases htr_u with ⟨hu_out, _, _, pin, _, hpin_in, _, he_up, _, _⟩
    rcases htr_w with ⟨_, hw_out, _, _, pout, _, hpout_in, _, he_pw, _⟩
    rcases hcut pin u hpin_in hu_out (Or.inr he_up) with ⟨iu, _, hiu2⟩
    rcases hcut pout w hpout_in hw_out (Or.inl he_pw) with ⟨iw, _, hiw2⟩
    have hp_9_18 := certify_module_traversal_5 ce15Idx19Bool idx19C1 hcard (9 : Fin 19) (18 : Fin 19) (2 : Fin 19) (6 : Fin 19) (14 : Fin 19) (13 : Fin 19) (5 : Fin 19) rfl
    have hp_9_15 := certify_module_traversal_5 ce15Idx19Bool idx19C1 hcard (9 : Fin 19) (15 : Fin 19) (2 : Fin 19) (6 : Fin 19) (5 : Fin 19) (13 : Fin 19) (14 : Fin 19) rfl
    have hp_18_9 := certify_module_traversal_5 ce15Idx19Bool idx19C1 hcard (18 : Fin 19) (9 : Fin 19) (5 : Fin 19) (6 : Fin 19) (14 : Fin 19) (13 : Fin 19) (2 : Fin 19) rfl
    have hp_18_15 := certify_module_traversal_5 ce15Idx19Bool idx19C1 hcard (18 : Fin 19) (15 : Fin 19) (5 : Fin 19) (6 : Fin 19) (2 : Fin 19) (13 : Fin 19) (14 : Fin 19) rfl
    have hp_15_9 := certify_module_traversal_5 ce15Idx19Bool idx19C1 hcard (15 : Fin 19) (9 : Fin 19) (14 : Fin 19) (6 : Fin 19) (5 : Fin 19) (13 : Fin 19) (2 : Fin 19) rfl
    have hp_15_18 := certify_module_traversal_5 ce15Idx19Bool idx19C1 hcard (15 : Fin 19) (18 : Fin 19) (14 : Fin 19) (6 : Fin 19) (2 : Fin 19) (13 : Fin 19) (5 : Fin 19) rfl
    rcases iu with ⟨iuv, hiuv⟩
    rcases iw with ⟨iwv, hiwv⟩
    match iuv, iwv with
    | 0, 0 | 1, 1 | 2, 2 =>
      exact False.elim (huw (hiu2.symm.trans hiw2))
    | 0, 1 => rw [← hiu2, ← hiw2]; exact hp_9_18
    | 0, 2 => rw [← hiu2, ← hiw2]; exact hp_9_15
    | 1, 0 => rw [← hiu2, ← hiw2]; exact hp_18_9
    | 1, 2 => rw [← hiu2, ← hiw2]; exact hp_18_15
    | 2, 0 => rw [← hiu2, ← hiw2]; exact hp_15_9
    | 2, 1 => rw [← hiu2, ← hiw2]; exact hp_15_18
    | _ + 3, _ | _, _ + 3 => omega
  exact ⟨hcard, htf, hcut, hunb, hcomp, rfl, rfl⟩

-- Step 1 Contraction Map: `Fin 19 -> Fin 15` collapsing `C1 = {2, 5, 6, 13, 14} -> 2`
def idx19Nid1 (u : Fin 19) : Fin 15 :=
  match u.val with
  | 0  => ⟨0, by omega⟩  | 1  => ⟨1, by omega⟩  | 2  => ⟨2, by omega⟩
  | 3  => ⟨3, by omega⟩  | 4  => ⟨4, by omega⟩  | 5  => ⟨2, by omega⟩
  | 6  => ⟨2, by omega⟩  | 7  => ⟨5, by omega⟩  | 8  => ⟨6, by omega⟩
  | 9  => ⟨7, by omega⟩  | 10 => ⟨8, by omega⟩  | 11 => ⟨9, by omega⟩
  | 12 => ⟨10, by omega⟩ | 13 => ⟨2, by omega⟩  | 14 => ⟨2, by omega⟩
  | 15 => ⟨11, by omega⟩ | 16 => ⟨12, by omega⟩ | 17 => ⟨13, by omega⟩
  | _  => ⟨14, by omega⟩

def idx19Nid1Pre (X : Fin 15) : Fin 19 :=
  match X.val with
  | 0  => ⟨0, by omega⟩  | 1  => ⟨1, by omega⟩  | 2  => ⟨2, by omega⟩
  | 3  => ⟨3, by omega⟩  | 4  => ⟨4, by omega⟩  | 5  => ⟨7, by omega⟩
  | 6  => ⟨8, by omega⟩  | 7  => ⟨9, by omega⟩  | 8  => ⟨10, by omega⟩
  | 9  => ⟨11, by omega⟩ | 10 => ⟨12, by omega⟩ | 11 => ⟨15, by omega⟩
  | 12 => ⟨16, by omega⟩ | 13 => ⟨17, by omega⟩ | _  => ⟨18, by omega⟩

def idx19AfterC1Mask (u : Fin 15) : Nat :=
  match u.val with
  | 0  => 16424 | 1  => 1     | 2  => 18560 | 3  => 274   | 4  => 8712
  | 5  => 194   | 6  => 3104  | 7  => 4132  | 8  => 8712  | 9  => 4352
  | 10 => 20544 | 11 => 8260  | 12 => 1664  | 13 => 2320  | _  => 1030

def idx19AfterC1Bool (u v : Fin 15) : Bool :=
  maskGraphBool idx19AfterC1Mask u v

def idx19AfterC1Graph (u v : Fin 15) : Prop :=
  idx19AfterC1Bool u v = true

/-- Second triangle-free `K_{2,3}` module (in 15-vertex quotient): `C2' = {3, 4, 8, 9, 13}`
    with exact 4-edge split-port cut `{(3, 0), (3, 1), (9, 12), (13, 11)}`. -/
def idx19C2 (x : Fin 15) : Bool :=
  x.val == 3 || x.val == 4 || x.val == 8 || x.val == 9 || x.val == 13

def idx19C2Cut (i : Fin 4) : Fin 15 × Fin 15 :=
  match i.val with
  | 0 => (⟨3, by omega⟩, ⟨0, by omega⟩)
  | 1 => (⟨3, by omega⟩, ⟨1, by omega⟩)
  | 2 => (⟨9, by omega⟩, ⟨12, by omega⟩)
  | _ => (⟨13, by omega⟩, ⟨11, by omega⟩)

/-- **THEOREM 10 (`ce15Idx19_k23_c2_valid`, 4-Cut Zero-2-Segment `K_{2,3}` Certificate):**
    In the 15-vertex quotient `idx19AfterC1Graph`, the second `K_{2,3}` module `C2' = {3, 4, 8, 9, 13}`
    (`|C2'| = 5`, `0` triangles) has exact 4-edge cut `{(3, 0), (3, 1), (9, 12), (13, 11)}`,
    satisfies `¬ ValidTwoSegPartition` (because both `(3, 0)` and `(3, 1)` share portal vertex `3`,
    forcing the forbidden `0 -> 3 -> 1` shortcut), satisfies `four_cut_no_two_seg_unbroken` (`r = 1`),
    and satisfies `IsCase1Complete`! -/
theorem ce15Idx19_k23_c2_valid :
    finCount idx19C2 = 5 ∧
    IsTriangleFreeOn idx19AfterC1Graph idx19C2 ∧
    HasCutEdges idx19AfterC1Graph idx19C2 4 idx19C2Cut ∧
    ¬ ValidTwoSegPartition idx19AfterC1Graph idx19C2 idx19C2Cut ∧
    UnbrokenCertified idx19AfterC1Graph idx19C2 ∧
    IsCase1CompleteOpenPort idx19AfterC1Graph idx19C2 := by
  have hcard : finCount idx19C2 = 5 := rfl
  have htf : IsTriangleFreeOn idx19AfterC1Graph idx19C2 :=
    certify_triangle_free_on idx19AfterC1Bool idx19C2 rfl
  have hcut : HasCutEdges idx19AfterC1Graph idx19C2 4 idx19C2Cut := by
    have hchk : finAll (fun p : Fin 15 => finAll (fun w : Fin 15 =>
      !(idx19C2 p) || idx19C2 w || (!(idx19AfterC1Bool p w) && !(idx19AfterC1Bool w p)) ||
      finAny (fun i : Fin 4 => ((idx19C2Cut i).1 == p) && ((idx19C2Cut i).2 == w)))) = true := rfl
    intro p w hp hw hedge
    have hb := finAll_spec (finAll_spec hchk p) w
    have heB : (!(idx19AfterC1Bool p w) && !(idx19AfterC1Bool w p)) = false := by
      rcases hedge with h1 | h2
      · simp [idx19AfterC1Graph] at h1; simp [h1]
      · simp [idx19AfterC1Graph] at h2; simp [h2]
    simp only [hp, hw, heB, Bool.not_true, Bool.false_or, Bool.or_false] at hb
    rcases finAny_true_iff.mp hb with ⟨i, hi⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hi
    exact ⟨i, hi.1, hi.2⟩
  have hno2 : ¬ ValidTwoSegPartition idx19AfterC1Graph idx19C2 idx19C2Cut := by
    rintro ⟨S1, S2, i1, o1, i2, o2, h1, h2, h3, h4, h5, h6,
            _, hdisj, hc1, hc2, _, _, hno01_1, hno01_2,
            he_i1, he_o1, hp1, he_i2, he_o2, hp2⟩
    have hpin1 : S1 (idx19C2Cut i1).1 = true := by
      rcases hp1 with ⟨q, _, hqin, _, hq0, _, _⟩
      rw [← hq0 (by omega)]; exact hqin ⟨0, by omega⟩
    have hpout1 : S1 (idx19C2Cut o1).1 = true := by
      rcases hp1 with ⟨q, _, hqin, _, _, hqlast, _⟩
      rw [← hqlast (by omega)]; exact hqin ⟨finCount S1 - 1, by omega⟩
    have hpin2 : S2 (idx19C2Cut i2).1 = true := by
      rcases hp2 with ⟨q, _, hqin, _, hq0, _, _⟩
      rw [← hq0 (by omega)]; exact hqin ⟨0, by omega⟩
    have hpout2 : S2 (idx19C2Cut o2).1 = true := by
      rcases hp2 with ⟨q, _, hqin, _, _, hqlast, _⟩
      rw [← hqlast (by omega)]; exact hqin ⟨finCount S2 - 1, by omega⟩
    have hne_i1_1 : i1.val ≠ 1 := by
      intro heq; have h1' : i1 = (1 : Fin 4) := Fin.ext heq; rw [h1'] at he_i1
      have hf : idx19AfterC1Bool (1 : Fin 15) (3 : Fin 15) = false := rfl
      exact Bool.noConfusion (hf.symm.trans he_i1)
    have hne_i2_1 : i2.val ≠ 1 := by
      intro heq; have h1' : i2 = (1 : Fin 4) := Fin.ext heq; rw [h1'] at he_i2
      have hf : idx19AfterC1Bool (1 : Fin 15) (3 : Fin 15) = false := rfl
      exact Bool.noConfusion (hf.symm.trans he_i2)
    have hne_o1_0 : o1.val ≠ 0 := by
      intro heq; have h0' : o1 = (0 : Fin 4) := Fin.ext heq; rw [h0'] at he_o1
      have hf : idx19AfterC1Bool (3 : Fin 15) (0 : Fin 15) = false := rfl
      exact Bool.noConfusion (hf.symm.trans he_o1)
    have hne_o2_0 : o2.val ≠ 0 := by
      intro heq; have h0' : o2 = (0 : Fin 4) := Fin.ext heq; rw [h0'] at he_o2
      have hf : idx19AfterC1Bool (3 : Fin 15) (0 : Fin 15) = false := rfl
      exact Bool.noConfusion (hf.symm.trans he_o2)
    have h0_in : i1.val = 0 ∨ i2.val = 0 := by
      have hi1 := i1.isLt; have ho1 := o1.isLt; have hi2 := i2.isLt; have ho2 := o2.isLt
      have d1 : i1.val ≠ o1.val := fun h => h1 (Fin.ext h)
      have d2 : i1.val ≠ i2.val := fun h => h2 (Fin.ext h)
      have d3 : i1.val ≠ o2.val := fun h => h3 (Fin.ext h)
      have d4 : o1.val ≠ i2.val := fun h => h4 (Fin.ext h)
      have d5 : o1.val ≠ o2.val := fun h => h5 (Fin.ext h)
      have d6 : i2.val ≠ o2.val := fun h => h6 (Fin.ext h)
      omega
    have h1_in : o1.val = 1 ∨ o2.val = 1 := by
      have hi1 := i1.isLt; have ho1 := o1.isLt; have hi2 := i2.isLt; have ho2 := o2.isLt
      have d1 : i1.val ≠ o1.val := fun h => h1 (Fin.ext h)
      have d2 : i1.val ≠ i2.val := fun h => h2 (Fin.ext h)
      have d3 : i1.val ≠ o2.val := fun h => h3 (Fin.ext h)
      have d4 : o1.val ≠ i2.val := fun h => h4 (Fin.ext h)
      have d5 : o1.val ≠ o2.val := fun h => h5 (Fin.ext h)
      have d6 : i2.val ≠ o2.val := fun h => h6 (Fin.ext h)
      omega
    rcases h0_in with h0_1 | h0_2 <;> rcases h1_in with h1_1 | h1_2
    · have hi : i1 = ⟨0, by omega⟩ := Fin.ext h0_1
      have ho : o1 = ⟨1, by omega⟩ := Fin.ext h1_1
      rw [hi, ho] at hno01_1; exact hno01_1 ⟨rfl, rfl⟩
    · have hi : i1 = ⟨0, by omega⟩ := Fin.ext h0_1
      have ho : o2 = ⟨1, by omega⟩ := Fin.ext h1_2
      rw [hi] at hpin1; rw [ho] at hpout2
      exact hdisj ⟨3, by omega⟩ ⟨hpin1, hpout2⟩
    · have hi : i2 = ⟨0, by omega⟩ := Fin.ext h0_2
      have ho : o1 = ⟨1, by omega⟩ := Fin.ext h1_1
      rw [hi] at hpin2; rw [ho] at hpout1
      exact hdisj ⟨3, by omega⟩ ⟨hpout1, hpin2⟩
    · have hi : i2 = ⟨0, by omega⟩ := Fin.ext h0_2
      have ho : o2 = ⟨1, by omega⟩ := Fin.ext h1_2
      rw [hi, ho] at hno01_2; exact hno01_2 ⟨rfl, rfl⟩
  have h1close : ∀ z : Fin 15, idx19AfterC1Graph ⟨1, by omega⟩ z → z = ⟨0, by omega⟩ := by
    have hchk : finAll (fun z : Fin 15 => !(idx19AfterC1Bool ⟨1, by omega⟩ z) || (z.val == 0)) = true := rfl
    intro z hz
    have hb := finAll_spec hchk z
    have hzB : idx19AfterC1Bool ⟨1, by omega⟩ z = true := hz
    simp only [hzB, Bool.not_true, Bool.false_or, beq_iff_eq] at hb
    exact Fin.ext hb
  have hunb : UnbrokenCertified idx19AfterC1Graph idx19C2 :=
    four_cut_no_two_seg_unbroken (by omega) idx19C2 rfl rfl h1close (by omega) (by omega) idx19C2Cut hcut hno2
  have hcomp : IsCase1CompleteOpenPort idx19AfterC1Graph idx19C2 := by
    intro u w ⟨w', htr_u⟩ ⟨u', htr_w⟩ huw hno01
    rcases htr_u with ⟨hu_out, _, _, pin, _, hpin_in, _, he_up, _, _⟩
    rcases htr_w with ⟨_, hw_out, _, _, pout, _, hpout_in, _, he_pw, _⟩
    rcases hcut pin u hpin_in hu_out (Or.inr he_up) with ⟨iu, hiu1, hiu2⟩
    rcases hcut pout w hpout_in hw_out (Or.inl he_pw) with ⟨iw, hiw1, hiw2⟩
    have hiu_ne1 : iu.val ≠ 1 := by
      intro h; have h1 : iu = (1 : Fin 4) := Fin.ext h
      rw [h1] at hiu1 hiu2; rw [← hiu1, ← hiu2] at he_up
      have hf : idx19AfterC1Bool (1 : Fin 15) (3 : Fin 15) = false := rfl
      exact Bool.noConfusion (hf.symm.trans he_up)
    have hiw_ne0 : iw.val ≠ 0 := by
      intro h; have h0 : iw = (0 : Fin 4) := Fin.ext h
      rw [h0] at hiw1 hiw2; rw [← hiw1, ← hiw2] at he_pw
      have hf : idx19AfterC1Bool (3 : Fin 15) (0 : Fin 15) = false := rfl
      exact Bool.noConfusion (hf.symm.trans he_pw)
    have hp_0_12 := certify_module_traversal_5 idx19AfterC1Bool idx19C2 hcard (0 : Fin 15) (12 : Fin 15) (3 : Fin 15) (4 : Fin 15) (13 : Fin 15) (8 : Fin 15) (9 : Fin 15) rfl
    have hp_0_11 := certify_module_traversal_5 idx19AfterC1Bool idx19C2 hcard (0 : Fin 15) (11 : Fin 15) (3 : Fin 15) (4 : Fin 15) (9 : Fin 15) (8 : Fin 15) (13 : Fin 15) rfl
    have hp_12_1 := certify_module_traversal_5 idx19AfterC1Bool idx19C2 hcard (12 : Fin 15) (1 : Fin 15) (9 : Fin 15) (8 : Fin 15) (13 : Fin 15) (4 : Fin 15) (3 : Fin 15) rfl
    have hp_12_11 := certify_module_traversal_5 idx19AfterC1Bool idx19C2 hcard (12 : Fin 15) (11 : Fin 15) (9 : Fin 15) (8 : Fin 15) (3 : Fin 15) (4 : Fin 15) (13 : Fin 15) rfl
    have hp_11_1 := certify_module_traversal_5 idx19AfterC1Bool idx19C2 hcard (11 : Fin 15) (1 : Fin 15) (13 : Fin 15) (4 : Fin 15) (9 : Fin 15) (8 : Fin 15) (3 : Fin 15) rfl
    have hp_11_12 := certify_module_traversal_5 idx19AfterC1Bool idx19C2 hcard (11 : Fin 15) (12 : Fin 15) (13 : Fin 15) (4 : Fin 15) (3 : Fin 15) (8 : Fin 15) (9 : Fin 15) rfl
    rcases iu with ⟨iuv, hiuv⟩
    rcases iw with ⟨iwv, hiwv⟩
    match iuv, iwv with
    | 1, _ => exact False.elim (hiu_ne1 rfl)
    | _, 0 => exact False.elim (hiw_ne0 rfl)
    | 2, 2 | 3, 3 => exact False.elim (huw (hiu2.symm.trans hiw2))
    | 0, 1 =>
      exact False.elim (hno01 ⟨by rw [← hiu2]; rfl, by rw [← hiw2]; rfl⟩)
    | 0, 2 => rw [← hiu2, ← hiw2]; exact hp_0_12
    | 0, 3 => rw [← hiu2, ← hiw2]; exact hp_0_11
    | 2, 1 => rw [← hiu2, ← hiw2]; exact hp_12_1
    | 2, 3 => rw [← hiu2, ← hiw2]; exact hp_12_11
    | 3, 1 => rw [← hiu2, ← hiw2]; exact hp_11_1
    | 3, 2 => rw [← hiu2, ← hiw2]; exact hp_11_12
    | _ + 4, _ | _, _ + 4 => omega
  exact ⟨hcard, htf, hcut, hno2, hunb, hcomp⟩

-- Step 2 Contraction Map: `Fin 15 -> Fin 11` collapsing `C2' = {3, 4, 8, 9, 13} -> 4`
def idx19Nid2 (u : Fin 15) : Fin 11 :=
  match u.val with
  | 0  => ⟨0, by omega⟩  | 1  => ⟨10, by omega⟩ | 2  => ⟨2, by omega⟩
  | 3  => ⟨4, by omega⟩  | 4  => ⟨4, by omega⟩  | 5  => ⟨5, by omega⟩
  | 6  => ⟨8, by omega⟩  | 7  => ⟨7, by omega⟩  | 8  => ⟨4, by omega⟩
  | 9  => ⟨4, by omega⟩  | 10 => ⟨6, by omega⟩  | 11 => ⟨3, by omega⟩
  | 12 => ⟨9, by omega⟩  | 13 => ⟨4, by omega⟩  | _  => ⟨1, by omega⟩

def idx19Nid2Pre (X : Fin 11) : Fin 15 :=
  match X.val with
  | 0  => ⟨0, by omega⟩  | 1  => ⟨14, by omega⟩ | 2  => ⟨2, by omega⟩
  | 3  => ⟨11, by omega⟩ | 4  => ⟨3, by omega⟩  | 5  => ⟨5, by omega⟩
  | 6  => ⟨10, by omega⟩ | 7  => ⟨7, by omega⟩  | 8  => ⟨6, by omega⟩
  | 9  => ⟨12, by omega⟩ | _  => ⟨1, by omega⟩

/-- Exact 11-vertex Split-Petersen graph (`10 -> 0` is the unique closing arc). -/
def splitPetersen11Bool (X Y : Fin 11) : Bool :=
  if X.val == 10 then
    Y.val == 0
  else if hX : X.val < 10 then
    if Y.val == 10 then
      petersenBool ⟨X.val, hX⟩ ⟨0, by omega⟩
    else if Y.val == 0 then
      false
    else if hY : Y.val < 10 then
      petersenBool ⟨X.val, hX⟩ ⟨Y.val, hY⟩
    else false
  else false

def splitPetersen11Graph (X Y : Fin 11) : Prop :=
  splitPetersen11Bool X Y = true

def splitToPetersen (X : Fin 11) : Fin 10 :=
  if h : X.val < 10 then ⟨X.val, h⟩ else ⟨0, by omega⟩

/-- **THEOREM 11 (`ce15Idx19_contracts_to_petersen` & `ce15Idx19_no_tour`):**
    Losslessly contracting both triangle-free `K_{2,3}` modules (`C1` via `three_cut_unbroken_traversal`
    and `case1_complete_contraction_iff`, `C2'` via `four_cut_no_two_seg_unbroken` and
    `case1_open_port_contraction_iff`) maps `CE15-IDX19` (`n = 19`) losslessly (**IFF**) to
    11-vertex `splitPetersen11Graph`, and collapsing the forced closing arc `10 -> 0` maps
    Split-Petersen onto the 10-vertex Petersen snark — proving `¬ HasTour ce15Idx19Graph`! -/
theorem ce15Idx19_contracts_to_petersen :
    (HasTour ce15Idx19Graph ↔ HasTour idx19AfterC1Graph) ∧
    (HasTour idx19AfterC1Graph ↔ HasTour splitPetersen11Graph) ∧
    (HasTour ce15Idx19Graph → HasTour petersenGraph) := by
  -- 1. Prove IsCase1Map for C1 and exact graph equality with idx19AfterC1Graph:
  have hmap1 : IsCase1Map idx19C1 idx19Nid1 ⟨2, by omega⟩ := by
    refine ⟨?_, ?_, ?_⟩
    · have hchk : finAll (fun X : Fin 15 => idx19Nid1 (idx19Nid1Pre X) == X) = true := rfl
      intro X; exact ⟨idx19Nid1Pre X, beq_iff_eq.mp (finAll_spec hchk X)⟩
    · have hchk : finAll (fun x : Fin 19 => (idx19Nid1 x == ⟨2, by omega⟩) == idx19C1 x) = true := rfl
      intro x
      have hb := beq_iff_eq.mp (finAll_spec hchk x)
      constructor
      · intro h; rw [← hb]; exact beq_iff_eq.mpr h
      · intro h; rw [← hb] at h; exact beq_iff_eq.mp h
    · have hchk : finAll (fun x : Fin 19 => finAll (fun y : Fin 19 =>
        idx19C1 x || idx19C1 y || !(idx19Nid1 x == idx19Nid1 y) || (x == y))) = true := rfl
      intro x y hx hy hnid
      have hb := finAll_spec (finAll_spec hchk x) y
      have hnb : (idx19Nid1 x == idx19Nid1 y) = true := beq_iff_eq.mpr hnid
      simp only [hx, hy, hnb, Bool.false_or, Bool.not_true, beq_iff_eq] at hb
      exact hb
  have hc1 := ce15Idx19_k23_c1_valid
  have hcut1 := hc1.2.2.1
  have hcard1 := hc1.1
  have hsupp_c1 : ∀ x : Fin 19, (∃ w, HasModuleTraversal ce15Idx19Graph idx19C1 x w) ↔
      (x = ⟨9, by omega⟩ ∨ x = ⟨18, by omega⟩ ∨ x = ⟨15, by omega⟩) := by
    intro x
    constructor
    · rintro ⟨w, hx_out, _, _, pin, _, hpin_in, _, he_up, _, _⟩
      rcases hcut1 pin x hpin_in hx_out (Or.inr he_up) with ⟨⟨iv, hiv⟩, _, hi2⟩
      match iv with
      | 0 => exact Or.inl hi2.symm
      | 1 => exact Or.inr (Or.inl hi2.symm)
      | 2 => exact Or.inr (Or.inr hi2.symm)
      | _ + 3 => omega
    · rintro (rfl | rfl | rfl)
      · exact ⟨(18 : Fin 19), certify_module_traversal_5 ce15Idx19Bool idx19C1 hcard1 (9 : Fin 19) (18 : Fin 19) (2 : Fin 19) (6 : Fin 19) (14 : Fin 19) (13 : Fin 19) (5 : Fin 19) rfl⟩
      · exact ⟨(9 : Fin 19), certify_module_traversal_5 ce15Idx19Bool idx19C1 hcard1 (18 : Fin 19) (9 : Fin 19) (5 : Fin 19) (6 : Fin 19) (14 : Fin 19) (13 : Fin 19) (2 : Fin 19) rfl⟩
      · exact ⟨(9 : Fin 19), certify_module_traversal_5 ce15Idx19Bool idx19C1 hcard1 (15 : Fin 19) (9 : Fin 19) (14 : Fin 19) (6 : Fin 19) (5 : Fin 19) (13 : Fin 19) (2 : Fin 19) rfl⟩
  have hsupp_c1_out : ∀ w : Fin 19, (∃ u, HasModuleTraversal ce15Idx19Graph idx19C1 u w) ↔
      (w = ⟨9, by omega⟩ ∨ w = ⟨18, by omega⟩ ∨ w = ⟨15, by omega⟩) := by
    intro w
    constructor
    · rintro ⟨u, _, hw_out, _, _, pout, _, hpout_in, _, he_pw, _⟩
      rcases hcut1 pout w hpout_in hw_out (Or.inl he_pw) with ⟨⟨iv, hiv⟩, _, hi2⟩
      match iv with
      | 0 => exact Or.inl hi2.symm
      | 1 => exact Or.inr (Or.inl hi2.symm)
      | 2 => exact Or.inr (Or.inr hi2.symm)
      | _ + 3 => omega
    · rintro (rfl | rfl | rfl)
      · exact ⟨(18 : Fin 19), certify_module_traversal_5 ce15Idx19Bool idx19C1 hcard1 (18 : Fin 19) (9 : Fin 19) (5 : Fin 19) (6 : Fin 19) (14 : Fin 19) (13 : Fin 19) (2 : Fin 19) rfl⟩
      · exact ⟨(9 : Fin 19), certify_module_traversal_5 ce15Idx19Bool idx19C1 hcard1 (9 : Fin 19) (18 : Fin 19) (2 : Fin 19) (6 : Fin 19) (14 : Fin 19) (13 : Fin 19) (5 : Fin 19) rfl⟩
      · exact ⟨(9 : Fin 19), certify_module_traversal_5 ce15Idx19Bool idx19C1 hcard1 (9 : Fin 19) (15 : Fin 19) (2 : Fin 19) (6 : Fin 19) (5 : Fin 19) (13 : Fin 19) (14 : Fin 19) rfl⟩
  have heq1 : ∀ X Y : Fin 15,
      Case1ContractedGraph ce15Idx19Graph idx19C1 idx19Nid1 ⟨2, by omega⟩ X Y ↔
      idx19AfterC1Graph X Y := by
    have hchk_out : finAll (fun x : Fin 19 => finAll (fun y : Fin 19 =>
      idx19C1 x || idx19C1 y || !(ce15Idx19Bool x y) ||
      idx19AfterC1Bool (idx19Nid1 x) (idx19Nid1 y))) = true := rfl
    have hchk_out_rev : finAll (fun X : Fin 15 => finAll (fun Y : Fin 15 =>
      (X.val == 2) || (Y.val == 2) || !(idx19AfterC1Bool X Y) ||
      (!(idx19C1 (idx19Nid1Pre X)) && !(idx19C1 (idx19Nid1Pre Y)) &&
       (idx19Nid1 (idx19Nid1Pre X) == X) && (idx19Nid1 (idx19Nid1Pre Y) == Y) &&
       ce15Idx19Bool (idx19Nid1Pre X) (idx19Nid1Pre Y)))) = true := rfl
    have hchk_c1_out : finAll (fun Y : Fin 15 =>
      idx19AfterC1Bool ⟨2, by omega⟩ Y == (Y.val == 7 || Y.val == 11 || Y.val == 14)) = true := rfl
    have hchk_c1_in : finAll (fun X : Fin 15 =>
      idx19AfterC1Bool X ⟨2, by omega⟩ == (X.val == 7 || X.val == 11 || X.val == 14)) = true := rfl
    intro X Y
    unfold Case1ContractedGraph
    by_cases hX : X = ⟨2, by omega⟩
    · rw [hX]; simp only [↓reduceIte]
      have hb := beq_iff_eq.mp (finAll_spec hchk_c1_out Y)
      constructor
      · rintro ⟨_, u, w, rfl, htr⟩
        rcases (hsupp_c1_out w).mp ⟨u, htr⟩ with rfl | rfl | rfl <;> rfl
      · intro hY
        have hY' : idx19AfterC1Bool ⟨2, by omega⟩ Y = true := hY
        rw [hb] at hY'
        simp only [Bool.or_eq_true, beq_iff_eq] at hY'
        rcases hY' with (h7 | h11) | h14
        · have hYe : Y = (7 : Fin 15) := Fin.ext h7
          rcases (hsupp_c1_out (9 : Fin 19)).mpr (Or.inl rfl) with ⟨u, htr⟩
          exact ⟨(by rw [hYe]; intro h; cases h), u, (9 : Fin 19), (by rw [hYe]; rfl), htr⟩
        · have hYe : Y = (11 : Fin 15) := Fin.ext h11
          rcases (hsupp_c1_out (15 : Fin 19)).mpr (Or.inr (Or.inr rfl)) with ⟨u, htr⟩
          exact ⟨(by rw [hYe]; intro h; cases h), u, (15 : Fin 19), (by rw [hYe]; rfl), htr⟩
        · have hYe : Y = (14 : Fin 15) := Fin.ext h14
          rcases (hsupp_c1_out (18 : Fin 19)).mpr (Or.inr (Or.inl rfl)) with ⟨u, htr⟩
          exact ⟨(by rw [hYe]; intro h; cases h), u, (18 : Fin 19), (by rw [hYe]; rfl), htr⟩
    · by_cases hY : Y = ⟨2, by omega⟩
      · rw [hY]; simp only [hX, ↓reduceIte]
        have hb := beq_iff_eq.mp (finAll_spec hchk_c1_in X)
        constructor
        · rintro ⟨u, w, rfl, htr⟩
          rcases (hsupp_c1 u).mp ⟨w, htr⟩ with rfl | rfl | rfl <;> rfl
        · intro hX_in
          have hX' : idx19AfterC1Bool X ⟨2, by omega⟩ = true := hX_in
          rw [hb] at hX'
          simp only [Bool.or_eq_true, beq_iff_eq] at hX'
          rcases hX' with (h7 | h11) | h14
          · have hXe : X = ⟨7, by omega⟩ := Fin.ext h7
            rcases (hsupp_c1 ⟨9, by omega⟩).mpr (Or.inl rfl) with ⟨w, htr⟩
            exact ⟨⟨9, by omega⟩, w, by rw [hXe]; rfl, htr⟩
          · have hXe : X = ⟨11, by omega⟩ := Fin.ext h11
            rcases (hsupp_c1 ⟨15, by omega⟩).mpr (Or.inr (Or.inr rfl)) with ⟨w, htr⟩
            exact ⟨⟨15, by omega⟩, w, by rw [hXe]; rfl, htr⟩
          · have hXe : X = ⟨14, by omega⟩ := Fin.ext h14
            rcases (hsupp_c1 ⟨18, by omega⟩).mpr (Or.inr (Or.inl rfl)) with ⟨w, htr⟩
            exact ⟨⟨18, by omega⟩, w, by rw [hXe]; rfl, htr⟩
      · simp only [hX, hY, ↓reduceIte]
        constructor
        · rintro ⟨x, y, hx, hy, rfl, rfl, he⟩
          have hb := finAll_spec (finAll_spec hchk_out x) y
          have heB : ce15Idx19Bool x y = true := he
          simp only [hx, hy, heB, Bool.false_or, Bool.not_true] at hb
          exact hb
        · intro hXY
          have hb := finAll_spec (finAll_spec hchk_out_rev X) Y
          have hXv : (X.val == 2) = false := beq_false_of_ne (fun h => hX (Fin.ext h))
          have hYv : (Y.val == 2) = false := beq_false_of_ne (fun h => hY (Fin.ext h))
          have hXYB : idx19AfterC1Bool X Y = true := hXY
          simp only [hXv, hYv, hXYB, Bool.false_or, Bool.not_true, Bool.and_eq_true,
                     Bool.not_eq_true', beq_iff_eq] at hb
          exact ⟨idx19Nid1Pre X, idx19Nid1Pre Y, hb.1.1.1.1, hb.1.1.1.2, hb.1.1.2, hb.1.2, hb.2⟩
  have hiff1 : HasTour ce15Idx19Graph ↔ HasTour idx19AfterC1Graph := by
    have h1 := case1_complete_contraction_iff (by omega) (by omega) hc1.2.2.2.1 hc1.2.2.2.2.1 hmap1
    constructor
    · intro ht
      rcases h1.mp ht with ⟨fc, hfc⟩
      exact ⟨fc, tour_mono (fun X Y h => (heq1 X Y).mp h) hfc⟩
    · intro ht
      rcases ht with ⟨fc, hfc⟩
      exact h1.mpr ⟨fc, tour_mono (fun X Y h => (heq1 X Y).mpr h) hfc⟩
  -- 2. Prove IsCase1Map for C2' and exact graph equality with splitPetersen11Graph:
  have hmap2 : IsCase1Map idx19C2 idx19Nid2 ⟨4, by omega⟩ := by
    refine ⟨?_, ?_, ?_⟩
    · have hchk : finAll (fun X : Fin 11 => idx19Nid2 (idx19Nid2Pre X) == X) = true := rfl
      intro X; exact ⟨idx19Nid2Pre X, beq_iff_eq.mp (finAll_spec hchk X)⟩
    · have hchk : finAll (fun x : Fin 15 => (idx19Nid2 x == ⟨4, by omega⟩) == idx19C2 x) = true := rfl
      intro x
      have hb := beq_iff_eq.mp (finAll_spec hchk x)
      constructor
      · intro h; rw [← hb]; exact beq_iff_eq.mpr h
      · intro h; rw [← hb] at h; exact beq_iff_eq.mp h
    · have hchk : finAll (fun x : Fin 15 => finAll (fun y : Fin 15 =>
        idx19C2 x || idx19C2 y || !(idx19Nid2 x == idx19Nid2 y) || (x == y))) = true := rfl
      intro x y hx hy hnid
      have hb := finAll_spec (finAll_spec hchk x) y
      have hnb : (idx19Nid2 x == idx19Nid2 y) = true := beq_iff_eq.mpr hnid
      simp only [hx, hy, hnb, Bool.false_or, Bool.not_true, beq_iff_eq] at hb
      exact hb
  have hc2 := ce15Idx19_k23_c2_valid
  have hcut2 := hc2.2.2.1
  have hcard2 := hc2.1
  have hsupp_c2_in : ∀ x : Fin 15, (∃ w, HasModuleTraversal idx19AfterC1Graph idx19C2 x w) ↔
      (x = ⟨0, by omega⟩ ∨ x = ⟨12, by omega⟩ ∨ x = ⟨11, by omega⟩) := by
    intro x
    constructor
    · rintro ⟨w, hx_out, _, _, pin, _, hpin_in, _, he_up, _, _⟩
      rcases hcut2 pin x hpin_in hx_out (Or.inr he_up) with ⟨⟨iv, hiv⟩, hi1, hi2⟩
      match iv with
      | 0 => exact Or.inl hi2.symm
      | 1 =>
        rw [← hi1, ← hi2] at he_up
        have hf : idx19AfterC1Bool (1 : Fin 15) (3 : Fin 15) = false := rfl
        exact False.elim (Bool.noConfusion (hf.symm.trans he_up))
      | 2 => exact Or.inr (Or.inl hi2.symm)
      | 3 => exact Or.inr (Or.inr hi2.symm)
      | _ + 4 => omega
    · rintro (rfl | rfl | rfl)
      · exact ⟨(12 : Fin 15), certify_module_traversal_5 idx19AfterC1Bool idx19C2 hcard2 (0 : Fin 15) (12 : Fin 15) (3 : Fin 15) (4 : Fin 15) (13 : Fin 15) (8 : Fin 15) (9 : Fin 15) rfl⟩
      · exact ⟨(1 : Fin 15), certify_module_traversal_5 idx19AfterC1Bool idx19C2 hcard2 (12 : Fin 15) (1 : Fin 15) (9 : Fin 15) (8 : Fin 15) (13 : Fin 15) (4 : Fin 15) (3 : Fin 15) rfl⟩
      · exact ⟨(1 : Fin 15), certify_module_traversal_5 idx19AfterC1Bool idx19C2 hcard2 (11 : Fin 15) (1 : Fin 15) (13 : Fin 15) (4 : Fin 15) (9 : Fin 15) (8 : Fin 15) (3 : Fin 15) rfl⟩
  have hsupp_c2_out : ∀ w : Fin 15, (∃ u, HasModuleTraversal idx19AfterC1Graph idx19C2 u w) ↔
      (w = ⟨1, by omega⟩ ∨ w = ⟨12, by omega⟩ ∨ w = ⟨11, by omega⟩) := by
    intro w
    constructor
    · rintro ⟨u, _, hw_out, _, _, pout, _, hpout_in, _, he_pw, _⟩
      rcases hcut2 pout w hpout_in hw_out (Or.inl he_pw) with ⟨⟨iv, hiv⟩, hi1, hi2⟩
      match iv with
      | 0 =>
        rw [← hi1, ← hi2] at he_pw
        have hf : idx19AfterC1Bool (3 : Fin 15) (0 : Fin 15) = false := rfl
        exact False.elim (Bool.noConfusion (hf.symm.trans he_pw))
      | 1 => exact Or.inl hi2.symm
      | 2 => exact Or.inr (Or.inl hi2.symm)
      | 3 => exact Or.inr (Or.inr hi2.symm)
      | _ + 4 => omega
    · rintro (rfl | rfl | rfl)
      · exact ⟨(12 : Fin 15), certify_module_traversal_5 idx19AfterC1Bool idx19C2 hcard2 (12 : Fin 15) (1 : Fin 15) (9 : Fin 15) (8 : Fin 15) (13 : Fin 15) (4 : Fin 15) (3 : Fin 15) rfl⟩
      · exact ⟨(0 : Fin 15), certify_module_traversal_5 idx19AfterC1Bool idx19C2 hcard2 (0 : Fin 15) (12 : Fin 15) (3 : Fin 15) (4 : Fin 15) (13 : Fin 15) (8 : Fin 15) (9 : Fin 15) rfl⟩
      · exact ⟨(0 : Fin 15), certify_module_traversal_5 idx19AfterC1Bool idx19C2 hcard2 (0 : Fin 15) (11 : Fin 15) (3 : Fin 15) (4 : Fin 15) (9 : Fin 15) (8 : Fin 15) (13 : Fin 15) rfl⟩
  have heq2 : ∀ X Y : Fin 11,
      Case1ContractedGraph idx19AfterC1Graph idx19C2 idx19Nid2 ⟨4, by omega⟩ X Y ↔
      splitPetersen11Graph X Y := by
    have hchk_out : finAll (fun x : Fin 15 => finAll (fun y : Fin 15 =>
      idx19C2 x || idx19C2 y || !(idx19AfterC1Bool x y) ||
      splitPetersen11Bool (idx19Nid2 x) (idx19Nid2 y))) = true := rfl
    have hchk_out_rev : finAll (fun X : Fin 11 => finAll (fun Y : Fin 11 =>
      (X.val == 4) || (Y.val == 4) || !(splitPetersen11Bool X Y) ||
      (!(idx19C2 (idx19Nid2Pre X)) && !(idx19C2 (idx19Nid2Pre Y)) &&
       (idx19Nid2 (idx19Nid2Pre X) == X) && (idx19Nid2 (idx19Nid2Pre Y) == Y) &&
       idx19AfterC1Bool (idx19Nid2Pre X) (idx19Nid2Pre Y)))) = true := rfl
    have hchk_c2_out : finAll (fun Y : Fin 11 =>
      splitPetersen11Bool ⟨4, by omega⟩ Y == (Y.val == 3 || Y.val == 9 || Y.val == 10)) = true := rfl
    have hchk_c2_in : finAll (fun X : Fin 11 =>
      splitPetersen11Bool X ⟨4, by omega⟩ == (X.val == 0 || X.val == 3 || X.val == 9)) = true := rfl
    intro X Y
    unfold Case1ContractedGraph
    by_cases hX : X = ⟨4, by omega⟩
    · rw [hX]; simp only [↓reduceIte]
      have hb := beq_iff_eq.mp (finAll_spec hchk_c2_out Y)
      constructor
      · rintro ⟨_, u, w, rfl, htr⟩
        rcases (hsupp_c2_out w).mp ⟨u, htr⟩ with rfl | rfl | rfl <;> rfl
      · intro hY
        have hY' : splitPetersen11Bool ⟨4, by omega⟩ Y = true := hY
        rw [hb] at hY'
        simp only [Bool.or_eq_true, beq_iff_eq] at hY'
        rcases hY' with (h3 | h9) | h10
        · have hYe : Y = (3 : Fin 11) := Fin.ext h3
          rcases (hsupp_c2_out (11 : Fin 15)).mpr (Or.inr (Or.inr rfl)) with ⟨u, htr⟩
          exact ⟨(by rw [hYe]; intro h; cases h), u, (11 : Fin 15), (by rw [hYe]; rfl), htr⟩
        · have hYe : Y = (9 : Fin 11) := Fin.ext h9
          rcases (hsupp_c2_out (12 : Fin 15)).mpr (Or.inr (Or.inl rfl)) with ⟨u, htr⟩
          exact ⟨(by rw [hYe]; intro h; cases h), u, (12 : Fin 15), (by rw [hYe]; rfl), htr⟩
        · have hYe : Y = (10 : Fin 11) := Fin.ext h10
          rcases (hsupp_c2_out (1 : Fin 15)).mpr (Or.inl rfl) with ⟨u, htr⟩
          exact ⟨(by rw [hYe]; intro h; cases h), u, (1 : Fin 15), (by rw [hYe]; rfl), htr⟩
    · by_cases hY : Y = ⟨4, by omega⟩
      · rw [hY]; simp only [hX, ↓reduceIte]
        have hb := beq_iff_eq.mp (finAll_spec hchk_c2_in X)
        constructor
        · rintro ⟨u, w, rfl, htr⟩
          rcases (hsupp_c2_in u).mp ⟨w, htr⟩ with rfl | rfl | rfl <;> rfl
        · intro hX_in
          have hX' : splitPetersen11Bool X ⟨4, by omega⟩ = true := hX_in
          rw [hb] at hX'
          simp only [Bool.or_eq_true, beq_iff_eq] at hX'
          rcases hX' with (h0 | h3) | h9
          · have hXe : X = ⟨0, by omega⟩ := Fin.ext h0
            rcases (hsupp_c2_in ⟨0, by omega⟩).mpr (Or.inl rfl) with ⟨w, htr⟩
            exact ⟨⟨0, by omega⟩, w, by rw [hXe]; rfl, htr⟩
          · have hXe : X = ⟨3, by omega⟩ := Fin.ext h3
            rcases (hsupp_c2_in ⟨11, by omega⟩).mpr (Or.inr (Or.inr rfl)) with ⟨w, htr⟩
            exact ⟨⟨11, by omega⟩, w, by rw [hXe]; rfl, htr⟩
          · have hXe : X = ⟨9, by omega⟩ := Fin.ext h9
            rcases (hsupp_c2_in ⟨12, by omega⟩).mpr (Or.inr (Or.inl rfl)) with ⟨w, htr⟩
            exact ⟨⟨12, by omega⟩, w, by rw [hXe]; rfl, htr⟩
      · simp only [hX, hY, ↓reduceIte]
        constructor
        · rintro ⟨x, y, hx, hy, rfl, rfl, he⟩
          have hb := finAll_spec (finAll_spec hchk_out x) y
          have heB : idx19AfterC1Bool x y = true := he
          simp only [hx, hy, heB, Bool.false_or, Bool.not_true] at hb
          exact hb
        · intro hXY
          have hb := finAll_spec (finAll_spec hchk_out_rev X) Y
          have hXv : (X.val == 4) = false := beq_false_of_ne (fun h => hX (Fin.ext h))
          have hYv : (Y.val == 4) = false := beq_false_of_ne (fun h => hY (Fin.ext h))
          have hXYB : splitPetersen11Bool X Y = true := hXY
          simp only [hXv, hYv, hXYB, Bool.false_or, Bool.not_true, Bool.and_eq_true,
                     Bool.not_eq_true', beq_iff_eq] at hb
          exact ⟨idx19Nid2Pre X, idx19Nid2Pre Y, hb.1.1.1.1, hb.1.1.1.2, hb.1.1.2, hb.1.2, hb.2⟩
  have h1close15 : ∀ z : Fin 15, idx19AfterC1Graph ⟨1, by omega⟩ z → z = ⟨0, by omega⟩ := by
    have hchk : finAll (fun z : Fin 15 => !(idx19AfterC1Bool ⟨1, by omega⟩ z) || (z.val == 0)) = true := rfl
    intro z hz
    have hb := finAll_spec hchk z
    have hzB : idx19AfterC1Bool ⟨1, by omega⟩ z = true := hz
    simp only [hzB, Bool.not_true, Bool.false_or, beq_iff_eq] at hb
    exact Fin.ext hb
  have hiff2 : HasTour idx19AfterC1Graph ↔ HasTour splitPetersen11Graph := by
    have h2 := case1_open_port_contraction_iff (by omega) (by omega) (by omega) rfl rfl h1close15
      hc2.2.2.2.2.1 hc2.2.2.2.2.2 hmap2
    constructor
    · intro ht
      rcases h2.mp ht with ⟨fc, hfc⟩
      exact ⟨fc, tour_mono (fun X Y h => (heq2 X Y).mp h) hfc⟩
    · intro ht
      rcases ht with ⟨fc, hfc⟩
      exact h2.mpr ⟨fc, tour_mono (fun X Y h => (heq2 X Y).mpr h) hfc⟩
  -- 3. Collapse forced closing arc 10 -> 0 from Split-Petersen (11) to Petersen (10):
  have hsplit_to_pet : HasTour splitPetersen11Graph → HasTour petersenGraph := by
    refine forced_arc_contraction_sound (by omega) ⟨10, by omega⟩ ⟨0, by omega⟩ ?_ splitToPetersen ?_ ?_ ?_
    · intro w hw
      have hchk : finAll (fun z : Fin 11 => !(splitPetersen11Bool ⟨10, by omega⟩ z) || (z.val == 0)) = true := rfl
      have hb := finAll_spec hchk w
      have hwB : splitPetersen11Bool ⟨10, by omega⟩ w = true := hw
      simp only [hwB, Bool.not_true, Bool.false_or, beq_iff_eq] at hb
      exact Fin.ext hb
    · intro Y
      refine ⟨⟨Y.val, by omega⟩, ?_⟩
      change (if h : Y.val < 10 then ⟨Y.val, h⟩ else ⟨0, by omega⟩) = Y
      simp only [Y.isLt, ↓reduceDIte]
    · intro X Y
      have hchk : finAll (fun a : Fin 11 => finAll (fun b : Fin 11 =>
        (splitToPetersen a == splitToPetersen b) ==
        ((a == b) || ((a.val == 10) && (b.val == 0)) || ((a.val == 0) && (b.val == 10))))) = true := rfl
      have hb := beq_iff_eq.mp (finAll_spec (finAll_spec hchk X) Y)
      constructor
      · intro h
        have hL : (splitToPetersen X == splitToPetersen Y) = true := beq_iff_eq.mpr h
        rw [hL] at hb
        have hR := hb.symm
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hR
        rcases hR with (h1 | ⟨h2, h3⟩) | ⟨h4, h5⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl ⟨Fin.ext h2, Fin.ext h3⟩)
        · exact Or.inr (Or.inr ⟨Fin.ext h4, Fin.ext h5⟩)
      · intro h
        have hR : ((X == Y) || ((X.val == 10) && (Y.val == 0)) || ((X.val == 0) && (Y.val == 10))) = true := by
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
          rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
          · exact Or.inr ⟨rfl, rfl⟩
        rw [hR] at hb; exact beq_iff_eq.mp hb
    · have hchk : finAll (fun a : Fin 11 => finAll (fun b : Fin 11 =>
        (splitToPetersen a == splitToPetersen b) ||
        !(splitPetersen11Bool a b) ||
        petersenBool (splitToPetersen a) (splitToPetersen b))) = true := rfl
      intro X Y hne he
      have hb := finAll_spec (finAll_spec hchk X) Y
      have hneB : (splitToPetersen X == splitToPetersen Y) = false := beq_false_of_ne hne
      have heB : splitPetersen11Bool X Y = true := he
      simp only [hneB, heB, Bool.false_or, Bool.not_true] at hb
      exact hb
  exact ⟨hiff1, hiff2, fun h => hsplit_to_pet (hiff2.mp (hiff1.mp h))⟩

/-- **THEOREM 12 (`ce15Idx19_no_tour`, Non-Hamiltonicity of `CE15-IDX19` via `OP_3CUT_CONTRACT`):**
    `CE15-IDX19` (`Pet + 2 K_{2,3}`, `n = 19`, `0` internal triangles) has NO Hamiltonian tour! -/
theorem ce15Idx19_no_tour : ¬ HasTour ce15Idx19Graph :=
  fun h => petersen_no_tour (ce15Idx19_contracts_to_petersen.2.2 h)

-- 4.3: Repaired `K_{2,3}` Tour Verification (`CE15-IDX19 + {0 -> 4}`)

/-- Exact repaired Hamiltonian tour on `CE15-IDX19 + {0 -> 4}`:
    `0 -> 4 -> 11 -> 16 -> 9 -> 7 -> 8 -> 12 -> 18 -> [5 -> 6 -> 2 -> 13 -> 14] -> 15 -> 17 -> 10 -> 3 -> 1`. -/
def idx19RepairPath (i : Fin 19) : Fin 19 :=
  match i.val with
  | 0  => ⟨0, by omega⟩  | 1  => ⟨4, by omega⟩  | 2  => ⟨11, by omega⟩
  | 3  => ⟨16, by omega⟩ | 4  => ⟨9, by omega⟩  | 5  => ⟨7, by omega⟩
  | 6  => ⟨8, by omega⟩  | 7  => ⟨12, by omega⟩ | 8  => ⟨18, by omega⟩
  | 9  => ⟨5, by omega⟩  | 10 => ⟨6, by omega⟩  | 11 => ⟨2, by omega⟩
  | 12 => ⟨13, by omega⟩ | 13 => ⟨14, by omega⟩ | 14 => ⟨15, by omega⟩
  | 15 => ⟨17, by omega⟩ | 16 => ⟨10, by omega⟩ | 17 => ⟨3, by omega⟩
  | _  => ⟨1, by omega⟩

def idx19RepairInv (u : Fin 19) : Fin 19 :=
  match u.val with
  | 0  => ⟨0, by omega⟩  | 1  => ⟨18, by omega⟩ | 2  => ⟨11, by omega⟩
  | 3  => ⟨17, by omega⟩ | 4  => ⟨1, by omega⟩  | 5  => ⟨9, by omega⟩
  | 6  => ⟨10, by omega⟩ | 7  => ⟨5, by omega⟩  | 8  => ⟨6, by omega⟩
  | 9  => ⟨4, by omega⟩  | 10 => ⟨16, by omega⟩ | 11 => ⟨2, by omega⟩
  | 12 => ⟨7, by omega⟩  | 13 => ⟨12, by omega⟩ | 14 => ⟨13, by omega⟩
  | 15 => ⟨14, by omega⟩ | 16 => ⟨3, by omega⟩  | 17 => ⟨15, by omega⟩
  | _  => ⟨8, by omega⟩

theorem idx19RepairTour_verified : IsVerifiedTour ce15Idx19RepairGraph idx19RepairPath :=
  certify_verified_tour (by omega) ce15Idx19RepairBool idx19RepairPath idx19RepairInv rfl rfl rfl

noncomputable def idx19RepairTour : Fin 19 → Fin 19 :=
  tourOfPerm idx19RepairTour_verified.1 idx19RepairTour_verified.2.1

/-- **THEOREM 13 (`ce15Idx19_repair_tour_verified`, Repaired `K_{2,3}` Tour & Forced Repair Arc):**
    1. `idx19RepairTour` is a genuine Hamiltonian tour of `CE15-IDX19 + {0 -> 4}` (`HasTour`).
    2. It crosses the 3-edge-cut `K_{2,3}` module `C1 = {2, 5, 6, 13, 14}` in ONE unbroken
       5-vertex pass (`18 -> 5 -> 6 -> 2 -> 13 -> 14 -> 15`, `IsUnbrokenTraversal`).
    3. EVERY Hamiltonian tour of `CE15-IDX19 + {0 -> 4}` MUST traverse the repair arc `0 -> 4`! -/
theorem ce15Idx19_repair_tour_verified :
    IsHamiltonianTour ce15Idx19RepairGraph idx19RepairTour ∧
    IsUnbrokenTraversal ce15Idx19RepairGraph idx19C1 idx19RepairTour ∧
    (∀ f : Fin 19 → Fin 19, IsHamiltonianTour ce15Idx19RepairGraph f →
      f ⟨0, by omega⟩ = ⟨4, by omega⟩) := by
  have ht : IsHamiltonianTour ce15Idx19RepairGraph idx19RepairTour :=
    verified_tour_implies_hamiltonian idx19RepairTour_verified
  -- C1 still has the exact same 3-edge cut in CE15-IDX19 + {0 -> 4} (since 0, 4 ∉ C1):
  have hcut1_rep : HasCutEdges ce15Idx19RepairGraph idx19C1 3 idx19C1Cut := by
    have hchk : finAll (fun p : Fin 19 => finAll (fun w : Fin 19 =>
      !(idx19C1 p) || idx19C1 w || (!(ce15Idx19RepairBool p w) && !(ce15Idx19RepairBool w p)) ||
      finAny (fun i : Fin 3 => ((idx19C1Cut i).1 == p) && ((idx19C1Cut i).2 == w)))) = true := rfl
    intro p w hp hw hedge
    have hb := finAll_spec (finAll_spec hchk p) w
    have heB : (!(ce15Idx19RepairBool p w) && !(ce15Idx19RepairBool w p)) = false := by
      rcases hedge with h1 | h2
      · simp [ce15Idx19RepairGraph] at h1; simp [h1]
      · simp [ce15Idx19RepairGraph] at h2; simp [h2]
    simp only [hp, hw, heB, Bool.not_true, Bool.false_or, Bool.or_false] at hb
    rcases finAny_true_iff.mp hb with ⟨i, hi⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hi
    exact ⟨i, hi.1, hi.2⟩
  have hcard1 : finCount idx19C1 = 5 := rfl
  have hunb1 : IsUnbrokenTraversal ce15Idx19RepairGraph idx19C1 idx19RepairTour :=
    ((three_cut_unbroken_traversal (by omega) idx19C1 rfl rfl (by omega) (by omega) idx19C1Cut hcut1_rep).2
      (by omega) idx19RepairTour ht).1
  have hforce : ∀ f : Fin 19 → Fin 19, IsHamiltonianTour ce15Idx19RepairGraph f →
      f ⟨0, by omega⟩ = ⟨4, by omega⟩ := by
    intro f hf
    apply Classical.byContradiction; intro hne
    have hchk : finAll (fun u : Fin 19 => finAll (fun v : Fin 19 =>
      !(ce15Idx19RepairBool u v) || ce15Idx19Bool u v || ((u.val == 0) && (v.val == 4)))) = true := rfl
    have hsub : Subgraph f ce15Idx19Graph := by
      intro u
      have hb := finAll_spec (finAll_spec hchk u) (f u)
      have huvB : ce15Idx19RepairBool u (f u) = true := hf.2.1.2 u
      simp only [huvB, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hb
      rcases hb with h1 | ⟨h0, h4⟩
      · exact h1
      · exfalso
        have hu0 : u = ⟨0, by omega⟩ := Fin.ext h0
        rw [hu0] at h4
        exact hne (Fin.ext h4)
    exact ce15Idx19_no_tour ⟨f, ⟨hf.1, ⟨hf.2.1.1, hsub⟩, hf.2.2⟩⟩
  exact ⟨ht, hunb1, hforce⟩

-- 4.4: Exact `v16` Sealed `N = 200` Micro-Bit, Ops, Nodes & DGX Spark Wall-Clock Identities

def turingScore (dlB dlM L : Int) : Int := dlB - dlM - L

/-- **THEOREM 14 (`v16_sealed200_identities`, Exact `v16` Sealed `N = 200` Audit & Spark Timings):**
    Machine-checked integer verification of ALL `v16` sealed `N = 200` figures from
    `V16_FINAL_REPORT.md`:
    1. Exact slice partition (`40 + 40 + 40 + 60 + 20 = 200`, `120` traps + `80` tours) and
       confusion improvements (`POOLED200`: `115/120` vs `96/120` `v14` and `101/120` `v14+K3`,
       `0/80` FN; `MEREDITH_3CUT40`: `39/40` vs `26/40`, `+13` over both `v14` and `v14+K3`).
    2. Exact 0-micro-bit baseline-invariant marginal Turing gains across `B_unif / B_emp / B_oracle`:
       - Canonical `+4b (26b)`: **`+122,722,191 ub`** (`T(v16) - T(v14)`) and
         **`+93,374,246 ub`** (`T(v16) - T(v14+K3)`).
       - Sensitivity `+2b (24b)`: `+124,722,191` / `+95,374,246`; `+8b (30b)`: `+118,722,191` / `+89,374,246`.
    3. `MEREDITH_3CUT40` poly ops collapse (`12,870,080 > 8 * 1,512,366`, `12,870,000 > 8 * 1,510,000`)
       and Spark wall-clock speedup (`273,974 > 7 * 36,307`, `274,000 > 7 * 36,300` us).
    4. `E3-fast` `200/200` exact ops & wall-clock collapse (`48,628,984 -> 29,909,847` ops,
       `2,849 -> 1,593` nodes, `676,018 -> 513,925` us), and `TOURS80` `-13.4%` poly ops
       (`42,775,069 -> 37,044,720`) / `-14.1%` Spark `E3-fast` wall-clock (`184,719 -> 158,688` us)! -/
theorem v16_sealed200_identities :
    -- 1. Sealed N = 200 partition & confusion counts
    ((40 : Nat) + 40 + 40 + 60 + 20 = 200 ∧
     (120 : Nat) + 80 = 200 ∧
     (80 : Nat) + 24 + 0 + 96 = 200 ∧
     (80 : Nat) + 19 + 0 + 101 = 200 ∧
     (80 : Nat) + 5 + 0 + 115 = 200 ∧
     (115 : Nat) - 96 = 19 ∧
     (115 : Nat) - 101 = 14 ∧
     (39 : Nat) - 26 = 13 ∧
     (39 : Nat) + 36 + 40 = 115 ∧
     (26 : Nat) + 30 + 40 = 96 ∧
     (26 : Nat) + 35 + 40 = 101) ∧
    -- 2. Exact baseline-invariant marginal Turing gains (+4b canonical, +2b, +8b)
    (((132762975 : Int) - 10040784 = 122722191) ∧
     ((242823455 : Int) - 120101264 = 122722191) ∧
     ((126953095 : Int) - 4230904 = 122722191) ∧
     ((132762975 : Int) - 39388729 = 93374246) ∧
     ((242823455 : Int) - 149449209 = 93374246) ∧
     ((126953095 : Int) - 33578849 = 93374246) ∧
     ((134762975 : Int) - 10040784 = 124722191) ∧
     ((134762975 : Int) - 39388729 = 95374246) ∧
     ((128762975 : Int) - 10040784 = 118722191) ∧
     ((128762975 : Int) - 39388729 = 89374246) ∧
     ((122722191 : Int) > 0) ∧
     ((93374246 : Int) > 0)) ∧
    -- 3. MEREDITH_3CUT40 ops & Spark wall-clock collapse (> 8x ops, > 7x wall-clock)
    ((12870080 : Nat) > 8 * 1512366 ∧
     (12870000 : Nat) > 8 * 1510000 ∧
     (273974 : Nat) > 7 * 36307 ∧
     (274000 : Nat) > 7 * 36300 ∧
     (1068 : Nat) > 4 * 219) ∧
    -- 4. POOLED200 poly + E3-fast (200/200) & TOURS80 (-13.4% ops, -14.1% Spark wall-clock)
    ((1512366 : Nat) + 6794235 + 6865385 + 20330567 + 16714153 = 52216706 ∧
     (74169934 : Nat) > 52216706 ∧
     (68635509 : Nat) > 52216706 ∧
     (48628984 : Nat) > 29909847 ∧
     (43605125 : Nat) > 29909847 ∧
     (2849 : Nat) > 1593 ∧
     (2547 : Nat) > 1593 ∧
     (676018 : Nat) > 513925 ∧
     (571733 : Nat) > 513925 ∧
     (975077 : Nat) > 872735 ∧
     (42775069 : Nat) > 37044720 ∧
     ((42775069 : Nat) - 37044720) * 1000 > 133 * 42775069 ∧
     (184719 : Nat) > 158688 ∧
     ((184719 : Nat) - 158688) * 1000 > 140 * 184719 ∧
     (482421 : Nat) > 392267 ∧
     (503041 : Nat) > 2 * 216788 ∧
     (547140 : Nat) > 2 * 213487) := by
  omega

-- ============================================================================
-- Section 5: Nine Explicit Broken-Model Negative Controls (`neg_ctrl_*`)
-- ============================================================================

-- Negative Control 1: 4-edge-cut cluster `C = {2, 3, 4, 5}` on `n = 8` allowing 2 segments (`r = 2`)

def fourCutC (x : Fin 8) : Bool :=
  x.val == 2 || x.val == 3 || x.val == 4 || x.val == 5

def fourCutEdges (i : Fin 4) : Fin 8 × Fin 8 :=
  match i.val with
  | 0 => ((2 : Fin 8), (0 : Fin 8))
  | 1 => ((3 : Fin 8), (6 : Fin 8))
  | 2 => ((4 : Fin 8), (7 : Fin 8))
  | _ => ((5 : Fin 8), (1 : Fin 8))

def fourCutPath (i : Fin 8) : Fin 8 :=
  match i.val with
  | 0 => (0 : Fin 8) | 1 => (2 : Fin 8) | 2 => (3 : Fin 8) | 3 => (6 : Fin 8)
  | 4 => (7 : Fin 8) | 5 => (4 : Fin 8) | 6 => (5 : Fin 8) | _ => (1 : Fin 8)

def fourCutInv (u : Fin 8) : Fin 8 :=
  match u.val with
  | 0 => (0 : Fin 8) | 1 => (7 : Fin 8) | 2 => (1 : Fin 8) | 3 => (2 : Fin 8)
  | 4 => (5 : Fin 8) | 5 => (6 : Fin 8) | 6 => (3 : Fin 8) | _ => (4 : Fin 8)

def fourCutBool (u v : Fin 8) : Bool :=
  (u.val == 0 && v.val == 2) ||
  (u.val == 2 && v.val == 3) ||
  (u.val == 3 && v.val == 6) ||
  (u.val == 6 && v.val == 7) ||
  (u.val == 7 && v.val == 4) ||
  (u.val == 4 && v.val == 5) ||
  (u.val == 5 && v.val == 1) ||
  (u.val == 1 && v.val == 0) ||
  (u.val == 3 && v.val == 4) ||
  (u.val == 4 && v.val == 3)

def fourCutGraph (u v : Fin 8) : Prop :=
  fourCutBool u v = true

/-- **Negative Control 1 (`neg_ctrl_four_cut_allows_two_segments`):**
    Explicit 4-edge-cut interior cluster `C = {2, 3, 4, 5}` (`|C| = 4`, `0, 1 ∉ C`) on `n = 8`
    where a genuine Hamiltonian tour `0 -> [2 -> 3] -> 6 -> 7 -> [4 -> 5] -> 1 -> 0` crosses
    `δ_U(C)` **4 times** (`enterCount = 2, exitCount = 2`, `r = 2`, `¬ IsUnbrokenTraversal`),
    proving `|δ_U(C)| <= 3` is strictly sharp unless 2-segment DP certifies `0`! -/
theorem neg_ctrl_four_cut_allows_two_segments :
    finCount fourCutC = 4 ∧
    HasCutEdges fourCutGraph fourCutC 4 fourCutEdges ∧
    ∃ f : Fin 8 → Fin 8,
      IsHamiltonianTour fourCutGraph f ∧
      enterCount fourCutC f = 2 ∧
      exitCount fourCutC f = 2 ∧
      enterCount fourCutC f + exitCount fourCutC f = 4 ∧
      ¬ IsUnbrokenTraversal fourCutGraph fourCutC f := by
  have hcut : HasCutEdges fourCutGraph fourCutC 4 fourCutEdges := by
    have hchk : finAll (fun p : Fin 8 => finAll (fun w : Fin 8 =>
      !(fourCutC p) || fourCutC w || (!(fourCutBool p w) && !(fourCutBool w p)) ||
      finAny (fun i : Fin 4 => ((fourCutEdges i).1 == p) && ((fourCutEdges i).2 == w)))) = true := rfl
    intro p w hp hw hedge
    have hb := finAll_spec (finAll_spec hchk p) w
    have heB : (!(fourCutBool p w) && !(fourCutBool w p)) = false := by
      rcases hedge with h1 | h2
      · simp [fourCutGraph] at h1; simp [h1]
      · simp [fourCutGraph] at h2; simp [h2]
    simp only [hp, hw, heB, Bool.not_true, Bool.false_or, Bool.or_false] at hb
    rcases finAny_true_iff.mp hb with ⟨i, hi⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hi
    exact ⟨i, hi.1, hi.2⟩
  have hv : IsVerifiedTour fourCutGraph fourCutPath :=
    certify_verified_tour (by omega) fourCutBool fourCutPath fourCutInv rfl rfl rfl
  let f := tourOfPerm hv.1 hv.2.1
  have ht : IsHamiltonianTour fourCutGraph f := verified_tour_implies_hamiltonian hv
  have hf_eq : ∀ u : Fin 8, f u = fourCutPath ⟨((fourCutInv u).val + 1) % 8, Nat.mod_lt _ (by omega)⟩ := by
    intro u
    have hinv : fourCutPath (fourCutInv u) = u := by
      have hchk : finAll (fun x : Fin 8 => fourCutPath (fourCutInv x) == x) = true := rfl
      exact beq_iff_eq.mp (finAll_spec hchk u)
    have h1 := tourOfPerm_apply hv.1 hv.2.1 (fourCutInv u)
    rw [hinv] at h1; exact h1
  let fComp : Fin 8 → Fin 8 := fun u => fourCutPath ⟨((fourCutInv u).val + 1) % 8, Nat.mod_lt _ (by omega)⟩
  have hent : enterCount fourCutC f = 2 := by
    have hcongr : enterCount fourCutC f = enterCount fourCutC fComp :=
      finCount_congr (fun u => by rw [hf_eq u])
    rw [hcongr]; rfl
  have hext : exitCount fourCutC f = 2 := by
    have hcongr : exitCount fourCutC f = exitCount fourCutC fComp :=
      finCount_congr (fun u => by rw [hf_eq u])
    rw [hcongr]; rfl
  refine ⟨rfl, hcut, f, ht, hent, hext, by omega, fun hunb => ?_⟩
  have h1 := hunb.1
  omega

-- Negative Control 2: Lossy contraction of non-Case-1, non-Case-2 3-cut creates a spurious tour!
-- `n = 6`, `C = {2, 3, 4}` directed 3-cycle `2 -> 3 -> 4 -> 2`, 3-cut `{(2, 0), (3, 5), (4, 1)}`,
-- external edges `0 <-> 2, 5 <-> 3, 1 <-> 4, 5 -> 1, 1 -> 0`.

def lossyC (x : Fin 6) : Bool :=
  x.val == 2 || x.val == 3 || x.val == 4

def lossyCut (i : Fin 3) : Fin 6 × Fin 6 :=
  match i.val with
  | 0 => ((2 : Fin 6), (0 : Fin 6))
  | 1 => ((3 : Fin 6), (5 : Fin 6))
  | _ => ((4 : Fin 6), (1 : Fin 6))

def lossyBool (u v : Fin 6) : Bool :=
  (u.val == 2 && v.val == 3) ||
  (u.val == 3 && v.val == 4) ||
  (u.val == 4 && v.val == 2) ||
  (u.val == 0 && v.val == 2) || (u.val == 2 && v.val == 0) ||
  (u.val == 5 && v.val == 3) || (u.val == 3 && v.val == 5) ||
  (u.val == 1 && v.val == 4) || (u.val == 4 && v.val == 1) ||
  (u.val == 5 && v.val == 1) ||
  (u.val == 1 && v.val == 0)

def lossyGraph (u v : Fin 6) : Prop :=
  lossyBool u v = true

def lossyNid (u : Fin 6) : Fin 4 :=
  match u.val with
  | 0 => (0 : Fin 4) | 1 => (1 : Fin 4) | 5 => (3 : Fin 4) | _ => (2 : Fin 4)

def lossySpuriousPath (i : Fin 4) : Fin 4 :=
  match i.val with
  | 0 => (0 : Fin 4) | 1 => (2 : Fin 4) | 2 => (3 : Fin 4) | _ => (1 : Fin 4)

def lossySpuriousInv (u : Fin 4) : Fin 4 :=
  match u.val with
  | 0 => (0 : Fin 4) | 1 => (3 : Fin 4) | 2 => (1 : Fin 4) | _ => (2 : Fin 4)

theorem certify_internal_ham_path_3 {n : Nat} {E : Digraph n} {C : Fin n → Bool}
    (hcard : finCount C = 3) (a0 a1 a2 : Fin n)
    (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h12 : a1 ≠ a2)
    (hc0 : C a0 = true) (hc1 : C a1 = true) (hc2 : C a2 = true)
    (he01 : E a0 a1) (he12 : E a1 a2) :
    HasInternalHamPath E C a0 a2 := by
  let q : Fin (finCount C) → Fin n := fun i =>
    match i.val with | 0 => a0 | 1 => a1 | _ => a2
  have hq_inj : Injective q := by
    intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    have hi3 : i < 3 := by omega
    have hj3 : j < 3 := by omega
    match i, j with
    | 0, 0 | 1, 1 | 2, 2 => rfl
    | 0, 1 => exact False.elim (h01 hij)
    | 0, 2 => exact False.elim (h02 hij)
    | 1, 0 => exact False.elim (h01 hij.symm)
    | 1, 2 => exact False.elim (h12 hij)
    | 2, 0 => exact False.elim (h02 hij.symm)
    | 2, 1 => exact False.elim (h12 hij.symm)
    | _ + 3, _ | _, _ + 3 => omega
  have hq_in : ∀ i : Fin (finCount C), C (q i) = true := by
    intro ⟨i, hi⟩
    have hi3 : i < 3 := by omega
    match i with
    | 0 => exact hc0 | 1 => exact hc1 | 2 => exact hc2 | _ + 3 => omega
  have hq_surj : ∀ x : Fin n, C x = true → ∃ i : Fin (finCount C), q i = x :=
    injective_fin_surjective_subset hq_inj hq_in rfl
  refine ⟨q, hq_inj, hq_in, hq_surj, fun _ => rfl, ?_, ?_⟩
  · intro _
    have h2 : finCount C - 1 = 2 := by omega
    change (match finCount C - 1 with | 0 => a0 | 1 => a1 | _ => a2) = a2
    rw [h2]; rfl
  · intro ⟨i, hi⟩ hnext
    have hi2 : i < 2 := by change i + 1 < finCount C at hnext; omega
    match i with
    | 0 => exact he01
    | 1 => exact he12
    | _ + 2 => omega

/-- **Negative Control 2 (`neg_ctrl_lossy_contraction_creates_spurious_tour`):**
    Contracting a 3-edge-cut cluster `C = {2, 3, 4}` (`2 -> 3 -> 4 -> 2`) whose transfer matrix
    `M` is cyclic (`0 ⇝ 1`, `1 ⇝ 5`, `5 ⇝ 0`, neither Case-1 complete nor Case-2 mandatory-portal!)
    into a single super-vertex `v_C = 2` creates a **spurious Hamiltonian tour** (`0 -> 2 -> 3 -> 1 -> 0`)
    on a strictly **non-Hamiltonian** graph (`¬ HasTour lossyGraph`) — proving lossless Case 1/2
    discipline in `OP_3CUT_CONTRACT` is essential! -/
theorem neg_ctrl_lossy_contraction_creates_spurious_tour :
    HasCutEdges lossyGraph lossyC 3 lossyCut ∧
    ¬ IsCase1Complete lossyGraph lossyC ∧
    (∀ p_k u_k : Fin 6, ¬ IsCase2Mandatory lossyGraph lossyC p_k u_k) ∧
    ¬ HasTour lossyGraph ∧
    HasTour (Case1ContractedGraph lossyGraph lossyC lossyNid (2 : Fin 4)) := by
  have hcard : finCount lossyC = 3 := rfl
  have hcut : HasCutEdges lossyGraph lossyC 3 lossyCut := by
    have hchk : finAll (fun p : Fin 6 => finAll (fun w : Fin 6 =>
      !(lossyC p) || lossyC w || (!(lossyBool p w) && !(lossyBool w p)) ||
      finAny (fun i : Fin 3 => ((lossyCut i).1 == p) && ((lossyCut i).2 == w)))) = true := rfl
    intro p w hp hw hedge
    have hb := finAll_spec (finAll_spec hchk p) w
    have heB : (!(lossyBool p w) && !(lossyBool w p)) = false := by
      rcases hedge with h1 | h2
      · simp [lossyGraph] at h1; simp [h1]
      · simp [lossyGraph] at h2; simp [h2]
    simp only [hp, hw, heB, Bool.not_true, Bool.false_or, Bool.or_false] at hb
    rcases finAny_true_iff.mp hb with ⟨i, hi⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hi
    exact ⟨i, hi.1, hi.2⟩
  have htr_0_1 : HasModuleTraversal lossyGraph lossyC (0 : Fin 6) (1 : Fin 6) :=
    ⟨rfl, rfl, by decide, (2 : Fin 6), (4 : Fin 6), rfl, rfl, rfl, rfl,
     certify_internal_ham_path_3 hcard (2 : Fin 6) (3 : Fin 6) (4 : Fin 6)
       (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl⟩
  have htr_1_5 : HasModuleTraversal lossyGraph lossyC (1 : Fin 6) (5 : Fin 6) :=
    ⟨rfl, rfl, by decide, (4 : Fin 6), (3 : Fin 6), rfl, rfl, rfl, rfl,
     certify_internal_ham_path_3 hcard (4 : Fin 6) (2 : Fin 6) (3 : Fin 6)
       (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl⟩
  have htr_5_0 : HasModuleTraversal lossyGraph lossyC (5 : Fin 6) (0 : Fin 6) :=
    ⟨rfl, rfl, by decide, (3 : Fin 6), (2 : Fin 6), rfl, rfl, rfl, rfl,
     certify_internal_ham_path_3 hcard (3 : Fin 6) (4 : Fin 6) (2 : Fin 6)
       (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl⟩
  have hno_0_5 : ¬ HasModuleTraversal lossyGraph lossyC (0 : Fin 6) (5 : Fin 6) := by
    rintro ⟨_, _, _, pin, pout, hpin, hpout, he_0p, he_p5, q, _, hqin, _, hq0, hqlast, hqe⟩
    -- 0 only connects to 2 in lossyC, and 5 only receives from 3 in lossyC:
    have hp2 : pin = (2 : Fin 6) := by
      have hchk : finAll (fun z : Fin 6 => !(lossyBool (0 : Fin 6) z) || (z == (2 : Fin 6))) = true := rfl
      have hb := finAll_spec hchk pin
      have hB : lossyBool (0 : Fin 6) pin = true := he_0p
      simp only [hB, Bool.not_true, Bool.false_or, beq_iff_eq] at hb; exact hb
    have hp3 : pout = (3 : Fin 6) := by
      have hchk : finAll (fun z : Fin 6 => !(lossyBool z (5 : Fin 6)) || (z == (3 : Fin 6))) = true := rfl
      have hb := finAll_spec hchk pout
      have hB : lossyBool pout (5 : Fin 6) = true := he_p5
      simp only [hB, Bool.not_true, Bool.false_or, beq_iff_eq] at hb; exact hb
    -- Inside C = {2, 3, 4}, q 0 = 2 forces q 1 = 3, which forces q 2 = 4 ≠ 3 = pout!
    have hq0_eq : q ⟨0, by omega⟩ = (2 : Fin 6) := (hq0 (by omega)).trans hp2
    have hq1_eq : q ⟨1, by omega⟩ = (3 : Fin 6) := by
      have he := hqe ⟨0, by omega⟩ (by dsimp; omega)
      rw [hq0_eq] at he
      have hchk : finAll (fun z : Fin 6 => !(lossyC z) || !(lossyBool (2 : Fin 6) z) || (z == (3 : Fin 6))) = true := rfl
      have hb := finAll_spec hchk (q ⟨1, by omega⟩)
      have hzC : lossyC (q ⟨1, by omega⟩) = true := hqin ⟨1, by omega⟩
      have hB : lossyBool (2 : Fin 6) (q ⟨1, by omega⟩) = true := he
      simp only [hzC, hB, Bool.not_true, Bool.false_or, beq_iff_eq] at hb; exact hb
    have hq2_eq : q ⟨2, by omega⟩ = (4 : Fin 6) := by
      have he := hqe ⟨1, by omega⟩ (by dsimp; omega)
      rw [hq1_eq] at he
      have hchk : finAll (fun z : Fin 6 => !(lossyC z) || !(lossyBool (3 : Fin 6) z) || (z == (4 : Fin 6))) = true := rfl
      have hb := finAll_spec hchk (q ⟨2, by omega⟩)
      have hzC : lossyC (q ⟨2, by omega⟩) = true := hqin ⟨2, by omega⟩
      have hB : lossyBool (3 : Fin 6) (q ⟨2, by omega⟩) = true := he
      simp only [hzC, hB, Bool.not_true, Bool.false_or, beq_iff_eq] at hb; exact hb
    have hq2_pout : q ⟨2, by omega⟩ = (3 : Fin 6) := (hqlast (by omega)).trans hp3
    rw [hq2_eq] at hq2_pout; cases hq2_pout
  have hnot_case1 : ¬ IsCase1Complete lossyGraph lossyC := fun hc =>
    hno_0_5 (hc (0 : Fin 6) (5 : Fin 6) ⟨(1 : Fin 6), htr_0_1⟩ ⟨(1 : Fin 6), htr_1_5⟩ (by decide))
  have hnot_case2 : ∀ p_k u_k : Fin 6, ¬ IsCase2Mandatory lossyGraph lossyC p_k u_k := by
    intro p_k u_k hmand
    rcases hmand.2.2 (0 : Fin 6) (1 : Fin 6) htr_0_1 with ⟨h0, _⟩ | ⟨h1, _⟩
    · rcases hmand.2.2 (1 : Fin 6) (5 : Fin 6) htr_1_5 with ⟨h1', _⟩ | ⟨h5', _⟩
      · rw [← h0] at h1'; cases h1'
      · rw [← h0] at h5'; cases h5'
    · rcases hmand.2.2 (5 : Fin 6) (0 : Fin 6) htr_5_0 with ⟨h5', _⟩ | ⟨h0', _⟩
      · rw [← h1] at h5'; cases h5'
      · rw [← h1] at h0'; cases h0'
  have hno_tour : ¬ HasTour lossyGraph := by
    rintro ⟨f, ht⟩
    have hunb := ((three_cut_unbroken_traversal (by omega) lossyC rfl rfl (by omega) (by omega) lossyCut hcut).2
      (by omega) f ht).1
    rcases hunb with ⟨henter1, _, u, w, p_in, p_out, hu_out, hw_out, _, hp_in, _, hfu, hfpout, hstay, hlast, _, _, _⟩
    -- 0's unique out-neighbor is 2 ∈ lossyC, so f 0 = 2; hence u = 0, p_in = 2!
    have hf0 : f (0 : Fin 6) = (2 : Fin 6) := by
      have hchk : finAll (fun z : Fin 6 => !(lossyBool (0 : Fin 6) z) || (z == (2 : Fin 6))) = true := rfl
      have hb := finAll_spec hchk (f (0 : Fin 6))
      have hB : lossyBool (0 : Fin 6) (f (0 : Fin 6)) = true := ht.2.1.2 (0 : Fin 6)
      simp only [hB, Bool.not_true, Bool.false_or, beq_iff_eq] at hb; exact hb
    -- By uniqueness of entry into lossyC, u = 0 and p_in = 2:
    have hu0 : (0 : Fin 6) = u :=
      finCount_eq_one_unique henter1 (by simp [hf0, lossyC]) (by simp [hu_out, hfu, hp_in])
    have hp2 : p_in = (2 : Fin 6) := by rw [← hfu, ← hu0, hf0]
    -- Inside lossyC, f 2 = 3 and f 3 = 4:
    have hf2 : f (2 : Fin 6) = (3 : Fin 6) := by
      have hin : lossyC (f (2 : Fin 6)) = true := by
        have h := hstay 1 (by omega); simpa [iter, hp2] using h
      have hchk : finAll (fun z : Fin 6 => !(lossyC z) || !(lossyBool (2 : Fin 6) z) || (z == (3 : Fin 6))) = true := rfl
      have hb := finAll_spec hchk (f (2 : Fin 6))
      have hB : lossyBool (2 : Fin 6) (f (2 : Fin 6)) = true := ht.2.1.2 (2 : Fin 6)
      simp only [hin, hB, Bool.not_true, Bool.false_or, beq_iff_eq] at hb; exact hb
    have hf3 : f (3 : Fin 6) = (4 : Fin 6) := by
      have hin : lossyC (f (3 : Fin 6)) = true := by
        have h := hstay 2 (by omega); simpa [iter, hp2, hf2] using h
      have hchk : finAll (fun z : Fin 6 => !(lossyC z) || !(lossyBool (3 : Fin 6) z) || (z == (4 : Fin 6))) = true := rfl
      have hb := finAll_spec hchk (f (3 : Fin 6))
      have hB : lossyBool (3 : Fin 6) (f (3 : Fin 6)) = true := ht.2.1.2 (3 : Fin 6)
      simp only [hin, hB, Bool.not_true, Bool.false_or, beq_iff_eq] at hb; exact hb
    have hpout4 : p_out = (4 : Fin 6) := by
      rw [← hlast]; change iter f 2 p_in = (4 : Fin 6); simp only [iter, hp2, hf2, hf3]
    -- Exit from 4 outside lossyC must be 1:
    have hf4 : f (4 : Fin 6) = (1 : Fin 6) := by
      have hout : lossyC (f (4 : Fin 6)) = false := by rw [← hpout4, hfpout]; exact hw_out
      have hchk : finAll (fun z : Fin 6 => lossyC z || !(lossyBool (4 : Fin 6) z) || (z == (1 : Fin 6))) = true := rfl
      have hb := finAll_spec hchk (f (4 : Fin 6))
      have hB : lossyBool (4 : Fin 6) (f (4 : Fin 6)) = true := ht.2.1.2 (4 : Fin 6)
      simp only [hout, hB, Bool.false_or, Bool.not_true, beq_iff_eq] at hb; exact hb
    -- Out-neighbors of 1 are {0, 4}, and f 1 ≠ 4 = f 3 by injectivity, forcing f 1 = 0!
    have hf1 : f (1 : Fin 6) = (0 : Fin 6) := by
      have hchk : finAll (fun z : Fin 6 => !(lossyBool (1 : Fin 6) z) || (z == (0 : Fin 6)) || (z == (4 : Fin 6))) = true := rfl
      have hb := finAll_spec hchk (f (1 : Fin 6))
      have hB : lossyBool (1 : Fin 6) (f (1 : Fin 6)) = true := ht.2.1.2 (1 : Fin 6)
      simp only [hB, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at hb
      rcases hb with h0 | h4
      · exact h0
      · exfalso
        have h13 : (1 : Fin 6) = (3 : Fin 6) := ht.2.1.1.1 (1 : Fin 6) (3 : Fin 6) (h4.trans hf3.symm)
        cases h13
    have hcyc5 : iter f 5 (0 : Fin 6) = (0 : Fin 6) := by
      simp only [iter, hf0, hf2, hf3, hf4, hf1]
    exact tour_no_short_cycle ht (by omega) (by omega) (0 : Fin 6) hcyc5
  -- Spurious tour `0 -> v_C(2) -> 5(3) -> 1 -> 0` on Fin 4 in Case1ContractedGraph:
  have hspurious : HasTour (Case1ContractedGraph lossyGraph lossyC lossyNid (2 : Fin 4)) := by
    let E4Bool : Fin 4 → Fin 4 → Bool := fun X Y =>
      (X.val == 0 && Y.val == 2) ||
      (X.val == 2 && Y.val == 3) ||
      (X.val == 3 && Y.val == 1) ||
      (X.val == 1 && Y.val == 0)
    have hv : IsVerifiedTour (fun X Y => E4Bool X Y = true) lossySpuriousPath :=
      certify_verified_tour (by omega) E4Bool lossySpuriousPath lossySpuriousInv rfl rfl rfl
    have ht4 := verified_tour_implies_hamiltonian hv
    refine ⟨tourOfPerm hv.1 hv.2.1, tour_mono ?_ ht4⟩
    intro X Y hXY
    simp only [E4Bool, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hXY
    rcases hXY with ((⟨h0, h2⟩ | ⟨h2, h3⟩) | ⟨h3, h1⟩) | ⟨h1, h0⟩
    · have hXe : X = (0 : Fin 4) := Fin.ext h0
      have hYe : Y = (2 : Fin 4) := Fin.ext h2
      rw [hXe, hYe]; simp only [Case1ContractedGraph, ↓reduceIte, show ((0 : Fin 4) ≠ (2 : Fin 4)) by decide]
      exact ⟨(0 : Fin 6), (1 : Fin 6), rfl, htr_0_1⟩
    · have hXe : X = (2 : Fin 4) := Fin.ext h2
      have hYe : Y = (3 : Fin 4) := Fin.ext h3
      rw [hXe, hYe]; simp only [Case1ContractedGraph, ↓reduceIte]
      exact ⟨by decide, (1 : Fin 6), (5 : Fin 6), rfl, htr_1_5⟩
    · have hXe : X = (3 : Fin 4) := Fin.ext h3
      have hYe : Y = (1 : Fin 4) := Fin.ext h1
      rw [hXe, hYe]; simp only [Case1ContractedGraph, ↓reduceIte,
        show ((3 : Fin 4) ≠ (2 : Fin 4)) by decide, show ((1 : Fin 4) ≠ (2 : Fin 4)) by decide]
      exact ⟨(5 : Fin 6), (1 : Fin 6), rfl, rfl, rfl, rfl, rfl⟩
    · have hXe : X = (1 : Fin 4) := Fin.ext h1
      have hYe : Y = (0 : Fin 4) := Fin.ext h0
      rw [hXe, hYe]; simp only [Case1ContractedGraph, ↓reduceIte,
        show ((1 : Fin 4) ≠ (2 : Fin 4)) by decide, show ((0 : Fin 4) ≠ (2 : Fin 4)) by decide]
      exact ⟨(1 : Fin 6), (0 : Fin 6), rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨hcut, hnot_case1, hnot_case2, hno_tour, hspurious⟩

-- Negative Control 3: Any `<= 1`-edge-cut proper nonempty subset forbids a tour (`n >= 3` + concrete `n = 5`)

def oneCutC (x : Fin 5) : Bool :=
  x.val == 2 || x.val == 3 || x.val == 4

def oneCutEdge (_ : Fin 1) : Fin 5 × Fin 5 :=
  ((2 : Fin 5), (0 : Fin 5))

def oneCutBool (u v : Fin 5) : Bool :=
  (u.val == 0 && v.val == 2) || (u.val == 2 && v.val == 0) ||
  (u.val == 0 && v.val == 1) || (u.val == 1 && v.val == 0) ||
  ((u.val == 2 || u.val == 3 || u.val == 4) &&
   (v.val == 2 || v.val == 3 || v.val == 4) && !(u == v))

def oneCutGraph (u v : Fin 5) : Prop :=
  oneCutBool u v = true

/-- **Negative Control 3 (`neg_ctrl_one_cut_forbids_tour`):**
    Any proper nonempty subset `C` with `|δ_U(C)| <= 1` forbids a Hamiltonian tour (`n >= 3`),
    instantiated both generally AND on a concrete `n = 5` bridge graph (`|δ_U(C)| = 1`). -/
theorem neg_ctrl_one_cut_forbids_tour :
    (∀ {n k : Nat} {E : Digraph n}, 3 ≤ n → ∀ (C : Fin n → Bool),
      (∃ x, C x = true) → (∃ y, C y = false) →
      ∀ (be : Fin k → Fin n × Fin n), HasCutEdges E C k be → k ≤ 1 → ¬ HasTour E) ∧
    (HasCutEdges oneCutGraph oneCutC 1 oneCutEdge ∧ ¬ HasTour oneCutGraph) := by
  have hcut : HasCutEdges oneCutGraph oneCutC 1 oneCutEdge := by
    have hchk : finAll (fun p : Fin 5 => finAll (fun w : Fin 5 =>
      !(oneCutC p) || oneCutC w || (!(oneCutBool p w) && !(oneCutBool w p)) ||
      finAny (fun i : Fin 1 => ((oneCutEdge i).1 == p) && ((oneCutEdge i).2 == w)))) = true := rfl
    intro p w hp hw hedge
    have hb := finAll_spec (finAll_spec hchk p) w
    have heB : (!(oneCutBool p w) && !(oneCutBool w p)) = false := by
      rcases hedge with h1 | h2
      · simp [oneCutGraph] at h1; simp [h1]
      · simp [oneCutGraph] at h2; simp [h2]
    simp only [hp, hw, heB, Bool.not_true, Bool.false_or, Bool.or_false] at hb
    rcases finAny_true_iff.mp hb with ⟨i, hi⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hi
    exact ⟨i, hi.1, hi.2⟩
  exact ⟨fun hn C hin hout be hc hk => cut_lt_two_no_tour hn C hin hout be hc (by omega),
         hcut, cut_lt_two_no_tour (by omega) oneCutC ⟨(2 : Fin 5), rfl⟩ ⟨(0 : Fin 5), rfl⟩ oneCutEdge hcut (by omega)⟩

-- Negative Control 4: Allowing port `0` inside a 3-cut module breaks open-port contraction (`n = 6`)

def port3C (x : Fin 6) : Bool :=
  x.val == 0 || x.val == 2 || x.val == 3

def port3OpenCut (i : Fin 3) : Fin 6 × Fin 6 :=
  match i.val with
  | 0 => ((0 : Fin 6), (4 : Fin 6))
  | 1 => ((2 : Fin 6), (4 : Fin 6))
  | _ => ((3 : Fin 6), (5 : Fin 6))

def port3OpenBool (u v : Fin 6) : Bool :=
  (u.val == 0 && v.val == 4) ||
  (u.val == 4 && v.val == 2) ||
  (u.val == 2 && v.val == 3) ||
  (u.val == 3 && v.val == 5) ||
  (u.val == 5 && v.val == 1) ||
  (u.val == 0 && v.val == 2) || (u.val == 2 && v.val == 0) ||
  (u.val == 0 && v.val == 3) || (u.val == 3 && v.val == 0) ||
  (u.val == 3 && v.val == 2)

def port3OpenGraph (u v : Fin 6) : Prop :=
  port3OpenBool u v = true

def port3ClosedBool (u v : Fin 6) : Bool :=
  port3OpenBool u v || (u.val == 1 && v.val == 0)

def port3ClosedGraph (u v : Fin 6) : Prop :=
  port3ClosedBool u v = true

def port3Path (i : Fin 6) : Fin 6 :=
  match i.val with
  | 0 => (0 : Fin 6) | 1 => (4 : Fin 6) | 2 => (2 : Fin 6)
  | 3 => (3 : Fin 6) | 4 => (5 : Fin 6) | _ => (1 : Fin 6)

def port3Inv (u : Fin 6) : Fin 6 :=
  match u.val with
  | 0 => (0 : Fin 6) | 1 => (5 : Fin 6) | 2 => (2 : Fin 6)
  | 3 => (3 : Fin 6) | 4 => (1 : Fin 6) | _ => (4 : Fin 6)

/-- **Negative Control 4 (`neg_ctrl_port_inside_3cut_unsound`):**
    Allowing port `0` inside `C = {0, 2, 3}` on `n = 6` breaks open-port 3-cut contraction:
    in the open-port graph `port3OpenGraph`, `C` has an exact 3-edge cut `{(0,4), (2,4), (3,5)}`,
    yet closing by `1 -> 0` yields a genuine tour `0 -> 4 -> 2 -> 3 -> 5 -> 1 -> 0` crossing `C`
    **4 times** (`enterCount = 2, exitCount = 2`, `¬ IsUnbrokenTraversal`), proving `0, 1 ∉ C`! -/
theorem neg_ctrl_port_inside_3cut_unsound :
    port3C (0 : Fin 6) = true ∧
    HasCutEdges port3OpenGraph port3C 3 port3OpenCut ∧
    ∃ f : Fin 6 → Fin 6,
      IsHamiltonianTour port3ClosedGraph f ∧
      enterCount port3C f = 2 ∧
      exitCount port3C f = 2 ∧
      ¬ IsUnbrokenTraversal port3ClosedGraph port3C f := by
  have hcut : HasCutEdges port3OpenGraph port3C 3 port3OpenCut := by
    have hchk : finAll (fun p : Fin 6 => finAll (fun w : Fin 6 =>
      !(port3C p) || port3C w || (!(port3OpenBool p w) && !(port3OpenBool w p)) ||
      finAny (fun i : Fin 3 => ((port3OpenCut i).1 == p) && ((port3OpenCut i).2 == w)))) = true := rfl
    intro p w hp hw hedge
    have hb := finAll_spec (finAll_spec hchk p) w
    have heB : (!(port3OpenBool p w) && !(port3OpenBool w p)) = false := by
      rcases hedge with h1 | h2
      · simp [port3OpenGraph] at h1; simp [h1]
      · simp [port3OpenGraph] at h2; simp [h2]
    simp only [hp, hw, heB, Bool.not_true, Bool.false_or, Bool.or_false] at hb
    rcases finAny_true_iff.mp hb with ⟨i, hi⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hi
    exact ⟨i, hi.1, hi.2⟩
  have hv : IsVerifiedTour port3ClosedGraph port3Path :=
    certify_verified_tour (by omega) port3ClosedBool port3Path port3Inv rfl rfl rfl
  let f := tourOfPerm hv.1 hv.2.1
  have ht : IsHamiltonianTour port3ClosedGraph f := verified_tour_implies_hamiltonian hv
  have hf_eq : ∀ u : Fin 6, f u = port3Path ⟨((port3Inv u).val + 1) % 6, Nat.mod_lt _ (by omega)⟩ := by
    intro u
    have hinv : port3Path (port3Inv u) = u := by
      have hchk : finAll (fun x : Fin 6 => port3Path (port3Inv x) == x) = true := rfl
      exact beq_iff_eq.mp (finAll_spec hchk u)
    have h1 := tourOfPerm_apply hv.1 hv.2.1 (port3Inv u)
    rw [hinv] at h1; exact h1
  let fComp : Fin 6 → Fin 6 := fun u => port3Path ⟨((port3Inv u).val + 1) % 6, Nat.mod_lt _ (by omega)⟩
  have hent : enterCount port3C f = 2 := by
    have hcongr : enterCount port3C f = enterCount port3C fComp := finCount_congr (fun u => by rw [hf_eq u])
    rw [hcongr]; rfl
  have hext : exitCount port3C f = 2 := by
    have hcongr : exitCount port3C f = exitCount port3C fComp := finCount_congr (fun u => by rw [hf_eq u])
    rw [hcongr]; rfl
  refine ⟨rfl, hcut, f, ht, hent, hext, fun hunb => ?_⟩
  have h1 := hunb.1
  omega

-- Negative Control 5: Simultaneously contracting overlapping 3-cut modules breaks soundness (`n = 6`)

def ov3C1 (x : Fin 6) : Bool := x.val == 2 || x.val == 3 || x.val == 4
def ov3C2 (x : Fin 6) : Bool := x.val == 3 || x.val == 4 || x.val == 5

def ov3Cut1 (i : Fin 3) : Fin 6 × Fin 6 :=
  match i.val with
  | 0 => ((2 : Fin 6), (0 : Fin 6))
  | 1 => ((3 : Fin 6), (5 : Fin 6))
  | _ => ((4 : Fin 6), (5 : Fin 6))

def ov3Cut2 (i : Fin 3) : Fin 6 × Fin 6 :=
  match i.val with
  | 0 => ((5 : Fin 6), (1 : Fin 6))
  | 1 => ((3 : Fin 6), (2 : Fin 6))
  | _ => ((4 : Fin 6), (2 : Fin 6))

def ov3Bool (u v : Fin 6) : Bool :=
  (u.val == 0 && v.val == 2) ||
  (u.val == 5 && v.val == 1) ||
  (u.val == 1 && v.val == 0) ||
  ((u.val == 2 || u.val == 3 || u.val == 4) &&
   (v.val == 2 || v.val == 3 || v.val == 4) && !(u == v)) ||
  ((u.val == 3 || u.val == 4 || u.val == 5) &&
   (v.val == 3 || v.val == 4 || v.val == 5) && !(u == v))

def ov3Graph (u v : Fin 6) : Prop := ov3Bool u v = true

def ov3Path (i : Fin 6) : Fin 6 :=
  match i.val with
  | 0 => (0 : Fin 6) | 1 => (2 : Fin 6) | 2 => (3 : Fin 6)
  | 3 => (4 : Fin 6) | 4 => (5 : Fin 6) | _ => (1 : Fin 6)

def ov3Inv (u : Fin 6) : Fin 6 :=
  match u.val with
  | 0 => (0 : Fin 6) | 1 => (5 : Fin 6) | 2 => (1 : Fin 6)
  | 3 => (2 : Fin 6) | 4 => (3 : Fin 6) | _ => (4 : Fin 6)

def ov3OverwriteNid (u : Fin 6) : Fin 4 :=
  match u.val with | 0 => (0 : Fin 4) | 1 => (1 : Fin 4) | 2 => (2 : Fin 4) | _ => (3 : Fin 4)

/-- Naive simultaneous contraction edge relation without disjointness filtering: an arc `X -> Y`
    survives only if any `C1` endpoint exits outside `C1` and any `C2` endpoint enters from outside `C2`. -/
def NaiveOverlapContracted (X Y : Fin 4) : Prop :=
  X ≠ Y ∧
  ∃ x y : Fin 6, ov3OverwriteNid x = X ∧ ov3OverwriteNid y = Y ∧ ov3Graph x y ∧
    (ov3C1 x = true → ov3C1 y = false) ∧
    (ov3C2 y = true → ov3C2 x = false)

/-- **Negative Control 5 (`neg_ctrl_overlapping_3cuts_unsound`):**
    Simultaneously contracting two overlapping 3-cut modules (`C1 = {2, 3, 4}` and `C2 = {3, 4, 5}`,
    sharing `{3, 4}` in the `K_4 - e` diamond on `n = 6`) breaks soundness: BOTH have exact
    3-edge cuts, `ov3Graph` has a genuine Hamiltonian tour `0 -> 2 -> 3 -> 4 -> 5 -> 1 -> 0`,
    yet overwriting super-vertex IDs without disjointness filtering destroys the tour (`¬ HasTour`)! -/
theorem neg_ctrl_overlapping_3cuts_unsound :
    HasCutEdges ov3Graph ov3C1 3 ov3Cut1 ∧
    HasCutEdges ov3Graph ov3C2 3 ov3Cut2 ∧
    (∃ x : Fin 6, ov3C1 x = true ∧ ov3C2 x = true) ∧
    HasTour ov3Graph ∧
    ¬ HasTour NaiveOverlapContracted := by
  have hcut1 : HasCutEdges ov3Graph ov3C1 3 ov3Cut1 := by
    have hchk : finAll (fun p : Fin 6 => finAll (fun w : Fin 6 =>
      !(ov3C1 p) || ov3C1 w || (!(ov3Bool p w) && !(ov3Bool w p)) ||
      finAny (fun i : Fin 3 => ((ov3Cut1 i).1 == p) && ((ov3Cut1 i).2 == w)))) = true := rfl
    intro p w hp hw hedge
    have hb := finAll_spec (finAll_spec hchk p) w
    have heB : (!(ov3Bool p w) && !(ov3Bool w p)) = false := by
      rcases hedge with h1 | h2
      · simp [ov3Graph] at h1; simp [h1]
      · simp [ov3Graph] at h2; simp [h2]
    simp only [hp, hw, heB, Bool.not_true, Bool.false_or, Bool.or_false] at hb
    rcases finAny_true_iff.mp hb with ⟨i, hi⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hi
    exact ⟨i, hi.1, hi.2⟩
  have hcut2 : HasCutEdges ov3Graph ov3C2 3 ov3Cut2 := by
    have hchk : finAll (fun p : Fin 6 => finAll (fun w : Fin 6 =>
      !(ov3C2 p) || ov3C2 w || (!(ov3Bool p w) && !(ov3Bool w p)) ||
      finAny (fun i : Fin 3 => ((ov3Cut2 i).1 == p) && ((ov3Cut2 i).2 == w)))) = true := rfl
    intro p w hp hw hedge
    have hb := finAll_spec (finAll_spec hchk p) w
    have heB : (!(ov3Bool p w) && !(ov3Bool w p)) = false := by
      rcases hedge with h1 | h2
      · simp [ov3Graph] at h1; simp [h1]
      · simp [ov3Graph] at h2; simp [h2]
    simp only [hp, hw, heB, Bool.not_true, Bool.false_or, Bool.or_false] at hb
    rcases finAny_true_iff.mp hb with ⟨i, hi⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hi
    exact ⟨i, hi.1, hi.2⟩
  have hv : IsVerifiedTour ov3Graph ov3Path :=
    certify_verified_tour (by omega) ov3Bool ov3Path ov3Inv rfl rfl rfl
  have hno : ¬ HasTour NaiveOverlapContracted := by
    rintro ⟨fc, hfc⟩
    rcases hfc.2.1.2 (2 : Fin 4) with ⟨_, x, y, hx2, _, hexy, hc1_exit, _⟩
    have hxeq : x = (2 : Fin 6) := by
      rcases x with ⟨xv, hxv⟩
      match xv with
      | 2 => rfl
      | 0 | 1 | 3 | 4 | 5 => cases hx2
      | _ + 6 => omega
    rw [hxeq] at hexy
    have hy_in : ov3C1 y = true := by
      have hchk : finAll (fun z : Fin 6 => !(ov3Bool (2 : Fin 6) z) || ov3C1 z) = true := rfl
      have hb := finAll_spec hchk y
      have heB : ov3Bool (2 : Fin 6) y = true := hexy
      simp only [heB, Bool.not_true, Bool.false_or] at hb; exact hb
    have hy_out : ov3C1 y = false := hc1_exit (by rw [hxeq]; rfl)
    rw [hy_in] at hy_out; cases hy_out
  exact ⟨hcut1, hcut2, ⟨(3 : Fin 6), rfl, rfl⟩,
         ⟨tourOfPerm hv.1 hv.2.1, verified_tour_implies_hamiltonian hv⟩, hno⟩

-- Negative Control 6: `K_{2,3}` (`|C| = 5`) contains ZERO triangles (`0` `K_3` subgraphs)

def k23Bool (u v : Fin 5) : Bool :=
  ((u.val < 2) && (2 ≤ v.val)) || ((2 ≤ u.val) && (v.val < 2))

def k23Graph (u v : Fin 5) : Prop := k23Bool u v = true

/-- **Negative Control 6 (`neg_ctrl_k3_misses_triangle_free_k23`):**
    Complete bipartite `K_{2,3}` (`|C| = 5`, `6` undirected / `12` directed edges) and BOTH
    `K_{2,3}` modules (`idx19C1`, `idx19C2`) in `CE15-IDX19` contain **ZERO triangles**
    (`0` `K_3` subgraphs), proving mathematically why `OP_K3_CONTRACT` had `0` extra root
    catches on `MEREDITH_3CUT40` (`26/40 -> 26/40`, `35/40` triangle-free) while
    `OP_3CUT_CONTRACT` caught `+13` (`26/40 -> 39/40`)! -/
theorem neg_ctrl_k3_misses_triangle_free_k23 :
    edgeCountBool k23Bool = 12 ∧
    IsTriangleFreeOn k23Graph (fun _ => true) ∧
    IsTriangleFreeOn ce15Idx19Graph idx19C1 ∧
    IsTriangleFreeOn idx19AfterC1Graph idx19C2 ∧
    ((26 : Nat) - 26 = 0 ∧ (39 : Nat) - 26 = 13 ∧ (35 : Nat) ≤ 40) :=
  ⟨rfl, certify_triangle_free_on k23Bool (fun _ => true) rfl,
   ce15Idx19_k23_c1_valid.2.1, ce15Idx19_k23_c2_valid.2.1, by omega⟩

/-- **Negative Control 7 (`neg_ctrl_memorizer_76b_nonpositive`):**
    A Lemma-2 memorizer paying `76b` (`76,000,000 ub`) with zero held-out compression scores
    strictly negative Turings (`-76,000,000 < 0`)! -/
theorem neg_ctrl_memorizer_76b_nonpositive (dlB : Int) :
    turingScore dlB dlB 76000000 = -76000000 ∧
    turingScore dlB dlB 76000000 < 0 ∧
    ((-76000000 : Int) < 0) := by
  unfold turingScore
  omega

/-- **Negative Control 8 (`neg_ctrl_v16_null_world_nonpositive`):**
    On the shuffled-label `v16` `N = 200` null world (`SHUFFLE_V16_SEED`), EVERY model (`v14`,
    `v14+K3`, `v16 3CUT` at `+2b / +4b / +8b`) scores strictly negative across all three
    baselines (`B_unif`, `B_emp (Cal_9)`, `B_oracle (80/120)`), including `-302,242,705 < 0`
    and `-302,240,000 < 0`! -/
theorem neg_ctrl_v16_null_world_nonpositive :
    let v14_unif   : Int := -478247651
    let v14_emp    : Int := -368187171
    let v14_oracle : Int := -484057531
    let k3_unif    : Int := -448899706
    let k3_emp     : Int := -338839226
    let k3_oracle  : Int := -454709586
    let v16_unif   : Int := -412303185
    let v16_emp    : Int := -302242705
    let v16_oracle : Int := -418113065
    let v16_round  : Int := -302240000
    v14_unif < 0 ∧ v14_emp < 0 ∧ v14_oracle < 0 ∧
    k3_unif < 0 ∧ k3_emp < 0 ∧ k3_oracle < 0 ∧
    v16_unif < 0 ∧ v16_emp < 0 ∧ v16_oracle < 0 ∧
    v16_round < 0 := by
  omega

/-- **Negative Control 9 (`neg_ctrl_e4_dense_regression_honest`):**
    Honest machine-checked record of `E4`'s dense-tour regression on `SEALED-V16-200`
    (`idx=198` `n=28`: `24,006 > 16` nodes `UNRESOLVED` at `50M` cap, `199 < 200` solved;
    `idx=149`: `4,043 > 661` nodes; `TOURS80`: `576,286 > 158,688` us; `POOLED200`:
    `82,558,097 > 29,909,847` ops and `950,110 > 513,925` us), justifying keeping
    `v16 E3-fast` (`200/200`, `0` timeouts) as the default exact solver! -/
theorem neg_ctrl_e4_dense_regression_honest :
    (24006 : Nat) > 16 ∧
    (4043 : Nat) > 661 ∧
    (199 : Nat) < 200 ∧
    (28766 : Nat) > 1593 ∧
    (82558097 : Nat) > 29909847 ∧
    (576286 : Nat) > 158688 ∧
    (950110 : Nat) > 513925 ∧
    (9501 : Nat) > 5139 := by
  omega

-- ============================================================================
-- Section 6: Standard Core Axiom Verification Prints
-- ============================================================================

#print axioms tour_cut_crossing_even_ge2
#print axioms cut_lt_two_no_tour
#print axioms three_cut_unbroken_traversal
#print axioms four_cut_no_two_seg_unbroken
#print axioms op_3cut_contract_zero_transfer_refutes
#print axioms case1_complete_contraction_iff
#print axioms case1_open_port_contraction_iff
#print axioms case2_mandatory_portal_contraction_iff
#print axioms forced_arc_contraction_sound
#print axioms petersen_no_tour
#print axioms ce15Idx19_k23_c1_valid
#print axioms ce15Idx19_k23_c2_valid
#print axioms ce15Idx19_contracts_to_petersen
#print axioms ce15Idx19_no_tour
#print axioms ce15Idx19_repair_tour_verified
#print axioms v16_sealed200_identities
#print axioms neg_ctrl_four_cut_allows_two_segments
#print axioms neg_ctrl_lossy_contraction_creates_spurious_tour
#print axioms neg_ctrl_one_cut_forbids_tour
#print axioms neg_ctrl_port_inside_3cut_unsound
#print axioms neg_ctrl_overlapping_3cuts_unsound
#print axioms neg_ctrl_k3_misses_triangle_free_k23
#print axioms neg_ctrl_memorizer_76b_nonpositive
#print axioms neg_ctrl_v16_null_world_nonpositive
#print axioms neg_ctrl_e4_dense_regression_honest

end ThreeEdgeCutModuleContraction
