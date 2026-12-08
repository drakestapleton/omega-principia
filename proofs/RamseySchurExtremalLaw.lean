/-
  RamseySchurExtremalLaw.lean
  Standalone zero-Mathlib Lean 4 formalization of:
  1. Universal Erdos-Szekeres Binomial Ramsey Upper Bound (all s, t >= 1)
  2. Universal Handshaking Lemma & Parity-Sharpened Ramsey Theorem (R(3,4) <= 9)
  3. Universal Circulant Symmetry Reduction & Exact Ramsey Witness Certificates:
     R(3,3) = 6, R(3,4) = 9, R(3,5) > 13, R(3,6) > 17, R(4,4) > 17 (Paley(17)),
     R(4,5) > 24 (Z24 circulant), R(5,5) > 37 (Paley(37)), R(5,5) > 41 (Z41 circulant)
  4. Universal Schur Template-Lifting Theorem (S(k+1) >= 3*S(k)+1, S(k) >= (3^k - 1)/2)
     & Exact Schur Certificates: S(1) = 1, S(2) = 4, S(3) = 13, S(4) >= 44, S(5) >= 133
  5. Exact Van der Waerden Certificates: W(2,3) = 9, W(2,4) > 34, W(3,3) > 26, W(2,5) > 177
  6. 14 Broken-Model Negative Control Theorems (neg_ctrl_01 .. neg_ctrl_14)

  Standalone zero-Mathlib Lean 4 kernel formalization (standard core axioms only).
-/

namespace RamseySchurExtremal

-- ============================================================================
-- SECTION 0: BINARY-SPLITTING KERNEL RANGE CHECKER (O(log N) DEPTH)
-- ============================================================================

def allRangeAux (fuel lo hi : Nat) (p : Nat → Bool) : Bool :=
  match fuel with
  | 0 => if lo < hi then p lo else true
  | f + 1 =>
    if hi ≤ lo then true
    else if lo + 1 = hi then p lo
    else
      let mid := (lo + hi) / 2
      allRangeAux f lo mid p && allRangeAux f mid hi p

theorem allRangeAux_sound :
    ∀ (fuel lo hi : Nat) (p : Nat → Bool),
    hi - lo ≤ 2 ^ fuel →
    allRangeAux fuel lo hi p = true →
    ∀ x, lo ≤ x → x < hi → p x = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi p hle hok x hlo hhi
    simp only [Nat.pow_zero] at hle
    unfold allRangeAux at hok
    have hlt : lo < hi := by omega
    simp only [hlt, ↓reduceIte] at hok
    have hx : x = lo := by omega
    subst hx; exact hok
  | succ f ih =>
    intro lo hi p hle hok x hlo hhi
    unfold allRangeAux at hok
    have hnot : ¬ (hi ≤ lo) := by omega
    simp only [hnot, ↓reduceIte] at hok
    by_cases h1 : lo + 1 = hi
    · simp only [h1, ↓reduceIte] at hok
      have hx : x = lo := by omega
      subst hx; exact hok
    · simp only [h1, ↓reduceIte, Bool.and_eq_true] at hok
      let mid := (lo + hi) / 2
      have hpow : 2 ^ (f + 1) = 2 * 2 ^ f := by rw [Nat.pow_succ]; omega
      by_cases hx : x < mid
      · exact ih lo mid p (by omega) hok.1 x hlo hx
      · exact ih mid hi p (by omega) hok.2 x (by omega) hhi

-- ============================================================================
-- SECTION 1: UNIVERSAL BINOMIAL COEFFICIENTS & ERDOS-SZEKERES RAMSEY THEOREM
-- ============================================================================

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_zero_right (n : Nat) : binom n 0 = 1 := by
  cases n <;> rfl

theorem binom_zero_left (k : Nat) : binom 0 (k + 1) = 0 := rfl

theorem binom_pascal (n k : Nat) :
    binom (n + 1) (k + 1) = binom n k + binom n (k + 1) := rfl

theorem binom_diag (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [binom_pascal, ih]
    have hgt : ∀ m j, m < j → binom m j = 0 := by
      intro m
      induction m with
      | zero =>
        intro j hj
        cases j with
        | zero => omega
        | succ _ => rfl
      | succ m' ihm =>
        intro j hj
        cases j with
        | zero => omega
        | succ j' =>
          rw [binom_pascal, ihm j' (by omega), ihm (j' + 1) (by omega)]
    rw [hgt n (n + 1) (by omega)]

theorem binom_pos (n k : Nat) (hk : k ≤ n) : 0 < binom n k := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this
    decide
  | succ n ih =>
    cases k with
    | zero => rw [binom_zero_right]; omega
    | succ k' =>
      rw [binom_pascal]
      have h1 := ih k' (by omega)
      omega

theorem binom_values_small :
    binom 4 2 = 6 ∧ binom 5 2 = 10 ∧ binom 6 3 = 20 ∧ binom 7 3 = 35 ∧ binom 8 4 = 70 := by
  decide

-- Graph edge 2-coloring on Nat (true = red, false = blue)
def SymColoring (c : Nat → Nat → Bool) : Prop :=
  ∀ u v, c u v = c v u

def IsClique (c : Nat → Nat → Bool) (b : Bool) (A : List Nat) : Prop :=
  ∀ u ∈ A, ∀ v ∈ A, u ≠ v → c u v = b

def HasMonoClique (c : Nat → Nat → Bool) (V : List Nat) (s t : Nat) : Prop :=
  (∃ A : List Nat, A.Nodup ∧ (∀ x ∈ A, x ∈ V) ∧ A.length = s ∧ IsClique c true A) ∨
  (∃ B : List Nat, B.Nodup ∧ (∀ x ∈ B, x ∈ V) ∧ B.length = t ∧ IsClique c false B)

theorem filter_length_add_not {α : Type} (p : α → Bool) (L : List α) :
    (L.filter p).length + (L.filter (fun x => !(p x))).length = L.length := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    cases hx : p x <;> simp [List.filter, hx] <;> omega

theorem nodup_filter {α : Type} (p : α → Bool) {L : List α} (h : L.Nodup) :
    (L.filter p).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.nodup_cons] at h
    cases hx : p x
    · simp only [List.filter_cons, hx, Bool.false_eq_true, ↓reduceIte]
      exact ih h.2
    · simp only [List.filter_cons, hx, ↓reduceIte, List.nodup_cons]
      refine ⟨?_, ih h.2⟩
      intro hmem
      exact h.1 (List.mem_filter.mp hmem).1

theorem ramsey_base_one_left (c : Nat → Nat → Bool) (V : List Nat) (t : Nat)
    (hlen : 1 ≤ V.length) : HasMonoClique c V 1 t := by
  cases V with
  | nil => simp at hlen
  | cons v vs =>
    left
    refine ⟨[v], by simp, ?_, rfl, ?_⟩
    · intro x hx
      simp at hx
      subst hx
      simp
    · intro u hu w hw hne
      simp at hu hw
      omega

theorem ramsey_base_one_right (c : Nat → Nat → Bool) (V : List Nat) (s : Nat)
    (hlen : 1 ≤ V.length) : HasMonoClique c V s 1 := by
  cases V with
  | nil => simp at hlen
  | cons v vs =>
    right
    refine ⟨[v], by simp, ?_, rfl, ?_⟩
    · intro x hx
      simp at hx
      subst hx
      simp
    · intro u hu w hw hne
      simp at hu hw
      omega

theorem ramsey_recurrence (c : Nat → Nat → Bool) (hsym : SymColoring c)
    (s t r b : Nat) (hr : 1 ≤ r) (_hb : 1 ≤ b)
    (ihR : ∀ U : List Nat, U.Nodup → r ≤ U.length → HasMonoClique c U s (t + 1))
    (ihB : ∀ U : List Nat, U.Nodup → b ≤ U.length → HasMonoClique c U (s + 1) t)
    (V : List Nat) (hnd : V.Nodup) (hlen : r + b ≤ V.length) :
    HasMonoClique c V (s + 1) (t + 1) := by
  cases V with
  | nil => simp at hlen; omega
  | cons v vs =>
    rw [List.nodup_cons] at hnd
    have hv_not : v ∉ vs := hnd.1
    have hnd_vs : vs.Nodup := hnd.2
    simp only [List.length_cons] at hlen
    let R := vs.filter (fun u => c v u)
    let B := vs.filter (fun u => !(c v u))
    have hsum : R.length + B.length = vs.length := filter_length_add_not (fun u => c v u) vs
    by_cases hRlen : r ≤ R.length
    · have hres := ihR R (nodup_filter _ hnd_vs) hRlen
      rcases hres with ⟨A, hAnd, hAsub, hAlen, hAclq⟩ | ⟨C, hCnd, hCsub, hClen, hCclq⟩
      · left
        refine ⟨v :: A, ?_, ?_, ?_, ?_⟩
        · rw [List.nodup_cons]
          refine ⟨?_, hAnd⟩
          intro hvA
          exact hv_not (List.mem_filter.mp (hAsub v hvA)).1
        · intro x hx
          simp at hx
          rcases hx with rfl | hxA
          · simp
          · exact List.mem_cons_of_mem v (List.mem_filter.mp (hAsub x hxA)).1
        · simp [hAlen]
        · intro u hu w hw hne
          simp at hu hw
          rcases hu with hu_eq | huA <;> rcases hw with hw_eq | hwA
          · exact False.elim (hne (hu_eq.trans hw_eq.symm))
          · rw [hu_eq]
            exact (List.mem_filter.mp (hAsub w hwA)).2
          · rw [hw_eq, hsym u v]
            exact (List.mem_filter.mp (hAsub u huA)).2
          · exact hAclq u huA w hwA hne
      · right
        refine ⟨C, hCnd, ?_, hClen, hCclq⟩
        intro x hx
        exact List.mem_cons_of_mem v (List.mem_filter.mp (hCsub x hx)).1
    · have hBlen : b ≤ B.length := by omega
      have hres := ihB B (nodup_filter _ hnd_vs) hBlen
      rcases hres with ⟨A, hAnd, hAsub, hAlen, hAclq⟩ | ⟨C, hCnd, hCsub, hClen, hCclq⟩
      · left
        refine ⟨A, hAnd, ?_, hAlen, hAclq⟩
        intro x hx
        exact List.mem_cons_of_mem v (List.mem_filter.mp (hAsub x hx)).1
      · right
        refine ⟨v :: C, ?_, ?_, ?_, ?_⟩
        · rw [List.nodup_cons]
          refine ⟨?_, hCnd⟩
          intro hvC
          exact hv_not (List.mem_filter.mp (hCsub v hvC)).1
        · intro x hx
          simp at hx
          rcases hx with rfl | hxC
          · simp
          · exact List.mem_cons_of_mem v (List.mem_filter.mp (hCsub x hxC)).1
        · simp [hClen]
        · intro u hu w hw hne
          simp at hu hw
          rcases hu with hu_eq | huC <;> rcases hw with hw_eq | hwC
          · exact False.elim (hne (hu_eq.trans hw_eq.symm))
          · rw [hu_eq]
            have hb2 := (List.mem_filter.mp (hCsub w hwC)).2
            cases hcv : c v w <;> simp [hcv] at hb2 ⊢
          · rw [hw_eq, hsym u v]
            have hb2 := (List.mem_filter.mp (hCsub u huC)).2
            cases hcv : c v u <;> simp [hcv] at hb2 ⊢
          · exact hCclq u huC w hwC hne

theorem erdos_szekeres_universal :
    ∀ (k s t : Nat), s + t = k → 1 ≤ s → 1 ≤ t →
    ∀ (c : Nat → Nat → Bool), SymColoring c →
    ∀ (V : List Nat), V.Nodup → binom (s + t - 2) (s - 1) ≤ V.length →
    HasMonoClique c V s t := by
  intro k
  induction k with
  | zero =>
    intro s t hst hs _
    omega
  | succ k ih =>
    intro s t hst hs ht c hsym V hnd hlen
    cases s with
    | zero => omega
    | succ s' =>
      cases s' with
      | zero =>
        apply ramsey_base_one_left c V t
        have h1 : binom (1 + t - 2) (1 - 1) = 1 := binom_zero_right (1 + t - 2)
        rw [h1] at hlen
        exact hlen
      | succ s'' =>
        cases t with
        | zero => omega
        | succ t' =>
          cases t' with
          | zero =>
            apply ramsey_base_one_right c V (s'' + 2)
            have harg : s'' + 2 + 1 - 2 = s'' + 1 := by omega
            have h1 : binom (s'' + 2 + 1 - 2) (s'' + 2 - 1) = 1 := by
              rw [harg]
              exact binom_diag (s'' + 1)
            rw [h1] at hlen
            exact hlen
          | succ t'' =>
            have hidx : s'' + 2 + (t'' + 2) - 2 = (s'' + t'' + 1) + 1 := by omega
            have hpas : binom (s'' + 2 + (t'' + 2) - 2) (s'' + 1) =
                binom (s'' + t'' + 1) s'' + binom (s'' + t'' + 1) (s'' + 1) := by
              rw [hidx]
              exact binom_pascal (s'' + t'' + 1) s''
            have hr_pos : 1 ≤ binom (s'' + t'' + 1) s'' :=
              binom_pos (s'' + t'' + 1) s'' (by omega)
            have hb_pos : 1 ≤ binom (s'' + t'' + 1) (s'' + 1) :=
              binom_pos (s'' + t'' + 1) (s'' + 1) (by omega)
            apply ramsey_recurrence c hsym (s'' + 1) (t'' + 1)
              (binom (s'' + t'' + 1) s'') (binom (s'' + t'' + 1) (s'' + 1))
              hr_pos hb_pos
            · intro U hUnd hUlen
              have harg : (s'' + 1) + (t'' + 2) - 2 = s'' + t'' + 1 := by omega
              apply ih (s'' + 1) (t'' + 2) (by omega) (by omega) (by omega) c hsym U hUnd
              rw [harg]; exact hUlen
            · intro U hUnd hUlen
              have harg : (s'' + 2) + (t'' + 1) - 2 = s'' + t'' + 1 := by omega
              apply ih (s'' + 2) (t'' + 1) (by omega) (by omega) (by omega) c hsym U hUnd
              rw [harg]; exact hUlen
            · exact hnd
            · rw [← hpas]; exact hlen

theorem erdos_szekeres_range (s t N : Nat) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hN : binom (s + t - 2) (s - 1) ≤ N) (c : Nat → Nat → Bool) (hsym : SymColoring c) :
    HasMonoClique c (List.range N) s t := by
  apply erdos_szekeres_universal (s + t) s t rfl hs ht c hsym (List.range N)
  · exact List.nodup_range
  · simp [hN]

theorem ramsey_R33_le_6 (c : Nat → Nat → Bool) (hsym : SymColoring c) :
    HasMonoClique c (List.range 6) 3 3 :=
  erdos_szekeres_range 3 3 6 (by omega) (by omega) (by decide) c hsym

theorem ramsey_R34_le_10 (c : Nat → Nat → Bool) (hsym : SymColoring c) :
    HasMonoClique c (List.range 10) 3 4 :=
  erdos_szekeres_range 3 4 10 (by omega) (by omega) (by decide) c hsym

-- ============================================================================
-- SECTION 2: UNIVERSAL HANDSHAKING LEMMA & PARITY-SHARPENED RAMSEY (R(3,4) <= 9)
-- ============================================================================

theorem binom_one_right (n : Nat) : binom n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [binom_pascal, binom_zero_right, ih]
    omega

theorem ramsey_R2t_exact (t : Nat) (ht : 1 ≤ t) (c : Nat → Nat → Bool) (hsym : SymColoring c)
    (V : List Nat) (hnd : V.Nodup) (hlen : t ≤ V.length) :
    HasMonoClique c V 2 t := by
  have hbin : binom (2 + t - 2) (2 - 1) = t := by
    have h1 : 2 + t - 2 = t := by omega
    rw [h1]
    exact binom_one_right t
  apply erdos_szekeres_universal (2 + t) 2 t rfl (by omega) ht c hsym V hnd
  rw [hbin]
  exact hlen

def redDeg (c : Nat → Nat → Bool) (V : List Nat) (u : Nat) : Nat :=
  (V.filter (fun v => decide (u ≠ v) && c u v)).length

def totalRedDeg (c : Nat → Nat → Bool) (V : List Nat) : Nat :=
  (V.map (redDeg c V)).sum

theorem redDeg_cons_not_mem (c : Nat → Nat → Bool) (v u : Nat) (vs : List Nat)
    (hne : u ≠ v) :
    redDeg c (v :: vs) u = (if c u v then 1 else 0) + redDeg c vs u := by
  unfold redDeg
  cases hcv : c u v <;> simp [List.filter, hne, hcv] <;> omega

theorem sum_map_add {α : Type} (f g : α → Nat) (L : List α) :
    (L.map (fun x => f x + g x)).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

theorem sum_ite_one_eq_filter_len {α : Type} (p : α → Bool) (L : List α) :
    (L.map (fun x => if p x then 1 else 0)).sum = (L.filter p).length := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    cases hx : p x <;> simp [List.filter, hx, ih] <;> omega

theorem sum_degrees_even (c : Nat → Nat → Bool) (hsym : SymColoring c) :
    ∀ (V : List Nat), V.Nodup → totalRedDeg c V % 2 = 0 := by
  intro V
  induction V with
  | nil => intro _; rfl
  | cons v vs ih =>
    intro hnd
    rw [List.nodup_cons] at hnd
    have hv_not : v ∉ vs := hnd.1
    have hnd_vs : vs.Nodup := hnd.2
    have hih := ih hnd_vs
    unfold totalRedDeg
    rw [List.map_cons, List.sum_cons]
    have hdeg_v : redDeg c (v :: vs) v = (vs.filter (fun u => c v u)).length := by
      unfold redDeg
      simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_and]
      congr 1
      apply List.filter_congr
      intro u hu
      have hne : v ≠ u := fun heq => hv_not (heq ▸ hu)
      simp [hne]
    have hmap_vs :
        (vs.map (redDeg c (v :: vs))).sum =
        (vs.filter (fun u => c v u)).length + totalRedDeg c vs := by
      have hpoint : vs.map (redDeg c (v :: vs)) =
          vs.map (fun u => (if c v u then 1 else 0) + redDeg c vs u) := by
        apply List.map_congr_left
        intro u hu
        have hne : u ≠ v := fun heq => hv_not (heq ▸ hu)
        rw [redDeg_cons_not_mem c v u vs hne, hsym u v]
      rw [hpoint, sum_map_add, sum_ite_one_eq_filter_len]
      rfl
    rw [hdeg_v, hmap_vs]
    omega

theorem sum_odd_terms_parity (f : Nat → Nat) (V : List Nat)
    (hodd : ∀ u ∈ V, f u % 2 = 1) :
    (V.map f).sum % 2 = V.length % 2 := by
  induction V with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hv := hodd v (by simp)
    have hvs := ih (fun u hu => hodd u (List.mem_cons_of_mem v hu))
    omega

theorem odd_regular_odd_order_impossible (c : Nat → Nat → Bool) (hsym : SymColoring c)
    (V : List Nat) (hnd : V.Nodup) (hVodd : V.length % 2 = 1)
    (hdeg_odd : ∀ u ∈ V, redDeg c V u % 2 = 1) : False := by
  have hev := sum_degrees_even c hsym V hnd
  have hod := sum_odd_terms_parity (redDeg c V) V hdeg_odd
  unfold totalRedDeg at hev
  omega

theorem filter_eq_len_one {V : List Nat} (hnd : V.Nodup) {v : Nat} (hv : v ∈ V) :
    (V.filter (fun u => !(decide (u ≠ v)))).length = 1 := by
  induction V with
  | nil => cases hv
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp at hv
    rcases hv with hxv | hvxs
    · subst hxv
      have hfl : (v :: xs).filter (fun u => !(decide (u ≠ v))) =
          v :: xs.filter (fun u => !(decide (u ≠ v))) := by
        simp [List.filter]
      rw [hfl]
      have h0 : xs.filter (fun u => !(decide (u ≠ v))) = [] := by
        have hnot : v ∉ xs := hnd.1
        clear ih hnd hfl
        induction xs with
        | nil => rfl
        | cons y ys ihy =>
          have hne : y ≠ v := fun heq => hnot (by simp [heq])
          have hyfl : (y :: ys).filter (fun u => !(decide (u ≠ v))) =
              ys.filter (fun u => !(decide (u ≠ v))) := by
            simp [List.filter, hne]
          rw [hyfl]
          exact ihy (fun hm => hnot (List.mem_cons_of_mem y hm))
      rw [h0]
      rfl
    · have hne : x ≠ v := fun heq => hnd.1 (heq ▸ hvxs)
      have hfl : (x :: xs).filter (fun u => !(decide (u ≠ v))) =
          xs.filter (fun u => !(decide (u ≠ v))) := by
        simp [List.filter, hne]
      rw [hfl]
      exact ih hnd.2 hvxs

theorem ramsey_even_strict (c : Nat → Nat → Bool) (hsym : SymColoring c)
    (s t r b : Nat) (hr : 2 ≤ r) (hb : 2 ≤ b) (hrev : r % 2 = 0) (hbev : b % 2 = 0)
    (ihR : ∀ U : List Nat, U.Nodup → r ≤ U.length → HasMonoClique c U s (t + 1))
    (ihB : ∀ U : List Nat, U.Nodup → b ≤ U.length → HasMonoClique c U (s + 1) t)
    (V : List Nat) (hnd : V.Nodup) (hlen : V.length = r + b - 1) :
    HasMonoClique c V (s + 1) (t + 1) := by
  by_cases hall : ∀ u ∈ V, redDeg c V u = r - 1
  · exfalso
    apply odd_regular_odd_order_impossible c hsym V hnd (by omega)
    intro u hu
    rw [hall u hu]
    omega
  · have hex : ∃ u ∈ V, redDeg c V u ≠ r - 1 := by
      have hdec : ∀ L : List Nat, (∀ u ∈ L, redDeg c V u = r - 1) ∨
          (∃ u ∈ L, redDeg c V u ≠ r - 1) := by
        intro L
        induction L with
        | nil => left; intro _ h; cases h
        | cons x xs ihL =>
          by_cases hx : redDeg c V x = r - 1
          · rcases ihL with h1 | ⟨y, hy, hne⟩
            · left
              intro u hu
              simp at hu
              rcases hu with rfl | hu'
              · exact hx
              · exact h1 u hu'
            · right; exact ⟨y, List.mem_cons_of_mem x hy, hne⟩
          · right; exact ⟨x, by simp, hx⟩
      rcases hdec V with h1 | h2
      · exact False.elim (hall h1)
      · exact h2
    rcases hex with ⟨v, hvV, hdeg_ne⟩
    let rest := V.filter (fun u => decide (u ≠ v))
    have hv_not_rest : v ∉ rest := by
      intro hm
      have := (List.mem_filter.mp hm).2
      simp at this
    have hnd_rest : rest.Nodup := nodup_filter _ hnd
    have hrest_len : rest.length + 1 = V.length := by
      have hpart := filter_length_add_not (fun u => decide (u ≠ v)) V
      have hsingleton := filter_eq_len_one hnd hvV
      change rest.length + (V.filter (fun u => !(decide (u ≠ v)))).length = V.length at hpart
      omega
    let R := rest.filter (fun u => c v u)
    let B := rest.filter (fun u => !(c v u))
    have hR_eq_deg : R.length = redDeg c V v := by
      unfold redDeg
      have hfl : R = V.filter (fun u => decide (v ≠ u) && c v u) := by
        change (V.filter (fun u => decide (u ≠ v))).filter (fun u => c v u) = _
        rw [List.filter_filter]
        apply List.filter_congr
        intro u _
        by_cases h : u = v
        · subst h; simp
        · have h' : v ≠ u := fun heq => h heq.symm
          simp [h, h']
      rw [hfl]
    have hsum : R.length + B.length = rest.length := filter_length_add_not (fun u => c v u) rest
    have hRne : R.length ≠ r - 1 := by rw [hR_eq_deg]; exact hdeg_ne
    have hcases : r ≤ R.length ∨ b ≤ B.length := by omega
    rcases hcases with hRlen | hBlen
    · have hres := ihR R (nodup_filter _ hnd_rest) hRlen
      rcases hres with ⟨A, hAnd, hAsub, hAlen, hAclq⟩ | ⟨C, hCnd, hCsub, hClen, hCclq⟩
      · left
        refine ⟨v :: A, ?_, ?_, ?_, ?_⟩
        · rw [List.nodup_cons]
          refine ⟨?_, hAnd⟩
          intro hvA
          exact hv_not_rest (List.mem_filter.mp (hAsub v hvA)).1
        · intro x hx
          simp at hx
          rcases hx with rfl | hxA
          · exact hvV
          · exact (List.mem_filter.mp (List.mem_filter.mp (hAsub x hxA)).1).1
        · simp [hAlen]
        · intro u hu w hw hne
          simp at hu hw
          rcases hu with hu_eq | huA <;> rcases hw with hw_eq | hwA
          · exact False.elim (hne (hu_eq.trans hw_eq.symm))
          · rw [hu_eq]
            exact (List.mem_filter.mp (hAsub w hwA)).2
          · rw [hw_eq, hsym u v]
            exact (List.mem_filter.mp (hAsub u huA)).2
          · exact hAclq u huA w hwA hne
      · right
        refine ⟨C, hCnd, ?_, hClen, hCclq⟩
        intro x hx
        exact (List.mem_filter.mp (List.mem_filter.mp (hCsub x hx)).1).1
    · have hres := ihB B (nodup_filter _ hnd_rest) hBlen
      rcases hres with ⟨A, hAnd, hAsub, hAlen, hAclq⟩ | ⟨C, hCnd, hCsub, hClen, hCclq⟩
      · left
        refine ⟨A, hAnd, ?_, hAlen, hAclq⟩
        intro x hx
        exact (List.mem_filter.mp (List.mem_filter.mp (hAsub x hx)).1).1
      · right
        refine ⟨v :: C, ?_, ?_, ?_, ?_⟩
        · rw [List.nodup_cons]
          refine ⟨?_, hCnd⟩
          intro hvC
          exact hv_not_rest (List.mem_filter.mp (hCsub v hvC)).1
        · intro x hx
          simp at hx
          rcases hx with rfl | hxC
          · exact hvV
          · exact (List.mem_filter.mp (List.mem_filter.mp (hCsub x hxC)).1).1
        · simp [hClen]
        · intro u hu w hw hne
          simp at hu hw
          rcases hu with hu_eq | huC <;> rcases hw with hw_eq | hwC
          · exact False.elim (hne (hu_eq.trans hw_eq.symm))
          · rw [hu_eq]
            have hb2 := (List.mem_filter.mp (hCsub w hwC)).2
            cases hcv : c v w <;> simp [hcv] at hb2 ⊢
          · rw [hw_eq, hsym u v]
            have hb2 := (List.mem_filter.mp (hCsub u huC)).2
            cases hcv : c v u <;> simp [hcv] at hb2 ⊢
          · exact hCclq u huC w hwC hne

theorem ramsey_R34_le_9 (c : Nat → Nat → Bool) (hsym : SymColoring c) :
    HasMonoClique c (List.range 9) 3 4 := by
  apply ramsey_even_strict c hsym 2 3 4 6 (by omega) (by omega) rfl rfl
  · intro U hUnd hUlen
    exact ramsey_R2t_exact 4 (by omega) c hsym U hUnd hUlen
  · intro U hUnd hUlen
    exact erdos_szekeres_universal 6 3 3 rfl (by omega) (by omega) c hsym U hUnd
      (by simpa [show binom 4 2 = 6 from by decide] using hUlen)
  · exact List.nodup_range
  · simp

-- ============================================================================
-- SECTION 3: SOUND CLIQUE VERIFIER & CIRCULANT SYMMETRY REDUCTION
-- ============================================================================

def hasCliqueScan (adj : Nat → Nat → Bool) (b : Bool) (rec_k : List Nat → Bool) : List Nat → Bool
  | [] => false
  | v :: vs => rec_k (vs.filter (fun u => adj v u == b)) || hasCliqueScan adj b rec_k vs

def hasCliqueFrom (adj : Nat → Nat → Bool) (b : Bool) : Nat → List Nat → Bool
  | 0, _ => true
  | k + 1, L => hasCliqueScan adj b (hasCliqueFrom adj b k) L

theorem hasCliqueFrom_sublist (adj : Nat → Nat → Bool) (b : Bool) :
    ∀ (k : Nat) (L A : List Nat),
    A.Sublist L → A.length = k → IsClique adj b A → A.Nodup →
    hasCliqueFrom adj b k L = true := by
  intro k
  induction k with
  | zero =>
    intro L A _ _ _ _
    rfl
  | succ k ih =>
    intro L
    induction L with
    | nil =>
      intro A hsub hlen _ _
      cases hsub
      simp at hlen
    | cons v vs ihL =>
      intro A hsub hlen hclq hnd
      cases hsub with
      | cons _ hsub' =>
        simp only [hasCliqueFrom, hasCliqueScan, Bool.or_eq_true]
        right
        exact ihL A hsub' hlen hclq hnd
      | cons_cons _ hsub' =>
        simp only [hasCliqueFrom, hasCliqueScan, Bool.or_eq_true]
        left
        rename_i A'
        rw [List.nodup_cons] at hnd
        have hlen' : A'.length = k := by simp at hlen; omega
        have hsub_filt : A'.Sublist (vs.filter (fun u => adj v u == b)) := by
          have hall : ∀ u ∈ A', (adj v u == b) = true := by
            intro u hu
            have hne : v ≠ u := fun heq => hnd.1 (heq ▸ hu)
            have := hclq v (by simp) u (List.mem_cons_of_mem v hu) hne
            simp [this]
          clear ih ihL hlen hlen' hclq hnd
          induction hsub' with
          | slnil => exact List.Sublist.slnil
          | cons y _ ihs =>
            cases hpy : (adj v y == b)
            · simp [List.filter, hpy]
              exact ihs hall
            · simp [List.filter, hpy]
              exact List.Sublist.cons y (ihs hall)
          | cons_cons y _ ihs =>
            have hpy : (adj v y == b) = true := hall y (by simp)
            simp [List.filter, hpy]
            exact ihs (fun u hu => hall u (List.mem_cons_of_mem y hu))
        have hclq' : IsClique adj b A' :=
          fun u hu w hw hne => hclq u (List.mem_cons_of_mem v hu) w (List.mem_cons_of_mem v hw) hne
        exact ih (vs.filter (fun u => adj v u == b)) A' hsub_filt hlen' hclq' hnd.2

theorem sublist_of_nodup_subset (L : List Nat) :
    ∀ (A : List Nat), A.Nodup → (∀ x ∈ A, x ∈ L) →
    ∃ B : List Nat, B.Sublist L ∧ B.Nodup ∧ B.length = A.length ∧ (∀ x, x ∈ B ↔ x ∈ A) := by
  induction L with
  | nil =>
    intro A _ hsub
    cases A with
    | nil => exact ⟨[], List.Sublist.slnil, List.nodup_nil, rfl, fun _ => Iff.rfl⟩
    | cons a _ => exact False.elim (List.not_mem_nil (hsub a (by simp)))
  | cons v vs ih =>
    intro A hnd hsub
    by_cases hv : v ∈ A
    · let A' := A.filter (fun x => decide (x ≠ v))
      have hnd' : A'.Nodup := nodup_filter _ hnd
      have hsub' : ∀ x ∈ A', x ∈ vs := by
        intro x hx
        have hm := List.mem_filter.mp hx
        have hxv := hsub x hm.1
        simp at hxv
        rcases hxv with rfl | hmem
        · simp at hm
        · exact hmem
      have hlen' : A'.length + 1 = A.length := by
        have hp := filter_length_add_not (fun x => decide (x ≠ v)) A
        have hs1 := filter_eq_len_one hnd hv
        change A'.length + (A.filter (fun x => !(decide (x ≠ v)))).length = A.length at hp
        omega
      rcases ih A' hnd' hsub' with ⟨B', hBsub, hBnd, hBlen, hBiff⟩
      refine ⟨v :: B', List.Sublist.cons_cons v hBsub, ?_, ?_, ?_⟩
      · rw [List.nodup_cons]
        refine ⟨?_, hBnd⟩
        intro hvB
        have hvA' := (hBiff v).mp hvB
        have := (List.mem_filter.mp hvA').2
        simp at this
      · simp; omega
      · intro x
        simp only [List.mem_cons, hBiff, A', List.mem_filter]
        constructor
        · rintro (rfl | ⟨hxA, _⟩)
          · exact hv
          · exact hxA
        · intro hxA
          by_cases hxv : x = v
          · left; exact hxv
          · right; exact ⟨hxA, by simp [hxv]⟩
    · have hsub' : ∀ x ∈ A, x ∈ vs := by
        intro x hx
        have hxv := hsub x hx
        simp at hxv
        rcases hxv with rfl | hmem
        · exact False.elim (hv hx)
        · exact hmem
      rcases ih A hnd hsub' with ⟨B, hBsub, hBnd, hBlen, hBiff⟩
      exact ⟨B, List.Sublist.cons v hBsub, hBnd, hBlen, hBiff⟩

theorem hasCliqueFrom_false_sound (adj : Nat → Nat → Bool) (b : Bool) (k : Nat) (L : List Nat)
    (hcheck : hasCliqueFrom adj b k L = false) :
    ¬ ∃ A : List Nat, A.Nodup ∧ (∀ x ∈ A, x ∈ L) ∧ A.length = k ∧ IsClique adj b A := by
  rintro ⟨A, hnd, hsub, hlen, hclq⟩
  rcases sublist_of_nodup_subset L A hnd hsub with ⟨B, hBsub, hBnd, hBlen, hBiff⟩
  have hBclq : IsClique adj b B :=
    fun u hu w hw hne => hclq u ((hBiff u).mp hu) w ((hBiff w).mp hw) hne
  have htrue := hasCliqueFrom_sublist adj b k L B hBsub (hBlen.trans hlen) hBclq hBnd
  rw [hcheck] at htrue
  cases htrue

-- Universal Circulant Symmetry Reduction
def bitMem (mask x : Nat) : Bool := ((mask >>> x) &&& 1) == 1

def CirculantAdj (n : Nat) (d : Nat → Bool) (u v : Nat) : Bool :=
  d ((u + n - v % n) % n)

theorem circulant_shift_invariant (n : Nat) (d : Nat → Bool) (a u v : Nat)
    (hu : u < n) (hv : v < n) :
    CirculantAdj n d ((u + n - a % n) % n) ((v + n - a % n) % n) = CirculantAdj n d u v := by
  unfold CirculantAdj
  congr 1
  have hn : 0 < n := by omega
  have ha : a % n < n := Nat.mod_lt a hn
  have h1 : (u + n - a % n) % n = if a % n ≤ u then u - a % n else u + n - a % n := by
    split
    · have : u + n - a % n = (u - a % n) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  have h2 : (v + n - a % n) % n = if a % n ≤ v then v - a % n else v + n - a % n := by
    split
    · have : v + n - a % n = (v - a % n) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  have hv_mod : v % n = v := Nat.mod_eq_of_lt hv
  rw [Nat.mod_mod, hv_mod, h1, h2]
  split <;> split
  · have : u - a % n + n - (v - a % n) = u + n - v := by omega
    rw [this]
  · have : u - a % n + n - (v + n - a % n) = u - v := by omega
    rw [this]
    have : u + n - v = (u - v) + n := by omega
    rw [this, Nat.add_mod_right]
  · have : u + n - a % n + n - (v - a % n) = (u + n - v) + n := by omega
    rw [this, Nat.add_mod_right]
  · have : u + n - a % n + n - (v + n - a % n) = u + n - v := by omega
    rw [this]

theorem circulant_no_clique_via_zero (n k : Nat) (hn : 0 < n) (d : Nat → Bool) (b : Bool)
    (hcheck : hasCliqueFrom (CirculantAdj n d) b k
      ((List.range n).filter (fun u => decide (u ≠ 0) && (CirculantAdj n d 0 u == b))) = false) :
    ¬ ∃ A : List Nat, A.Nodup ∧ (∀ x ∈ A, x ∈ List.range n) ∧ A.length = k + 1 ∧
      IsClique (CirculantAdj n d) b A := by
  rintro ⟨A, hnd, hsub, hlen, hclq⟩
  cases A with
  | nil => simp at hlen
  | cons a rest =>
    rw [List.nodup_cons] at hnd
    have ha_lt : a < n := List.mem_range.mp (hsub a (by simp))
    let shift : Nat → Nat := fun x => (x + n - a % n) % n
    let S := rest.map shift
    have hshift_inj : ∀ x y, x < n → y < n → shift x = shift y → x = y := by
      intro x y hx hy heq
      dsimp only [shift] at heq
      have ha' : a % n = a := Nat.mod_eq_of_lt ha_lt
      rw [ha'] at heq
      have h1 : (x + n - a) % n = if a ≤ x then x - a else x + n - a := by
        split
        · have : x + n - a = (x - a) + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · exact Nat.mod_eq_of_lt (by omega)
      have h2 : (y + n - a) % n = if a ≤ y then y - a else y + n - a := by
        split
        · have : y + n - a = (y - a) + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · exact Nat.mod_eq_of_lt (by omega)
      rw [h1, h2] at heq
      split at heq <;> split at heq <;> omega
    have hshift_a : shift a = 0 := by
      dsimp only [shift]
      rw [Nat.mod_eq_of_lt ha_lt]
      have : a + n - a = n := by omega
      rw [this, Nat.mod_self]
    have hSnd : (rest.map shift).Nodup := by
      have hsub_r : ∀ x ∈ rest, x < n := fun x hx =>
        List.mem_range.mp (hsub x (List.mem_cons_of_mem a hx))
      have hnd_r := hnd.2
      clear hcheck hlen hclq S hnd hsub
      induction rest with
      | nil => exact List.nodup_nil
      | cons y ys ihy =>
        rw [List.nodup_cons] at hnd_r
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, ihy (fun x hx => hsub_r x (List.mem_cons_of_mem y hx)) hnd_r.2⟩
        intro hm
        rcases List.mem_map.mp hm with ⟨z, hz, heq⟩
        have hzy := hshift_inj z y (hsub_r z (List.mem_cons_of_mem y hz))
          (hsub_r y (by simp)) heq
        exact hnd_r.1 (hzy ▸ hz)
    have hSsub : ∀ u ∈ S, u ∈ (List.range n).filter
        (fun u => decide (u ≠ 0) && (CirculantAdj n d 0 u == b)) := by
      intro u hu
      rcases List.mem_map.mp hu with ⟨x, hx, rfl⟩
      have hx_lt : x < n := List.mem_range.mp (hsub x (List.mem_cons_of_mem a hx))
      have hne_xa : x ≠ a := fun heq => hnd.1 (heq ▸ hx)
      have hne0 : shift x ≠ 0 := by
        intro h0
        have := hshift_inj x a hx_lt ha_lt (h0.trans hshift_a.symm)
        exact hne_xa this
      have hadj : CirculantAdj n d 0 (shift x) = b := by
        rw [← hshift_a, circulant_shift_invariant n d a a x ha_lt hx_lt]
        exact hclq a (by simp) x (List.mem_cons_of_mem a hx) (fun heq => hne_xa heq.symm)
      rw [List.mem_filter]
      refine ⟨List.mem_range.mpr (Nat.mod_lt _ hn), ?_⟩
      simp [hne0, hadj]
    have hSclq : IsClique (CirculantAdj n d) b S := by
      intro u hu w hw hne
      rcases List.mem_map.mp hu with ⟨x, hx, rfl⟩
      rcases List.mem_map.mp hw with ⟨y, hy, rfl⟩
      have hx_lt : x < n := List.mem_range.mp (hsub x (List.mem_cons_of_mem a hx))
      have hy_lt : y < n := List.mem_range.mp (hsub y (List.mem_cons_of_mem a hy))
      have hxy : x ≠ y := fun heq => hne (by rw [heq])
      rw [circulant_shift_invariant n d a x y hx_lt hy_lt]
      exact hclq x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy
    have hSlen : S.length = k := by simp [S]; simp at hlen; omega
    exact hasCliqueFrom_false_sound (CirculantAdj n d) b k _ hcheck ⟨S, hSnd, hSsub, hSlen, hSclq⟩

-- ============================================================================
-- SECTION 4: CERTIFIED RAMSEY LOWER-BOUND WITNESSES & EXACT EQUALITIES
-- ============================================================================

-- R(3,3) > 5 via C_5 (diffs {1, 4} -> mask 18)
def dC5 : Nat → Bool := bitMem 18
def gC5 := CirculantAdj 5 dC5

theorem gC5_sym : SymColoring gC5 := by
  intro u v
  unfold gC5 CirculantAdj dC5 bitMem
  have h1 : (u + 5 - v % 5) % 5 = (u % 5 + 5 - v % 5) % 5 := by omega
  have h2 : (v + 5 - u % 5) % 5 = (v % 5 + 5 - u % 5) % 5 := by omega
  rw [h1, h2]
  have hu : u % 5 < 5 := Nat.mod_lt u (by omega)
  have hv : v % 5 < 5 := Nat.mod_lt v (by omega)
  have hsym5 : ∀ a b : Fin 5,
      (((18 >>> ((a.val + 5 - b.val) % 5)) &&& 1) == 1) =
      (((18 >>> ((b.val + 5 - a.val) % 5)) &&& 1) == 1) := by decide
  exact hsym5 ⟨u % 5, hu⟩ ⟨v % 5, hv⟩

theorem ramsey_R33_gt_5 : ¬ HasMonoClique gC5 (List.range 5) 3 3 := by
  rintro (hR | hB)
  · exact circulant_no_clique_via_zero 5 2 (by omega) dC5 true (by decide) hR
  · exact circulant_no_clique_via_zero 5 2 (by omega) dC5 false (by decide) hB

theorem ramsey_R33_exact_6 :
    (¬ HasMonoClique gC5 (List.range 5) 3 3) ∧
    (∀ c, SymColoring c → HasMonoClique c (List.range 6) 3 3) :=
  ⟨ramsey_R33_gt_5, ramsey_R33_le_6⟩

-- R(3,4) > 8 via Circulant Z_8 {1, 4, 7} (mask 146)
def dZ8 : Nat → Bool := bitMem 146
def gZ8 := CirculantAdj 8 dZ8

theorem ramsey_R34_gt_8 : ¬ HasMonoClique gZ8 (List.range 8) 3 4 := by
  rintro (hR | hB)
  · exact circulant_no_clique_via_zero 8 2 (by omega) dZ8 true (by decide) hR
  · exact circulant_no_clique_via_zero 8 3 (by omega) dZ8 false (by decide) hB

theorem ramsey_R34_exact_9 :
    (¬ HasMonoClique gZ8 (List.range 8) 3 4) ∧
    (∀ c, SymColoring c → HasMonoClique c (List.range 9) 3 4) :=
  ⟨ramsey_R34_gt_8, ramsey_R34_le_9⟩

-- R(3,5) > 13 via Circulant Z_13 {1, 5, 8, 12} (mask 4386)
def dZ13 : Nat → Bool := bitMem 4386
def gZ13 := CirculantAdj 13 dZ13

theorem ramsey_R35_gt_13 : ¬ HasMonoClique gZ13 (List.range 13) 3 5 := by
  rintro (hR | hB)
  · exact circulant_no_clique_via_zero 13 2 (by omega) dZ13 true (by decide) hR
  · exact circulant_no_clique_via_zero 13 4 (by omega) dZ13 false (by decide) hB

-- R(3,6) > 17 via exact 17-vertex witness graph
def r36Masks : Array Nat :=
  #[68628, 19648, 4545, 9376, 8769, 19016, 32822, 66062, 49668,
    4528, 4107, 40995, 75268, 22552, 74018, 67904, 53377]

def gR36 (u v : Nat) : Bool :=
  if u < 17 then ((r36Masks[u]! >>> v) &&& 1) == 1 else false

theorem ramsey_R36_gt_17 : ¬ HasMonoClique gR36 (List.range 17) 3 6 := by
  rintro (hR | hB)
  · exact hasCliqueFrom_false_sound gR36 true 3 (List.range 17) (by decide) hR
  · exact hasCliqueFrom_false_sound gR36 false 6 (List.range 17) (by decide) hB

-- R(4,4) > 17 via Paley(17) (QR mod 17 -> mask 107286)
def dPaley17 : Nat → Bool := bitMem 107286
def gPaley17 := CirculantAdj 17 dPaley17

theorem ramsey_R44_gt_17 : ¬ HasMonoClique gPaley17 (List.range 17) 4 4 := by
  rintro (hR | hB)
  · exact circulant_no_clique_via_zero 17 3 (by omega) dPaley17 true (by decide) hR
  · exact circulant_no_clique_via_zero 17 3 (by omega) dPaley17 false (by decide) hB

-- R(4,5) > 24 via Circulant Z_24 {1, 2, 4, 8, 9} (mask 13730582)
def dZ24 : Nat → Bool := bitMem 13730582
def gZ24 := CirculantAdj 24 dZ24

theorem ramsey_R45_gt_24 : ¬ HasMonoClique gZ24 (List.range 24) 4 5 := by
  rintro (hR | hB)
  · exact circulant_no_clique_via_zero 24 3 (by omega) dZ24 true (by decide) hR
  · exact circulant_no_clique_via_zero 24 4 (by omega) dZ24 false (by decide) hB

-- R(5,5) > 37 via Paley(37) (QR mod 37 -> mask 96068509338)
def dPaley37 : Nat → Bool := bitMem 96068509338
def gPaley37 := CirculantAdj 37 dPaley37

theorem ramsey_R55_gt_37 : ¬ HasMonoClique gPaley37 (List.range 37) 5 5 := by
  rintro (hR | hB)
  · exact circulant_no_clique_via_zero 37 4 (by omega) dPaley37 true (by decide) hR
  · exact circulant_no_clique_via_zero 37 4 (by omega) dPaley37 false (by decide) hB

-- R(5,5) > 41 via Circulant Z_41 diffs {2,3,4,6,7,9,10,11,15,16} (mask 1021229240028)
def dZ41 : Nat → Bool := bitMem 1021229240028
def gZ41 := CirculantAdj 41 dZ41

theorem ramsey_R55_gt_41 : ¬ HasMonoClique gZ41 (List.range 41) 5 5 := by
  rintro (hR | hB)
  · exact circulant_no_clique_via_zero 41 4 (by omega) dZ41 true (by decide) hR
  · exact circulant_no_clique_via_zero 41 4 (by omega) dZ41 false (by decide) hB

-- ============================================================================
-- SECTION 5: UNIVERSAL SCHUR TEMPLATE-LIFTING & EXACT SCHUR NUMBERS
-- ============================================================================

def IsSumFree (col : Nat → Nat) (k m : Nat) : Prop :=
  (∀ x, 1 ≤ x → x ≤ m → col x < k) ∧
  (∀ x y, 1 ≤ x → 1 ≤ y → x + y ≤ m → ¬ (col x = col y ∧ col y = col (x + y)))

def liftSchur (col : Nat → Nat) (k m x : Nat) : Nat :=
  if x ≤ m then col x
  else if x ≤ 2 * m + 1 then k
  else col (x - (2 * m + 1))

theorem schur_template_lift (col : Nat → Nat) (k m : Nat)
    (h : IsSumFree col k m) :
    IsSumFree (liftSchur col k m) (k + 1) (3 * m + 1) := by
  rcases h with ⟨hbnd, hsf⟩
  constructor
  · intro x hx1 hxm
    unfold liftSchur
    split
    · have := hbnd x hx1 (by omega); omega
    · split
      · omega
      · have := hbnd (x - (2 * m + 1)) (by omega) (by omega); omega
  · intro x y hx1 hy1 hxy hmono
    rcases hmono with ⟨heq1, heq2⟩
    unfold liftSchur at heq1 heq2
    by_cases hxm : x ≤ m <;> by_cases hym : y ≤ m
    · have hcx : col x < k := hbnd x hx1 hxm
      simp only [hxm, hym, ↓reduceIte] at heq1 heq2
      by_cases hzm : x + y ≤ m
      · simp only [hzm, ↓reduceIte] at heq2
        exact hsf x y hx1 hy1 hzm ⟨heq1, heq2⟩
      · have hz2 : x + y ≤ 2 * m + 1 := by omega
        simp only [hzm, hz2, ↓reduceIte] at heq2
        omega
    · have hcx : col x < k := hbnd x hx1 hxm
      by_cases hy2 : y ≤ 2 * m + 1
      · simp only [hxm, hym, hy2, ↓reduceIte] at heq1
        omega
      · have hzm : ¬ (x + y ≤ m) := by omega
        have hz2 : ¬ (x + y ≤ 2 * m + 1) := by omega
        simp only [hxm, hym, hy2, hzm, hz2, ↓reduceIte] at heq1 heq2
        have hsub : x + y - (2 * m + 1) = x + (y - (2 * m + 1)) := by omega
        rw [hsub] at heq2
        exact hsf x (y - (2 * m + 1)) hx1 (by omega) (by omega) ⟨heq1, heq2⟩
    · have hcy : col y < k := hbnd y hy1 hym
      by_cases hx2 : x ≤ 2 * m + 1
      · simp only [hxm, hym, hx2, ↓reduceIte] at heq1
        omega
      · have hzm : ¬ (x + y ≤ m) := by omega
        have hz2 : ¬ (x + y ≤ 2 * m + 1) := by omega
        simp only [hxm, hym, hx2, hzm, hz2, ↓reduceIte] at heq1 heq2
        have hsub : x + y - (2 * m + 1) = (x - (2 * m + 1)) + y := by omega
        rw [hsub] at heq2
        exact hsf (x - (2 * m + 1)) y (by omega) hy1 (by omega) ⟨heq1, heq2⟩
    · by_cases hx2 : x ≤ 2 * m + 1 <;> by_cases hy2 : y ≤ 2 * m + 1
      · have hzm : ¬ (x + y ≤ m) := by omega
        have hz2 : ¬ (x + y ≤ 2 * m + 1) := by omega
        simp only [hxm, hym, hx2, hy2, hzm, hz2, ↓reduceIte] at heq1 heq2
        have hcz : col (x + y - (2 * m + 1)) < k := hbnd (x + y - (2 * m + 1)) (by omega) (by omega)
        omega
      · omega
      · omega
      · omega

def pow3 : Nat → Nat
  | 0 => 1
  | k + 1 => 3 * pow3 k

theorem pow3_odd (k : Nat) : pow3 k % 2 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => unfold pow3; omega

theorem pow3_pos (k : Nat) : 1 ≤ pow3 k := by
  induction k with
  | zero => decide
  | succ k ih => unfold pow3; omega

theorem schur_lower_exp (k : Nat) (hk : 1 ≤ k) :
    ∃ col : Nat → Nat, IsSumFree col k ((pow3 k - 1) / 2) := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      refine ⟨fun _ => 0, ?_, ?_⟩
      · intro x _ _; dsimp; omega
      · intro x y hx hy hxy
        have h1 : (pow3 1 - 1) / 2 = 1 := by decide
        change x + y ≤ (pow3 1 - 1) / 2 at hxy
        rw [h1] at hxy
        omega
    | succ k' =>
      rcases ih (by omega) with ⟨col, hsf⟩
      refine ⟨liftSchur col (k' + 1) ((pow3 (k' + 1) - 1) / 2), ?_⟩
      have hstep : (pow3 (k' + 2) - 1) / 2 = 3 * ((pow3 (k' + 1) - 1) / 2) + 1 := by
        have hodd := pow3_odd (k' + 1)
        have hpos := pow3_pos (k' + 1)
        change (3 * pow3 (k' + 1) - 1) / 2 = 3 * ((pow3 (k' + 1) - 1) / 2) + 1
        omega
      rw [hstep]
      exact schur_template_lift col (k' + 1) ((pow3 (k' + 1) - 1) / 2) hsf

theorem schur_S1_ge_1 : ∃ col : Nat → Nat, IsSumFree col 1 1 := by
  have := schur_lower_exp 1 (by omega)
  simpa [pow3] using this

theorem schur_S1_lt_2 (col : Nat → Nat) : ¬ IsSumFree col 1 2 := by
  rintro ⟨hbnd, hsf⟩
  have h1 := hbnd 1 (by omega) (by omega)
  have h2 := hbnd 2 (by omega) (by omega)
  have s11 := hsf 1 1 (by omega) (by omega) (by omega)
  change ¬ (col 1 = col 1 ∧ col 1 = col 2) at s11
  omega

theorem schur_S1_exact :
    (∃ col, IsSumFree col 1 1) ∧ (∀ col, ¬ IsSumFree col 1 2) :=
  ⟨schur_S1_ge_1, schur_S1_lt_2⟩

theorem schur_S2_ge_4 : ∃ col : Nat → Nat, IsSumFree col 2 4 := by
  have := schur_lower_exp 2 (by omega)
  simpa [pow3] using this

theorem schur_S2_lt_5 (col : Nat → Nat) : ¬ IsSumFree col 2 5 := by
  rintro ⟨hbnd, hsf⟩
  have h1 := hbnd 1 (by omega) (by omega)
  have h2 := hbnd 2 (by omega) (by omega)
  have h3 := hbnd 3 (by omega) (by omega)
  have h4 := hbnd 4 (by omega) (by omega)
  have h5 := hbnd 5 (by omega) (by omega)
  have s11 := hsf 1 1 (by omega) (by omega) (by omega)
  have s22 := hsf 2 2 (by omega) (by omega) (by omega)
  have s12 := hsf 1 2 (by omega) (by omega) (by omega)
  have s13 := hsf 1 3 (by omega) (by omega) (by omega)
  have s14 := hsf 1 4 (by omega) (by omega) (by omega)
  have s23 := hsf 2 3 (by omega) (by omega) (by omega)
  change ¬ (col 1 = col 1 ∧ col 1 = col 2) at s11
  change ¬ (col 2 = col 2 ∧ col 2 = col 4) at s22
  change ¬ (col 1 = col 2 ∧ col 2 = col 3) at s12
  change ¬ (col 1 = col 3 ∧ col 3 = col 4) at s13
  change ¬ (col 1 = col 4 ∧ col 4 = col 5) at s14
  change ¬ (col 2 = col 3 ∧ col 3 = col 5) at s23
  omega

theorem schur_S2_exact :
    (∃ col, IsSumFree col 2 4) ∧ (∀ col, ¬ IsSumFree col 2 5) :=
  ⟨schur_S2_ge_4, schur_S2_lt_5⟩

theorem schur_S3_ge_13 : ∃ col : Nat → Nat, IsSumFree col 3 13 := by
  have := schur_lower_exp 3 (by omega)
  simpa [pow3] using this

-- Sound exhaustive backtracking checker proving S(3) < 14
def assignGet (xs : List Nat) (x : Nat) : Nat :=
  let n := xs.length
  if x = 0 ∨ x > n then 0 else xs[n - x]!

def okAssignNext (xs : List Nat) (c : Nat) : Bool :=
  let z := xs.length + 1
  (List.range (z / 2)).all (fun i =>
    !(assignGet xs (i + 1) == c && assignGet xs (z - (i + 1)) == c))

def hasSchurExt : Nat → List Nat → Bool
  | 0, _ => true
  | rem + 1, xs =>
    let tryColor (c : Nat) : Bool :=
      if okAssignNext xs c then hasSchurExt rem (c :: xs) else false
    tryColor 0 || tryColor 1 || tryColor 2

theorem assignGet_cons_lt (xs : List Nat) (c x : Nat) (hx1 : 1 ≤ x) (hxle : x ≤ xs.length) :
    assignGet (c :: xs) x = assignGet xs x := by
  unfold assignGet
  simp only [List.length_cons]
  have hnot1 : ¬ (x = 0 ∨ x > xs.length + 1) := by omega
  have hnot2 : ¬ (x = 0 ∨ x > xs.length) := by omega
  have hidx : xs.length + 1 - x = (xs.length - x) + 1 := by omega
  simp only [hnot1, hnot2, ↓reduceIte, hidx]
  rfl

theorem assignGet_cons_top (xs : List Nat) (c : Nat) :
    assignGet (c :: xs) (xs.length + 1) = c := by
  unfold assignGet
  simp

theorem hasSchurExt_sound (col : Nat → Nat) (N : Nat) (hsf : IsSumFree col 3 N) :
    ∀ (rem : Nat) (xs : List Nat),
    xs.length + rem = N →
    (∀ x, 1 ≤ x → x ≤ xs.length → assignGet xs x = col x) →
    hasSchurExt rem xs = true := by
  intro rem
  induction rem with
  | zero => intro _ _ _; rfl
  | succ rem ih =>
    intro xs hlen hagree
    let z := xs.length + 1
    have hcz : col z < 3 := hsf.1 z (by omega) (by omega)
    have hok : okAssignNext xs (col z) = true := by
      unfold okAssignNext
      rw [List.all_eq_true]
      intro i hi
      have hilt : i < z / 2 := List.mem_range.mp hi
      have hx1 : 1 ≤ i + 1 := by omega
      have hy1 : 1 ≤ z - (i + 1) := by omega
      have hxl : i + 1 ≤ xs.length := by omega
      have hyl : z - (i + 1) ≤ xs.length := by omega
      have hsum : (i + 1) + (z - (i + 1)) = z := by omega
      change (!(assignGet xs (i + 1) == col z && assignGet xs (z - (i + 1)) == col z)) = true
      rw [hagree (i + 1) hx1 hxl, hagree (z - (i + 1)) hy1 hyl]
      have hno := hsf.2 (i + 1) (z - (i + 1)) hx1 hy1 (by omega)
      rw [hsum] at hno
      cases hx : (col (i + 1) == col z) <;> cases hy : (col (z - (i + 1)) == col z) <;> simp at hx hy ⊢
      exact False.elim (hno ⟨hx.trans hy.symm, hy⟩)
    have hstep : hasSchurExt rem (col z :: xs) = true := by
      apply ih (col z :: xs) (by simp; omega)
      intro x hx1 hxle
      simp only [List.length_cons] at hxle
      by_cases htop : x = xs.length + 1
      · subst htop; exact assignGet_cons_top xs (col (xs.length + 1))
      · rw [assignGet_cons_lt xs (col z) x hx1 (by omega)]
        exact hagree x hx1 (by omega)
    simp only [hasSchurExt, Bool.or_eq_true]
    have hc : col z = 0 ∨ col z = 1 ∨ col z = 2 := by omega
    rcases hc with h0 | h1 | h2
    · left; left; rw [← h0]; simp [hok, hstep]
    · left; right; rw [← h1]; simp [hok, hstep]
    · right; rw [← h2]; simp [hok, hstep]

theorem schur_S3_lt_14 (col : Nat → Nat) : ¬ IsSumFree col 3 14 := by
  intro hsf
  have h1 : col 1 < 3 := hsf.1 1 (by omega) (by omega)
  have h2 : col 2 < 3 := hsf.1 2 (by omega) (by omega)
  have h12 : col 1 ≠ col 2 := by
    intro heq
    exact hsf.2 1 1 (by omega) (by omega) (by omega) ⟨rfl, heq⟩
  let c0 := col 1
  let c1 := col 2
  let perm : Nat → Nat := fun c => if c = c0 then 0 else if c = c1 then 1 else 2
  let col' : Nat → Nat := fun x => perm (col x)
  have hperm_inj : ∀ a b, a < 3 → b < 3 → perm a = perm b → a = b := by
    intro a b ha hb hp
    have hfin : ∀ (u0 u1 x y : Fin 3), u0.val ≠ u1.val →
        (if x.val = u0.val then (0 : Nat) else if x.val = u1.val then 1 else 2) =
        (if y.val = u0.val then 0 else if y.val = u1.val then 1 else 2) → x.val = y.val := by
      decide
    exact hfin ⟨col 1, h1⟩ ⟨col 2, h2⟩ ⟨a, ha⟩ ⟨b, hb⟩ h12 hp
  have hsf' : IsSumFree col' 3 14 := by
    constructor
    · intro x _ _
      dsimp only [col', perm]
      split
      · omega
      · split <;> omega
    · intro x y hx hy hxy ⟨he1, he2⟩
      have ha := hsf.1 x hx (by omega)
      have hb := hsf.1 y hy (by omega)
      have hc := hsf.1 (x + y) (by omega) hxy
      exact hsf.2 x y hx hy hxy
        ⟨hperm_inj _ _ ha hb he1, hperm_inj _ _ hb hc he2⟩
  have htrue : hasSchurExt 12 [1, 0] = true := by
    apply hasSchurExt_sound col' 14 hsf' 12 [1, 0] rfl
    intro x hx1 hxle
    simp only [List.length_cons, List.length_nil] at hxle
    have hx : x = 1 ∨ x = 2 := by omega
    rcases hx with rfl | rfl
    · change 0 = perm (col 1)
      simp [perm, c0]
    · change 1 = perm (col 2)
      simp [perm, c0, c1, Ne.symm h12]
  have hfalse : hasSchurExt 12 [1, 0] = false := by decide
  rw [hfalse] at htrue
  cases htrue

theorem schur_S3_exact :
    (∃ col, IsSumFree col 3 13) ∧ (∀ col, ¬ IsSumFree col 3 14) :=
  ⟨schur_S3_ge_13, schur_S3_lt_14⟩

-- Binary-splitting sound checker for Schur coloring arrays (O(log m) depth!)
def checkSumFreeArr (fuel : Nat) (arr : Array Nat) (k : Nat) : Bool :=
  let m := arr.size
  allRangeAux fuel 0 m (fun i =>
    let ci := arr[i]!
    decide (ci < k) &&
    allRangeAux fuel i m (fun j =>
      let z := i + j + 1
      if z < m then !(arr[j]! == ci && arr[z]! == ci) else true))

def arrToCol (arr : Array Nat) (x : Nat) : Nat :=
  if 1 ≤ x ∧ x ≤ arr.size then arr[x - 1]! else 0

theorem checkSumFreeArr_sound (fuel : Nat) (arr : Array Nat) (k : Nat)
    (hfuel : arr.size ≤ 2 ^ fuel)
    (h : checkSumFreeArr fuel arr k = true) :
    IsSumFree (arrToCol arr) k arr.size := by
  unfold checkSumFreeArr at h
  have hall := allRangeAux_sound fuel 0 arr.size _ (by omega) h
  constructor
  · intro x hx1 hxm
    have hi := hall (x - 1) (by omega) (by omega)
    simp only [Bool.and_eq_true] at hi
    unfold arrToCol
    simp only [hx1, hxm, and_self, ↓reduceIte]
    exact of_decide_eq_true hi.1
  · intro x y hx1 hy1 hxy ⟨he1, he2⟩
    suffices hle : ∀ a b, 1 ≤ a → a ≤ b → a + b ≤ arr.size →
        ¬ (arrToCol arr a = arrToCol arr b ∧ arrToCol arr b = arrToCol arr (a + b)) by
      by_cases hord : x ≤ y
      · exact hle x y hx1 hord hxy ⟨he1, he2⟩
      · have hcomm : y + x = x + y := by omega
        have he2' : arrToCol arr x = arrToCol arr (y + x) := by rw [hcomm]; exact he1.trans he2
        exact hle y x hy1 (by omega) (by omega) ⟨he1.symm, he2'⟩
    intro a b ha1 hab habm ⟨h1, h2⟩
    have hi := hall (a - 1) (by omega) (by omega)
    simp only [Bool.and_eq_true] at hi
    have hj := allRangeAux_sound fuel (a - 1) arr.size _ (by omega) hi.2 (b - 1) (by omega) (by omega)
    have hidx_z : a - 1 + (b - 1) + 1 = a + b - 1 := by omega
    have hzlt : a + b - 1 < arr.size := by omega
    rw [hidx_z] at hj
    simp only [hzlt, ↓reduceIte] at hj
    have ha_ok : 1 ≤ a ∧ a ≤ arr.size := by omega
    have hb_ok : 1 ≤ b ∧ b ≤ arr.size := by omega
    have hab_ok : 1 ≤ a + b ∧ a + b ≤ arr.size := by omega
    have h1' : arr[a - 1]! = arr[b - 1]! := by
      unfold arrToCol at h1; simp only [ha_ok, hb_ok] at h1; exact h1
    have h2' : arr[b - 1]! = arr[a + b - 1]! := by
      unfold arrToCol at h2; simp only [hb_ok, hab_ok] at h2; exact h2
    rw [← h1', ← h2'] at hj
    simp at hj
    exact hj h1'.symm

def s4Witness : Array Nat :=
  #[1,0,1,2,1,3,0,3,1,0,1,2,3,2,2,0,3,3,1,2,0,2,2,0,2,1,3,3,0,0,2,3,2,1,0,1,3,0,3,1,2,1,0,1]

theorem schur_S4_ge_44 : IsSumFree (arrToCol s4Witness) 4 44 :=
  checkSumFreeArr_sound 6 s4Witness 4 (by decide) (by decide)

theorem schur_S5_ge_133 : IsSumFree (liftSchur (arrToCol s4Witness) 4 44) 5 133 :=
  schur_template_lift (arrToCol s4Witness) 4 44 schur_S4_ge_44

-- O(1) 3-bit-packed Nat Schur checker (for large N without Array recursion depth!)
def packedCol (packed x : Nat) : Nat :=
  if 1 ≤ x then (packed >>> (3 * (x - 1))) &&& 7 else 0

def checkSumFreePacked (fuel m k packed : Nat) : Bool :=
  allRangeAux fuel 0 m (fun i =>
    let ci := (packed >>> (3 * i)) &&& 7
    decide (ci < k) &&
    allRangeAux fuel i m (fun j =>
      let z := i + j + 1
      if z < m then !((((packed >>> (3 * j)) &&& 7) == ci) && (((packed >>> (3 * z)) &&& 7) == ci))
      else true))

theorem checkSumFreePacked_sound (fuel m k packed : Nat)
    (hfuel : m ≤ 2 ^ fuel)
    (h : checkSumFreePacked fuel m k packed = true) :
    IsSumFree (packedCol packed) k m := by
  unfold checkSumFreePacked at h
  have hall := allRangeAux_sound fuel 0 m _ (by omega) h
  constructor
  · intro x hx1 hxm
    have hi := hall (x - 1) (by omega) (by omega)
    simp only [Bool.and_eq_true] at hi
    unfold packedCol
    simp only [hx1, ↓reduceIte]
    exact of_decide_eq_true hi.1
  · intro x y hx1 hy1 hxy ⟨he1, he2⟩
    suffices hle : ∀ a b, 1 ≤ a → a ≤ b → a + b ≤ m →
        ¬ (packedCol packed a = packedCol packed b ∧ packedCol packed b = packedCol packed (a + b)) by
      by_cases hord : x ≤ y
      · exact hle x y hx1 hord hxy ⟨he1, he2⟩
      · have hcomm : y + x = x + y := by omega
        have he2' : packedCol packed x = packedCol packed (y + x) := by rw [hcomm]; exact he1.trans he2
        exact hle y x hy1 (by omega) (by omega) ⟨he1.symm, he2'⟩
    intro a b ha1 hab habm ⟨h1, h2⟩
    have hi := hall (a - 1) (by omega) (by omega)
    simp only [Bool.and_eq_true] at hi
    have hj := allRangeAux_sound fuel (a - 1) m _ (by omega) hi.2 (b - 1) (by omega) (by omega)
    have hidx_z : a - 1 + (b - 1) + 1 = a + b - 1 := by omega
    have hzlt : a + b - 1 < m := by omega
    rw [hidx_z] at hj
    simp only [hzlt, ↓reduceIte] at hj
    have hb1 : 1 ≤ b := by omega
    have hab1 : 1 ≤ a + b := by omega
    have h1' : ((packed >>> (3 * (a - 1))) &&& 7) = ((packed >>> (3 * (b - 1))) &&& 7) := by
      unfold packedCol at h1; simp only [ha1, hb1, ↓reduceIte] at h1; exact h1
    have h2' : ((packed >>> (3 * (b - 1))) &&& 7) = ((packed >>> (3 * (a + b - 1))) &&& 7) := by
      unfold packedCol at h2; simp only [hb1, hab1, ↓reduceIte] at h2; exact h2
    rw [← h1', ← h2'] at hj
    simp at hj
    exact hj h1'.symm

def s5_144_packed : Nat :=
  181469473357806438768717289294904106331970381017489352272708738217196537510055215722002943886081652644777189100497199586433385992

theorem schur_S5_ge_144 : IsSumFree (packedCol s5_144_packed) 5 144 :=
  checkSumFreePacked_sound 8 144 5 s5_144_packed (by decide) (by decide)

-- ============================================================================
-- SECTION 6: EXACT VAN DER WAERDEN CERTIFICATES
-- ============================================================================

def IsAPFree (col : Nat → Nat) (r k n : Nat) : Prop :=
  (∀ x, x < n → col x < r) ∧
  (∀ a d, 1 ≤ d → a + (k - 1) * d < n →
    ¬ (∀ j, j < k → col (a + j * d) = col a))

def checkAPFreeArr (fuel : Nat) (arr : Array Nat) (r k : Nat) : Bool :=
  let n := arr.size
  allRangeAux fuel 0 n (fun a =>
    let ca := arr[a]!
    decide (ca < r) &&
    allRangeAux fuel 1 n (fun d =>
      if a + (k - 1) * d < n then
        !((List.range k).all (fun j => arr[a + j * d]! == ca))
      else true))

def arrToAPCol (arr : Array Nat) (x : Nat) : Nat :=
  if x < arr.size then arr[x]! else 0

theorem checkAPFreeArr_sound (fuel : Nat) (arr : Array Nat) (r k : Nat) (hk : 2 ≤ k)
    (hfuel : arr.size ≤ 2 ^ fuel)
    (h : checkAPFreeArr fuel arr r k = true) :
    IsAPFree (arrToAPCol arr) r k arr.size := by
  unfold checkAPFreeArr at h
  have hall := allRangeAux_sound fuel 0 arr.size _ (by omega) h
  constructor
  · intro x hx
    have ha := hall x (by omega) hx
    simp only [Bool.and_eq_true] at ha
    unfold arrToAPCol
    simp only [hx, ↓reduceIte]
    exact of_decide_eq_true ha.1
  · intro a d hd hlt hmono
    have hmul : 1 * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
    have ha_lt : a < arr.size := by omega
    have hd_lt : d < arr.size := by omega
    have ha := hall a (by omega) ha_lt
    simp only [Bool.and_eq_true] at ha
    have hchk := allRangeAux_sound fuel 1 arr.size _ (by omega) ha.2 d hd hd_lt
    simp only [hlt, ↓reduceIte, Bool.not_eq_true', List.all_eq_false] at hchk
    rcases hchk with ⟨j, hj, hneq⟩
    have hj_lt : j < k := List.mem_range.mp hj
    have hjmul : j * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
    have hajd_lt : a + j * d < arr.size := by omega
    have hm := hmono j hj_lt
    unfold arrToAPCol at hm
    simp only [hajd_lt, ha_lt, ↓reduceIte] at hm
    rw [hm] at hneq
    simp at hneq

-- O(1)-lookup bitmask AP-free checker for 2-colorings (zero Array recursion depth!)
def maskToCol (mask x : Nat) : Nat := (mask >>> x) &&& 1

def checkAPFreeMask (fuel n k mask : Nat) : Bool :=
  allRangeAux fuel 0 n (fun a =>
    let ca := maskToCol mask a
    allRangeAux fuel 1 n (fun d =>
      if a + (k - 1) * d < n then
        !((List.range k).all (fun j => maskToCol mask (a + j * d) == ca))
      else true))

theorem checkAPFreeMask_sound (fuel n k mask : Nat) (hk : 2 ≤ k)
    (hfuel : n ≤ 2 ^ fuel)
    (h : checkAPFreeMask fuel n k mask = true) :
    IsAPFree (maskToCol mask) 2 k n := by
  unfold checkAPFreeMask at h
  have hall := allRangeAux_sound fuel 0 n _ (by omega) h
  constructor
  · intro x _
    unfold maskToCol
    rw [Nat.and_one_is_mod]
    exact Nat.mod_lt _ (by omega)
  · intro a d hd hlt hmono
    have hmul : 1 * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
    have ha_lt : a < n := by omega
    have hd_lt : d < n := by omega
    have ha := hall a (by omega) ha_lt
    have hchk := allRangeAux_sound fuel 1 n _ (by omega) ha d hd hd_lt
    simp only [hlt, ↓reduceIte, Bool.not_eq_true', List.all_eq_false] at hchk
    rcases hchk with ⟨j, hj, hneq⟩
    have hj_lt : j < k := List.mem_range.mp hj
    have hm := hmono j hj_lt
    rw [hm] at hneq
    simp at hneq

-- W(2,3) > 8 witness: 00110011
def w23Witness : Array Nat := #[0, 0, 1, 1, 0, 0, 1, 1]

theorem vdw_W23_gt_8 : IsAPFree (arrToAPCol w23Witness) 2 3 8 :=
  checkAPFreeArr_sound 4 w23Witness 2 3 (by omega) (by decide) (by decide)

-- Exhaustive proof W(2,3) <= 9 using binary-splitting allRangeAux (depth 9!)
def has3APMask (m : Nat) : Bool :=
  (List.range 9).any (fun a =>
    (List.range 5).any (fun d =>
      decide (d > 0) && decide (a + 2 * d < 9) &&
      (((m >>> a) &&& 1) == ((m >>> (a + d)) &&& 1)) &&
      (((m >>> a) &&& 1) == ((m >>> (a + 2 * d)) &&& 1))))

theorem vdw_W23_le_9 (col : Nat → Nat) : ¬ IsAPFree col 2 3 9 := by
  rintro ⟨hbnd, hno⟩
  let m : Nat :=
    (col 0) + 2 * (col 1) + 4 * (col 2) + 8 * (col 3) + 16 * (col 4) +
    32 * (col 5) + 64 * (col 6) + 128 * (col 7) + 256 * (col 8)
  have h0 := hbnd 0 (by omega); have h1 := hbnd 1 (by omega)
  have h2 := hbnd 2 (by omega); have h3 := hbnd 3 (by omega)
  have h4 := hbnd 4 (by omega); have h5 := hbnd 5 (by omega)
  have h6 := hbnd 6 (by omega); have h7 := hbnd 7 (by omega)
  have h8 := hbnd 8 (by omega)
  have hm_lt : m < 512 := by omega
  have hall : allRangeAux 10 0 512 has3APMask = true := by decide
  have hm_ok := allRangeAux_sound 10 0 512 has3APMask (by decide) hall m (by omega) hm_lt
  unfold has3APMask at hm_ok
  rw [List.any_eq_true] at hm_ok
  rcases hm_ok with ⟨a, _, hd_ex⟩
  rw [List.any_eq_true] at hd_ex
  rcases hd_ex with ⟨d, _, hcond⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
  rcases hcond with ⟨⟨⟨hdpos_b, hlt9_b⟩, heq1⟩, heq2⟩
  have hdpos : d > 0 := of_decide_eq_true hdpos_b
  have hlt9 : a + 2 * d < 9 := of_decide_eq_true hlt9_b
  have hbit : ∀ i, i < 9 → ((m >>> i) &&& 1) = col i := by
    intro i hi
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · simp only [m, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]; omega
  apply hno a d (by omega) (by omega)
  intro j hj
  have hjc : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hjc with rfl | rfl | rfl
  · simp
  · simp only [Nat.one_mul]
    rw [← hbit (a + d) (by omega), ← hbit a (by omega)]
    exact heq1.symm
  · rw [← hbit (a + 2 * d) (by omega), ← hbit a (by omega)]
    exact heq2.symm

theorem vdw_W23_exact_9 :
    IsAPFree (arrToAPCol w23Witness) 2 3 8 ∧ (∀ col, ¬ IsAPFree col 2 3 9) :=
  ⟨vdw_W23_gt_8, vdw_W23_le_9⟩

-- W(2,4) > 34 witness
def w24Witness : Array Nat :=
  #[1,0,1,0,0,0,1,1,1,0,1,0,0,1,0,0,0,1,1,1,0,1,1,0,1,0,0,0,1,1,1,0,1,0]

theorem vdw_W24_gt_34 : IsAPFree (arrToAPCol w24Witness) 2 4 34 :=
  checkAPFreeArr_sound 6 w24Witness 2 4 (by omega) (by decide) (by decide)

-- W(3,3) > 26 witness
def w33Witness : Array Nat :=
  #[1,0,1,0,0,2,0,1,1,2,1,2,2,0,2,0,0,1,0,1,2,2,1,1,2,2]

theorem vdw_W33_gt_26 : IsAPFree (arrToAPCol w33Witness) 3 3 26 :=
  checkAPFreeArr_sound 5 w33Witness 3 3 (by omega) (by decide) (by decide)

-- W(2,5) > 177 witness (O(1) GMP bitmask lookup + O(log N) binary splitting!)
def w25Mask : Nat := 83366157250730316789673781980015663892074672440232866

theorem vdw_W25_gt_177 : IsAPFree (maskToCol w25Mask) 2 5 177 :=
  checkAPFreeMask_sound 8 177 5 w25Mask (by omega) (by decide) (by decide)

-- ============================================================================
-- SECTION 7: 14 BROKEN-MODEL NEGATIVE CONTROLS (neg_ctrl_01 .. neg_ctrl_14)
-- ============================================================================

-- neg_ctrl_01: Adding vertex 5 to C_5 (any symmetric attachment) forces K_3 or I_3
theorem neg_ctrl_01_c5_plus_v6_forces_k3 (c : Nat → Nat → Bool) (hsym : SymColoring c)
    (_hC5 : ∀ u < 5, ∀ v < 5, c u v = gC5 u v) :
    HasMonoClique c (List.range 6) 3 3 :=
  ramsey_R33_le_6 c hsym

-- neg_ctrl_02: Flipping 1 non-edge (0, 3) in Paley(17) creates explicit K_4 {0, 1, 2, 3}
def gPaley17Flip03 (u v : Nat) : Bool :=
  if (u == 0 && v == 3) || (u == 3 && v == 0) then true else gPaley17 u v

theorem neg_ctrl_02_paley17_flip_edge_creates_k4 :
    HasMonoClique gPaley17Flip03 (List.range 17) 4 4 := by
  left
  refine ⟨[0, 1, 2, 3], by decide, ?_, rfl, ?_⟩
  · intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> decide
  · intro u hu v hv hne
    simp at hu hv
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
      first | exact False.elim (hne rfl) | decide

-- neg_ctrl_03: Deleting 1 edge (0, 1) in Paley(17) creates explicit I_4 {0, 1, 6, 11}
def gPaley17Del01 (u v : Nat) : Bool :=
  if (u == 0 && v == 1) || (u == 1 && v == 0) then false else gPaley17 u v

theorem neg_ctrl_03_paley17_delete_edge_creates_i4 :
    HasMonoClique gPaley17Del01 (List.range 17) 4 4 := by
  right
  refine ⟨[0, 1, 6, 11], by decide, ?_, rfl, ?_⟩
  · intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> decide
  · intro u hu v hv hne
    simp at hu hv
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
      first | exact False.elim (hne rfl) | decide

-- neg_ctrl_04: Adding 1 non-edge (0, 2) to Z_8 {1, 4} creates triangle {0, 1, 2}
def gZ8Flip02 (u v : Nat) : Bool :=
  if (u == 0 && v == 2) || (u == 2 && v == 0) then true else gZ8 u v

theorem neg_ctrl_04_z8_flip_edge_creates_k3 :
    HasMonoClique gZ8Flip02 (List.range 8) 3 4 := by
  left
  refine ⟨[0, 1, 2], by decide, ?_, rfl, ?_⟩
  · intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> decide
  · intro u hu v hv hne
    simp at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      first | exact False.elim (hne rfl) | decide

-- neg_ctrl_05: Adding 1 non-edge (0, 2) to Z_13 {1, 5} creates triangle {0, 1, 2}
def gZ13Flip02 (u v : Nat) : Bool :=
  if (u == 0 && v == 2) || (u == 2 && v == 0) then true else gZ13 u v

theorem neg_ctrl_05_z13_flip_edge_creates_k3 :
    HasMonoClique gZ13Flip02 (List.range 13) 3 5 := by
  left
  refine ⟨[0, 1, 2], by decide, ?_, rfl, ?_⟩
  · intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> decide
  · intro u hu v hv hne
    simp at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      first | exact False.elim (hne rfl) | decide

-- neg_ctrl_06: Adding 1 non-edge (0, 3) to Z_24 {1, 2, 4, 8, 9} creates K_4 {0, 1, 2, 3}
def gZ24Flip03 (u v : Nat) : Bool :=
  if (u == 0 && v == 3) || (u == 3 && v == 0) then true else gZ24 u v

theorem neg_ctrl_06_z24_flip_edge_creates_k4 :
    HasMonoClique gZ24Flip03 (List.range 24) 4 5 := by
  left
  refine ⟨[0, 1, 2, 3], by decide, ?_, rfl, ?_⟩
  · intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> decide
  · intro u hu v hv hne
    simp at hu hv
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
      first | exact False.elim (hne rfl) | decide

-- neg_ctrl_07: Extending {1..4} to 5 breaks 2-color sum-free
theorem neg_ctrl_07_schur_k2_n5_impossible (col : Nat → Nat) :
    ¬ IsSumFree col 2 5 :=
  schur_S2_lt_5 col

-- neg_ctrl_08: Wrong Schur lifting formula 3m+2 ALWAYS fails at (m+1)+(m+1)=2m+2!
def badLiftSchur (col : Nat → Nat) (k m x : Nat) : Nat :=
  if x ≤ m then col x
  else if x ≤ 2 * m + 2 then k
  else col (x - (2 * m + 2))

theorem neg_ctrl_08_schur_wrong_lift_3m_plus_2 (col : Nat → Nat) (k m : Nat) :
    ¬ IsSumFree (badLiftSchur col k m) (k + 1) (3 * m + 2) := by
  rintro ⟨_, hsf⟩
  apply hsf (m + 1) (m + 1) (by omega) (by omega) (by omega)
  unfold badLiftSchur
  have h1 : ¬ (m + 1 ≤ m) := by omega
  have h2 : m + 1 ≤ 2 * m + 2 := by omega
  have h3 : ¬ (m + 1 + (m + 1) ≤ m) := by omega
  have h4 : m + 1 + (m + 1) ≤ 2 * m + 2 := by omega
  simp [h1, h2, h3, h4]

-- neg_ctrl_09: Corrupting element 2 in S(4)=44 witness (0 -> 1) creates monochromatic 1+1=2!
def s4Corrupt (x : Nat) : Nat :=
  if x = 2 then 1 else arrToCol s4Witness x

theorem neg_ctrl_09_schur_s4_corrupt_one_breaks :
    ¬ IsSumFree s4Corrupt 4 44 := by
  rintro ⟨_, hsf⟩
  exact hsf 1 1 (by omega) (by omega) (by omega) (by decide)

-- neg_ctrl_10: Extending W(2,3)>8 witness 00110011 at index 8 (either color) creates a 3-AP!
def w23Ext (c8 x : Nat) : Nat :=
  if x = 8 then c8 else arrToAPCol w23Witness x

theorem neg_ctrl_10_vdw_w23_extend_to_9_breaks (c8 : Nat) (hc : c8 < 2) :
    ¬ IsAPFree (w23Ext c8) 2 3 9 := by
  rintro ⟨_, hno⟩
  have hcases : c8 = 0 ∨ c8 = 1 := by omega
  rcases hcases with rfl | rfl
  · apply hno 0 4 (by omega) (by omega)
    intro j hj
    have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  · apply hno 6 1 (by omega) (by omega)
    intro j hj
    have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide

-- neg_ctrl_11: Flipping index 5 in W(2,4)>34 witness (0 -> 1) creates 4-AP (5, 6, 7, 8)!
def w24Corrupt (x : Nat) : Nat :=
  if x = 5 then 1 else arrToAPCol w24Witness x

theorem neg_ctrl_11_vdw_w24_flip_bit_breaks :
    ¬ IsAPFree w24Corrupt 2 4 34 := by
  rintro ⟨_, hno⟩
  apply hno 5 1 (by omega) (by omega)
  intro j hj
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

-- neg_ctrl_12: Corrupting index 6 in W(3,3)>26 witness (0 -> 1) creates 3-AP (6, 7, 8)!
def w33Corrupt (x : Nat) : Nat :=
  if x = 6 then 1 else arrToAPCol w33Witness x

theorem neg_ctrl_12_vdw_w33_corrupt_one_breaks :
    ¬ IsAPFree w33Corrupt 3 3 26 := by
  rintro ⟨_, hno⟩
  apply hno 6 1 (by omega) (by omega)
  intro j hj
  have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases this with rfl | rfl | rfl <;> decide

-- neg_ctrl_13: Flipping index 36 in W(2,5)>177 witness (0 -> 1) creates 5-AP (32, 33, 34, 35, 36)!
def w25Corrupt (x : Nat) : Nat :=
  if x = 36 then 1 else maskToCol w25Mask x

theorem neg_ctrl_13_vdw_w25_flip_bit_breaks :
    ¬ IsAPFree w25Corrupt 2 5 177 := by
  rintro ⟨_, hno⟩
  apply hno 32 1 (by omega) (by omega)
  intro j hj
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> decide

-- neg_ctrl_14: Parity-sharpened Ramsey bound fails when r, b are ODD:
-- R(2,3) = 3 and R(3,2) = 3 are odd, yet R(3,3) > 3 + 3 - 1 = 5 (witnessed by C_5)!
theorem neg_ctrl_14_ramsey_parity_needs_even :
    ¬ (∀ c, SymColoring c → HasMonoClique c (List.range 5) 3 3) := by
  intro hall
  exact ramsey_R33_gt_5 (hall gC5 gC5_sym)

-- neg_ctrl_15: Paley(41) is NOT (5,5)-free (unlike our Z_41 circulant gZ41!):
-- Explicit K_5 = [0, 1, 2, 10, 33] exists inside Paley(41)!
def dPaley41 : Nat → Bool := bitMem 1870503675702
def gPaley41 := CirculantAdj 41 dPaley41

theorem neg_ctrl_15_paley41_has_k5 :
    HasMonoClique gPaley41 (List.range 41) 5 5 := by
  left
  refine ⟨[0, 1, 2, 10, 33], by decide, ?_, rfl, ?_⟩
  · intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro u hu v hv hne
    simp at hu hv
    rcases hu with rfl | rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl | rfl <;>
      first | exact False.elim (hne rfl) | decide

end RamseySchurExtremal

-- Audit axioms of headline universal and exact theorems
#print axioms RamseySchurExtremal.erdos_szekeres_universal
#print axioms RamseySchurExtremal.ramsey_even_strict
#print axioms RamseySchurExtremal.ramsey_R33_exact_6
#print axioms RamseySchurExtremal.ramsey_R34_exact_9
#print axioms RamseySchurExtremal.ramsey_R44_gt_17
#print axioms RamseySchurExtremal.ramsey_R45_gt_24
#print axioms RamseySchurExtremal.ramsey_R55_gt_37
#print axioms RamseySchurExtremal.ramsey_R55_gt_41
#print axioms RamseySchurExtremal.schur_template_lift
#print axioms RamseySchurExtremal.schur_lower_exp
#print axioms RamseySchurExtremal.schur_S3_exact
#print axioms RamseySchurExtremal.schur_S4_ge_44
#print axioms RamseySchurExtremal.schur_S5_ge_133
#print axioms RamseySchurExtremal.schur_S5_ge_144
#print axioms RamseySchurExtremal.vdw_W23_exact_9
#print axioms RamseySchurExtremal.vdw_W25_gt_177
#print axioms RamseySchurExtremal.neg_ctrl_15_paley41_has_k5
