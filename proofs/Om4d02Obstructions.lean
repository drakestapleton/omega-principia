/-
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

The oriented equality tested by dc_residuals is Fits. A signed walk step
uses the stored edge in the forward or reverse direction. Edges have their
own indices, so parallel and opposite records are distinct. Walk's last two
indices are the integer gain sum and the number of traversals. The shortest
walk bound is a certificate test independent of the search procedure.
The sign-table counts follow the binary order +++, ++-, +-+, +--, -++,
-+-, --+, ---. This model abstracts from serialization, machine arithmetic
and search implementation. It does not assign truth to recorded claims.
-/
import Std

namespace Om4d02

structure Arc (V : Type) where
  src : V
  dst : V
  gain : Int

variable {V I : Type}

def Fits (p : V → Int) (a : Arc V) : Prop :=
  ∃ k : Int, p a.dst = p a.src + a.gain + 4 * k

def Except (e : I → Arc V) (r : I) (p : V → Int) : Prop :=
  ∀ i, i ≠ r → Fits p (e i)

inductive Walk (e : I → Arc V) (allowed : I → Prop) :
    V → V → Int → Nat → Prop where
  | stay (v : V) : Walk e allowed v v 0 0
  | go (i : I) (use : allowed i) :
      Walk e allowed (e i).src (e i).dst (e i).gain 1
  | rev {u v s n} : Walk e allowed u v s n → Walk e allowed v u (-s) n
  | join {u v w s t n m} : Walk e allowed u v s n → Walk e allowed v w t m →
      Walk e allowed u w (s + t) (n + m)

variable {e : I → Arc V} {allowed : I → Prop} {p : V → Int} {u v : V}
  {s : Int} {n : Nat} {r i : I}

theorem telescope (path : Walk e allowed u v s n)
    (ok : ∀ j, allowed j → Fits p (e j)) :
    ∃ k : Int, p v = p u + s + 4 * k := by
  induction path with
  | stay => exact ⟨0, by omega⟩
  | go j yes => exact ok j yes
  | rev _ ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨-k, by omega⟩
  | join _ _ ih1 ih2 =>
      obtain ⟨j, hj⟩ := ih1
      obtain ⟨k, hk⟩ := ih2
      exact ⟨j + k, by omega⟩

theorem obstruction (path : Walk e allowed u u s n) (nz : s % 4 ≠ 0) :
    ¬ ∃ q, ∀ j, allowed j → Fits q (e j) := by
  rintro ⟨q, hq⟩
  obtain ⟨k, hk⟩ := telescope path hq
  omega

/-- Existence of an inconsistency and a labelling after one omission give
    matching lower and upper bounds without an optimization assumption. -/
theorem one_omission (path : Walk e (fun _ => True) u u s n)
    (nz : s % 4 ≠ 0) (ok : Except e r p) :
    (¬ ∃ q, ∀ j, Fits q (e j)) ∧ ∃ j q, Except e j q := by
  refine ⟨?_, r, p, ok⟩
  rintro ⟨q, hq⟩
  exact obstruction path nz ⟨q, fun j _ => hq j⟩

def Linked (e : I → Arc V) (r i : I) (v : V) : Prop :=
  ∃ t m, Walk e (fun j => j ≠ r ∧ j ≠ i) (e r).dst v t m

/-- For a known bad record r and a potential fitting every other record,
    a different omission i works exactly when the remaining good graph
    separates the ends of r. Connectivity here is undirected. -/
theorem repair_iff_cut (ok : Except e r p) (bad : ¬ Fits p (e r)) (different : i ≠ r) :
    (∃ q, Except e i q) ↔ ¬ Linked e r i (e r).src := by
  constructor
  · rintro ⟨q, hq⟩ ⟨t, m, path⟩
    obtain ⟨k, hk⟩ := telescope (p := p) path (fun j h => ok j h.1)
    obtain ⟨l, hl⟩ := telescope (p := q) path (fun j h => hq j h.2)
    obtain ⟨z, hz⟩ := hq r (Ne.symm different)
    exact bad ⟨z + l - k, by omega⟩
  · intro cut
    classical
    let shift := p (e r).src + (e r).gain - p (e r).dst
    let q := fun w => if Linked e r i w then p w + shift else p w
    refine ⟨q, ?_⟩
    intro j ji
    by_cases jr : j = r
    · subst j
      have root : Linked e r i (e r).dst := ⟨0, 0, .stay _⟩
      exact ⟨0, by simp [q, root, cut, shift] <;> omega⟩
    · have leg : Walk e (fun l => l ≠ r ∧ l ≠ i) (e j).src (e j).dst (e j).gain 1 :=
        .go j ⟨jr, ji⟩
      have across : Linked e r i (e j).src ↔ Linked e r i (e j).dst := by
        constructor
        · rintro ⟨t, m, path⟩
          exact ⟨_, _, .join path leg⟩
        · rintro ⟨t, m, path⟩
          exact ⟨_, _, .join path (.rev leg)⟩
      obtain ⟨k, hk⟩ := ok j jr
      refine ⟨k, ?_⟩
      dsimp [q]
      rw [across]
      split <;> omega

/-- h may change by at most one along any good edge. It need not be an
    exact distance function. D is the defect and L the oriented height
    gap plus one. c counts net forward traversals of r. -/
theorem walk_certificate (path : Walk e allowed u v s n)
    (ok : Except e r p) (h : V → Int)
    (lip : ∀ j, j ≠ r → -1 ≤ h (e j).dst - h (e j).src ∧ h (e j).dst - h (e j).src ≤ 1)
    (D L : Int) (defect : D = p (e r).dst - p (e r).src - (e r).gain)
    (gap : L = h (e r).dst - h (e r).src + 1) :
    ∃ k c : Int, p v = p u + s + 4 * k + c * D ∧
      c * L - n ≤ h v - h u ∧ h v - h u ≤ c * L + n := by
  induction path with
  | stay => exact ⟨0, 0, by simp⟩
  | go j _ =>
      by_cases eqr : j = r
      · subst j
        exact ⟨0, 1, by simp only [Int.one_mul]; omega⟩
      · obtain ⟨k, hk⟩ := ok j eqr
        have step := lip j eqr
        exact ⟨k, 0, by simp only [Int.zero_mul]; omega⟩
  | rev _ ih =>
      obtain ⟨k, c, hk, lo, hi⟩ := ih
      refine ⟨-k, -c, ?_⟩
      simp only [Int.neg_mul]
      omega
  | join _ _ ih1 ih2 =>
      obtain ⟨j, a, hj, lo1, hi1⟩ := ih1
      obtain ⟨k, b, hk, lo2, hi2⟩ := ih2
      refine ⟨j + k, a + b, ?_⟩
      simp only [Int.add_mul]
      omega

/-- Any nonzero closed walk has at least this many steps, including
    walks with repetitions, backtracks, parallel arcs or self loops. -/
theorem length_lower (path : Walk e allowed u u s n)
    (nz : s % 4 ≠ 0) (ok : Except e r p) (h : V → Int)
    (lip : ∀ j, j ≠ r → -1 ≤ h (e j).dst - h (e j).src ∧ h (e j).dst - h (e j).src ≤ 1) :
    h (e r).dst - h (e r).src + 1 ≤ (n : Int) := by
  let L := h (e r).dst - h (e r).src + 1
  obtain ⟨k, c, eqn, lo, hi⟩ := walk_certificate path ok h lip _ L rfl rfl
  have nonzero : c ≠ 0 := by
    intro z
    rw [z, Int.zero_mul] at eqn
    omega
  change L ≤ (n : Int)
  by_cases pos : 0 ≤ L
  · rcases Int.lt_or_gt_of_ne nonzero with neg | plus
    · have le := Int.mul_le_mul_of_nonneg_right (show c ≤ -1 by omega) pos
      rw [Int.neg_mul, Int.one_mul] at le
      omega
    · have le := Int.mul_le_mul_of_nonneg_right (show 1 ≤ c by omega) pos
      rw [Int.one_mul] at le
      omega
  · omega

/- The public specimen. Subtract one from each TSV edge index and number
   a through j from zero. The last seven records reverse links 3 to 9. -/
def ring (j : Fin 17) : Arc Nat :=
  if j.val < 9 then ⟨j.val, j.val + 1, 0⟩
  else if j.val = 9 then ⟨9, 0, 2⟩
  else ⟨j.val - 7, j.val - 8, 0⟩

theorem ring_flat_after : Except ring 9 (fun _ => 0) := by
  intro j hj
  have h : j.val ≠ 9 := fun eq => hj (Fin.ext eq)
  refine ⟨0, ?_⟩
  simp [ring, h]
  split <;> rfl

theorem ring_bad : ¬ Fits (fun _ => 0) (ring 9) := by
  rintro ⟨k, hk⟩
  change (0 : Int) = 0 + 2 + 4 * k at hk
  omega

theorem ring_length {start : Nat} (path : Walk ring (fun _ => True) start start s n)
    (nz : s % 4 ≠ 0) : 10 ≤ n := by
  let h := fun w : Nat => -(w : Int)
  have lip : ∀ j : Fin 17, j ≠ 9 →
      -1 ≤ h (ring j).dst - h (ring j).src ∧ h (ring j).dst - h (ring j).src ≤ 1 := by
    intro j hj
    have ne : j.val ≠ 9 := fun eq => hj (Fin.ext eq)
    simp [h, ring, ne]
    split <;> dsimp <;> omega
  have len := length_lower path nz ring_flat_after h lip
  change (0 : Int) - (-9) + 1 ≤ (n : Int) at len
  omega

theorem first_nine {use : Fin 17 → Prop}
    (step : ∀ j : Nat, j < 9 → Walk ring use j (j+1) 0 1) :
    Walk ring use 0 9 0 9 := by
  have pre : ∀ m : Nat, m ≤ 9 → Walk ring use 0 m 0 m := by
    intro m
    induction m with
    | zero => exact fun _ => .stay _
    | succ m ih =>
        intro h
        exact .join (ih (by omega)) (step m (by omega))
  exact pre 9 (by decide)

theorem forward_step {use : Fin 17 → Prop} (j : Nat) (hj : j < 9)
    (h : use ⟨j, by omega⟩) : Walk ring use j (j+1) 0 1 := by
  simpa [ring, hj] using Walk.go (e := ring) (allowed := use) ⟨j, by omega⟩ h

theorem ring_witness : Walk ring (fun _ => True) 0 0 2 10 := by
  have path : Walk ring (fun _ => True) 0 9 0 9 :=
    first_nine (fun j hj => forward_step j hj trivial)
  have endLeg : Walk ring (fun _ => True) 9 0 2 1 := .go 9 trivial
  exact .join path endLeg

theorem ring_exact :
    (¬ ∃ q, ∀ j, Fits q (ring j)) ∧ ∃ j q, Except ring j q :=
  one_omission ring_witness (by decide) ring_flat_after

theorem ring_repairs (i : Fin 17) :
    (∃ q, Except ring i q) ↔ i = 0 ∨ i = 1 ∨ i = 9 := by
  constructor
  · intro solution
    by_cases eq9 : i = 9
    · exact Or.inr (Or.inr eq9)
    by_cases eq0 : i = 0
    · exact Or.inl eq0
    by_cases eq1 : i = 1
    · exact Or.inr (Or.inl eq1)
    exfalso
    apply (repair_iff_cut ring_flat_after ring_bad eq9).mp solution
    let use := fun j : Fin 17 => j ≠ 9 ∧ j ≠ i
    change ∃ t m, Walk ring use 0 9 t m
    refine ⟨0, 9, first_nine ?_⟩
    intro j hj
    have h0 : i.val ≠ 0 := fun eq => eq0 (Fin.ext eq)
    have h1 : i.val ≠ 1 := fun eq => eq1 (Fin.ext eq)
    by_cases skip : j = i.val
    · have leg := Walk.go (e := ring) (allowed := use) ⟨j+8, by omega⟩ (by
        dsimp [use]
        constructor <;> intro eq <;> have he := congrArg Fin.val eq <;> simp at he <;> omega)
      have back : Walk ring use (j+1) j 0 1 := by
        simpa [ring, show ¬ j + 8 < 9 by omega, show j + 8 ≠ 9 by omega,
          show j + 8 - 7 = j + 1 by omega] using leg
      exact .rev back
    · apply forward_step j hj
      dsimp [use]
      constructor <;> intro eq <;> have he := congrArg Fin.val eq <;> simp at he <;> omega
  · rintro (rfl | rfl | rfl)
    · refine ⟨fun w => if w = 0 then 2 else 0, ?_⟩
      intro j ne
      have h : j.val ≠ 0 := fun eq => ne (Fin.ext eq)
      refine ⟨0, ?_⟩
      simp only [ring]
      split
      · simp only
        split <;> try split
        all_goals omega
      · split
        · decide
        · simp only
          split <;> try split
          all_goals omega
    · refine ⟨fun w => if w < 2 then 2 else 0, ?_⟩
      intro j ne
      have h : j.val ≠ 1 := fun eq => ne (Fin.ext eq)
      refine ⟨0, ?_⟩
      simp only [ring]
      split
      · simp only
        split <;> try split
        all_goals omega
      · split
        · decide
        · simp only
          split <;> try split
          all_goals omega
    · exact ⟨_, ring_flat_after⟩

theorem ring_measured : ∃ q, ∀ j : Fin 17, 2 ≤ j.val → Fits q (ring j) := by
  obtain ⟨q, hq⟩ := (ring_repairs 0).mpr (Or.inl rfl)
  refine ⟨q, fun j hj => hq j ?_⟩
  intro eq
  subst j
  exact absurd hj (by decide)

/- The separate ternary experiment. Counts of ordered rows, grouped
   into eight sign cells. Balance and orthogonality mean exactly the
   following six equalities. -/
def Margins (a b c d e f g h : Nat) : Prop :=
  a+b+c+d = e+f+g+h ∧ a+b+e+f = c+d+g+h ∧ a+c+e+g = b+d+f+h ∧
  a+b+g+h = c+d+e+f ∧ a+c+f+h = b+d+e+g ∧ a+d+e+h = b+c+f+g

variable {a b c d f g x y : Nat}

theorem parity_cells :
    Margins a b c d x f g y ↔ d = a ∧ f = a ∧ g = a ∧ c = b ∧ x = b ∧ y = b := by
  unfold Margins
  omega

theorem parity_total (h : Margins a b c d x f g y) :
    a+b+c+d+x+f+g+y = 4*(a+b) ∧
    (a : Int)+d+f+g-b-c-x-y = 4*((a : Int)-b) := by
  have cells := parity_cells.mp h
  omega

theorem parity_minimum (h : Margins a b c d x f g y)
    (positive : 0 < a+b+c+d+x+f+g+y) : 4 ≤ a+b+c+d+x+f+g+y := by
  have total := parity_total h
  omega

theorem parity_four (h : Margins a b c d x f g y)
    (four : a+b+c+d+x+f+g+y = 4) :
    (a : Int)+d+f+g-b-c-x-y = 4 ∨ (a : Int)+d+f+g-b-c-x-y = -4 := by
  have total := parity_total h
  omega

theorem neg_ctrl_pair_determination :
    Margins 1 0 0 1 0 1 1 0 ∧ Margins 0 1 1 0 1 0 0 1 ∧
    4*((1 : Int)-0) ≠ 4*((0 : Int)-1) := by
  unfold Margins
  decide

theorem neg_ctrl_overgeneralize :
    Margins 1 1 1 1 1 1 1 1 ∧ 4*((1 : Int)-1) = 0 := by
  unfold Margins
  decide

theorem neg_ctrl_short_scan :
    (∀ u' t m, Walk ring (fun _ => True) u' u' t m → m ≤ 4 → t % 4 = 0) ∧
    (¬ ∃ q, ∀ j, Fits q (ring j)) := by
  refine ⟨?_, ring_exact.1⟩
  intro start t m path small
  by_cases nz : t % 4 = 0
  · exact nz
  have bound := ring_length path nz
  omega

theorem neg_ctrl_any_edge : ¬ ∃ q, Except ring 2 q := by
  rw [ring_repairs]
  decide

#print axioms telescope
#print axioms obstruction
#print axioms one_omission
#print axioms repair_iff_cut
#print axioms walk_certificate
#print axioms length_lower
#print axioms ring_flat_after
#print axioms ring_bad
#print axioms ring_length
#print axioms first_nine
#print axioms forward_step
#print axioms ring_witness
#print axioms ring_exact
#print axioms ring_repairs
#print axioms ring_measured
#print axioms parity_cells
#print axioms parity_total
#print axioms parity_minimum
#print axioms parity_four
#print axioms neg_ctrl_pair_determination
#print axioms neg_ctrl_overgeneralize
#print axioms neg_ctrl_short_scan
#print axioms neg_ctrl_any_edge

end Om4d02
