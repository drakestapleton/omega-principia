import Std

/- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
I model a ranked single-row intervention from tools/weight-intake
in omega-mv at 17a2c3f2d19081f730eb5e4018585891bdf8b320.
Panel and Intake reproduce the tool's proofs in one file. RouterReplay
links the guard to an explicit omitted row and proves a worst case
for arbitrary k. Numerical checks concern the recorded integers only.
-/

/- Deterministic rules used by the weight intake tool. The lane update is
   abstract, so these lemmas assume no associativity of floating point.
   They do not prove the compiler, numerical kernels, formats or file I/O. -/
namespace Panel
universe u v w
variable {A : Type u} {I : Type v}
abbrev Four (A : Type u) := A × A × A × A
def step (f : Nat → A → I → A) (a : Four A) (i : I) : Four A :=
  (f 0 a.1 i, f 1 a.2.1 i, f 2 a.2.2.1 i, f 3 a.2.2.2 i)

theorem ordered (f : Nat → A → I → A) (xs : List I) (s : Four A) :
    xs.foldl (step f) s =
      (xs.foldl (f 0) s.1, xs.foldl (f 1) s.2.1,
       xs.foldl (f 2) s.2.2.1, xs.foldl (f 3) s.2.2.2) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons, ih, step]

abbrev Bytes := List Nat
variable {B : Type w}
def reuse (run : Bytes → Bytes → A) (wOld xOld w x : Bytes) (prior : A) :=
  if wOld = w ∧ xOld = x then prior else run w x

theorem reuse_sound (run : Bytes → Bytes → A) (a b c d : Bytes) :
    reuse run a b c d (run a b) = run c d := by
  unfold reuse
  split
  next h => rw [h.1, h.2]
  next => rfl

theorem changed_input (run : Bytes → Bytes → A) (a b c d : Bytes) (old : A)
    (h : b ≠ d) : reuse run a b c d old = run c d := by simp [reuse, h]

theorem changed_shared (run : Bytes → Bytes → A) (a b c d : Bytes) (old : A)
    (h : a ≠ c) : reuse run a b c d old = run c d := by simp [reuse, h]

def revise (score : A → Bytes → B) (hidden : A) (old new : Bytes) (s : B) :=
  if old = new then s else score hidden new

theorem row_change_sound (score : A → Bytes → B) (h : A) (r t : Bytes) :
    revise score h r t (score h r) = score h t := by
  unfold revise
  split
  next he => rw [he]
  next => rfl

def partialRun (run : Bytes → Bytes → A) (score : A → Bytes → B)
    (a b c d r s : Bytes) (oldHidden : A) (oldScore : B) : B :=
  if a = c ∧ b = d then revise score oldHidden r s oldScore else score (run c d) s

theorem together (run : Bytes → Bytes → A) (score : A → Bytes → B)
    (a b c d r s : Bytes) :
    partialRun run score a b c d r s (run a b) (score (run a b) r) = score (run c d) s := by
  unfold partialRun
  split
  next h => rw [row_change_sound, h.1, h.2]
  next => rfl

theorem packed_lane (t j cols : Nat) (slot : t < 64) (size : cols ≤ 8192)
    (col : j < cols) : (t / 4 * 4) * cols + 4 * j + t % 4 < 524288 := by
  have h : t / 4 * 4 ≤ 60 := by omega
  have h' := Nat.mul_le_mul h size
  omega

theorem row_store (t i : Nat) (p : t < 64) (q : i < 49152) :
    t * 49152 + i < 3145728 := by omega

theorem partial_tail (n : Nat) (p : n ≤ 64) : (n + 3) / 4 ≤ 16 := by omega

theorem snapshot_entry (t : Nat) (p : t < 64) :
    t * 22536 + 4096 + 18440 ≤ 16777216 := by omega

theorem sign_bounds (e j : Nat) (p : e < 256) (q : j < 2048) :
    e * 4096 + 2 * j + 1 < 1048576 := by omega

theorem interval (off size used : Nat) (h : off ≤ size) (k : used ≤ size - off) :
    off + used ≤ size := by omega

inductive Action | emit | skip | conflict deriving DecidableEq

def delta (prior : Option Bytes) (row : Bytes) : Action :=
  match prior with
  | none => .emit
  | some x => if x = row then .skip else .conflict

theorem repeated (x : Bytes) : delta (some x) x = .skip := by simp [delta]
theorem conflict (x y : Bytes) (h : x ≠ y) : delta (some x) y = .conflict := by simp [delta, h]
theorem new_record (x : Bytes) : delta none x = .emit := by rfl

end Panel
#print axioms Panel.ordered
#print axioms Panel.reuse_sound
#print axioms Panel.changed_input
#print axioms Panel.changed_shared
#print axioms Panel.row_change_sound
#print axioms Panel.together
#print axioms Panel.packed_lane
#print axioms Panel.row_store
#print axioms Panel.partial_tail
#print axioms Panel.snapshot_entry
#print axioms Panel.sign_bounds
#print axioms Panel.interval
#print axioms Panel.repeated
#print axioms Panel.conflict
#print axioms Panel.new_record

/- Model for the intake tool. A score is an integer order label for a
   finite comparison. Equal labels represent equal scores. The model covers
   comparison decisions, fixed order folds and indexing. It assumes the
   supplied scores, the partition of unchanged and edited rows and the
   advertised bounds. It does not model IEEE rounding, the compiler or I/O. -/
namespace Intake
abbrev Row := Int × Nat
def beats (a b : Row) : Bool :=
  decide (a.1 > b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2))
def rank (xs : List Row) (x : Row) := (xs.filter (fun y => beats y x)).length
def above (xs : List Row) (h : Int) := (xs.filter (fun y => decide (y.1 > h))).length

theorem earlier_tie (z : Int) (i j : Nat) (h : i < j) : beats (z,i) (z,j) = true := by
  simp [beats, h]

theorem rank_append (xs ys : List Row) (x : Row) :
    rank (xs ++ ys) x = rank xs x + rank ys x := by
  simp [rank, List.filter_append]

theorem no_edited_ahead (xs : List Row) (x : Row) (h : Int)
    (low : ∀ y ∈ xs, y.1 ≤ h) (hi : x.1 > h) : rank xs x = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have ha := low a (by simp)
    have hs := ih (fun y hy => low y (by simp [hy]))
    have h1 : ¬ a.1 > x.1 := by omega
    have h2 : a.1 ≠ x.1 := by omega
    simpa [rank, beats, h1, h2] using hs

theorem leaders_ahead (xs : List Row) (x : Row) (h : Int)
    (hx : x.1 ≤ h) : above xs h ≤ rank xs x := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    by_cases ha : a.1 > h
    · have ht : a.1 > x.1 := by omega
      have yes : beats a x = true := by simp [beats, ht]
      simp only [above, rank, List.filter_cons, ha, decide_true, yes, ite_true,
        List.length_cons] at *
      omega
    · simp only [above, rank, List.filter_cons, ha, decide_false, Bool.false_eq_true,
        ite_false] at *
      split
      · exact Nat.le_succ_of_le ih
      · exact ih

/- wc_stable keeps nine strict leaders before the tested expert is omitted.
   At most one of those nine can be the omitted expert. The remaining eight
   suffice even when an intervention changes that expert's score. -/
theorem protected_cutoff (rest old next : List Row) (x : Row) (h : Int) (k : Nat)
    (window : k ≤ 8) (nine : 9 ≤ above rest h + 1)
    (a : ∀ y ∈ old, y.1 ≤ h) (b : ∀ y ∈ next, y.1 ≤ h) :
    rank (rest ++ old) x < k ↔ rank (rest ++ next) x < k := by
  rw [rank_append, rank_append]
  by_cases high : x.1 > h
  · rw [no_edited_ahead old x h a high, no_edited_ahead next x h b high]
  · have keep := leaders_ahead rest x h (by omega)
    omega

theorem outcome_unchanged (rest old next : List Row) (x y : Row) (h : Int) (k : Nat)
    (window : k ≤ 8) (nine : 9 ≤ above rest h + 1)
    (a : ∀ z ∈ old, z.1 ≤ h) (b : ∀ z ∈ next, z.1 ≤ h) :
    (decide (rank (rest ++ old) x < k) != decide (rank (rest ++ old) y < k)) =
    (decide (rank (rest ++ next) x < k) != decide (rank (rest ++ next) y < k)) := by
  have hx := propext (protected_cutoff rest old next x h k window nine a b)
  have hy := propext (protected_cutoff rest old next y h k window nine a b)
  simp only [hx, hy]

theorem resume_ordered {S A : Type} (step : S → A → S)
    (pre post : List A) (s : S) (edited : A) :
    (pre ++ edited :: post).foldl step s =
    post.foldl step (step (pre.foldl step s) edited) := by
  rw [List.foldl_append, List.foldl_cons]

theorem outside_stays_outside (prior suffix : List Row) (x : Row)
    (h : rank prior x ≥ 8) : rank (prior ++ suffix) x ≥ 8 := by
  rw [rank_append]
  omega

theorem bands (n r : Nat) (hlt : r < n) : (4*r) / n < 4 := by
  apply (Nat.div_lt_iff_lt_mul (by omega : 0 < n)).2
  omega

theorem scanned (n : Nat) (h : n ≤ 248320) : (n + 1023) / 1024 ≤ 243 := by omega

theorem score_slot (i j : Nat) (hi : i < 4) (hj : j < 248320) :
    i*248320 + j < 993280 := by omega

theorem decoded_fit (n : Nat) (h : n ≤ 4 * (8+1)) :
    1024 + n * 192 ≤ 8192 := by omega

theorem full_hit_buffer (n : Nat) (h : n ≤ 1048576) :
    64*256 + n ≤ 1064960 := by omega

theorem address (r j : Nat) (hr : r < 248320) (hj : j < 2048) :
    r * 4096 + 2*j + 1 < 1017118720 := by omega

theorem nine_necessary :
    ((7 + 0 : Nat) < 8) ∧ ¬((7 + 1 : Nat) < 8) := by decide

end Intake
#print axioms Intake.earlier_tie
#print axioms Intake.rank_append
#print axioms Intake.no_edited_ahead
#print axioms Intake.leaders_ahead
#print axioms Intake.protected_cutoff
#print axioms Intake.outcome_unchanged
#print axioms Intake.resume_ordered
#print axioms Intake.outside_stays_outside
#print axioms Intake.bands
#print axioms Intake.scanned
#print axioms Intake.score_slot
#print axioms Intake.decoded_fit
#print axioms Intake.full_hit_buffer
#print axioms Intake.address
#print axioms Intake.nine_necessary

/- A single intervention replaces one score on unchanged bytes. Scores
   are order labels. The two edited populations represent separate audits
   of a saved panel and of a replacement router. A strict common ceiling
   h bounds the changed rows in both versions. No IEEE model is assumed. -/
namespace RouterReplay
open Intake

theorem remove_one (a b : List Row) (s : Row) (h : Int) :
    above (a ++ s :: b) h ≤ above (a ++ b) h + 1 := by
  simp only [above, List.filter_append, List.filter_cons, List.length_append]
  split <;> simp <;> omega

theorem guard (a b old newer : List Row) (saved probe : Row) (h : Int) (k : Nat)
    (target : k ≤ 8) (top : 9 ≤ above (a ++ saved :: b) h)
    (lo : ∀ r ∈ old, r.1 ≤ h) (ln : ∀ r ∈ newer, r.1 ≤ h) :
    (decide (rank (a ++ b ++ old) saved < k) != decide (rank (a ++ b ++ old) probe < k)) =
    (decide (rank (a ++ b ++ newer) saved < k) != decide (rank (a ++ b ++ newer) probe < k)) := by
  apply outcome_unchanged (a ++ b) old newer saved probe h k target _ lo ln
  exact Nat.le_trans top (remove_one a b saved h)

/- Precisely k strict leaders do not suffice in the worst case. The
   tested row can be a leader. After removing it, place its replacement
   below the k-1 survivors and straddle its score with a changed row. -/
theorem sharp (rest : List Row) (k : Nat)
    (size : rest.length + 1 = k) (high : ∀ r ∈ rest, r.1 > 1) :
    above (rest ++ [(2,0)]) 1 = k ∧
    rank (rest ++ [(-1,1)]) (0,0) < k ∧
    ¬ rank (rest ++ [(1,1)]) (0,0) < k := by
  have hk : above rest 1 = rest.length := by
    unfold above
    rw [List.filter_eq_self.mpr (fun r hr => by simp [high r hr])]
  have h0 : rank rest (0,0) = rest.length := by
    unfold rank
    rw [List.filter_eq_self.mpr (fun r hr => by
      have hi : r.1 > 0 := by have := high r hr; omega
      simp [beats, hi])]
  have h1 : above (rest ++ [(2,0)]) 1 = above rest 1 + 1 := by
    simp [above, List.filter_append]
  rw [h1, hk, rank_append, rank_append, h0]
  have m : rank [(-1,1)] (0,0) = 0 := by decide
  have p : rank [(1,1)] (0,0) = 1 := by decide
  rw [m,p]
  omega

def seven : List Row := [(9,2),(8,3),(7,4),(6,5),(5,6),(4,7),(3,8)]
theorem neg_ctrl_eight :
    above (seven ++ [(2,0)]) 1 = 8 ∧
    rank (seven ++ [(-1,1)]) (0,0) < 8 ∧
    ¬ rank (seven ++ [(1,1)]) (0,0) < 8 := by
  apply sharp
  · rfl
  · intro r hr
    simp [seven] at hr
    rcases hr with h|h|h|h|h|h|h <;> rw [h] <;> decide

theorem neg_ctrl_tied : rank [(1,0)] (1,1) ≠ rank [(1,2)] (1,1) := by decide
theorem neg_ctrl_omit : rank [(3,0)] (1,1) ≠ rank ([] : List Row) (1,1) := by decide
theorem neg_ctrl_unsigned : (2 : Int) - 2 * 2 ≠ 2 := by decide
theorem neg_ctrl_union : (3226 + 66584 : Nat) ≠ 69689 := by decide

theorem two_product (pre term suffix : Int) :
    pre - term + suffix = (pre + term + suffix) - 2 * term := by omega
theorem sign_totals :
    64 * (256 * 2048) = (33554432 : Nat) ∧
    3226 + 66584 = (69689 + 121 : Nat) := by decide
theorem spin_site :
    46303800 + 2 * (2048 * 13 + 43) + 1 = (46357135 : Nat) := by decide
theorem different_panels :
    (0 : Nat) < 243 ∧ 243 < 363 ∧ 363 ≤ 512 ∧
    (120 : Nat) + 341 = 363 + 98 ∧ (132 : Nat) + 242 = 243 + 131 := by decide
theorem retrieval_counts :
    (20 : Nat) > 16 + 2 ∧ (19 : Nat) > 14 ∧ (14 : Nat) > 4 + 7 ∧
    (4 : Nat) > 3 ∧ (179819098 : Int) > 176622434 := by decide

#print axioms remove_one
#print axioms guard
#print axioms sharp
#print axioms neg_ctrl_eight
#print axioms neg_ctrl_tied
#print axioms neg_ctrl_omit
#print axioms neg_ctrl_unsigned
#print axioms neg_ctrl_union
#print axioms two_product
#print axioms sign_totals
#print axioms spin_site
#print axioms different_panels
#print axioms retrieval_counts
end RouterReplay
