/-
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
Artisan A9 over mathematical integers. All finite trees are allowed.
-/
namespace ArtisanProbes

structure Point where
  x : Int
  y : Int
deriving DecidableEq, Repr

def h (x : Int) : Int := (max x 0 + 1) / 2

def a (p : Point) : Point := ⟨min p.x 0, p.y - h p.x⟩
def b (p : Point) : Point := ⟨p.x - h p.y, min p.y 0⟩
def target (p : Point) := b (a p)
def join (p q r : Point) : Point := ⟨q.x + r.x - p.x, q.y + r.y - p.y⟩

inductive Program where
  | skip | first | second
  | seq (l r : Program)
  | par (l r : Program)
deriving Repr

open Program

def run : Program → Point → Point
  | skip, p => p
  | first, p => a p
  | second, p => b p
  | seq f g, p => run g (run f p)
  | par f g, p => join p (run f p) (run g p)

def cost : Program → Nat
  | skip => 0
  | first | second => 1
  | seq f g | par f g => cost f + cost g

def win := seq first second
def Identifies (p : Point) : Prop :=
  ∀ e, run e p = target p → ∀ q, run e q = target q

theorem point_eq {p q : Point} (hx : p.x = q.x) (hy : p.y = q.y) : p = q := by
  cases p; cases q; congr

theorem half_nonneg (x : Int) : 0 ≤ h x := by unfold h; omega
theorem half_zero {x : Int} (hx : x ≤ 0) : h x = 0 := by unfold h; omega
theorem half_pos {x : Int} (hx : 0 < x) : 0 < h x := by unfold h; omega
theorem half_lt {x : Int} (hx : 2 ≤ x) : h x < x := by unfold h; omega
theorem a_on_left {p : Point} (hx : p.x ≤ 0) : a p = p := by
  apply point_eq <;> simp only [a, h] <;> omega
theorem b_on_bottom {p : Point} (hy : p.y ≤ 0) : b p = p := by
  apply point_eq <;> simp only [b, h] <;> omega

theorem join_left (p q : Point) : join p p q = q := by
  apply point_eq <;> simp only [join] <;> omega
theorem join_right (p q : Point) : join p q p = q := by
  apply point_eq <;> simp only [join] <;> omega

theorem decreases (e : Program) (p : Point) :
    (run e p).x ≤ p.x ∧ (run e p).y ≤ p.y := by
  induction e generalizing p with
  | skip => simp [run]
  | first => have := half_nonneg p.x; simp only [run, a]; omega
  | second => have := half_nonneg p.y; simp only [run, b]; omega
  | seq f g ih ig =>
    have h₁ := ih p
    have h₂ := ig (run f p)
    simp only [run]; omega
  | par f g ih ig =>
    have h₁ := ih p
    have h₂ := ig p
    simp only [run, join]; omega

theorem fixed (e : Program) {p : Point} (hx : p.x ≤ 0) (hy : p.y ≤ 0) :
    run e p = p := by
  induction e with
  | skip => rfl
  | first => exact a_on_left hx
  | second => exact b_on_bottom hy
  | seq f g ih ig => simp only [run, ih, ig]
  | par f g ih ig => simp only [run, ih, ig, join_left]

theorem target_fixed (e : Program) (p : Point) :
    run e (target p) = target p := by
  apply fixed e
  · have := half_nonneg (p.y - h p.x)
    simp only [target, b, a]; omega
  · simp only [target, b, a]; omega

theorem bottom_stable (e : Program) {p : Point} (hy : p.y = 0)
    (hs : 0 ≤ (run e p).y) : run e p = p := by
  induction e generalizing p with
  | skip => rfl
  | first =>
    apply a_on_left
    simp only [run, a, h] at hs
    omega
  | second => exact b_on_bottom (by omega)
  | seq f g ih ig =>
    simp only [run] at *
    have eq := ih hy (Int.le_trans hs (decreases g _).2)
    rw [eq] at hs ⊢
    exact ig hy hs
  | par f g ih ig =>
    have h₁ := decreases f p
    have h₂ := decreases g p
    simp only [run, join] at hs
    rw [run, ih hy (by omega), ig hy (by omega), join_left]

def IdentityLeft (e : Program) := ∀ p : Point, p.x ≤ 0 → run e p = p
def SecondLeft (e : Program) := ∀ p : Point, p.x ≤ 0 → run e p = b p

theorem left_step (e : Program) {p : Point} (hx : p.x ≤ 0) (hy : 0 < p.y)
    (hs : 0 ≤ (run e p).y) : IdentityLeft e ∨ SecondLeft e := by
  induction e generalizing p with
  | skip => exact .inl (fun _ _ => rfl)
  | first => exact .inl (fun _ hq => a_on_left hq)
  | second => exact .inr (fun _ _ => rfl)
  | seq f g ih ig =>
    rw [run] at hs
    rcases ih hx hy (Int.le_trans hs (decreases g _).2) with hf | hf
    · rw [hf p hx] at hs
      rcases ig hx hy hs with hg | hg
      · left; intro q hq; rw [run, hf q hq, hg q hq]
      · right; intro q hq; rw [run, hf q hq, hg q hq]
    · right; intro q hq
      rw [run, hf q hq]
      have := half_nonneg q.y
      apply fixed <;> simp only [b] <;> omega
  | par f g ih ig =>
    have h₁ := decreases f p
    have h₂ := decreases g p
    simp only [run, join] at hs
    rcases ih hx hy (by omega) with hf | hf <;>
      rcases ig hx hy (by omega) with hg | hg
    · left; intro q hq; rw [run, hf q hq, hg q hq, join_left]
    · right; intro q hq; rw [run, hf q hq, hg q hq, join_left]
    · right; intro q hq; rw [run, hf q hq, hg q hq, join_right]
    · rw [hf p hx, hg p hx] at hs
      simp only [b] at hs; omega

def Same (e : Program) (u : Point → Point) := ∀ p, run e p = u p

def Eligible (p : Point) := 2 ≤ p.x ∧ h p.x < p.y

def Below (p q : Point) :=
  q.x ≤ 0 ∧ q.x < h q.y - h (p.y - h p.x)

theorem below_preserved (p q : Point) (e : Program) (hq : Below p q)
    (hs : 0 ≤ (run e q).y) : Below p (run e q) := by
  rcases hq with ⟨hx, hd⟩
  by_cases hy : 0 < q.y
  · rcases left_step e hx hy hs with hf | hf
    · rw [hf q hx]; exact ⟨hx, hd⟩
    · rw [hf q hx]
      have := half_nonneg q.y
      have hm : min q.y 0 = 0 := by omega
      simp only [Below, b, hm, half_zero (Int.le_refl 0)]
      omega
  · rw [fixed e hx (by omega)]; exact ⟨hx, hd⟩

def AtMost (p q : Point) :=
  q.x ≤ 0 ∧ q.x ≤ h q.y - h (p.y - h p.x)

theorem par_below {p q r : Point} (hp : Eligible p) (hq : AtMost p q)
    (hr : AtMost p r)
    (hs : 0 ≤ (join p q r).y) : Below p (join p q r) := by
  simp only [Eligible, AtMost, Below, join, h] at *
  omega

def Shape (p : Point) (e : Program) :=
  Same e id ∨ Same e a ∨ run e p = b p ∨ Same e target ∨ Below p (run e p)

theorem shape_transfer {p : Point} {f g : Program}
    (he : ∀ q, run f q = run g q) (hg : Shape p g) : Shape p f := by
  simp only [Shape, Same, he]; exact hg

theorem within {p : Point} {e : Program} (hp : Eligible p) (hs : Shape p e) :
    Same e id ∨ AtMost p (run e p) ∨ (run e p).y = 0 := by
  rcases hs with hi | ha | hb | ht | hd
  · exact .inl hi
  · right; left; rw [ha]; simp [AtMost, a]; omega
  · right; right; rw [hb]
    simp only [Eligible, b, h] at *; omega
  · right; right; rw [ht]
    simp only [Eligible, target, a, b] at *; omega
  · exact .inr (.inl ⟨hd.1, Int.le_of_lt hd.2⟩)

theorem strict_y (e : Program) {p : Point} (hp : Eligible p) :
    Same e id ∨ (run e p).y < p.y := by
  induction e with
  | skip => exact .inl (fun _ => rfl)
  | first => right; simp only [Eligible, run, a, h] at *; omega
  | second => right; simp only [Eligible, run, b, h] at *; omega
  | seq f g ih ig =>
    rcases ih with hf | hf
    · rcases ig with hg | hg
      · left; intro q; rw [run, hf]; exact hg _
      · right; rw [run, hf]; exact hg
    · right; rw [run]; exact Int.lt_of_le_of_lt (decreases g _).2 hf
  | par f g ih ig =>
    have h₁ := decreases f p
    have h₂ := decreases g p
    rcases ih with hf | hf
    · rcases ig with hg | hg
      · left; intro q; rw [run, hf, hg, id_eq, join_left]
      · right; simp only [run, join]; omega
    · right; simp only [run, join]; omega

theorem classify (e : Program) {p : Point} (hp : Eligible p)
    (hs : 0 ≤ (run e p).y) : Shape p e := by
  induction e with
  | skip => exact .inl (fun _ => rfl)
  | first => exact .inr (.inl (fun _ => rfl))
  | second => exact .inr (.inr (.inl rfl))
  | seq f g ih ig =>
    rw [run] at hs
    rcases ih (Int.le_trans hs (decreases g _).2) with hi | ha | hb | ht | hd
    · rw [hi, id_eq] at hs
      exact shape_transfer (fun q => by rw [run, hi q, id_eq]) (ig hs)
    · rw [ha] at hs
      have hx : (a p).x ≤ 0 := by simp only [a]; omega
      have hy : 0 < (a p).y := by simp only [a, Eligible] at *; omega
      rcases left_step g hx hy hs with hg | hg
      · right; left; intro q; rw [run, ha, hg (a q) (by simp only [a]; omega)]
      · right; right; right; left; intro q
        rw [run, ha, hg (a q) (by simp only [a]; omega)]; rfl
    · right; right; left
      rw [hb] at hs
      rw [run, hb]
      apply bottom_stable g _ hs
      simp only [b, Eligible, h] at hp ⊢; omega
    · right; right; right; left
      intro q
      rw [run, ht, target_fixed]
    · right; right; right; right
      rw [run]; exact below_preserved p _ g hd hs
  | par f g ih ig =>
    have h₁ := decreases f p
    have h₂ := decreases g p
    simp only [run, join] at hs
    have h₃ := ih (by omega)
    have h₄ := ig (by omega)
    have left_id : Same f id → Shape p (par f g) := by
      intro hi
      exact shape_transfer (fun q => by rw [run, hi, id_eq, join_left]) h₄
    have right_id : Same g id → Shape p (par f g) := by
      intro hi
      exact shape_transfer (fun q => by rw [run, hi, id_eq, join_right]) h₃
    rcases strict_y f hp with hf | hf
    · exact left_id hf
    rcases strict_y g hp with hg | hg
    · exact right_id hg
    rcases within hp h₃ with hfi | l | hz
    · exact left_id hfi
    · rcases within hp h₄ with hgi | r | hy
      · exact right_id hgi
      · right; right; right; right; rw [run]; exact par_below hp l r hs
      · omega
    · omega

theorem sufficient {p : Point} (hp : Eligible p) : Identifies p := by
  intro e he
  have hz : (target p).y = 0 := by
    simp only [Eligible, target, b, a] at hp ⊢; omega
  have ht : (target p).x = -h (p.y - h p.x) := by
    simp only [Eligible, target, b, a] at hp ⊢; omega
  rcases classify e hp (by rw [he, hz]; omega) with hi | ha | hb | ht' | hd
  · rw [hi, id_eq] at he
    have := congrArg Point.y he
    simp only [Eligible, h] at hp; omega
  · rw [ha] at he
    have := congrArg Point.y he
    simp only [Eligible, a] at hp this; omega
  · rw [he] at hb
    have hh := congrArg Point.x hb
    simp only [b, Eligible, h] at hh hp ht; omega
  · exact ht'
  · rw [he] at hd
    have HH := hd.2
    rw [ht, hz, half_zero (Int.le_refl 0)] at HH
    omega

def doubled := seq (par first first) second

theorem obstruction {p q : Point} {e : Program} (hp : run e p = target p)
    (hq : run e q ≠ target q) : ¬Identifies p :=
  fun pick => hq (pick e hp q)

theorem necessary {p : Point} (pick : Identifies p) : Eligible p := by
  have hx : 0 < p.x := by
    apply Decidable.byContradiction; intro hh
    have hz : p.x ≤ 0 := by omega
    apply obstruction (p := p) (q := ⟨2,2⟩) (e := second) _ (by decide) pick
    rw [run, target, a_on_left hz]
  have hy : h p.x < p.y := by
    apply Decidable.byContradiction; intro hh
    apply obstruction (p := p) (q := ⟨2,2⟩) (e := first) _ (by decide) pick
    rw [run, target, b_on_bottom (p := a p) (by simp only [a]; omega)]
  refine ⟨?_,hy⟩
  apply Decidable.byContradiction; intro hh
  have hone : p.x = 1 := by omega
  by_cases hodd : p.y % 2 = 1
  · apply obstruction (p := p) (q := ⟨2,2⟩) (e := second) _ (by decide) pick
    apply point_eq <;> simp only [run, target, a, b, h] at * <;> omega
  · apply obstruction (p := p) (q := ⟨2,2⟩) (e := doubled) _ (by decide) pick
    apply point_eq <;> simp only [doubled, run, target, join, a, b, h] at * <;> omega

theorem one_probe_iff (p : Point) :
    Identifies p ↔ 2 ≤ p.x ∧ h p.x < p.y :=
  ⟨necessary, sufficient⟩

theorem public_probe : Identifies ⟨2,2⟩ :=
  sufficient (by unfold Eligible h; decide)

theorem exact_on_panel (obs : List Point) (hp : (⟨2,2⟩ : Point) ∈ obs)
    (e : Program) (he : ∀ p ∈ obs, run e p = target p) : Same e target :=
  public_probe e (he _ hp)

theorem neg_ctrl_small_x : ¬ Identifies ⟨1,2⟩ :=
  obstruction (q := ⟨2,2⟩) (e := doubled) (by decide) (by decide)
theorem neg_ctrl_rounding : ¬ Identifies ⟨1,3⟩ :=
  obstruction (q := ⟨2,2⟩) (e := second) (by decide) (by decide)
theorem neg_ctrl_shadow : ¬ Identifies ⟨3,2⟩ :=
  obstruction (q := ⟨2,2⟩) (e := first) (by decide) (by decide)
theorem neg_ctrl_order : run (seq second first) ⟨2,2⟩ ≠ target ⟨2,2⟩ := by decide
theorem neg_ctrl_parallel : run (par first second) ⟨2,2⟩ ≠ target ⟨2,2⟩ := by decide

/- Profile sums -/
def ramp (x : Int) := max x 0
def lin (k : Nat) (t s : Int) := t - (k : Int) * s

def mass (u : Int → Int) (xs : List Nat) (t s : Int) : Int :=
  match xs with
  | [] => 0
  | k :: tail => u (lin k t s) + mass u tail t s

theorem mass_app (u : Int → Int) (xs ys : List Nat) (t s : Int) :
    mass u (xs ++ ys) t s = mass u xs t s + mass u ys t s := by
  induction xs with
  | nil => simp [mass]
  | cons i xs ih => simp only [List.cons_append, mass, ih]; omega

theorem mass_copies (u : Int → Int) (k n : Nat) (t s : Int) :
    mass u (List.replicate n k) t s = (n : Int) * u (lin k t s) := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    rw [List.replicate_succ, mass, ih]
    simp [Int.add_mul, Int.add_comm]

theorem mass_idle {u : Int → Int} (hu : ∀ z, z ≤ 0 → u z = 0)
    (xs : List Nat) {t s : Int} (ht : t ≤ 0) (hs : 0 ≤ s) : mass u xs t s = 0 := by
  induction xs with
  | nil => rfl
  | cons k xs ih =>
    have hn : 0 ≤ (k : Int) * s := Int.mul_nonneg (by omega) hs
    rw [mass, ih, hu _ (by unfold lin; omega), Int.add_zero]

theorem mass_axis (u : Int → Int) (xs : List Nat) (t : Int) :
    mass u xs t 0 = (xs.length : Int) * u t := by
  induction xs with
  | nil => simp [mass]
  | cons k xs ih =>
    rw [mass, ih]
    simp [lin, Int.add_mul, Int.add_comm]

theorem mass_perm (u : Int → Int) {xs ys : List Nat} (hp : xs.Perm ys) (t s : Int) :
    mass u xs t s = mass u ys t s := by
  induction hp with
  | nil => rfl
  | cons k _ ih => simp only [mass, ih]
  | swap i j xs => simp only [mass]; omega
  | trans _ _ ih ig => exact ih.trans ig

def model (xs ys : List Nat) (p : Point) : Point :=
  ⟨p.x - mass ramp xs p.x (h p.y) - mass h ys p.y (h p.x),
   p.y - mass h xs p.x (h p.y) - mass ramp ys p.y (h p.x)⟩

def manyA (n : Nat) (p : Point) : Point :=
  ⟨p.x - (n : Int) * ramp p.x, p.y - (n : Int) * h p.x⟩
def manyB (n : Nat) (p : Point) : Point :=
  ⟨p.x - (n : Int) * h p.y, p.y - (n : Int) * ramp p.y⟩

theorem ramp_zero (t : Int) (ht : t ≤ 0) : ramp t = 0 := by unfold ramp; omega

theorem model_left (xs ys : List Nat) {p : Point} (hx : p.x ≤ 0) :
    model xs ys p = manyB ys.length p := by
  unfold model
  rw [mass_idle ramp_zero xs hx (half_nonneg _),
    mass_idle (fun _ => half_zero) xs hx (half_nonneg _), half_zero hx,
    mass_axis, mass_axis]
  simp [manyB]

theorem model_bottom (xs ys : List Nat) {p : Point} (hy : p.y ≤ 0) :
    model xs ys p = manyA xs.length p := by
  unfold model
  rw [mass_idle ramp_zero ys hy (half_nonneg _),
    mass_idle (fun _ => half_zero) ys hy (half_nonneg _), half_zero hy,
    mass_axis, mass_axis]
  simp [manyA]

theorem model_a (n : Nat) (p : Point) :
    model (List.replicate n 0) [] p = manyA n p := by
  unfold model
  rw [mass_copies, mass_copies]
  simp [mass, lin, manyA]

theorem model_b (n : Nat) (p : Point) :
    model [] (List.replicate n 0) p = manyB n p := by
  unfold model
  rw [mass_copies, mass_copies]
  simp [mass, lin, manyB]

theorem model_ab (n m : Nat) (p : Point) :
    model (List.replicate n 0) (List.replicate m n) p = manyB m (manyA n p) := by
  unfold model
  rw [mass_copies, mass_copies, mass_copies, mass_copies]
  simp [lin, manyB, manyA]

theorem model_ba (n m : Nat) (p : Point) :
    model (List.replicate m n) (List.replicate n 0) p = manyA m (manyB n p) := by
  unfold model
  rw [mass_copies, mass_copies, mass_copies, mass_copies]
  apply point_eq <;> simp [lin, manyB, manyA] <;> omega

theorem model_par (xs ys us vs : List Nat) (p : Point) :
    model (xs ++ us) (ys ++ vs) p = join p (model xs ys p) (model us vs p) := by
  apply point_eq <;> simp only [model, mass_app, join] <;> omega

structure Form (e : Program) (xs ys : List Nat) : Prop where
  eval : ∀ p, run e p = model xs ys p
  budget : xs.length + ys.length ≤ cost e
  bounds : ∀ k ∈ xs ++ ys, k < cost e
  endX : xs ≠ [] → ∀ p, (run e p).x ≤ 0
  endY : ys ≠ [] → ∀ p, (run e p).y ≤ 0
  pureX : ys = [] → ∀ k ∈ xs, k = 0
  pureY : xs = [] → ∀ k ∈ ys, k = 0

theorem form_transfer {e d : Program} {xs ys : List Nat} (r : Form e xs ys)
    (he : ∀ p, run d p = run e p) (hc : cost e ≤ cost d) : Form d xs ys := by
  refine ⟨fun p => (he p).trans (r.eval p), Nat.le_trans r.budget hc,
    fun k hk => Nat.lt_of_lt_of_le (r.bounds k hk) hc, ?_, ?_, r.pureX, r.pureY⟩
  · intro hx p; rw [he]; exact r.endX hx p
  · intro hy p; rw [he]; exact r.endY hy p

theorem form_par {e d : Program} {xs ys us vs : List Nat} (r : Form e xs ys)
    (s : Form d us vs) : Form (par e d) (xs ++ us) (ys ++ vs) := by
  have b₁ := r.budget
  have b₂ := s.budget
  constructor
  · intro p; rw [run, r.eval, s.eval, model_par]
  · simp only [cost, List.length_append]; omega
  · intro k hk
    have branches : k ∈ xs ++ ys ∨ k ∈ us ++ vs := by
      simp only [List.mem_append] at hk ⊢
      rcases hk with (a|c)|(b|d)
      · exact .inl (.inl a)
      · exact .inr (.inl c)
      · exact .inl (.inr b)
      · exact .inr (.inr d)
    rw [cost]
    rcases branches with hs | ht
    · have := r.bounds k hs; omega
    · have := s.bounds k ht; omega
  · intro hne p
    have h₁ := (decreases e p).1
    have h₂ := (decreases d p).1
    simp only [run, join]
    by_cases hx : xs = []
    · have hu : us ≠ [] := by intro h; simp [hx, h] at hne
      have := s.endX hu p; omega
    · have := r.endX hx p; omega
  · intro hne p
    have h₁ := (decreases e p).2
    have h₂ := (decreases d p).2
    simp only [run, join]
    by_cases hy : ys = []
    · have hv : vs ≠ [] := by intro h; simp [hy, h] at hne
      have := s.endY hv p; omega
    · have := r.endY hy p; omega
  · intro h k hk
    simp only [List.append_eq_nil_iff] at h
    rcases List.mem_append.mp hk with a | c
    · exact r.pureX h.1 k a
    · exact s.pureX h.2 k c
  · intro h k hk
    simp only [List.append_eq_nil_iff] at h
    rcases List.mem_append.mp hk with a | c
    · exact r.pureY h.1 k a
    · exact s.pureY h.2 k c

theorem form_seq_first {e d : Program} {xs us vs : List Nat}
    (r : Form e xs []) (s : Form d us vs) (hx : xs ≠ []) :
    Form (seq e d) xs (List.replicate vs.length xs.length) := by
  have W := List.eq_replicate_of_mem (r.pureX rfl)
  have b₁ := r.budget
  have b₂ := s.budget
  constructor
  · intro p
    have old : run e p = manyA xs.length p := by
      rw [r.eval]
      exact (congrArg (fun t => model t [] p) W).trans (model_a _ _)
    rw [run, s.eval, model_left _ _ (r.endX hx p), old]
    exact (model_ab xs.length vs.length p).symm.trans
      (congrArg (fun t => model t (List.replicate vs.length xs.length) p) W.symm)
  · simp only [cost, List.length_replicate]; omega
  · intro k hk
    rw [cost]
    rcases List.mem_append.mp hk with a | c
    · have := r.bounds k (List.mem_append.mpr (.inl a)); omega
    · have := List.mem_replicate.mp c; omega
  · intro _ p; rw [run]; exact Int.le_trans (decreases d _).1 (r.endX hx p)
  · intro hne p; rw [run]
    have hv : vs ≠ [] := by intro h; simp [h] at hne
    exact s.endY hv _
  · intro _; exact r.pureX rfl
  · intro h; exact False.elim (hx h)

theorem form_seq_second {e d : Program} {ys us vs : List Nat}
    (r : Form e [] ys) (s : Form d us vs) (hy : ys ≠ []) :
    Form (seq e d) (List.replicate us.length ys.length) ys := by
  have W := List.eq_replicate_of_mem (r.pureY rfl)
  have b₁ := r.budget
  have b₂ := s.budget
  constructor
  · intro p
    have old : run e p = manyB ys.length p := by
      rw [r.eval]
      exact (congrArg (fun t => model [] t p) W).trans (model_b _ _)
    rw [run, s.eval, model_bottom _ _ (r.endY hy p), old]
    exact (model_ba ys.length us.length p).symm.trans
      (congrArg (fun t => model (List.replicate us.length ys.length) t p) W.symm)
  · simp only [cost, List.length_replicate]; omega
  · intro k hk
    rw [cost]
    rcases List.mem_append.mp hk with a | c
    · have := List.mem_replicate.mp a; omega
    · have := r.bounds k (List.mem_append.mpr (.inr c)); omega
  · intro hne p; rw [run]
    have hu : us ≠ [] := by intro h; simp [h] at hne
    exact s.endX hu _
  · intro _ p; rw [run]; exact Int.le_trans (decreases d _).2 (r.endY hy p)
  · intro h; exact False.elim (hy h)
  · intro _; exact r.pureY rfl

/- Distinct thresholds -/
def weight : List Nat → Nat
  | [] => 0
  | a :: xs => if a ∈ xs then weight xs else a + weight xs

def Fits (xs ys : List Nat) := weight xs ≤ ys.count 0 ∧ weight ys ≤ xs.count 0

theorem weight_append (xs ys : List Nat) : weight (xs ++ ys) ≤ weight xs + weight ys := by
  induction xs with
  | nil => simp [weight]
  | cons a xs ih =>
    simp only [List.cons_append, weight, List.mem_append]
    by_cases ha : a ∈ xs
    · simp [ha]; exact ih
    · simp only [ha,false_or,↓reduceIte]; split <;> omega

theorem weight_copies (k n : Nat) : weight (List.replicate n k) ≤ k := by
  cases n with
  | zero => simp [weight]
  | succ n =>
    induction n with
    | zero => simp [weight]
    | succ n ih =>
      rw [List.replicate_succ,weight]
      split
      · exact ih
      · rename_i hn; exact False.elim (hn (List.mem_replicate.mpr (by simp)))

theorem weight_zeros (n : Nat) : weight (List.replicate n 0) = 0 :=
  Nat.eq_zero_of_le_zero (weight_copies 0 n)

theorem weight_perm {xs ys : List Nat} (he : xs.Perm ys) : weight xs = weight ys := by
  induction he with
  | nil => rfl
  | cons a ha ih => simp only [weight, ha.mem_iff, ih]
  | swap a b xs =>
    by_cases h : a = b
    · rw [h]
    · simp only [weight,List.mem_cons, h, Ne.symm h, false_or]
      split <;> split <;> omega
  | trans _ _ ih ig => exact ih.trans ig

theorem fit_swap {xs ys : List Nat} (h : Fits xs ys) : Fits ys xs := ⟨h.2,h.1⟩

theorem fit_append {xs ys us vs : List Nat} (r : Fits xs ys) (s : Fits us vs) :
    Fits (xs ++ us) (ys ++ vs) := by
  unfold Fits
  rw [List.count_append,List.count_append]
  exact ⟨Nat.le_trans (weight_append _ _) (Nat.add_le_add r.1 s.1),
    Nat.le_trans (weight_append _ _) (Nat.add_le_add r.2 s.2)⟩

theorem fit_block {xs : List Nat} (hx : ∀ k ∈ xs, k = 0) (m : Nat) :
    Fits xs (List.replicate m xs.length) := by
  have hr := List.eq_replicate_of_mem hx
  have hz : weight xs = 0 := (congrArg weight hr).trans (weight_zeros _)
  have hc : xs.count 0 = xs.length := (congrArg (List.count 0) hr).trans List.count_replicate_self
  exact ⟨by omega,by rw [hc]; exact weight_copies _ _⟩

theorem fitting_form (e : Program) : ∃ xs ys, Form e xs ys ∧ Fits xs ys := by
  induction e with
  | skip =>
    refine ⟨[],[],?_,by unfold Fits; decide⟩
    constructor <;> simp [cost,run,model,mass]
  | first =>
    refine ⟨[0],[],?_,by unfold Fits; decide⟩
    constructor
    · intro p; apply point_eq <;> simp [run, model, mass, lin, a, ramp] <;> omega
    · simp [cost]
    · simp [cost]
    · intro _ p; simp only [run, a]; omega
    · simp
    · simp
    · simp
  | second =>
    refine ⟨[],[0],?_,by unfold Fits; decide⟩
    constructor
    · intro p; apply point_eq <;> simp [run, model, mass, lin, b, ramp] <;> omega
    · simp [cost]
    · simp [cost]
    · simp
    · intro _ p; simp only [run, b]; omega
    · simp
    · simp
  | par f g ih ig =>
    obtain ⟨xs,ys,r,u⟩ := ih
    obtain ⟨us,vs,s,v⟩ := ig
    exact ⟨_,_,form_par r s,fit_append u v⟩
  | seq f g ih ig =>
    obtain ⟨xs,ys,r,u⟩ := ih
    obtain ⟨us,vs,s,v⟩ := ig
    by_cases hx : xs = [] <;> by_cases hy : ys = []
    · subst xs ys
      exact ⟨_,_,form_transfer s (fun p => by simp [run, r.eval, model, mass]) (by rw [cost]; omega),v⟩
    · subst xs
      exact ⟨_,_,form_seq_second r s hy,fit_swap (fit_block (r.pureY rfl) _)⟩
    · subst ys
      exact ⟨_,_,form_seq_first r s hx,fit_block (r.pureX rfl) _⟩
    · exact ⟨_,_,form_transfer r (fun p => by
        rw [run]; exact fixed g (r.endX hx p) (r.endY hy p)) (by rw [cost]; omega),u⟩

theorem normal_form (e : Program) : ∃ xs ys, Form e xs ys := by
  obtain ⟨xs,ys,r,_⟩ := fitting_form e
  exact ⟨xs,ys,r⟩

/- Discrete curvature -/
theorem unit_axis (xs : List Nat) {s : Int} (hs : 1 ≤ s) :
    mass ramp xs 1 s = ↑(xs.count 0) ∧ mass h xs 1 s = ↑(xs.count 0) := by
  induction xs with
  | nil => simp [mass]
  | cons k xs ih =>
    rw [mass, mass, ih.1, ih.2, List.count_cons]
    by_cases hk : k = 0
    · subst k; simp [lin, ramp, h] <;> omega
    · have hn : 1 ≤ (k : Int) := by omega
      have hl := Int.mul_nonneg (show (0:Int) ≤ (k : Int) - 1 by omega)
        (show 0 ≤ s by omega)
      rw [Int.sub_mul, Int.one_mul] at hl
      have hg : lin k 1 s ≤ 0 := by unfold lin; omega
      rw [ramp_zero _ hg, half_zero hg]
      simp [hk]

theorem two_unit_gap (xs : List Nat) :
    mass ramp xs 2 1 - mass h xs 2 1 = ↑(xs.count 0) := by
  induction xs with
  | nil => simp [mass]
  | cons k xs ih =>
    rw [mass, mass, List.count_cons]
    by_cases hk : k = 0
    · simp only [hk, beq_self_eq_true, ↓reduceIte]
      unfold ramp h lin at *
      omega
    · simp [hk, lin, ramp, h] at ih ⊢
      omega

theorem curvature (xs : List Nat) (i : Nat) :
    mass ramp xs (↑i+2) 1 + mass ramp xs (↑i) 1 =
    2 * mass ramp xs (↑i+1) 1 + ↑(xs.count (i+1)) := by
  induction xs with
  | nil => simp [mass]
  | cons k xs ih =>
    simp only [mass, List.count_cons]
    by_cases hk : k = i+1
    · subst k; simp [lin, ramp] at *; omega
    · simp [hk, lin, ramp] at ih ⊢; omega

theorem anchor_12 (xs ys : List Nat) :
    let q := model xs ys ⟨1,2⟩
    1 + q.x - q.y = ↑(ys.count 0) := by
  have hn : h 1 = 1 := by decide
  have hm : h 2 = 1 := by decide
  have hw := unit_axis xs (s:=1) (by decide)
  have he := two_unit_gap ys
  simp only [model, hm, hn, hw.1, hw.2]; omega

theorem anchor_21 (xs ys : List Nat) :
    let q := model xs ys ⟨2,1⟩
    1 + q.y - q.x = ↑(xs.count 0) := by
  have hn : h 1 = 1 := by decide
  have hm : h 2 = 1 := by decide
  have hw := unit_axis ys (s:=1) (by decide)
  have he := two_unit_gap xs
  simp only [model, hm, hn, hw.1, hw.2]; omega

theorem sample_y (xs ys : List Nat) {m : Int} (hm : 1 ≤ m) :
    (model xs ys ⟨1,m⟩).y = m - ↑(xs.count 0) - mass ramp ys m 1 := by
  have hv : 1 ≤ h m := by unfold h; omega
  simp only [model, (unit_axis xs hv).2, show h 1 = 1 by decide]

theorem sample_x (xs ys : List Nat) {m : Int} (hm : 1 ≤ m) :
    (model xs ys ⟨m,1⟩).x = m - mass ramp xs m 1 - ↑(ys.count 0) := by
  have hv : 1 ≤ h m := by unfold h; omega
  simp only [model, (unit_axis ys hv).2, show h 1 = 1 by decide]

theorem recover {n : Nat} {xs us : List Nat} (hx : ∀ k ∈ xs, k < n)
    (hu : ∀ k ∈ us, k < n) (hz : xs.count 0 = us.count 0)
    (hs : ∀ m : Int, 2 ≤ m → m ≤ ↑n → mass ramp xs m 1 = mass ramp us m 1) :
    xs.Perm us := by
  have full : ∀ m : Int, 0 ≤ m → m ≤ ↑n → mass ramp xs m 1 = mass ramp us m 1 := by
    intro m hm hn
    by_cases h₀ : m = 0
    · subst m
      rw [mass_idle ramp_zero xs (by decide) (by decide),
          mass_idle ramp_zero us (by decide) (by decide)]
    by_cases h₁ : m = 1
    · subst m
      rw [(unit_axis xs (s:=1) (by decide)).1, (unit_axis us (s:=1) (by decide)).1, hz]
    exact hs m (by omega) hn
  apply List.perm_iff_count.mpr
  intro k
  by_cases hk : k < n
  · cases k with
    | zero => exact hz
    | succ i =>
      have hc := curvature xs i
      have hd := curvature us i
      rw [full _ (by omega) (by omega), full _ (by omega) (by omega),
        full _ (by omega) (by omega)] at hc
      omega
  · rw [List.count_eq_zero_of_not_mem (fun h => hk (hx _ h)),
      List.count_eq_zero_of_not_mem (fun h => hk (hu _ h))]

def Agrees (samples : List Point) (f g : Program) :=
  ∀ p ∈ samples, run f p = run g p

def Complete (samples : List Point) (n : Nat) :=
  ∀ f g, cost f ≤ n → cost g ≤ n → Agrees samples f g → ∀ p, run f p = run g p

def testSet (n : Nat) : List Point :=
  (List.range (n-1)).map (fun k => ⟨1,↑k+2⟩) ++
  (List.range (n-1)).map (fun k => ⟨↑k+2,1⟩)

theorem test_length (n : Nat) : (testSet n).length = 2*(n-1) := by
  simp [testSet]; omega

theorem test_points {n : Nat} (m : Int) (hm : 2 ≤ m) (hn : m ≤ ↑n) :
    (⟨1,m⟩ : Point) ∈ testSet n ∧ (⟨m,1⟩ : Point) ∈ testSet n := by
  have hk : (m-2).toNat ∈ List.range (n-1) := List.mem_range.mpr (by omega)
  constructor
  · exact List.mem_append.mpr (.inl (List.mem_map.mpr
      ⟨(m-2).toNat,hk,point_eq rfl (by change (↑(m-2).toNat : Int)+2 = m; omega)⟩))
  · exact List.mem_append.mpr (.inr (List.mem_map.mpr
      ⟨(m-2).toNat,hk,point_eq (by change (↑(m-2).toNat : Int)+2 = m; omega) rfl⟩))

theorem model_complete {n : Nat} (hn : 2 ≤ n)
    (f g : Program) {xs ys us vs : List Nat} (r : Form f xs ys) (s : Form g us vs)
    (hf : cost f ≤ n) (hg : cost g ≤ n) (ha : Agrees (testSet n) f g) :
    xs.Perm us ∧ ys.Perm vs := by
  have eqv : ∀ p ∈ testSet n, model xs ys p = model us vs p :=
    fun p hq => (r.eval p).symm.trans ((ha p hq).trans (s.eval p))
  have hs := test_points (n:=n) 2 (by decide) (by omega)
  have hx : xs.count 0 = us.count 0 := by
    have hx₁ := anchor_21 xs ys
    have hx₂ := anchor_21 us vs
    dsimp only at hx₁ hx₂
    rw [eqv _ hs.2] at hx₁; omega
  have hy : ys.count 0 = vs.count 0 := by
    have hy₁ := anchor_12 xs ys
    have hy₂ := anchor_12 us vs
    dsimp only at hy₁ hy₂
    rw [eqv _ hs.1] at hy₁; omega
  constructor
  · apply recover (n:=n)
      (fun k hq => Nat.lt_of_lt_of_le (r.bounds k (List.mem_append.mpr (.inl hq))) hf)
      (fun k hq => Nat.lt_of_lt_of_le (s.bounds k (List.mem_append.mpr (.inl hq))) hg) hx
    intro m hm hmn
    have he := congrArg Point.x (eqv _ (test_points m hm hmn).2)
    rw [sample_x _ _ (by omega), sample_x _ _ (by omega), hy] at he; omega
  · apply recover (n:=n)
      (fun k hq => Nat.lt_of_lt_of_le (r.bounds k (List.mem_append.mpr (.inr hq))) hf)
      (fun k hq => Nat.lt_of_lt_of_le (s.bounds k (List.mem_append.mpr (.inr hq))) hg) hy
    intro m hm hmn
    have he := congrArg Point.y (eqv _ (test_points m hm hmn).1)
    rw [sample_y _ _ (by omega), sample_y _ _ (by omega), hx] at he; omega

theorem upper {n : Nat} (hn : 2 ≤ n) : Complete (testSet n) n := by
  intro f g hf hg ha p
  obtain ⟨xs,ys,r⟩ := normal_form f
  obtain ⟨us,vs,s⟩ := normal_form g
  have eqv := model_complete hn f g r s hf hg ha
  rw [r.eval, s.eval]
  apply point_eq <;> simp only [model, mass_perm _ eqv.1, mass_perm _ eqv.2]

/- Disjoint bands -/
def mirror (p : Point) : Point := ⟨p.y,p.x⟩
def flip : Program → Program
  | skip => skip
  | first => second
  | second => first
  | seq f g => seq (flip f) (flip g)
  | par f g => par (flip f) (flip g)

theorem flip_cost (e : Program) : cost (flip e) = cost e := by
  induction e <;> simp_all [cost, flip]

theorem flip_run (e : Program) (p : Point) :
    run (flip e) p = mirror (run e (mirror p)) := by
  induction e generalizing p with
  | skip | first | second => rfl
  | seq f g ih ig =>
    rw [flip, run, ih, ig, run]
    rfl
  | par f g ih ig =>
    rw [flip, run, ih, ig, run]
    rfl

def pile : Nat → Program
  | 0 => skip
  | k+1 => par (pile k) first
def bend (k : Nat) := seq (pile k) second
def wide (k : Nat) := par (bend k) (bend (k+4))
def center (k : Nat) := par (bend (k+2)) (bend (k+2))
def witness (k : Nat) : Point := ⟨2,↑k + 2⟩
def Band (k : Nat) (p : Point) :=
  (k : Int) * h p.x < p.y ∧ p.y < ((k : Int)+4) * h p.x

theorem pile_cost (k : Nat) : cost (pile k) = k := by
  induction k <;> simp_all [pile, cost]

theorem pair_cost (k : Nat) :
    cost (wide k) = 2*k+6 ∧ cost (center k) = 2*k+6 := by
  simp only [wide, center, bend, cost, pile_cost]
  omega

theorem pile_eval (k : Nat) (p : Point) : run (pile k) p = manyA k p := by
  induction k with
  | zero => simp [pile, run, manyA]
  | succ k ih =>
    rw [pile, run, ih]
    apply point_eq <;> simp [run, join, manyA, a, Int.add_mul, ramp] <;> omega

theorem bend_eval (k : Nat) (p : Point) :
    run (bend k) p =
    ⟨p.x - ↑k * ramp p.x - h (p.y - ↑k * h p.x), min (p.y - ↑k * h p.x) 0⟩ := by
  rw [bend, run, pile_eval]; rfl

theorem half_balance (t s : Int) (hs : 0 ≤ s) (ht : ¬(0 < t ∧ t < 4*s)) :
    h t + h (t - 4*s) = h (t - 2*s) + h (t - 2*s) := by
  unfold h; omega

theorem pair_equal_iff (k : Nat) (p : Point) :
    run (wide k) p = run (center k) p ↔ ¬ Band k p := by
  have hn := half_nonneg p.x
  simp only [wide, center, run, bend_eval, join, Band, Int.natCast_add,
    Int.add_mul, show ((4:Nat):Int) = 4 by rfl, show ((2:Nat):Int) = 2 by rfl]
  constructor
  · intro he
    have hy := congrArg Point.y he
    dsimp only at hy
    omega
  · intro hq
    have hal := half_balance (p.y - ↑k * h p.x) (h p.x) hn (by omega)
    have h₄ : p.y - (↑k * h p.x + 4 * h p.x) = p.y - ↑k * h p.x - 4 * h p.x := by omega
    have h₂ : p.y - (↑k * h p.x + 2 * h p.x) = p.y - ↑k * h p.x - 2 * h p.x := by omega
    apply point_eq
    · dsimp only; rw [h₄, h₂]; omega
    · dsimp only; omega

theorem pair_different (k : Nat) :
    run (wide k) (witness k) ≠ run (center k) (witness k) := by
  intro he
  apply (pair_equal_iff _ _).mp he
  simp only [Band, witness, show h 2 = 1 by decide, Int.mul_one]; omega

theorem flip_different (k : Nat) :
    run (flip (wide k)) (mirror (witness k)) ≠ run (flip (center k)) (mirror (witness k)) := by
  intro he
  rw [flip_run, flip_run] at he
  exact pair_different k (congrArg mirror he)

def slot (j : Nat) := 4*j + 2

theorem band_order {j : Nat} {p : Point} (hb : Band (slot j) p) : p.x < p.y := by
  have h₁ : (2:Int) * h p.x ≤ ↑(slot j) * h p.x :=
    Int.mul_le_mul_of_nonneg_right (by unfold slot; omega) (half_nonneg _)
  have h₂ : p.x ≤ 2 * h p.x := by unfold h; omega
  have := hb.1; omega

theorem disjoint {j i : Nat} {p : Point} (hji : j < i)
    (hj : Band (slot j) p) (hi : Band (slot i) p) : False := by
  have hh : (↑(slot j)+4) * h p.x ≤ ↑(slot i) * h p.x :=
    Int.mul_le_mul_of_nonneg_right (by unfold slot; omega) (half_nonneg _)
  have h₁ := hj.2
  have h₂ := hi.1
  omega

def Hits (samples : List Point) (n : Nat) :=
  ∀ j, j < n → (∃ p ∈ samples, Band (slot j) p) ∧
                 (∃ q ∈ samples, Band (slot j) (mirror q))

theorem band_hits {samples : List Point} {n : Nat} (hc : Complete samples (8*n+2)) :
    Hits samples n := by
  intro j hj
  let k := slot j
  have h₁ := pair_cost k
  have h₂ : 2*k+6 ≤ 8*n+2 := by unfold k slot; omega
  have hf : cost (wide k) ≤ 8*n+2 := by omega
  have hg : cost (center k) ≤ 8*n+2 := by omega
  constructor
  · apply Classical.byContradiction; intro hno
    apply pair_different k
    apply hc _ _ hf hg _ (witness k)
    intro p hp
    exact (pair_equal_iff k p).mpr (fun hb => hno ⟨p,hp,hb⟩)
  · apply Classical.byContradiction; intro hno
    apply flip_different k
    apply hc _ _ (by rw [flip_cost]; exact hf) (by rw [flip_cost]; exact hg) _
      (mirror (witness k))
    intro p hp
    rw [flip_run, flip_run]
    exact congrArg mirror ((pair_equal_iff k (mirror p)).mpr (fun hb => hno ⟨p,hp,hb⟩))

theorem separated {p q : Point} {i j : Nat} (hi : Band (slot i) p)
    (hj : Band (slot j) (mirror q)) : p ≠ q := by
  intro he; subst q
  have h₁ := band_order hi
  have h₂ := band_order hj
  simp only [mirror] at h₂; omega

theorem count_hits {samples : List Point} {n : Nat} (hc : Hits samples n) :
    2*n ≤ samples.length := by
  induction n generalizing samples with
  | zero => omega
  | succ n ih =>
    obtain ⟨⟨p,hp,bp⟩,⟨q,hq,bq⟩⟩ := hc n (by omega)
    have hqp := Ne.symm (separated bp bq)
    have hr : q ∈ samples.erase p := (List.mem_erase_of_ne hqp).mpr hq
    have tail : Hits ((samples.erase p).erase q) n := by
      intro j hj
      obtain ⟨⟨u,hu,bu⟩,⟨v,hv,bv⟩⟩ := hc j (by omega)
      have hup : u ≠ p := by intro he; subst u; exact disjoint hj bu bp
      have hvq : v ≠ q := by intro he; subst v; exact disjoint hj bv bq
      have huq := separated bu bq
      have hvp := Ne.symm (separated bp bv)
      exact ⟨⟨u,(List.mem_erase_of_ne huq).mpr ((List.mem_erase_of_ne hup).mpr hu),bu⟩,
        ⟨v,(List.mem_erase_of_ne hvq).mpr ((List.mem_erase_of_ne hvp).mpr hv),bv⟩⟩
    have he := ih tail
    have hk : 0 < (samples.erase p).length := List.ne_nil_iff_length_pos.mp (by
      intro hh; rw [hh] at hr; exact List.not_mem_nil hr)
    rw [List.length_erase_of_mem hr, List.length_erase_of_mem hp] at he
    rw [List.length_erase_of_mem hp] at hk
    omega

theorem lower {samples : List Point} {n : Nat} (hc : Complete samples (8*n+2)) :
    2*n ≤ samples.length := count_hits (band_hits hc)

theorem no_finite_suite (samples : List Point) :
    ¬(∀ f g, Agrees samples f g → ∀ p, run f p = run g p) := by
  intro he
  have hk : Complete samples (8*(samples.length+1)+2) :=
    fun f g _ _ => he f g
  have := lower hk
  omega

theorem symmetric_counter {e f : Program} (t : List Point)
    (ha : Agrees t e f) (hc : cost e = cost f) (p : Point) (hd : run e p ≠ run f p) :
    ¬Complete t (cost e) := by
  intro h₁; exact hd (h₁ e f (by omega) (by omega) ha p)

theorem neg_ctrl_too_few : ¬ Complete [⟨2,2⟩] 10 := by
  intro hc
  have := lower (n:=1) hc
  simp at this

theorem neg_ctrl_idempotent_par : run (par first first) ⟨2,2⟩ ≠ run first ⟨2,2⟩ := by decide

/- Public grammar -/
def additionA (p : Point) : Point :=
  let t := max (2*p.x) 0
  ⟨p.x + (-2*t)/4, p.y + (-t)/4⟩

def additionB (p : Point) : Point :=
  let t := max (2*p.y) 0
  ⟨p.x + (-t)/4, p.y + (-2*t)/4⟩

theorem shift_a (p : Point) : additionA p = a p := by
  apply point_eq <;> simp only [additionA,a,h] <;> omega
theorem shift_b (p : Point) : additionB p = b p := by
  apply point_eq <;> simp only [additionB,b,h] <;> omega

theorem neg_ctrl_round_to_zero :
    -(h 1) ≠ -((max 1 (0:Int))/2) := by decide

theorem loss (e : Program) {p : Point} {m : Int} (hm : 0 ≤ m)
    (hx : p.x ≤ m) (hy : p.y ≤ m) :
    p.x - (cost e : Int) * m ≤ (run e p).x ∧
    p.y - (cost e : Int) * m ≤ (run e p).y := by
  induction e generalizing p with
  | skip => simp [cost, run]
  | first => simp [cost, run, a, h]; omega
  | second => simp [cost, run, b, h]; omega
  | par f g ih ig =>
    have hf := ih hx hy
    have hg := ig hx hy
    simp [cost, run, join, Int.add_mul]; omega
  | seq f g ih ig =>
    have hf := ih hx hy
    have dw := decreases f p
    have hg := ig (Int.le_trans dw.1 hx) (Int.le_trans dw.2 hy)
    simp [cost, run, Int.add_mul]; omega

theorem box (e : Program) (p : Point) (hc : cost e ≤ 64)
    (hx : -64 ≤ p.x ∧ p.x ≤ 64) (hy : -64 ≤ p.y ∧ p.y ≤ 64) :
    -4160 ≤ (run e p).x ∧ (run e p).x ≤ 64 ∧
    -4160 ≤ (run e p).y ∧ (run e p).y ≤ 64 := by
  have h₁ := loss e (by decide) hx.2 hy.2
  have h₂ := decreases e p
  omega

theorem free_is_skip {e : Program} (hc : cost e = 0) : Same e id := by
  obtain ⟨xs,ys,hf⟩ := normal_form e
  have hm := hf.budget
  have hx : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
  have hy : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
  intro p; rw [hf.eval,hx,hy]
  simp [model, mass]

theorem min_cost (e : Program) (he : run e ⟨2,2⟩ = target ⟨2,2⟩) : 2 ≤ cost e := by
  obtain ⟨xs,ys,hr⟩ := normal_form e
  have eqv : ∀ p, model xs ys p = target p :=
    fun p => (hr.eval p).symm.trans (public_probe e he p)
  have hx : xs ≠ [] := by
    intro hn
    have hk := eqv ⟨2,0⟩
    rw [model_bottom _ _ (by decide), hn] at hk
    exact (by decide : manyA ([] : List Nat).length ⟨2,0⟩ ≠ target ⟨2,0⟩) hk
  have hy : ys ≠ [] := by
    intro hn
    have hk := eqv ⟨0,2⟩
    rw [model_left _ _ (by decide), hn] at hk
    exact (by decide : manyB ([] : List Nat).length ⟨0,2⟩ ≠ target ⟨0,2⟩) hk
  have h₁ := List.ne_nil_iff_length_pos.mp hx
  have h₂ := List.ne_nil_iff_length_pos.mp hy
  have := hr.budget
  omega

theorem win_optimal : cost win = 2 ∧ Same win target ∧
    (∀ e, Same e target → cost win ≤ cost e) :=
  ⟨rfl,fun _ => rfl,fun e he => min_cost e (he _)⟩

def simultaneous := par first second
def reverseAB := seq second first
def grammar : List Program :=
  [skip, first, second, simultaneous, win, reverseAB, seq first first, seq second second,
   seq simultaneous first, seq simultaneous second, seq win first, seq win second,
   seq reverseAB first, seq reverseAB second, par win second]

def pubInputs : List Point :=
  [⟨-2,-2⟩,⟨-2,0⟩,⟨0,-2⟩,⟨0,0⟩,⟨-2,2⟩,⟨0,4⟩,⟨2,-2⟩,⟨4,0⟩,⟨6,-2⟩,⟨2,2⟩,⟨2,4⟩,⟨4,4⟩]

def score (e : Program) : Nat :=
  (pubInputs.filter fun p => decide (run e p = target p)).length

theorem public_targets : pubInputs.map target =
  [⟨-2,-2⟩,⟨-2,0⟩,⟨0,-2⟩,⟨0,0⟩,⟨-3,0⟩,⟨-2,0⟩,⟨0,-3⟩,⟨0,-2⟩,⟨0,-5⟩,⟨-1,0⟩,⟨-2,0⟩,⟨-1,0⟩] := by decide

theorem public_scores : grammar.map score =
    [4,7,6,9,12,9,7,6,9,9,12,12,9,9,7] := by decide

theorem public_costs : grammar.map cost = [0,1,1,2,2,2,2,2,3,3,3,3,3,3,3] := by decide

theorem public_inputs_exact (e : Program) :
    Agrees pubInputs e win ↔ Same e target := by
  constructor
  · intro h₁; exact public_probe e (h₁ ⟨2,2⟩ (by decide))
  · intro h₁ p _; exact h₁ p

theorem public_qualified :
    (List.range 15).filter (fun k => decide
      (run (grammar[k]?.getD skip) ⟨2,2⟩ = target ⟨2,2⟩)) = [4,10,11] := by decide

theorem neg_ctrl_two_steps : score reverseAB = 9 ∧ ¬ Same reverseAB target :=
  ⟨by decide,fun he => neg_ctrl_order (he _)⟩

/- Minimum cost -/
def price (e : Program) : Int :=
  (1 - (run e ⟨1,0⟩).x) + (1 - (run e ⟨0,1⟩).y)

theorem form_price {e : Program} {xs ys : List Nat} (r : Form e xs ys) :
    price e = ↑(xs.length + ys.length) := by
  unfold price
  rw [r.eval, r.eval, model_bottom _ _ (by decide), model_left _ _ (by decide)]
  simp only [manyA, manyB, show ramp 1 = 1 by decide, Int.mul_one, Int.natCast_add]
  omega

theorem price_bound (e : Program) : price e ≤ ↑(cost e) := by
  obtain ⟨xs,ys,r⟩ := normal_form e
  rw [form_price r]
  have := r.budget
  omega

theorem price_par (f g : Program) : price (par f g) = price f + price g := by
  simp only [price, run, join]; omega

theorem price_same {e d : Program} (he : ∀ p, run e p = run d p) : price e = price d := by
  simp only [price, he]

theorem flip_pile (n : Nat) (p : Point) : run (flip (pile n)) p = manyB n p := by
  rw [flip_run, pile_eval]; rfl

theorem seq_left_price {f g : Program} {xs us vs : List Nat} (r : Form f xs [])
    (s : Form g us vs) (hx : xs ≠ []) :
    price (seq f g) = price f + ↑vs.length := by
  rw [form_price (form_seq_first r s hx), form_price r, List.length_replicate]
  simp

theorem seq_right_price {f g : Program} {ys us vs : List Nat} (r : Form f [] ys)
    (s : Form g us vs) (hy : ys ≠ []) :
    price (seq f g) = price f + ↑us.length := by
  rw [form_price (form_seq_second r s hy), form_price r, List.length_replicate]
  simp [Int.add_comm]

theorem attain (e : Program) :
    ∃ d, (∀ p, run e p = run d p) ∧ (cost d : Int) = price e := by
  induction e with
  | skip => exact ⟨skip, fun _ => rfl, by decide⟩
  | first => exact ⟨first, fun _ => rfl, by decide⟩
  | second => exact ⟨second, fun _ => rfl, by decide⟩
  | par f g ih ig =>
    obtain ⟨d,he,hd⟩ := ih
    obtain ⟨c,hg,hc⟩ := ig
    refine ⟨par d c, fun p => by rw [run, run, he, hg], ?_⟩
    rw [cost, Int.natCast_add, hd, hc, price_par]
  | seq f g ih ig =>
    obtain ⟨d,he,hd⟩ := ih
    obtain ⟨c,hg,hc⟩ := ig
    obtain ⟨xs,ys,r⟩ := normal_form f
    obtain ⟨us,vs,s⟩ := normal_form g
    by_cases hx : xs = [] <;> by_cases hy : ys = []
    · have eq : ∀ p, run (seq f g) p = run g p := by
        intro p; simp [run, r.eval, hx, hy, model, mass]
      exact ⟨c, fun p => (eq p).trans (hg p), hc.trans (price_same eq).symm⟩
    · subst xs
      refine ⟨seq d (pile us.length), ?_, ?_⟩
      · intro p
        rw [run, run, ← he, pile_eval, s.eval, model_bottom _ _ (r.endY hy p)]
      · rw [cost, pile_cost, Int.natCast_add, hd, seq_right_price r s hy]
    · subst ys
      refine ⟨seq d (flip (pile vs.length)), ?_, ?_⟩
      · intro p
        rw [run, run, ← he, flip_pile, s.eval, model_left _ _ (r.endX hx p)]
      · rw [cost, flip_cost, pile_cost, Int.natCast_add, hd, seq_left_price r s hx]
    · have eq : ∀ p, run (seq f g) p = run f p := by
        intro p; rw [run, fixed g (r.endX hx p) (r.endY hy p)]
      exact ⟨d, fun p => (eq p).trans (he p), hd.trans (price_same eq).symm⟩

theorem minimum_cost (e : Program) :
    ∃ d, (∀ p, run e p = run d p) ∧ (cost d : Int) = price e ∧
      ∀ c, (∀ p, run e p = run c p) → cost d ≤ cost c := by
  obtain ⟨d,he,hd⟩ := attain e
  refine ⟨d,he,hd,?_⟩
  intro c hc
  have := price_bound c
  rw [← price_same hc] at this
  omega

theorem neg_ctrl_cost_is_not_identity :
    price win = price reverseAB ∧ run win ⟨2,2⟩ ≠ run reverseAB ⟨2,2⟩ := by decide

/- Axis lower bound -/
theorem shadow_two (p : Point) (hp : p.y ≤ p.x) : run (pile 2) p = run (bend 2) p := by
  rw [bend, run, run, b_on_bottom]
  rw [pile_eval]; simp only [manyA, h]; omega

theorem price_two (f g : Program)
    (ha : run f ⟨1,0⟩ = run g ⟨1,0⟩) (hb : run f ⟨0,1⟩ = run g ⟨0,1⟩) :
    price f = price g := by unfold price; rw [ha,hb]

theorem price_one_impossible (p : Point) :
    ∃ f g, cost f = 2 ∧ cost g = 3 ∧ run f p = run g p ∧ price f = 2 ∧ price g = 3 := by
  by_cases hp : p.y ≤ p.x
  · exact ⟨pile 2,bend 2,by decide,by decide,shadow_two p hp,by decide,by decide⟩
  · refine ⟨flip (pile 2),flip (bend 2),by decide,by decide,?_,by decide,by decide⟩
    rw [flip_run, flip_run, shadow_two (mirror p) (by simp only [mirror]; omega)]

theorem profile_iff {f g : Program} {xs ys us vs : List Nat} (r : Form f xs ys)
    (s : Form g us vs) :
    (∀ p, run f p = run g p) ↔ xs.Perm us ∧ ys.Perm vs := by
  constructor
  · intro he
    exact model_complete (n:=2+cost f+cost g) (by omega) f g r s
      (by omega) (by omega) (fun p _ => he p)
  · intro hp p
    rw [r.eval, s.eval]
    apply point_eq <;> simp only [model, mass_perm _ hp.1, mass_perm _ hp.2]

theorem test_by_price {f g : Program} {n : Nat} (hn : 2 ≤ n)
    (hf : price f ≤ ↑n) (hg : price g ≤ ↑n) :
    Agrees (testSet n) f g ↔ ∀ p, run f p = run g p := by
  constructor
  · intro ha p
    obtain ⟨d,he,hd⟩ := attain f
    obtain ⟨c,hv,hc⟩ := attain g
    rw [he, hv]
    apply upper hn d c (by omega) (by omega) _ p
    intro q hq; rw [← he, ← hv]; exact ha q hq
  · exact fun hq p _ => hq p

theorem neg_ctrl_three_costs : ¬ Complete [⟨1,1⟩] 3 := by
  intro he
  obtain ⟨f,g,hf,hg,hq,ha,hb⟩ := price_one_impossible ⟨1,1⟩
  have hv := price_same (he f g (by omega) (by omega) (by simpa [Agrees] using hq))
  omega

/- Cost two -/
theorem single_op (e : Program) (hc : cost e ≤ 1) :
    Same e id ∨ Same e a ∨ Same e b := by
  induction e with
  | skip => exact .inl (fun _ => rfl)
  | first => exact .inr (.inl (fun _ => rfl))
  | second => exact .inr (.inr (fun _ => rfl))
  | seq f g ih ig =>
    rw [cost] at hc
    by_cases hf : cost f = 0
    · have he : ∀ p, run (seq f g) p = run g p := fun p => by rw [run, free_is_skip hf]; rfl
      simp only [Same, he]; exact ig (by omega)
    · have he : ∀ p, run (seq f g) p = run f p := fun p => by rw [run, free_is_skip (e:=g) (by omega)]; rfl
      simp only [Same, he]; exact ih (by omega)
  | par f g ih ig =>
    rw [cost] at hc
    by_cases hf : cost f = 0
    · have he : ∀ p, run (par f g) p = run g p := fun p => by rw [run, free_is_skip hf]; exact join_left _ _
      simp only [Same, he]; exact ig (by omega)
    · have he : ∀ p, run (par f g) p = run f p := fun p => by
        rw [run, free_is_skip (e:=g) (by omega)]; exact join_right _ _
      simp only [Same, he]; exact ih (by omega)

def decode (q : Point) : Program :=
  if q = ⟨2,2⟩ then skip else
  if q = ⟨0,1⟩ then first else
  if q = ⟨1,0⟩ then second else
  if q = ⟨-1,0⟩ then win else
  if q = ⟨0,-1⟩ then reverseAB else
  if q = ⟨-2,0⟩ then par first first else
  if q = ⟨0,-2⟩ then par second second else simultaneous

theorem a_twice (p : Point) : a (a p) = a p := a_on_left (Int.min_le_right _ _)
theorem b_twice (p : Point) : b (b p) = b p := b_on_bottom (Int.min_le_right _ _)
theorem join_comm (p q r : Point) : join p q r = join p r q := by
  apply point_eq <;> simp only [join] <;> omega

theorem same_eval {e : Program} {f : Point → Point} (he : Same e f) (p : Point) :
    run e p = f p := he p

theorem decode_two (e : Program) (hc : cost e ≤ 2) (p : Point) :
    run e p = run (decode (run e ⟨2,2⟩)) p := by
  induction e with
  | skip | first | second => rfl
  | seq f g ih ig =>
    rw [cost] at hc
    by_cases hf : cost f = 0
    · simp only [run, same_eval (free_is_skip hf), id_eq]; exact ig (by omega)
    by_cases hg : cost g = 0
    · simp only [run, same_eval (free_is_skip hg), id_eq]; exact ih (by omega)
    rcases single_op f (by omega) with hf | hf | hf <;>
      rcases single_op g (by omega) with hg | hg | hg <;>
        simp only [run, same_eval hf, same_eval hg, id_eq, a_twice, b_twice] <;> rfl
  | par f g ih ig =>
    rw [cost] at hc
    by_cases hf : cost f = 0
    · simp only [run, same_eval (free_is_skip hf), id_eq, join_left]; exact ig (by omega)
    by_cases hg : cost g = 0
    · simp only [run, same_eval (free_is_skip hg), id_eq, join_right]; exact ih (by omega)
    rcases single_op f (by omega) with hf | hf | hf <;>
      rcases single_op g (by omega) with hg | hg | hg <;>
        simp only [run, same_eval hf, same_eval hg, id_eq, join_left, join_right] <;>
          first | rfl | exact join_comm _ _ _

theorem two_complete : Complete [⟨2,2⟩] 2 := by
  intro f g hf hg ha p
  rw [decode_two f hf p,decode_two g hg p,ha _ (by simp : (⟨2,2⟩ : Point) ∈ [⟨2,2⟩])]

theorem one_point_limit (n : Nat) : (∃ p, Complete [p] n) ↔ n ≤ 2 := by
  constructor
  · rintro ⟨p,hp⟩
    apply Nat.le_of_not_lt; intro hc
    obtain ⟨f,g,hf,hg,he,h₁,h₂⟩ := price_one_impossible p
    have := price_same (hp f g (by omega) (by omega) (by simpa [Agrees] using he))
    omega
  · exact fun hc => ⟨⟨2,2⟩,fun f g hf hg => two_complete f g (by omega) (by omega)⟩

/- Evaluation bounds -/
def Window (m : Nat) (p : Point) : Prop :=
  -64 - 64 * (m : Int) ≤ p.x ∧ p.x ≤ 64 ∧ -64 - 64 * (m : Int) ≤ p.y ∧ p.y ≤ 64

theorem window_step {m : Nat} {p : Point} (hw : Window m p) (e : Program) :
    Window (m + cost e) (run e p) := by
  have h₁ := loss e (by decide) hw.2.1 hw.2.2.2
  have h₂ := decreases e p
  unfold Window at *
  omega

def Small (p : Point) : Prop :=
  -4160 ≤ p.x ∧ p.x ≤ 64 ∧ -4160 ≤ p.y ∧ p.y ≤ 64

def Visit : Program → Point → Prop
  | seq f g,p => Small p ∧ Visit f p ∧ Visit g (run f p)
  | par f g,p => Small p ∧ Visit f p ∧ Visit g p
  | skip,p | first,p | second,p => Small p

theorem window_small {m : Nat} {p : Point} (hw : Window m p) (hc : m ≤ 64) :
    Small p := by unfold Small Window at *; omega

theorem bounded_visit (e : Program) {p : Point} {m : Nat} (hw : Window m p)
    (hc : m + cost e ≤ 64) : Visit e p ∧ Small (run e p) := by
  refine ⟨?_,window_small (window_step hw e) hc⟩
  induction e generalizing m p with
  | skip | first | second =>
    rw [Visit]; exact window_small hw (by omega)
  | seq f g ih ig =>
    rw [cost] at hc
    rw [Visit]
    exact ⟨window_small hw (by omega),ih hw (by omega),ig (window_step hw f) (by omega)⟩
  | par f g ih ig =>
    rw [cost] at hc
    rw [Visit]
    exact ⟨window_small hw (by omega),ih hw (by omega),ig hw (by omega)⟩

theorem bounded_join {u v w : Int}
    (hu : -4160 ≤ u ∧ u ≤ 64) (hv : -4160 ≤ v ∧ v ≤ 64)
    (hw : -4160 ≤ w ∧ w ≤ 64) :
    -8320 ≤ v+w ∧ v+w ≤ 128 ∧ -8384 ≤ v+w-u ∧ v+w-u ≤ 4288 := by omega

theorem bounded_shift {u : Int} (hu : -4160 ≤ u ∧ u ≤ 64) :
    -8320 ≤ 2*u ∧ 2*u ≤ 128 ∧ -256 ≤ -2*max (2*u) 0 ∧ -2*max (2*u) 0 ≤ 0 := by omega

theorem fits_necessary {e : Program} {xs ys : List Nat} (r : Form e xs ys) : Fits xs ys := by
  obtain ⟨us,vs,s,hv⟩ := fitting_form e
  have hp := (profile_iff r s).mp (fun _ => rfl)
  unfold Fits
  rw [weight_perm hp.1, weight_perm hp.2, hp.1.count_eq, hp.2.count_eq]
  exact hv

theorem form_perm {e : Program} {xs ys us vs : List Nat} (r : Form e xs ys)
    (hx : xs.Perm us) (hy : ys.Perm vs) : Form e us vs := by
  have ha : us = [] → xs = [] := fun h => List.eq_nil_of_length_eq_zero (by rw [hx.length_eq,h];rfl)
  have hb : vs = [] → ys = [] := fun h => List.eq_nil_of_length_eq_zero (by rw [hy.length_eq,h];rfl)
  have hc : xs = [] → us = [] := fun h => List.eq_nil_of_length_eq_zero (by rw [←hx.length_eq,h];rfl)
  have hd : ys = [] → vs = [] := fun h => List.eq_nil_of_length_eq_zero (by rw [←hy.length_eq,h];rfl)
  constructor
  · intro p; rw [r.eval]
    apply point_eq <;> simp only [model,mass_perm _ hx,mass_perm _ hy]
  · rw [←hx.length_eq,←hy.length_eq]; exact r.budget
  · exact fun k hk => r.bounds k ((hx.append hy).mem_iff.mpr hk)
  · exact fun hn => r.endX (fun h => hn (hc h))
  · exact fun hn => r.endY (fun h => hn (hd h))
  · exact fun hn k hk => r.pureX (hb hn) k (hx.mem_iff.mpr hk)
  · exact fun hn k hk => r.pureY (ha hn) k (hy.mem_iff.mpr hk)

theorem form_flip {e : Program} {xs ys : List Nat} (r : Form e xs ys) :
    Form (flip e) ys xs := by
  constructor
  · intro p; rw [flip_run,r.eval]
    apply point_eq <;> simp only [model,mirror] <;> omega
  · rw [flip_cost,Nat.add_comm]; exact r.budget
  · intro k hk; rw [flip_cost]; apply r.bounds
    simpa [List.mem_append,or_comm] using hk
  · intro h p; rw [flip_run]; exact r.endY h _
  · intro h p; rw [flip_run]; exact r.endX h _
  · exact r.pureY
  · exact r.pureX

theorem pile_form (n : Nat) : Form (pile n) (List.replicate n 0) [] := by
  constructor
  · intro p; rw [pile_eval,model_a]
  · simp [pile_cost]
  · intro k hk
    simp only [List.append_nil,List.mem_replicate] at hk
    rw [pile_cost]; omega
  · intro h p
    have hn : 1 ≤ n := by by_cases h₀ : n = 0 <;> first | omega | simp [h₀] at h
    have hp : 0 ≤ ramp p.x := by unfold ramp; omega
    have he := Int.mul_le_mul_of_nonneg_right (show (1:Int) ≤ n by omega) hp
    rw [pile_eval]
    simp only [manyA]; unfold ramp at *; omega
  · simp
  · intro _ k hk; exact (List.mem_replicate.mp hk).2
  · simp

theorem block_form (n m : Nat) :
    ∃ e, Form e (List.replicate n 0) (List.replicate m n) := by
  by_cases hn : n = 0
  · subst n
    exact ⟨_,form_flip (pile_form m)⟩
  · have r := form_seq_first (pile_form n) (form_flip (pile_form m)) (by simp [hn])
    simp only [List.length_replicate] at r
    exact ⟨_,r⟩

def remove_all (k : Nat) (xs : List Nat) := xs.filter (fun x => !(x == k))

theorem remove_mem (k x : Nat) (xs : List Nat) :
    x ∈ remove_all k xs ↔ x ∈ xs ∧ x ≠ k := by simp [remove_all]

theorem partition (k : Nat) (xs : List Nat) :
    ((List.replicate (xs.count k) k) ++ remove_all k xs).Perm xs := by
  have ha : (xs.filter (fun x => x == k)) = List.replicate (xs.count k) k := by
    rw [List.count_eq_length_filter]
    apply List.eq_replicate_of_mem
    intro a he; exact beq_iff_eq.mp (List.mem_filter.mp he).2
  rw [← ha]; exact List.filter_append_perm _ _

theorem disjoint_weight (k m : Nat) (xs : List Nat) (hk : k ∉ xs) (hm : 0 < m) :
    weight (List.replicate m k ++ xs) = k + weight xs := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [List.replicate_succ,List.cons_append,weight]
    by_cases hz : m = 0
    · simp [hz,hk]
    · have he : k ∈ List.replicate m k ++ xs :=
        List.mem_append.mpr (.inl (List.mem_replicate.mpr ⟨hz,rfl⟩))
      simp only [he,↓reduceIte]; exact ih (by omega)

theorem remove_weight (k : Nat) (xs : List Nat) (hk : k ∈ xs) :
    weight xs = k + weight (remove_all k xs) := by
  exact (weight_perm (partition k xs)).symm.trans (disjoint_weight _ _ _
    (by simp [remove_mem]) (List.count_pos_iff.mpr hk))

theorem single_side (n : Nat) (ys : List Nat) (hb : weight ys ≤ n) :
    ∃ e, Form e (List.replicate n 0) ys := by
  suffices ∀ m, ∀ (t : Nat) (zs : List Nat), zs.length ≤ m → weight zs ≤ t →
      ∃ e, Form e (List.replicate t 0) zs from this _ n ys (Nat.le_refl _) hb
  intro m
  induction m with
  | zero =>
    intro t zs hl _
    have he : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst zs; exact ⟨_,pile_form t⟩
  | succ m ih =>
    intro t zs hl hw
    cases zs with
    | nil => exact ⟨_,pile_form t⟩
    | cons k tail =>
      let us := k :: tail
      have hp : k ∈ us := by simp [us]
      have he := remove_weight k us hp
      have hk := List.count_pos_iff.mpr hp
      have hq := (partition k us).length_eq
      rw [List.length_append,List.length_replicate] at hq
      change us.length ≤ m + 1 at hl
      change weight us ≤ t at hw
      obtain ⟨f,r⟩ := block_form k (us.count k)
      obtain ⟨g,s⟩ := ih (t-k) (remove_all k us) (by omega) (by omega)
      refine ⟨_,form_perm (form_par r s) ?_ (partition k us)⟩
      rw [List.replicate_append_replicate, show k+(t-k) = t by omega]

theorem remove_zero (xs : List Nat) : weight (remove_all 0 xs) = weight xs := by
  by_cases h₀ : 0 ∈ xs
  · have := remove_weight 0 xs h₀; omega
  · have hp := partition 0 xs
    rw [List.count_eq_zero_of_not_mem h₀,List.replicate_zero,List.nil_append] at hp
    exact weight_perm hp

theorem fits_sufficient {xs ys : List Nat} (h : Fits xs ys) : ∃ e, Form e xs ys := by
  obtain ⟨f,r⟩ := single_side (xs.count 0) (remove_all 0 ys) (by rw [remove_zero]; exact h.2)
  obtain ⟨g,s⟩ := single_side (ys.count 0) (remove_all 0 xs) (by rw [remove_zero]; exact h.1)
  exact ⟨_,form_perm (form_par r (form_flip s)) (partition 0 xs)
    (List.perm_append_comm.trans (partition 0 ys))⟩

theorem realizable_iff (xs ys : List Nat) :
    (∃ e, Form e xs ys ∧ cost e = xs.length + ys.length) ↔ Fits xs ys := by
  constructor
  · rintro ⟨e,r,_⟩; exact fits_necessary r
  · intro h
    obtain ⟨f,r⟩ := fits_sufficient h
    obtain ⟨d,he,hd⟩ := attain f
    obtain ⟨us,vs,s⟩ := normal_form d
    obtain ⟨hx,hy⟩ := (profile_iff r s).mp he
    rw [form_price r] at hd
    exact ⟨d,form_perm s hx.symm hy.symm,by omega⟩

theorem neg_ctrl_missing_zeros : ¬(∃ e, Form e [0,0,0,0] [2,3]) := by
  rintro ⟨e,r⟩
  exact (by unfold Fits; decide : ¬Fits [0,0,0,0] [2,3]) (fits_necessary r)

theorem shared_prefix : ∃ e, Form e [0,0] [2,2,2] ∧ cost e = 5 :=
  (realizable_iff [0,0] [2,2,2]).mpr (by unfold Fits; decide)

/- Decision procedure -/
def testsFor (n : Nat) : List Point :=
  if n ≤ 2 then [⟨2,2⟩] else testSet n

theorem tests_for_price {f g : Program} {n : Nat} (hf : price f ≤ ↑n) (hg : price g ≤ ↑n) :
    Agrees (testsFor n) f g ↔ ∀ p, run f p = run g p := by
  unfold testsFor
  split
  · constructor
    · intro ha p
      obtain ⟨d,he,hd⟩ := attain f
      obtain ⟨c,hv,hc⟩ := attain g
      rw [he, hv]
      apply two_complete d c (by omega) (by omega) _ p
      intro q hq; rw [← he,← hv]; exact ha q hq
    · exact fun he p _ => he p
  · exact test_by_price (by omega) hf hg

theorem tests_bound {n : Nat} (hn : n ≤ 64) :
    (testsFor n).length ≤ 126 ∧
    ∀ p ∈ testsFor n, Window 0 p := by
  unfold testsFor
  split
  · simp [Window]
  · constructor
    · rw [test_length]; omega
    · intro p hp
      simp only [testSet,List.mem_append,List.mem_map,List.mem_range] at hp
      rcases hp with ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩ <;> simp only [Window] <;> omega

theorem comparison {f g : Program} (hf : cost f ≤ 64) (hg : cost g ≤ 64) :
    ∃ n : Nat, (n : Int) = max (price f) (price g) ∧
      (Agrees (testsFor n) f g ↔ ∀ p, run f p = run g p) ∧
      (testsFor n).length ≤ 126 ∧ ∀ p ∈ testsFor n, Visit f p ∧ Visit g p := by
  obtain ⟨_,_,h₁⟩ := attain f
  obtain ⟨_,_,h₂⟩ := attain g
  let n := (max (price f) (price g)).toNat
  have he : (n : Int) = max (price f) (price g) := by unfold n; omega
  have h₃ := price_bound f
  have h₄ := price_bound g
  have ht := tests_bound (n:=n) (by omega)
  refine ⟨n,he,tests_for_price (by omega) (by omega),ht.1,?_⟩
  intro p hp
  exact ⟨(bounded_visit f (ht.2 p hp) (by omega)).1,(bounded_visit g (ht.2 p hp) (by omega)).1⟩

#print axioms point_eq
#print axioms half_nonneg
#print axioms half_zero
#print axioms half_pos
#print axioms half_lt
#print axioms a_on_left
#print axioms b_on_bottom
#print axioms join_left
#print axioms join_right
#print axioms decreases
#print axioms fixed
#print axioms target_fixed
#print axioms bottom_stable
#print axioms left_step
#print axioms below_preserved
#print axioms par_below
#print axioms shape_transfer
#print axioms within
#print axioms strict_y
#print axioms classify
#print axioms sufficient
#print axioms obstruction
#print axioms necessary
#print axioms one_probe_iff
#print axioms public_probe
#print axioms exact_on_panel
#print axioms neg_ctrl_small_x
#print axioms neg_ctrl_rounding
#print axioms neg_ctrl_shadow
#print axioms neg_ctrl_order
#print axioms neg_ctrl_parallel
#print axioms mass_app
#print axioms mass_copies
#print axioms mass_idle
#print axioms mass_axis
#print axioms mass_perm
#print axioms ramp_zero
#print axioms model_left
#print axioms model_bottom
#print axioms model_a
#print axioms model_b
#print axioms model_ab
#print axioms model_ba
#print axioms model_par
#print axioms form_transfer
#print axioms form_par
#print axioms form_seq_first
#print axioms form_seq_second
#print axioms weight_append
#print axioms weight_copies
#print axioms weight_zeros
#print axioms weight_perm
#print axioms fit_swap
#print axioms fit_append
#print axioms fit_block
#print axioms fitting_form
#print axioms normal_form
#print axioms unit_axis
#print axioms two_unit_gap
#print axioms curvature
#print axioms anchor_12
#print axioms anchor_21
#print axioms sample_y
#print axioms sample_x
#print axioms recover
#print axioms test_length
#print axioms test_points
#print axioms model_complete
#print axioms upper
#print axioms flip_cost
#print axioms flip_run
#print axioms pile_cost
#print axioms pair_cost
#print axioms pile_eval
#print axioms bend_eval
#print axioms half_balance
#print axioms pair_equal_iff
#print axioms pair_different
#print axioms flip_different
#print axioms band_order
#print axioms disjoint
#print axioms band_hits
#print axioms separated
#print axioms count_hits
#print axioms lower
#print axioms no_finite_suite
#print axioms symmetric_counter
#print axioms neg_ctrl_too_few
#print axioms neg_ctrl_idempotent_par
#print axioms shift_a
#print axioms shift_b
#print axioms neg_ctrl_round_to_zero
#print axioms loss
#print axioms box
#print axioms free_is_skip
#print axioms min_cost
#print axioms win_optimal
#print axioms public_targets
#print axioms public_scores
#print axioms public_costs
#print axioms public_inputs_exact
#print axioms public_qualified
#print axioms neg_ctrl_two_steps
#print axioms form_price
#print axioms price_bound
#print axioms price_par
#print axioms price_same
#print axioms flip_pile
#print axioms seq_left_price
#print axioms seq_right_price
#print axioms attain
#print axioms minimum_cost
#print axioms neg_ctrl_cost_is_not_identity
#print axioms shadow_two
#print axioms price_two
#print axioms price_one_impossible
#print axioms profile_iff
#print axioms test_by_price
#print axioms neg_ctrl_three_costs
#print axioms single_op
#print axioms a_twice
#print axioms b_twice
#print axioms join_comm
#print axioms same_eval
#print axioms decode_two
#print axioms two_complete
#print axioms one_point_limit
#print axioms window_step
#print axioms window_small
#print axioms bounded_visit
#print axioms bounded_join
#print axioms bounded_shift
#print axioms fits_necessary
#print axioms form_perm
#print axioms form_flip
#print axioms pile_form
#print axioms block_form
#print axioms remove_mem
#print axioms partition
#print axioms disjoint_weight
#print axioms remove_weight
#print axioms single_side
#print axioms remove_zero
#print axioms fits_sufficient
#print axioms realizable_iff
#print axioms neg_ctrl_missing_zeros
#print axioms shared_prefix
#print axioms tests_for_price
#print axioms tests_bound
#print axioms comparison
end ArtisanProbes
