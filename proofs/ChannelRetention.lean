import Std

/- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
I use the Channel, ValuePath and Orientation models from my CPU15M
experiments. The policy and affine bounds reproduce the dependency
closure from omega-loom at 5ab461b13932b1a4b104f84e0caf0a0973d691f6.
The one-file edition prints the dependencies of the bounds as well.
The new Retention section checks an aligned hit ledger. No measurement
or statement about training exposure follows from the integer model.
-/

/- Abstract model for kvPatch, pathFold and quoteFold. The tail at one
step is a deterministic function of its previous state, the fixed
prefix and a tuple of keys and values at one earlier position. This
does not prove the floating-point implementation or a new accuracy
claim. The endpoint hashes and channel equality are executable checks. -/
namespace Channel

def run {S A : Type} (update : Nat → S → A → S)
    (initial : S) (supply : Nat → A) : Nat → S
  | 0 => initial
  | k+1 => update k (run update initial supply k) (supply k)

theorem prefix_closed {S A : Type} (u : Nat → S → A → S) (s : S)
    (a b : Nat → A) (n : Nat) (h : ∀ i, i < n → a i = b i) :
    run u s a n = run u s b n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [run]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

def supply {A : Type} (x y : Nat → Nat → A) (f : Nat → Nat → Bool) :=
  fun i h => if f i h then y i h else x i h

theorem all_swapped {S A : Type} (u : Nat → S → (Nat → A) → S)
    (s : S) (x y : Nat → Nat → A) (f : Nat → Nat → Bool)
    (n : Nat) (ok : ∀ i, i < n → ∀ h, f i h = true) :
    run u s (supply x y f) n = run u s y n := by
  apply prefix_closed
  intro i hi
  funext h
  simp [supply, ok i hi h]

theorem none_swapped {S A : Type} (u : Nat → S → (Nat → A) → S)
    (s : S) (x y : Nat → Nat → A) (f : Nat → Nat → Bool)
    (n : Nat) (ok : ∀ i, i < n → ∀ h, f i h = false) :
    run u s (supply x y f) n = run u s x n := by
  apply prefix_closed
  intro i hi
  funext h
  simp [supply, ok i hi h]

def layer (i : Nat) :=
  if i < 2 then i else if i < 14 then 2 + (i-2)%4 else i-8

theorem repeated_call (k : Nat) (p : 2 ≤ k) (q : k < 6) :
    layer k = k ∧ layer (k+4) = k ∧ layer (k+8) = k := by
  unfold layer
  repeat' first | split | omega

theorem exact_calls (i k : Nat) (a : i < 16) (p : 2 ≤ k) (q : k < 6) :
    (layer i = k ↔ i = k ∨ i = k + 4 ∨ i = k + 8) := by
  unfold layer
  repeat' first | split | omega

theorem label_index (k p : Nat) (hp : p < 256) :
    514 + k * 257 < 515 + k * 257 + p ∧
    515 + k * 257 + p < 514 + (k+1) * 257 := by omega

theorem distinct_block_indices (k l p q : Nat) (hp : p < 256) (hq : q < 256)
    (h : 515 + k * 257 + p = 515 + l * 257 + q) : k = l ∧ p = q := by omega

def changes (score : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => changes score n + (score (n+1) - score n)

theorem telescope (s : Nat → Int) (n : Nat) :
    changes s n = s n - s 0 := by
  induction n with
  | zero => simp [changes]
  | succ k ih => rw [changes, ih]; omega

theorem order_totals (f g : Nat → Int) (n : Nat)
    (a : f 0 = g 0) (b : f n = g n) : changes f n = changes g n := by
  rw [telescope, telescope, a, b]

def interaction (a b c d : Int) := d - b - c + a

theorem difference_of_differences (a b c d : Int) :
    (d-c) - (b-a) = interaction a b c d := by
  unfold interaction
  omega

theorem additive_iff (a b c d : Int) :
    d-a = (b-a) + (c-a) ↔ interaction a b c d = 0 := by
  unfold interaction
  omega

theorem two_roundings (a b x y : Int) (ha : a-1 ≤ x)
    (hb : y ≤ b+1) (h : a-b > 2) : y < x := by omega

theorem reuse_discrepancy (g a b c w x y z : Int)
    (hg : g-1 ≤ w) (ha : x ≤ a+1) (hb : y ≤ b+1) (hc : z ≤ c+1)
    (h : g - a - b - c > 4) : w > x + y + z := by omega

theorem three_way_recovery (a b c d e f g h : Int) :
    a + (b-a) + (c-a) + (e-a) + interaction a b c d +
      interaction a b e f + interaction a c e g +
      (interaction e f g h - interaction a b c d) = h := by
  unfold interaction
  omega

theorem contextual_change (a b c d : Int) (old : b - a < 0) (now : d - c > 0) :
    interaction a b c d > 0 := by unfold interaction; omega

theorem common_context (winner3 winner4 parent3 parent4 : Nat)
    (lost : winner4 = 34 ∧ parent4 ≠ 34)
    (both : winner3 ≠ 34 ∧ parent3 ≠ 34) :
    (winner3 = 34 ↔ parent3 = 34) ∧ ¬(winner4 = 34 ↔ parent4 = 34) := by
  omega

theorem head_key (x y h j : Nat) (a : h < 12) (b : j < 12) :
    12 * x + h = 12 * y + j ↔ x = y ∧ h = j := by omega

end Channel
#print axioms Channel.prefix_closed
#print axioms Channel.all_swapped
#print axioms Channel.none_swapped
#print axioms Channel.repeated_call
#print axioms Channel.exact_calls
#print axioms Channel.label_index
#print axioms Channel.distinct_block_indices
#print axioms Channel.telescope
#print axioms Channel.order_totals
#print axioms Channel.difference_of_differences
#print axioms Channel.additive_iff
#print axioms Channel.two_roundings
#print axioms Channel.reuse_discrepancy
#print axioms Channel.three_way_recovery
#print axioms Channel.contextual_change
#print axioms Channel.common_context
#print axioms Channel.head_key

/- Integer abstraction of layer 3 head 7 in channelCheck. At a fixed
   incoming state the attention weights are functions of Q and K alone.
   The sums model one output of a bias-free value path. They do not
   model IEEE evaluation, tokenization, or the choice of attention weights. -/
namespace ValuePath

def vAddr (j i : Nat) : Nat := 58219408 + 8*j + 3072*i
def oAddr (j i : Nat) : Nat := 60085392 + 3072*j + 8*i

def vSum (ts : List Nat) (a : Nat → Int) (v : Nat → Nat → Int) (j : Nat) : Int :=
  (ts.map fun t => a t * v t j).sum

def project (ts js : List Nat) (a : Nat → Int)
    (v : Nat → Nat → Int) (o : Nat → Int) : Int :=
  (js.map fun j => vSum ts a v j * o j).sum

def eraseV (c : Nat) (v : Nat → Nat → Int) : Nat → Nat → Int :=
  fun t j => if j = c then 0 else v t j

def eraseO (c : Nat) (o : Nat → Int) : Nat → Int :=
  fun j => if j = c then 0 else o j

/- Four rounded frozen readouts at NT 84. Role true uses text.
   A true toggle replaces V at the digit on call 3 (mask 2). -/
def y3 (role : Bool) (toggle : Bool) : Int :=
  if role then (if !toggle then -8201497541 else -7890554366)
  else (if !toggle then -7297131812 else -7311314243)

def changed (role : Bool) := y3 role true - y3 role false

/- kept is true at unprotected sites, and at a protected site exactly
   when the candidate retained its hit. -/
def wins (n : Nat) (kept : Nat → Bool) : Prop :=
  ∀ j < n, kept j = true
theorem v_no_alias (j l i k : Nat) (hj : j < 32) (hl : l < 32)
    (h : vAddr j i = vAddr l k) : j = l ∧ i = k := by
  unfold vAddr at h
  omega

theorem o_no_alias (j l i k : Nat) (hi : i < 384) (hk : k < 384)
    (h : oAddr j i = oAddr l k) : j = l ∧ i = k := by
  unfold oAddr at h
  omega

theorem separate_bytes (j i u v : Nat) (hj : j < 32) (hi : i < 384) :
    vAddr j i + 8 ≤ oAddr u v := by
  unfold vAddr oAddr
  omega

theorem survives_gate (kept : Nat → Bool) (h : kept 195 = false) :
    ¬ wins 256 kept := by
  intro all
  have q := all 195 (by decide)
  simp [h] at q

theorem trade (c : Int) (h : c = -3761839) :
    (113:Nat) - 1 + 2 > 113 ∧ c < 0 ∧ (113:Nat) - 1 < 113 := by omega

theorem silent (ts : List Nat) (a : Nat → Int) (v : Nat → Nat → Int) (c : Nat) :
    vSum ts a (eraseV c v) c = 0 := by
  unfold vSum
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    simp [eraseV]

theorem keep (ts : List Nat) (a : Nat → Int)
    (v : Nat → Nat → Int) (c j : Nat) (h : j ≠ c) :
    vSum ts a (eraseV c v) j = vSum ts a v j := by
  simp [vSum, eraseV, h]

theorem same_term (ts : List Nat) (a : Nat → Int)
    (v : Nat → Nat → Int) (o : Nat → Int) (c j : Nat) :
    vSum ts a (eraseV c v) j * o j = vSum ts a v j * eraseO c o j := by
  by_cases h : j = c
  · subst j
    rw [silent]
    simp [eraseO]
  · rw [keep ts a v c j h]
    simp [eraseO, h]

theorem same_project (ts js : List Nat) (a : Nat → Int)
    (v : Nat → Nat → Int) (o : Nat → Int) (c : Nat) :
    project ts js a (eraseV c v) o = project ts js a v (eraseO c o) := by
  unfold project
  have eqTerms : (fun j => vSum ts a (eraseV c v) j * o j) =
      (fun j => vSum ts a v j * eraseO c o j) := by
    funext j
    exact same_term ts a v o c j
  rw [eqTerms]

theorem same_recurrent {S : Type} (calls ts js : List Nat) (s : S) (c : Nat)
    (a : S → Nat → Nat → Int) (v : S → Nat → Nat → Nat → Int)
    (o : S → Nat → Nat → Int) (next : S → Nat → Int → S) :
    calls.foldl (fun x t => next x t (project ts js (a x t) (eraseV c (v x t)) (o x t))) s =
    calls.foldl (fun x t => next x t (project ts js (a x t) (v x t) (eraseO c (o x t)))) s := by
  apply congrArg (fun step : S → Nat → S => calls.foldl step s)
  funext x t
  exact congrArg (next x t) (same_project ts js (a x t) (v x t) (o x t) c)

theorem fourth_difference (a b c d : Int) :
    (b-a)-(d-c) = (b-d)-(a-c) := by omega

theorem origin_sign : changed true > 0 ∧ changed false < 0 := by decide

theorem no_keyword_invariant : ¬ ∃ d : Int, ∀ r, changed r = d := by
  rintro ⟨d,h⟩
  have h1 := h true
  have h2 := h false
  have s := origin_sign
  omega

theorem key_separation :
    (-7647598174 : Int) - (-7525119229) < 0 ∧
    (-7452193757 : Int) - (-7572030789) > 0 ∧
    (10:Nat) ^^^ 4 = 14 ∧ (115:Nat) ^^^ 4 = 119 := by decide

theorem rounded_contrast (a b c d e f g h : Int)
    (al : a - 1 ≤ e) (ah : e ≤ a + 1)
    (bl : b - 1 ≤ f) (bh : f ≤ b + 1)
    (cl : c - 1 ≤ g) (ch : g ≤ c + 1)
    (dl : d - 1 ≤ h) (dh : h ≤ d + 1) :
    (b-a)-(d-c)-4 ≤ (f-e)-(h-g) ∧
    (f-e)-(h-g) ≤ (b-a)-(d-c)+4 := by omega

theorem signed_endpoints :
    (-7235474680 : Int) - (-8201497541) = 966022861 ∧
    (-7362402728 : Int) - (-7297131812) = -65270916 ∧
    (966022861 : Int) - (-65270916) = 1031293777 := by decide
end ValuePath

#print axioms ValuePath.v_no_alias
#print axioms ValuePath.o_no_alias
#print axioms ValuePath.separate_bytes
#print axioms ValuePath.survives_gate
#print axioms ValuePath.trade
#print axioms ValuePath.silent
#print axioms ValuePath.keep
#print axioms ValuePath.same_term
#print axioms ValuePath.same_project
#print axioms ValuePath.same_recurrent
#print axioms ValuePath.fourth_difference
#print axioms ValuePath.origin_sign
#print axioms ValuePath.no_keyword_invariant
#print axioms ValuePath.key_separation
#print axioms ValuePath.rounded_contrast
#print axioms ValuePath.signed_endpoints

/- Orientation, observable and finite checks. The two signed coordinates
   abstract turnPair at its exact integer steps. They do not assert a
   physical mechanism in CK03. The last comparisons use the printed
   decimal bounds from turn and rounded differences from axes. -/
namespace Orientation
abbrev Pair := Int × Int
def step (p : Pair) : Pair := (-p.2, p.1)
def visible (p : Pair) : Bool := decide (p.2 ≠ 0)
def home : Pair := (1,0)
def delta (a b c d : Int) := (c - a) - (d - b)
abbrev Four := Int × Int × Int × Int
def iMul : Four → Four | (a,b,c,d) => (-b,a,-d,c)
def jMul : Four → Four | (a,b,c,d) => (-c,d,a,-b)
def iInv : Four → Four | (a,b,c,d) => (b,-a,d,-c)
def jInv : Four → Four | (a,b,c,d) => (c,-d,-a,b)
def loop (v : Four) := jInv (iInv (jMul (iMul v)))

theorem two (p : Pair) : step (step p) = (-p.1,-p.2) := by rfl
theorem four (p : Pair) : step (step (step (step p))) = p := by
  simp [step]
theorem short_readout (p : Pair) : visible (step (step p)) = visible p := by
  simp [step,visible]
theorem two_neq (p : Pair) (nz : p ≠ (0,0)) : step (step p) ≠ p := by
  intro h
  apply nz
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp [step] at h1 h2
  exact Prod.ext (by omega) (by omega)
theorem bit_toggle (b : Bool) : (!(!b)) = b := by cases b <;> rfl
theorem label_loop : ((0:Nat), (2:Nat), (3:Nat), (1:Nat), (0:Nat)) =
    (0, 0 ^^^ 2, 2 ^^^ 1, 3 ^^^ 2, 1 ^^^ 1) := by decide
theorem inverse_i (v : Four) : iInv (iMul v) = v := by
  obtain ⟨a,b,c,d⟩ := v
  simp [iInv,iMul]
theorem inverse_j (v : Four) : jInv (jMul v) = v := by
  obtain ⟨a,b,c,d⟩ := v
  simp [jInv,jMul]
theorem commutator (a b c d : Int) : loop (a,b,c,d) = (-a,-b,-c,-d) := by
  simp [loop,iMul,jMul,iInv,jInv]
theorem two_squares (v : Four) : loop (loop v) = v := by
  obtain ⟨a,b,c,d⟩ := v
  simp [commutator]
theorem pairwise (a b c d : Int) : delta a b c d = (c - d) - (a - b) := by
  unfold delta
  omega
theorem reverse (a b c d : Int) : delta b a d c = -delta a b c d := by
  unfold delta
  omega
theorem compare_third (a b c x y z : Int) :
    delta a b x y - delta a c x z = delta c b z y := by
  unfold delta
  omega
theorem scalar_cycle (a b c d : Int) : (b-a)+(c-b)+(d-c)+(a-d) = 0 := by
  omega
theorem printed_bound (d : Int) (lo : 11650124178 ≤ d) (hi : d ≤ 576683894978255) :
    0 < d ∧ d < 1000000000000000 ∧ 999000000000000000 < 1000000000000000000 - d := by
  omega
theorem contrast (x y : Int) (space : x ≥ 532812615) (under : y ≤ -15692907) :
    0 < x ∧ y < 0 ∧ 548505521 < x - y := by omega
end Orientation

#print axioms Orientation.two
#print axioms Orientation.four
#print axioms Orientation.short_readout
#print axioms Orientation.two_neq
#print axioms Orientation.bit_toggle
#print axioms Orientation.label_loop
#print axioms Orientation.inverse_i
#print axioms Orientation.inverse_j
#print axioms Orientation.commutator
#print axioms Orientation.two_squares
#print axioms Orientation.pairwise
#print axioms Orientation.reverse
#print axioms Orientation.compare_third
#print axioms Orientation.scalar_cycle
#print axioms Orientation.printed_bound
#print axioms Orientation.contrast

/- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
   A window has 256 aligned positions. A success is a top-1 match to the
   next-token label. Scores are nonnegative micro-nats. This model starts
   after the independent executable has verified the panel and both hashes. -/
namespace QueuePolicy

structure Site where
  label : Nat
  frozen : Nat
  parent : Nat
  proposal : Nat

def protect (s : Site) : Bool := s.frozen == s.label || s.parent == s.label
def pass (s : Site) : Bool := s.proposal == s.label
def missed (s : Site) : Bool := protect s && !pass s
def bits (s : Site) : Bool × Bool := (protect s, pass s)

def accepts (xs : List Site) (base prior next : Nat) : Prop :=
  xs.length = 256 ∧ (xs.filter missed).length = 0 ∧ next < base ∧ next < prior

theorem no_swaps (xs : List Site) (base prior next : Nat)
    (ok : accepts xs base prior next) (s : Site) (mem : s ∈ xs) :
    (s.frozen = s.label ∨ s.parent = s.label) → s.proposal = s.label := by
  intro protectedSite
  by_cases hit : s.proposal = s.label
  · exact hit
  have bad : s ∈ xs.filter missed := by
    exact List.mem_filter.mpr ⟨mem, by simp [missed, protect, pass, protectedSite, hit]⟩
  have empty := List.length_eq_zero_iff.mp ok.2.1
  rw [empty] at bad
  contradiction

/-- For normal binary32 scales the integer mantissa and signed nibble are
    unchanged. Exponent bias and the common 2^-23 factor cancel on both sides.
    The executable refuses zero-crossing and subnormal exponent adjustments. -/
theorem scaled_digit (mantissa q : Int) (e k : Nat) (safe : k < e) :
    q * mantissa * 2 ^ (e - k) * 2 ^ k = q * mantissa * 2 ^ e := by
  rw [Int.mul_assoc, ← Int.pow_add, Nat.sub_add_cancel (Nat.le_of_lt safe)]

theorem neg_ctrl_trade :
    let a : Site := ⟨10, 10, 0, 0⟩
    let b : Site := ⟨10, 0, 0, 10⟩
    ([a,b].filter protect).length = ([a,b].filter pass).length ∧
    ([a,b].filter missed).length = 1 := by decide

theorem neg_ctrl_parent_only :
    missed ⟨12, 3, 12, 4⟩ = true := by decide

theorem neg_ctrl_empty :
    ¬ accepts [] 4 3 2 := by simp [accepts]

#print axioms no_swaps
#print axioms scaled_digit
#print axioms neg_ctrl_trade
#print axioms neg_ctrl_parent_only
#print axioms neg_ctrl_empty
end QueuePolicy

/-
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  Mechanically emitted from canonical .espec by evidentia_frontend.
-/

namespace LoomPairBounds


theorem math_quote (penalty : Int) (err : Int) (h1 : (penalty >= 0)) (h2 : (err <= 100000)) : (((((4033288 - 5816569) - penalty) + err) + err) < 0) := by let _ := h1; let _ := h2; omega
theorem math_gain (penalty : Int) (err : Int) (h1 : (penalty >= 0)) (h2 : (err <= 100000)) : (((((1275391 - 7650798) - penalty) + err) + err) < 0) := by let _ := h1; let _ := h2; omega
theorem physics_quote (penalty : Int) (err : Int) (h1 : (penalty >= 0)) (h2 : (err <= 100000)) : (((((4033288 - 12949121) - penalty) + err) + err) < 0) := by let _ := h1; let _ := h2; omega
theorem physics_gain (penalty : Int) (err : Int) (h1 : (penalty >= 0)) (h2 : (err <= 100000)) : (((((437873 - 5708282) - penalty) + err) + err) < 0) := by let _ := h1; let _ := h2; omega

#print axioms math_quote
#print axioms math_gain
#print axioms physics_quote
#print axioms physics_gain
end LoomPairBounds


/- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
   p / q is a multiplier on the *whole* post-trunk addition in one route.
   The unit multiplier is the original local replay at quarter blend.
   Endpoints are measured nanologits. An additive error up to 100000
   nanologits on the favorable side is allowed at the queried multiplier.
   No assumption about the identity of other competitors is necessary. -/
namespace QueuePair

def upper (a b p q : Int) := a * (q-p) + b * p + 100000 * q

/-- At or above half the old hit is lost. Below half, the new hit is
    lost. These are necessary conditions even if ties favor the target. -/
theorem separated (a b c d p q : Int) (den : 0 < q)
    (falls : b ≤ a) (rises : c ≤ d)
    (oldHalf : a + b + 100000 + 100000 < 0)
    (newHalf : d + c + 100000 + 100000 < 0) :
    upper a b p q < 0 ∨ upper c d p q < 0 := by
  unfold upper
  by_cases h : q ≤ p+p
  · left
    have loss := Int.mul_nonneg (Int.sub_nonneg.mpr falls) (Int.sub_nonneg.mpr h)
    have strict := Int.mul_neg_of_neg_of_pos oldHalf den
    simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul] at loss strict ⊢
    omega
  · right
    have loss := Int.mul_nonneg (Int.sub_nonneg.mpr rises)
      (show 0 ≤ q-(p+p) by omega)
    have strict := Int.mul_neg_of_neg_of_pos newHalf den
    simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul] at loss strict ⊢
    omega

/-- Label 1224 against space and label 3577 against token 2568. -/
theorem math_pair (p q : Int) (den : 0 < q) :
    upper 4033288 (-5816569) p q < 0 ∨ upper (-7650798) 1275391 p q < 0 := by
  have a := LoomPairBounds.math_quote 0 100000 (by decide) (by decide)
  have b := LoomPairBounds.math_gain 0 100000 (by decide) (by decide)
  exact separated _ _ _ _ p q den (by decide) (by decide)
    (by simpa only [Int.sub_eq_add_neg, Int.neg_zero, Int.add_zero] using a)
    (by simpa only [Int.sub_eq_add_neg, Int.neg_zero, Int.add_zero] using b)

/-- Label 1224 against space and label 3875 against token 264. -/
theorem physics_pair (p q : Int) (den : 0 < q) :
    upper 4033288 (-12949121) p q < 0 ∨ upper (-5708282) 437873 p q < 0 := by
  have a := LoomPairBounds.physics_quote 0 100000 (by decide) (by decide)
  have b := LoomPairBounds.physics_gain 0 100000 (by decide) (by decide)
  exact separated _ _ _ _ p q den (by decide) (by decide)
    (by simpa only [Int.sub_eq_add_neg, Int.neg_zero, Int.add_zero] using a)
    (by simpa only [Int.sub_eq_add_neg, Int.neg_zero, Int.add_zero] using b)

/-- The witnesses can be in different windows. Both independent checks
    would force hits. A negative upper bound rules out one of them. -/
theorem incompatible (xs ys : List QueuePolicy.Site) (old new : QueuePolicy.Site)
    (f g h i j k : Nat) (u v : Int)
    (xo : old ∈ xs) (yn : new ∈ ys)
    (base : old.frozen = old.label) (prior : new.parent = new.label)
    (boundOld : old.proposal = old.label → 0 ≤ u)
    (boundNew : new.proposal = new.label → 0 ≤ v)
    (sep : u < 0 ∨ v < 0) :
    ¬ (QueuePolicy.accepts xs f g h ∧ QueuePolicy.accepts ys i j k) := by
  rintro ⟨left, right⟩
  have hu := boundOld (QueuePolicy.no_swaps _ _ _ _ left old xo (.inl base))
  have hv := boundNew (QueuePolicy.no_swaps _ _ _ _ right new yn (.inr prior))
  omega

#print axioms separated
#print axioms math_pair
#print axioms physics_pair
#print axioms incompatible
end QueuePair

/- Lengths are counts of *aligned* decisions. Equal total hits can
   coexist with losses even if the candidate's log loss goes down. -/
namespace Retention
abbrev Hit := Bool × Bool
def lost (z : Hit) := z.1 && !z.2
def gained (z : Hit) := !z.1 && z.2
def preserved (xs : List Hit) : Prop := ∀ x ∈ xs, x.1 = true → x.2 = true

theorem accounting (xs : List Hit) :
    (xs.filter Prod.fst).length + (xs.filter gained).length =
    (xs.filter Prod.snd).length + (xs.filter lost).length := by
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    obtain ⟨a,b⟩ := z
    cases a <;> cases b <;>
      simp only [List.filter_cons, lost, gained, Bool.not_true, Bool.not_false,
        Bool.false_and, Bool.true_and, Bool.false_eq_true, ite_false, ite_true,
        List.length_cons] at * <;> omega

theorem check_all (xs : List Hit) : preserved xs ↔ (xs.filter lost).length = 0 := by
  induction xs with
  | nil => simp [preserved]
  | cons z xs ih =>
    obtain ⟨a,b⟩ := z
    have h : ∀ x : Hit, preserved (x :: xs) ↔
        (x.1 = true → x.2 = true) ∧ preserved xs := by
      intro x
      simp [preserved]
    rw [h, ih]
    cases a <;> cases b <;> simp [lost]

theorem exact_requirement (xs : List Hit) :
    preserved xs ↔
    (xs.filter Prod.fst).length + (xs.filter gained).length =
    (xs.filter Prod.snd).length := by
  rw [check_all]
  have balance := accounting xs
  omega

def sameCount : List Hit := [(true,false),(false,true)]
def largerCount : List Hit := [(true,false),(false,true),(false,true)]

theorem neg_ctrl_net : ¬preserved sameCount ∧
    (sameCount.filter Prod.fst).length = (sameCount.filter Prod.snd).length := by
  rw [check_all]
  decide

theorem neg_ctrl_growth : ¬preserved largerCount ∧
    (largerCount.filter Prod.fst).length < (largerCount.filter Prod.snd).length := by
  rw [check_all]
  decide

theorem neg_ctrl_both : 113 - 1 + 2 = (113 - 0 + 1 : Nat) ∧ (1 : Nat) ≠ 0 := by decide
theorem neg_ctrl_keyword : ¬ (ValuePath.changed true = ValuePath.changed false) := by decide
theorem neg_ctrl_cancel :
    (529181768 - 172495508 - 69302126 : Int) ≠ 253450267 := by decide

theorem later_counts :
    (29170 : Nat) + 5 = 29175 ∧ 29170 + 6 = 29176 ∧
    (29162 : Nat) + 13 = 29175 ∧ 212 * 256 = (54272 : Nat) := by decide
theorem replay_counts :
    (47 : Nat) * 64 = 3008 ∧ 2953 + 55 = (3008 : Nat) ∧
    2455 + 553 = (3008 : Nat) ∧ 3354 + 741 = (4095 : Nat) := by decide
theorem erased_counts :
    (17 : Nat) = 12 + 5 ∧ (113 : Nat) - 1 + 2 = 114 ∧
    (113 : Nat) + 1 = 114 ∧ (-1650034 : Int) < -516641 ∧ (-516641 : Int) < 0 := by decide

#print axioms accounting
#print axioms check_all
#print axioms exact_requirement
#print axioms neg_ctrl_net
#print axioms neg_ctrl_growth
#print axioms neg_ctrl_both
#print axioms neg_ctrl_keyword
#print axioms neg_ctrl_cancel
#print axioms later_counts
#print axioms replay_counts
#print axioms erased_counts
end Retention
