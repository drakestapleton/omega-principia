-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
/- Exact natural-number model of src/su3_pair_collider.om.
   b counts thousandths of the coupling, r millionths of the rate.
   The product p*poly in the specification can exceed one word.
   The executable uses only the two smaller products in rounded. -/
namespace SU3PairGrid

def num (b : Nat) := b * (951000 + 496*b)
def den (b : Nat) := 9000000000 - 1080000*b
def linear (r : Nat) := 1000000000000 + 12000000*r
def poly (r : Nat) := linear r + r*r
def rounded (p v : Nat) := p*(v/1000000) + (p*(v%1000000)+999999)/1000000
def accept (b r : Nat) := rounded (num b) (poly r) ≤ den b*r

instance (b r : Nat) : Decidable (accept b r) :=
  inferInstanceAs (Decidable (rounded (num b) (poly r) ≤ den b*r))

theorem rounded_iff (p v y : Nat) :
    rounded p v ≤ y ↔ p*v ≤ y*1000000 := by
  have h : p*v = 1000000*(p*(v/1000000)) + p*(v%1000000) := by
    rw [← Nat.mul_left_comm,← Nat.mul_add,Nat.div_add_mod]
  rw [h]
  unfold rounded
  omega

theorem budget {b : Nat} (hl : 1 ≤ b) (hu : b ≤ 500) :
    0 < num b ∧ num b ≤ 599500000 ∧ 8460000000 ≤ den b ∧ den b ≤ 9000000000 ∧
    14*num b < den b := by
  have hcap : num b ≤ 599500000 :=
    Nat.mul_le_mul hu (show 951000 + 496*b ≤ 1199000 by omega)
  have hp : 0 < num b := Nat.mul_pos hl (by omega)
  unfold den
  omega

theorem word {p v d r : Nat} (hp : p ≤ 599500000) (hr : r ≤ 1000000)
    (hv : v ≤ poly r) (hd : d ≤ 9000000000) :
    poly r < 2^64 ∧ d*r < 2^64 ∧ p*(v/1000000) < 2^64 ∧
    p*(v%1000000)+999999 < 2^64 ∧ rounded p v < 2^64 ∧
    500*r < 2^64 := by
  have hrr := Nat.mul_le_mul hr hr
  have hm : poly r ≤ 14000000000000 := by unfold poly linear; omega
  have hh := Nat.mul_le_mul hp (show v/1000000 ≤ 14000000 by omega)
  have hl := Nat.mul_le_mul hp (show v%1000000 ≤ 999999 by omega)
  have ht := Nat.mul_le_mul hd hr
  unfold rounded
  omega

def search (test : Nat → Bool) : Nat → Nat → Nat → Nat × Nat
  | 0, lo, hi => (lo,hi)
  | n+1, lo, hi =>
    let m := (lo+hi)/2
    if test m then search test n lo m else search test n m hi

theorem bracket (test : Nat → Bool) (n lo hi : Nat) (hl : test lo = false)
    (hu : test hi = true) (hlt : lo < hi) (hd : hi - lo ≤ 2^n) :
    let (a,b) := search test n lo hi
    lo ≤ a ∧ a+1 = b ∧ b ≤ hi ∧ test a = false ∧ test b = true := by
  induction n generalizing lo hi with
  | zero =>
    simp only [search]
    rw [Nat.pow_zero] at hd
    exact ⟨Nat.le_refl _,by omega,Nat.le_refl _,hl,hu⟩
  | succ n ih =>
    rw [Nat.pow_succ] at hd
    simp only [search]
    split
    · rename_i he
      have hne : lo ≠ (lo+hi)/2 := by intro h; rw [← h,hl] at he; contradiction
      have h := ih lo _ hl he (by omega) (by omega)
      cases hsearch : search test n lo ((lo+hi)/2) with
      | mk a b =>
        rw [hsearch] at h
        exact ⟨h.1,h.2.1,Nat.le_trans h.2.2.1 (by omega),h.2.2.2⟩
    · rename_i he
      have h := ih ((lo+hi)/2) hi (by simpa using he) hu (by omega) (by omega)
      cases hsearch : search test n ((lo+hi)/2) hi with
      | mk a b =>
        rw [hsearch] at h
        exact ⟨Nat.le_trans (by omega) h.1,h.2⟩

theorem step {b r : Nat} (hd : 14 * num b < den b) (hr : r < 1000000) (h : accept b r) :
    accept b (r+1) := by
  have hp : poly (r+1) = poly r + (12000000 + 2*r + 1) := by
    unfold poly linear
    rw [Nat.add_mul r 1 (r+1),Nat.mul_add r r 1,Nat.mul_one,Nat.one_mul]
    omega
  unfold accept at h ⊢
  rw [rounded_iff] at h ⊢
  rw [hp,Nat.mul_add,Nat.mul_succ (den b) r,Nat.add_mul]
  apply Nat.add_le_add h
  apply Nat.le_trans (Nat.mul_le_mul_left _ (by omega : 12000000+2*r+1 ≤ 14000000))
  rw [show 14000000 = 14*1000000 by decide,← Nat.mul_assoc,Nat.mul_comm (num b) 14]
  exact Nat.mul_le_mul_right _ (Nat.le_of_lt hd)

theorem upward {b r s : Nat} (hd : 14 * num b < den b) (hrs : r ≤ s)
    (hs : s ≤ 1000000) (h : accept b r) : accept b s := by
  induction s with
  | zero => exact (by omega : r = 0) ▸ h
  | succ s ih =>
    rcases Nat.eq_or_lt_of_le hrs with he|he
    · exact he ▸ h
    · exact step hd hs (ih (by omega) (by omega))

def run (b n : Nat) := search (fun r => decide (accept b r)) n 0 1000000

private theorem checked {b : Nat} (hd : 14*num b < den b) (p : Nat × Nat)
    (hb : let (a,c) := p
          0 ≤ a ∧ a+1 = c ∧ c ≤ 1000000 ∧ decide (accept b a) = false ∧
          decide (accept b c) = true) :
    0 < p.2 ∧ p.2 ≤ 1000000 ∧ accept b p.2 ∧ ∀ r < p.2, ¬ accept b r := by
  rcases p with ⟨a,c⟩
  obtain ⟨_,he,hc,ha,hac⟩ := hb
  dsimp only
  refine ⟨by omega,hc,of_decide_eq_true hac,fun r hr h => ?_⟩
  exact (of_decide_eq_false ha) (upward hd (by omega) (by omega) h)

theorem minimum {b n : Nat} (hsteps : 20 ≤ n) (hl : 1 ≤ b) (hu : b ≤ 500) :
    let cap := (run b n).2
    0 < cap ∧ cap ≤ 1000000 ∧ accept b cap ∧ ∀ r < cap, ¬ accept b r := by
  obtain ⟨hp,_,_,_,hd⟩ := budget hl hu
  have h0 : ¬ accept b 0 := by
    rw [accept, rounded_iff,Nat.mul_zero,Nat.zero_mul]
    exact Nat.not_le_of_lt (Nat.mul_pos hp (by decide))
  have h1 : accept b 1000000 := by
    rw [accept, rounded_iff,Nat.mul_assoc (den b)]
    rw [show poly 1000000 = 14 * (1000000*1000000) by decide,← Nat.mul_assoc,
      Nat.mul_comm (num b) 14]
    exact Nat.mul_le_mul_right _ (Nat.le_of_lt hd)
  have hb := bracket (fun r => decide (accept b r)) n 0 1000000
    (by simp [h0]) (by simp [h1]) (by decide)
    (Nat.le_trans (by decide : 1000000-0 ≤ 2^20) (Nat.pow_le_pow_right (by decide) hsteps))
  exact checked hd (run b n) hb

theorem neg_ctrl_drop_neighbor :
    rounded (num 500) (linear 473539) ≤ den 500 * 473539 ∧
    ¬ accept 500 473539 ∧
    rounded (num 500) (poly 473539) - den 500 * 473539 = 134431017120340 := by decide

#print axioms step
#print axioms minimum
#print axioms neg_ctrl_drop_neighbor

def hit (b r : Nat) : Prop := accept b r ∧ ¬ accept b (r-1)
instance (b r : Nat) : Decidable (hit b r) :=
  inferInstanceAs (Decidable (accept b r ∧ ¬ accept b (r-1)))

theorem selected :
    hit 100 13012 ∧ hit 300 70297 ∧ hit 450 259498 ∧
    hit 467 327301 ∧ hit 478 392793 ∧ hit 481 415704 ∧
    hit 482 424006 ∧ hit 490 507470 ∧ hit 500 716937 := by decide

#print axioms selected

#print axioms rounded_iff
#print axioms budget
#print axioms word
#print axioms bracket

/- Mode T. Exactly two updates per step. The lower bound is used only
to check minimality for the rounded sufficient criterion. -/
namespace Depth

def down (r v : Nat) := r*(v/1000000) + r*(v%1000000)/1000000
def price (b r : Nat) :=
  (816*(b*b)*((poly r + 999999)/1000000) + 99999999)/100000000
def seed (b r L : Nat) := 100 * price b r * (L*(L*L))

def repeatStep (f : Nat → Nat → Nat) (r v : Nat) : Nat → Nat
  | 0 => v
  | n+1 => f r (repeatStep f r v n)

def hi (b r L j : Nat) := repeatStep rounded r (seed b r L) (2*j)
def lo (b r L j : Nat) := repeatStep down r (seed b r L) (2*j)
def accepted (b r L j : Nat) : Prop :=
  hi b r L j ≤ 40000000 ∧ (j = 0 ∨ 40000000 < lo b r L (j-1))

instance (b r L j : Nat) : Decidable (accepted b r L j) :=
  inferInstanceAs (Decidable (hi b r L j ≤ 40000000 ∧ (j = 0 ∨ 40000000 < lo b r L (j-1))))

theorem price_words {b r L : Nat} (hb : b ≤ 500) (hr : r ≤ 716937) (hl : L ≤ 1024) :
    poly r + 999999 < 2^64 ∧
    816*(b*b)*((poly r + 999999)/1000000) + 99999999 < 2^64 ∧
    price b r ≤ 20639176 ∧ seed b r L ≤ 100*20639176*(1024*(1024*1024)) := by
  have hm : poly r ≤ poly 716937 := by
    unfold poly linear
    exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ hr) _) (Nat.mul_le_mul hr hr)
  have h1 := Nat.mul_le_mul (Nat.mul_le_mul_left 816 (Nat.mul_le_mul hb hb))
    (Nat.div_le_div_right (Nat.add_le_add_right hm 999999) (c := 1000000))
  have hc : price b r ≤ 20639176 := by
    apply Nat.le_trans (Nat.div_le_div_right (Nat.add_le_add_right h1 99999999))
    decide
  exact ⟨Nat.lt_of_le_of_lt (Nat.add_le_add_right hm _) (by decide),
    Nat.lt_of_le_of_lt (Nat.add_le_add_right h1 _) (by decide),hc,
    Nat.mul_le_mul (Nat.mul_le_mul_left 100 hc) (Nat.mul_le_mul hl (Nat.mul_le_mul hl hl))⟩

theorem down_le (r v : Nat) : down r v * 1000000 ≤ r*v := by
  have h : r*v = 1000000*(r*(v/1000000)) + r*(v%1000000) := by
    rw [← Nat.mul_left_comm,← Nat.mul_add,Nat.div_add_mod]
  rw [h]
  unfold down
  omega

theorem step_words {v r : Nat} (hv : v ≤ 100*20639176*(1024*(1024*1024))) (hr : r ≤ 716937) :
    r*(v/1000000) < 2^64 ∧ r*(v%1000000)+999999 < 2^64 ∧
    down r v ≤ rounded r v ∧ rounded r v ≤ v ∧ v < 2^64 := by
  have he : rounded r v ≤ v := (rounded_iff ..).mpr (by
    rw [Nat.mul_comm r]; exact Nat.mul_le_mul_left _ (by omega))
  have hc := Nat.mul_le_mul hr (show v%1000000 ≤ 999999 by omega)
  unfold rounded down at *
  omega

theorem mono {r s v w : Nat} (hr : r ≤ s) (hv : v ≤ w) : rounded r v ≤ rounded s w := by
  rw [rounded_iff]
  exact Nat.le_trans (Nat.mul_le_mul hr hv) ((rounded_iff s w _).mp (Nat.le_refl _))

set_option maxRecDepth 4096 in
theorem cap39 {b r L : Nat} (hb : b ≤ 500) (hr : r ≤ 716937) (hl : L ≤ 1024) :
    hi b r L 38 ≤ 40000000 := by
  have h (k : Nat) : repeatStep rounded r (seed b r L) k ≤
      repeatStep rounded 716937 (100*20639176*(1024*(1024*1024))) k := by
    induction k with
    | zero => exact (price_words hb hr hl).2.2.2
    | succ k ih => exact mono hr ih
  exact Nat.le_trans (h (2*38)) (by decide)

set_option maxRecDepth 4096 in
theorem selected :
    accepted 100 13012 16 1 ∧ accepted 300 70297 16 2 ∧ accepted 467 327301 16 6 ∧
    accepted 490 507470 16 9 ∧ accepted 500 716937 16 19 ∧
    accepted 500 716937 1024 38 := by decide

theorem neg_ctrl_extra_bonds :
    hit 1 106 ∧ accepted 1 106 35 0 ∧ ¬ accepted 1 106 36 0 ∧
    hi 1 106 36 0 = 41990400 ∧ accepted 1 106 36 1 := by decide

#print axioms down_le
#print axioms price_words
#print axioms step_words
#print axioms cap39
#print axioms selected
#print axioms neg_ctrl_extra_bonds
end Depth
end SU3PairGrid
