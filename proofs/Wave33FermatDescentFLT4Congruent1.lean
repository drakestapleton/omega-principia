/-
  Wave 33: Fermat's Infinite Descent Masterpiece in Zero-Mathlib Lean 4.36.0 —
  1. Non-Inductive GCD Proof of Coprime Square Splitting (gcd(a,b)=1 & a*b=c^2 => a=u^2, b=v^2)
  2. Universal Primitive Pythagorean Triple Classification (a^2 + b^2 = c^2 => u^2-v^2, 2uv, u^2+v^2)
  3. Fermat's Stronger Theorem x^4 + y^4 = z^2 Has No Positive Integer Solutions
     & Immediate Corollary: Fermat's Last Theorem for Exponent n = 4 (x^4 + y^4 = z^4)
  4. Fermat's Right-Triangle Theorem (1640): x^4 - y^4 = z^2 Has No Positive Integer Solutions
     & Immediate Corollary: Congruent Number n = 1 Impossibility (NO integer right triangle has
     square area a*b = 2*s^2)!
  5. 4 Strictly Zero-Axiom Sharpness Negative Controls (congruent numbers n = 5, 6, 7 & (3,4,5))!

  Classical attribution: Fermat (1640), Euler (1738); Mathlib contains flt_four and FLT project.
  Author: M. Drake Stapleton (ORCID: 0009-0002-6890-7111)
  Zero Mathlib, zero sorry, zero native_decide, standard/zero axioms only.
-/

namespace Wave33FermatDescent

-- ============================================================================
-- SECTION 0: COMPACT ZERO-MATHLIB ARITHMETIC HELPERS
-- ============================================================================

theorem dvd_mul_r {a b c : Nat} (h : a ∣ b) : a ∣ b * c := by
  rcases h with ⟨k, rfl⟩; exact ⟨k * c, by grind⟩

theorem dvd_mul_l {a b c : Nat} (h : a ∣ c) : a ∣ b * c := by
  rcases h with ⟨k, rfl⟩; exact ⟨b * k, by grind⟩

theorem pos_of_mul_eq {a b c : Nat} (hc : 0 < c) (h : c = a * b) : 0 < b := by
  cases b with
  | zero => rw [Nat.mul_zero] at h; omega
  | succ _ => omega

theorem sq_mod2 (n : Nat) : (n * n) % 2 = n % 2 := by
  rw [Nat.mul_mod]
  have h : n % 2 = 0 \/ n % 2 = 1 := by omega
  rcases h with h0 | h0 <;> rw [h0] <;> decide

theorem sq_mod4_odd {n : Nat} (h : n % 2 = 1) : (n * n) % 4 = 1 := by
  rw [Nat.mul_mod]
  have h4 : n % 4 = 1 \/ n % 4 = 3 := by omega
  rcases h4 with h1 | h1 <;> rw [h1] <;> decide

theorem sq_dvd_sq_imp_dvd {a b : Nat} (h : a ^ 2 ∣ b ^ 2) : a ∣ b := by
  by_cases ha0 : a = 0
  · subst ha0
    rcases h with ⟨k, hk⟩
    have hb0 : b * b = 0 := by
      have : b ^ 2 = b * b := by grind
      rw [← this, hk]; grind
    rcases Nat.mul_eq_zero.mp hb0 with rfl | rfl <;> exact Nat.dvd_refl 0
  · let d := Nat.gcd a b
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha0)
    have hcop_ab : Nat.Coprime (a / d) (b / d) := Nat.coprime_div_gcd_div_gcd hd_pos
    have hcop_sq : Nat.Coprime (a / d) ((b / d) * (b / d)) := hcop_ab.mul_right hcop_ab
    rcases h with ⟨k, hk⟩
    have h1 : a = d * (a / d) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)).symm
    have h2 : b = d * (b / d) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)).symm
    have hmul : d * d * ((a / d) * (a / d) * k) = d * d * ((b / d) * (b / d)) := by
      have hL : a ^ 2 * k = d * d * ((a / d) * (a / d) * k) := by rw [h1]; grind
      have hR : b ^ 2 = d * d * ((b / d) * (b / d)) := by rw [h2]; grind
      rw [← hL, ← hR, ← hk]
    have hcan : (a / d) * (a / d) * k = (b / d) * (b / d) :=
      Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hd_pos hd_pos) hmul
    have hdvd1 : (a / d) ∣ 1 := by
      have : Nat.gcd (a / d) ((b / d) * (b / d)) = 1 := hcop_sq
      rw [← this]
      exact Nat.dvd_gcd (Nat.dvd_refl _) ⟨(a / d) * k, by grind⟩
    have hq1 : a / d = 1 := Nat.eq_one_of_dvd_one hdvd1
    rw [h1, hq1, Nat.mul_one]
    exact Nat.gcd_dvd_right a b

-- ============================================================================
-- SECTION 1: COPRIME SQUARE SPLITTING & PRIMITIVE PYTHAGOREAN CLASSIFICATION
-- ============================================================================

/-- Non-inductive GCD proof: if gcd(a, b) = 1 and a * b = c * c, then a = u^2 and b = v^2! -/
theorem coprime_mul_is_square {a b c : Nat} (hcop : Nat.Coprime a b) (heq : a * b = c * c) :
    (∃ u : Nat, a = u * u) /\ (∃ v : Nat, b = v * v) := by
  have hsingle : ∀ x y z : Nat, Nat.Coprime x y -> x * y = z * z -> ∃ u : Nat, x = u * u := by
    intro x y z hxy hxyz
    by_cases hx0 : x = 0
    · exact ⟨0, by omega⟩
    · let u := Nat.gcd x z
      have hu_pos : 0 < u := Nat.gcd_pos_of_pos_left z (Nat.pos_of_ne_zero hx0)
      have hx_eq : x = u * (x / u) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left x z)).symm
      have hz_eq : z = u * (z / u) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right x z)).symm
      have hcop_xz : Nat.Coprime (x / u) (z / u) := Nat.coprime_div_gcd_div_gcd hu_pos
      have hcop_sq : Nat.Coprime (x / u) ((z / u) * (z / u)) := hcop_xz.mul_right hcop_xz
      have hmul : u * ((x / u) * y) = u * (u * ((z / u) * (z / u))) := by
        have h1 : x * y = u * ((x / u) * y) := by rw [hx_eq]; grind
        have h2 : z * z = u * (u * ((z / u) * (z / u))) := by rw [hz_eq]; grind
        rw [← h1, ← h2, hxyz]
      have hcancel : (x / u) * y = u * ((z / u) * (z / u)) :=
        Nat.eq_of_mul_eq_mul_left hu_pos hmul
      have h1 : (x / u) ∣ u := hcop_sq.dvd_of_dvd_mul_right ⟨y, by rw [hcancel]⟩
      have hcop_uy : Nat.Coprime u y := by
        have hg : Nat.gcd u y ∣ Nat.gcd x y :=
          Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left u y) (Nat.gcd_dvd_left x z)) (Nat.gcd_dvd_right u y)
        rw [hxy] at hg
        exact Nat.eq_one_of_dvd_one hg
      have h2 : u ∣ (x / u) := hcop_uy.dvd_of_dvd_mul_right ⟨(z / u) * (z / u), by rw [← hcancel]⟩
      have heq_u : x / u = u := Nat.dvd_antisymm h1 h2
      exact ⟨u, by rw [hx_eq, heq_u]⟩
  exact ⟨hsingle a b c hcop heq, hsingle b a c hcop.symm (by rw [Nat.mul_comm, heq])⟩

/-- If a^2 + b^2 = c^2, then a and b cannot both be odd. -/
theorem pyth_not_both_odd {a b c : Nat} (heq : a * a + b * b = c * c) :
    a % 2 = 0 \/ b % 2 = 0 := by
  by_cases ha : a % 2 = 0
  · exact Or.inl ha
  · by_cases hb : b % 2 = 0
    · exact Or.inr hb
    · have ha4 : (a * a) % 4 = 1 := sq_mod4_odd (by omega)
      have hb4 : (b * b) % 4 = 1 := sq_mod4_odd (by omega)
      have hc4 : (c * c) % 4 = 0 \/ (c * c) % 4 = 1 := by
        have h : c % 4 = 0 \/ c % 4 = 1 \/ c % 4 = 2 \/ c % 4 = 3 := by omega
        rw [Nat.mul_mod]
        rcases h with h0 | h0 | h0 | h0 <;> rw [h0] <;> decide
      omega

/-- HEADLINE UNIVERSAL THEOREM 1 (Primitive Pythagorean Triple Classification, ZERO Mathlib!):
    For all a, b, c > 0 with gcd(a, b) = 1, b even, and a^2 + b^2 = c^2:
    there exist coprime u > v > 0 with opposite parity such that
      a + v^2 = u^2,  b = 2 * u * v,  c = u^2 + v^2. -/
theorem pythagorean_classification {a b c : Nat} (_ha : 0 < a) (hb : 0 < b)
    (hcop : Nat.Coprime a b) (hbeven : b % 2 = 0) (heq : a * a + b * b = c * c) :
    ∃ u v : Nat, 0 < v /\ v < u /\ Nat.Coprime u v /\ (u + v) % 2 = 1 /\
      a + v * v = u * u /\ b = 2 * u * v /\ c = u * u + v * v := by
  have ha_odd : a % 2 = 1 := by
    by_cases h : a % 2 = 0
    · have h2 : 2 ∣ Nat.gcd a b := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) (Nat.dvd_of_mod_eq_zero hbeven)
      rw [hcop] at h2
      have := Nat.le_of_dvd (by omega) h2; omega
    · omega
  have hc_odd : c % 2 = 1 := by
    have ha2 : (a * a) % 2 = 1 := by rw [sq_mod2]; exact ha_odd
    have hb2 : (b * b) % 2 = 0 := by rw [sq_mod2]; exact hbeven
    have hc2 : (c * c) % 2 = 1 := by rw [← heq]; omega
    rw [sq_mod2] at hc2; exact hc2
  have hac : a < c := by
    by_cases h : a < c
    · exact h
    · have : c * c <= a * a := Nat.mul_le_mul (by omega) (by omega)
      have : 0 < b * b := Nat.mul_pos hb hb
      omega
  let p := (c + a) / 2
  let q := (c - a) / 2
  let k := b / 2
  have hpq_sum : p + q = c := by dsimp [p, q]; omega
  have hpq_diff : a + q = p := by dsimp [p, q]; omega
  have h2k : 2 * k = b := by dsimp [k]; omega
  have hpq_mul : p * q = k * k := by
    have h1 : 4 * (p * q) = (c + a) * (c - a) := by
      have hp2 : 2 * p = c + a := by dsimp [p]; omega
      have hq2 : 2 * q = c - a := by dsimp [q]; omega
      have : (2 * p) * (2 * q) = 4 * (p * q) := by grind
      rw [← this, hp2, hq2]
    have h2 : (c + a) * (c - a) + a * a = c * c := by
      have hca : c - a + a = c := by omega
      have hmul : (c + a) * (c - a) + (c + a) * a = (c + a) * c := by
        rw [← Nat.mul_add, hca]
      grind
    have h3 : 4 * (k * k) = b * b := by rw [← h2k]; grind
    omega
  have hcop_pq : Nat.Coprime p q := by
    let g := Nat.gcd p q
    have hgc : g ∣ c := by rw [← hpq_sum]; exact Nat.dvd_add (Nat.gcd_dvd_left p q) (Nat.gcd_dvd_right p q)
    have hga : g ∣ a := by
      rcases Nat.gcd_dvd_left p q with ⟨xp, hxp⟩
      rcases Nat.gcd_dvd_right p q with ⟨xq, hxq⟩
      refine ⟨xp - xq, ?_⟩
      rw [Nat.mul_sub_left_distrib]
      have hp' : p = g * xp := hxp
      have hq' : q = g * xq := hxq
      omega
    have hgb2 : g ∣ b * b := by
      rcases hgc with ⟨xc, hxc⟩
      rcases hga with ⟨xa, hxa⟩
      refine ⟨g * (xc * xc - xa * xa), ?_⟩
      have h1 : c * c = g * (g * (xc * xc)) := by rw [hxc]; grind
      have h2 : a * a = g * (g * (xa * xa)) := by rw [hxa]; grind
      have h3 : g * (g * (xc * xc - xa * xa)) = g * (g * (xc * xc)) - g * (g * (xa * xa)) := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
      omega
    have hcop_gb : Nat.Coprime g b := by
      have hd : Nat.gcd g b ∣ Nat.gcd a b :=
        Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left g b) hga) (Nat.gcd_dvd_right g b)
      rw [hcop] at hd; exact Nat.eq_one_of_dvd_one hd
    have hcop_gb2 : Nat.Coprime g (b * b) := hcop_gb.mul_right hcop_gb
    have hg1 : g ∣ 1 := by
      have : Nat.gcd g (b * b) = 1 := hcop_gb2
      rw [← this]; exact Nat.dvd_gcd (Nat.dvd_refl g) hgb2
    exact Nat.eq_one_of_dvd_one hg1
  rcases coprime_mul_is_square hcop_pq hpq_mul with ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
  have hv_pos : 0 < v := by
    have hq_pos : 0 < q := by dsimp [q]; omega
    cases v with | zero => omega | succ _ => omega
  have hvu : v < u := by
    by_cases h : v < u
    · exact h
    · have : u * u <= v * v := Nat.mul_le_mul (by omega) (by omega)
      omega
  have hcop_uv : Nat.Coprime u v := by
    let g := Nat.gcd u v
    have hgp : g ∣ p := by rw [hu]; exact dvd_mul_r (Nat.gcd_dvd_left u v)
    have hgq : g ∣ q := by rw [hv]; exact dvd_mul_r (Nat.gcd_dvd_right u v)
    have hd : g ∣ Nat.gcd p q := Nat.dvd_gcd hgp hgq
    rw [hcop_pq] at hd; exact Nat.eq_one_of_dvd_one hd
  have h2uv : b = 2 * u * v := by
    have hk2 : k * k = (u * v) * (u * v) := by rw [← hpq_mul, hu, hv]; grind
    have hk_eq : k = u * v := by
      by_cases hlt : k < u * v
      · have : k * k < (u * v) * (u * v) := Nat.mul_lt_mul_of_lt_of_lt hlt hlt
        omega
      · by_cases hgt : u * v < k
        · have : (u * v) * (u * v) < k * k := Nat.mul_lt_mul_of_lt_of_lt hgt hgt
          omega
        · omega
    have : 2 * (u * v) = 2 * u * v := by grind
    omega
  have hpar : (u + v) % 2 = 1 := by
    have ha_eq : a + v * v = u * u := by rw [← hu, ← hv]; exact hpq_diff
    have hu2 := sq_mod2 u
    have hv2 := sq_mod2 v
    omega
  exact ⟨u, v, hv_pos, hvu, hcop_uv, hpar, by rw [← hu, ← hv]; exact hpq_diff, h2uv, by rw [← hu, ← hv]; exact hpq_sum.symm⟩

-- ============================================================================
-- SECTION 2: FERMAT'S INFINITE DESCENT FOR x^4 + y^4 = z^2 AND FLT (n = 4)
-- ============================================================================

/-- HEADLINE UNIVERSAL THEOREM 2 (Fermat's Stronger Theorem x^4 + y^4 = z^2):
    There are NO positive integers x, y, z > 0 satisfying x^4 + y^4 = z^2! -/
theorem fermat_x4_plus_y4_eq_z2 (z : Nat) :
    ∀ x y : Nat, 0 < x -> 0 < y -> 0 < z -> x ^ 4 + y ^ 4 ≠ z ^ 2 := by
  refine Nat.strongRecOn (motive := fun z => ∀ x y, 0 < x -> 0 < y -> 0 < z -> x ^ 4 + y ^ 4 ≠ z ^ 2) z ?_
  intro z ih x y hx hy hz heq
  let g := Nat.gcd x y
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left y hx
  by_cases hg1 : g = 1
  · have hcop : Nat.Coprime x y := hg1
    have hpyth : (x * x) * (x * x) + (y * y) * (y * y) = z * z := by
      have hx4 : x ^ 4 = (x * x) * (x * x) := by grind
      have hy4 : y ^ 4 = (y * y) * (y * y) := by grind
      have hz2 : z ^ 2 = z * z := by grind
      rw [← hx4, ← hy4, ← hz2]; exact heq
    have hsym : ∀ a b : Nat, 0 < a -> 0 < b -> Nat.Coprime a b -> b % 2 = 0 ->
        (a * a) * (a * a) + (b * b) * (b * b) = z * z -> False := by
      intro a b ha hb hab hbeven habz
      have hab2 : Nat.Coprime (a * a) (b * b) := (hab.mul_left hab).mul_right (hab.mul_left hab)
      have hb2even : (b * b) % 2 = 0 := by rw [sq_mod2]; exact hbeven
      rcases pythagorean_classification (Nat.mul_pos ha ha) (Nat.mul_pos hb hb) hab2 hb2even habz with
        ⟨u, v, hv_pos, hvu, hcop_uv, _, ha2, hb2, hz_eq⟩
      have ha_odd : a % 2 = 1 := by
        by_cases h : a % 2 = 0
        · have h2 : 2 ∣ Nat.gcd a b := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) (Nat.dvd_of_mod_eq_zero hbeven)
          rw [hab] at h2
          have := Nat.le_of_dvd (by omega) h2; omega
        · omega
      have hv_even : v % 2 = 0 := by
        rcases pyth_not_both_odd ha2 with h | h
        · omega
        · exact h
      let w := v / 2
      have h2w : 2 * w = v := by dsimp [w]; omega
      have hbw : u * w = (b / 2) * (b / 2) := by
        have hb2_eq : 2 * (b / 2) = b := by omega
        have h1 : b * b = 4 * ((b / 2) * (b / 2)) := by rw [← hb2_eq]; grind
        have h2 : 2 * u * v = 4 * (u * w) := by rw [← h2w]; grind
        omega
      have hcop_uw : Nat.Coprime u w := by
        have hd : Nat.gcd u w ∣ Nat.gcd u v :=
          Nat.dvd_gcd (Nat.gcd_dvd_left u w) (Nat.dvd_trans (Nat.gcd_dvd_right u w) ⟨2, by omega⟩)
        rw [hcop_uv] at hd; exact Nat.eq_one_of_dvd_one hd
      rcases coprime_mul_is_square hcop_uw hbw with ⟨⟨r, hr⟩, ⟨s, hs⟩⟩
      have hr_pos : 0 < r := by cases r with | zero => omega | succ _ => omega
      have hcop_av : Nat.Coprime a v := by
        let d := Nat.gcd a v
        have hdu2 : d ∣ u * u := by
          rw [← ha2]
          exact Nat.dvd_add (dvd_mul_r (Nat.gcd_dvd_left a v)) (dvd_mul_r (Nat.gcd_dvd_right a v))
        have hcop_du : Nat.Coprime d u := by
          have hd : Nat.gcd d u ∣ Nat.gcd u v :=
            Nat.dvd_gcd (Nat.gcd_dvd_right d u) (Nat.dvd_trans (Nat.gcd_dvd_left d u) (Nat.gcd_dvd_right a v))
          rw [hcop_uv] at hd; exact Nat.eq_one_of_dvd_one hd
        have hcop_du2 : Nat.Coprime d (u * u) := hcop_du.mul_right hcop_du
        have hd1 : d ∣ 1 := by
          have : Nat.gcd d (u * u) = 1 := hcop_du2
          rw [← this]; exact Nat.dvd_gcd (Nat.dvd_refl d) hdu2
        exact Nat.eq_one_of_dvd_one hd1
      rcases pythagorean_classification ha hv_pos hcop_av hv_even ha2 with
        ⟨p, q, hq_pos, _, hcop_pq, _, _, hv_eq, hu_eq⟩
      have hpq_w : p * q = s * s := by
        have : 2 * (p * q) = 2 * w := by rw [h2w, hv_eq]; grind
        omega
      rcases coprime_mul_is_square hcop_pq hpq_w with ⟨⟨a1, ha1⟩, ⟨b1, hb1⟩⟩
      have ha1_pos : 0 < a1 := by
        have hp_pos : 0 < p := by cases p with | zero => omega | succ _ => omega
        cases a1 with | zero => omega | succ _ => omega
      have hb1_pos : 0 < b1 := by cases b1 with | zero => omega | succ _ => omega
      have hrz : r < z := by
        have hr_le : r <= r * r := Nat.le_mul_self r
        have hu_le : u <= u * u := Nat.le_mul_self u
        have hv2_pos : 0 < v * v := Nat.mul_pos hv_pos hv_pos
        omega
      have hdesc : a1 ^ 4 + b1 ^ 4 = r ^ 2 := by
        have h1 : a1 ^ 4 = p * p := by rw [ha1]; grind
        have h2 : b1 ^ 4 = q * q := by rw [hb1]; grind
        have h3 : r ^ 2 = u := by rw [hr]; grind
        rw [h1, h2, h3, hu_eq]
      exact ih r hrz a1 b1 ha1_pos hb1_pos hr_pos hdesc
    rcases pyth_not_both_odd hpyth with hx2e | hy2e
    · rw [sq_mod2] at hx2e
      exact hsym y x hy hx hcop.symm hx2e (by rw [Nat.add_comm]; exact hpyth)
    · rw [sq_mod2] at hy2e
      exact hsym x y hx hy hcop hy2e hpyth
  · have hg2 : 2 <= g := by omega
    let x' := x / g
    let y' := y / g
    have hx_eq : x = g * x' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)).symm
    have hy_eq : y = g * y' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)).symm
    have hg2_dvd_z : (g * g) ∣ z := sq_dvd_sq_imp_dvd ⟨x' ^ 4 + y' ^ 4, by rw [← heq, hx_eq, hy_eq]; grind⟩
    rcases hg2_dvd_z with ⟨z', hz'⟩
    have hx'_pos : 0 < x' := pos_of_mul_eq hx hx_eq
    have hy'_pos : 0 < y' := pos_of_mul_eq hy hy_eq
    have hz'_pos : 0 < z' := pos_of_mul_eq hz hz'
    have hz'_lt : z' < z := by
      have hgg : 4 <= g * g := Nat.mul_le_mul hg2 hg2
      have : 4 * z' <= g * g * z' := Nat.mul_le_mul_right z' hgg
      omega
    have heq' : x' ^ 4 + y' ^ 4 = z' ^ 2 := by
      have hmul : (g * g * g * g) * (x' ^ 4 + y' ^ 4) = (g * g * g * g) * (z' ^ 2) := by
        have h1 : x ^ 4 + y ^ 4 = (g * g * g * g) * (x' ^ 4 + y' ^ 4) := by rw [hx_eq, hy_eq]; grind
        have h2 : z ^ 2 = (g * g * g * g) * (z' ^ 2) := by rw [hz']; grind
        rw [← h1, ← h2, heq]
      have hg4_pos : 0 < g * g * g * g := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hg_pos hg_pos) hg_pos) hg_pos
      exact Nat.eq_of_mul_eq_mul_left hg4_pos hmul
    exact ih z' hz'_lt x' y' hx'_pos hy'_pos hz'_pos heq'

/-- COROLLARY (Fermat's Last Theorem for Exponent n = 4, ZERO Mathlib!):
    There are NO positive integers x, y, z > 0 satisfying x^4 + y^4 = z^4! -/
theorem flt_exponent_4 (x y z : Nat) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    x ^ 4 + y ^ 4 ≠ z ^ 4 := by
  intro h
  have hsq : z ^ 4 = (z * z) ^ 2 := by grind
  rw [hsq] at h
  exact fermat_x4_plus_y4_eq_z2 (z * z) x y hx hy (Nat.mul_pos hz hz) h

-- ============================================================================
-- SECTION 3: FERMAT'S RIGHT-TRIANGLE THEOREM (x^4 - y^4 = z^2) & CONGRUENT NUMBER 1
-- ============================================================================

/-- HEADLINE UNIVERSAL THEOREM 3 (Fermat's Right-Triangle Theorem, 1640):
    There are NO positive integers x, y, z > 0 satisfying y^4 + z^2 = x^4 (i.e. x^4 - y^4 = z^2)! -/
theorem fermat_x4_minus_y4_eq_z2 (x : Nat) :
    ∀ y z : Nat, 0 < x -> 0 < y -> 0 < z -> y ^ 4 + z ^ 2 ≠ x ^ 4 := by
  refine Nat.strongRecOn (motive := fun x => ∀ y z, 0 < x -> 0 < y -> 0 < z -> y ^ 4 + z ^ 2 ≠ x ^ 4) x ?_
  intro x ih y z hx hy hz heq
  let g := Nat.gcd x y
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left y hx
  by_cases hg1 : g = 1
  · have hcop_xy : Nat.Coprime x y := hg1
    have hpyth : (y * y) * (y * y) + z * z = (x * x) * (x * x) := by
      have hx4 : x ^ 4 = (x * x) * (x * x) := by grind
      have hy4 : y ^ 4 = (y * y) * (y * y) := by grind
      have hz2 : z ^ 2 = z * z := by grind
      rw [← hx4, ← hy4, ← hz2]; exact heq
    have hcop_yz : Nat.Coprime (y * y) z := by
      let d := Nat.gcd (y * y) z
      have hdx4 : d ∣ x ^ 4 := by
        rw [← heq]
        have h1 : d ∣ y ^ 4 := by
          have : y ^ 4 = (y * y) * (y * y) := by grind
          rw [this]; exact dvd_mul_r (Nat.gcd_dvd_left (y * y) z)
        have h2 : d ∣ z ^ 2 := by
          have : z ^ 2 = z * z := by grind
          rw [this]; exact dvd_mul_r (Nat.gcd_dvd_right (y * y) z)
        exact Nat.dvd_add h1 h2
      have hcop_dy : Nat.Coprime d (x ^ 4) := by
        have hcop_y2x : Nat.Coprime (y * y) x := hcop_xy.symm.mul_left hcop_xy.symm
        have hcop_dx : Nat.Coprime d x := by
          have hd : Nat.gcd d x ∣ Nat.gcd (y * y) x :=
            Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left d x) (Nat.gcd_dvd_left (y * y) z)) (Nat.gcd_dvd_right d x)
          rw [hcop_y2x] at hd; exact Nat.eq_one_of_dvd_one hd
        have h2 := hcop_dx.mul_right hcop_dx
        have h4 := h2.mul_right h2
        have : x ^ 4 = x * x * (x * x) := by grind
        rw [this]; exact h4
      have hd1 : d ∣ 1 := by
        have : Nat.gcd d (x ^ 4) = 1 := hcop_dy
        rw [← this]; exact Nat.dvd_gcd (Nat.dvd_refl d) hdx4
      exact Nat.eq_one_of_dvd_one hd1
    rcases pyth_not_both_odd hpyth with hy2e | hze
    · have hye : y % 2 = 0 := by rw [sq_mod2] at hy2e; exact hy2e
      rcases pythagorean_classification hz (Nat.mul_pos hy hy) hcop_yz.symm hy2e (by rw [Nat.add_comm]; exact hpyth) with
        ⟨u, v, hv_pos, hvu, hcop_uv, hpar, _, hy2_eq, hx2_eq⟩
      have hstep : ∀ a b : Nat, 0 < a -> 0 < b -> Nat.Coprime a b -> b % 2 = 0 ->
          a * a + b * b = x * x -> 2 * a * b = y * y -> False := by
        intro a b ha hb hab hbeven habx haby
        let w := b / 2
        have h2w : 2 * w = b := by dsimp [w]; omega
        have haw : a * w = (y / 2) * (y / 2) := by
          have hy2 : 2 * (y / 2) = y := by omega
          have h1 : y * y = 4 * ((y / 2) * (y / 2)) := by rw [← hy2]; grind
          have h2 : 2 * a * b = 4 * (a * w) := by rw [← h2w]; grind
          omega
        have hcop_aw : Nat.Coprime a w := by
          have hd : Nat.gcd a w ∣ Nat.gcd a b :=
            Nat.dvd_gcd (Nat.gcd_dvd_left a w) (Nat.dvd_trans (Nat.gcd_dvd_right a w) ⟨2, by omega⟩)
          rw [hab] at hd; exact Nat.eq_one_of_dvd_one hd
        rcases coprime_mul_is_square hcop_aw haw with ⟨⟨r, hr⟩, ⟨s, hs⟩⟩
        have hr_pos : 0 < r := by cases r with | zero => omega | succ _ => omega
        rcases pythagorean_classification ha hb hab hbeven habx with
          ⟨p, q, hq_pos, _, hcop_pq, _, ha_eq, hb_eq, hx_eq⟩
        have hpq_w : p * q = s * s := by
          have : 2 * (p * q) = 2 * w := by rw [h2w, hb_eq]; grind
          omega
        rcases coprime_mul_is_square hcop_pq hpq_w with ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
        have hm_pos : 0 < m := by
          have hp_pos : 0 < p := by cases p with | zero => omega | succ _ => omega
          cases m with | zero => omega | succ _ => omega
        have hn_pos : 0 < n := by cases n with | zero => omega | succ _ => omega
        have hmx : m < x := by
          have h1 : m <= m * m := Nat.le_mul_self m
          have h2 : p <= p * p := Nat.le_mul_self p
          have h3 : 0 < q * q := Nat.mul_pos hq_pos hq_pos
          omega
        have hdesc : n ^ 4 + r ^ 2 = m ^ 4 := by
          have h1 : m ^ 4 = p * p := by rw [hm]; grind
          have h2 : n ^ 4 = q * q := by rw [hn]; grind
          have h3 : r ^ 2 = a := by rw [hr]; grind
          rw [h1, h2, h3]; omega
        exact ih m hmx n r hm_pos hn_pos hr_pos hdesc
      by_cases hv2 : v % 2 = 0
      · exact hstep u v (by omega) hv_pos hcop_uv hv2 hx2_eq.symm hy2_eq.symm
      · have hu2 : u % 2 = 0 := by omega
        exact hstep v u hv_pos (by omega) hcop_uv.symm hu2 (by rw [Nat.add_comm]; exact hx2_eq.symm)
          (by grind)
    · rcases pythagorean_classification (Nat.mul_pos hy hy) hz hcop_yz hze hpyth with
        ⟨u, v, hv_pos, hvu, _, _, hy2_eq, _, hx2_eq⟩
      have hu_pos : 0 < u := by omega
      have hux : u < x := by
        by_cases h : u < x
        · exact h
        · have : x * x <= u * u := Nat.mul_le_mul (by omega) (by omega)
          have : 0 < v * v := Nat.mul_pos hv_pos hv_pos
          omega
      have hdesc : v ^ 4 + (x * y) ^ 2 = u ^ 4 := by
        have h1 : (x * y) ^ 2 = (u * u + v * v) * (y * y) := by rw [← hx2_eq]; grind
        have h2 : (u * u + v * v) * (y * y) + (u * u + v * v) * (v * v) = (u * u + v * v) * (u * u) := by
          rw [← Nat.mul_add, hy2_eq]
        have h3 : u ^ 4 = u * u * (u * u) := by grind
        have h4 : v ^ 4 = v * v * (v * v) := by grind
        grind
      exact ih u hux v (x * y) hu_pos hv_pos (Nat.mul_pos hx hy) hdesc
  · have hg2 : 2 <= g := by omega
    let x' := x / g
    let y' := y / g
    have hx_eq : x = g * x' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)).symm
    have hy_eq : y = g * y' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)).symm
    have hg2_dvd_z : (g * g) ∣ z := sq_dvd_sq_imp_dvd ⟨x' ^ 4 - y' ^ 4, by
      have h1 : (g * g) ^ 2 * (x' ^ 4 - y' ^ 4) = (g * g) ^ 2 * x' ^ 4 - (g * g) ^ 2 * y' ^ 4 :=
        Nat.mul_sub_left_distrib _ _ _
      have h2 : x ^ 4 = (g * g) ^ 2 * x' ^ 4 := by rw [hx_eq]; grind
      have h3 : y ^ 4 = (g * g) ^ 2 * y' ^ 4 := by rw [hy_eq]; grind
      omega⟩
    rcases hg2_dvd_z with ⟨z', hz'⟩
    have hx'_pos : 0 < x' := pos_of_mul_eq hx hx_eq
    have hy'_pos : 0 < y' := pos_of_mul_eq hy hy_eq
    have hz'_pos : 0 < z' := pos_of_mul_eq hz hz'
    have hx'_lt : x' < x := by
      have : 2 * x' <= g * x' := Nat.mul_le_mul_right x' hg2
      omega
    have heq' : y' ^ 4 + z' ^ 2 = x' ^ 4 := by
      have hmul : (g * g * g * g) * (y' ^ 4 + z' ^ 2) = (g * g * g * g) * (x' ^ 4) := by
        have h1 : y ^ 4 + z ^ 2 = (g * g * g * g) * (y' ^ 4 + z' ^ 2) := by rw [hy_eq, hz']; grind
        have h2 : x ^ 4 = (g * g * g * g) * (x' ^ 4) := by rw [hx_eq]; grind
        rw [← h1, ← h2, heq]
      have hg4_pos : 0 < g * g * g * g := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hg_pos hg_pos) hg_pos) hg_pos
      exact Nat.eq_of_mul_eq_mul_left hg4_pos hmul
    exact ih x' hx'_lt y' z' hx'_pos hy'_pos hz'_pos heq'

/-- COROLLARY (Congruent Number n = 1 Impossibility / Fermat's Right Triangle Theorem!):
    NO integer right triangle a^2 + b^2 = c^2 (a, b, c > 0) has square area (a * b = 2 * s^2)! -/
theorem one_is_not_congruent_number (a b c s : Nat) (ha : 0 < a) (hb : 0 < b) (hs : 0 < s)
    (hpyth : a * a + b * b = c * c) (harea : a * b = 2 * s * s) : False := by
  let g := Nat.gcd a b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hred : ∀ a' b' c' s' : Nat, 0 < a' -> 0 < b' -> 0 < s' -> Nat.Coprime a' b' ->
      a' * a' + b' * b' = c' * c' -> a' * b' = 2 * s' * s' -> False := by
    intro a' b' c' s' ha' hb' hs' hcop' hpy' har'
    have hstep : ∀ x y z t : Nat, 0 < x -> 0 < y -> 0 < t -> Nat.Coprime x y -> y % 2 = 0 ->
        x * x + y * y = z * z -> x * y = 2 * t * t -> False := by
      intro x y z t hx hy ht hxy hye hxyz harea'
      rcases pythagorean_classification hx hy hxy hye hxyz with
        ⟨u, v, hv_pos, _, hcop_uv, _, hx_eq, hy_eq, _⟩
      have hmul : (u * v) * x = t * t := by
        have : 2 * ((u * v) * x) = 2 * (t * t) := by
          have : x * y = 2 * ((u * v) * x) := by rw [hy_eq]; grind
          rw [← this, harea']; grind
        omega
      have hcop_ux : Nat.Coprime u x := by
        let d := Nat.gcd u x
        have hdv2 : d ∣ v * v := by
          rcases Nat.gcd_dvd_left u x with ⟨qu, hqu⟩
          rcases Nat.gcd_dvd_right u x with ⟨qx, hqx⟩
          refine ⟨d * qu * qu - qx, ?_⟩
          rw [Nat.mul_sub_left_distrib]
          have h1 : u * u = d * (d * qu * qu) := by rw [hqu]; grind
          have h2 : x = d * qx := hqx
          omega
        have hcop_dv : Nat.Coprime d v := by
          have hd : Nat.gcd d v ∣ Nat.gcd u v :=
            Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left d v) (Nat.gcd_dvd_left u x)) (Nat.gcd_dvd_right d v)
          rw [hcop_uv] at hd; exact Nat.eq_one_of_dvd_one hd
        have hcop_dv2 : Nat.Coprime d (v * v) := hcop_dv.mul_right hcop_dv
        have hd1 : d ∣ 1 := by
          have : Nat.gcd d (v * v) = 1 := hcop_dv2
          rw [← this]; exact Nat.dvd_gcd (Nat.dvd_refl d) hdv2
        exact Nat.eq_one_of_dvd_one hd1
      have hcop_vx : Nat.Coprime v x := by
        let d := Nat.gcd v x
        have hdu2 : d ∣ u * u := by
          rw [← hx_eq]
          exact Nat.dvd_add (Nat.gcd_dvd_right v x) (dvd_mul_r (Nat.gcd_dvd_left v x))
        have hcop_du : Nat.Coprime d u := by
          have hd : Nat.gcd d u ∣ Nat.gcd u v :=
            Nat.dvd_gcd (Nat.gcd_dvd_right d u) (Nat.dvd_trans (Nat.gcd_dvd_left d u) (Nat.gcd_dvd_left v x))
          rw [hcop_uv] at hd; exact Nat.eq_one_of_dvd_one hd
        have hcop_du2 : Nat.Coprime d (u * u) := hcop_du.mul_right hcop_du
        have hd1 : d ∣ 1 := by
          have : Nat.gcd d (u * u) = 1 := hcop_du2
          rw [← this]; exact Nat.dvd_gcd (Nat.dvd_refl d) hdu2
        exact Nat.eq_one_of_dvd_one hd1
      have hcop_uv_x : Nat.Coprime (u * v) x := hcop_ux.mul_left hcop_vx
      rcases coprime_mul_is_square hcop_uv_x hmul with ⟨⟨w, hw⟩, ⟨r, hr⟩⟩
      rcases coprime_mul_is_square hcop_uv hw with ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
      have hp_pos : 0 < p := by
        have hu_pos : 0 < u := by omega
        cases p with | zero => omega | succ _ => omega
      have hq_pos : 0 < q := by cases q with | zero => omega | succ _ => omega
      have hr_pos : 0 < r := by cases r with | zero => omega | succ _ => omega
      have hdesc : q ^ 4 + r ^ 2 = p ^ 4 := by
        have h1 : p ^ 4 = u * u := by rw [hp]; grind
        have h2 : q ^ 4 = v * v := by rw [hq]; grind
        have h3 : r ^ 2 = x := by rw [hr]; grind
        rw [h1, h2, h3]; omega
      exact fermat_x4_minus_y4_eq_z2 p q r hp_pos hq_pos hr_pos hdesc
    rcases pyth_not_both_odd hpy' with hae | hbe
    · exact hstep b' a' c' s' hb' ha' hs' hcop'.symm hae (by rw [Nat.add_comm]; exact hpy') (by rw [Nat.mul_comm]; exact har')
    · exact hstep a' b' c' s' ha' hb' hs' hcop' hbe hpy' har'
  let a' := a / g
  let b' := b / g
  have ha_eq : a = g * a' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)).symm
  have hb_eq : b = g * b' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)).symm
  have hcop' : Nat.Coprime a' b' := Nat.coprime_div_gcd_div_gcd hg_pos
  have hg_dvd_c : g ∣ c := sq_dvd_sq_imp_dvd ⟨a' * a' + b' * b', by
    have hc2 : c ^ 2 = c * c := by grind
    rw [hc2, ← hpyth, ha_eq, hb_eq]; grind⟩
  rcases hg_dvd_c with ⟨c', hc'⟩
  have hpy' : a' * a' + b' * b' = c' * c' := by
    have hmul : (g * g) * (a' * a' + b' * b') = (g * g) * (c' * c') := by
      have h1 : a * a + b * b = (g * g) * (a' * a' + b' * b') := by rw [ha_eq, hb_eq]; grind
      have h2 : c * c = (g * g) * (c' * c') := by rw [hc']; grind
      rw [← h1, ← h2, hpyth]
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hg_pos hg_pos) hmul
  have heven : 2 ∣ a' * b' := by
    rcases pyth_not_both_odd hpy' with hae | hbe
    · exact dvd_mul_r (Nat.dvd_of_mod_eq_zero hae)
    · exact dvd_mul_l (Nat.dvd_of_mod_eq_zero hbe)
  rcases heven with ⟨half, hhalf⟩
  have hg_dvd_s : g ∣ s := sq_dvd_sq_imp_dvd ⟨half, by
    have h1 : 2 * (s ^ 2) = 2 * (g ^ 2 * half) := by
      have : 2 * s ^ 2 = a * b := by rw [harea]; grind
      rw [this, ha_eq, hb_eq]
      have : (g * a') * (g * b') = g ^ 2 * (a' * b') := by grind
      rw [this, hhalf]; grind
    omega⟩
  rcases hg_dvd_s with ⟨s', hs'⟩
  have ha'_pos : 0 < a' := pos_of_mul_eq ha ha_eq
  have hb'_pos : 0 < b' := pos_of_mul_eq hb hb_eq
  have hs'_pos : 0 < s' := pos_of_mul_eq hs hs'
  have har' : a' * b' = 2 * s' * s' := by
    have hmul : (g * g) * (a' * b') = (g * g) * (2 * s' * s') := by
      have h1 : a * b = (g * g) * (a' * b') := by rw [ha_eq, hb_eq]; grind
      have h2 : 2 * s * s = (g * g) * (2 * s' * s') := by rw [hs']; grind
      rw [← h1, ← h2, harea]
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hg_pos hg_pos) hmul
  exact hred a' b' c' s' ha'_pos hb'_pos hs'_pos hcop' hpy' har'

-- ============================================================================
-- SECTION 4: ADVERSARIAL BROKEN-MODEL NEGATIVE CONTROLS (4 ZERO-AXIOM neg_ctrl_*)
-- ============================================================================

/-- NEG CTRL 1: n = 5 IS a congruent number! Right triangle (9, 40, 41) has area 5 * 6^2 = 180! -/
theorem neg_ctrl_congruent_5 : 9 * 9 + 40 * 40 = 41 * 41 /\ 9 * 40 = 2 * 5 * 6 * 6 := ⟨rfl, rfl⟩

/-- NEG CTRL 2: n = 6 IS a congruent number! Right triangle (3, 4, 5) has area 6 * 1^2 = 6! -/
theorem neg_ctrl_congruent_6 : 3 * 3 + 4 * 4 = 5 * 5 /\ 3 * 4 = 2 * 6 * 1 * 1 := ⟨rfl, rfl⟩

/-- NEG CTRL 3: n = 7 IS a congruent number! Right triangle (175, 288, 337) has area 7 * 60^2 = 25200! -/
theorem neg_ctrl_congruent_7 :
    175 * 175 + 288 * 288 = 337 * 337 /\ 175 * 288 = 2 * 7 * 60 * 60 := ⟨rfl, rfl⟩

/-- NEG CTRL 4: Exponent n = 2 DOES have primitive Pythagorean solution 3^2 + 4^2 = 5^2! -/
theorem neg_ctrl_exponent_2_has_solution : 3 ^ 2 + 4 ^ 2 = 5 ^ 2 := rfl

#print axioms coprime_mul_is_square
#print axioms pythagorean_classification
#print axioms fermat_x4_plus_y4_eq_z2
#print axioms flt_exponent_4
#print axioms fermat_x4_minus_y4_eq_z2
#print axioms one_is_not_congruent_number
#print axioms neg_ctrl_congruent_5
#print axioms neg_ctrl_congruent_6
#print axioms neg_ctrl_congruent_7
#print axioms neg_ctrl_exponent_2_has_solution

end Wave33FermatDescent
