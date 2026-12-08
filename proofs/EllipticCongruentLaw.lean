/-
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  experiments/elliptic_congruent_mordell_weil/EllipticCongruentLaw.lean

  Standalone Zero-Mathlib Lean 4 Formal Certification for Discovery Track 11:
  - Complete self-contained Fermat infinite descent proving n = 1 and n = 2 are NOT
    congruent numbers (via x^4 - y^4 = z^2 and x^4 + y^4 = z^2, plus FLT exponent 4).
  - Universal algebraic bijection from rational right triangles to E_n : Y^2 Z = X^3 - n^2 X Z^2
    with proof of non-2-torsion (Y ≠ 0, Z ≠ 0).
  - Universal projective Weierstrass point-doubling closure 2P ∈ E_n AND universal
    absence of rational points of exact order 3 or order 4 on E_n.
  - Exact 2-torsion classification E_n(Q)[2] = {O, (0,0), (n,0), (-n,0)}.
  - Exact axiom-free certification of 25 distinct square-free congruent numbers
    (5, 6, 7, 13, 14, 15, 21, 22, 23, 29, 30, 31, 34, 37, 38, 39, 41, 46, 47, 53,
    55, 61, 65, 70, 78) PLUS Don Zagier's giant 48-digit triangle for n = 157.
  - Exact kernel-verified Tunnell ternary quadratic form counts for representative
    non-congruent (1, 2, 3, 10, 11, 17, 19) and congruent (5, 6, 7, 13, 14, 15, 34, 41, 65, 157)
    values, plus 15 broken-model negative controls (neg_ctrl_*).

  Standalone core Lean 4 (zero Mathlib, complete proofs, kernel-checked only, standard core axioms).
-/

namespace EllipticCongruentLaw

/-! ============================================================================
    SECTION 1: ELEMENTARY NUMBER THEORY, IRRATIONALITY, & PYTHAGOREAN TRIPLES
    ============================================================================ -/

/-- No positive integers satisfy a^2 = 2 * b^2 (elementary infinite descent). -/
theorem no_pos_sq_eq_two_sq : ∀ b a : Nat, b > 0 → a * a ≠ 2 * (b * b) := by
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro a hb h
    have ha_even : a % 2 = 0 := by
      have h1 : (a * a) % 2 = ((a % 2) * (a % 2)) % 2 := Nat.mul_mod a a 2
      have hmod : (a * a) % 2 = 0 := by omega
      have h2 : a % 2 < 2 := Nat.mod_lt a (by omega)
      have hc : a % 2 = 0 ∨ a % 2 = 1 := by omega
      rcases hc with h0 | h1c
      · exact h0
      · rw [h1c] at h1; omega
    have ha2 : a = 2 * (a / 2) := by omega
    let a' := a / 2
    have hstep : 2 * (a' * a') = b * b := by
      have hsub : (2 * a') * (2 * a') = 2 * (b * b) := by
        rw [← ha2]; exact h
      have h4 : (2 * a') * (2 * a') = 4 * (a' * a') := by
        calc (2 * a') * (2 * a') = 2 * (a' * (2 * a')) := by rw [Nat.mul_assoc]
          _ = 2 * (2 * (a' * a')) := by rw [Nat.mul_left_comm a' 2 a']
          _ = 4 * (a' * a') := by rw [← Nat.mul_assoc]
      omega
    have hb_even : b % 2 = 0 := by
      have h1 : (b * b) % 2 = ((b % 2) * (b % 2)) % 2 := Nat.mul_mod b b 2
      have hmod : (b * b) % 2 = 0 := by omega
      have h2 : b % 2 < 2 := Nat.mod_lt b (by omega)
      have hc : b % 2 = 0 ∨ b % 2 = 1 := by omega
      rcases hc with h0 | h1c
      · exact h0
      · rw [h1c] at h1; omega
    have hb2 : b = 2 * (b / 2) := by omega
    let b' := b / 2
    have hb'_pos : b' > 0 := by omega
    have hb'_lt : b' < b := by omega
    have hnext : a' * a' = 2 * (b' * b') := by
      have hsub : 2 * (a' * a') = (2 * b') * (2 * b') := by
        rw [← hb2]; exact hstep
      have h4 : (2 * b') * (2 * b') = 4 * (b' * b') := by
        calc (2 * b') * (2 * b') = 2 * (b' * (2 * b')) := by rw [Nat.mul_assoc]
          _ = 2 * (2 * (b' * b')) := by rw [Nat.mul_left_comm b' 2 b']
          _ = 4 * (b' * b') := by rw [← Nat.mul_assoc]
      omega
    exact ih b' hb'_lt a' hb'_pos hnext

/-- No positive integers satisfy a^2 = 3 * b^2 (elementary infinite descent). -/
theorem no_pos_sq_eq_three_sq : ∀ b a : Nat, b > 0 → a * a ≠ 3 * (b * b) := by
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro a hb h
    have ha_div3 : a % 3 = 0 := by
      have h1 : (a * a) % 3 = ((a % 3) * (a % 3)) % 3 := Nat.mul_mod a a 3
      have hmod : (a * a) % 3 = 0 := by omega
      have h2 : a % 3 < 3 := Nat.mod_lt a (by omega)
      have hcases : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
      rcases hcases with h0 | h1c | h2c
      · exact h0
      · rw [h1c] at h1; omega
      · rw [h2c] at h1; omega
    have ha3 : a = 3 * (a / 3) := by omega
    let a' := a / 3
    have hstep : 3 * (a' * a') = b * b := by
      have hsub : (3 * a') * (3 * a') = 3 * (b * b) := by
        rw [← ha3]; exact h
      have h9 : (3 * a') * (3 * a') = 9 * (a' * a') := by
        calc (3 * a') * (3 * a') = 3 * (a' * (3 * a')) := by rw [Nat.mul_assoc]
          _ = 3 * (3 * (a' * a')) := by rw [Nat.mul_left_comm a' 3 a']
          _ = 9 * (a' * a') := by rw [← Nat.mul_assoc]
      omega
    have hb_div3 : b % 3 = 0 := by
      have h1 : (b * b) % 3 = ((b % 3) * (b % 3)) % 3 := Nat.mul_mod b b 3
      have hmod : (b * b) % 3 = 0 := by omega
      have h2 : b % 3 < 3 := Nat.mod_lt b (by omega)
      have hcases : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
      rcases hcases with h0 | h1c | h2c
      · exact h0
      · rw [h1c] at h1; omega
      · rw [h2c] at h1; omega
    have hb3 : b = 3 * (b / 3) := by omega
    let b' := b / 3
    have hb'_pos : b' > 0 := by omega
    have hb'_lt : b' < b := by omega
    have hnext : a' * a' = 3 * (b' * b') := by
      have hsub : 3 * (a' * a') = (3 * b') * (3 * b') := by
        rw [← hb3]; exact hstep
      have h9 : (3 * b') * (3 * b') = 9 * (b' * b') := by
        calc (3 * b') * (3 * b') = 3 * (b' * (3 * b')) := by rw [Nat.mul_assoc]
          _ = 3 * (3 * (b' * b')) := by rw [Nat.mul_left_comm b' 3 b']
          _ = 9 * (b' * b') := by rw [← Nat.mul_assoc]
      omega
    exact ih b' hb'_lt a' hb'_pos hnext

private theorem int_natAbs_mul_self (x : Int) : ((x.natAbs * x.natAbs : Nat) : Int) = x * x := by
  have h1 : (x.natAbs : Int) * (x.natAbs : Int) = x * x := by
    cases Int.natAbs_eq x with
    | inl h =>
      calc (x.natAbs : Int) * (x.natAbs : Int) = x * x := by rw [← h]
    | inr h =>
      calc (x.natAbs : Int) * (x.natAbs : Int)
          = (-(x.natAbs : Int)) * (-(x.natAbs : Int)) := by rw [Int.neg_mul_neg]
        _ = x * x := by rw [← h]
  exact h1

/-- No integers with b ≠ 0 satisfy a^2 = 2 * b^2. -/
theorem int_no_nonzero_sq_eq_two_sq (a b : Int) (hb : b ≠ 0) : a * a ≠ 2 * (b * b) := by
  intro h
  have hnat : a.natAbs * a.natAbs = 2 * (b.natAbs * b.natAbs) := by
    have hcast : ((a.natAbs * a.natAbs : Nat) : Int) = ((2 * (b.natAbs * b.natAbs) : Nat) : Int) := by
      have ha := int_natAbs_mul_self a
      have hb' := int_natAbs_mul_self b
      have h2 : ((2 * (b.natAbs * b.natAbs) : Nat) : Int) = 2 * ((b.natAbs * b.natAbs : Nat) : Int) := rfl
      rw [ha, h2, hb']
      exact h
    exact Int.ofNat.inj hcast
  have hbpos : b.natAbs > 0 := Nat.pos_of_ne_zero (fun h0 => hb (Int.natAbs_eq_zero.mp h0))
  exact no_pos_sq_eq_two_sq b.natAbs a.natAbs hbpos hnat

/-- No integers with b ≠ 0 satisfy a^2 = 3 * b^2. -/
theorem int_no_nonzero_sq_eq_three_sq (a b : Int) (hb : b ≠ 0) : a * a ≠ 3 * (b * b) := by
  intro h
  have hnat : a.natAbs * a.natAbs = 3 * (b.natAbs * b.natAbs) := by
    have hcast : ((a.natAbs * a.natAbs : Nat) : Int) = ((3 * (b.natAbs * b.natAbs) : Nat) : Int) := by
      have ha := int_natAbs_mul_self a
      have hb' := int_natAbs_mul_self b
      have h3 : ((3 * (b.natAbs * b.natAbs) : Nat) : Int) = 3 * ((b.natAbs * b.natAbs : Nat) : Int) := rfl
      rw [ha, h3, hb']
      exact h
    exact Int.ofNat.inj hcast
  have hbpos : b.natAbs > 0 := Nat.pos_of_ne_zero (fun h0 => hb (Int.natAbs_eq_zero.mp h0))
  exact no_pos_sq_eq_three_sq b.natAbs a.natAbs hbpos hnat

/-- If g^2 divides m^2 in Nat, then g divides m. -/
theorem nat_dvd_of_sq_dvd_sq (g m : Nat) (h : g * g ∣ m * m) : g ∣ m := by
  by_cases hg : g = 0
  · subst hg
    rcases h with ⟨k, hk⟩
    have hm : m = 0 := by
      rcases Nat.mul_eq_zero.mp (by simpa using hk) with h0 | h0 <;> exact h0
    subst hm; exact ⟨0, rfl⟩
  · let d := Nat.gcd g m
    have hd_pos : d > 0 := Nat.gcd_pos_of_pos_left m (Nat.pos_of_ne_zero hg)
    have hdg : d ∣ g := Nat.gcd_dvd_left g m
    have hdm : d ∣ m := Nat.gcd_dvd_right g m
    rcases hdg with ⟨g1, hg1⟩
    rcases hdm with ⟨m1, hm1⟩
    have hcop : Nat.Coprime g1 m1 := by
      have hgcd : Nat.gcd (d * g1) (d * m1) = d := by rw [← hg1, ← hm1]
      rw [Nat.gcd_mul_left] at hgcd
      have h1 : d * Nat.gcd g1 m1 = d * 1 := by omega
      exact Nat.eq_of_mul_eq_mul_left hd_pos h1
    rcases h with ⟨k, hk⟩
    have hsq : d * d * (m1 * m1) = d * d * (g1 * g1 * k) := by
      have hm_eq : m = d * m1 := hm1
      have hg_eq : g = d * g1 := hg1
      grind
    have hdd_pos : d * d > 0 := Nat.mul_pos hd_pos hd_pos
    have hred : m1 * m1 = g1 * g1 * k := Nat.eq_of_mul_eq_mul_left hdd_pos hsq
    have hg1_dvd : g1 ∣ m1 * m1 := ⟨g1 * k, by rw [hred, Nat.mul_assoc]⟩
    have hcop_sq : Nat.Coprime g1 (m1 * m1) := hcop.mul_right hcop
    have hg1_dvd1 : g1 ∣ 1 := by
      have hgcd1 : Nat.gcd g1 (m1 * m1) = 1 := hcop_sq
      have hdvd_gcd : g1 ∣ Nat.gcd g1 (m1 * m1) := Nat.dvd_gcd (Nat.dvd_refl g1) hg1_dvd
      rw [hgcd1] at hdvd_gcd
      exact hdvd_gcd
    have hg1_eq1 : g1 = 1 := Nat.eq_one_of_dvd_one hg1_dvd1
    rw [hg1, hg1_eq1, Nat.mul_one]
    exact ⟨m1, hm1⟩

/-- If gcd(a, b) = 1 and a * b = c^2 in Nat, then a and b are both perfect squares. -/
theorem nat_coprime_mul_eq_sq (a b c : Nat) (hcop : Nat.Coprime a b) (hab : a * b = c * c) :
    (∃ u : Nat, a = u * u) ∧ (∃ v : Nat, b = v * v) := by
  by_cases hc : c = 0
  · subst hc
    have h0 : a * b = 0 := hab
    rcases Nat.mul_eq_zero.mp h0 with ha | hb
    · subst ha
      have hb1 : b = 1 := by simpa [Nat.Coprime] using hcop
      exact ⟨⟨0, rfl⟩, ⟨1, by omega⟩⟩
    · subst hb
      have ha1 : a = 1 := by simpa [Nat.Coprime] using hcop
      exact ⟨⟨1, by omega⟩, ⟨0, rfl⟩⟩
  · have hc_pos : c > 0 := Nat.pos_of_ne_zero hc
    let u := Nat.gcd a c
    let v := Nat.gcd b c
    have huv : u * v = c := by
      -- Prove u * v ∣ c and c ∣ u * v (since gcd(u, v) = 1 and a * b = c * c)
      have hcop_uv : Nat.Coprime u v :=
        (hcop.coprime_dvd_left (Nat.gcd_dvd_left a c)).coprime_dvd_right (Nat.gcd_dvd_left b c)
      have huv_dvd_c : u * v ∣ c :=
        hcop_uv.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_right a c) (Nat.gcd_dvd_right b c)
      have hc_dvd_uv : c ∣ u * v := by
        have h1 : c ∣ a * b := ⟨c, hab⟩
        -- Write a = u * a', c = u * c' with gcd(a', c') = 1
        have hu_pos : u > 0 := Nat.gcd_pos_of_pos_right a hc_pos
        rcases Nat.gcd_dvd_left a c with ⟨a', ha'⟩
        rcases Nat.gcd_dvd_right a c with ⟨c', hc'⟩
        have hcop_ac' : Nat.Coprime a' c' := by
          have hgcd : Nat.gcd (u * a') (u * c') = u := by rw [← ha', ← hc']
          rw [Nat.gcd_mul_left] at hgcd
          have : u * Nat.gcd a' c' = u * 1 := by omega
          exact Nat.eq_of_mul_eq_mul_left hu_pos this
        have hc'_dvd_b : c' ∣ b := by
          have h2 : u * c' ∣ u * (a' * b) := by
            rw [← hc', ← Nat.mul_assoc, ← ha']; exact h1
          have h3 : c' ∣ a' * b := (Nat.mul_dvd_mul_iff_left hu_pos).mp h2
          exact hcop_ac'.symm.dvd_of_dvd_mul_left h3
        have hc'_dvd_c : c' ∣ c := ⟨u, by rw [Nat.mul_comm]; exact hc'⟩
        have hc'_dvd_v : c' ∣ v := Nat.dvd_gcd hc'_dvd_b hc'_dvd_c
        rw [hc']
        exact Nat.mul_dvd_mul_left u hc'_dvd_v
      exact Nat.dvd_antisymm huv_dvd_c hc_dvd_uv
    have hu_dvd : u ∣ a := Nat.gcd_dvd_left a c
    have hv_dvd : v ∣ b := Nat.gcd_dvd_left b c
    rcases hu_dvd with ⟨a1, ha1⟩
    rcases hv_dvd with ⟨b1, hb1⟩
    have huv_pos : u * v > 0 := by rw [huv]; exact hc_pos
    have ha1b1 : a1 * b1 = u * v := by
      have hprod : (u * v) * (a1 * b1) = (u * v) * (u * v) := by
        calc (u * v) * (a1 * b1)
            = (u * a1) * (v * b1) := by
                rw [Nat.mul_assoc u v (a1 * b1), Nat.mul_left_comm v a1 b1,
                    ← Nat.mul_assoc u a1 (v * b1)]
          _ = a * b := by rw [← ha1, ← hb1]
          _ = c * c := hab
          _ = (u * v) * (u * v) := by rw [huv]
      exact Nat.eq_of_mul_eq_mul_left huv_pos hprod
    have hcop_u_b1 : Nat.Coprime u b1 := by
      have h1 : Nat.Coprime u b := hcop.coprime_dvd_left ⟨a1, ha1⟩
      exact h1.coprime_dvd_right ⟨v, by rw [Nat.mul_comm]; exact hb1⟩
    have hcop_v_a1 : Nat.Coprime v a1 := by
      have h1 : Nat.Coprime a v := hcop.coprime_dvd_right ⟨b1, hb1⟩
      have h2 : Nat.Coprime a1 v := h1.coprime_dvd_left ⟨u, by rw [Nat.mul_comm]; exact ha1⟩
      exact h2.symm
    have hu_dvd_a1 : u ∣ a1 := by
      have h1 : u ∣ a1 * b1 := ⟨v, ha1b1⟩
      exact hcop_u_b1.dvd_of_dvd_mul_right h1
    have hv_dvd_b1 : v ∣ b1 := by
      have h1 : v ∣ a1 * b1 := ⟨u, by rw [ha1b1, Nat.mul_comm]⟩
      exact hcop_v_a1.dvd_of_dvd_mul_left h1
    rcases hu_dvd_a1 with ⟨k1, hk1⟩
    rcases hv_dvd_b1 with ⟨k2, hk2⟩
    have hk12 : k1 * k2 = 1 := by
      have hprod : (u * v) * (k1 * k2) = (u * v) * 1 := by
        calc (u * v) * (k1 * k2)
            = (u * k1) * (v * k2) := by
                rw [Nat.mul_assoc u v (k1 * k2), Nat.mul_left_comm v k1 k2,
                    ← Nat.mul_assoc u k1 (v * k2)]
          _ = a1 * b1 := by rw [← hk1, ← hk2]
          _ = u * v := ha1b1
          _ = (u * v) * 1 := (Nat.mul_one _).symm
      exact Nat.eq_of_mul_eq_mul_left huv_pos hprod
    have hk1_eq1 : k1 = 1 := Nat.eq_one_of_mul_eq_one_right hk12
    have hk2_eq1 : k2 = 1 := Nat.eq_one_of_mul_eq_one_left hk12
    refine ⟨⟨u, ?_⟩, ⟨v, ?_⟩⟩
    · rw [ha1, hk1, hk1_eq1, Nat.mul_one]
    · rw [hb1, hk2, hk2_eq1, Nat.mul_one]

/-- Odd square is 1 mod 4. -/
theorem nat_odd_sq_mod4 (n : Nat) (h : n % 2 = 1) : (n * n) % 4 = 1 := by
  have hk : n = 2 * (n / 2) + 1 := by omega
  let k := n / 2
  have hexp : n * n = 4 * (k * k + k) + 1 := by
    have hk' : n = 2 * k + 1 := hk
    grind
  omega

/-- Even square is 0 mod 4. -/
theorem nat_even_sq_mod4 (n : Nat) (h : n % 2 = 0) : (n * n) % 4 = 0 := by
  have hk : n = 2 * (n / 2) := by omega
  let k := n / 2
  have hexp : n * n = 4 * (k * k) := by
    rw [hk, Nat.mul_assoc, Nat.mul_left_comm k 2 k, ← Nat.mul_assoc]
  omega

/-- Primitive Pythagorean triple parametrization (self-contained via Nat.gcd). -/
theorem primitive_pythagorean_triple
    (a b c : Nat) (ha : a > 0) (hb : b > 0) (_hc : c > 0)
    (hcop : Nat.Coprime a b) (ha_odd : a % 2 = 1) (hb_even : b % 2 = 0)
    (hpyth : a * a + b * b = c * c) :
    ∃ m n : Nat, m > n ∧ n > 0 ∧ Nat.Coprime m n ∧
      a = m * m - n * n ∧ b = 2 * m * n ∧ c = m * m + n * n := by
  have hc_odd : c % 2 = 1 := by
    have ha4 := nat_odd_sq_mod4 a ha_odd
    have hb4 := nat_even_sq_mod4 b hb_even
    have hc4 : (c * c) % 4 = 1 := by omega
    apply Classical.byContradiction; intro hne
    have hce : c % 2 = 0 := by omega
    have := nat_even_sq_mod4 c hce
    omega
  have ha_lt_c : a < c := by
    apply Classical.byContradiction; intro hge
    have hle : c ≤ a := by omega
    have hsq : c * c ≤ a * a := Nat.mul_le_mul hle hle
    have hb2 : b * b > 0 := Nat.mul_pos hb hb
    omega
  let s := (c + a) / 2
  let t := (c - a) / 2
  let k := b / 2
  have hs2 : c + a = 2 * s := by omega
  have ht2 : c - a = 2 * t := by omega
  have hb2 : b = 2 * k := by omega
  have hst_sum : s + t = c := by omega
  have hst_diff : s - t = a := by omega
  have ht_pos : t > 0 := by omega
  have hs_gt_t : s > t := by omega
  have hst_eq : s * t = k * k := by
    have h4 : 4 * (s * t) = 4 * (k * k) := by
      have hdiff : (c + a) * (c - a) = c * c - a * a := by
        have h1 : (c + a) * (c - a) + a * a = c * c := by
          have hle : a ≤ c := Nat.le_of_lt ha_lt_c
          calc (c + a) * (c - a) + a * a
              = c * (c - a) + a * (c - a) + a * a := by rw [Nat.add_mul]
            _ = (c * c - c * a) + (a * c - a * a) + a * a := by
                  rw [Nat.mul_sub, Nat.mul_sub]
            _ = c * c := by
                  have hca : c * a = a * c := Nat.mul_comm c a
                  have haa_le : a * a ≤ a * c := Nat.mul_le_mul_left a hle
                  have hac_le : c * a ≤ c * c := Nat.mul_le_mul_left c hle
                  omega
        omega
      have hba : c * c - a * a = b * b := by omega
      have hlhs : (c + a) * (c - a) = 4 * (s * t) := by
        rw [hs2, ht2, Nat.mul_assoc, Nat.mul_left_comm s 2 t, ← Nat.mul_assoc]
      have hrhs : b * b = 4 * (k * k) := by
        rw [hb2, Nat.mul_assoc, Nat.mul_left_comm k 2 k, ← Nat.mul_assoc]
      omega
    omega
  have hcop_st : Nat.Coprime s t := by
    let g := Nat.gcd s t
    have hgs : g ∣ s := Nat.gcd_dvd_left s t
    have hgt : g ∣ t := Nat.gcd_dvd_right s t
    have hga : g ∣ a := by
      rw [← hst_diff]; exact Nat.dvd_sub hgs hgt
    have hgb2 : g ∣ b * b := by
      have h1 : g ∣ s * t := Nat.dvd_trans hgs ⟨t, rfl⟩
      have h2 : b * b = 4 * (s * t) := by
        rw [hst_eq, hb2, Nat.mul_assoc, Nat.mul_left_comm k 2 k, ← Nat.mul_assoc]
      rw [h2]; exact Nat.dvd_trans h1 ⟨4, by rw [Nat.mul_comm]⟩
    have hcop_ab2 : Nat.Coprime a (b * b) := hcop.mul_right hcop
    have hg_dvd1 : g ∣ 1 := by
      have hd : g ∣ Nat.gcd a (b * b) := Nat.dvd_gcd hga hgb2
      rw [hcop_ab2] at hd
      exact hd
    exact Nat.eq_one_of_dvd_one hg_dvd1
  rcases nat_coprime_mul_eq_sq s t k hcop_st hst_eq with ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
  have hn_pos : n > 0 := by
    apply Classical.byContradiction; intro h0
    have hn0 : n = 0 := by omega
    rw [hn0] at hn; omega
  have hm_gt_n : m > n := by
    apply Classical.byContradiction; intro hle
    have h1 : m ≤ n := by omega
    have h2 : m * m ≤ n * n := Nat.mul_le_mul h1 h1
    omega
  have hcop_mn : Nat.Coprime m n := by
    have h1 : Nat.gcd m n ∣ m * m := Nat.dvd_trans (Nat.gcd_dvd_left m n) ⟨m, rfl⟩
    have h2 : Nat.gcd m n ∣ n * n := Nat.dvd_trans (Nat.gcd_dvd_right m n) ⟨n, rfl⟩
    rw [← hm] at h1; rw [← hn] at h2
    have h3 : Nat.gcd m n ∣ Nat.gcd s t := Nat.dvd_gcd h1 h2
    rw [hcop_st] at h3
    exact Nat.eq_one_of_dvd_one h3
  have hk_eq : k = m * n := by
    have hsq : k * k = (m * n) * (m * n) := by
      calc k * k = s * t := hst_eq.symm
        _ = (m * m) * (n * n) := by rw [hm, hn]
        _ = (m * n) * (m * n) := by
              rw [Nat.mul_assoc m m (n * n), Nat.mul_left_comm m n n,
                  ← Nat.mul_assoc m n (m * n)]
    apply Classical.byContradiction; intro hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have : k * k < (m * n) * (m * n) := Nat.mul_lt_mul_of_lt_of_lt hlt hlt
      omega
    · have : (m * n) * (m * n) < k * k := Nat.mul_lt_mul_of_lt_of_lt hgt hgt
      omega
  refine ⟨m, n, hm_gt_n, hn_pos, hcop_mn, ?_, ?_, ?_⟩
  · omega
  · rw [hb2, hk_eq, Nat.mul_assoc]
  · omega

/-! ============================================================================
    SECTION 2: COMPLETE SELF-CONTAINED FERMAT INFINITE DESCENT (n = 1 AND n = 2)
    ============================================================================ -/

/-- Definition of a congruent number n via cleared-denominator right triangles. -/
def IsCongruent (n : Nat) : Prop :=
  ∃ a b c d : Nat, a > 0 ∧ b > 0 ∧ c > 0 ∧ d > 0 ∧
    a * a + b * b = c * c ∧ a * b = 2 * n * (d * d)

private theorem nat_pow4_eq (x : Nat) : x * x * (x * x) = x ^ 4 := by
  simp [Nat.pow_succ, Nat.mul_assoc]

/-- Fermat's infinite descent for x^4 + y^4 = z^2 (no positive integer solutions). -/
theorem fermat_no_pos_x4_plus_y4_eq_z2 :
    ∀ z x y : Nat, x > 0 → y > 0 → z > 0 →
      (x * x) * (x * x) + (y * y) * (y * y) ≠ z * z := by
  intro z
  induction z using Nat.strongRecOn with
  | ind z ih =>
    intro x y hx hy hz heq
    -- Step 1: reduce to gcd(x, y) = 1
    let g := Nat.gcd x y
    have hg_pos : g > 0 := Nat.gcd_pos_of_pos_left y hx
    by_cases hg1 : g > 1
    · rcases Nat.gcd_dvd_left x y with ⟨x1, hx1⟩
      rcases Nat.gcd_dvd_right x y with ⟨y1, hy1⟩
      have hg4_dvd : (g * g) * (g * g) ∣ z * z := by
        refine ⟨(x1 * x1) * (x1 * x1) + (y1 * y1) * (y1 * y1), ?_⟩
        have hx4 : (x * x) * (x * x) = (g * g) * (g * g) * ((x1 * x1) * (x1 * x1)) := by
          rw [hx1]
          have hgx : (g * x1) * (g * x1) = (g * g) * (x1 * x1) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm x1 g x1, ← Nat.mul_assoc]
          rw [hgx, Nat.mul_assoc, Nat.mul_left_comm (x1 * x1) (g * g) (x1 * x1), ← Nat.mul_assoc]
        have hy4 : (y * y) * (y * y) = (g * g) * (g * g) * ((y1 * y1) * (y1 * y1)) := by
          rw [hy1]
          have hgy : (g * y1) * (g * y1) = (g * g) * (y1 * y1) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm y1 g y1, ← Nat.mul_assoc]
          rw [hgy, Nat.mul_assoc, Nat.mul_left_comm (y1 * y1) (g * g) (y1 * y1), ← Nat.mul_assoc]
        rw [← heq, hx4, hy4, ← Nat.mul_add]
      have hg2_dvd_z : g * g ∣ z := nat_dvd_of_sq_dvd_sq (g * g) z hg4_dvd
      rcases hg2_dvd_z with ⟨z1, hz1⟩
      have hx1_pos : x1 > 0 := by
        apply Classical.byContradiction; intro h0; have : x1 = 0 := by omega
        rw [this, Nat.mul_zero] at hx1; omega
      have hy1_pos : y1 > 0 := by
        apply Classical.byContradiction; intro h0; have : y1 = 0 := by omega
        rw [this, Nat.mul_zero] at hy1; omega
      have hz1_pos : z1 > 0 := by
        apply Classical.byContradiction; intro h0; have : z1 = 0 := by omega
        rw [this, Nat.mul_zero] at hz1; omega
      have hz1_lt : z1 < z := by
        have hg2_gt1 : g * g > 1 := by
          have h2 : g ≥ 2 := hg1
          have := Nat.mul_le_mul h2 h2
          omega
        have : 1 * z1 < (g * g) * z1 := Nat.mul_lt_mul_of_pos_right hg2_gt1 hz1_pos
        omega
      have hred : (x1 * x1) * (x1 * x1) + (y1 * y1) * (y1 * y1) = z1 * z1 := by
        have hmul : (g * g) * (g * g) * ((x1 * x1) * (x1 * x1) + (y1 * y1) * (y1 * y1)) =
            (g * g) * (g * g) * (z1 * z1) := by
          have hx4 : (x * x) * (x * x) = (g * g) * (g * g) * ((x1 * x1) * (x1 * x1)) := by
            rw [hx1]
            have hgx : (g * x1) * (g * x1) = (g * g) * (x1 * x1) := by
              rw [Nat.mul_assoc, Nat.mul_left_comm x1 g x1, ← Nat.mul_assoc]
            rw [hgx, Nat.mul_assoc, Nat.mul_left_comm (x1 * x1) (g * g) (x1 * x1), ← Nat.mul_assoc]
          have hy4 : (y * y) * (y * y) = (g * g) * (g * g) * ((y1 * y1) * (y1 * y1)) := by
            rw [hy1]
            have hgy : (g * y1) * (g * y1) = (g * g) * (y1 * y1) := by
              rw [Nat.mul_assoc, Nat.mul_left_comm y1 g y1, ← Nat.mul_assoc]
            rw [hgy, Nat.mul_assoc, Nat.mul_left_comm (y1 * y1) (g * g) (y1 * y1), ← Nat.mul_assoc]
          have hz2 : z * z = (g * g) * (g * g) * (z1 * z1) := by
            rw [hz1, Nat.mul_assoc, Nat.mul_left_comm z1 (g * g) z1, ← Nat.mul_assoc]
          rw [Nat.mul_add, ← hx4, ← hy4, heq, hz2]
        have hg4_pos : (g * g) * (g * g) > 0 := Nat.mul_pos (Nat.mul_pos hg_pos hg_pos) (Nat.mul_pos hg_pos hg_pos)
        exact Nat.eq_of_mul_eq_mul_left hg4_pos hmul
      exact ih z1 hz1_lt x1 y1 hx1_pos hy1_pos hz1_pos hred
    · have hcop_xy : Nat.Coprime x y := by
        show Nat.gcd x y = 1; omega
      -- One of x, y is odd and the other even; prove the descent lemma given x odd, y even
      have hdesc : ∀ x0 y0 : Nat, x0 > 0 → y0 > 0 → Nat.Coprime x0 y0 →
          x0 % 2 = 1 → y0 % 2 = 0 →
          (x0 * x0) * (x0 * x0) + (y0 * y0) * (y0 * y0) = z * z → False := by
        intro x0 y0 hx0 hy0 hcop0 hx0_odd hy0_even heq0
        have hcop_sq : Nat.Coprime (x0 * x0) (y0 * y0) :=
          (hcop0.mul_left hcop0).mul_right (hcop0.mul_left hcop0)
        have hx02_odd : (x0 * x0) % 2 = 1 := by
          have := nat_odd_sq_mod4 x0 hx0_odd; omega
        have hy02_even : (y0 * y0) % 2 = 0 := by
          have := nat_even_sq_mod4 y0 hy0_even; omega
        rcases primitive_pythagorean_triple (x0 * x0) (y0 * y0) z
            (Nat.mul_pos hx0 hx0) (Nat.mul_pos hy0 hy0) hz
            hcop_sq hx02_odd hy02_even heq0 with
          ⟨m, n, hmn, hn_pos, hcop_mn, hx0_eq, hy0_eq, hz_eq⟩
        have hm_pos : m > 0 := by omega
        -- x0^2 + n^2 = m^2
        have hpyth2 : x0 * x0 + n * n = m * m := by
          have hle : n * n ≤ m * m := Nat.mul_le_mul (Nat.le_of_lt hmn) (Nat.le_of_lt hmn)
          omega
        -- x0 is odd, so n must be even and m must be odd (mod 4)
        have hn_even : n % 2 = 0 := by
          apply Classical.byContradiction; intro hn_ne
          have hn_odd : n % 2 = 1 := by omega
          have h1 := nat_odd_sq_mod4 x0 hx0_odd
          have h2 := nat_odd_sq_mod4 n hn_odd
          have hm4 : (m * m) % 4 = 2 := by omega
          by_cases hm_p : m % 2 = 0
          · have := nat_even_sq_mod4 m hm_p; omega
          · have hm_o : m % 2 = 1 := by omega
            have := nat_odd_sq_mod4 m hm_o; omega
        let n1 := n / 2
        have hn2 : n = 2 * n1 := by omega
        have hn1_pos : n1 > 0 := by omega
        let y1 := y0 / 2
        have hy1_eq : y0 = 2 * y1 := by omega
        have hmn1_sq : m * n1 = y1 * y1 := by
          have h4 : 4 * (m * n1) = 4 * (y1 * y1) := by
            have hl : y0 * y0 = 4 * (y1 * y1) := by
              rw [hy1_eq, Nat.mul_assoc, Nat.mul_left_comm y1 2 y1, ← Nat.mul_assoc]
            have hr : 2 * m * n = 4 * (m * n1) := by
              rw [hn2, Nat.mul_assoc, Nat.mul_left_comm m 2 n1, ← Nat.mul_assoc]
            omega
          omega
        have hcop_mn1 : Nat.Coprime m n1 :=
          hcop_mn.coprime_dvd_right ⟨2, by rw [Nat.mul_comm]; exact hn2⟩
        rcases nat_coprime_mul_eq_sq m n1 y1 hcop_mn1 hmn1_sq with ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
        have hu_pos : u > 0 := by
          apply Classical.byContradiction; intro h0; have : u = 0 := by omega
          rw [this] at hu; omega
        -- Apply primitive Pythagorean triple to (x0, n, m)
        have hcop_x0n : Nat.Coprime x0 n := by
          let d := Nat.gcd x0 n
          have hdx0 : d ∣ x0 := Nat.gcd_dvd_left x0 n
          have hdn : d ∣ n := Nat.gcd_dvd_right x0 n
          have hdm2 : d ∣ m * m := by
            rw [← hpyth2]
            exact Nat.dvd_add (Nat.dvd_trans hdx0 ⟨x0, rfl⟩) (Nat.dvd_trans hdn ⟨n, rfl⟩)
          have hcop_nm2 : Nat.Coprime n (m * m) := (hcop_mn.symm).mul_right (hcop_mn.symm)
          have hd1 : d ∣ 1 := by
            have h := Nat.dvd_gcd hdn hdm2
            rw [hcop_nm2] at h
            exact h
          exact Nat.eq_one_of_dvd_one hd1
        rcases primitive_pythagorean_triple x0 n m hx0 hn_pos hm_pos
            hcop_x0n hx0_odd hn_even hpyth2 with
          ⟨p, q, hpq, hq_pos, hcop_pq, _, hn_pq, hm_pq⟩
        have hp_pos : p > 0 := by omega
        have hpq_sq : p * q = v * v := by
          have : 2 * n1 = 2 * (p * q) := by
            rw [← hn2, hn_pq, Nat.mul_assoc]
          omega
        rcases nat_coprime_mul_eq_sq p q v hcop_pq hpq_sq with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
        have ha_pos : a > 0 := by
          apply Classical.byContradiction; intro h0; have : a = 0 := by omega
          rw [this] at ha; omega
        have hb_pos : b > 0 := by
          apply Classical.byContradiction; intro h0; have : b = 0 := by omega
          rw [this] at hb; omega
        have hnew : (a * a) * (a * a) + (b * b) * (b * b) = u * u := by
          rw [← ha, ← hb, ← hm_pq, hu]
        have hu_lt_z : u < z := by
          have hu_le_m : u ≤ u * u := Nat.le_mul_self u
          have hm_le_m2 : m ≤ m * m := Nat.le_mul_self m
          have hn2_pos : n * n > 0 := Nat.mul_pos hn_pos hn_pos
          omega
        exact ih u hu_lt_z a b ha_pos hb_pos hu_pos hnew
      -- Case split on parities of coprime x, y
      by_cases hx_odd : x % 2 = 1
      · by_cases hy_odd : y % 2 = 1
        · -- Both odd => x^4 + y^4 ≡ 2 (mod 4), impossible for z^2
          have h1 := nat_odd_sq_mod4 (x * x) (by have := nat_odd_sq_mod4 x hx_odd; omega)
          have h2 := nat_odd_sq_mod4 (y * y) (by have := nat_odd_sq_mod4 y hy_odd; omega)
          have hz4 : (z * z) % 4 = 2 := by omega
          by_cases hz_e : z % 2 = 0
          · have := nat_even_sq_mod4 z hz_e; omega
          · have := nat_odd_sq_mod4 z (by omega); omega
        · exact hdesc x y hx hy hcop_xy hx_odd (by omega) heq
      · have hx_even : x % 2 = 0 := by omega
        have hy_odd : y % 2 = 1 := by
          apply Classical.byContradiction; intro hy_e
          have h2x : 2 ∣ x := ⟨x / 2, by omega⟩
          have h2y : 2 ∣ y := ⟨y / 2, by omega⟩
          have h2g : 2 ∣ Nat.gcd x y := Nat.dvd_gcd h2x h2y
          rw [hcop_xy] at h2g
          have := Nat.eq_one_of_dvd_one h2g
          omega
        exact hdesc y x hy hx hcop_xy.symm hy_odd hx_even (by rw [Nat.add_comm]; exact heq)

/-- Fermat's Last Theorem for exponent 4 (direct corollary of x^4 + y^4 ≠ z^2). -/
theorem fermat_flt_exponent_4 (x y z : Nat) (hx : x > 0) (hy : y > 0) (hz : z > 0) :
    (x * x) * (x * x) + (y * y) * (y * y) ≠ (z * z) * (z * z) :=
  fermat_no_pos_x4_plus_y4_eq_z2 (z * z) x y hx hy (Nat.mul_pos hz hz)

/-- Fermat's infinite descent for y^4 + z^2 = x^4 (no positive integer solutions). -/
theorem fermat_no_pos_x4_minus_y4_eq_z2 :
    ∀ x y z : Nat, x > 0 → y > 0 → z > 0 →
      (y * y) * (y * y) + z * z ≠ (x * x) * (x * x) := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro y z hx hy hz heq
    let g := Nat.gcd x y
    have hg_pos : g > 0 := Nat.gcd_pos_of_pos_left y hx
    by_cases hg1 : g > 1
    · rcases Nat.gcd_dvd_left x y with ⟨x1, hx1⟩
      rcases Nat.gcd_dvd_right x y with ⟨y1, hy1⟩
      have hx4 : (x * x) * (x * x) = (g * g) * (g * g) * ((x1 * x1) * (x1 * x1)) := by
        rw [hx1]
        have hgx : (g * x1) * (g * x1) = (g * g) * (x1 * x1) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm x1 g x1, ← Nat.mul_assoc]
        rw [hgx, Nat.mul_assoc, Nat.mul_left_comm (x1 * x1) (g * g) (x1 * x1), ← Nat.mul_assoc]
      have hy4 : (y * y) * (y * y) = (g * g) * (g * g) * ((y1 * y1) * (y1 * y1)) := by
        rw [hy1]
        have hgy : (g * y1) * (g * y1) = (g * g) * (y1 * y1) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm y1 g y1, ← Nat.mul_assoc]
        rw [hgy, Nat.mul_assoc, Nat.mul_left_comm (y1 * y1) (g * g) (y1 * y1), ← Nat.mul_assoc]
      have hg4_dvd_z2 : (g * g) * (g * g) ∣ z * z := by
        have h1 : (g * g) * (g * g) ∣ (x * x) * (x * x) := ⟨(x1 * x1) * (x1 * x1), hx4⟩
        have h2 : (g * g) * (g * g) ∣ (y * y) * (y * y) := ⟨(y1 * y1) * (y1 * y1), hy4⟩
        have hsub : z * z = (x * x) * (x * x) - (y * y) * (y * y) := by omega
        rw [hsub]; exact Nat.dvd_sub h1 h2
      have hg2_dvd_z : g * g ∣ z := nat_dvd_of_sq_dvd_sq (g * g) z hg4_dvd_z2
      rcases hg2_dvd_z with ⟨z1, hz1⟩
      have hx1_pos : x1 > 0 := by
        apply Classical.byContradiction; intro h0; have : x1 = 0 := by omega
        rw [this, Nat.mul_zero] at hx1; omega
      have hy1_pos : y1 > 0 := by
        apply Classical.byContradiction; intro h0; have : y1 = 0 := by omega
        rw [this, Nat.mul_zero] at hy1; omega
      have hz1_pos : z1 > 0 := by
        apply Classical.byContradiction; intro h0; have : z1 = 0 := by omega
        rw [this, Nat.mul_zero] at hz1; omega
      have hx1_lt : x1 < x := by
        have hx_eq : x = g * x1 := hx1
        have : 1 * x1 < g * x1 := Nat.mul_lt_mul_of_pos_right hg1 hx1_pos
        omega
      have hz2 : z * z = (g * g) * (g * g) * (z1 * z1) := by
        rw [hz1, Nat.mul_assoc, Nat.mul_left_comm z1 (g * g) z1, ← Nat.mul_assoc]
      have hred : (y1 * y1) * (y1 * y1) + z1 * z1 = (x1 * x1) * (x1 * x1) := by
        have hmul : (g * g) * (g * g) * ((y1 * y1) * (y1 * y1) + z1 * z1) =
            (g * g) * (g * g) * ((x1 * x1) * (x1 * x1)) := by
          rw [Nat.mul_add, ← hy4, ← hz2, heq, hx4]
        have hg4_pos : (g * g) * (g * g) > 0 :=
          Nat.mul_pos (Nat.mul_pos hg_pos hg_pos) (Nat.mul_pos hg_pos hg_pos)
        exact Nat.eq_of_mul_eq_mul_left hg4_pos hmul
      exact ih x1 hx1_lt y1 z1 hx1_pos hy1_pos hz1_pos hred
    · have hcop_xy : Nat.Coprime x y := by show Nat.gcd x y = 1; omega
      have hcop_y2z : Nat.Coprime (y * y) z := by
        let d := Nat.gcd (y * y) z
        have hdy2 : d ∣ y * y := Nat.gcd_dvd_left (y * y) z
        have hdz : d ∣ z := Nat.gcd_dvd_right (y * y) z
        have hdx4 : d ∣ (x * x) * (x * x) := by
          rw [← heq]
          exact Nat.dvd_add (Nat.dvd_trans hdy2 ⟨y * y, rfl⟩) (Nat.dvd_trans hdz ⟨z, rfl⟩)
        have hcop_y2x4 : Nat.Coprime (y * y) ((x * x) * (x * x)) := by
          have h1 : Nat.Coprime y x := hcop_xy.symm
          have h2 : Nat.Coprime (y * y) x := h1.mul_left h1
          have h3 : Nat.Coprime (y * y) (x * x) := h2.mul_right h2
          exact h3.mul_right h3
        have hd1 : d ∣ 1 := by
          have h := Nat.dvd_gcd hdy2 hdx4
          rw [hcop_y2x4] at h; exact h
        exact Nat.eq_one_of_dvd_one hd1
      -- x must be odd: if x even, y odd (by coprimality), then z^2 = x^4 - y^4 ≡ 3 mod 4, impossible
      have hx_odd : x % 2 = 1 := by
        apply Classical.byContradiction; intro hxe
        have hx_even : x % 2 = 0 := by omega
        have hy_odd : y % 2 = 1 := by
          apply Classical.byContradiction; intro hye
          have h2x : 2 ∣ x := ⟨x / 2, by omega⟩
          have h2y : 2 ∣ y := ⟨y / 2, by omega⟩
          have h2g : 2 ∣ Nat.gcd x y := Nat.dvd_gcd h2x h2y
          rw [hcop_xy] at h2g
          have := Nat.eq_one_of_dvd_one h2g; omega
        have h1 := nat_even_sq_mod4 (x * x) (by have := nat_even_sq_mod4 x hx_even; omega)
        have h2 := nat_odd_sq_mod4 (y * y) (by have := nat_odd_sq_mod4 y hy_odd; omega)
        have hz4 : (z * z) % 4 = 3 := by omega
        by_cases hze : z % 2 = 0
        · have := nat_even_sq_mod4 z hze; omega
        · have := nat_odd_sq_mod4 z (by omega); omega
      by_cases hy_odd : y % 2 = 1
      · -- Case 2: y odd => z even, primitive triple (y^2, z, x^2)
        have hz_even : z % 2 = 0 := by
          apply Classical.byContradiction; intro hzo
          have h1 := nat_odd_sq_mod4 (y * y) (by have := nat_odd_sq_mod4 y hy_odd; omega)
          have h2 := nat_odd_sq_mod4 z (by omega)
          have h3 := nat_odd_sq_mod4 (x * x) (by have := nat_odd_sq_mod4 x hx_odd; omega)
          omega
        have hy2_odd : (y * y) % 2 = 1 := by
          have := nat_odd_sq_mod4 y hy_odd; omega
        rcases primitive_pythagorean_triple (y * y) z (x * x)
            (Nat.mul_pos hy hy) hz (Nat.mul_pos hx hx)
            hcop_y2z hy2_odd hz_even heq with
          ⟨m, n, hmn, hn_pos, _, hy2_eq, _, hx2_eq⟩
        have hm_pos : m > 0 := by omega
        -- Multiply x^2 = m^2 + n^2 and y^2 = m^2 - n^2 => n^4 + (x*y)^2 = m^4 with m < x!
        have hnew : (n * n) * (n * n) + (x * y) * (x * y) = (m * m) * (m * m) := by
          have hle : n * n ≤ m * m := Nat.mul_le_mul (Nat.le_of_lt hmn) (Nat.le_of_lt hmn)
          have hxy : (x * y) * (x * y) = (m * m + n * n) * (m * m - n * n) := by
            calc (x * y) * (x * y) = (x * x) * (y * y) := by
                    rw [Nat.mul_assoc, Nat.mul_left_comm y x y, ← Nat.mul_assoc]
              _ = (m * m + n * n) * (m * m - n * n) := by rw [hx2_eq, hy2_eq]
          have hdiff : (n * n) * (n * n) + (m * m + n * n) * (m * m - n * n) = (m * m) * (m * m) := by
            let M := m * m
            let N := n * n
            have h1 : (M + N) * (M - N) = M * M - M * N + (N * M - N * N) := by
              rw [Nat.add_mul, Nat.mul_sub, Nat.mul_sub]
            have hMN : M * N = N * M := Nat.mul_comm M N
            have hNN_le : N * N ≤ N * M := Nat.mul_le_mul_left N hle
            have hMN_le : M * N ≤ M * M := Nat.mul_le_mul_left M hle
            change N * N + (M + N) * (M - N) = M * M
            omega
          rw [hxy]; exact hdiff
        have hm_lt_x : m < x := by
          have hn2_pos : n * n > 0 := Nat.mul_pos hn_pos hn_pos
          have hm2_lt : m * m < x * x := by omega
          apply Classical.byContradiction; intro hge
          have hle : x ≤ m := by omega
          have := Nat.mul_le_mul hle hle
          omega
        exact ih m hm_lt_x n (x * y) hm_pos hn_pos (Nat.mul_pos hx hy) hnew
      · -- Case 1: y even => z odd, primitive triple (z, y^2, x^2)
        have hy_even : y % 2 = 0 := by omega
        have hz_odd : z % 2 = 1 := by
          apply Classical.byContradiction; intro hze
          have h1 := nat_even_sq_mod4 (y * y) (by have := nat_even_sq_mod4 y hy_even; omega)
          have h2 := nat_even_sq_mod4 z (by omega)
          have h3 := nat_odd_sq_mod4 (x * x) (by have := nat_odd_sq_mod4 x hx_odd; omega)
          omega
        have hy2_even : (y * y) % 2 = 0 := by
          have := nat_even_sq_mod4 y hy_even; omega
        rcases primitive_pythagorean_triple z (y * y) (x * x)
            hz (Nat.mul_pos hy hy) (Nat.mul_pos hx hx)
            hcop_y2z.symm hz_odd hy2_even (by rw [Nat.add_comm]; exact heq) with
          ⟨m, n, hmn, hn_pos, hcop_mn, _, hy2_eq, hx2_eq⟩
        have hm_pos : m > 0 := by omega
        -- One of m, n is odd and the other even since m^2 + n^2 = x^2 (odd) and gcd(m, n) = 1
        have hstep1 : ∀ u w : Nat, u > 0 → w > 0 → Nat.Coprime u w →
            u % 2 = 1 → w % 2 = 0 → y * y = 2 * u * w → u * u + w * w = x * x → False := by
          intro u w hu hw hcop_uw hu_odd hw_even hy2_uw hpyth_uw
          let w1 := w / 2
          have hw2 : w = 2 * w1 := by omega
          have hw1_pos : w1 > 0 := by omega
          let y1 := y / 2
          have hy2 : y = 2 * y1 := by omega
          have huw1_sq : u * w1 = y1 * y1 := by
            have h4 : 4 * (u * w1) = 4 * (y1 * y1) := by
              have hl : y * y = 4 * (y1 * y1) := by
                rw [hy2, Nat.mul_assoc, Nat.mul_left_comm y1 2 y1, ← Nat.mul_assoc]
              have hr : 2 * u * w = 4 * (u * w1) := by
                rw [hw2, Nat.mul_assoc, Nat.mul_left_comm u 2 w1, ← Nat.mul_assoc]
              omega
            omega
          have hcop_uw1 : Nat.Coprime u w1 :=
            hcop_uw.coprime_dvd_right ⟨2, by rw [Nat.mul_comm]; exact hw2⟩
          rcases nat_coprime_mul_eq_sq u w1 y1 hcop_uw1 huw1_sq with ⟨⟨r, hr⟩, ⟨s, hs⟩⟩
          have hr_pos : r > 0 := by
            apply Classical.byContradiction; intro h0; have : r = 0 := by omega
            rw [this] at hr; omega
          have hs_pos : s > 0 := by
            apply Classical.byContradiction; intro h0; have : s = 0 := by omega
            rw [this] at hs; omega
          -- Apply primitive Pythagorean triple to (u, w, x)
          rcases primitive_pythagorean_triple u w x hu hw hx hcop_uw hu_odd hw_even hpyth_uw with
            ⟨p, q, hpq, hq_pos, hcop_pq, hu_pq, hw_pq, hx_pq⟩
          have hp_pos : p > 0 := by omega
          have hpq_sq : p * q = s * s := by
            have : 2 * w1 = 2 * (p * q) := by
              rw [← hw2, hw_pq, Nat.mul_assoc]
            omega
          rcases nat_coprime_mul_eq_sq p q s hcop_pq hpq_sq with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
          have ha_pos : a > 0 := by
            apply Classical.byContradiction; intro h0; have : a = 0 := by omega
            rw [this] at ha; omega
          have hb_pos : b > 0 := by
            apply Classical.byContradiction; intro h0; have : b = 0 := by omega
            rw [this] at hb; omega
          have hnew : (b * b) * (b * b) + r * r = (a * a) * (a * a) := by
            have hle : q * q ≤ p * p := Nat.mul_le_mul (Nat.le_of_lt hpq) (Nat.le_of_lt hpq)
            rw [← ha, ← hb, ← hr]
            omega
          have ha_lt_x : a < x := by
            have ha_le_p : a ≤ a * a := Nat.le_mul_self a
            have hp_le_p2 : p ≤ p * p := Nat.le_mul_self p
            have hq2_pos : q * q > 0 := Nat.mul_pos hq_pos hq_pos
            omega
          exact ih a ha_lt_x b r ha_pos hb_pos hr_pos hnew
        by_cases hm_odd : m % 2 = 1
        · by_cases hn_odd : n % 2 = 1
          · have h1 := nat_odd_sq_mod4 m hm_odd
            have h2 := nat_odd_sq_mod4 n hn_odd
            have h3 := nat_odd_sq_mod4 x hx_odd
            omega
          · exact hstep1 m n hm_pos hn_pos hcop_mn hm_odd (by omega) hy2_eq hx2_eq.symm
        · have hm_even : m % 2 = 0 := by omega
          have hn_odd : n % 2 = 1 := by
            apply Classical.byContradiction; intro hne
            have h2m : 2 ∣ m := ⟨m / 2, by omega⟩
            have h2n : 2 ∣ n := ⟨n / 2, by omega⟩
            have h2g : 2 ∣ Nat.gcd m n := Nat.dvd_gcd h2m h2n
            rw [hcop_mn] at h2g
            have := Nat.eq_one_of_dvd_one h2g; omega
          exact hstep1 n m hn_pos hm_pos hcop_mn.symm hn_odd hm_even
            (by rw [hy2_eq, Nat.mul_assoc, Nat.mul_comm m n, ← Nat.mul_assoc])
            (by rw [Nat.add_comm]; exact hx2_eq.symm)

/-- Complete self-contained Fermat infinite descent proof: n = 1 is NOT a congruent number. -/
theorem fermat_no_right_triangle_area_1 : ¬ IsCongruent 1 := by
  rintro ⟨a, b, c, d, ha, hb, hc, hd, hpyth, harea⟩
  -- (a^2 - b^2)^2 + (2d)^4 = c^4
  have hab_ne : a ≠ b := by
    intro heq; subst heq
    have : c * c = 2 * (a * a) := by omega
    exact no_pos_sq_eq_two_sq a c ha this
  let Z := if a > b then a * a - b * b else b * b - a * a
  have hZ_pos : Z > 0 := by
    dsimp [Z]
    split
    · rename_i hgt
      have : b * b < a * a := Nat.mul_lt_mul_of_lt_of_lt hgt hgt
      omega
    · rename_i hng
      have hlt : a < b := by omega
      have : a * a < b * b := Nat.mul_lt_mul_of_lt_of_lt hlt hlt
      omega
  have hZ_sq : (2 * d) * (2 * d) * ((2 * d) * (2 * d)) + Z * Z = (c * c) * (c * c) := by
    have h4ab : (2 * d) * (2 * d) * ((2 * d) * (2 * d)) = 4 * (a * a) * (b * b) := by
      have h2d2 : (2 * d) * (2 * d) = 2 * (a * b) := by
        have h1 : (2 * d) * (2 * d) = 4 * (d * d) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm d 2 d, ← Nat.mul_assoc]
        omega
      rw [h2d2]
      calc (2 * (a * b)) * (2 * (a * b))
          = 4 * ((a * b) * (a * b)) := by
              rw [Nat.mul_assoc, Nat.mul_left_comm (a * b) 2 (a * b), ← Nat.mul_assoc]
        _ = 4 * ((a * a) * (b * b)) := by
              congr 1
              rw [Nat.mul_assoc, Nat.mul_left_comm b a b, ← Nat.mul_assoc]
        _ = 4 * (a * a) * (b * b) := by rw [← Nat.mul_assoc]
    have hident : ∀ U V : Nat, U ≥ V → 4 * U * V + (U - V) * (U - V) = (U + V) * (U + V) := by
      intro U V hle
      have hcast : ((4 * U * V + (U - V) * (U - V) : Nat) : Int) = (((U + V) * (U + V) : Nat) : Int) := by
        have hsub : ((U - V : Nat) : Int) = (U : Int) - (V : Int) := Int.ofNat_sub hle
        have hl : ((4 * U * V + (U - V) * (U - V) : Nat) : Int) =
            4 * (U : Int) * (V : Int) + ((U - V : Nat) : Int) * ((U - V : Nat) : Int) := rfl
        have hr : (((U + V) * (U + V) : Nat) : Int) = ((U : Int) + (V : Int)) * ((U : Int) + (V : Int)) := rfl
        rw [hl, hr, hsub]
        grind
      exact Int.ofNat.inj hcast
    rw [h4ab, ← hpyth]
    dsimp [Z]
    split
    · rename_i hgt
      have hle : b * b ≤ a * a := Nat.mul_le_mul (Nat.le_of_lt hgt) (Nat.le_of_lt hgt)
      exact hident (a * a) (b * b) hle
    · rename_i hng
      have hle : a * a ≤ b * b := Nat.mul_le_mul (by omega) (by omega)
      have hcomm : 4 * (a * a) * (b * b) = 4 * (b * b) * (a * a) := by
        rw [Nat.mul_assoc, Nat.mul_comm (a * a) (b * b), ← Nat.mul_assoc]
      rw [hcomm, Nat.add_comm (a * a) (b * b)]
      exact hident (b * b) (a * a) hle
  exact fermat_no_pos_x4_minus_y4_eq_z2 c (2 * d) Z hc (by omega) hZ_pos hZ_sq

/-- Complete self-contained Fermat infinite descent proof: n = 2 is NOT a congruent number. -/
theorem fermat_no_right_triangle_area_2 : ¬ IsCongruent 2 := by
  rintro ⟨a, b, c, d, ha, hb, hc, hd, hpyth, harea⟩
  let g := Nat.gcd a b
  have hg_pos : g > 0 := Nat.gcd_pos_of_pos_left b ha
  rcases Nat.gcd_dvd_left a b with ⟨u, hu⟩
  rcases Nat.gcd_dvd_right a b with ⟨v, hv⟩
  have hcop : Nat.Coprime u v := by
    have hgcd : Nat.gcd (g * u) (g * v) = g := by rw [← hu, ← hv]
    rw [Nat.gcd_mul_left] at hgcd
    have h1 : g * Nat.gcd u v = g * 1 := by omega
    exact Nat.eq_of_mul_eq_mul_left hg_pos h1
  have hm_sq : a * b = (2 * d) * (2 * d) := by
    have h4 : (2 * d) * (2 * d) = 4 * (d * d) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm d 2 d, ← Nat.mul_assoc]
    omega
  have hu_eq : a = g * u := hu
  have hv_eq : b = g * v := hv
  have hg2_dvd_m2 : g * g ∣ (2 * d) * (2 * d) := by
    refine ⟨u * v, ?_⟩
    grind
  rcases nat_dvd_of_sq_dvd_sq g (2 * d) hg2_dvd_m2 with ⟨m1, hm1⟩
  have huv_sq : u * v = m1 * m1 := by
    have hprod : (g * g) * (u * v) = (g * g) * (m1 * m1) := by grind
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hg_pos hg_pos) hprod
  have hg2_dvd_c2 : g * g ∣ c * c := by
    refine ⟨u * u + v * v, ?_⟩
    grind
  rcases nat_dvd_of_sq_dvd_sq g c hg2_dvd_c2 with ⟨w, hw⟩
  have hu2v2 : u * u + v * v = w * w := by
    have hprod : (g * g) * (u * u + v * v) = (g * g) * (w * w) := by grind
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hg_pos hg_pos) hprod
  rcases nat_coprime_mul_eq_sq u v m1 hcop huv_sq with ⟨⟨r, hr⟩, ⟨s, hs⟩⟩
  have hr_pos : r > 0 := by
    apply Classical.byContradiction; intro h0; have : r = 0 := by omega
    rw [this] at hr; rw [hr, Nat.mul_zero] at hu; omega
  have hs_pos : s > 0 := by
    apply Classical.byContradiction; intro h0; have : s = 0 := by omega
    rw [this] at hs; rw [hs, Nat.mul_zero] at hv; omega
  have hw_pos : w > 0 := by
    apply Classical.byContradiction; intro h0; have : w = 0 := by omega
    rw [this, Nat.mul_zero] at hw; omega
  have hfinal : (r * r) * (r * r) + (s * s) * (s * s) = w * w := by
    rw [← hr, ← hs]; exact hu2v2
  exact fermat_no_pos_x4_plus_y4_eq_z2 w r s hr_pos hs_pos hw_pos hfinal

/-! ============================================================================
    SECTION 3: UNIVERSAL ELLIPTIC CURVE E_n, BIJECTION, DOUBLING, & TORSION
    ============================================================================ -/

/-- Homogeneous projective equation for E_n : Y^2 Z = X^3 - n^2 X Z^2. -/
def OnCurve (n X Y Z : Int) : Prop :=
  Y * Y * Z = X * X * X - n * n * X * Z * Z

/-- Explicit cleared-denominator bijection (a, b, c, d) -> (X : Y : Z) on E_n. -/
def triX (c d : Int) : Int := 2 * d * (c * c)
def triY (a b c : Int) : Int := c * (a * a - b * b)
def triZ (d : Int) : Int := 8 * (d * d * d)

/-- Explicit homogeneous Weierstrass point-doubling formulas on E_n. -/
def dblS (n X Z : Int) : Int := X * X + n * n * (Z * Z)
def dblT (n X Z : Int) : Int :=
  (X * X) * (X * X) - 6 * (n * n) * (X * X) * (Z * Z) + (n * n * (Z * Z)) * (n * n * (Z * Z))
def dblX (n X Y Z : Int) : Int := 2 * Y * Z * (dblS n X Z * dblS n X Z)
def dblY (n X Z : Int) : Int := dblS n X Z * dblT n X Z
def dblZ (Y Z : Int) : Int := 8 * (Y * Z) * (Y * Z) * (Y * Z)

/-- Universal Algebraic Bijection Theorem: any congruent right triangle maps onto E_n. -/
theorem pythagorean_to_elliptic_curve (n a b c d : Int)
    (hpyth : a * a + b * b = c * c) (harea : a * b = 2 * n * (d * d)) :
    OnCurve n (triX c d) (triY a b c) (triZ d) := by
  unfold OnCurve triX triY triZ
  have hC4 : (c * c) * (c * c) - 16 * (n * n) * ((d * d) * (d * d)) =
      (a * a - b * b) * (a * a - b * b) := by
    have h4ab : 16 * (n * n) * ((d * d) * (d * d)) = 4 * (a * a) * (b * b) := by
      have hsq : (a * b) * (a * b) = (2 * n * (d * d)) * (2 * n * (d * d)) := by rw [harea]
      grind
    rw [← hpyth, h4ab]
    grind
  grind

/-- Universal non-2-torsion guarantee: any positive rational right triangle yields Y ≠ 0, Z ≠ 0. -/
theorem pythagorean_point_non2torsion (a b c d : Nat)
    (ha : a > 0) (_hb : b > 0) (hc : c > 0) (hd : d > 0)
    (hpyth : a * a + b * b = c * c) :
    triY (a : Int) (b : Int) (c : Int) ≠ 0 ∧ triZ (d : Int) ≠ 0 := by
  unfold triY triZ
  constructor
  · intro h0
    rcases Int.mul_eq_zero.mp h0 with hc0 | hdiff
    · omega
    · have hab2 : (a : Int) * a = (b : Int) * b := by omega
      have hnat : a * a = b * b := Int.ofNat.inj hab2
      have h2a : c * c = 2 * (a * a) := by omega
      exact no_pos_sq_eq_two_sq a c ha h2a
  · intro h0
    have hd_pos : (d : Int) > 0 := by omega
    have hd2 : (d : Int) * d > 0 := Int.mul_pos hd_pos hd_pos
    have hd3 : (d : Int) * d * d > 0 := Int.mul_pos hd2 hd_pos
    omega

/-- Universal Projective Point-Doubling Closure Theorem on E_n. -/
theorem elliptic_doubling_on_curve (n X Y Z : Int) (hon : OnCurve n X Y Z) :
    OnCurve n (dblX n X Y Z) (dblY n X Z) (dblZ Y Z) := by
  unfold OnCurve at hon ⊢
  unfold dblX dblY dblZ dblS dblT
  have hY4Z4 : (Y * Z) * (Y * Z) * ((Y * Z) * (Y * Z)) =
      (X * X * X - n * n * X * Z * Z) * (X * X * X - n * n * X * Z * Z) * (Z * Z) := by
    have h1 : (Y * Y * Z) * (Y * Y * Z) = (X * X * X - n * n * X * Z * Z) * (X * X * X - n * n * X * Z * Z) := by
      rw [hon]
    grind
  grind

/-- Universal non-order-4 theorem: for any n ≠ 0, Y ≠ 0, Z ≠ 0, 2P has Y_2 ≠ 0 and Z_2 ≠ 0. -/
theorem elliptic_doubling_non2torsion (n X Y Z : Int)
    (hn : n ≠ 0) (hY : Y ≠ 0) (hZ : Z ≠ 0) :
    dblY n X Z ≠ 0 ∧ dblZ Y Z ≠ 0 := by
  unfold dblY dblZ dblS dblT
  have hnZ_ne : n * Z ≠ 0 := Int.mul_ne_zero hn hZ
  have hn2Z2_pos : n * n * (Z * Z) > 0 := by
    have hsq : (n * Z) * (n * Z) > 0 := by
      rcases Int.lt_or_gt_of_ne hnZ_ne with hlt | hgt
      · exact Int.mul_pos_of_neg_of_neg hlt hlt
      · exact Int.mul_pos hgt hgt
    have heq : n * n * (Z * Z) = (n * Z) * (n * Z) := by grind
    omega
  have hX2_nonneg : X * X ≥ 0 := by
    rcases Int.lt_trichotomy X 0 with hlt | heq | hgt
    · have := Int.mul_pos_of_neg_of_neg hlt hlt; omega
    · subst heq; omega
    · have := Int.mul_pos hgt hgt; omega
  constructor
  · intro h0
    rcases Int.mul_eq_zero.mp h0 with hS0 | hT0
    · omega
    · -- T = 0 <=> (X^2 - 3 n^2 Z^2)^2 = 2 * (2 n^2 Z^2)^2, impossible!
      have hsq2 : (X * X - 3 * (n * n * (Z * Z))) * (X * X - 3 * (n * n * (Z * Z))) =
          2 * ((2 * (n * n * (Z * Z))) * (2 * (n * n * (Z * Z)))) := by
        grind
      have hb_ne : 2 * (n * n * (Z * Z)) ≠ 0 := by omega
      exact int_no_nonzero_sq_eq_two_sq _ _ hb_ne hsq2
  · intro h0
    have hYZ : Y * Z ≠ 0 := Int.mul_ne_zero hY hZ
    have h1 : (Y * Z) * (Y * Z) ≠ 0 := Int.mul_ne_zero hYZ hYZ
    have h2 : (Y * Z) * (Y * Z) * (Y * Z) ≠ 0 := Int.mul_ne_zero h1 hYZ
    have h8 : (8 : Int) ≠ 0 := by omega
    have h3 : 8 * ((Y * Z) * (Y * Z) * (Y * Z)) ≠ 0 := Int.mul_ne_zero h8 h2
    have hrew : 8 * (Y * Z) * (Y * Z) * (Y * Z) = 8 * ((Y * Z) * (Y * Z) * (Y * Z)) := by grind
    rw [hrew] at h0
    exact h3 h0

/-- Universal non-order-3 theorem: the 3-division polynomial of E_n has no rational root for n ≠ 0. -/
theorem elliptic_no_rational_order3_point (n X Z : Int) (hn : n ≠ 0) (hZ : Z ≠ 0) :
    3 * ((X * X) * (X * X)) - 6 * (n * n) * (X * X) * (Z * Z) -
      (n * n * (Z * Z)) * (n * n * (Z * Z)) ≠ 0 := by
  intro h0
  have hnZ_ne : n * Z ≠ 0 := Int.mul_ne_zero hn hZ
  have hn2Z2_ne : n * n * (Z * Z) ≠ 0 := by
    have heq : n * n * (Z * Z) = (n * Z) * (n * Z) := by grind
    rw [heq]; exact Int.mul_ne_zero hnZ_ne hnZ_ne
  have hsq3 : (3 * (X * X) - 3 * (n * n * (Z * Z))) * (3 * (X * X) - 3 * (n * n * (Z * Z))) =
      3 * ((2 * (n * n * (Z * Z))) * (2 * (n * n * (Z * Z)))) := by
    grind
  have hb_ne : 2 * (n * n * (Z * Z)) ≠ 0 := by omega
  exact int_no_nonzero_sq_eq_three_sq _ _ hb_ne hsq3

/-- Exact affine 2-torsion classification: E_n[2] = {(0,0), (n,0), (-n,0)} (plus O). -/
theorem elliptic_two_torsion_classification (n x : Int) :
    OnCurve n x 0 1 ↔ x = 0 ∨ x = n ∨ x = -n := by
  unfold OnCurve
  constructor
  · intro h
    have hfac : x * ((x - n) * (x + n)) = 0 := by grind
    rcases Int.mul_eq_zero.mp hfac with hx0 | h2
    · exact Or.inl hx0
    · rcases Int.mul_eq_zero.mp h2 with hsub | hadd
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (by omega))
  · rintro (rfl | rfl | rfl) <;> grind

/-- Curve negation symmetry: (X : Y : Z) ∈ E_n implies (X : -Y : Z) ∈ E_n. -/
theorem elliptic_negation_on_curve (n X Y Z : Int) (h : OnCurve n X Y Z) :
    OnCurve n X (-Y) Z := by
  unfold OnCurve at h ⊢; grind

/-- Projective scaling invariance: (X : Y : Z) ∈ E_n implies (kX : kY : kZ) ∈ E_n. -/
theorem elliptic_scaling_invariance (n k X Y Z : Int) (h : OnCurve n X Y Z) :
    OnCurve n (k * X) (k * Y) (k * Z) := by
  unfold OnCurve at h ⊢
  have h1 : (k * k * k) * (Y * Y * Z) = (k * k * k) * (X * X * X - n * n * X * Z * Z) := by
    rw [h]
  grind

/-- Reverse algebraic map from any non-2-torsion point on E_n to a Pythagorean identity. -/
theorem elliptic_point_to_pythagorean (n x y : Int) (hon : OnCurve n x y 1) :
    (x * x - n * n) * (x * x - n * n) + (2 * n * x) * (2 * n * x) =
      (x * x + n * n) * (x * x + n * n) ∧
    (x * x - n * n) * (2 * n * x) = 2 * n * (y * y) := by
  unfold OnCurve at hon
  constructor <;> grind

/-- Bundled witness lifter: any verified (a, b, c, d) certifies IsCongruent n, P ∈ E_n, and 2P ∈ E_n. -/
theorem certify_congruent_and_doubling (n a b c d : Nat)
    (hn : n > 0) (ha : a > 0) (hb : b > 0) (hc : c > 0) (hd : d > 0)
    (hpyth : a * a + b * b = c * c) (harea : a * b = 2 * n * (d * d)) :
    IsCongruent n ∧
    ∃ X Y Z : Int,
      OnCurve n X Y Z ∧ Y ≠ 0 ∧ Z ≠ 0 ∧
      OnCurve n (dblX n X Y Z) (dblY n X Z) (dblZ Y Z) ∧
      dblY n X Z ≠ 0 ∧ dblZ Y Z ≠ 0 := by
  have hpythI : (a : Int) * a + (b : Int) * b = (c : Int) * c := congrArg Int.ofNat hpyth
  have hareaI : (a : Int) * b = 2 * (n : Int) * ((d : Int) * d) := congrArg Int.ofNat harea
  have honP := pythagorean_to_elliptic_curve n a b c d hpythI hareaI
  have hnt := pythagorean_point_non2torsion a b c d ha hb hc hd hpyth
  have hdbl := elliptic_doubling_non2torsion n (triX c d) (triY a b c) (triZ d)
    (by omega) hnt.1 hnt.2
  exact ⟨⟨a, b, c, d, ha, hb, hc, hd, hpyth, harea⟩,
    triX c d, triY a b c, triZ d,
    honP, hnt.1, hnt.2,
    elliptic_doubling_on_curve n _ _ _ honP,
    hdbl.1, hdbl.2⟩

/-! ============================================================================
    SECTION 4: 25 DISTINCT SQUARE-FREE CONGRUENT NUMBERS + ZAGIER'S n = 157
    ============================================================================ -/

/-- Exact certified witness for congruent number n = 5 (plus P, 2P on E_5). -/
theorem congruent_5 :
    IsCongruent 5 ∧ ∃ X Y Z : Int, OnCurve 5 X Y Z ∧ Y ≠ 0 ∧ Z ≠ 0 ∧
      OnCurve 5 (dblX 5 X Y Z) (dblY 5 X Z) (dblZ Y Z) ∧ dblY 5 X Z ≠ 0 ∧ dblZ Y Z ≠ 0 :=
  certify_congruent_and_doubling 5 40 9 41 6 (by omega) (by omega) (by omega) (by omega) (by omega) rfl rfl

/-- Exact certified witness for congruent number n = 6 (plus P, 2P on E_6). -/
theorem congruent_6 :
    IsCongruent 6 ∧ ∃ X Y Z : Int, OnCurve 6 X Y Z ∧ Y ≠ 0 ∧ Z ≠ 0 ∧
      OnCurve 6 (dblX 6 X Y Z) (dblY 6 X Z) (dblZ Y Z) ∧ dblY 6 X Z ≠ 0 ∧ dblZ Y Z ≠ 0 :=
  certify_congruent_and_doubling 6 4 3 5 1 (by omega) (by omega) (by omega) (by omega) (by omega) rfl rfl

/-- Exact certified witness for congruent number n = 7 (plus P, 2P on E_7). -/
theorem congruent_7 :
    IsCongruent 7 ∧ ∃ X Y Z : Int, OnCurve 7 X Y Z ∧ Y ≠ 0 ∧ Z ≠ 0 ∧
      OnCurve 7 (dblX 7 X Y Z) (dblY 7 X Z) (dblZ Y Z) ∧ dblY 7 X Z ≠ 0 ∧ dblZ Y Z ≠ 0 :=
  certify_congruent_and_doubling 7 288 175 337 60 (by omega) (by omega) (by omega) (by omega) (by omega) rfl rfl

/-- Exact certified witness for congruent number n = 13 (plus P, 2P on E_13). -/
theorem congruent_13 :
    IsCongruent 13 ∧ ∃ X Y Z : Int, OnCurve 13 X Y Z ∧ Y ≠ 0 ∧ Z ≠ 0 ∧
      OnCurve 13 (dblX 13 X Y Z) (dblY 13 X Z) (dblZ Y Z) ∧ dblY 13 X Z ≠ 0 ∧ dblZ Y Z ≠ 0 :=
  certify_congruent_and_doubling 13 104329 23400 106921 9690 (by omega) (by omega) (by omega) (by omega) (by omega) rfl rfl

/-- Exact certified witness for congruent number n = 14 (plus P, 2P on E_14). -/
theorem congruent_14 :
    IsCongruent 14 ∧ ∃ X Y Z : Int, OnCurve 14 X Y Z ∧ Y ≠ 0 ∧ Z ≠ 0 ∧
      OnCurve 14 (dblX 14 X Y Z) (dblY 14 X Z) (dblZ Y Z) ∧ dblY 14 X Z ≠ 0 ∧ dblZ Y Z ≠ 0 :=
  certify_congruent_and_doubling 14 63 16 65 6 (by omega) (by omega) (by omega) (by omega) (by omega) rfl rfl

/-- Exact certified witness for congruent number n = 15 (plus P, 2P on E_15). -/
theorem congruent_15 :
    IsCongruent 15 ∧ ∃ X Y Z : Int, OnCurve 15 X Y Z ∧ Y ≠ 0 ∧ Z ≠ 0 ∧
      OnCurve 15 (dblX 15 X Y Z) (dblY 15 X Z) (dblZ Y Z) ∧ dblY 15 X Z ≠ 0 ∧ dblZ Y Z ≠ 0 :=
  certify_congruent_and_doubling 15 15 8 17 2 (by omega) (by omega) (by omega) (by omega) (by omega) rfl rfl

/-- Exact certified witness for congruent number n = 21 (plus P, 2P on E_21). -/
theorem congruent_21 :
    IsCongruent 21 ∧ ∃ X Y Z : Int, OnCurve 21 X Y Z ∧ Y ≠ 0 ∧ Z ≠ 0 ∧
      OnCurve 21 (dblX 21 X Y Z) (dblY 21 X Z) (dblZ Y Z) ∧ dblY 21 X Z ≠ 0 ∧ dblZ Y Z ≠ 0 :=
  certify_congruent_and_doubling 21 24 7 25 2 (by omega) (by omega) (by omega) (by omega) (by omega) rfl rfl

/-- Exact certified witness for congruent number n = 22 (plus P, 2P on E_22). -/
theorem congruent_22 :
    IsCongruent 22 ∧ ∃ X Y Z : Int, OnCurve 22 X Y Z ∧ Y ≠ 0 ∧ Z ≠ 0 ∧
      OnCurve 22 (dblX 22 X Y Z) (dblY 22 X Z) (dblZ Y Z) ∧ dblY 22 X Z ≠ 0 ∧ dblZ Y Z ≠ 0 :=
  certify_congruent_and_doubling 22 4900 99 4901 105 (by omega) (by omega) (by omega) (by omega) (by omega) rfl rfl

/-- Exact certified witness for congruent number n = 23 (plus P, 2P on E_23). -/
theorem congruent_23 :
    IsCongruent 23 ∧ ∃ X Y Z : Int, OnCurve 23 X Y Z ∧ Y ≠ 0 ∧ Z ≠ 0 ∧
      OnCurve 23 (dblX 23 X Y Z) (dblY 23 X Z) (dblZ Y Z) ∧ dblY 23 X Z ≠ 0 ∧ dblZ Y Z ≠ 0 :=
  certify_congruent_and_doubling 23 860959008 279340175 905141617 72306780 (by omega) (by omega) (by omega) (by omega) (by omega) rfl rfl

/-- Exact certified witness for congruent number n = 29 (plus P, 2P on E_29). -/
theorem congruent_29 :
    IsCongruent 29 ∧ ∃ X Y Z : Int, OnCurve 29 X Y Z ∧ Y ≠ 0 ∧ Z ≠ 0 ∧
      OnCurve 29 (dblX 29 X Y Z) (dblY 29 X Z) (dblZ Y Z) ∧ dblY 29 X Z ≠ 0 ∧ dblZ Y Z ≠ 0 :=
  certify_congruent_and_doubling 29 48029800 9801 48029801 90090 (by omega) (by omega) (by omega) (by omega) (by omega) rfl rfl

/-- Exact certified witness for congruent number n = 30 (plus P, 2P on E_30). -/
theorem congruent_30 :
    IsCongruent 30 ∧ ∃ X Y Z : Int, OnCurve 30 X Y Z ∧ Y ≠ 0 ∧ Z ≠ 0 ∧
      OnCurve 30 (dblX 30 X Y Z) (dblY 30 X Z) (dblZ Y Z) ∧ dblY 30 X Z ≠ 0 ∧ dblZ Y Z ≠ 0 :=
  certify_congruent_and_doubling 30 12 5 13 1 (by omega) (by omega) (by omega) (by omega) (by omega) rfl rfl

/-- Exact certified witness for congruent number n = 31 (plus P, 2P on E_31). -/
theorem congruent_31 :
    IsCongruent 31 ∧ ∃ X Y Z : Int, OnCurve 31 X Y Z ∧ Y ≠ 0 ∧ Z ≠ 0 ∧
      OnCurve 31 (dblX 31 X Y Z) (dblY 31 X Z) (dblZ Y Z) ∧ dblY 31 X Z ≠ 0 ∧ dblZ Y Z ≠ 0 :=
  certify_congruent_and_doubling 31 2553439 259200 2566561 103320 (by omega) (by omega) (by omega) (by omega) (by omega) rfl rfl

/-- Exact certified witness for congruent number n = 34 (plus P, 2P on E_34). -/
theorem congruent_34 :
    IsCongruent 34 ∧ ∃ X Y Z : Int, OnCurve 34 X Y Z ∧ Y ≠ 0 ∧ Z ≠ 0 ∧
      OnCurve 34 (dblX 34 X Y Z) (dblY 34 X Z) (dblZ Y Z) ∧ dblY 34 X Z ≠ 0 ∧ dblZ Y Z ≠ 0 :=
  certify_congruent_and_doubling 34 144 17 145 6 (by omega) (by omega) (by omega) (by omega) (by omega) rfl rfl

/-- Exact certified witness for congruent number n = 37 (plus P, 2P on E_37). -/
theorem congruent_37 :
    IsCongruent 37 ∧ ∃ X Y Z : Int, OnCurve 37 X Y Z ∧ Y ≠ 0 ∧ Z ≠ 0 ∧
      OnCurve 37 (dblX 37 X Y Z) (dblY 37 X Z) (dblZ Y Z) ∧ dblY 37 X Z ≠ 0 ∧ dblZ Y Z ≠ 0 :=
  certify_congruent_and_doubling 37 605164193929 2744519400 605170417321 4737551070 (by omega) (by omega) (by omega) (by omega) (by omega) rfl rfl

/-- Exact certified witness for congruent number n = 38 (plus P, 2P on E_38). -/
theorem congruent_38 :
    IsCongruent 38 ∧ ∃ X Y Z : Int, OnCurve 38 X Y Z ∧ Y ≠ 0 ∧ Z ≠ 0 ∧
      OnCurve 38 (dblX 38 X Y Z) (dblY 38 X Z) (dblZ Y Z) ∧ dblY 38 X Z ≠ 0 ∧ dblZ Y Z ≠ 0 :=
  certify_congruent_and_doubling 38 1478979 722500 1646021 118575 (by omega) (by omega) (by omega) (by omega) (by omega) rfl rfl

/-- Exact certified witness for congruent number n = 39 (plus P, 2P on E_39). -/
theorem congruent_39 :
    IsCongruent 39 ∧ ∃ X Y Z : Int, OnCurve 39 X Y Z ∧ Y ≠ 0 ∧ Z ≠ 0 ∧
      OnCurve 39 (dblX 39 X Y Z) (dblY 39 X Z) (dblZ Y Z) ∧ dblY 39 X Z ≠ 0 ∧ dblZ Y Z ≠ 0 :=
  certify_congruent_and_doubling 39 312 25 313 10 (by omega) (by omega) (by omega) (by omega) (by omega) rfl rfl

/-- Exact certified witness for congruent number n = 41 (plus P, 2P on E_41). -/
theorem congruent_41 :
    IsCongruent 41 ∧ ∃ X Y Z : Int, OnCurve 41 X Y Z ∧ Y ≠ 0 ∧ Z ≠ 0 ∧
      OnCurve 41 (dblX 41 X Y Z) (dblY 41 X Z) (dblZ Y Z) ∧ dblY 41 X Z ≠ 0 ∧ dblZ Y Z ≠ 0 :=
  certify_congruent_and_doubling 41 800 369 881 60 (by omega) (by omega) (by omega) (by omega) (by omega) rfl rfl

/-- Exact certified witness for congruent number n = 46 (plus P, 2P on E_46). -/
theorem congruent_46 :
    IsCongruent 46 ∧ ∃ X Y Z : Int, OnCurve 46 X Y Z ∧ Y ≠ 0 ∧ Z ≠ 0 ∧
      OnCurve 46 (dblX 46 X Y Z) (dblY 46 X Z) (dblZ Y Z) ∧ dblY 46 X Z ≠ 0 ∧ dblZ Y Z ≠ 0 :=
  certify_congruent_and_doubling 46 7056 2783 7585 462 (by omega) (by omega) (by omega) (by omega) (by omega) rfl rfl

/-- Exact certified witness for congruent number n = 47 (plus P, 2P on E_47). -/
theorem congruent_47 :
    IsCongruent 47 ∧ ∃ X Y Z : Int, OnCurve 47 X Y Z ∧ Y ≠ 0 ∧ Z ≠ 0 ∧
      OnCurve 47 (dblX 47 X Y Z) (dblY 47 X Z) (dblZ Y Z) ∧ dblY 47 X Z ≠ 0 ∧ dblZ Y Z ≠ 0 :=
  certify_congruent_and_doubling 47 206807355454175 66669098675328 217287944875297 12111037689240
    (by omega) (by omega) (by omega) (by omega) (by omega) rfl rfl

/-- Exact certified witness for congruent number n = 53 (plus P, 2P on E_53). -/
theorem congruent_53 :
    IsCongruent 53 ∧ ∃ X Y Z : Int, OnCurve 53 X Y Z ∧ Y ≠ 0 ∧ Z ≠ 0 ∧
      OnCurve 53 (dblX 53 X Y Z) (dblY 53 X Z) (dblZ Y Z) ∧ dblY 53 X Z ≠ 0 ∧ dblZ Y Z ≠ 0 :=
  certify_congruent_and_doubling 53 4339458828015711400 2167115162604425289 4850493897329785961 297855654284978790
    (by omega) (by omega) (by omega) (by omega) (by omega) rfl rfl

/-- Exact certified witness for congruent number n = 55 (plus P, 2P on E_55). -/
theorem congruent_55 :
    IsCongruent 55 ∧ ∃ X Y Z : Int, OnCurve 55 X Y Z ∧ Y ≠ 0 ∧ Z ≠ 0 ∧
      OnCurve 55 (dblX 55 X Y Z) (dblY 55 X Z) (dblZ Y Z) ∧ dblY 55 X Z ≠ 0 ∧ dblZ Y Z ≠ 0 :=
  certify_congruent_and_doubling 55 13689 11000 17561 1170 (by omega) (by omega) (by omega) (by omega) (by omega) rfl rfl

/-- Exact certified witness for congruent number n = 61 (plus P, 2P on E_61). -/
theorem congruent_61 :
    IsCongruent 61 ∧ ∃ X Y Z : Int, OnCurve 61 X Y Z ∧ Y ≠ 0 ∧ Z ≠ 0 ∧
      OnCurve 61 (dblX 61 X Y Z) (dblY 61 X Z) (dblZ Y Z) ∧ dblY 61 X Z ≠ 0 ∧ dblZ Y Z ≠ 0 :=
  certify_congruent_and_doubling 61 247079532796200 41319222568009 250510625883241 9147755349330
    (by omega) (by omega) (by omega) (by omega) (by omega) rfl rfl

/-- Exact certified witness for congruent number n = 65 (plus P, 2P on E_65). -/
theorem congruent_65 :
    IsCongruent 65 ∧ ∃ X Y Z : Int, OnCurve 65 X Y Z ∧ Y ≠ 0 ∧ Z ≠ 0 ∧
      OnCurve 65 (dblX 65 X Y Z) (dblY 65 X Z) (dblZ Y Z) ∧ dblY 65 X Z ≠ 0 ∧ dblZ Y Z ≠ 0 :=
  certify_congruent_and_doubling 65 72 65 97 6 (by omega) (by omega) (by omega) (by omega) (by omega) rfl rfl

/-- Exact certified witness for congruent number n = 70 (plus P, 2P on E_70). -/
theorem congruent_70 :
    IsCongruent 70 ∧ ∃ X Y Z : Int, OnCurve 70 X Y Z ∧ Y ≠ 0 ∧ Z ≠ 0 ∧
      OnCurve 70 (dblX 70 X Y Z) (dblY 70 X Z) (dblZ Y Z) ∧ dblY 70 X Z ≠ 0 ∧ dblZ Y Z ≠ 0 :=
  certify_congruent_and_doubling 70 45 28 53 3 (by omega) (by omega) (by omega) (by omega) (by omega) rfl rfl

/-- Exact certified witness for congruent number n = 78 (plus P, 2P on E_78). -/
theorem congruent_78 :
    IsCongruent 78 ∧ ∃ X Y Z : Int, OnCurve 78 X Y Z ∧ Y ≠ 0 ∧ Z ≠ 0 ∧
      OnCurve 78 (dblX 78 X Y Z) (dblY 78 X Z) (dblZ Y Z) ∧ dblY 78 X Z ≠ 0 ∧ dblZ Y Z ≠ 0 :=
  certify_congruent_and_doubling 78 675 52 677 15 (by omega) (by omega) (by omega) (by omega) (by omega) rfl rfl

/-- Don Zagier's famous 48-digit right triangle for n = 157 (cleared of denominators). -/
def zagierA : Nat := 169201022758527119195791148494627224037338539209
def zagierB : Nat := 147404045587456872091678693228041076315402559400
def zagierC : Nat := 224403517704336969924557513090674863160948472041
def zagierD : Nat := 8912332268928859588025535178967163570016480830

/-- Exact kernel-verified certification of Zagier's giant 48-digit witness for n = 157. -/
theorem congruent_157_zagier : IsCongruent 157 :=
  ⟨zagierA, zagierB, zagierC, zagierD,
    by decide, by decide, by decide, by decide, rfl, rfl⟩

/-- Certified non-2-torsion point P and doubled point 2P on E_157 via Zagier's witness. -/
theorem congruent_157_elliptic_and_doubling :
    ∃ X Y Z : Int, OnCurve 157 X Y Z ∧ Y ≠ 0 ∧ Z ≠ 0 ∧
      OnCurve 157 (dblX 157 X Y Z) (dblY 157 X Z) (dblZ Y Z) ∧
      dblY 157 X Z ≠ 0 ∧ dblZ Y Z ≠ 0 :=
  (certify_congruent_and_doubling 157 zagierA zagierB zagierC zagierD
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl).2

/-! ============================================================================
    SECTION 5: EXACT KERNEL-VERIFIED TUNNELL TERNARY QUADRATIC FORM COUNTS
    ============================================================================ -/

/-- Exact integer square root check in Nat without floats. -/
def isqrtAux : Nat → Nat → Nat → Nat
  | 0, _, r => r
  | fuel + 1, v, r =>
    if (r + 1) * (r + 1) ≤ v then isqrtAux fuel v (r + 1) else r

def isqrtNat (v : Nat) : Nat := isqrtAux (v + 1) v 0

/-- Exact count of integer triples (x, y, z) ∈ Z^3 with cx*x^2 + y^2 + cz*z^2 = target. -/
def tunnellLoopY (rem1 cz wx : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | fuel + 1, acc =>
    let y := fuel
    if y * y ≤ rem1 then
      let rem2 := rem1 - y * y
      let addv :=
        if rem2 % cz == 0 then
          let q := rem2 / cz
          let z := isqrtNat q
          if z * z == q then
            let wy := if y == 0 then 1 else 2
            let wz := if z == 0 then 1 else 2
            wx * wy * wz
          else 0
        else 0
      tunnellLoopY rem1 cz wx fuel (acc + addv)
    else
      tunnellLoopY rem1 cz wx fuel acc

def tunnellLoopX (target cx cz : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | fuel + 1, acc =>
    let x := fuel
    if cx * x * x ≤ target then
      let rem1 := target - cx * x * x
      let wx := if x == 0 then 1 else 2
      let sub := tunnellLoopY rem1 cz wx (isqrtNat rem1 + 1) 0
      tunnellLoopX target cx cz fuel (acc + sub)
    else
      tunnellLoopX target cx cz fuel acc

def tunnellCount (target cx cz : Nat) : Nat :=
  tunnellLoopX target cx cz (isqrtNat (target / cx) + 1) 0

def tunnellOddA (n : Nat) : Nat := tunnellCount n 2 32
def tunnellOddB (n : Nat) : Nat := tunnellCount n 2 8
def tunnellEvenC (n : Nat) : Nat := tunnellCount (n / 2) 4 32
def tunnellEvenD (n : Nat) : Nat := tunnellCount (n / 2) 4 8

def tunnellZero (n : Nat) : Bool :=
  if n % 2 == 1 then
    2 * tunnellOddA n == tunnellOddB n
  else
    2 * tunnellEvenC n == tunnellEvenD n

-- Representative non-congruent exact Tunnell counts (n = 1, 2, 3, 10, 11, 17, 19)
theorem tunnell_n1 : tunnellOddA 1 = 2 ∧ tunnellOddB 1 = 2 ∧ tunnellZero 1 = false := ⟨rfl, rfl, rfl⟩
theorem tunnell_n2 : tunnellEvenC 2 = 2 ∧ tunnellEvenD 2 = 2 ∧ tunnellZero 2 = false := ⟨rfl, rfl, rfl⟩
theorem tunnell_n3 : tunnellOddA 3 = 4 ∧ tunnellOddB 3 = 4 ∧ tunnellZero 3 = false := ⟨rfl, rfl, rfl⟩
theorem tunnell_n10 : tunnellEvenC 10 = 4 ∧ tunnellEvenD 10 = 4 ∧ tunnellZero 10 = false := ⟨rfl, rfl, rfl⟩
theorem tunnell_n11 : tunnellOddA 11 = 4 ∧ tunnellOddB 11 = 12 ∧ tunnellZero 11 = false := ⟨rfl, rfl, rfl⟩
theorem tunnell_n17 : tunnellOddA 17 = 4 ∧ tunnellOddB 17 = 16 ∧ tunnellZero 17 = false := ⟨rfl, rfl, rfl⟩
theorem tunnell_n19 : tunnellOddA 19 = 4 ∧ tunnellOddB 19 = 12 ∧ tunnellZero 19 = false := ⟨rfl, rfl, rfl⟩

-- Representative congruent exact Tunnell-zero counts (including non-zero 2:1 cancellation at 34, 41, 65)
theorem tunnell_n5 : tunnellOddA 5 = 0 ∧ tunnellOddB 5 = 0 ∧ tunnellZero 5 = true := ⟨rfl, rfl, rfl⟩
theorem tunnell_n6 : tunnellEvenC 6 = 0 ∧ tunnellEvenD 6 = 0 ∧ tunnellZero 6 = true := ⟨rfl, rfl, rfl⟩
theorem tunnell_n7 : tunnellOddA 7 = 0 ∧ tunnellOddB 7 = 0 ∧ tunnellZero 7 = true := ⟨rfl, rfl, rfl⟩
theorem tunnell_n13 : tunnellOddA 13 = 0 ∧ tunnellOddB 13 = 0 ∧ tunnellZero 13 = true := ⟨rfl, rfl, rfl⟩
theorem tunnell_n14 : tunnellEvenC 14 = 0 ∧ tunnellEvenD 14 = 0 ∧ tunnellZero 14 = true := ⟨rfl, rfl, rfl⟩
theorem tunnell_n15 : tunnellOddA 15 = 0 ∧ tunnellOddB 15 = 0 ∧ tunnellZero 15 = true := ⟨rfl, rfl, rfl⟩
theorem tunnell_n34 : tunnellEvenC 34 = 4 ∧ tunnellEvenD 34 = 8 ∧ tunnellZero 34 = true := ⟨rfl, rfl, rfl⟩
theorem tunnell_n41 : tunnellOddA 41 = 16 ∧ tunnellOddB 41 = 32 ∧ tunnellZero 41 = true := ⟨rfl, rfl, rfl⟩
theorem tunnell_n65 : tunnellOddA 65 = 16 ∧ tunnellOddB 65 = 32 ∧ tunnellZero 65 = true := ⟨rfl, rfl, rfl⟩
theorem tunnell_n157 : tunnellOddA 157 = 0 ∧ tunnellOddB 157 = 0 ∧ tunnellZero 157 = true := ⟨rfl, rfl, rfl⟩

/-! ============================================================================
    SECTION 6: BROKEN-MODEL NEGATIVE CONTROLS (15 neg_ctrl_* THEOREMS)
    ============================================================================ -/

/-- NC01: Perturbing hypotenuse C -> C+1 on n=6 breaks Pythagoras and E_6. -/
theorem neg_ctrl_broken_pythagoras_fails_curve :
    (4 : Nat) * 4 + 3 * 3 ≠ 6 * 6 ∧ ¬ OnCurve 6 (triX 6 1) (triY 4 3 6) (triZ 1) := by
  unfold OnCurve triX triY triZ
  constructor <;> omega

/-- NC02: Feeding valid n=6 triangle (4,3,5,1) into E_7 fails area and E_7. -/
theorem neg_ctrl_wrong_area_fails_curve :
    (4 : Nat) * 3 ≠ 2 * 7 * (1 * 1) ∧ ¬ OnCurve 7 (triX 5 1) (triY 4 3 5) (triZ 1) := by
  unfold OnCurve triX triY triZ
  constructor <;> omega

/-- NC03: Perturbing Zagier's 48-digit hypotenuse C -> C + 1 breaks A^2 + B^2 = C^2. -/
theorem neg_ctrl_zagier_157_c_tamper :
    zagierA * zagierA + zagierB * zagierB ≠ (zagierC + 1) * (zagierC + 1) := by
  decide

/-- NC04: Perturbing Zagier's 46-digit denominator d -> d + 1 breaks A*B = 2*157*d^2. -/
theorem neg_ctrl_zagier_157_d_tamper :
    zagierA * zagierB ≠ 2 * 157 * ((zagierD + 1) * (zagierD + 1)) := by
  decide

/-- NC05: 2-torsion origin (0, 0, 1) lies on E_n but doubles to Z_2 = 0 (infinity O). -/
theorem neg_ctrl_2torsion_origin_degenerate (n : Int) :
    OnCurve n 0 0 1 ∧ dblZ 0 1 = 0 := by
  unfold OnCurve dblZ; constructor <;> omega

/-- NC06: 2-torsion point (n, 0, 1) lies on E_n but doubles to Z_2 = 0 (infinity O). -/
theorem neg_ctrl_2torsion_pos_n_degenerate (n : Int) :
    OnCurve n n 0 1 ∧ dblZ 0 1 = 0 := by
  unfold OnCurve dblZ; constructor <;> grind

/-- NC07: 2-torsion point (-n, 0, 1) lies on E_n but doubles to Z_2 = 0 (infinity O). -/
theorem neg_ctrl_2torsion_neg_n_degenerate (n : Int) :
    OnCurve n (-n) 0 1 ∧ dblZ 0 1 = 0 := by
  unfold OnCurve dblZ; constructor <;> grind

/-- NC08: Off-curve point (10, 10, 1) fails E_5 AND its doubling formula output fails E_5. -/
theorem neg_ctrl_off_curve_point_n5 :
    ¬ OnCurve 5 10 10 1 ∧ ¬ OnCurve 5 (dblX 5 10 10 1) (dblY 5 10 1) (dblZ 10 1) := by
  unfold OnCurve dblX dblY dblZ dblS dblT
  constructor <;> omega

/-- NC09: Tampering Y_2 -> Y_2 + 1 on doubled E_5 point breaks E_5. -/
theorem neg_ctrl_tampered_doubling_y2_n5 :
    ¬ OnCurve 5
      (dblX 5 (triX 41 6) (triY 40 9 41) (triZ 6))
      (dblY 5 (triX 41 6) (triZ 6) + 1)
      (dblZ (triY 40 9 41) (triZ 6)) := by
  unfold OnCurve dblX dblY dblZ dblS dblT triX triY triZ
  omega

/-- NC10: Degenerate point (1, 1, 0) with Z = 0 fails E_n for every n. -/
theorem neg_ctrl_degenerate_z0_fails_curve (n : Int) :
    ¬ OnCurve n 1 1 0 := by
  unfold OnCurve; omega

/-- NC11: Logical boundary control — tunnellZero alone does NOT unconditionally prove
    an arbitrary predicate (BSD converse remains OPEN, not assumed as an axiom). -/
theorem neg_ctrl_tunnell_zero_not_unconditional_bsd :
    ∃ P : Nat → Prop, ¬ (∀ n : Nat, tunnellZero n = true → P n) := by
  refine ⟨fun n => n ≠ 5, ?_⟩
  intro h
  exact h 5 tunnell_n5.2.2 rfl

/-- NC12: 2-torsion points yield y = 0, collapsing the reverse triangle area 2*n*y^2 to 0. -/
theorem neg_ctrl_2torsion_collapses_reverse_triangle (n x : Int) (h : OnCurve n x 0 1) :
    (x * x - n * n) * (2 * n * x) = 0 := by
  have hrev := (elliptic_point_to_pythagorean n x 0 h).2
  omega

/-- NC13: No positive rational isosceles right triangle exists (a = b violates a^2 + b^2 = c^2). -/
theorem neg_ctrl_isosceles_right_triangle_impossible (a c : Nat) (ha : a > 0) :
    a * a + a * a ≠ c * c := by
  intro h
  have h2 : c * c = 2 * (a * a) := by omega
  exact no_pos_sq_eq_two_sq a c ha h2

/-- NC14: Cross-check n = 1 non-congruence agrees between Fermat descent and Tunnell count. -/
theorem neg_ctrl_area1_fermat_and_tunnell_agree :
    ¬ IsCongruent 1 ∧ tunnellZero 1 = false :=
  ⟨fermat_no_right_triangle_area_1, tunnell_n1.2.2⟩

/-- NC15: Cross-check n = 2 non-congruence agrees between Fermat descent and Tunnell count. -/
theorem neg_ctrl_area2_fermat_and_tunnell_agree :
    ¬ IsCongruent 2 ∧ tunnellZero 2 = false :=
  ⟨fermat_no_right_triangle_area_2, tunnell_n2.2.2⟩

end EllipticCongruentLaw
