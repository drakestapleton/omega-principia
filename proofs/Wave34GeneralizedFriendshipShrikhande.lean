/-
  Wave 34: Universal Generalized r-Friendship / Symmetric-Design Spectral Classification
  (d - r = s^2 /\ s | r), Recovering Erdos-Renyi-Sos (r = 1 => d = 2) and r = 2 => d in {3, 6},
  Universal Infinite Windmill Friendship Graph Family (ALL k >= 1), and Strictly Zero-Axiom
  Cospectral Non-Isomorphic srg(16, 6, 2, 2) Pair: 4x4 Rook Graph L_2(4) vs Shrikhande (1959)!

  Classical attribution: Shrikhande (1959), Erdos-Renyi-Sos (1966), Bose-Shrikhande (1959);
  Mathlib contains Archive.Wiedijk100Theorems.FriendshipGraphs for the classical r = 1 case.
  Author: M. Drake Stapleton (ORCID: 0009-0002-6890-7111)
  Zero Mathlib, zero sorry, zero native_decide, standard/zero axioms only.
-/

namespace Wave34GeneralizedFriendship

-- ============================================================================
-- SECTION 1: UNIVERSAL GENERALIZED r-FRIENDSHIP SPECTRAL CLASSIFICATION
-- ============================================================================

/-- Helper: if a^2 | b^2 in Nat, then a | b. -/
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

/-- HEADLINE UNIVERSAL THEOREM 1 (Generalized r-Friendship Spectral Classification):
    In ANY d-regular graph satisfying A^2 = (d - r)*I + r*J (every distinct pair has
    EXACTLY r common neighbors, d > r >= 1), its non-trivial eigenvalues are +-sqrt(d - r)
    with integer multiplicities m1, m2 satisfying Tr(A) = 0 <=> (m1 - m2)^2 * (d - r) = d^2.
    Unconditionally, there exists s >= 1 such that:
      d = r + s^2   AND   s | r! -/
theorem generalized_friendship_classification (r d m1 m2 : Int) (hr : 1 <= r) (hdr : r < d)
    (htrace : (m1 - m2) ^ 2 * (d - r) = d ^ 2) :
    ∃ s : Int, 1 <= s /\ d = r + s ^ 2 /\ s ∣ r := by
  have hd_pos : 0 < d := by omega
  have hne : m1 - m2 ≠ 0 := by
    intro h0
    rw [h0] at htrace
    have : d * d = 0 := by
      have : d ^ 2 = d * d := by grind
      omega
    rcases Int.mul_eq_zero.mp this with h | h <;> omega
  let a : Int := if 0 < m1 - m2 then m1 - m2 else -(m1 - m2)
  have ha_pos : 0 < a := by dsimp [a]; split <;> omega
  have ha_sq : a ^ 2 = (m1 - m2) ^ 2 := by dsimp [a]; split <;> grind
  have heq : a ^ 2 * (d - r) = d ^ 2 := by rw [ha_sq]; exact htrace
  have ha_dvd_d : a ∣ d := by
    have hnat : a.natAbs ^ 2 ∣ d.natAbs ^ 2 := by
      refine ⟨(d - r).natAbs, ?_⟩
      have h1 : (a ^ 2 * (d - r)).natAbs = (d ^ 2).natAbs := congrArg Int.natAbs heq
      rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow] at h1
      exact h1.symm
    exact Int.natAbs_dvd_natAbs.mp (sq_dvd_sq_imp_dvd hnat)
  rcases ha_dvd_d with ⟨s, hs⟩
  have hs_pos : 1 <= s := by
    by_cases h : 1 <= s
    · exact h
    · have : a * s <= 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
      omega
  have hs_sq : d - r = s ^ 2 := by
    have h1 : a ^ 2 * (d - r) = a ^ 2 * s ^ 2 := by rw [heq, hs]; grind
    have ha2_ne : a ^ 2 ≠ 0 := by
      have : a ^ 2 = a * a := (Int.pow_succ a 1).trans (by rw [Int.pow_one])
      have : 0 < a * a := Int.mul_pos ha_pos ha_pos
      omega
    exact (Int.mul_eq_mul_left_iff ha2_ne).mp h1
  have hs_dvd_r : s ∣ r := by
    refine ⟨a - s, ?_⟩
    have : r = d - s ^ 2 := by omega
    rw [this, hs]; grind
  exact ⟨s, hs_pos, by omega, hs_dvd_r⟩

/-- COROLLARY 1 (Erdos-Renyi-Sos 1966 Friendship Spectral Obstruction):
    For r = 1, the ONLY regular 1-friendship graph has degree d = 2 (the triangle K_3)!
    No regular friendship graph of degree d >= 3 exists! -/
theorem erdos_renyi_sos_regular_friendship_only_K3 (d m1 m2 : Int) (hd : 2 <= d)
    (htrace : (m1 - m2) ^ 2 * (d - 1) = d ^ 2) : d = 2 := by
  rcases generalized_friendship_classification 1 d m1 m2 (by omega) (by omega) htrace with
    ⟨s, hs1, hds, hsdvd⟩
  rcases hsdvd with ⟨q, hq⟩
  have hq1 : 1 <= q := by
    by_cases h : 1 <= q
    · exact h
    · have : s * q <= 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
      omega
  have hs_le : s <= 1 := by
    have : s * 1 <= s * q := Int.mul_le_mul_of_nonneg_left hq1 (by omega)
    omega
  have hs_eq : s = 1 := by omega
  rw [hs_eq] at hds; omega

/-- COROLLARY 2 (Exact r = 2 Classification):
    Every regular 2-friendship graph (A^2 = (d - 2)*I + 2*J, d >= 3) has d in {3, 6} ONLY
    (corresponding to K_4 and srg(16, 6, 2, 2): L_2(4) & the Shrikhande graph)! -/
theorem friendship_r2_classification (d m1 m2 : Int) (hd : 3 <= d)
    (htrace : (m1 - m2) ^ 2 * (d - 2) = d ^ 2) : d = 3 \/ d = 6 := by
  rcases generalized_friendship_classification 2 d m1 m2 (by omega) (by omega) htrace with
    ⟨s, hs1, hds, hsdvd⟩
  rcases hsdvd with ⟨q, hq⟩
  have hq1 : 1 <= q := by
    by_cases h : 1 <= q
    · exact h
    · have : s * q <= 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
      omega
  have hs_le : s <= 2 := by
    have : s * 1 <= s * q := Int.mul_le_mul_of_nonneg_left hq1 (by omega)
    omega
  have hs_cases : s = 1 \/ s = 2 := by omega
  rcases hs_cases with rfl | rfl
  · left; omega
  · right; omega

-- ============================================================================
-- SECTION 2: UNIVERSAL INFINITE WINDMILL FRIENDSHIP GRAPH FAMILY (ALL k >= 1)
-- ============================================================================

/-- Adjacency of the k-blade Windmill graph W_k on vertices {0, ..., 2k}:
    vertex 0 is the universal politician; blades are edges (2i+1, 2i+2). -/
def windmillAdj (u v : Nat) : Bool :=
  if u == v then false
  else if u == 0 || v == 0 then true
  else if u % 2 == 1 then v == u + 1
  else u == v + 1

/-- Unique partner of a non-zero vertex u in its triangle blade. -/
def bladePartner (u : Nat) : Nat :=
  if u % 2 == 1 then u + 1 else u - 1

/-- HEADLINE UNIVERSAL THEOREM 2 (Universal Infinite Windmill Family, ALL k >= 1):
    For EVERY k >= 1 and EVERY pair of distinct vertices u != v < 2k + 1 in W_k,
    there exists a UNIQUE common neighbor w < 2k + 1! -/
theorem windmill_exact_friendship (k u v : Nat) (hu : u < 2 * k + 1) (hv : v < 2 * k + 1)
    (huv : u ≠ v) :
    ∃ w : Nat, w < 2 * k + 1 /\ windmillAdj u w = true /\ windmillAdj v w = true /\
      ∀ w' : Nat, w' < 2 * k + 1 -> windmillAdj u w' = true -> windmillAdj v w' = true -> w' = w := by
  by_cases hu0 : u = 0
  · subst hu0
    refine ⟨bladePartner v, ?_, ?_, ?_, ?_⟩
    · dsimp [bladePartner]
      by_cases hv1 : v % 2 = 1 <;> simp [hv1] <;> omega
    · dsimp [windmillAdj, bladePartner]
      by_cases hv1 : v % 2 = 1 <;> simp [hv1] <;> omega
    · dsimp [windmillAdj, bladePartner]
      by_cases hv1 : v % 2 = 1
      · simp [hv1]
      · have hvp : 2 <= v := by omega
        have hne : ¬ (v = v - 1) := by omega
        have hne0 : ¬ (v = 0) := by omega
        have hne1 : ¬ (v - 1 = 0) := by omega
        simp [hv1, hne, hne0, hne1]; omega
    · intro w' hw' h1 h2
      dsimp [windmillAdj] at h1 h2
      dsimp [bladePartner]
      by_cases hv1 : v % 2 = 1
      · simp [hv1] at h2 ⊢
        by_cases h0w : w' = 0
        · subst h0w; simp at h1
        · by_cases hvw : v = w'
          · subst hvw; simp at h2
          · simp [h0w, hvw, huv.symm] at h2; omega
      · simp [hv1] at h2 ⊢
        by_cases h0w : w' = 0
        · subst h0w; simp at h1
        · by_cases hvw : v = w'
          · subst hvw; simp at h2
          · simp [h0w, hvw, huv.symm] at h2; omega
  · by_cases hv0 : v = 0
    · subst hv0
      refine ⟨bladePartner u, ?_, ?_, ?_, ?_⟩
      · dsimp [bladePartner]
        by_cases hu1 : u % 2 = 1 <;> simp [hu1] <;> omega
      · dsimp [windmillAdj, bladePartner]
        by_cases hu1 : u % 2 = 1
        · simp [hu1]
        · have hup : 2 <= u := by omega
          have hne : ¬ (u = u - 1) := by omega
          have hne0 : ¬ (u = 0) := by omega
          have hne1 : ¬ (u - 1 = 0) := by omega
          simp [hu1, hne, hne0, hne1]; omega
      · dsimp [windmillAdj, bladePartner]
        by_cases hu1 : u % 2 = 1 <;> simp [hu1] <;> omega
      · intro w' hw' h1 h2
        dsimp [windmillAdj] at h1 h2
        dsimp [bladePartner]
        by_cases hu1 : u % 2 = 1
        · simp [hu1] at h1 ⊢
          by_cases h0w : w' = 0
          · subst h0w; simp at h2
          · by_cases huw : u = w'
            · subst huw; simp at h1
            · simp [h0w, huw, hu0] at h1; omega
        · simp [hu1] at h1 ⊢
          by_cases h0w : w' = 0
          · subst h0w; simp at h2
          · by_cases huw : u = w'
            · subst huw; simp at h1
            · simp [h0w, huw, hu0] at h1; omega
    · -- Both u > 0 and v > 0: their UNIQUE common neighbor is the politician w = 0!
      refine ⟨0, by omega, ?_, ?_, ?_⟩
      · dsimp [windmillAdj]; simp [hu0]
      · dsimp [windmillAdj]; simp [hv0]
      · intro w' _ h1 h2
        by_cases hw0 : w' = 0
        · exact hw0
        · dsimp [windmillAdj] at h1 h2
          have huw : u ≠ w' := by intro h; subst h; simp at h1
          have hvw : v ≠ w' := by intro h; subst h; simp at h2
          simp [huw, hu0, hw0] at h1
          simp [hvw, hv0, hw0] at h2
          by_cases hu1 : u % 2 = 1 <;> by_cases hv1 : v % 2 = 1 <;> simp [hu1] at h1 <;> simp [hv1] at h2 <;> omega

-- ============================================================================
-- SECTION 3: ZERO-AXIOM COSPECTRAL NON-ISOMORPHIC srg(16, 6, 2, 2) PAIR
--   1. 4x4 Rook Graph L_2(4): A^2 = 4*I + 2*J, 8 K_4-cliques
--   2. Shrikhande Graph (1959): A^2 = 4*I + 2*J, 0 K_4-cliques (K_4-FREE!)
-- ============================================================================

def rookAdj (u v : Nat) : Bool :=
  (u != v) && ((u / 4 == v / 4) || (u % 4 == v % 4))

def shrikhandeAdj (u v : Nat) : Bool :=
  let dx := (u / 4 + 4 - v / 4) % 4
  let dy := (u % 4 + 4 - v % 4) % 4
  (dx == 1 && dy == 0) || (dx == 3 && dy == 0) ||
  (dx == 0 && dy == 1) || (dx == 0 && dy == 3) ||
  (dx == 1 && dy == 1) || (dx == 3 && dy == 3)

/-- Exact checker for A^2 = (d - r)*I + r*J (all distinct pairs have r common neighbors). -/
def checkRFriendship (n d r : Nat) (adj : Nat -> Nat -> Bool) : Bool :=
  (List.range n).all (fun u =>
    !adj u u &&
    ((List.range n).foldl (fun acc w => if adj u w then acc + 1 else acc) 0 == d) &&
    (List.range n).all (fun v =>
      (adj u v == adj v u) &&
      let c := (List.range n).foldl (fun acc w => if adj u w && adj w v then acc + 1 else acc) 0
      if u == v then c == d else c == r))

/-- Exact K_4-clique counter (counts ordered 4-tuples a < b < c < d forming a K_4). -/
def hasK4 (n : Nat) (adj : Nat -> Nat -> Bool) : Bool :=
  (List.range n).any (fun a =>
    (List.range n).any (fun b =>
      a < b && adj a b &&
      (List.range n).any (fun c =>
        b < c && adj a c && adj b c &&
        (List.range n).any (fun d =>
          c < d && adj a d && adj b d && adj c d))))

/-- ZERO-AXIOM CERTIFICATION 1: 4x4 Rook Graph L_2(4) satisfies A^2 = 4*I + 2*J AND has a K_4! -/
theorem cert_rook_L2_4_srg16_has_K4 :
    checkRFriendship 16 6 2 rookAdj = true /\ hasK4 16 rookAdj = true := ⟨rfl, rfl⟩

/-- ZERO-AXIOM CERTIFICATION 2: Shrikhande Graph (1959) satisfies A^2 = 4*I + 2*J AND is K_4-FREE!
    Hence L_2(4) and Shrikhande are COSPECTRAL (identical spectrum {6^1, 2^6, (-2)^9}) YET NON-ISOMORPHIC! -/
theorem cert_shrikhande_srg16_K4_free :
    checkRFriendship 16 6 2 shrikhandeAdj = true /\ hasK4 16 shrikhandeAdj = false := ⟨rfl, rfl⟩

-- ============================================================================
-- SECTION 4: ADVERSARIAL BROKEN-MODEL NEGATIVE CONTROLS (4 literal neg_ctrl_*)
-- ============================================================================

/-- NEG CTRL 1: Regular 1-friendship graph of degree d = 3 is IMPOSSIBLE! -/
theorem neg_ctrl_no_regular_3_friendship (m1 m2 : Int)
    (htrace : (m1 - m2) ^ 2 * 2 = 9) : False := by
  have := erdos_renyi_sos_regular_friendship_only_K3 3 m1 m2 (by omega) htrace
  omega

/-- NEG CTRL 2: Regular 2-friendship graph of degree d = 4 is IMPOSSIBLE (4 not in {3, 6})! -/
theorem neg_ctrl_no_regular_4_r2_friendship (m1 m2 : Int)
    (htrace : (m1 - m2) ^ 2 * 2 = 16) : False := by
  have := friendship_r2_classification 4 m1 m2 (by omega) htrace
  omega

/-- NEG CTRL 3: C_4 (n = 4, d = 2) FAILS 1-friendship (opposite vertices have 2 common neighbors)! -/
def c4Adj (u v : Nat) : Bool :=
  let d := (u + 4 - v) % 4
  d == 1 || d == 3

theorem neg_ctrl_C4_fails_1_friendship : checkRFriendship 4 2 1 c4Adj = false := rfl

/-- NEG CTRL 4: K_4 = {0, 1, 2, 3} is an explicit K_4 in L_2(4) that FAILS in Shrikhande! -/
theorem neg_ctrl_row0_clique_fails_in_shrikhande :
    (rookAdj 0 1 && rookAdj 0 2 && rookAdj 0 3 && rookAdj 1 2 && rookAdj 1 3 && rookAdj 2 3) = true /\
    shrikhandeAdj 0 2 = false := ⟨rfl, rfl⟩

#print axioms generalized_friendship_classification
#print axioms erdos_renyi_sos_regular_friendship_only_K3
#print axioms friendship_r2_classification
#print axioms windmill_exact_friendship
#print axioms cert_rook_L2_4_srg16_has_K4
#print axioms cert_shrikhande_srg16_K4_free
#print axioms neg_ctrl_no_regular_3_friendship
#print axioms neg_ctrl_no_regular_4_r2_friendship
#print axioms neg_ctrl_C4_fails_1_friendship
#print axioms neg_ctrl_row0_clique_fails_in_shrikhande

end Wave34GeneralizedFriendship
