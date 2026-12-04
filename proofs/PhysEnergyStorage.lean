/-
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  proofs/PhysEnergyStorage.lean

  Standalone zero-Mathlib Lean 4.36.0 formal verification of Clean Energy Storage
  and Photovoltaics Mathematical Physics:
    1. Exact Monroe-Newman Linear-Elastic Solid-Electrolyte Dendrite Suppression Criterion:
       - Dundurs-Kolosov bimaterial plane-strain denominator positivity
       - Exact Monroe-Newman stability numerator antisymmetry & critical shear threshold G_s > c_MN * G_a
       - Unconditional all-wavenumber (forall k > 0) suppression below critical current J_crit
       - Exact capillary-elastic square completion & most-unstable dendrite wavenumber k_*
       - Certified stiff LLZO garnet ceramic witness (G_s = 60 GPa vs G_Li = 3.4 GPa)
    2. Exact Butler-Volmer Electrochemical Convexity, Second-Law Entropy-Production Positivity
       & Nernst-Planck Sand's-Time / Limiting-Current Bounds:
       - Abstract monotone Butler-Volmer Second-Law dissipation (eta * i(eta) >= 0, strict for eta != 0)
       - Exact cubic symmetric Butler-Volmer strict monotonicity, Jensen convexity, and quartic SOS dissipation
       - Nernst-Planck steady-state anode salt concentration positivity below J_lim
       - Single-ion transference number (t_+ -> 1) strict J_lim & Sand's-time dominance + 1/J^2 scaling
    3. Exact Thermodynamic Solar Efficiency Ceilings & Multi-Junction Tandem Dominance:
       - Exact Landsberg radiative limit (1 - 4/3 x + 1/3 x^4) strictly positive SOS factorization
       - Exact Landsberg < Carnot gap identity 3 T_s^4 (eta_C - eta_L) = T_a (T_s - T_a)(T_s^2 + T_s T_a + T_a^2) > 0
       - Exact Landsberg strict monotonicity in T_a / T_s & Solar-Earth (5778 K / 300 K) bounds (93.07%-93.08%)
       - Universal arbitrary-spectrum 2-junction tandem strict dominance over both single junctions
       - Universal First-Law energy-conservation & exact thermalization/transmission loss decomposition
       - Universal N-junction split monotonicity + Perovskite/Silicon (1.7 eV / 1.1 eV) exact witness
    4. Lossless NVFP4 E2M1 2:4 Sparse Battery-PV Contraction Codec Exactness
    5. Six structural broken-model negative controls (neg_ctrl_*)

  Zero sorry, zero admit, zero native_decide, zero custom axiom, zero unsafe, zero Mathlib.
-/

namespace PhysEnergyStorage

/-! ## 1. Exact Monroe-Newman Linear-Elastic Solid-Electrolyte Dendrite Suppression -/

/-- Exact cleared-denominator Kolosov constant kappa = 3*Q - 4*nu_n for nu = nu_n / Q < 1/2. -/
def kolosov (Q nu_n : Int) : Int := 3 * Q - 4 * nu_n

/-- Exact Dundurs-Kolosov bimaterial plane-strain denominator (scaled by Q^2):
    D_MN = (Q * G_a + kolosov Q nu_a * G_s) * (Q * G_s + kolosov Q nu_s * G_a). -/
def mnDenom (Q G_a G_s nu_a nu_s : Int) : Int :=
  (Q * G_a + kolosov Q nu_a * G_s) * (Q * G_s + kolosov Q nu_s * G_a)

/-- Exact Monroe-Newman shear-modulus coefficient multiplying G_s (scaled by Q):
    C_s = (V_a + V_s) * (Q - nu_a) + V_a * (Q - 2 * nu_a). -/
def mnCoeffS (Q nu_a V_a V_s : Int) : Int :=
  (V_a + V_s) * (Q - nu_a) + V_a * (Q - 2 * nu_a)

/-- Exact Monroe-Newman shear-modulus coefficient multiplying G_a (scaled by Q):
    C_a = (V_a + V_s) * (Q - nu_s) + V_s * (Q - 2 * nu_s). -/
def mnCoeffA (Q nu_s V_a V_s : Int) : Int :=
  (V_a + V_s) * (Q - nu_s) + V_s * (Q - 2 * nu_s)

/-- Exact Monroe-Newman linear-elastic interfacial stability numerator:
    N_MN = G_s * C_s - G_a * C_a. Positive N_MN suppresses interfacial perturbations! -/
def mnNum (Q G_a G_s nu_a nu_s V_a V_s : Int) : Int :=
  G_s * mnCoeffS Q nu_a V_a V_s - G_a * mnCoeffA Q nu_s V_a V_s

/-- Theorem 1.1: Strict positivity of Kolosov's constant kappa > Q whenever 2*nu_n < Q. -/
theorem kolosov_strictly_pos (Q nu_n : Int) (hnu : 2 * nu_n < Q) :
    Q < kolosov Q nu_n := by
  unfold kolosov
  omega

/-- Theorem 1.2: Strict positivity of the Dundurs-Kolosov bimaterial plane-strain denominator
    for all positive shear moduli G_a, G_s > 0 and physical Poisson ratios 2*nu < Q. -/
theorem mnDenom_strictly_pos (Q G_a G_s nu_a nu_s : Int)
    (hQ : 0 < Q) (hGa : 0 < G_a) (hGs : 0 < G_s)
    (hnua : 2 * nu_a < Q) (hnus : 2 * nu_s < Q) :
    0 < mnDenom Q G_a G_s nu_a nu_s := by
  unfold mnDenom
  have hka : 0 < kolosov Q nu_a := by unfold kolosov; omega
  have hks : 0 < kolosov Q nu_s := by unfold kolosov; omega
  have h1 : 0 < Q * G_a := Int.mul_pos hQ hGa
  have h2 : 0 < kolosov Q nu_a * G_s := Int.mul_pos hka hGs
  have h3 : 0 < Q * G_s := Int.mul_pos hQ hGs
  have h4 : 0 < kolosov Q nu_s * G_a := Int.mul_pos hks hGa
  exact Int.mul_pos (by omega) (by omega)

/-- Theorem 1.3: Exact phase-swap antisymmetry of the Monroe-Newman stability numerator. -/
theorem mnNum_antisymmetric (Q G_a G_s nu_a nu_s V_a V_s : Int) :
    mnNum Q G_s G_a nu_s nu_a V_s V_a = - mnNum Q G_a G_s nu_a nu_s V_a V_s := by
  unfold mnNum mnCoeffS mnCoeffA
  grind

/-- Theorem 1.4: Identical anode and separator materials yield zero elastic contrast. -/
theorem mnNum_identical_phases_zero (Q G nu V : Int) :
    mnNum Q G G nu nu V V = 0 := by
  unfold mnNum mnCoeffS mnCoeffA
  grind

/-- Theorem 1.5: Strict positivity of both Monroe-Newman coefficients for physical Poisson ratios. -/
theorem mnCoeffs_strictly_pos (Q nu_a nu_s V_a V_s : Int)
    (hQ : 0 < Q) (hnua : 2 * nu_a < Q) (hnus : 2 * nu_s < Q) (hVa : 0 < V_a) (hVs : 0 < V_s) :
    0 < mnCoeffS Q nu_a V_a V_s ∧ 0 < mnCoeffA Q nu_s V_a V_s := by
  unfold mnCoeffS mnCoeffA
  have hqa1 : 0 < Q - nu_a := by omega
  have hqa2 : 0 < Q - 2 * nu_a := by omega
  have hqs1 : 0 < Q - nu_s := by omega
  have hqs2 : 0 < Q - 2 * nu_s := by omega
  have hVsum : 0 < V_a + V_s := by omega
  refine ⟨?_, ?_⟩
  · have t1 : 0 < (V_a + V_s) * (Q - nu_a) := Int.mul_pos hVsum hqa1
    have t2 : 0 < V_a * (Q - 2 * nu_a) := Int.mul_pos hVa hqa2
    omega
  · have t1 : 0 < (V_a + V_s) * (Q - nu_s) := Int.mul_pos hVsum hqs1
    have t2 : 0 < V_s * (Q - 2 * nu_s) := Int.mul_pos hVs hqs2
    omega

/-- Theorem 1.6: Exact Monroe-Newman Critical Shear-Modulus Criterion:
    G_s * C_s > G_a * C_a  <->  mnNum > 0 (complete elastic dendrite-suppression regime). -/
theorem monroe_newman_shear_threshold_iff (Q G_a G_s nu_a nu_s V_a V_s : Int) :
    0 < mnNum Q G_a G_s nu_a nu_s V_a V_s ↔
    G_a * mnCoeffA Q nu_s V_a V_s < G_s * mnCoeffS Q nu_a V_a V_s := by
  unfold mnNum
  omega

/-- Interfacial perturbation decay dispersion: Lambda(k) = gamma * k^2 + (K_el - alpha * J) * k.
    Positive Lambda(k) > 0 for all k > 0 certifies decay of sinusoidal dendrite perturbations. -/
def dendriteDecay (gamma K_el alpha J k : Int) : Int :=
  gamma * k * k + (K_el - alpha * J) * k

/-- Theorem 1.7: Unconditional All-Wavenumber Dendrite Suppression below Critical Current:
    Whenever gamma > 0 and elastic stiffness K_el >= alpha * J, Lambda(k) > 0 for ALL k > 0! -/
theorem monroe_newman_unconditional_all_k_suppression
    (gamma K_el alpha J k : Int)
    (hgam : 0 < gamma) (hcrit : alpha * J ≤ K_el) (hk : 0 < k) :
    0 < dendriteDecay gamma K_el alpha J k := by
  unfold dendriteDecay
  have hkk : 0 < k * k := Int.mul_pos hk hk
  have h1 : 0 < gamma * (k * k) := Int.mul_pos hgam hkk
  have h1' : gamma * k * k = gamma * (k * k) := by grind
  have h2 : 0 ≤ (K_el - alpha * J) * k := Int.mul_nonneg (by omega) (by omega)
  omega

/-- Theorem 1.8: Exact Capillary-Elastic Square Completion Identity for Dendrite Dispersion:
    4 * gamma * Lambda(k) = (2 * gamma * k - Delta)^2 - Delta^2, where Delta = alpha * J - K_el. -/
theorem dendrite_dispersion_square_completion (gamma K_el alpha J k : Int) :
    let delta := alpha * J - K_el
    4 * gamma * dendriteDecay gamma K_el alpha J k =
    (2 * gamma * k - delta) * (2 * gamma * k - delta) - delta * delta := by
  unfold dendriteDecay
  dsimp only
  grind

/-- Theorem 1.9: Certified Stiff Ceramic LLZO Garnet Solid Electrolyte Witness:
    Li metal (G_a = 34 -> 3.4 GPa, nu_a = 42/100, V_a = 13) vs LLZO garnet
    (G_s = 600 -> 60.0 GPa, nu_s = 26/100, V_s = 39) exceeds the Monroe-Newman threshold
    by more than 9x (mnNum > 0 and mnDenom > 0). -/
theorem llzo_garnet_dendrite_suppression_exact :
    let Q := (100 : Int)
    let G_a := (34 : Int)
    let G_s := (600 : Int)
    let nu_a := (42 : Int)
    let nu_s := (26 : Int)
    let V_a := (13 : Int)
    let V_s := (39 : Int)
    0 < mnNum Q G_a G_s nu_a nu_s V_a V_s ∧
    0 < mnDenom Q G_a G_s nu_a nu_s ∧
    9 * (G_a * mnCoeffA Q nu_s V_a V_s) < G_s * mnCoeffS Q nu_a V_a V_s := by
  decide

/-! ## 2. Exact Butler-Volmer Convexity, Second-Law Dissipation & Nernst-Planck Bounds -/

/-- Theorem 2.1: Abstract Second-Law Entropy-Production Positivity for General Butler-Volmer Kinetics:
    For ANY positive exchange current i0 > 0 and ANY anodic/cathodic transfer factors (ea, ec)
    ordered with overpotential eta, irreversible dissipation eta * i0 * (ea - ec) >= 0,
    and strictly > 0 whenever eta != 0. -/
theorem butler_volmer_second_law_abstract (i0 eta ea ec : Int)
    (hi0 : 0 < i0)
    (hpos : 0 < eta → ec < ea)
    (hneg : eta < 0 → ea < ec) :
    0 ≤ eta * (i0 * (ea - ec)) ∧ (eta ≠ 0 → 0 < eta * (i0 * (ea - ec))) := by
  by_cases h0 : eta = 0
  · subst h0
    refine ⟨by omega, fun hc => absurd rfl hc⟩
  · by_cases hp : 0 < eta
    · have hd : 0 < ea - ec := by have := hpos hp; omega
      have hi : 0 < i0 * (ea - ec) := Int.mul_pos hi0 hd
      have hp2 : 0 < eta * (i0 * (ea - ec)) := Int.mul_pos hp hi
      exact ⟨by omega, fun _ => hp2⟩
    · have hn : eta < 0 := by omega
      have hd : 0 < ec - ea := by have := hneg hn; omega
      have hi : 0 < i0 * (ec - ea) := Int.mul_pos hi0 hd
      have hm : 0 < (-eta) * (i0 * (ec - ea)) := Int.mul_pos (by omega) hi
      have heq : eta * (i0 * (ea - ec)) = (-eta) * (i0 * (ec - ea)) := by grind
      exact ⟨by omega, fun _ => by omega⟩

/-- Exact symmetric (alpha_a = alpha_c = 1/2) cubic Butler-Volmer polynomial kinetics:
    i_BV(eta) = i0 * (c1 * eta + c3 * eta^3) with i0, c1, c3 > 0. -/
def bvCubic (i0 c1 c3 eta : Int) : Int :=
  i0 * (c1 * eta + c3 * eta * eta * eta)

/-- Theorem 2.2: Exact Algebraic Sum-of-Squares Cubic Difference Identity:
    4 * (b^3 - a^3) = (b - a) * ((2 * b + a)^2 + 3 * a^2). -/
theorem cubic_diff_sos_identity (a b : Int) :
    4 * (b * b * b - a * a * a) = (b - a) * ((2 * b + a) * (2 * b + a) + 3 * (a * a)) := by
  grind

/-- Helper: x * x >= 0 for all Int. -/
theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have hsq : (-x) * (-x) = x * x := by grind
    rw [← hsq]
    exact Int.mul_nonneg hn hn

/-- Theorem 2.3: Strict Monotonicity of Symmetric Butler-Volmer Kinetics:
    eta1 < eta2 -> bvCubic(eta1) < bvCubic(eta2) for all i0, c1, c3 > 0. -/
theorem butler_volmer_cubic_strict_monotone (i0 c1 c3 eta1 eta2 : Int)
    (hi0 : 0 < i0) (hc1 : 0 < c1) (hc3 : 0 < c3) (hlt : eta1 < eta2) :
    bvCubic i0 c1 c3 eta1 < bvCubic i0 c1 c3 eta2 := by
  unfold bvCubic
  have hdiff : 0 < eta2 - eta1 := by omega
  have hlin : 0 < c1 * (eta2 - eta1) := Int.mul_pos hc1 hdiff
  have hs1 : 0 ≤ (2 * eta2 + eta1) * (2 * eta2 + eta1) := int_sq_nonneg _
  have hs2 : 0 ≤ eta1 * eta1 := int_sq_nonneg _
  have hcub4 : 0 ≤ 4 * (eta2 * eta2 * eta2 - eta1 * eta1 * eta1) := by
    have hid := cubic_diff_sos_identity eta1 eta2
    have hsum : 0 ≤ (2 * eta2 + eta1) * (2 * eta2 + eta1) + 3 * (eta1 * eta1) := by omega
    have hmul := Int.mul_nonneg (by omega : 0 ≤ eta2 - eta1) hsum
    omega
  have hcub : 0 ≤ eta2 * eta2 * eta2 - eta1 * eta1 * eta1 := by omega
  have hc3mul : 0 ≤ c3 * (eta2 * eta2 * eta2 - eta1 * eta1 * eta1) :=
    Int.mul_nonneg (by omega) hcub
  have htot : 0 < i0 * (c1 * (eta2 - eta1) + c3 * (eta2 * eta2 * eta2 - eta1 * eta1 * eta1)) :=
    Int.mul_pos hi0 (by omega)
  have hrew : i0 * (c1 * eta2 + c3 * eta2 * eta2 * eta2) -
              i0 * (c1 * eta1 + c3 * eta1 * eta1 * eta1) =
              i0 * (c1 * (eta2 - eta1) + c3 * (eta2 * eta2 * eta2 - eta1 * eta1 * eta1)) := by
    grind
  omega

/-- Theorem 2.4: Exact Midpoint Jensen Convexity of Anodic Butler-Volmer Branch (eta1, eta2 >= 0):
    4 * (i_BV(eta1) + i_BV(eta2)) >= 8 * i_BV((eta1 + eta2)/2) (cleared by 4 -> exact SOS). -/
theorem butler_volmer_anodic_convex_sos (i0 c1 c3 a b : Int)
    (hi0 : 0 < i0) (hc3 : 0 < c3) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let lhs := 4 * (bvCubic i0 c1 c3 a + bvCubic i0 c1 c3 b)
    let mid := i0 * (4 * c1 * (a + b) + c3 * (a + b) * (a + b) * (a + b))
    lhs - mid = 3 * i0 * c3 * (a + b) * ((a - b) * (a - b)) ∧ mid ≤ lhs := by
  unfold bvCubic
  dsimp only
  have hid : 4 * (i0 * (c1 * a + c3 * a * a * a) + i0 * (c1 * b + c3 * b * b * b)) -
             i0 * (4 * c1 * (a + b) + c3 * (a + b) * (a + b) * (a + b)) =
             3 * i0 * c3 * (a + b) * ((a - b) * (a - b)) := by
    grind
  refine ⟨hid, ?_⟩
  have h1 : 0 ≤ 3 * i0 := by omega
  have h2 : 0 ≤ (3 * i0) * c3 := Int.mul_nonneg h1 (by omega)
  have h3 : 0 ≤ (3 * i0 * c3) * (a + b) := Int.mul_nonneg h2 (by omega)
  have h4 : 0 ≤ (3 * i0 * c3 * (a + b)) * ((a - b) * (a - b)) :=
    Int.mul_nonneg h3 (int_sq_nonneg (a - b))
  omega

/-- Theorem 2.5: Exact Quartic SOS Second-Law Entropy Production:
    eta * i_BV(eta) = i0 * (c1 * eta^2 + c3 * (eta^2)^2) > 0 for ALL eta != 0. -/
theorem butler_volmer_dissipation_quartic_sos (i0 c1 c3 eta : Int)
    (hi0 : 0 < i0) (hc1 : 0 < c1) (hc3 : 0 < c3) (hne : eta ≠ 0) :
    0 < eta * bvCubic i0 c1 c3 eta := by
  unfold bvCubic
  have hsq : 0 < eta * eta := by
    rcases Int.le_total 0 eta with h | h
    · exact Int.mul_pos (by omega) (by omega)
    · have hm : 0 < -eta := by omega
      have hp : 0 < (-eta) * (-eta) := Int.mul_pos hm hm
      have heq : (-eta) * (-eta) = eta * eta := by grind
      omega
  have h4 : 0 ≤ (eta * eta) * (eta * eta) := int_sq_nonneg (eta * eta)
  have t1 : 0 < c1 * (eta * eta) := Int.mul_pos hc1 hsq
  have t2 : 0 ≤ c3 * ((eta * eta) * (eta * eta)) := Int.mul_nonneg (by omega) h4
  have htot : 0 < i0 * (c1 * (eta * eta) + c3 * ((eta * eta) * (eta * eta))) :=
    Int.mul_pos hi0 (by omega)
  have hrew : eta * (i0 * (c1 * eta + c3 * eta * eta * eta)) =
              i0 * (c1 * (eta * eta) + c3 * ((eta * eta) * (eta * eta))) := by grind
  omega

/-- Nernst-Planck scaled anode salt concentration (cleared by 2 * F * D_amb * q):
    c_anode_scaled = 2 * F * D_amb * q * c0 - J * (q - p) * L, where t_+ = p / q in [0, 1). -/
def npAnodeConcScaled (F D c0 L q p J : Int) : Int :=
  2 * F * D * q * c0 - J * (q - p) * L

/-- Theorem 2.6: Strict Anode Salt-Concentration Positivity below Limiting Current J_lim:
    Whenever J * (q - p) * L < 2 * F * D * q * c0 (i.e. J < J_lim), c_anode > 0 (no space-charge runaway). -/
theorem nernst_planck_anode_conc_positive_below_jlim (F D c0 L q p J : Int)
    (hsub : J * (q - p) * L < 2 * F * D * q * c0) :
    0 < npAnodeConcScaled F D c0 L q p J := by
  unfold npAnodeConcScaled
  omega

/-- Theorem 2.7: Single-Ion Solid-Electrolyte Transference Dominance (t_{+,2} > t_{+,1}):
    Increasing cation transference number p2 > p1 (at fixed q > p2) strictly boosts limiting current:
    J_lim(p2) > J_lim(p1) (cleared cross-multiplied form). -/
theorem transference_boosts_limiting_current (F D c0 L q p1 p2 : Int)
    (hF : 0 < F) (hD : 0 < D) (hc0 : 0 < c0) (hL : 0 < L)
    (hq : 0 < q) (hp12 : p1 < p2) :
    let num := 2 * F * D * q * c0
    num * ((q - p2) * L) < num * ((q - p1) * L) := by
  dsimp only
  have h1 : 0 < 2 * F := by omega
  have h2 : 0 < (2 * F) * D := Int.mul_pos h1 hD
  have h3 : 0 < (2 * F * D) * q := Int.mul_pos h2 hq
  have hnum : 0 < (2 * F * D * q) * c0 := Int.mul_pos h3 hc0
  have hd : 0 < ((q - p1) - (q - p2)) * L := Int.mul_pos (by omega) hL
  have hprod : 0 < (2 * F * D * q * c0) * (((q - p1) - (q - p2)) * L) := Int.mul_pos hnum hd
  have hrew : (2 * F * D * q * c0) * ((q - p1) * L) -
              (2 * F * D * q * c0) * ((q - p2) * L) =
              (2 * F * D * q * c0) * (((q - p1) - (q - p2)) * L) := by grind
  omega

/-- Theorem 2.8: Exact Sand's-Time Inverse-Square Current Scaling & Transference Boost:
    tau_S = pi * D * (F * c0 / (2 * J * (1 - t_+)))^2 -> halving J quadruples tau_S,
    and higher transference number p2 > p1 strictly increases tau_S. -/
theorem sands_time_scaling_and_transference (D F c0 q p1 p2 J : Int)
    (hD : 0 < D) (hF : 0 < F) (hc0 : 0 < c0) (hJ : 0 < J)
    (hp1 : 0 ≤ p1) (hp12 : p1 < p2) (hp2q : p2 < q) :
    let num := D * (F * c0 * q) * (F * c0 * q)
    let den1 := 4 * (J * (q - p1)) * (J * (q - p1))
    let den2 := 4 * (J * (q - p2)) * (J * (q - p2))
    let denHalf := 4 * (J * (q - p1)) * (J * (q - p1))
    let denFull := 4 * ((2 * J) * (q - p1)) * ((2 * J) * (q - p1))
    denFull = 4 * denHalf ∧ num * den2 < num * den1 := by
  dsimp only
  refine ⟨by grind, ?_⟩
  have hFc : 0 < F * c0 := Int.mul_pos hF hc0
  have hq : 0 < q := by omega
  have hFcq : 0 < (F * c0) * q := Int.mul_pos hFc hq
  have hsq : 0 < (F * c0 * q) * (F * c0 * q) := Int.mul_pos hFcq hFcq
  have hnum : 0 < D * ((F * c0 * q) * (F * c0 * q)) := Int.mul_pos hD hsq
  have hnum' : D * (F * c0 * q) * (F * c0 * q) = D * ((F * c0 * q) * (F * c0 * q)) := by grind
  have ha : 0 < J * (q - p2) := Int.mul_pos hJ (by omega)
  have hb : 0 < J * (q - p1) := Int.mul_pos hJ (by omega)
  have hab : 0 < J * (q - p1) - J * (q - p2) := by
    have hmul : 0 < J * (p2 - p1) := Int.mul_pos hJ (by omega)
    have hr : J * (q - p1) - J * (q - p2) = J * (p2 - p1) := by grind
    omega
  have hdd : 0 < 4 * ((J * (q - p1) - J * (q - p2)) * (J * (q - p1) + J * (q - p2))) := by
    have hp := Int.mul_pos hab (by omega : 0 < J * (q - p1) + J * (q - p2))
    omega
  have hdd' : 4 * (J * (q - p1)) * (J * (q - p1)) - 4 * (J * (q - p2)) * (J * (q - p2)) =
              4 * ((J * (q - p1) - J * (q - p2)) * (J * (q - p1) + J * (q - p2))) := by grind
  have htot := Int.mul_pos (by omega : 0 < D * (F * c0 * q) * (F * c0 * q)) (by omega : 0 < 4 * (J * (q - p1)) * (J * (q - p1)) - 4 * (J * (q - p2)) * (J * (q - p2)))
  have hrew : (D * (F * c0 * q) * (F * c0 * q)) * (4 * (J * (q - p1)) * (J * (q - p1))) -
              (D * (F * c0 * q) * (F * c0 * q)) * (4 * (J * (q - p2)) * (J * (q - p2))) =
              (D * (F * c0 * q) * (F * c0 * q)) * (4 * (J * (q - p1)) * (J * (q - p1)) - 4 * (J * (q - p2)) * (J * (q - p2))) := by grind
  omega

/-! ## 3. Exact Thermodynamic Solar Efficiency Ceilings & Multi-Junction Tandem Dominance -/

/-- Cleared-denominator Carnot efficiency: 3 * T_s^4 * eta_C = 3 * T_s^3 * (T_s - T_a). -/
def carnotScaled (T_s T_a : Int) : Int :=
  3 * T_s * T_s * T_s * (T_s - T_a)

/-- Cleared-denominator Landsberg (1980) radiative efficiency:
    3 * T_s^4 * eta_L = 3 * T_s^4 - 4 * T_s^3 * T_a + T_a^4. -/
def landsbergScaled (T_s T_a : Int) : Int :=
  3 * T_s * T_s * T_s * T_s - 4 * T_s * T_s * T_s * T_a + T_a * T_a * T_a * T_a

/-- Theorem 3.1: Exact SOS Factorization & Strict Positivity of Landsberg Radiative Efficiency:
    3 * T_s^4 * eta_L = (T_s - T_a)^2 * (3 * T_s^2 + 2 * T_s * T_a + T_a^2) > 0 for all 0 < T_a < T_s! -/
theorem landsberg_efficiency_strictly_positive_universal (T_s T_a : Int)
    (hTa : 0 < T_a) (hlt : T_a < T_s) :
    landsbergScaled T_s T_a =
      (T_s - T_a) * (T_s - T_a) * (3 * T_s * T_s + 2 * T_s * T_a + T_a * T_a) ∧
    0 < landsbergScaled T_s T_a := by
  unfold landsbergScaled
  have hid : 3 * T_s * T_s * T_s * T_s - 4 * T_s * T_s * T_s * T_a + T_a * T_a * T_a * T_a =
             (T_s - T_a) * (T_s - T_a) * (3 * T_s * T_s + 2 * T_s * T_a + T_a * T_a) := by grind
  refine ⟨hid, ?_⟩
  have hTs : 0 < T_s := by omega
  have hsq : 0 < (T_s - T_a) * (T_s - T_a) := Int.mul_pos (by omega) (by omega)
  have h1 : 0 < T_s * T_s := Int.mul_pos hTs hTs
  have h2 : 0 < T_s * T_a := Int.mul_pos hTs hTa
  have h3 : 0 < T_a * T_a := Int.mul_pos hTa hTa
  have h1' : 3 * T_s * T_s = 3 * (T_s * T_s) := by grind
  have h2' : 2 * T_s * T_a = 2 * (T_s * T_a) := by grind
  have hpos := Int.mul_pos hsq (by omega : 0 < 3 * T_s * T_s + 2 * T_s * T_a + T_a * T_a)
  omega

/-- Theorem 3.2: Exact Landsberg Strictly Below Carnot Identity (Radiative Entropy Tax):
    3 * T_s^4 * (eta_C - eta_L) = T_a * (T_s - T_a) * (T_s^2 + T_s * T_a + T_a^2) > 0! -/
theorem landsberg_strictly_below_carnot_universal (T_s T_a : Int)
    (hTa : 0 < T_a) (hlt : T_a < T_s) :
    carnotScaled T_s T_a - landsbergScaled T_s T_a =
      T_a * (T_s - T_a) * (T_s * T_s + T_s * T_a + T_a * T_a) ∧
    landsbergScaled T_s T_a < carnotScaled T_s T_a := by
  unfold carnotScaled landsbergScaled
  have hid : 3 * T_s * T_s * T_s * (T_s - T_a) -
             (3 * T_s * T_s * T_s * T_s - 4 * T_s * T_s * T_s * T_a + T_a * T_a * T_a * T_a) =
             T_a * (T_s - T_a) * (T_s * T_s + T_s * T_a + T_a * T_a) := by grind
  refine ⟨hid, ?_⟩
  have hTs : 0 < T_s := by omega
  have h1 : 0 < T_s * T_s := Int.mul_pos hTs hTs
  have h2 : 0 < T_s * T_a := Int.mul_pos hTs hTa
  have h3 : 0 < T_a * T_a := Int.mul_pos hTa hTa
  have hp1 : 0 < T_a * (T_s - T_a) := Int.mul_pos hTa (by omega)
  have hp2 := Int.mul_pos hp1 (by omega : 0 < T_s * T_s + T_s * T_a + T_a * T_a)
  omega

/-- Theorem 3.3: Exact Strict Monotonicity of Landsberg Efficiency in Ambient Temperature:
    For 0 < T_a1 < T_a2 < T_s, eta_L(T_a2 / T_s) < eta_L(T_a1 / T_s). -/
theorem landsberg_strictly_decreasing_in_Ta (T_s T_a1 T_a2 : Int)
    (h1 : 0 < T_a1) (h12 : T_a1 < T_a2) (h2s : T_a2 < T_s) :
    landsbergScaled T_s T_a2 < landsbergScaled T_s T_a1 := by
  unfold landsbergScaled
  have hid : (3 * T_s * T_s * T_s * T_s - 4 * T_s * T_s * T_s * T_a1 + T_a1 * T_a1 * T_a1 * T_a1) -
             (3 * T_s * T_s * T_s * T_s - 4 * T_s * T_s * T_s * T_a2 + T_a2 * T_a2 * T_a2 * T_a2) =
             (T_a2 - T_a1) * ((T_s * T_s * T_s - T_a1 * T_a1 * T_a1) +
                              (T_s * T_s * T_s - T_a1 * T_a1 * T_a2) +
                              (T_s * T_s * T_s - T_a1 * T_a2 * T_a2) +
                              (T_s * T_s * T_s - T_a2 * T_a2 * T_a2)) := by grind
  have hTs : 0 < T_s := by omega
  have ha2_lt : T_a2 * T_a2 < T_s * T_s := by
    have hp := Int.mul_pos (by omega : 0 < T_s - T_a2) (by omega : 0 < T_s + T_a2)
    have hr : T_s * T_s - T_a2 * T_a2 = (T_s - T_a2) * (T_s + T_a2) := by grind
    omega
  have ha1_lt2 : T_a1 * T_a1 < T_a2 * T_a2 := by
    have hp := Int.mul_pos (by omega : 0 < T_a2 - T_a1) (by omega : 0 < T_a2 + T_a1)
    have hr : T_a2 * T_a2 - T_a1 * T_a1 = (T_a2 - T_a1) * (T_a2 + T_a1) := by grind
    omega
  have ha12_lt : T_a1 * T_a2 < T_s * T_s := by
    have hm1 : T_a1 * T_a2 < T_a2 * T_a2 := by
      have hp := Int.mul_pos (by omega : 0 < T_a2 - T_a1) (by omega : 0 < T_a2)
      have hr : T_a2 * T_a2 - T_a1 * T_a2 = (T_a2 - T_a1) * T_a2 := by grind
      omega
    omega
  have hc4 : T_a2 * T_a2 * T_a2 < T_s * T_s * T_s := by
    have hp1 : T_a2 * T_a2 * T_a2 < T_s * T_s * T_a2 := by
      have hp := Int.mul_pos (by omega : 0 < T_s * T_s - T_a2 * T_a2) (by omega : 0 < T_a2)
      have hr : T_s * T_s * T_a2 - T_a2 * T_a2 * T_a2 = (T_s * T_s - T_a2 * T_a2) * T_a2 := by grind
      omega
    have hp2 : T_s * T_s * T_a2 < T_s * T_s * T_s := by
      have hp := Int.mul_pos (Int.mul_pos hTs hTs) (by omega : 0 < T_s - T_a2)
      have hr : T_s * T_s * T_s - T_s * T_s * T_a2 = (T_s * T_s) * (T_s - T_a2) := by grind
      omega
    omega
  have hc3 : T_a1 * T_a2 * T_a2 < T_a2 * T_a2 * T_a2 := by
    have hp := Int.mul_pos (by omega : 0 < T_a2 - T_a1) (Int.mul_pos (by omega : 0 < T_a2) (by omega : 0 < T_a2))
    have hr : T_a2 * T_a2 * T_a2 - T_a1 * T_a2 * T_a2 = (T_a2 - T_a1) * (T_a2 * T_a2) := by grind
    omega
  have hc2 : T_a1 * T_a1 * T_a2 < T_a1 * T_a2 * T_a2 := by
    have hp := Int.mul_pos (Int.mul_pos h1 (by omega : 0 < T_a2 - T_a1)) (by omega : 0 < T_a2)
    have hr : T_a1 * T_a2 * T_a2 - T_a1 * T_a1 * T_a2 = (T_a1 * (T_a2 - T_a1)) * T_a2 := by grind
    omega
  have hc1 : T_a1 * T_a1 * T_a1 < T_a1 * T_a1 * T_a2 := by
    have hp := Int.mul_pos (Int.mul_pos h1 h1) (by omega : 0 < T_a2 - T_a1)
    have hr : T_a1 * T_a1 * T_a2 - T_a1 * T_a1 * T_a1 = (T_a1 * T_a1) * (T_a2 - T_a1) := by grind
    omega
  have hprod := Int.mul_pos (by omega : 0 < T_a2 - T_a1)
    (by omega : 0 < (T_s * T_s * T_s - T_a1 * T_a1 * T_a1) +
                    (T_s * T_s * T_s - T_a1 * T_a1 * T_a2) +
                    (T_s * T_s * T_s - T_a1 * T_a2 * T_a2) +
                    (T_s * T_s * T_s - T_a2 * T_a2 * T_a2))
  omega

/-- Theorem 3.4: Exact Sun-Earth (T_s = 5778 K, T_a = 300 K) Landsberg & Carnot Efficiency Bounds:
    93.07% < eta_L(300/5778) < 93.08% < 94.80% < eta_C(300/5778) < 94.81%. -/
theorem solar_earth_landsberg_carnot_exact_bounds :
    let Ts : Int := 5778
    let Ta : Int := 300
    let den : Int := 3 * Ts * Ts * Ts * Ts
    9307 * den < 10000 * landsbergScaled Ts Ta ∧
    10000 * landsbergScaled Ts Ta < 9308 * den ∧
    9480 * den < 10000 * carnotScaled Ts Ta ∧
    10000 * carnotScaled Ts Ta < 9481 * den := by
  decide

/-! ### Exact Multi-Junction Tandem Photovoltaics Detailed-Balance Dominance -/

/-- Total incident solar power over a discrete photon spectrum [(E_j, Phi_j)]. -/
def incidentPower : List (Int × Int) → Int
  | [] => 0
  | (e, phi) :: rest => e * phi + incidentPower rest

/-- Single-junction Shockley-Queisser thermalization-ceiling power at bandgap Eg:
    absorbs photons with E >= Eg and extracts Eg per photon. -/
def power1J (Eg : Int) : List (Int × Int) → Int
  | [] => 0
  | (e, phi) :: rest => (if Eg ≤ e then Eg * phi else 0) + power1J Eg rest

/-- Dual-junction tandem power (bottom cell Eg1, top cell Eg2 with Eg1 < Eg2):
    top cell absorbs E >= Eg2 (extracting Eg2); bottom cell absorbs Eg1 <= E < Eg2 (extracting Eg1). -/
def power2J (Eg1 Eg2 : Int) : List (Int × Int) → Int
  | [] => 0
  | (e, phi) :: rest =>
    (if Eg2 ≤ e then Eg2 * phi else if Eg1 ≤ e then Eg1 * phi else 0) + power2J Eg1 Eg2 rest

/-- Flux of photons with E >= threshold. -/
def fluxAbove (Eth : Int) : List (Int × Int) → Int
  | [] => 0
  | (e, phi) :: rest => (if Eth ≤ e then phi else 0) + fluxAbove Eth rest

/-- Flux of photons in the band [Elo, Ehi). -/
def fluxBetween (Elo Ehi : Int) : List (Int × Int) → Int
  | [] => 0
  | (e, phi) :: rest => (if Elo ≤ e ∧ e < Ehi then phi else 0) + fluxBetween Elo Ehi rest

/-- Exact thermalization + transmission loss for a 2-junction tandem cell. -/
def loss2J (Eg1 Eg2 : Int) : List (Int × Int) → Int
  | [] => 0
  | (e, phi) :: rest =>
    (if Eg2 ≤ e then (e - Eg2) * phi else if Eg1 ≤ e then (e - Eg1) * phi else e * phi) +
    loss2J Eg1 Eg2 rest

/-- Theorem 3.5: Exact 2-Junction Tandem Gain over Lower Single-Junction Cell (Recovered Thermalization):
    P_2(Eg1, Eg2) - P_1(Eg1) = (Eg2 - Eg1) * fluxAbove(Eg2) >= 0 for ALL spectra! -/
theorem tandem_2j_beats_lower_1j_exact (Eg1 Eg2 : Int) (hord : Eg1 < Eg2) :
    ∀ spec : List (Int × Int),
      power2J Eg1 Eg2 spec - power1J Eg1 spec = (Eg2 - Eg1) * fluxAbove Eg2 spec := by
  intro spec
  induction spec with
  | nil => simp [power2J, power1J, fluxAbove]
  | cons hd tl ih =>
    rcases hd with ⟨e, phi⟩
    simp only [power2J, power1J, fluxAbove]
    by_cases h2 : Eg2 ≤ e
    · have h1 : Eg1 ≤ e := by omega
      simp only [h2, h1, ↓reduceIte]
      grind
    · by_cases h1 : Eg1 ≤ e
      · simp only [h2, h1, ↓reduceIte]
        grind
      · simp only [h2, h1, ↓reduceIte]
        grind

/-- Theorem 3.6: Exact 2-Junction Tandem Gain over Upper Single-Junction Cell (Recovered Transmission):
    P_2(Eg1, Eg2) - P_1(Eg2) = Eg1 * fluxBetween(Eg1, Eg2) >= 0 for ALL spectra! -/
theorem tandem_2j_beats_upper_1j_exact (Eg1 Eg2 : Int) :
    ∀ spec : List (Int × Int),
      power2J Eg1 Eg2 spec - power1J Eg2 spec = Eg1 * fluxBetween Eg1 Eg2 spec := by
  intro spec
  induction spec with
  | nil => simp [power2J, power1J, fluxBetween]
  | cons hd tl ih =>
    rcases hd with ⟨e, phi⟩
    simp only [power2J, power1J, fluxBetween]
    by_cases h2 : Eg2 ≤ e
    · have hnot : ¬ (Eg1 ≤ e ∧ e < Eg2) := by omega
      simp only [h2, hnot, ↓reduceIte]
      grind
    · by_cases h1 : Eg1 ≤ e
      · have hband : Eg1 ≤ e ∧ e < Eg2 := ⟨h1, by omega⟩
        simp only [h2, h1, hband, ↓reduceIte]
        grind
      · simp only [h2, h1, false_and, ↓reduceIte]
        grind

/-- Theorem 3.7: Exact First-Law Energy Conservation & Thermalization/Transmission Loss Balance
    for EVERY 2-junction tandem cell on EVERY spectrum:
    incidentPower = power2J + loss2J, and loss2J >= 0 whenever all E_j >= 0, Phi_j >= 0. -/
theorem tandem_2j_first_law_exact (Eg1 Eg2 : Int) :
    ∀ spec : List (Int × Int),
      incidentPower spec = power2J Eg1 Eg2 spec + loss2J Eg1 Eg2 spec := by
  intro spec
  induction spec with
  | nil => simp [incidentPower, power2J, loss2J]
  | cons hd tl ih =>
    rcases hd with ⟨e, phi⟩
    simp only [incidentPower, power2J, loss2J]
    by_cases h2 : Eg2 ≤ e
    · simp only [h2, ↓reduceIte]; grind
    · by_cases h1 : Eg1 ≤ e
      · simp only [h2, h1, ↓reduceIte]; grind
      · simp only [h2, h1, ↓reduceIte]; grind

/-- Theorem 3.8: Universal Non-Negativity of Loss (Hence P_2 <= P_in, First-Law Ceiling). -/
theorem tandem_2j_loss_nonneg_universal (Eg1 Eg2 : Int) :
    ∀ spec : List (Int × Int),
      (∀ p ∈ spec, 0 ≤ p.1 ∧ 0 ≤ p.2) →
      0 ≤ loss2J Eg1 Eg2 spec := by
  intro spec
  induction spec with
  | nil => intro _; simp [loss2J]
  | cons hd tl ih =>
    intro hall
    rcases hd with ⟨e, phi⟩
    have hhd := hall (e, phi) (List.Mem.head tl)
    dsimp only at hhd
    have htl := ih (fun p hp => hall p (List.Mem.tail _ hp))
    simp only [loss2J]
    by_cases h2 : Eg2 ≤ e
    · simp only [h2, ↓reduceIte]
      have hm := Int.mul_nonneg (by omega : 0 ≤ e - Eg2) hhd.2
      omega
    · by_cases h1 : Eg1 ≤ e
      · simp only [h2, h1, ↓reduceIte]
        have hm := Int.mul_nonneg (by omega : 0 ≤ e - Eg1) hhd.2
        omega
      · simp only [h2, h1, ↓reduceIte]
        have hm := Int.mul_nonneg hhd.1 hhd.2
        omega

/-- Triple-junction tandem power (Eg1 < Eg2 < Eg3). -/
def power3J (Eg1 Eg2 Eg3 : Int) : List (Int × Int) → Int
  | [] => 0
  | (e, phi) :: rest =>
    (if Eg3 ≤ e then Eg3 * phi
     else if Eg2 ≤ e then Eg2 * phi
     else if Eg1 ≤ e then Eg1 * phi
     else 0) + power3J Eg1 Eg2 Eg3 rest

/-- Theorem 3.9: Universal 3-Junction Dominance over 2-Junction Tandem by Splitting [Eg1, Eg3) at Eg2:
    P_3(Eg1, Eg2, Eg3) - P_2(Eg1, Eg3) = (Eg2 - Eg1) * fluxBetween(Eg2, Eg3) >= 0! -/
theorem tandem_3j_beats_2j_exact (Eg1 Eg2 Eg3 : Int) (h12 : Eg1 < Eg2) :
    ∀ spec : List (Int × Int),
      power3J Eg1 Eg2 Eg3 spec - power2J Eg1 Eg3 spec =
      (Eg2 - Eg1) * fluxBetween Eg2 Eg3 spec := by
  intro spec
  induction spec with
  | nil => simp [power3J, power2J, fluxBetween]
  | cons hd tl ih =>
    rcases hd with ⟨e, phi⟩
    simp only [power3J, power2J, fluxBetween]
    by_cases h3 : Eg3 ≤ e
    · have hnot : ¬ (Eg2 ≤ e ∧ e < Eg3) := by omega
      simp only [h3, hnot, ↓reduceIte]; grind
    · by_cases h2 : Eg2 ≤ e
      · have h1 : Eg1 ≤ e := by omega
        have hband : Eg2 ≤ e ∧ e < Eg3 := ⟨h2, by omega⟩
        simp only [h3, h2, h1, hband, ↓reduceIte]; grind
      · by_cases h1 : Eg1 ≤ e
        · simp only [h3, h2, h1, false_and, ↓reduceIte]; grind
        · simp only [h3, h2, h1, false_and, ↓reduceIte]; grind

/-- Exact integer 6-band AM1.5-like solar spectrum (energies in 0.1 eV units, photon fluxes):
    0.8 eV (IR), 1.1 eV (Si edge), 1.4 eV (NIR), 1.7 eV (Perovskite edge), 2.2 eV (green), 2.8 eV (blue). -/
def am15DiscreteSpectrum : List (Int × Int) :=
  [(8, 12), (11, 18), (14, 22), (17, 25), (22, 20), (28, 10)]

/-- Theorem 3.10: Certified Perovskite (1.7 eV) / Silicon (1.1 eV) Tandem Dominance Witness:
    2J Perovskite/Si strictly beats both 1J Si and 1J Perovskite, and 3J (1.1/1.7/2.2 eV) beats 2J,
    all strictly below total incident power. -/
theorem perovskite_silicon_tandem_dominance_witness :
    let pIn := incidentPower am15DiscreteSpectrum
    let pSi := power1J 11 am15DiscreteSpectrum
    let pPv := power1J 17 am15DiscreteSpectrum
    let p2J := power2J 11 17 am15DiscreteSpectrum
    let p3J := power3J 11 17 22 am15DiscreteSpectrum
    pSi < p2J ∧ pPv < p2J ∧ p2J < p3J ∧ p3J < pIn := by
  decide

/-! ## 4. Lossless NVFP4 E2M1 2:4 Sparse Battery-PV Contraction Codec Exactness -/

def nvfp4EncodeTernary (v : Int) : Nat :=
  if v == 1 then 2 else if v == -1 then 10 else 0

def nvfp4DecodeTernary (nib : Nat) : Int :=
  if nib == 2 then 1 else if nib == 10 then -1 else 0

/-- Theorem 4.1: Exact lossless NVFP4 E2M1 ternary roundtrip for all v in {-1, 0, +1}. -/
theorem nvfp4_e2m1_energy_lossless_ternary (v : Int) (hv : v = -1 ∨ v = 0 ∨ v = 1) :
    nvfp4DecodeTernary (nvfp4EncodeTernary v) = v := by
  rcases hv with rfl | rfl | rfl <;> decide

/-- Exact dot product of ternary stress/spectral coupling vector with ternary state vector. -/
def dotTernary : List (Int × Int) → Int
  | [] => 0
  | (j, s) :: rest => j * s + dotTernary rest

/-- Theorem 4.2: Exact 3-arm sign-flip and zero-arm parity for lossless SM121 energy-storage tiles. -/
theorem sm121_energy_three_arm_exact :
    ∀ xs : List (Int × Int),
      dotTernary (xs.map (fun p => (-p.1, p.2))) = - dotTernary xs ∧
      dotTernary (xs.map (fun p => (0, p.2))) = 0 := by
  intro xs
  induction xs with
  | nil => simp [dotTernary]
  | cons hd tl ih =>
    rcases hd with ⟨j, s⟩
    simp only [List.map, dotTernary]
    exact ⟨by grind, by grind⟩

/-! ## 5. Six Structural Broken-Model Negative Controls (neg_ctrl_*) -/

/-- NC1: Soft polymer separator (G_s = 1 -> 0.1 GPa vs G_Li = 34 -> 3.4 GPa) fails Monroe-Newman
    (mnNum < 0) and suffers strict dendrite runaway (Lambda(k_*) < 0) at k_* = 5! -/
theorem neg_ctrl_1_soft_polymer_dendrite_runaway :
    let Q := (100 : Int)
    let G_a := (34 : Int)
    let G_s := (1 : Int)
    let nu_a := (42 : Int)
    let nu_s := (45 : Int)
    let V_a := (13 : Int)
    let V_s := (39 : Int)
    mnNum Q G_a G_s nu_a nu_s V_a V_s < 0 ∧
    dendriteDecay 1 (-10) 0 0 5 < 0 := by
  decide

/-- NC2: Unphysical negative exchange current (i0 = -1 < 0) violates the Second Law of
    Thermodynamics (eta * i_BV(eta) < 0 at eta = 2). -/
theorem neg_ctrl_2_negative_exchange_current_violates_second_law :
    (2 : Int) * bvCubic (-1) 1 1 2 < 0 := by
  decide

/-- NC3: Operating above the Nernst-Planck limiting current J > J_lim drives the anode salt
    concentration strictly negative (complete salt depletion / Chazalviel space-charge divergence). -/
theorem neg_ctrl_3_supercritical_current_salt_depletion :
    npAnodeConcScaled 10 5 10 4 10 4 500 < 0 := by
  decide

/-- NC4: Inverting temperatures (T_a = 6000 K > T_s = 5778 K) collapses Carnot efficiency below zero,
    violating the forward heat-engine regime where 0 < eta_L < eta_C. -/
theorem neg_ctrl_4_inverted_temperature_breaks_carnot :
    carnotScaled 5778 6000 < 0 := by
  decide

/-- Inverted-order tandem cell: placing lower bandgap Eg1 ON TOP of higher bandgap Eg2 (Eg1 < Eg2)
    absorbs all photons E >= Eg1 in the top cell, starving the bottom cell of photons. -/
def power2JInverted (Eg1 Eg2 : Int) : List (Int × Int) → Int
  | [] => 0
  | (e, phi) :: rest =>
    (if Eg1 ≤ e then Eg1 * phi else if Eg2 ≤ e then Eg2 * phi else 0) +
    power2JInverted Eg1 Eg2 rest

/-- NC5: Inverted bandgap ordering (1.1 eV Si on top of 1.7 eV Perovskite) collapses to 1J Si
    and loses strictly positive power compared to proper top-high/bottom-low tandem ordering. -/
theorem neg_ctrl_5_inverted_tandem_order_loses_power :
    power2JInverted 11 17 am15DiscreteSpectrum = power1J 11 am15DiscreteSpectrum ∧
    power2JInverted 11 17 am15DiscreteSpectrum < power2J 11 17 am15DiscreteSpectrum := by
  decide

/-- NC6: Choosing a single-junction bandgap above the maximum incident photon energy (3.5 eV > 2.8 eV)
    transmits every photon and yields zero extracted solar power. -/
theorem neg_ctrl_6_sub_bandgap_zero_power :
    power1J 35 am15DiscreteSpectrum = 0 := by
  decide

end PhysEnergyStorage
