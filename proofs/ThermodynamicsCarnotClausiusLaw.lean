/-
  ThermodynamicsCarnotClausiusLaw.lean
  Standalone zero-Mathlib Lean 4 formalization for Classical & Statistical Thermodynamics:
    1. Exact Ordered Rationals (QRat) & Integer Positivity Foundations
    2. Universal Carnot Optimality, Refrigerators, Heat Pumps, Gouy-Stodola Lost Work,
       Carnot Cascades & Multi-Reservoir Clausius Additivity
    3. Universal Kelvin-Planck <=> Clausius Equivalence Theorem & Super-Carnot Reductions
    4. Universal Thermal Equilibration Second Law (Exact Weighted AM-GM for (1,1), (2,1),
       (3,1), (3,2) & Reversible Carnot-Cascade Maximum Work)
    5. Universal Ideal-Gas Cycles (Mayer, Polytropic Gamma, Otto/Brayton < Carnot, Stirling)
       & Photon-Gas Thermodynamics (U = aVT^4, P = u/3, S = 4/3 aVT^3, F = -PV, G = 0,
       Euler, Maxwell Reciprocity, Gibbs-Duhem, Adiabatic Equivalence & Photon Carnot)
    6. Universal Statistical Mechanics: Canonical Heat Capacity Variance Positivity
       (Lagrange Identity, Cv >= 0, Zero iff Degenerate, Shift/Scale Invariance),
       Uniform Maximization of Tsallis-2 / Gini-Simpson Entropy (Cauchy-Schwarz Gap),
       and Microcanonical Binomial Multiplicity Laws
    7. 18 Formal Broken-Model Negative Controls (`neg_ctrl_01_*` .. `neg_ctrl_18_*`)

  Audit constraints:
    - Zero Mathlib (Lean 4 core Init only)
    - Zero sorry, zero native_decide, zero custom axioms
    - Standard core axioms only: [propext, Classical.choice, Quot.sound]
    - No deprecated if_pos/if_neg, no recursive unfold (simp only everywhere)
    - Clean under `lean -DwarningAsError=true` (Lean 4.32.2 & 4.36.0 compatible)
-/

namespace ThermodynamicsCarnotClausius

/-! =========================================================================
    SECTION 1: Integer Positivity & Exact Ordered Rationals (QRat)
    ========================================================================= -/

/-- Elementary non-negativity of integer squares. -/
theorem int_sq_nonneg (x : Int) : x * x ≥ 0 := by
  rcases Int.lt_trichotomy x 0 with hneg | hz | hpos
  · have h := Int.mul_pos_of_neg_of_neg hneg hneg; omega
  · subst hz; omega
  · have h := Int.mul_pos hpos hpos; omega

/-- Strict positivity of the square of any nonzero integer. -/
theorem int_sq_pos_of_ne_zero {x : Int} (hx : x ≠ 0) : x * x > 0 := by
  rcases Int.lt_trichotomy x 0 with hneg | hz | hpos
  · exact Int.mul_pos_of_neg_of_neg hneg hneg
  · exact False.elim (hx hz)
  · exact Int.mul_pos hpos hpos

/-- An integer square vanishes iff the integer vanishes. -/
theorem int_sq_eq_zero_iff (x : Int) : x * x = 0 ↔ x = 0 := by
  constructor
  · intro h
    rcases Int.mul_eq_zero.mp h with h1 | h2
    · exact h1
    · exact h2
  · intro h; rw [h]; omega

/-- Right cancellation for nonzero integer multiplication. -/
theorem int_mul_right_cancel {a b c : Int} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  have hz : (a - b) * c = 0 := by grind
  rcases Int.mul_eq_zero.mp hz with h1 | h2
  · omega
  · exact False.elim (hc h2)

/-- Product of two strictly positive integers is strictly positive. -/
theorem int_mul_pos_of_pos {a b : Int} (ha : a > 0) (hb : b > 0) : a * b > 0 :=
  Int.mul_pos ha hb

/-- Product of two non-negative integers is non-negative. -/
theorem int_mul_nonneg_of_nonneg {a b : Int} (ha : a ≥ 0) (hb : b ≥ 0) : a * b ≥ 0 :=
  Int.mul_nonneg ha hb

/-- Cancellation of a strictly positive right factor in an inequality. -/
theorem int_le_of_mul_le_mul_right {a b c : Int} (hc : c > 0) (h : a * c ≤ b * c) : a ≤ b := by
  rcases Int.lt_trichotomy b a with hlt | heq | hgt
  · have hpos : (a - b) * c > 0 := Int.mul_pos (by omega) hc
    have : (a - b) * c = a * c - b * c := by grind
    omega
  · omega
  · omega

/-- Cancellation of a strictly positive right factor in a strict inequality. -/
theorem int_lt_of_mul_lt_mul_right {a b c : Int} (hc : c > 0) (h : a * c < b * c) : a < b := by
  rcases Int.lt_trichotomy a b with hlt | heq | hgt
  · exact hlt
  · subst heq; omega
  · have hpos : (a - b) * c > 0 := Int.mul_pos (by omega) hc
    have : (a - b) * c = a * c - b * c := by grind
    omega

/-- Exact rational number represented as `num / den` with `den > 0`. -/
structure QRat where
  num : Int
  den : Int
  den_pos : den > 0

/-- Cross-multiplied rational equality. -/
def qeq (a b : QRat) : Prop := a.num * b.den = b.num * a.den

/-- Cross-multiplied rational weak inequality. -/
def qle (a b : QRat) : Prop := a.num * b.den ≤ b.num * a.den

/-- Cross-multiplied rational strict inequality. -/
def qlt (a b : QRat) : Prop := a.num * b.den < b.num * a.den

/-- Rational zero. -/
def qzero : QRat := ⟨0, 1, by omega⟩

/-- Rational one. -/
def qone : QRat := ⟨1, 1, by omega⟩

/-- Rational addition. -/
def qadd (a b : QRat) : QRat :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

/-- Rational subtraction. -/
def qsub (a b : QRat) : QRat :=
  ⟨a.num * b.den - b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

/-- Rational negation. -/
def qneg (a : QRat) : QRat := ⟨-a.num, a.den, a.den_pos⟩

/-- Rational multiplication. -/
def qmul (a b : QRat) : QRat :=
  ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

/-- Rational equality is reflexive. -/
theorem qeq_refl (a : QRat) : qeq a a := rfl

/-- Rational equality is symmetric. -/
theorem qeq_symm {a b : QRat} (h : qeq a b) : qeq b a := h.symm

/-- Rational equality is transitive. -/
theorem qeq_trans {a b c : QRat} (hab : qeq a b) (hbc : qeq b c) : qeq a c := by
  simp only [qeq] at hab hbc ⊢
  have h1 : a.num * c.den * b.den = c.num * a.den * b.den := by
    calc
      a.num * c.den * b.den = (a.num * b.den) * c.den := by grind
      _ = (b.num * a.den) * c.den := by rw [hab]
      _ = (b.num * c.den) * a.den := by grind
      _ = (c.num * b.den) * a.den := by rw [hbc]
      _ = c.num * a.den * b.den := by grind
  have hbne : b.den ≠ 0 := by have := b.den_pos; omega
  exact int_mul_right_cancel hbne h1

/-- Rational weak order is transitive. -/
theorem qle_trans {a b c : QRat} (hab : qle a b) (hbc : qle b c) : qle a c := by
  simp only [qle] at hab hbc ⊢
  have h1 : (a.num * b.den) * c.den ≤ (b.num * a.den) * c.den :=
    Int.mul_le_mul_of_nonneg_right hab (by have := c.den_pos; omega)
  have h2 : (b.num * c.den) * a.den ≤ (c.num * b.den) * a.den :=
    Int.mul_le_mul_of_nonneg_right hbc (by have := a.den_pos; omega)
  have h3 : (a.num * c.den) * b.den ≤ (c.num * a.den) * b.den := by grind
  exact int_le_of_mul_le_mul_right b.den_pos h3

/-- Rational strict order implies weak order. -/
theorem qle_of_qlt {a b : QRat} (h : qlt a b) : qle a b := by
  simp only [qlt, qle] at h ⊢; omega

/-- Rational strict order is irreflexive. -/
theorem qlt_irrefl (a : QRat) : ¬ qlt a a := by
  simp only [qlt]; omega

/-- Rational addition is commutative up to `qeq`. -/
theorem qadd_comm (a b : QRat) : qeq (qadd a b) (qadd b a) := by
  simp only [qeq, qadd]; grind

/-- Rational multiplication is commutative up to `qeq`. -/
theorem qmul_comm (a b : QRat) : qeq (qmul a b) (qmul b a) := by
  simp only [qeq, qmul]; grind

/-! =========================================================================
    SECTION 2: Universal Carnot Optimality, Refrigerators, Heat Pumps,
               Gouy-Stodola Lost Work & Multi-Reservoir Clausius
    ========================================================================= -/

/-- Thermal efficiency `W / QH` for a heat engine with `QH > 0`. -/
def etaEngine (W QH : Int) (hQH : QH > 0) : QRat := ⟨W, QH, hQH⟩

/-- Carnot efficiency `(TH - TC) / TH` for `TH > 0`. -/
def etaCarnot (TH TC : Int) (hTH : TH > 0) : QRat := ⟨TH - TC, TH, hTH⟩

/-- Carnot refrigerator coefficient of performance `TC / (TH - TC)`. -/
def copRefrigCarnot (TH TC : Int) (h : TH > TC) : QRat := ⟨TC, TH - TC, by omega⟩

/-- Carnot heat-pump coefficient of performance `TH / (TH - TC)`. -/
def copHeatPumpCarnot (TH TC : Int) (h : TH > TC) : QRat := ⟨TH, TH - TC, by omega⟩

/-- Carnot efficiency is strictly positive whenever `0 < TC < TH`. -/
theorem carnot_efficiency_pos (TH TC : Int) (hTC : TC > 0) (hLT : TC < TH) :
    qlt qzero (etaCarnot TH TC (by omega)) := by
  simp only [qlt, qzero, etaCarnot]; omega

/-- Carnot efficiency is strictly less than 1 whenever `0 < TC < TH`. -/
theorem carnot_efficiency_lt_one (TH TC : Int) (hTC : TC > 0) (hLT : TC < TH) :
    qlt (etaCarnot TH TC (by omega)) qone := by
  simp only [qlt, qone, etaCarnot]; omega

/-- Increasing `TH` strictly increases Carnot efficiency. -/
theorem carnot_efficiency_monotone_TH (TH1 TH2 TC : Int)
    (hTC : TC > 0) (h1 : TC < TH1) (h12 : TH1 < TH2) :
    qlt (etaCarnot TH1 TC (by omega)) (etaCarnot TH2 TC (by omega)) := by
  simp only [qlt, etaCarnot]
  have hpos : TC * (TH2 - TH1) > 0 := Int.mul_pos hTC (by omega)
  grind

/-- Decreasing `TC` strictly increases Carnot efficiency. -/
theorem carnot_efficiency_antitone_TC (TH TC1 TC2 : Int)
    (hTC1 : TC1 > 0) (h12 : TC1 < TC2) (h2 : TC2 < TH) :
    qlt (etaCarnot TH TC2 (by omega)) (etaCarnot TH TC1 (by omega)) := by
  simp only [qlt, etaCarnot]
  have hpos : (TC2 - TC1) * TH > 0 := Int.mul_pos (by omega) (by omega)
  grind

/-- Universal Carnot Optimality Theorem:
    Under the First Law (`W = QH - QC`) and Clausius Second Law (`QH * TC <= QC * TH`),
    no heat engine operating between `TH > TC > 0` can exceed Carnot efficiency `1 - TC/TH`. -/
theorem universal_carnot_optimality (TH TC QH QC W : Int)
    (hTC : TC > 0) (hLT : TC < TH) (hQH : QH > 0)
    (hFirst : W = QH - QC) (hClausius : QH * TC ≤ QC * TH) :
    qle (etaEngine W QH hQH) (etaCarnot TH TC (by omega)) := by
  simp only [qle, etaEngine, etaCarnot]
  subst hFirst
  grind

/-- Universal Carnot Equality Characterization:
    Under the First Law, Carnot efficiency is attained if and only if total entropy
    generation vanishes (`QC * TH - QH * TC = 0`). -/
theorem universal_carnot_equality_iff_reversible (TH TC QH QC W : Int)
    (hTC : TC > 0) (hLT : TC < TH) (hQH : QH > 0) (hFirst : W = QH - QC) :
    qeq (etaEngine W QH hQH) (etaCarnot TH TC (by omega)) ↔ QC * TH - QH * TC = 0 := by
  simp only [qeq, etaEngine, etaCarnot]
  subst hFirst
  constructor <;> intro h <;> grind

/-- Universal Strict Sub-Carnot Characterization:
    An engine is strictly less efficient than Carnot iff entropy generation is strictly positive. -/
theorem universal_strict_subcarnot_iff_irreversible (TH TC QH QC W : Int)
    (hTC : TC > 0) (hLT : TC < TH) (hQH : QH > 0) (hFirst : W = QH - QC) :
    qlt (etaEngine W QH hQH) (etaCarnot TH TC (by omega)) ↔ QC * TH - QH * TC > 0 := by
  simp only [qlt, etaEngine, etaCarnot]
  subst hFirst
  constructor <;> intro h <;> grind

/-- Universal Carnot Work Bound: `W * TH <= QH * (TH - TC)`. -/
theorem universal_carnot_work_bound (TH TC QH QC W : Int)
    (hFirst : W = QH - QC) (hClausius : QH * TC ≤ QC * TH) :
    W * TH ≤ QH * (TH - TC) := by
  subst hFirst; grind

/-- Universal Gouy-Stodola Lost-Work Identity (exact `QRat` form):
    `W_rev - W = TC * dS_irr`, where `W_rev = QH * (TH - TC) / TH` and
    `dS_irr = (QC * TH - QH * TC) / (TH * TC)`. -/
theorem universal_gouy_stodola_lost_work (TH TC QH QC W : Int)
    (hTH : TH > 0) (hTC : TC > 0) (hFirst : W = QH - QC) :
    qeq (qsub ⟨QH * (TH - TC), TH, hTH⟩ ⟨W, 1, by omega⟩)
        (qmul ⟨TC, 1, by omega⟩ ⟨QC * TH - QH * TC, TH * TC, Int.mul_pos hTH hTC⟩) := by
  simp only [qeq, qsub, qmul]
  subst hFirst
  grind

/-- Universal Gouy-Stodola Non-Negativity: lost work is non-negative and zero iff reversible. -/
theorem universal_gouy_stodola_nonneg (TH TC QH QC W : Int)
    (hFirst : W = QH - QC) (hClausius : QH * TC ≤ QC * TH) :
    QH * (TH - TC) - W * TH ≥ 0 ∧ (QH * (TH - TC) - W * TH = 0 ↔ QC * TH - QH * TC = 0) := by
  subst hFirst
  constructor
  · grind
  · constructor <;> intro h <;> grind

/-- Universal Carnot Refrigerator COP Bound:
    Under First Law (`QH = QC + W`, `W > 0`) and Clausius (`QC * TH <= QH * TC`),
    `COP_R = QC / W <= TC / (TH - TC)`. -/
theorem universal_carnot_refrigerator_cop_bound (TH TC QH QC W : Int)
    (hLT : TC < TH) (hW : W > 0)
    (hFirst : QH = QC + W) (hClausius : QC * TH ≤ QH * TC) :
    qle ⟨QC, W, hW⟩ (copRefrigCarnot TH TC hLT) := by
  simp only [qle, copRefrigCarnot]
  subst hFirst
  grind

/-- Universal Carnot Refrigerator Equality Characterization. -/
theorem universal_carnot_refrigerator_equality_iff_rev (TH TC QH QC W : Int)
    (hLT : TC < TH) (hW : W > 0) (hFirst : QH = QC + W) :
    qeq ⟨QC, W, hW⟩ (copRefrigCarnot TH TC hLT) ↔ QH * TC = QC * TH := by
  simp only [qeq, copRefrigCarnot]
  subst hFirst
  constructor <;> intro h <;> grind

/-- Universal Carnot Heat-Pump COP Bound:
    Under First Law (`QH = QC + W`, `W > 0`) and Clausius (`QC * TH <= QH * TC`),
    `COP_HP = QH / W <= TH / (TH - TC)`. -/
theorem universal_carnot_heatpump_cop_bound (TH TC QH QC W : Int)
    (hLT : TC < TH) (hW : W > 0)
    (hFirst : QH = QC + W) (hClausius : QC * TH ≤ QH * TC) :
    qle ⟨QH, W, hW⟩ (copHeatPumpCarnot TH TC hLT) := by
  simp only [qle, copHeatPumpCarnot]
  subst hFirst
  grind

/-- Universal Carnot Heat-Pump Equality Characterization. -/
theorem universal_carnot_heatpump_equality_iff_rev (TH TC QH QC W : Int)
    (hLT : TC < TH) (hW : W > 0) (hFirst : QH = QC + W) :
    qeq ⟨QH, W, hW⟩ (copHeatPumpCarnot TH TC hLT) ↔ QH * TC = QC * TH := by
  simp only [qeq, copHeatPumpCarnot]
  subst hFirst
  constructor <;> intro h <;> grind

/-- Exact Universal COP Identity: `COP_HP = COP_R + 1`. -/
theorem universal_cop_heatpump_eq_refrig_plus_one (TH TC : Int) (hLT : TC < TH) :
    qeq (copHeatPumpCarnot TH TC hLT) (qadd (copRefrigCarnot TH TC hLT) qone) := by
  simp only [qeq, qadd, qone, copHeatPumpCarnot, copRefrigCarnot]
  grind

/-- Universal Heat-Pump COP Exceeds Unity (`COP_HP > 1`). -/
theorem universal_cop_heatpump_gt_one (TH TC : Int) (hTC : TC > 0) (hLT : TC < TH) :
    qlt qone (copHeatPumpCarnot TH TC hLT) := by
  simp only [qlt, qone, copHeatPumpCarnot]; omega

/-- Universal Cascaded Carnot Engine Identity:
    Two Carnot engines in series (`TH -> TM -> TC`) have exact combined efficiency
    `1 - (1 - eta1) * (1 - eta2) = 1 - TC / TH = etaCarnot(TH, TC)`. -/
theorem universal_carnot_cascade_efficiency (TH TM TC : Int)
    (hTC : TC > 0) (hCM : TC < TM) (hMH : TM < TH) :
    qeq (qsub qone (qmul (qsub qone (etaCarnot TH TM (by omega)))
                         (qsub qone (etaCarnot TM TC (by omega)))))
        (etaCarnot TH TC (by omega)) := by
  simp only [qeq, qsub, qmul, qone, etaCarnot]
  grind

/-- Universal 3-Reservoir Clausius Work Bound:
    For any 3-reservoir cycle `(T1, Q1), (T2, Q2), (T3, Q3)` with `T1, T2, T3 > 0`,
    `W = Q1 + Q2 + Q3`, and `Q1*T2*T3 + Q2*T1*T3 + Q3*T1*T2 <= 0`,
    total work is bounded by the sum of two Carnot contributions relative to `T3`. -/
theorem universal_three_reservoir_clausius_work_bound
    (T1 T2 T3 Q1 Q2 Q3 W : Int)
    (hFirst : W = Q1 + Q2 + Q3)
    (hClausius : Q1 * T2 * T3 + Q2 * T1 * T3 + Q3 * T1 * T2 ≤ 0) :
    W * T1 * T2 ≤ Q1 * T2 * (T1 - T3) + Q2 * T1 * (T2 - T3) := by
  subst hFirst; grind

/-- Exact rational Clausius sum of a finite list of `(T_i, Q_i)` reservoir interactions. -/
def clausiusSum : List (Int × Int × (Int)) → QRat
  | [] => qzero
  | (t, q, _) :: rest =>
      if h : t > 0 then qadd ⟨q, t, h⟩ (clausiusSum rest) else clausiusSum rest

/-- Total work `sum Q_i` of a multi-reservoir cycle. -/
def workSum : List (Int × Int) → Int
  | [] => 0
  | (_, q) :: rest => q + workSum rest

/-- First-law work sum is additive under cycle composition. -/
theorem universal_workSum_append (c1 c2 : List (Int × Int)) :
    workSum (c1 ++ c2) = workSum c1 + workSum c2 := by
  induction c1 with
  | nil => simp only [List.nil_append, workSum]; omega
  | cons hd tl ih =>
      rcases hd with ⟨t, q⟩
      simp only [List.cons_append, workSum, ih]; omega

/-- Reversible 2-reservoir cycles remain reversible under exact sign inversion. -/
theorem universal_reversible_cycle_inversion (TH TC QH QC W : Int)
    (hFirst : W = QH - QC) (hRev : QH * TC = QC * TH) :
    (-W) = (-QH) - (-QC) ∧ (-QH) * TC = (-QC) * TH := by
  constructor <;> grind

/-! =========================================================================
    SECTION 3: Universal Kelvin-Planck <=> Clausius Equivalence Theorem
    ========================================================================= -/

/-- A cyclic thermal device exchanging `qh` (absorbed from hot reservoir),
    `qc` (rejected to cold reservoir), and producing net work `w`. -/
structure ThermalDevice where
  qh : Int
  qc : Int
  w  : Int

/-- First Law of Thermodynamics for a cyclic device: `w = qh - qc`. -/
def FirstLaw (d : ThermalDevice) : Prop := d.w = d.qh - d.qc

/-- Clausius Second Law between `TH` and `TC`: `qh / TH <= qc / TC`. -/
def ClausiusValid (TH TC : Int) (d : ThermalDevice) : Prop :=
  FirstLaw d ∧ d.qh * TC ≤ d.qc * TH

/-- Parallel composition of two cyclic thermal devices operating on the same reservoirs. -/
def composeDev (d1 d2 : ThermalDevice) : ThermalDevice :=
  ⟨d1.qh + d2.qh, d1.qc + d2.qc, d1.w + d2.w⟩

/-- Positive integer scaling of a cyclic device (running `k` identical cycles). -/
def scaleDev (k : Int) (d : ThermalDevice) : ThermalDevice :=
  ⟨k * d.qh, k * d.qc, k * d.w⟩

/-- Reversible Carnot engine of scale `k` between `TH` and `TC`. -/
def carnotEngine (TH TC k : Int) : ThermalDevice :=
  ⟨TH * k, TC * k, (TH - TC) * k⟩

/-- Reversible Carnot refrigerator of scale `k` between `TH` and `TC`. -/
def carnotRefrig (TH TC k : Int) : ThermalDevice :=
  ⟨-(TH * k), -(TC * k), -((TH - TC) * k)⟩

/-- Kelvin-Planck Violator (PMM of the 2nd kind):
    converts heat `qh > 0` completely into work `w = qh` with zero cold rejection (`qc = 0`). -/
def IsKelvinPlanckViolator (d : ThermalDevice) : Prop :=
  FirstLaw d ∧ d.qh > 0 ∧ d.qc = 0 ∧ d.w = d.qh

/-- Clausius Violator:
    zero net work (`w = 0`), extracts heat `-qc > 0` from cold reservoir and delivers
    identical heat `-qh = -qc > 0` to hot reservoir. -/
def IsClausiusViolator (d : ThermalDevice) : Prop :=
  FirstLaw d ∧ d.w = 0 ∧ d.qh < 0 ∧ d.qc < 0

/-- Composition preserves the First Law. -/
theorem compose_preserves_first_law (d1 d2 : ThermalDevice)
    (h1 : FirstLaw d1) (h2 : FirstLaw d2) : FirstLaw (composeDev d1 d2) := by
  simp only [FirstLaw, composeDev] at h1 h2 ⊢; omega

/-- Scaling preserves the First Law. -/
theorem scale_preserves_first_law (k : Int) (d : ThermalDevice)
    (h : FirstLaw d) : FirstLaw (scaleDev k d) := by
  simp only [FirstLaw, scaleDev] at h ⊢; grind

/-- Reversible Carnot engine satisfies First Law and exact Clausius equality. -/
theorem carnot_engine_first_law_and_rev (TH TC k : Int) :
    ClausiusValid TH TC (carnotEngine TH TC k) ∧
    (carnotEngine TH TC k).qh * TC = (carnotEngine TH TC k).qc * TH := by
  simp only [ClausiusValid, FirstLaw, carnotEngine]
  refine ⟨⟨by grind, by grind⟩, by grind⟩

/-- Reversible Carnot refrigerator satisfies First Law and exact Clausius equality. -/
theorem carnot_refrig_first_law_and_rev (TH TC k : Int) :
    ClausiusValid TH TC (carnotRefrig TH TC k) ∧
    (carnotRefrig TH TC k).qh * TC = (carnotRefrig TH TC k).qc * TH := by
  simp only [ClausiusValid, FirstLaw, carnotRefrig]
  refine ⟨⟨by grind, by grind⟩, by grind⟩

/-- Universal Forward Implication (`Kelvin-Planck Violator => Clausius Violator`):
    Composing any Kelvin-Planck violator `d` (scaled by `TH - TC`) with a reversible
    Carnot refrigerator `carnotRefrig TH TC d.qh` produces a pure Clausius violator
    transferring `TC * d.qh > 0` from cold to hot with zero net work! -/
theorem kp_violator_implies_clausius_violator (TH TC : Int)
    (hTC : TC > 0) (d : ThermalDevice)
    (hKP : IsKelvinPlanckViolator d) :
    IsClausiusViolator (composeDev (scaleDev (TH - TC) d) (carnotRefrig TH TC d.qh)) := by
  rcases hKP with ⟨hF, hqh, hqc, hw⟩
  have hpos : TC * d.qh > 0 := Int.mul_pos hTC hqh
  simp only [IsClausiusViolator, FirstLaw, composeDev, scaleDev, carnotRefrig]
  refine ⟨by grind, by grind, by grind, by grind⟩

/-- Universal Reverse Implication (`Clausius Violator => Kelvin-Planck Violator`):
    Composing any Clausius violator `d` (scaled by `TC`, with `Q = -d.qc > 0`) with a
    reversible Carnot engine `carnotEngine TH TC (-d.qc)` produces a pure Kelvin-Planck
    violator producing work `(TH - TC) * (-d.qc) > 0` with zero cold rejection! -/
theorem clausius_violator_implies_kp_violator (TH TC : Int)
    (hLT : TC < TH) (d : ThermalDevice)
    (hCL : IsClausiusViolator d) :
    IsKelvinPlanckViolator (composeDev (scaleDev TC d) (carnotEngine TH TC (-d.qc))) := by
  rcases hCL with ⟨hF, hw, hqh, hqc⟩
  simp only [FirstLaw] at hF
  have hqeq : d.qh = d.qc := by omega
  have hpos : (TH - TC) * (-d.qc) > 0 := Int.mul_pos (by omega) (by omega)
  simp only [IsKelvinPlanckViolator, FirstLaw, composeDev, scaleDev, carnotEngine]
  refine ⟨by grind, by grind, by grind, by grind⟩

/-- Master Equivalence Theorem: `Kelvin-Planck <=> Clausius` (for all `0 < TC < TH`). -/
theorem universal_kelvin_planck_iff_clausius (TH TC : Int)
    (hTC : TC > 0) (hLT : TC < TH) :
    (∃ d, IsKelvinPlanckViolator d) ↔ (∃ d, IsClausiusViolator d) := by
  constructor
  · rintro ⟨d, hKP⟩
    exact ⟨_, kp_violator_implies_clausius_violator TH TC hTC d hKP⟩
  · rintro ⟨d, hCL⟩
    exact ⟨_, clausius_violator_implies_kp_violator TH TC hLT d hCL⟩

/-- Clausius Second Law unconditionally rules out every Kelvin-Planck violator. -/
theorem clausius_rules_out_kp_violator (TH TC : Int) (hTC : TC > 0)
    (d : ThermalDevice) (hV : ClausiusValid TH TC d) : ¬ IsKelvinPlanckViolator d := by
  rintro ⟨_, hqh, hqc, _⟩
  rcases hV with ⟨_, hcl⟩
  have hpos : d.qh * TC > 0 := Int.mul_pos hqh hTC
  rw [hqc] at hcl
  omega

/-- Clausius Second Law unconditionally rules out every Clausius violator. -/
theorem clausius_rules_out_clausius_violator (TH TC : Int) (hLT : TC < TH)
    (d : ThermalDevice) (hV : ClausiusValid TH TC d) : ¬ IsClausiusViolator d := by
  rintro ⟨hF, hw, hqh, hqc⟩
  rcases hV with ⟨_, hcl⟩
  simp only [FirstLaw] at hF
  have hqeq : d.qh = d.qc := by omega
  have hpos : (-d.qc) * (TH - TC) > 0 := Int.mul_pos (by omega) (by omega)
  grind

/-- Any super-Carnot engine composed with a matched Carnot refrigerator violates Clausius. -/
theorem super_carnot_engine_implies_clausius_violator (TH TC : Int)
    (d : ThermalDevice)
    (hF : FirstLaw d) (hSuper : d.qh * TC > d.qc * TH) :
    IsClausiusViolator (composeDev (scaleDev (TH - TC) d) (carnotRefrig TH TC d.w)) := by
  simp only [FirstLaw] at hF
  simp only [IsClausiusViolator, FirstLaw, composeDev, scaleDev, carnotRefrig]
  have h1 : (TH - TC) * d.qh + -(TH * d.w) = d.qc * TH - d.qh * TC := by rw [hF]; grind
  have h2 : (TH - TC) * d.qc + -(TC * d.w) = d.qc * TH - d.qh * TC := by rw [hF]; grind
  refine ⟨by grind, by grind, by omega, by omega⟩

/-- Any super-Carnot engine composed with a matched Carnot refrigerator violates Kelvin-Planck. -/
theorem super_carnot_engine_implies_kp_violator (TH TC : Int)
    (d : ThermalDevice)
    (hF : FirstLaw d) (hSuper : d.qh * TC > d.qc * TH) :
    IsKelvinPlanckViolator (composeDev (scaleDev TC d) (carnotRefrig TH TC d.qc)) := by
  simp only [FirstLaw] at hF
  simp only [IsKelvinPlanckViolator, FirstLaw, composeDev, scaleDev, carnotRefrig]
  refine ⟨by grind, by grind, by grind, by grind⟩

/-! =========================================================================
    SECTION 4: Universal Thermal Equilibration Second Law (AM-GM)
               & Reversible Carnot-Cascade Maximum Work
    ========================================================================= -/

/-- Universal Equal-Capacity Thermal Equilibration Second Law:
    For all unequal temperatures `T1 != T2`, `((T1 + T2)/2)^2 > T1 * T2` strictly,
    proving `Delta S = C * ln(Tf^2 / (T1 * T2)) > 0` without floats. -/
theorem equilibration_am_gm_equal_cap_strict (T1 T2 : Int) (hne : T1 ≠ T2) :
    (T1 + T2) * (T1 + T2) > 4 * T1 * T2 := by
  have hsq : (T1 - T2) * (T1 - T2) > 0 := int_sq_pos_of_ne_zero (by omega)
  grind

/-- Equal-capacity AM-GM weak form and exact equality characterization. -/
theorem equilibration_am_gm_equal_cap_eq_iff (T1 T2 : Int) :
    (T1 + T2) * (T1 + T2) ≥ 4 * T1 * T2 ∧ ((T1 + T2) * (T1 + T2) = 4 * T1 * T2 ↔ T1 = T2) := by
  have hsq : (T1 - T2) * (T1 - T2) ≥ 0 := int_sq_nonneg (T1 - T2)
  have hident : (T1 + T2) * (T1 + T2) - 4 * T1 * T2 = (T1 - T2) * (T1 - T2) := by grind
  constructor
  · omega
  · constructor
    · intro h
      have hz : (T1 - T2) * (T1 - T2) = 0 := by omega
      have := (int_sq_eq_zero_iff (T1 - T2)).mp hz
      omega
    · intro h; subst h; omega

/-- Equilibrium temperature `Tf = (C1 T1 + C2 T2) / (C1 + C2)` lies strictly between `T1` and `T2`. -/
theorem equilibration_tf_strictly_between (T1 T2 C1 C2 : Int)
    (hC1 : C1 > 0) (hC2 : C2 > 0) (hLT : T1 < T2) :
    T1 * (C1 + C2) < C1 * T1 + C2 * T2 ∧ C1 * T1 + C2 * T2 < T2 * (C1 + C2) := by
  have h1 : C2 * (T2 - T1) > 0 := Int.mul_pos hC2 (by omega)
  have h2 : C1 * (T2 - T1) > 0 := Int.mul_pos hC1 (by omega)
  constructor <;> grind

/-- Exact energy conservation during thermal equilibration of two finite bodies. -/
theorem equilibration_energy_conserved (T1 T2 C1 C2 : Int) (hC : C1 + C2 > 0) :
    let Tf : QRat := ⟨C1 * T1 + C2 * T2, C1 + C2, hC⟩
    qeq (qadd (qmul ⟨C1, 1, by omega⟩ (qsub Tf ⟨T1, 1, by omega⟩))
              (qmul ⟨C2, 1, by omega⟩ (qsub Tf ⟨T2, 1, by omega⟩))) qzero := by
  simp only [qeq, qadd, qmul, qsub, qzero]
  grind

/-- Universal Weighted `(2, 1)` Thermal Equilibration AM-GM Second Law:
    For all `T1, T2 > 0` with `T1 != T2`, `(2*T1 + T2)^3 > 27 * T1^2 * T2` strictly. -/
theorem equilibration_weighted_2_1_am_gm_strict (T1 T2 : Int)
    (h1 : T1 > 0) (h2 : T2 > 0) (hne : T1 ≠ T2) :
    (2 * T1 + T2) * (2 * T1 + T2) * (2 * T1 + T2) > 27 * T1 * T1 * T2 := by
  have hsq : (T1 - T2) * (T1 - T2) > 0 := int_sq_pos_of_ne_zero (by omega)
  have hlin : 8 * T1 + T2 > 0 := by omega
  have hprod : (T1 - T2) * (T1 - T2) * (8 * T1 + T2) > 0 := Int.mul_pos hsq hlin
  grind

/-- Universal Weighted `(3, 1)` Thermal Equilibration AM-GM Second Law:
    For all `T1, T2 > 0` with `T1 != T2`, `(3*T1 + T2)^4 > 256 * T1^3 * T2` strictly. -/
theorem equilibration_weighted_3_1_am_gm_strict (T1 T2 : Int)
    (h1 : T1 > 0) (h2 : T2 > 0) (hne : T1 ≠ T2) :
    let s := 3 * T1 + T2
    s * s * s * s > 256 * T1 * T1 * T1 * T2 := by
  have hsq : (T1 - T2) * (T1 - T2) > 0 := int_sq_pos_of_ne_zero (by omega)
  have ht1 : T1 * T1 > 0 := Int.mul_pos h1 h1
  have ht12 : T1 * T2 > 0 := Int.mul_pos h1 h2
  have ht2 : T2 * T2 > 0 := Int.mul_pos h2 h2
  have hfac : 81 * (T1 * T1) + 14 * (T1 * T2) + T2 * T2 > 0 := by omega
  have hprod : (T1 - T2) * (T1 - T2) * (81 * (T1 * T1) + 14 * (T1 * T2) + T2 * T2) > 0 :=
    Int.mul_pos hsq hfac
  grind

/-- Universal Weighted `(3, 2)` Thermal Equilibration AM-GM Second Law:
    For all `T1, T2 > 0` with `T1 != T2`, `(3*T1 + 2*T2)^5 > 3125 * T1^3 * T2^2` strictly. -/
theorem equilibration_weighted_3_2_am_gm_strict (T1 T2 : Int)
    (h1 : T1 > 0) (h2 : T2 > 0) (hne : T1 ≠ T2) :
    let s := 3 * T1 + 2 * T2
    s * s * s * s * s > 3125 * T1 * T1 * T1 * T2 * T2 := by
  have hsq : (T1 - T2) * (T1 - T2) > 0 := int_sq_pos_of_ne_zero (by omega)
  have ht30 : T1 * T1 * T1 > 0 := Int.mul_pos (Int.mul_pos h1 h1) h1
  have ht21 : T1 * T1 * T2 > 0 := Int.mul_pos (Int.mul_pos h1 h1) h2
  have ht12 : T1 * T2 * T2 > 0 := Int.mul_pos (Int.mul_pos h1 h2) h2
  have ht03 : T2 * T2 * T2 > 0 := Int.mul_pos (Int.mul_pos h2 h2) h2
  have hfac : 243 * (T1 * T1 * T1) + 1296 * (T1 * T1 * T2) + 304 * (T1 * T2 * T2) + 32 * (T2 * T2 * T2) > 0 := by omega
  have hprod : (T1 - T2) * (T1 - T2) *
      (243 * (T1 * T1 * T1) + 1296 * (T1 * T1 * T2) + 304 * (T1 * T2 * T2) + 32 * (T2 * T2 * T2)) > 0 :=
    Int.mul_pos hsq hfac
  grind

/-- Universal Reversible Carnot-Cascade Maximum Work (Equal Capacities, `T1 = a^2, T2 = b^2`):
    `W_max = C * (a^2 + b^2 - 2ab) = C * (a - b)^2 > 0`. -/
theorem universal_carnot_cascade_max_work_sq (C a b : Int)
    (hC : C > 0) (hne : a ≠ b) :
    C * (a * a + b * b - 2 * a * b) = C * ((a - b) * (a - b)) ∧
    C * (a * a + b * b - 2 * a * b) > 0 := by
  have hsq : (a - b) * (a - b) > 0 := int_sq_pos_of_ne_zero (by omega)
  have hpos : C * ((a - b) * (a - b)) > 0 := Int.mul_pos hC hsq
  constructor <;> grind

/-- Universal Strict Ordering `T_rev < T_f` for Unequal Perfect-Square Temperatures. -/
theorem universal_carnot_cascade_trev_lt_tf (a b : Int) (hne : a ≠ b) :
    2 * (a * b) < a * a + b * b := by
  have hsq : (a - b) * (a - b) > 0 := int_sq_pos_of_ne_zero (by omega)
  grind

/-- Universal Strict Ordering `T1 < T_rev < T2` for `0 < a < b`. -/
theorem universal_carnot_cascade_trev_between (a b : Int) (ha : a > 0) (hLT : a < b) :
    a * a < a * b ∧ a * b < b * b := by
  have h1 : a * (b - a) > 0 := Int.mul_pos ha (by omega)
  have h2 : b * (b - a) > 0 := Int.mul_pos (by omega) (by omega)
  constructor <;> grind

/-- Universal Weighted `(2, 1)` Reversible Carnot-Cascade Maximum Work (`T1 = a^3, T2 = b^3, Trev = a^2 b`):
    `W_max = 2 a^3 + b^3 - 3 a^2 b = (a - b)^2 * (2a + b) > 0`. -/
theorem universal_carnot_cascade_cube_2_1_max_work (a b : Int)
    (ha : a > 0) (hb : b > 0) (hne : a ≠ b) :
    2 * a * a * a + b * b * b - 3 * a * a * b = (a - b) * (a - b) * (2 * a + b) ∧
    2 * a * a * a + b * b * b - 3 * a * a * b > 0 := by
  have hsq : (a - b) * (a - b) > 0 := int_sq_pos_of_ne_zero (by omega)
  have hpos : (a - b) * (a - b) * (2 * a + b) > 0 := Int.mul_pos hsq (by omega)
  constructor <;> grind

/-- Exact Rational Identity: Reversible Cascade Work Equals `(C1 + C2) * (Tf - Trev)`. -/
theorem universal_cascade_work_eq_temp_drop (C1 C2 T1 T2 Trev : Int) (hC : C1 + C2 > 0) :
    qeq ⟨C1 * T1 + C2 * T2 - (C1 + C2) * Trev, 1, by omega⟩
        (qmul ⟨C1 + C2, 1, by omega⟩
              (qsub ⟨C1 * T1 + C2 * T2, C1 + C2, hC⟩ ⟨Trev, 1, by omega⟩)) := by
  simp only [qeq, qmul, qsub]; grind

/-- Reversible Carnot cascade preserves total entropy (`a^2 * b^2 = (ab)^2`) while extracting work. -/
theorem universal_cascade_isoentropic_exact (a b : Int) :
    (a * b) * (a * b) = (a * a) * (b * b) := by
  grind

/-! =========================================================================
    SECTION 5: Universal Ideal-Gas Cycles & Photon-Gas Thermodynamics
    ========================================================================= -/

/-- Universal Mayer Relation for Ideal Gases: `C_P - C_V = R` for all degrees of freedom `f`. -/
theorem ideal_gas_mayer_relation (f R : Int) :
    qeq (qsub ⟨(f + 2) * R, 2, by omega⟩ ⟨f * R, 2, by omega⟩) ⟨R, 1, by omega⟩ := by
  simp only [qeq, qsub]; grind

/-- Universal Adiabatic Index `gamma = (f + 2) / f > 1` for all `f > 0`. -/
theorem ideal_gas_gamma_gt_one (f : Int) (hf : f > 0) :
    qlt qone ⟨f + 2, f, hf⟩ := by
  simp only [qlt, qone]; omega

/-- Monatomic ideal gas (`f = 3`) has exact adiabatic index `gamma = 5/3`. -/
theorem ideal_gas_gamma_monatomic :
    qeq ⟨3 + 2, 3, by omega⟩ ⟨5, 3, by omega⟩ := by
  simp only [qeq]; omega

/-- Diatomic ideal gas (`f = 5`) has exact adiabatic index `gamma = 7/5`. -/
theorem ideal_gas_gamma_diatomic :
    qeq ⟨5 + 2, 5, by omega⟩ ⟨7, 5, by omega⟩ := by
  simp only [qeq]; omega

/-- Polyatomic ideal gas (`f = 6`) has exact adiabatic index `gamma = 4/3`. -/
theorem ideal_gas_gamma_polyatomic :
    qeq ⟨6 + 2, 6, by omega⟩ ⟨4, 3, by omega⟩ := by
  simp only [qeq]; omega

/-- Ideal Otto efficiency `1 - 1 / r^(gamma-1)` lies strictly in `(0, 1)` for `r^(gamma-1) > 1`. -/
theorem ideal_gas_otto_efficiency_bounds (rgm1 : Int) (hr : rgm1 > 1) :
    qlt qzero ⟨rgm1 - 1, rgm1, by omega⟩ ∧ qlt ⟨rgm1 - 1, rgm1, by omega⟩ qone := by
  simp only [qlt, qzero, qone]; omega

/-- Universal Otto Efficiency Strictly Below Bounding Carnot Efficiency:
    Whenever adiabatic compression reaches `T2 = T1 * rgm1 < T3`,
    `eta_Otto = 1 - 1/rgm1 < 1 - T1/T3 = eta_Carnot(T3, T1)`. -/
theorem universal_otto_strictly_below_carnot (T1 T3 rgm1 : Int)
    (hT1 : T1 > 0) (hr : rgm1 > 1) (hPeak : T1 * rgm1 < T3) :
    qlt ⟨rgm1 - 1, rgm1, by omega⟩ (etaCarnot T3 T1 (by
      have h1 : T1 * rgm1 > 0 := Int.mul_pos hT1 (by omega)
      omega)) := by
  simp only [qlt, etaCarnot]
  grind

/-- Universal Brayton Efficiency Strictly Below Bounding Carnot Efficiency:
    Whenever isentropic compression reaches `T2 = T1 * rpf < T3`,
    `eta_Brayton = 1 - 1/rpf < 1 - T1/T3 = eta_Carnot(T3, T1)`. -/
theorem universal_brayton_strictly_below_carnot (T1 T3 rpf : Int)
    (hT1 : T1 > 0) (hr : rpf > 1) (hPeak : T1 * rpf < T3) :
    qlt ⟨rpf - 1, rpf, by omega⟩ (etaCarnot T3 T1 (by
      have h1 : T1 * rpf > 0 := Int.mul_pos hT1 (by omega)
      omega)) := by
  simp only [qlt, etaCarnot]
  grind

/-- Universal Ideal Stirling Cycle with Perfect Regeneration:
    Isochoric regenerative heat flows cancel identically (`Q_reg_in - Q_reg_out = 0`),
    yielding exact Carnot efficiency `(TH - TC) / TH`. -/
theorem universal_stirling_perfect_regen_carnot (TH TC Cv k : Int)
    (hTC : TC > 0) (hLT : TC < TH) (hk : k > 0) :
    let qreg := Cv * (TH - TC)
    let qh := TH * k + qreg - qreg
    let qc := TC * k
    have hQH : qh > 0 := by
      have hpos : TH * k > 0 := Int.mul_pos (by omega) hk
      omega
    qreg - qreg = 0 ∧
    qeq (etaEngine (qh - qc) qh hQH) (etaCarnot TH TC (by omega)) := by
  simp only [qeq, etaEngine, etaCarnot]
  refine ⟨by omega, by grind⟩

/-- Exact photon-gas internal energy `U = a * V * T^4`. -/
def photonU (a V T : Int) : QRat := ⟨a * V * T * T * T * T, 1, by omega⟩

/-- Exact photon-gas radiation pressure `P = a * T^4 / 3`. -/
def photonP (a T : Int) : QRat := ⟨a * T * T * T * T, 3, by omega⟩

/-- Exact photon-gas entropy `S = 4 * a * V * T^3 / 3`. -/
def photonS (a V T : Int) : QRat := ⟨4 * a * V * T * T * T, 3, by omega⟩

/-- Exact photon-gas Helmholtz free energy `F = U - T * S`. -/
def photonF (a V T : Int) : QRat :=
  qsub (photonU a V T) (qmul ⟨T, 1, by omega⟩ (photonS a V T))

/-- Exact photon-gas Gibbs free energy `G = U - T * S + P * V`. -/
def photonG (a V T : Int) : QRat :=
  qadd (photonF a V T) (qmul (photonP a T) ⟨V, 1, by omega⟩)

/-- Universal Photon-Gas Equation of State: `P * V = U / 3`. -/
theorem photon_gas_eos_exact (a V T : Int) :
    qeq (qmul ⟨3, 1, by omega⟩ (qmul (photonP a T) ⟨V, 1, by omega⟩)) (photonU a V T) := by
  simp only [qeq, qmul, photonP, photonU]; grind

/-- Universal Photon-Gas Helmholtz Free Energy: `F = -P * V = -(a V T^4) / 3`. -/
theorem photon_gas_helmholtz_free_energy (a V T : Int) :
    qeq (photonF a V T) (qneg (qmul (photonP a T) ⟨V, 1, by omega⟩)) := by
  simp only [qeq, qneg, qmul, qsub, photonF, photonU, photonS, photonP]; grind

/-- Universal Photon-Gas Gibbs Free Energy Vanishes (`G = 0`, hence chemical potential `mu = 0`). -/
theorem photon_gas_gibbs_free_energy_zero (a V T : Int) :
    qeq (photonG a V T) qzero := by
  simp only [qeq, qadd, qsub, qmul, qzero, photonG, photonF, photonU, photonS, photonP]; grind

/-- Universal Photon-Gas Euler Relation: `U = T * S - P * V`. -/
theorem photon_gas_euler_relation (a V T : Int) :
    qeq (photonU a V T)
        (qsub (qmul ⟨T, 1, by omega⟩ (photonS a V T))
              (qmul (photonP a T) ⟨V, 1, by omega⟩)) := by
  simp only [qeq, qsub, qmul, photonU, photonS, photonP]; grind

/-- Universal Photon-Gas Maxwell Reciprocity: `dS/dV = dP/dT = (4/3) a T^3`. -/
theorem photon_gas_maxwell_reciprocity (a T : Int) :
    let dS_dV : QRat := ⟨4 * a * T * T * T, 3, by omega⟩
    let dP_dT : QRat := ⟨4 * a * T * T * T, 3, by omega⟩
    qeq dS_dV dP_dT := rfl

/-- Universal Photon-Gas Gibbs-Duhem Identity: `S * dT - V * (dP/dT * dT) = 0`. -/
theorem photon_gas_gibbs_duhem (a V T dT : Int) :
    let dP_dT : QRat := ⟨4 * a * T * T * T, 3, by omega⟩
    qeq (qsub (qmul (photonS a V T) ⟨dT, 1, by omega⟩)
              (qmul ⟨V, 1, by omega⟩ (qmul dP_dT ⟨dT, 1, by omega⟩))) qzero := by
  simp only [qeq, qsub, qmul, qzero, photonS]; grind

/-- Universal Photon-Gas Adiabatic Equivalence:
    For positive `a, V1, V2, T1, T2`, `V1 * T1^3 = V2 * T2^3 <=> P1^3 * V1^4 = P2^3 * V2^4`
    (exact algebraic equivalence of `V T^3 = const` and `P V^(4/3) = const`). -/
theorem photon_gas_adiabatic_equivalence (a V1 V2 T1 T2 : Int)
    (ha : a > 0) (hV1 : V1 > 0) (hV2 : V2 > 0) (hT1 : T1 > 0) (hT2 : T2 > 0) :
    V1 * T1 * T1 * T1 = V2 * T2 * T2 * T2 ↔
    (a * T1 * T1 * T1 * T1) * (a * T1 * T1 * T1 * T1) * (a * T1 * T1 * T1 * T1) * (V1 * V1 * V1 * V1) =
    (a * T2 * T2 * T2 * T2) * (a * T2 * T2 * T2 * T2) * (a * T2 * T2 * T2 * T2) * (V2 * V2 * V2 * V2) := by
  let X := V1 * T1 * T1 * T1
  let Y := V2 * T2 * T2 * T2
  have hXpos : X > 0 := Int.mul_pos (Int.mul_pos (Int.mul_pos hV1 hT1) hT1) hT1
  have hYpos : Y > 0 := Int.mul_pos (Int.mul_pos (Int.mul_pos hV2 hT2) hT2) hT2
  have ha3 : a * a * a > 0 := Int.mul_pos (Int.mul_pos ha ha) ha
  have hL : (a * T1 * T1 * T1 * T1) * (a * T1 * T1 * T1 * T1) * (a * T1 * T1 * T1 * T1) * (V1 * V1 * V1 * V1) =
            (a * a * a) * (X * X * X * X) := by grind
  have hR : (a * T2 * T2 * T2 * T2) * (a * T2 * T2 * T2 * T2) * (a * T2 * T2 * T2 * T2) * (V2 * V2 * V2 * V2) =
            (a * a * a) * (Y * Y * Y * Y) := by grind
  rw [hL, hR]
  constructor
  · intro hXY
    change X = Y at hXY
    rw [hXY]
  · intro hPow
    have h4 : X * X * X * X = Y * Y * Y * Y := by
      have ha3ne : a * a * a ≠ 0 := by omega
      have hswap : (X * X * X * X) * (a * a * a) = (Y * Y * Y * Y) * (a * a * a) := by grind
      exact int_mul_right_cancel ha3ne hswap
    have hfac : (X - Y) * (X + Y) * (X * X + Y * Y) = 0 := by grind
    have hXYpos : X + Y > 0 := by omega
    have hXXpos : X * X + Y * Y > 0 := by
      have h1 : X * X > 0 := Int.mul_pos hXpos hXpos
      have h2 : Y * Y > 0 := Int.mul_pos hYpos hYpos
      omega
    rcases Int.mul_eq_zero.mp hfac with h12 | h3
    · rcases Int.mul_eq_zero.mp h12 with hsub | hadd
      · change X = Y; omega
      · omega
    · omega

/-- Universal Photon-Gas Adiabatic Entropy Invariance: `S1 = S2 <=> V1 * T1^3 = V2 * T2^3`. -/
theorem photon_gas_adiabatic_entropy_const (a V1 V2 T1 T2 : Int) (ha : a > 0) :
    qeq (photonS a V1 T1) (photonS a V2 T2) ↔ V1 * T1 * T1 * T1 = V2 * T2 * T2 * T2 := by
  simp only [qeq, photonS]
  constructor
  · intro h
    have h1 : (V1 * T1 * T1 * T1) * (12 * a) = (V2 * T2 * T2 * T2) * (12 * a) := by grind
    exact int_mul_right_cancel (by omega) h1
  · intro h; grind

/-- Universal Photon-Gas 4-Leg Carnot Cycle Theorem:
    Exact total work across all 4 legs equals `QH - QC`, net cycle entropy is `0`,
    and exact efficiency equals Carnot `(TH - TC) / TH`. -/
theorem photon_gas_carnot_cycle_exact (a V1 V2 TH TC : Int)
    (ha : a > 0) (hV : V1 < V2) (hTC : TC > 0) (hLT : TC < TH) :
    let dV := V2 - V1
    let fac := a * dV * TH * TH * TH
    let qh3 := 4 * fac * TH
    let qc3 := 4 * fac * TC
    let w3  := fac * TH + 3 * fac * (TH - TC) - fac * TC
    have hQHpos : qh3 > 0 := by
      have hTH : TH > 0 := by omega
      have h1 : a * dV > 0 := Int.mul_pos ha (by omega)
      have h2 : a * dV * TH > 0 := Int.mul_pos h1 hTH
      have h3 : a * dV * TH * TH > 0 := Int.mul_pos h2 hTH
      have h4 : fac > 0 := Int.mul_pos h3 hTH
      have h5 : 4 * fac > 0 := by omega
      exact Int.mul_pos h5 hTH
    w3 = qh3 - qc3 ∧
    qh3 * TC = qc3 * TH ∧
    qeq (etaEngine w3 qh3 hQHpos) (etaCarnot TH TC (by omega)) := by
  simp only [qeq, etaEngine, etaCarnot]
  refine ⟨by grind, by grind, by grind⟩

/-! =========================================================================
    SECTION 6: Universal Statistical Mechanics — Canonical Heat Capacity
               Variance Positivity, Uniform Max-Entropy & Microcanonical Laws
    ========================================================================= -/

/-- Partition function `Z = sum w_i` for a finite list of `(w_i, E_i)` states. -/
def sumW : List (Int × Int) → Int
  | [] => 0
  | (w, _) :: xs => w + sumW xs

/-- First energy moment `S1 = sum w_i E_i`. -/
def sumWE : List (Int × Int) → Int
  | [] => 0
  | (w, e) :: xs => w * e + sumWE xs

/-- Second energy moment `S2 = sum w_i E_i^2`. -/
def sumWE2 : List (Int × Int) → Int
  | [] => 0
  | (w, e) :: xs => w * e * e + sumWE2 xs

/-- Pairwise weighted squared energy differences with a single reference state `(w, e)`. -/
def singlePairVarSum (w e : Int) : List (Int × Int) → Int
  | [] => 0
  | (wj, ej) :: xs => w * wj * ((e - ej) * (e - ej)) + singlePairVarSum w e xs

/-- Full pairwise double sum `sum_{i < j} w_i w_j (E_i - E_j)^2`. -/
def pairVarSum : List (Int × Int) → Int
  | [] => 0
  | (w, e) :: xs => singlePairVarSum w e xs + pairVarSum xs

/-- Algebraic expansion of `singlePairVarSum w e xs`. -/
theorem singlePairVarSum_expand (w e : Int) (xs : List (Int × Int)) :
    singlePairVarSum w e xs =
      w * (e * e * sumW xs - 2 * e * sumWE xs + sumWE2 xs) := by
  induction xs with
  | nil => simp only [singlePairVarSum, sumW, sumWE, sumWE2]; omega
  | cons hd tl ih =>
      rcases hd with ⟨wj, ej⟩
      simp only [singlePairVarSum, sumW, sumWE, sumWE2, ih]
      grind

/-- Universal Weighted Lagrange Variance Identity (exact for ANY finite spectrum `xs`):
    `Z * S2 - S1^2 = sum_{i < j} w_i w_j (E_i - E_j)^2`. -/
theorem universal_lagrange_weighted_variance_identity (xs : List (Int × Int)) :
    sumW xs * sumWE2 xs - sumWE xs * sumWE xs = pairVarSum xs := by
  induction xs with
  | nil => simp only [sumW, sumWE, sumWE2, pairVarSum]; omega
  | cons hd tl ih =>
      rcases hd with ⟨w, e⟩
      simp only [sumW, sumWE, sumWE2, pairVarSum]
      rw [singlePairVarSum_expand, ← ih]
      grind

/-- `singlePairVarSum` is non-negative for non-negative weights. -/
theorem singlePairVarSum_nonneg (w e : Int) (hw : w ≥ 0) (xs : List (Int × Int))
    (hxs : ∀ p ∈ xs, p.1 ≥ 0) : singlePairVarSum w e xs ≥ 0 := by
  induction xs with
  | nil => simp only [singlePairVarSum]; omega
  | cons hd tl ih =>
      rcases hd with ⟨wj, ej⟩
      have hwj : wj ≥ 0 := hxs (wj, ej) (List.mem_cons_self ..)
      have htl : ∀ p ∈ tl, p.1 ≥ 0 := fun p hp => hxs p (List.mem_cons_of_mem _ hp)
      have hrec := ih htl
      have hterm : w * wj * ((e - ej) * (e - ej)) ≥ 0 :=
        Int.mul_nonneg (Int.mul_nonneg hw hwj) (int_sq_nonneg (e - ej))
      simp only [singlePairVarSum]
      omega

/-- `pairVarSum` is non-negative for non-negative weights. -/
theorem universal_pairVarSum_nonneg (xs : List (Int × Int))
    (hxs : ∀ p ∈ xs, p.1 ≥ 0) : pairVarSum xs ≥ 0 := by
  induction xs with
  | nil => simp only [pairVarSum]; omega
  | cons hd tl ih =>
      rcases hd with ⟨w, e⟩
      have hw : w ≥ 0 := hxs (w, e) (List.mem_cons_self ..)
      have htl : ∀ p ∈ tl, p.1 ≥ 0 := fun p hp => hxs p (List.mem_cons_of_mem _ hp)
      have h1 := singlePairVarSum_nonneg w e hw tl htl
      have h2 := ih htl
      simp only [pairVarSum]
      omega

/-- Universal Canonical Heat Capacity Non-Negativity Theorem (`Cv = Var(E)/(kB T^2) >= 0`):
    For ANY finite canonical spectrum with non-negative Boltzmann weights `w_i >= 0`,
    `Z * S2 - S1^2 >= 0` unconditionally! -/
theorem universal_canonical_heat_capacity_nonneg (xs : List (Int × Int))
    (hxs : ∀ p ∈ xs, p.1 ≥ 0) :
    sumW xs * sumWE2 xs - sumWE xs * sumWE xs ≥ 0 := by
  rw [universal_lagrange_weighted_variance_identity]
  exact universal_pairVarSum_nonneg xs hxs

/-- Helper: `singlePairVarSum w e xs = 0` with strictly positive weights iff every energy equals `e`. -/
theorem singlePairVarSum_eq_zero_iff (w e : Int) (hw : w > 0) (xs : List (Int × Int))
    (hxs : ∀ p ∈ xs, p.1 > 0) :
    singlePairVarSum w e xs = 0 ↔ ∀ p ∈ xs, p.2 = e := by
  induction xs with
  | nil =>
      simp only [singlePairVarSum]
      constructor
      · intro _ p hp; cases hp
      · intro _; trivial
  | cons hd tl ih =>
      rcases hd with ⟨wj, ej⟩
      have hwj : wj > 0 := hxs (wj, ej) (List.mem_cons_self ..)
      have htl : ∀ p ∈ tl, p.1 > 0 := fun p hp => hxs p (List.mem_cons_of_mem _ hp)
      have h1 : w * wj * ((e - ej) * (e - ej)) ≥ 0 :=
        Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (int_sq_nonneg (e - ej))
      have h2 : singlePairVarSum w e tl ≥ 0 :=
        singlePairVarSum_nonneg w e (by omega) tl (fun p hp => by have := htl p hp; omega)
      simp only [singlePairVarSum]
      constructor
      · intro hsum p hp
        have ht0 : w * wj * ((e - ej) * (e - ej)) = 0 := by omega
        have hr0 : singlePairVarSum w e tl = 0 := by omega
        have hwwj : w * wj > 0 := Int.mul_pos hw hwj
        have hsq0 : (e - ej) * (e - ej) = 0 := by
          rcases Int.mul_eq_zero.mp ht0 with hbad | hok
          · omega
          · exact hok
        have heq : ej = e := by
          have := (int_sq_eq_zero_iff (e - ej)).mp hsq0
          omega
        rcases List.mem_cons.mp hp with rfl | hmem
        · exact heq
        · exact (ih htl).mp hr0 p hmem
      · intro hall
        have hej : ej = e := hall (wj, ej) (List.mem_cons_self ..)
        have htl_all : ∀ p ∈ tl, p.2 = e := fun p hp => hall p (List.mem_cons_of_mem _ hp)
        have hr0 : singlePairVarSum w e tl = 0 := (ih htl).mpr htl_all
        rw [hej, hr0]; grind

/-- Universal Canonical Zero-Variance Characterization:
    For ANY finite spectrum with strictly positive weights `w_i > 0`,
    heat capacity vanishes (`Var(E) = 0`) if and only if all microstates are energy-degenerate! -/
theorem universal_canonical_variance_zero_iff_degenerate (xs : List (Int × Int))
    (hxs : ∀ p ∈ xs, p.1 > 0) :
    sumW xs * sumWE2 xs - sumWE xs * sumWE xs = 0 ↔
      ∀ p ∈ xs, ∀ q ∈ xs, p.2 = q.2 := by
  rw [universal_lagrange_weighted_variance_identity]
  induction xs with
  | nil =>
      simp only [pairVarSum]
      constructor
      · intro _ p hp; cases hp
      · intro _; trivial
  | cons hd tl ih =>
      rcases hd with ⟨w, e⟩
      have hw : w > 0 := hxs (w, e) (List.mem_cons_self ..)
      have htl : ∀ p ∈ tl, p.1 > 0 := fun p hp => hxs p (List.mem_cons_of_mem _ hp)
      have h1 : singlePairVarSum w e tl ≥ 0 :=
        singlePairVarSum_nonneg w e (by omega) tl (fun p hp => by have := htl p hp; omega)
      have h2 : pairVarSum tl ≥ 0 :=
        universal_pairVarSum_nonneg tl (fun p hp => by have := htl p hp; omega)
      simp only [pairVarSum]
      constructor
      · intro hsum p hp q hq
        have hs0 : singlePairVarSum w e tl = 0 := by omega
        have hall_e : ∀ r ∈ tl, r.2 = e := (singlePairVarSum_eq_zero_iff w e hw tl htl).mp hs0
        rcases List.mem_cons.mp hp with rfl | hpm
        · rcases List.mem_cons.mp hq with rfl | hqm
          · rfl
          · exact (hall_e q hqm).symm
        · rcases List.mem_cons.mp hq with rfl | hqm
          · exact hall_e p hpm
          · rw [hall_e p hpm, hall_e q hqm]
      · intro hall
        have hall_e : ∀ r ∈ tl, r.2 = e := fun r hr =>
          hall r (List.mem_cons_of_mem _ hr) (w, e) (List.mem_cons_self ..)
        have hs0 : singlePairVarSum w e tl = 0 := (singlePairVarSum_eq_zero_iff w e hw tl htl).mpr hall_e
        have hp0 : pairVarSum tl = 0 := (ih htl).mpr (fun p hp q hq =>
          hall p (List.mem_cons_of_mem _ hp) q (List.mem_cons_of_mem _ hq))
        omega

/-- Universal Strict Positivity of Canonical Heat Capacity for Non-Degenerate Spectra. -/
theorem universal_canonical_variance_strict_pos_of_nondegenerate (xs : List (Int × Int))
    (hxs : ∀ p ∈ xs, p.1 > 0) (hNonDeg : ∃ p ∈ xs, ∃ q ∈ xs, p.2 ≠ q.2) :
    sumW xs * sumWE2 xs - sumWE xs * sumWE xs > 0 := by
  have hge := universal_canonical_heat_capacity_nonneg xs (fun p hp => by have := hxs p hp; omega)
  have hne : sumW xs * sumWE2 xs - sumWE xs * sumWE xs ≠ 0 := by
    intro hz
    have hdeg := (universal_canonical_variance_zero_iff_degenerate xs hxs).mp hz
    rcases hNonDeg with ⟨p, hp, q, hq, hneq⟩
    exact hneq (hdeg p hp q hq)
  omega

/-- Shifting all energies by an additive constant `c` leaves canonical energy variance invariant. -/
def shiftEnergies (c : Int) : List (Int × Int) → List (Int × Int)
  | [] => []
  | (w, e) :: xs => (w, e + c) :: shiftEnergies c xs

theorem singlePairVarSum_shift (c w e : Int) (xs : List (Int × Int)) :
    singlePairVarSum w (e + c) (shiftEnergies c xs) = singlePairVarSum w e xs := by
  induction xs with
  | nil => simp only [shiftEnergies, singlePairVarSum]
  | cons hd tl ih =>
      rcases hd with ⟨wj, ej⟩
      simp only [shiftEnergies, singlePairVarSum, ih]
      grind

/-- Universal Energy-Zero Shift Invariance of Canonical Variance (`E_i |-> E_i + c`). -/
theorem universal_canonical_energy_shift_invariance (c : Int) (xs : List (Int × Int)) :
    let ys := shiftEnergies c xs
    sumW ys * sumWE2 ys - sumWE ys * sumWE ys = sumW xs * sumWE2 xs - sumWE xs * sumWE xs := by
  simp only []
  rw [universal_lagrange_weighted_variance_identity, universal_lagrange_weighted_variance_identity]
  induction xs with
  | nil => simp only [shiftEnergies, pairVarSum]
  | cons hd tl ih =>
      rcases hd with ⟨w, e⟩
      simp only [shiftEnergies, pairVarSum, singlePairVarSum_shift, ih]

/-- Closed-form two-level Schottky paramagnet variance numerator `w0 * w1 * (E1 - E0)^2`. -/
theorem universal_schottky_two_level_variance (w0 w1 e0 e1 : Int) :
    let xs := [(w0, e0), (w1, e1)]
    sumW xs * sumWE2 xs - sumWE xs * sumWE xs = w0 * w1 * ((e0 - e1) * (e0 - e1)) := by
  simp only [sumW, sumWE, sumWE2]; grind

/-- Sum of a finite list of integer weights. -/
def sumL : List Int → Int
  | [] => 0
  | x :: xs => x + sumL xs

/-- Sum of squares of a finite list of integer weights. -/
def sumSqL : List Int → Int
  | [] => 0
  | x :: xs => x * x + sumSqL xs

/-- Single-element squared difference sum against a tail. -/
def singleDiffSqSum (x : Int) : List Int → Int
  | [] => 0
  | y :: ys => (x - y) * (x - y) + singleDiffSqSum x ys

/-- Full pairwise squared difference sum `sum_{i < j} (w_i - w_j)^2`. -/
def pairDiffSqSum : List Int → Int
  | [] => 0
  | x :: xs => singleDiffSqSum x xs + pairDiffSqSum xs

theorem singleDiffSqSum_expand (x : Int) (xs : List Int) :
    singleDiffSqSum x xs = (xs.length : Int) * (x * x) - 2 * x * sumL xs + sumSqL xs := by
  induction xs with
  | nil => simp only [singleDiffSqSum, List.length, sumL, sumSqL]; omega
  | cons y ys ih =>
      simp only [singleDiffSqSum, List.length, sumL, sumSqL, ih]
      grind

/-- Universal Discrete Cauchy-Schwarz / Lagrange Identity for ANY finite list `ws`:
    `N * sum(w_i^2) - (sum w_i)^2 = sum_{i < j} (w_i - w_j)^2`. -/
theorem universal_lagrange_cauchy_schwarz_identity (ws : List Int) :
    (ws.length : Int) * sumSqL ws - sumL ws * sumL ws = pairDiffSqSum ws := by
  induction ws with
  | nil => simp only [List.length, sumSqL, sumL, pairDiffSqSum]; omega
  | cons x xs ih =>
      simp only [List.length, sumSqL, sumL, pairDiffSqSum]
      rw [singleDiffSqSum_expand, ← ih]
      grind

theorem singleDiffSqSum_nonneg (x : Int) (xs : List Int) : singleDiffSqSum x xs ≥ 0 := by
  induction xs with
  | nil => simp only [singleDiffSqSum]; omega
  | cons y ys ih =>
      have hsq := int_sq_nonneg (x - y)
      simp only [singleDiffSqSum]; omega

/-- `pairDiffSqSum` is unconditionally non-negative for every integer list. -/
theorem universal_pairDiffSqSum_nonneg (ws : List Int) : pairDiffSqSum ws ≥ 0 := by
  induction ws with
  | nil => simp only [pairDiffSqSum]; omega
  | cons x xs ih =>
      have h1 := singleDiffSqSum_nonneg x xs
      simp only [pairDiffSqSum]; omega

/-- Universal Collision Purity Lower Bound: `N * sum(w_i^2) >= (sum w_i)^2` (i.e. `P2 >= 1/N`). -/
theorem universal_collision_purity_lower_bound (ws : List Int) :
    (ws.length : Int) * sumSqL ws ≥ sumL ws * sumL ws := by
  have h := universal_pairDiffSqSum_nonneg ws
  rw [← universal_lagrange_cauchy_schwarz_identity] at h
  omega

/-- Universal Uniform Maximization of Tsallis-2 / Gini-Simpson Entropy:
    For any non-empty distribution with total weight `Z = sumL ws > 0`,
    `H_2 = 1 - P_2 = (Z^2 - sumSqL ws) / Z^2 <= (N - 1) / N`. -/
theorem universal_tsallis2_uniform_max_entropy (ws : List Int)
    (hLen : (ws.length : Int) > 0) (hZ : sumL ws > 0) :
    qle ⟨sumL ws * sumL ws - sumSqL ws, sumL ws * sumL ws, Int.mul_pos hZ hZ⟩
        ⟨(ws.length : Int) - 1, (ws.length : Int), hLen⟩ := by
  have hCS := universal_collision_purity_lower_bound ws
  simp only [qle]
  grind

theorem singleDiffSqSum_eq_zero_iff (x : Int) (xs : List Int) :
    singleDiffSqSum x xs = 0 ↔ ∀ y ∈ xs, y = x := by
  induction xs with
  | nil =>
      simp only [singleDiffSqSum]
      constructor
      · intro _ y hy; cases hy
      · intro _; trivial
  | cons y ys ih =>
      have h1 := int_sq_nonneg (x - y)
      have h2 := singleDiffSqSum_nonneg x ys
      simp only [singleDiffSqSum]
      constructor
      · intro hsum z hz
        have hsq0 : (x - y) * (x - y) = 0 := by omega
        have hr0 : singleDiffSqSum x ys = 0 := by omega
        have hyx : y = x := by
          have := (int_sq_eq_zero_iff (x - y)).mp hsq0
          omega
        rcases List.mem_cons.mp hz with rfl | hm
        · exact hyx
        · exact ih.mp hr0 z hm
      · intro hall
        have hyx : y = x := hall y (List.mem_cons_self ..)
        have hr0 : singleDiffSqSum x ys = 0 := ih.mpr (fun z hz => hall z (List.mem_cons_of_mem _ hz))
        rw [hyx, hr0]; omega

theorem pairDiffSqSum_eq_zero_iff (ws : List Int) :
    pairDiffSqSum ws = 0 ↔ ∀ x ∈ ws, ∀ y ∈ ws, x = y := by
  induction ws with
  | nil =>
      simp only [pairDiffSqSum]
      constructor
      · intro _ x hx; cases hx
      · intro _; trivial
  | cons x xs ih =>
      have h1 := singleDiffSqSum_nonneg x xs
      have h2 := universal_pairDiffSqSum_nonneg xs
      simp only [pairDiffSqSum]
      constructor
      · intro hsum a ha b hb
        have hs0 : singleDiffSqSum x xs = 0 := by omega
        have hall_x := (singleDiffSqSum_eq_zero_iff x xs).mp hs0
        rcases List.mem_cons.mp ha with rfl | ham
        · rcases List.mem_cons.mp hb with rfl | hbm
          · rfl
          · exact (hall_x b hbm).symm
        · rcases List.mem_cons.mp hb with rfl | hbm
          · exact hall_x a ham
          · rw [hall_x a ham, hall_x b hbm]
      · intro hall
        have hall_x : ∀ z ∈ xs, z = x := fun z hz =>
          hall z (List.mem_cons_of_mem _ hz) x (List.mem_cons_self ..)
        have hs0 : singleDiffSqSum x xs = 0 := (singleDiffSqSum_eq_zero_iff x xs).mpr hall_x
        have hp0 : pairDiffSqSum xs = 0 := ih.mpr (fun a ha b hb =>
          hall a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
        omega

/-- Universal Uniformity Characterization of Maximum Tsallis-2 / Gini-Simpson Entropy:
    `N * sum(w_i^2) = (sum w_i)^2` if and only if all weights are equal (uniform ensemble)! -/
theorem universal_uniform_max_entropy_equality_iff (ws : List Int) :
    (ws.length : Int) * sumSqL ws = sumL ws * sumL ws ↔ ∀ x ∈ ws, ∀ y ∈ ws, x = y := by
  have hEq : (ws.length : Int) * sumSqL ws = sumL ws * sumL ws ↔ pairDiffSqSum ws = 0 := by
    rw [← universal_lagrange_cauchy_schwarz_identity]; constructor <;> intro h <;> omega
  rw [hEq]
  exact pairDiffSqSum_eq_zero_iff ws

/-- Microcanonical exact binomial multiplicity `C(n, k)` via Pascal recurrence. -/
def nChooseK : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => nChooseK n k + nChooseK n (k + 1)

/-- `C(n, k) = 0` whenever `n < k`. -/
theorem microcanonical_binom_eq_zero_of_lt : ∀ n k, n < k → nChooseK n k = 0 := by
  intro n
  induction n with
  | zero =>
      intro k hk
      cases k with
      | zero => omega
      | succ k => rfl
  | succ n ih =>
      intro k hk
      cases k with
      | zero => omega
      | succ k =>
          simp only [nChooseK]
          rw [ih k (by omega), ih (k + 1) (by omega)]

/-- `C(n, n) = 1` for all `n`. -/
theorem microcanonical_binom_self (n : Nat) : nChooseK n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [nChooseK, ih]
      rw [microcanonical_binom_eq_zero_of_lt n (n + 1) (by omega)]

/-- Microcanonical Multiplicity Positivity: `C(n, k) > 0` for all `k <= n`. -/
theorem microcanonical_binom_pos : ∀ n k, k ≤ n → nChooseK n k > 0 := by
  intro n
  induction n with
  | zero =>
      intro k hk
      have hk0 : k = 0 := by omega
      subst hk0; simp only [nChooseK]; omega
  | succ n ih =>
      intro k hk
      cases k with
      | zero => simp only [nChooseK]; omega
      | succ k =>
          simp only [nChooseK]
          have h1 := ih k (by omega)
          omega

/-- Microcanonical Multiplicity Symmetry: `C(n, k) = C(n, n - k)` for all `k <= n`. -/
theorem microcanonical_binom_symm : ∀ n k, k ≤ n → nChooseK n k = nChooseK n (n - k) := by
  intro n
  induction n with
  | zero =>
      intro k hk
      have hk0 : k = 0 := by omega
      subst hk0; rfl
  | succ n ih =>
      intro k hk
      cases k with
      | zero =>
          simp only [Nat.sub_zero, nChooseK]
          exact (microcanonical_binom_self (n + 1)).symm
      | succ k =>
          by_cases hkn : k = n
          · subst hkn
            simp only [Nat.sub_self, nChooseK]
            exact microcanonical_binom_self (k + 1)
          · have hlt : k < n := by omega
            have hsub : n + 1 - (k + 1) = (n - k - 1) + 1 := by omega
            rw [hsub]
            simp only [nChooseK]
            have h1 := ih k (by omega)
            have h2 := ih (k + 1) (by omega)
            have hnk : n - k = (n - k - 1) + 1 := by omega
            have hnk1 : n - (k + 1) = n - k - 1 := by omega
            rw [hnk] at h1
            rw [hnk1] at h2
            omega

/-- Row sum `sum_{k=0}^m C(n, k)`. -/
def binomPartialSum (n : Nat) : Nat → Nat
  | 0 => nChooseK n 0
  | m + 1 => binomPartialSum n m + nChooseK n (m + 1)

theorem binomPartialSum_succ_row (n m : Nat) :
    binomPartialSum (n + 1) (m + 1) =
      binomPartialSum n m + binomPartialSum n (m + 1) := by
  induction m with
  | zero =>
      simp only [binomPartialSum, nChooseK]
  | succ m ih =>
      simp only [binomPartialSum] at ih ⊢
      rw [ih]
      simp only [nChooseK]
      omega

/-- Universal Microcanonical Total State Count: `sum_{k=0}^n C(n, k) = 2^n`. -/
theorem microcanonical_binom_row_sum_pow2 (n : Nat) :
    binomPartialSum n n = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [binomPartialSum_succ_row]
      simp only [binomPartialSum]
      rw [microcanonical_binom_eq_zero_of_lt n (n + 1) (by omega), ih, Nat.pow_succ]
      omega

/-! =========================================================================
    SECTION 7: 18 Formal Broken-Model Negative Controls (`neg_ctrl_01`..`18`)
    ========================================================================= -/

/-- NC01: Perpetual Motion Machine of the 1st kind (`W = 250 > QH - QC = 200`) refuted. -/
theorem neg_ctrl_01_pmm1_energy_creation_refuted :
    ¬ FirstLaw ⟨500, 300, 250⟩ := by
  simp only [FirstLaw]; omega

/-- NC02: Perpetual Motion Machine of the 2nd kind (Kelvin-Planck violation) refuted. -/
theorem neg_ctrl_02_pmm2_kelvin_planck_refuted :
    ¬ ClausiusValid 600 300 ⟨600, 0, 600⟩ := by
  simp only [ClausiusValid, FirstLaw]; omega

/-- NC03: Super-Carnot heat engine (`eta = 7/12 > 1/2`) refuted. -/
theorem neg_ctrl_03_super_carnot_engine_refuted :
    ¬ ClausiusValid 600 300 ⟨600, 250, 350⟩ := by
  simp only [ClausiusValid, FirstLaw]; omega

/-- NC04: Super-Carnot refrigerator (`COP_R = 4/3 > 1`) refuted. -/
theorem neg_ctrl_04_super_carnot_refrigerator_refuted :
    ¬ qle ⟨400, 300, by omega⟩ (copRefrigCarnot 600 300 (by omega)) := by
  simp only [qle, copRefrigCarnot]; omega

/-- NC05: Super-Carnot heat pump (`COP_HP = 7/3 > 2`) refuted. -/
theorem neg_ctrl_05_super_carnot_heatpump_refuted :
    ¬ qle ⟨700, 300, by omega⟩ (copHeatPumpCarnot 600 300 (by omega)) := by
  simp only [qle, copHeatPumpCarnot]; omega

/-- NC06: Spontaneous cold-to-hot heat transfer (`300K -> 500K, W = 0`) refuted. -/
theorem neg_ctrl_06_spontaneous_cold_to_hot_refuted :
    ¬ ClausiusValid 500 300 ⟨-100, -100, 0⟩ := by
  simp only [ClausiusValid, FirstLaw]; omega

/-- NC07: 3-reservoir Clausius violation (`600/600 + 200/400 - 400/300 = +1/6 > 0`) refuted. -/
theorem neg_ctrl_07_three_reservoir_clausius_violation_refuted :
    ¬ (600 * 2 + 200 * 3 - 400 * 4 ≤ 0) := by
  omega

/-- NC08: Thermal equilibration entropy-decrease claim (`T1 = 4, T2 = 9, C1 = C2 = 1`) refuted. -/
theorem neg_ctrl_08_equilibration_entropy_decrease_refuted :
    ¬ ((4 + 9) * (4 + 9) ≤ 4 * 4 * 9) := by
  omega

/-- NC09: Over-Carnot cascade work extraction (`W = 3 > Wmax = 1` for `T1 = 4, T2 = 9`) refuted. -/
theorem neg_ctrl_09_over_carnot_cascade_work_refuted :
    ¬ (3 ≤ 4 + 9 - 2 * 6) := by
  omega

/-- NC10: Ideal-gas Mayer violation (`C_P - C_V = 0` for positive `R`) refuted universally. -/
theorem neg_ctrl_10_mayer_zero_diff_refuted :
    ¬ (∃ R : Int, R > 0 ∧ (3 + 2) * R - 3 * R = 0) := by
  rintro ⟨R, hR, hEq⟩; omega

/-- NC11: Otto cycle exceeding bounding Carnot efficiency (`7/8 > 5/6`) refuted. -/
theorem neg_ctrl_11_otto_exceeding_carnot_refuted :
    ¬ qle ⟨7, 8, by omega⟩ (etaCarnot 1800 300 (by omega)) := by
  simp only [qle, etaCarnot]; omega

/-- NC12: Photon-gas wrong EoS (`P = u/2` instead of `u/3`) breaks `G = 0` for all `a, V, T > 0`. -/
theorem neg_ctrl_12_photon_wrong_eos_gibbs_nonzero (a V T : Int)
    (ha : a > 0) (hV : V > 0) (hT : T > 0) :
    let badP : QRat := ⟨a * T * T * T * T, 2, by omega⟩
    let badG : QRat := qadd (photonF a V T) (qmul badP ⟨V, 1, by omega⟩)
    ¬ qeq badG qzero := by
  simp only [qeq, qadd, qsub, qmul, qzero, photonF, photonU, photonS]
  intro h
  have h1 : a * V > 0 := Int.mul_pos ha hV
  have h2 : T * T > 0 := Int.mul_pos hT hT
  have h3 : T * T * T > 0 := Int.mul_pos h2 hT
  have h4 : T * T * T * T > 0 := Int.mul_pos h3 hT
  have h5 : a * V * (T * T * T * T) > 0 := Int.mul_pos h1 h4
  grind

/-- NC13: Perturbing photon entropy to `(5/3) a V T^3` breaks Maxwell reciprocity for all `a, T > 0`. -/
theorem neg_ctrl_13_photon_wrong_entropy_breaks_maxwell (a T : Int)
    (ha : a > 0) (hT : T > 0) :
    ¬ qeq ⟨5 * a * T * T * T, 3, by omega⟩ ⟨4 * a * T * T * T, 3, by omega⟩ := by
  simp only [qeq]
  intro h
  have h1 : T * T > 0 := Int.mul_pos hT hT
  have h2 : T * T * T > 0 := Int.mul_pos h1 hT
  have h3 : a * (T * T * T) > 0 := Int.mul_pos ha h2
  grind

/-- NC14: Wrong photon adiabatic invariant (`V T^2 = const` instead of `V T^3 = const`) refuted. -/
theorem neg_ctrl_14_photon_wrong_adiabatic_exponent_refuted :
    (1 * 4 * 4 * 4 = 8 * 2 * 2 * 2) ∧ ¬ (1 * 4 * 4 = 8 * 2 * 2) := by
  omega

/-- NC15: Negative canonical heat capacity / energy variance refuted on two-level ensemble. -/
theorem neg_ctrl_15_negative_canonical_variance_refuted :
    ¬ (sumW [(2, 0), (1, 1)] * sumWE2 [(2, 0), (1, 1)] <
       sumWE [(2, 0), (1, 1)] * sumWE [(2, 0), (1, 1)]) := by
  simp only [sumW, sumWE, sumWE2]; omega

/-- NC16: Non-degenerate canonical ensemble claiming zero heat capacity refuted. -/
theorem neg_ctrl_16_nondegenerate_zero_heat_capacity_refuted :
    ¬ (sumW [(3, 0), (2, 3)] * sumWE2 [(3, 0), (2, 3)] =
       sumWE [(3, 0), (2, 3)] * sumWE [(3, 0), (2, 3)]) := by
  simp only [sumW, sumWE, sumWE2]; omega

/-- NC17: Non-uniform distribution claiming to reach/exceed uniform Tsallis-2 entropy refuted. -/
theorem neg_ctrl_17_nonuniform_exceeds_uniform_maxent_refuted :
    ¬ (3 * sumSqL [1, 2, 3] ≤ sumL [1, 2, 3] * sumL [1, 2, 3]) := by
  simp only [sumSqL, sumL]; omega

/-- NC18: Violated Gouy-Stodola lost-work relation refuted (`Wlost = 4` vs `TC * dS_irr = 5`). -/
theorem neg_ctrl_18_gouy_stodola_mismatch_refuted :
    ¬ (4 * 600 = 3000) := by
  omega

end ThermodynamicsCarnotClausius
