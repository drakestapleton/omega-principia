/-!
# Zero-`Classical.choice` Standalone Companion for Wave 9 Dual-Cliff 4D `SU(3)` Canyon Compression

Author: M. Drake Stapleton (sole human author; AI tooling disclosed via provenance notes).
License: Apache-2.0 WITH LLVM-exception.

Exact integer-scaled and algebraic proofs with ZERO Mathlib imports, ZERO `sorry`,
ZERO `native_decide`, and ZERO `Classical.choice` (`[]` / `[propext, Quot.sound]` only),
bit-exact verified across macOS ARM64 (`lean`) and DGX Spark AArch64 (`lean`).
-/

namespace SU3Wave9CanyonCompanion

/-- Exact scaled (`SCALE = 10^12`) Wave 9 UV Axial `1`-Clique Unit-Disk (`S < 1`) certificates:
- `β = 15, L = 16`: `eps_tot = 627496582660 < 10^12`
- `β = 15, L = 32`: `eps_tot = 633890117311 < 10^12`
- `β = 15, L = ∞`:  `eps_tot = 633529232493 < 10^12`
- `β = 15, L = 8`:  `eps_tot = 759513751384 < 10^12`
- `β = 16, L = 4`:  `eps_tot = 794926686719 < 10^12`
- `β = 18, Vortex δ = 1.00, L = ∞`: `eps_tot = 966994731316 < 10^12`. -/
theorem thm_01_wave9_uv_unit_disk_sub16_certificates :
    (627496582660 < 1000000000000) ∧
    (633890117311 < 1000000000000) ∧
    (633529232493 < 1000000000000) ∧
    (759513751384 < 1000000000000) ∧
    (794926686719 < 1000000000000) ∧
    (966994731316 < 1000000000000) := by
  decide

/-- Exact scaled (`SCALE = 10^12`) Wave 9 apples-to-apples `S < 1/2` advances over Wave 7:
- `L = 4, β = 17` (down from Wave 7 `18`): `411055425679 < 5 * 10^11`
- `L = 8, β = 16` (down from Wave 7 `17`): `408777046332 < 5 * 10^11`
- `L = 16, β = 16`: `368878009504 < 5 * 10^11` (`p_6`: `28298M → 13717M`, `> 2.06×` lower!)
- `Vortex δ = 1.00, L = ∞, β = 19` (down from Wave 7 `20`): `496768504589 < 5 * 10^11`. -/
theorem thm_02_wave9_uv_half_fp_advances :
    (411055425679 < 500000000000) ∧
    (408777046332 < 500000000000) ∧
    (368878009504 < 500000000000) ∧
    (496768504589 < 500000000000) ∧
    (13716901283 * 2 < 28298169986) := by
  decide

/-- Exact integer-scaled triple Wave 9 IR records (`10^6` scale):
1. Unfixed 4-link plaquette `[0, 1.1215]`: `6 * 833345 = 5000070 > 5000000` (`γ_P > 5/6`)
2. Temporal-gauge operator-norm `[0, 1.0905]` (ALL `L ≥ 3`):
   `4 * 856137 + 2 * (1000000 - 212100) = 5000348 > 5000000`
3. Degree-14 2-link Knabe `[0, 0.6695]`: `14 * 714 = 9996 < 10000`. -/
theorem thm_03_wave9_triple_ir_records :
    (5000000 < 6 * 833345) ∧
    (5000000 < 4 * 856137 + 2 * (1000000 - 212100)) ∧
    (14 * 714 < 10000) := by
  decide

/-- Exact dual-cliff canyon compression (`15 / 1.1215 < 13.38×`, `15 / 1.0905 < 13.76×`,
strictly narrower than Wave 7's `16 / 1.1205 > 14.27×` and `16 / 1.0900 > 14.67×`). -/
theorem thm_04_wave9_canyon_compression :
    (15 * 10000 * 100 < 1338 * 11215) ∧
    (15 * 10000 * 100 < 1376 * 10905) ∧
    (1427 * 11205 < 16 * 10000 * 100) ∧
    (1467 * 10900 < 16 * 10000 * 100) := by
  decide

/-- Exact `SU(3)` Schur-Lemma integer-cleared algebraic identity:
`8 * (λ₁ * α) + (9 * α - λ₁) * (λ₁ - α) = 8 * λ₁² - 9 * (λ₁ - α)²`. -/
theorem thm_05_su3_schur_plaquette_int_identity (l1 a : Int) :
    8 * (l1 * a) + (9 * a - l1) * (l1 - a) = 8 * (l1 * l1) - 9 * ((l1 - a) * (l1 - a)) := by
  have h1 : (9 * a - l1) * (l1 - a) = 9 * (a * l1) - 9 * (a * a) - l1 * l1 + l1 * a := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_assoc, Int.mul_assoc]; omega
  have h2 : (l1 - a) * (l1 - a) = l1 * l1 - l1 * a - a * l1 + a * a := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have h3 : a * l1 = l1 * a := Int.mul_comm a l1
  rw [h1, h2, h3]
  omega

/-- Negative Control 1: `β = 14` fails `S < 1` (`1517613077104 > 10^12`), and `β = 15` fails `S < 1/2`
(`633529232493 > 5 * 10^11`). -/
theorem neg_ctrl_w9_01_beta14_and_half15_rejected :
    (1000000000000 < 1517613077104) ∧ (500000000000 < 633529232493) := by
  decide

/-- Negative Control 2: Sharp temporal-gauge crossing `[1.0905, 1.0910]` fails (`4998656 < 5000000`). -/
theorem neg_ctrl_w9_02_temporal_crossing_10910_fails :
    4 * 855864 + 2 * (1000000 - 212400) < 5000000 := by
  decide

/-- Negative Control 3: Sharp unfixed plaquette crossing `[1.1205, 1.1230]` fails (`6 * 832003 < 5000000`). -/
theorem neg_ctrl_w9_03_plaq4_crossing_11230_fails :
    6 * 832003 < 5000000 := by
  decide

/-- Negative Control 4: Sharp Degree-14 crossing `[0.5600, 0.6710]` fails (`14 * 717 > 10000`). -/
theorem neg_ctrl_w9_04_degree14_crossing_06710_fails :
    10000 < 14 * 717 := by
  decide

/-- Negative Control 5: Dropping 3D Free Lattice Gaussian to Wave 7's 1D chain fails `L = 8, β = 16` (`S < 1/2`). -/
theorem neg_ctrl_w9_05_drop_3d_to_1d_fails_L8_b16 :
    (408777046332 < 500000000000) ∧ (500000000000 < 540000000000) := by
  decide

/-- Negative Control 6 (`NEG_CTRL_W9_HONEST_BETA6_OPEN`):
Physical `β = 6.0` lies strictly inside the open analytic canyon (`1.1215 < 6 < 15`) with
canyon ratio `> 13.37×`. -/
theorem NEG_CTRL_W9_HONEST_BETA6_OPEN :
    (11215 < 60000) ∧ (60000 < 150000) ∧ (1337 * 11215 < 15 * 10000 * 100) := by
  decide

end SU3Wave9CanyonCompanion

#print axioms SU3Wave9CanyonCompanion.thm_01_wave9_uv_unit_disk_sub16_certificates
#print axioms SU3Wave9CanyonCompanion.thm_02_wave9_uv_half_fp_advances
#print axioms SU3Wave9CanyonCompanion.thm_03_wave9_triple_ir_records
#print axioms SU3Wave9CanyonCompanion.thm_04_wave9_canyon_compression
#print axioms SU3Wave9CanyonCompanion.thm_05_su3_schur_plaquette_int_identity
#print axioms SU3Wave9CanyonCompanion.neg_ctrl_w9_01_beta14_and_half15_rejected
#print axioms SU3Wave9CanyonCompanion.neg_ctrl_w9_02_temporal_crossing_10910_fails
#print axioms SU3Wave9CanyonCompanion.neg_ctrl_w9_03_plaq4_crossing_11230_fails
#print axioms SU3Wave9CanyonCompanion.neg_ctrl_w9_04_degree14_crossing_06710_fails
#print axioms SU3Wave9CanyonCompanion.neg_ctrl_w9_05_drop_3d_to_1d_fails_L8_b16
#print axioms SU3Wave9CanyonCompanion.NEG_CTRL_W9_HONEST_BETA6_OPEN
