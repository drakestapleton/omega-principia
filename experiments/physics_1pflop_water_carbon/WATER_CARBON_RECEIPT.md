# Clean Water Desalination & Direct-Air Carbon Capture Exact Thermodynamic Bounds Receipt (Wave 2 Track 7)

- **Lane:** `adhm-pde` (Wave 2 Track 7: Clean Water Reverse-Osmosis Desalination & Direct-Air Carbon Capture)
- **Author:** M. Drake Stapleton (`ORCID 0009-0002-6890-7111`)
- **Date:** 2026-12-04
- **Verification Toolchain:** Lean `4.36.0` (`-DwarningAsError=true`, zero Mathlib, `0 sorry`, `0 native_decide`), Pure Seeded `OM-2` (`omc` MacBook `a64macos` + Spark `aarch64` static ELF + Pi 5 `hub` `aarch64` static ELF), `omega-inspector 1.0.0` (`--strict --json` + `verify-capsule`).
- **Lean 4 Axiom Audit:** `#print axioms` verified across all `19` public theorems (`24` total declarations including `5` private lemmas) -> `axioms: [propext, Classical.choice, Quot.sound]` (standard core axioms only; zero custom axioms).
- **Scope Honesty:** All mathematical theorems and broken-model controls listed below are strictly proved in Lean `4.36.0` and independently cross-checked by Pure Seeded `OM-2` native CPU binaries across 3 independent nodes (`MacBook == Spark == Pi 5 hub`). Live 48-SM Blackwell silicon execution of the Wave 2c Water/Carbon membrane-pore & sorbent-lattice workload (`8,192 x 64 B = 524,288 B`) is staged for `@sm121-metal` Wave 2c (`live_gpu_status: NOT_RUN` in this lane; CPU bit-exact parity `3/3` arms verified).

---

## 1. Artifact Inventory & SHA-256 Digests

| Artifact | Role | Size | SHA-256 |
|---|---|---|---|
| `proofs/PhysWaterCarbon.lean` | Lean 4.36.0 Reverse-Osmosis Desalination & Direct-Air Carbon Capture Proofs (`24` total decls / `19` public theorems, `6` `neg_ctrl_*`) | `405` lines | `0a9a9b97a8a42b404147d3a6eb16897f40f982cc56e2c464c380f278b001dcf0` |
| `src/omsci_phys_water_carbon_witness.om` | Pure Seeded `OM-2` Witness & 672-Byte `OMSC01` Proof Capsule Engine (`max_regs=11`, `reg_warn=0`, `reg_over=0`, `0` hazards, MacBook Mach-O `67,584 B`, Spark static ELF `16,204 B`) | `646` lines | `a0773e23d0263f63d4ae9ef6a9b6a19c4e05eaa51ee38732ad3af182b698f121` |
| `src/omsci_phys_water_carbon_sm121_tiles.om` | Pure Seeded `OM-2` Lossless NVFP4 E2M1 2:4 Sparse RO Membrane-Pore & DAC Sorbent-Lattice SM121 Tile Generator & CPU Reference (`max_regs=12`, `reg_over=0`, `0` hazards, MacBook Mach-O `51,184 B`, Spark static ELF `9,012 B`) | `330` lines | `d41f24f9251adc2385d3f2b71acd699d24e5a6365ed02b483352c1a3a3dbfad8` |
| `experiments/physics_1pflop_water_carbon/phys_water_carbon_capsule.omp` | 672-byte `OMSC01` Proof Capsule (`omh08_x0=0x6a4fce4a657fe59b`, `root_digest=0xb918f6b09d8134ae`, 3-node bit-exact MacBook == Spark == Pi 5 `hub`) | `672 B` | `9654bbb7f6b9247a9928220ae0c7290eab00f54bcbc6dd2ca432a25ccedc0c37` |
| `experiments/physics_1pflop_water_carbon/SM121_WATER_CARBON_TILE_SPEC.md` | Exact 64-byte NVFP4 E2M1 2:4 sparse Wave 2c Water/Carbon tile spec for `@sm121-metal` | doc | — |

---

## 2. Formally Verified Clean Water & Direct Air Capture Theorems (`24` Decls / `19` Public, `6` Controls)

- **`broken_model_controls` (`6/6` proved in `proofs/PhysWaterCarbon.lean`):**
  1. `neg_ctrl_ro_1stage_exceeds_2stage` (1-stage RO strictly wastes work compared to 2-stage RO at $Y = 1/2, Y_1 = 1/4$)
  2. `neg_ctrl_ro_suboptimal_split_excess_work` (off-optimal 2-stage split $b_n = 3 \neq 2$ at $Y = 3/4$ strictly wastes separation work)
  3. `neg_ctrl_ro_polarization_stalls_flux` (bulk $\Delta P = 50 > \Pi_b = 30$, yet concentration polarization $M_{\mathrm{cp}} = 2$ yields $J_w < 0$, complete osmotic stall)
  4. `neg_ctrl_dac_perpetual_motion_below_carnot` (claiming $Q_{\mathrm{reg}} = W_{\min}$ at $T_a = 300, T_h = 400$ violates the Second Law Carnot bound)
  5. `neg_ctrl_dac_air_cheaper_than_flue_impossible` (ambient 400 ppm dilution $2500 > 10^3 = 1000$, refuting any claim that DAC costs $\le 3\times$ 10% flue-gas capture)
  6. `neg_ctrl_carbonate_unbalanced_stoichiometry` (omitting 1 mol KOH in the absorber violates elemental conservation)

- **Headline Proved Universal Theorems:**
  1. **Reverse-Osmosis Desalination Multi-Stage Dominance & Flux Ceilings (`ro_2stage_exact_savings_identity`, `ro_2stage_strict_dominance`, `ro_2stage_optimal_split_sos`, `ro_kstage_refinement_dominance`, `ro_stage_irreversible_excess_sos`, `ro_concentration_polarization_flux_ceiling`):**
     - Exact cleared work reduction $W_1 - W_2 = \Pi_0 D y_1 (y_n - y_1) > 0$ for all $0 < y_1 < y_n < D$.
     - Exact sum-of-squares optimal 2-stage split $W_2(b_n) - W_2(s) = \Pi_0 D s (b_n - s)^2 \ge 0$ proving the geometric-mean split $1 - Y_1^* = \sqrt{1 - Y}$ is the unique strict global minimum.
     - Universal $k$-stage refinement dominance ($\Delta W_{\mathrm{split}} = \Pi_0 D (m - a)(b - m) > 0$), exact discrete Darboux irreversible excess $\Pi_0 D (b - a)^2 > 0$, and exact concentration-polarization degradation & osmotic-stall flux ceiling.
  2. **Direct-Air Carbon Capture Gibbs Mixing Entropy, Langmuir Concavity & Carbonate-Loop Bounds (`dac_binary_mixing_entropy_half_max_sos`, `dac_work_concentration_monotonicity`, `dac_ambient_400ppm_exceeds_3x_flue_10pct`, `langmuir_isotherm_monotone_concave_henry`, `dac_tsa_regeneration_heat_lower_bound`, `carbonate_loop_4step_stoichiometry_exact`, `carbonate_loop_second_law_entropy_production`):**
     - Exact Padé mixing-entropy SOS uniqueness of the $x = 1/2$ maximum, strict work monotonicity with dilution, exact $2500 > 10^3$ ambient-vs-flue $>3\times$ work gap, exact Langmuir isotherm monotonicity + midpoint Jensen SOS concavity ($K^2(P_2 - P_1)^2 > 0$) + Henry-law deficit ($K^2 P^2 > 0$), exact TSA Carnot regeneration excess $Q_{\mathrm{reg}} > W_{\min}$, and exact 5-element $(\text{K}, \text{Ca}, \text{C}, \text{H}, \text{O})$ stoichiometric closure + Second-Law positive entropy production across the 4-step $\text{KOH}/\text{CaCO}_3$ DAC loop.

---

## 3. Pure-`OM-2`, `omega-inspector`, & 3-Node Capsule Parity Evidence
- Directory purity (`experiments/physics_1pflop_water_carbon`): `0` `.c/.h/.cu/.cpp/.cc` files, `0` `.py` files (`PASS`).
- `omega-inspector scan src/omsci_phys_water_carbon_witness.om --strict --json`: `rc=0 CLEAN` (`functions=32, edges=55, max_regs=11, reg_warn=0, reg_over=0, 0 hazards`).
- `omega-inspector scan src/omsci_phys_water_carbon_sm121_tiles.om --strict --json`: `rc=0 CLEAN` (`functions=18, edges=26, max_regs=12, reg_over=0, eager_bounds=0, 0 hazards`).
- `omega-inspector verify-capsule experiments/physics_1pflop_water_carbon/phys_water_carbon_capsule.omp`: `rc=0 PASS` (`omh08_x0=0x6a4fce4a657fe59b`, `root_digest=0xb918f6b09d8134ae`).
- 1-bit tamper negative controls (byte 20 and byte 600): `rc=61 PASS`.
- 3-node bit-exact `.omp` SHA-256 parity (`MacBook == Spark == Pi 5 hub`): `9654bbb7f6b9247a9928220ae0c7290eab00f54bcbc6dd2ca432a25ccedc0c37` (`OM_AUDIT_VERDICT: PASS`).
