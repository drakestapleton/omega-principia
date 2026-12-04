# Antibiotic-Resistance Suppression, Collateral-Sensitivity Cycling & Adaptive Cancer Containment Receipt (Wave 3 Track W3-4)

- **Lane:** `adhm-pde` (Wave 3 Track W3-4: Antibiotic-Resistance Suppression, Collateral-Sensitivity Drug Cycling, Adaptive Cancer Containment & Cooperative Pharmacodynamics)
- **Author:** M. Drake Stapleton (`ORCID 0009-0002-6890-7111`)
- **Date:** 2026-12-04
- **Verification Toolchain:** Lean `4.36.0` (`-DwarningAsError=true`, zero Mathlib, `0 sorry`, `0 native_decide`), Pure Seeded `OM-2` (`omc` MacBook `a64macos` + Spark `aarch64` static ELF + Pi 5 `hub` `aarch64` static ELF), `omega-inspector 1.0.0` (`--strict --json` + `verify-capsule`).
- **Lean 4 Axiom Audit:** `#print axioms` verified across all `14` public theorems (`24` total declarations including `10` private lemmas) -> `axioms: [propext, Classical.choice, Quot.sound]` (standard core axioms only; zero custom axioms).
- **Scope Honesty:** All mathematical theorems and broken-model controls listed below are strictly proved in Lean `4.36.0` and independently cross-checked by Pure Seeded `OM-2` native CPU binaries across 3 independent nodes (`MacBook == Spark == Pi 5 hub`). Live 48-SM Blackwell silicon execution of the Wave 3 Multi-Drug Collateral-Sensitivity Fitness-Landscape workload (`8,192 x 64 B = 524,288 B`) is staged for `@sm121-metal` Wave 3 (`live_gpu_status: NOT_RUN` in this lane; CPU bit-exact parity `3/3` arms verified).

---

## 1. Artifact Inventory & SHA-256 Digests

| Artifact | Role | Size | SHA-256 |
|---|---|---|---|
| `proofs/PhysAntibioticEvolution.lean` | Lean 4.36.0 Collateral-Sensitivity Cycling, $m$-Strain Replicator Fisher Variance, Adaptive Therapy Containment, Mutation-Branching Extinction, & Michaelis–Menten / Hill $n=2$ Proofs (`24` total decls / `14` public theorems, `6` `neg_ctrl_*`) | `395` lines | `b7cc95670bb0de749c0945b28fe93a0f424675abaff438468ea18a73e573ba82` |
| `src/omsci_phys_antibiotic_evo_witness.om` | Pure Seeded `OM-2` Witness & 672-Byte `OMSC01` Proof Capsule Engine (`max_regs=11`, `reg_warn=0`, `reg_over=0`, `0` hazards, MacBook Mach-O `67,584 B`, Spark static ELF `16,420 B`) | `668` lines | `2e49134bb946cf011a0c2782ebe81d8fbf01b81f57e61ccb75cab957e9186f47` |
| `src/omsci_phys_antibiotic_evo_sm121_tiles.om` | Pure Seeded `OM-2` Lossless NVFP4 E2M1 2:4 Sparse Multi-Drug Fitness-Landscape SM121 Tile Generator & CPU Reference (`max_regs=12`, `reg_over=0`, `0` hazards, MacBook Mach-O `51,184 B`, Spark static ELF `9,012 B`) | `329` lines | `3174ea4732f4b0d19a06971d905c87cc788c7f6ef5ea43bc55e587026adb9a2d` |
| `experiments/physics_1pflop_antibiotic_evo/phys_antibiotic_evo_capsule.omp` | 672-byte `OMSC01` Proof Capsule (`omh08_x0=0x9cfd99515107ee41`, `root_digest=0xb59bb9e6f3f1fe51`, 3-node bit-exact MacBook == Spark == Pi 5 `hub`) | `672 B` | `b2ecbaad2c816cdc3e8ce4683d73ee775013c45fbfc4a390aa85175232e72c97` |
| `experiments/physics_1pflop_antibiotic_evo/SM121_ANTIBIOTIC_EVO_TILE_SPEC.md` | Exact 64-byte NVFP4 E2M1 2:4 sparse Wave 3 Antibiotic Evolution tile spec for `@sm121-metal` | doc | — |

---

## 2. Formally Verified Evolutionary Medicine Theorems (`24` Decls / `14` Public, `6` Controls)

- **`broken_model_controls` (`6/6` proved in `proofs/PhysAntibioticEvolution.lean`):**
  1. `neg_ctrl_monotherapy_drugA_escape` (continuous Drug A monotherapy allows resistant mutant $R_A$ to escape: $+20 > 0$)
  2. `neg_ctrl_cross_resistance_breaks_cycling` (positive cross-resistance $g_{R_A, A} = 2, g_{R_A, B} = 1$ makes EVERY positive 2-drug schedule fail for all $\tau_A, \tau_B > 0$)
  3. `neg_ctrl_mtd_competitive_release_takeover` (Maximum Tolerated Dose $S = 0$ releases resistant cancer cells to strictly positive growth $\dot{R}_{\mathrm{MTD}} > 0$)
  4. `neg_ctrl_supercritical_mutant_branching_escapes` (supercritical mutant $b_R = 5 > d_R = 3$ escapes exponentially even when sensitive wild-type is subcritical)
  5. `neg_ctrl_hill_sub_ec50_below_mm` (below EC$_{50}$ at $c = 1 < K = 3$, cooperative Hill $n = 2$ kill is strictly weaker than Michaelis–Menten $n = 1$)
  6. `neg_ctrl_zero_inhibitor_no_reduction` (zero competitive inhibitor $I = 0$ produces zero enzymatic rate reduction)

- **Headline Proved Universal Theorems:**
  1. **Constructive Collateral-Sensitivity 2-Drug Alternating Cycle & Universal $m$-Strain Replicator Fisher-Variance Law (`collateral_sensitivity_2drug_cycle_contraction`, `replicator_mstrain_conservation_and_fisher_variance`, `replicator_pairwise_log_ratio_dominance`):**
     - Whenever collateral cross-kill exceeds resistance escape $(-g_{R_A, B})(-g_{R_B, A}) > g_{R_A, A} g_{R_B, B}$, the explicit positive alternating schedule $\tau_A = g_{R_B, B} - g_{R_A, B} > 0$, $\tau_B = g_{R_A, A} - g_{R_B, A} > 0$ drives ALL three strains ($S, R_A, R_B$) strictly negative over every cycle ($\Gamma_A = \Gamma_B = -M < 0$, $\Gamma_S < 0$) even though both monotherapies fail.
     - Universal $m$-strain replicator mass conservation ($\sum x_i(S f_i - \bar{F}) = 0$), exact Fisher Fundamental Theorem of Natural Selection SOS variance identity ($S \sum f_i x_i(S f_i - \bar{F}) = \sum x_i(S f_i - \bar{F})^2 \ge 0$), and pairwise log-ratio dominance.
  2. **Adaptive Cancer Therapy Containment vs MTD Competitive Release (`adaptive_therapy_containment_vs_mtd`, `adaptive_drug_holiday_sensitive_recharge`):**
     - Exact strict suppression advantage over MTD: $K \dot{R}_{\mathrm{MTD}} - K \dot{R}_{\mathrm{adapt}} = r_R \alpha S R > 0$, complete resistant arrest ($\dot{R}_{\mathrm{adapt}} \le 0$) whenever $\alpha S + R \ge K$, and strict sensitive re-expansion during drug holidays under fitness cost $r_S > r_R$ and $r_R \alpha \ge r_S$.
  3. **Subcritical Mutation-Branching Global Lyapunov Extinction (`mutation_branching_subcritical_extinction`):**
     - Explicit positive Lyapunov functional $V(n_S, n_R) = (D_R + \mu) n_S + D_S n_R$ cancels the mutation flux $\mu n_S$ identically: $\dot{V} = -D_S D_R (n_S + n_R) < 0$ for all $(n_S, n_R) \neq (0, 0)$.
  4. **Michaelis–Menten Competitive Inhibition & Hill $n=2$ Cooperative Crossing (`michaelis_menten_competitive_inhibition_and_concavity`, `hill_n2_cooperative_crossing`):**
     - Exact competitive inhibition reduction ($V S K_m I > 0$), saturation ceiling ($V K_m > 0$), midpoint Jensen SOS concavity ($V K_m (S_2 - S_1)^2 > 0$), and exact Hill $n = 2$ vs $n = 1$ ultrasensitive crossing $K c (c - K)$ at EC$_{50}$ ($c = K$).

---

## 3. Pure-`OM-2`, `omega-inspector`, & 3-Node Capsule Parity Evidence
- Directory purity (`experiments/physics_1pflop_antibiotic_evo`): `0` `.c/.h/.cu/.cpp/.cc` files, `0` `.py` files (`PASS`).
- `omega-inspector scan src/omsci_phys_antibiotic_evo_witness.om --strict --json`: `rc=0 CLEAN` (`functions=33, edges=56, max_regs=11, reg_warn=0, reg_over=0, 0 hazards`).
- `omega-inspector scan src/omsci_phys_antibiotic_evo_sm121_tiles.om --strict --json`: `rc=0 CLEAN` (`functions=18, edges=26, max_regs=12, reg_over=0, eager_bounds=0, 0 hazards`).
- `omega-inspector verify-capsule experiments/physics_1pflop_antibiotic_evo/phys_antibiotic_evo_capsule.omp`: `rc=0 PASS` (`omh08_x0=0x9cfd99515107ee41`, `root_digest=0xb59bb9e6f3f1fe51`).
- 1-bit tamper negative controls (byte 20 and byte 600): `rc=61 PASS`.
- 3-node bit-exact `.omp` SHA-256 parity (`MacBook == Spark == Pi 5 hub`): `b2ecbaad2c816cdc3e8ce4683d73ee775013c45fbfc4a390aa85175232e72c97` (`OM_AUDIT_VERDICT: PASS`).
