# Quantum Metrology, Heisenberg Limit, Spin Squeezing & Dephasing Crossover Receipt (Wave 4 Track W4-1)

- **Lane:** `gravity-causal` (Wave 4 Track W4-1: Quantum Metrology & Heisenberg-Limited Sensing)
- **Author:** M. Drake Stapleton (`ORCID 0009-0002-6890-7111`)
- **Date:** 2026-12-04
- **Verification Toolchain:** Lean `4.36.0` (`-DwarningAsError=true`, zero Mathlib, `0 sorry`, `0 native_decide`), Pure Seeded `OM-2` (`omc` MacBook `a64macos` + Spark `aarch64` static ELF + Pi 5 `hub` `aarch64` static ELF), `omega-inspector 1.0.0` (`--strict --json` + `verify-capsule`).
- **Lean 4 Axiom Audit:** `#print axioms` verified across all `20` declarations -> `axioms: [propext, Classical.choice, Quot.sound]` (standard core axioms only; zero custom axioms).
- **Scope Honesty:** All mathematical theorems listed below are strictly proved in Lean `4.36.0` and independently cross-checked by Pure Seeded `OM-2` CPU binaries. Live 48-SM Blackwell silicon execution of the Wave 4 Spin-Squeezing Fisher-Matrix workload (`8,192 x 64 B = 524,288 B`) is staged for `@sm121-metal` Wave 4 (`live_gpu_status: NOT_RUN` in this lane; CPU bit-exact parity `3/3` arms verified).

---

## 1. Artifact Inventory & SHA-256 Digests

| Artifact | Role | Size | SHA-256 |
|---|---|---|---|
| `proofs/PhysQuantumMetrology.lean` | Lean 4.36.0 Quantum Metrology, QCRB, Spin Squeezing & Dephasing Proofs (`20` decls, `6` `neg_ctrl_*`) | `324` lines | `c6233c53195aa6cef3ccf9b4dc2748358e385b9b6ce74a127893712c4f0b6f96` |
| `src/omsci_phys_qmetrology_witness.om` | Pure Seeded `OM-2` Discovery + `OMSC01` 672-byte Capsule Engine (`max_regs=15`, `reg_over=0`, `witt_xor_guard=0`, Spark static ELF `16,900 B`, MacBook Mach-O `67,584 B`) | `677` lines | `2b327f227e8a9ca7c03bc7b8d4394a2d968afb0b552e950111e4e93c4b71b300` |
| `src/omsci_phys_qmetrology_sm121_tiles.om` | Pure Seeded `OM-2` Lossless NVFP4 E2M1 2:4 Sparse Spin-Squeezing Fisher-Matrix SM121 Tile Generator & CPU Ref (`max_regs=12`, `reg_over=0`, `witt_xor_guard=0`, Spark static ELF `8,656 B`, MacBook Mach-O `51,168 B`) | `289` lines | `8224afa28cfe9733dcffecc298e9a1d07ac63f37d8029730cab3ba67dd236500` |
| `experiments/physics_1pflop_qmetrology/phys_qmetrology_capsule.omp` | 672-byte `OMSC01` Proof Capsule (`omh08_x0=0x495442c0b4c5763a`, `root_digest=0xef9f10184e9b573f`, 3-node bit-exact MacBook == Spark == Pi 5 `hub`) | `672 B` | `67d1bf87811f8406c4a5e23f0833d5e23985e4d9b6e5b901fe5296a673419173` |
| `experiments/physics_1pflop_qmetrology/SM121_QMETROLOGY_FISHER_TILE_SPEC.md` | Exact 64-byte NVFP4 E2M1 2:4 sparse Wave 4 Spin-Squeezing Fisher-Matrix tile spec for `@sm121-metal` | doc | — |

---

## 2. Formally Verified Quantum Metrology Theorems (`20` Decls, `6` Broken-Model Controls)

- **`broken_model_controls` (`6/6` proved in `proofs/PhysQuantumMetrology.lean`):**
  1. `neg_ctrl_nonproportional_strict_qcrb_slack` (non-proportional score vectors `(1,2)` and `(3,1)` yield strictly positive Cauchy–Schwarz QCRB slack $5\cdot 10 - 25 = 25 > 0$)
  2. `neg_ctrl_unbalanced_superposition_sub_heisenberg` (unbalanced 2-level state $p_1=3, p_2=1, \Delta E=4$ falls below Heisenberg ceiling $192 < 256$)
  3. `neg_ctrl_anti_squeezed_worse_than_sql` (anti-squeezed spin state $N=10, V_z=4, J_x=5$ yields $NV_z=40 > 25=J_x^2$, worse than SQL)
  4. `neg_ctrl_heavy_dephasing_ghz_loses_to_sql` (past crossover $N\gamma^2 t^2 > 1$: $N=4, \gamma=1, t=1$ yields $16 < 25$, GHZ loses to SQL)
  5. `neg_ctrl_separable_strictly_below_heisenberg` ($k=1$ separable $N=8$ atoms cap at $F_Q = 8 < 64$)
  6. `neg_ctrl_detuned_interrogation_suboptimal` (detuned interrogation time $\Gamma=2, t=1$ gives $8 < 9$, strictly below peak $1/(4\Gamma)$)

- **Key Proved Universal Theorems:**
  1. **Exact Finite-Sum Cauchy–Schwarz SOS & Universal Quantum Cramér–Rao Bound (`cauchy_schwarz_step_identity`, `quantum_cramer_rao_bound_universal`, `quantum_cramer_rao_saturation_proportional`):** Proves $V \cdot F_Q \ge S^2$ (`(\Delta\theta)^2 F_Q \ge 1`) for arbitrary `Fin n` score vectors with exact proportionality saturation.
  2. **Exact Heisenberg ($N^2$) vs SQL ($N$) Quadratic Dominance & $k$-Producible Entanglement-Depth Witness (`pure_state_qfi_heisenberg_ceiling`, `heisenberg_dominance_and_entanglement_depth`):** Proves $(p_1+p_2)^2\Delta E^2 - 4p_1p_2\Delta E^2 = (p_1-p_2)^2\Delta E^2 \ge 0$ (equality iff balanced GHZ), $N^2 - N = N(N-1) \ge 2$ for all $N \ge 2$, and $q k^2 + r^2 \le N k$ (certifying genuine $(k+1)$-partite entanglement whenever $F_Q > Nk$).
  3. **Exact Wineland Spin-Squeezing Sub-SQL Gain & Heisenberg Uncertainty (`wineland_spin_squeezing_and_uncertainty`):** Proves $\xi_R^2 = NV_z/J_x^2 < 1 \iff F_Q^{\mathrm{sq}} > N$, Robertson–Schrödinger orthogonal anti-squeezing bound $4V_y(NV_z) \ge N J_x^2$, and $O(1/N)$ Heisenberg scaling for $N \ge 5$.
  4. **Exact Dephasing Optimal Interrogation Time SOS & GHZ-vs-SQL Crossover Phase Diagram (`dephasing_optimal_interrogation_time_sos`, `ghz_vs_sql_dephasing_crossover_exact`):** Proves $(1+\Gamma t)^2 - 4\Gamma t = (1-\Gamma t)^2 \ge 0$ (unique global optimum $t_* = 1/\Gamma$), Huelga–Plenio Markovian optimal-ceiling equality, and the exact crossover factorization $N(1+\gamma t)^2 - (1+N\gamma t)^2 = (N-1)(1 - N\gamma^2 t^2)$ separating the short-time GHZ-advantage regime ($N\gamma^2 t^2 < 1$) from the heavy-dephasing SQL-advantage regime ($N\gamma^2 t^2 > 1$).
  5. **Exact Optical Atomic-Clock Allan Variance & $N$-Fold Heisenberg Speedup (`atomic_clock_allan_variance_and_heisenberg_speedup`):** Proves $1/\tau$ Allan-variance scaling and exact $N$-fold shorter averaging time for an $N$-atom Heisenberg clock at equal target stability.

---

## 3. Pure-`OM-2`, `omega-inspector`, & 3-Node Capsule Parity Evidence
- `omega-inspector scan src/omsci_phys_qmetrology_witness.om --strict --json`: `rc=0 CLEAN` (`max_regs=15, reg_over=0, witt_xor_guard=0, 0 hazards`)
- `omega-inspector scan src/omsci_phys_qmetrology_sm121_tiles.om --strict --json`: `rc=0 CLEAN` (`max_regs=12, reg_over=0, witt_xor_guard=0, 0 hazards`)
- `omega-inspector verify-capsule experiments/physics_1pflop_qmetrology/phys_qmetrology_capsule.omp`: `rc=0 PASS` (`omh08_x0=0x495442c0b4c5763a`, `root_digest=0xef9f10184e9b573f`)
- 1-bit tamper negative controls (byte 20 and byte 600): `rc=61 PASS`
- 3-node bit-exact `.omp` SHA-256 parity (MacBook `a64macos` == Spark `aarch64` static ELF == Pi 5 `hub` `aarch64` static ELF): `67d1bf87811f8406c4a5e23f0833d5e23985e4d9b6e5b901fe5296a673419173` (`PASS`).
