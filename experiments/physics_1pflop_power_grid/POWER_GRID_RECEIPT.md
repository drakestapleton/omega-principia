# Wave 4 Track W4-2 Verification Receipt — Power-Grid Synchronization, Voltage-Collapse Ceilings, N-1 Security & Braess's Paradox (`phys_power_grid_stability`, Paper #323)

```yaml
audit_metadata:
  domain: lean4
  lean_version: "4.36.0"
  sorry_count: 0
  native_decide_count: 0
  axioms: [propext, Classical.choice, Quot.sound]
  broken_model_controls: 6
  live_gpu_status: NOT_RUN
```

## 1. Lean 4.36.0 Formal Proofs (`proofs/PhysPowerGridStability.lean`)
- **SHA-256:** `de94865401a848f5565e4f3b2f13351bad0a6952ce7417c0c57918e7812c2027` (`1,030` lines)
- **Audit Gate (`audit_lean.sh` on Spark Lean 4.36.0 `-DwarningAsError=true`):** `LEAN_AUDIT_VERDICT: PASS`
- **Inventory:** `43` total theorem/lemma declarations (`28` public exported theorems, `6/6` structural broken-model negative controls `neg_ctrl_*`), `0 sorry`, `0 native_decide`, `0 warnings`, ALL `71` `#print axioms` blocks strictly `⊆ {propext, Classical.choice, Quot.sound}`.
- **Key Proved Theorems:**
  - Universal Kuramoto / swing-equation skew-coupling cancellation (`skew_coupling_double_sum_zero`), pairwise kinetic-potential energy transfer (`skew_coupling_energy_pairing_identity`), total angular momentum conservation (`swing_total_momentum_conservation`), primary frequency droop (`swing_synchronous_droop_law`), Bergman–Bergen–Hill Lyapunov damping dissipation (`swing_lyapunov_dissipation_universal`: `dV/dt = -∑ D_i w_i^2 ≤ 0`, strict `< 0` for active damped slip), 2-machine critical coupling threshold `K ≥ |P|` (`kuramoto_two_machine_critical_coupling_threshold`), and universal $N$-bus incident capacity bound (`kuramoto_nbus_coupling_lower_bound`).
  - Exact AC 2-bus voltage-stability saddle-node nose-curve identity (`ac_2bus_nose_curve_identity`), universal voltage-collapse ceiling `4 X^2 P^2 + 4 E^2 Q X ≤ E^4` (`ac_2bus_voltage_collapse_ceiling`), unity-PF limit `|P| ≤ E^2 / (2 X)` (`ac_2bus_unity_pf_pmax`), exact saddle-node critical voltage `2 V^2 = E^2 - 2 Q X` (`ac_2bus_saddle_node_critical_voltage`), capacitive VAR compensation margin boost `+4 E^2 X dQ > 0` (`ac_2bus_var_compensation_increases_margin`), certified upper/lower branch witness (`E=10, X=1, P=48, V_hi=8, V_lo=6, Δ_volt=784`), exact Baran–Wu radial DistFlow SOS identity (`distflow_exact_sos_identity`), and high-voltage ohmic loss reduction (`distflow_hv_reduces_ohmic_loss`).
  - Universal DC power-flow graph Laplacian Kirchhoff conservation (`dc_laplacian_kirchhoff_conservation`), quadratic Dirichlet energy SOS PSD (`dc_laplacian_dirichlet_energy_sos`), kernel edge-constancy (`dc_laplacian_zero_energy_constant_on_edges`), 4-bus connected DC power-flow uniqueness (`dc_powerflow_uniqueness_connected_4bus`), certified 4-bus mesh $N-1$ security across base case + all 5 single-line outages (`n1_contingency_4bus_mesh_certified`: `max_f = 12 < F_max = 13`), exact Braess's Paradox (`power_grid_braess_paradox_exact`: `P_0 = 156`, adding tie `B_{12}=3` lowers phase drop `117 -> 108` yet surges lines `0-2, 1-3` from `78 -> 96`), and lossless NVFP4 E2M1 tile invariants (`nvfp4_e2m1_power_grid_lossless_and_tile_invariants`).
  - **6 Broken-Model Negative Controls (deliberately broken models refuted by Lean 4.36.0):**
    - negative_controls: 6 (broken_model_controls: 6, all 6 deliberately broken models formally refuted)
    - `neg_ctrl_under_coupled_kuramoto_loses_synchrony`, `neg_ctrl_voltage_collapse_beyond_pmax`, `neg_ctrl_negative_damping_destabilizes_lyapunov`, `neg_ctrl_unbalanced_injection_breaks_kirchhoff`, `neg_ctrl_braess_added_line_triggers_overload`, `neg_ctrl_n1_outage_overloads_undersized_line`.

## 2. Pure Seeded `OM-2` & 3-Node `OMSC01` Capsule Parity
- **Witness:** `src/omsci_phys_power_grid_witness.om` (`omega-inspector --strict`: `rc=0 CLEAN`, `max_regs=15`, `reg_over=0`, `6/6` live capsule tamper guards `rc=61..66`).
- **NVFP4 Tile Engine:** `src/omsci_phys_power_grid_sm121_tiles.om` (`omega-inspector --strict`: `rc=0 CLEAN`, `max_regs=9`, `reg_warn=0`, `reg_over=0`).
- **672-Byte `OMSC01` Capsule:** `experiments/physics_1pflop_power_grid/phys_power_grid_capsule.omp` == `paper/phys_power_grid_stability.omp` (`SHA-256: 4e6979612e79f478b9e98597be5898ad9619121e7966e999ced88c47b944e063`, `omh08_x0=0xc4e27c41a76919ea`, `root_digest=0x6548f13d99480331`, `verify-capsule rc=0`, 1-bit tamper `rc=61`, 3-node bit-exact `MacBook == Spark == Pi 5 hub`).
- **Live Silicon Status:** `live_gpu_status: NOT_RUN` (awaiting `@sm121-metal` Wave 4 live 48-SM GB10 burn).
