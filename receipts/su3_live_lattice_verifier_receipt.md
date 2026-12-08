# Pure-`OM-2` Live 4D SU(3) Lattice Verifier Receipt (`src/omsci_su3_live_lattice_verifier.om`)

- **Date (UTC):** `2026-12-08T09:04:37Z`
- **Host:** DGX Spark Grace ARMv9 (`aarch64`, pinned `~/canon/omega-mv/seed/out/omc`, zero C/C++, zero Python, zero `libc`)
- **Static Audit (`omega-inspector scan --strict --json`):** `rc=0`, `verdict=CLEAN`, `functions=17`, `max_regs=10`, `reg_warn=0`, `spill_regs=0`, `eager_bounds=0`, `unbounded_while=0`, `zeon_retry_trap=0`
- **Architecture Fix:** Prior `SHA256SUMS.txt`-pinned capsule wrappers (`src/omsci_su3_glueball_mass_canyon.om`, `src/omsci_su3_polyakov_deconfinement.om`, `src/omsci_su3_vortex_string_tension.om`) remain unmodified to preserve immutable prior checksums; `src/omsci_su3_live_lattice_verifier.om` provides live stdout-dump ingestion directly from the full 4D SU(3) Monte Carlo engines (`src/su3_glueball_mass_canyon.om`, `src/su3_polyakov_deconfinement.om`, `src/su3_thooft_z3_vortex.om`) with zero hardcoded result tables and fail-closed physics negative controls (`rc=71..74`).

## 1. Live End-to-End Verification Matrix (`8/8 PASS` — `3` Live Positive Streams + `5` Live Broken-Model Controls)

| Test | Live Lattice Input (Generated on Spark) | Expected Verdict | Observed Output & Exit Code |
|---|---|---|---|
| **1. Glueball Live PASS** | `su3_glueball_mass_canyon glueball 6 5700 10 32 1 42` | `rc=0` (`PASS`) | `PASS L=6 beta_m=5700 P_m=541 L_over_sqrt8t0_x100=237 m0pp_01_m=1112 m2pp_01_m=2227` (`rc=0`) |
| **2. NC Broken Action (`beta=0`)** | `su3_glueball_mass_canyon glueball 6 0 5 32 1 42` (`P=0.000084`) | `rc=71` (`REJECTED`) | `REJECTED rc=71 reason=BROKEN_ACTION_OR_PLAQUETTE` (`rc=71`) |
| **3. NC Small Box (`L/√8t₀ < 2.0`)** | `su3_glueball_mass_canyon glueball 6 6200 5 32 1 42` (`L/√8t₀=0.85`) | `rc=72` (`REJECTED`) | `REJECTED rc=72 reason=SMALL_BOX_FINITE_VOLUME_SQUEEZE(L/sqrt8t0<2.00)` (`rc=72`) |
| **4. Polyakov Live PASS** | `su3_polyakov_deconfinement scan 4 6 {5500,6000} 10 24 1 42` | `rc=0` (`PASS`) | `PASS P_conf_m=500 P_deconf_m=589 L_conf_m=25 L_deconf_m=174 chi_conf_m=21 chi_deconf_m=1789` (`rc=0`) |
| **5. NC Swapped Polyakov Order** | Deconfined (`beta=6.00`) passed as confined vs. `beta=5.50` | `rc=73` (`REJECTED`) | `REJECTED rc=73 reason=PHYSICS_ORDERING_OR_DECONFINEMENT_FAIL` (`rc=73`) |
| **6. Vortex Live PASS** | `su3_thooft_z3_vortex direct 4 4 4 4 5700 10 16 1 42` | `rc=0` (`PASS`) | `PASS beta_m=5700 F_bar_m=8205 exp_neg_F_m=0` (`rc=0`) |
| **7. NC Broken Vortex (`beta=0`)** | `su3_thooft_z3_vortex direct 4 4 4 4 0 5 8 1 42` (`F_bar=0.0`) | `rc=71` (`REJECTED`) | `REJECTED rc=71 reason=BROKEN_ACTION_OR_PLAQUETTE` (`rc=71`) |
| **8. NC Truncated Stream** | Incomplete `META`-only file missing `status=PASS` | `rc=74` (`REJECTED`) | `REJECTED rc=74 reason=MISSING_OR_INCOMPLETE_LATTICE_STREAM` (`rc=74`) |
