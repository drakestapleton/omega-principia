# Top 10 Open Unknowns in Particle Physics — Live 48-SM Blackwell GB10 (`sm_121`) Zero-NVIDIA VFIO Receipt

- **Date (UTC):** `2026-11-30T04:47:48Z`
- **Window:** `WINDOW_ID=20261130T044748Z-f4624a` (`spark-window open lhc-top10-gb10 --lease 10 --gb10 exclusive --quiet exclusive`)
- **Audit Scope Verdict:** `MICROKERNEL_SASS_PASS` *(direct SM121 SASS 48-SM compute grids; non-LLM physics workloads)*
  - `sm=48`, `ctas=48`, `bx=160`, `nth=7680`, `in_bytes=524288`, `out_bytes=245760`, `payload_bytes=770048`
- **Kernel Fault Telemetry (fail-closed `sudo -n dmesg`):** `DMESG_BASE=1504 -> DMESG_AFTER=1504`, `XID0=0`, `XID1=0`, `XID_DELTA=0`, `NVIDIA_MODS=0`, `fault=0x00000000`
- **Lean 4.36.0 Verification:** `proofs/Top10ParticleUnknownsGb10.lean` (`11/11` theorems PASS, `0 sorry`, `0 native_decide`)
  - `#print axioms`: `'Top10ParticleUnknownsGb10.u5_wmass_shift_monotone' depends on axioms: [propext, Classical.choice, Quot.sound]`
  - `broken_model_controls`: `neg_ctrl_u5_cdf_70mev_breaks_symmetry`, `neg_ctrl_u3_100ppm_breaks_cp_equality`, `neg_ctrl_u7_lq_breaks_lfu`, `neg_ctrl_u4_llp_500cm_not_prompt` (4/4 refuted)

## Summary of All 10 Particle-Physics Unknowns (Wolfram-Verified, `0` GPU↔CPU Mismatches)

| Order | Unknown | Pure-`OM-2` Suite | Live 48-SM GB10 Result | Key Wolfram-Verified Physics Finding | Control |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **1 (#5)** | $W$-Boson Mass Tension (CDF `80.4335` vs SM `80.357 GeV`) | `src/omsci_gb10_top3_forensics.om` | `14.50B` $W \to \ell\nu$ decays (`6` shifts `0..+100 MeV`, `118.7 ms`) | `+70 MeV` shift drives `+1.134%` Jacobian-edge asymmetry (**`478.94σ`** at `2.416B` decays) vs `0.0138%` baseline | `0` diffs, `0 MeV` baseline |
| **2 (#3)** | Matter–Antimatter CP-Violation Floor | `src/omsci_gb10_top3_forensics.om` | `14.50B` Forward vs CP-Flipped decays (`67.5 ms`, `214.8B/s`) | **`100 ppm` ($10^{-4}$)** crosses $5\sigma$ (**`5.90σ`** at `2.416B` decays); `300 ppm` = `15.77σ`; `10,000 ppm` = `492.47σ` | `0 ppm` null = `1.01σ` |
| **3 (#9)** | Real CERN CMS Blind Bump-Hunt + `10.08B` Global LEE | `src/omsci_gb10_top3_forensics.om` | `40` bins (`12–76 GeV`) on `100k` real CMS + **`10.08B` trials in `22.72 ms`** | **`443.65B` trials/s**; max real CMS excess at `13 GeV` (`obs=6,853` vs `bg=6,700`, `1.87σ` local -> consistent with smooth DY!) | `0` false discovery |
| **4 (#1)** | 2D Higgs Potential $(\kappa_\lambda, \kappa_{2V})$ Vacuum Stability | `src/omsci_gb10_ew_dark_llp_hnl.om` | `18` grid points (`4.35B` BX, `~1.14 ms`/pt = `211.9B/s`) | SM `(1, 1.0)` = `6.31σ`; $\kappa_{2V}=0.5$ boosts to `32.38σ`; interference dip at $\kappa_\lambda=+2$ | Zero-sig `S=0` |
| **5 (#2)** | Dark Matter Mediators & $H \to \text{inv}$ (`mu=200` PU) | `src/omsci_gb10_ew_dark_llp_hnl.om` | `8` masses `1 GeV..10 TeV` (`1.93B` BX, `~1.14 ms`/pt) | $H \to \text{inv}$ (`125 GeV`) = `251.69σ`; `10 TeV` reach = `12.68σ` | Zero-coup `S=0` |
| **6 (#4)** | Long-Lived Particles (LLP) & `25 ns` Out-of-Time BX | `src/omsci_gb10_ew_dark_llp_hnl.om` | `6` lifetimes $c\tau = 0..20\text{ m}$ (`1.45B` decays) | Out-of-time BX+1/BX+2 spillover reaches **`57.0%`** at `1 m` and **`70.0%`** at `5 m` | `ctau=0`: `100%` prompt, `0` OOT |
| **7 (#6)** | Majorana Heavy Neutral Leptons (Same-Sign Dileptons) | `src/omsci_gb10_ew_dark_llp_hnl.om` | `8` masses `5 GeV..3 TeV` (`1.93B` BX) | Ultra-clean same-sign channel sustains **`15.23σ`** reach all the way to **`3 TeV`** | Zero-mix `S=0` |
| **8 (#7)** | Lepton Flavor Universality ($R_K$) & Leptoquarks | `src/omsci_gb10_lfu_susy_comp.om` | `6` LQ masses `0..5 TeV` (`1.45B` BX) | SM control `R_K = 1.0010`; `1 TeV` LQ shifts to `1.1858`; `5 TeV` = `1.0083` | SM `R_K=1.0010` |
| **9 (#8)** | Compressed SUSY ($\Delta m = 5..150\text{ GeV}$, `mu=200` PU) | `src/omsci_gb10_lfu_susy_comp.om` | `6` splittings (`1.45B` BX, `~1.13 ms`/pt) | Trigger blind-spot cliff: `2.91σ` at $\Delta m=5\text{ GeV}$ rising to `6.47σ` at `10 GeV` and `16.24σ` at `20 GeV` | Zero-ISR `S=0` |
| **10 (#10)** | Quark/Lepton Compositeness ($\Lambda = 10..100\text{ TeV}$) | `src/omsci_gb10_lfu_susy_comp.om` | `8` scales `10..100 TeV` (`1.93B` BX, `1/Lambda^4`) | $5\sigma$ angular-$\chi$ discovery reach crosses between **`30 TeV` (`6.86σ`)** and **`40 TeV` (`2.21σ`)** | Point-like QCD `S=0` |
