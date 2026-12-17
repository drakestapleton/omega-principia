# Experiment 6 Receipt: Exact Two-Species (F, H) Casimir-Weighted Weingarten Continuous-Time Kotecky-Preiss Theorem for 3+1D SU(3) Kogut-Susskind Yang-Mills

- **Date (UTC):** `2026-12-17`
- **Campaign:** `ym_wave_20261217` (Wave 2, Milestone 6)
- **Stem:** `ym_su3_ks_2species_casimir_ct_kp`
- **Hardware Scope:** `CPU_ONLY` (bit-exact across Apple Silicon ARM64 `a64macos` and DGX Spark AArch64 `a64linux`; GPU `NOT_RUN`, `XID_DELTA=0` N/A)
- **Clay Continuum Boundary:** Infinite-volume 3+1D Hamiltonian lattice $\mathbb{Z}^3 \times \mathbb{R}$ at fixed spatial spacing $a_s > 0$. Physical weak coupling ($\beta = 6.00$, $\lambda = 1.5$) and the continuum limit $a_s \to 0$ remain open (`clay_solved=0`, `as_to_0_open=1`).
- **Zenodo Status:** `STAGED_AWAITING_ZENODO_403_COOLDOWN` (`publish_bundle.sh --dry-run --zenodo-only` passed; `docs/library.json` untouched).

## What This Unlocks
This milestone upgrades Wave 1 `E1`'s single-species Weingarten CT-KP bound to an exact **two-species $(\mathcal{F}, \mathcal{H})$ Casimir-weighted Weingarten CT-KP theorem** in 100% zero-float Pure Seeded Omega (`OM-2`, `F64_COUNT=0`, Mac == Spark bit-exact):
1. **Exact 1,296-Tuple 2-Species Dichotomy & Sharp $\|P_\mathcal{H} V_p P_\mathcal{F}\| = \sqrt{3}$ Proof:** Decomposing $L^2(SU(3)) = \mathbb{C}|0\rangle \oplus \mathcal{H}_\mathcal{F} \oplus \mathcal{H}_\mathcal{H}$ ($C_2(\mathcal{F}) = 4/3$, $C_2(\mathcal{H}) \ge 3$, $2.25\times$ Casimir ratio) stratifies all $6^4 = 1,296$ nonzero plaquette transitions into `671` tuples with norm $\le 1$, `624` tuples with norm $\le \sqrt{3}$ (proving exact sharp witness $(\chi_{\mathbf{3}} + \chi_{\overline{\mathbf{3}}})/\sqrt{2}$ with $\|P_\mathcal{H} V_1 |\psi\rangle\|^2 = (1+1+4)/2 = 3$, explicitly refuting naive $\sqrt{2}$ in `NC4`), and the sole norm-6 tuple $(\mathcal{H}\to\mathcal{H})^4$ (`1` of `1,296`).
2. **Elimination of Norm-6 Vertices from $Y_\mathcal{F}$:** In the coupled two-species tree-graph fixed-point system $(Y_\mathcal{F}, Y_\mathcal{H})$, the sole norm-6 tuple $(\mathcal{H}\to\mathcal{H})^4$ has **zero** coefficient in the $Y_\mathcal{F}$ equation (every $\mathcal{F}$-anchored vertex has norm $\le \sqrt{3}$) and lives exclusively in $Y_\mathcal{H}$ under the $2.25\times$ larger Casimir denominator $\alpha_\mathcal{H} = 3 - m/4 - a_L$.
3. **New Infinite-Volume Convergence & Mass-Gap Records:**
   - $\lambda^*(m = 0.01) = 9.06511127 \times 10^{-4}$ (`1.207x` over `E1`'s `7.50867283e-4`, `2.91x` over M14, `2.40x` over M12, `6,119x` over KR100).
   - $\lambda^*(m = 5.00) = 7.4439723 \times 10^{-5}$ (`2.06x` over `E1` at `93.75%` of bare gap $16/3$).
   - Fixed $\lambda = 4 \times 10^{-4}$: $\Delta(\infty, 4\times 10^{-4}) \ge 3.298236$ (`61.8%` of bare gap $16/3$, `+0.929636` above `E1`'s `2.368600`).
   - Fixed $\lambda = 8 \times 10^{-4}$ (beyond `E1`'s convergence radius): $\Delta(\infty, 8\times 10^{-4}) \ge 0.753628$ (`14.1%` of bare gap).

## Certified 2-Species $(\mathcal{F},\mathcal{H})$ vs `E1` Frontier Table (Zero-Float `OM-2`)

| Target $m$ | `E1` $\lambda^*$ | `E6` $\lambda^*$ | Gain vs `E1` | Gain vs M14 |
|---:|---:|---:|---:|---:|
| `0.01` | `7.5087e-4` | `9.0651e-4` | `1.20x` | `2.91x` |
| `0.50` | `6.7948e-4` | `8.4217e-4` | `1.23x` | `2.70x` |
| `1.00` | `6.0800e-4` | `7.6645e-4` | `1.26x` | `2.46x` |
| `2.00` | `4.6500e-4` | `6.0178e-4` | `1.29x` | `1.93x` |
| `3.00` | `3.2200e-4` | `4.4127e-4` | `1.37x` | `1.41x` |
| `4.00` | `1.7900e-4` | `2.7088e-4` | `1.51x` | `0.87x` |
| `5.00` | `3.6000e-5` | `7.4440e-5` | `2.06x` | `0.23x` |

## Verification & Parity Receipts
1. **Zero-Float Pure-OM-2 Certifier (`experiments/ym_wave_20261217/e6_ks_2species_casimir_ct_kp/ym_su3_ks_2species_casimir_ct_kp_cert.om`):**
   - `omega-inspector scan --strict --json`: `rc=0`, `verdict="CLEAN"`, `F64_COUNT=0`.
   - MacBook ARM64 (`raw_logs/mac_arm64.txt`) == DGX Spark AArch64 (`raw_logs/spark_aarch64.txt`): bit-exact SHA-256 `474cde5fd264465bb7055b264f5ddca6d8c8813474e1109f4f3d138851554750`, `ALL_SU3_KS_2SPECIES_CASIMIR_CT_KP_GATES_PASS=1` (3 Pillars + `8/8` NCs PASS).
2. **Evidentia v2 (`OMEV02`) Zero-Axiom Formal Proof (`proofs/YmSu3Ks2SpeciesCasimirCtKp.{evp,omev2,goals.txt}`):**
   - `evidentia_kernel_v2 --verify-v2 proofs/YmSu3Ks2SpeciesCasimirCtKp.omev2 --no-axioms`: `OMEV02_KERNEL_V2_PASS profile=1 decls=68 slab_merkle_root=ac3653292f4a6e5558987aad88aa2120cbe1acea0e99c6bfb88facefb482b56c axiom_mask=0 declared_axioms=NONE`.
   - Cross-host bit-exact `.omev2` SHA-256 (`Mac == Spark`): `9d07c9b6e8b189db81980f46832233904153017352dee3c0889f6023129ee114`.
   - `sh publish_bundle.sh --verify-proof proofs/YmSu3Ks2SpeciesCasimirCtKp.evp`: `rc=0`.
   - **Broken-Proof Negative Controls (`proofs/e6_ks_2sp_neg/`):** `NegCircularE6.evp` (`rc=74`), `NegFakeFhNorm2.evp` (`rc=76`), `NegFakeCasimirEq.evp` (`rc=76`).
3. **OM-3, OM-4, Binder, and Stage S9 `OMSC01` Capsule:**
   - `ym_su3_ks_2species_casimir_ct_kp.om3c` (96B, `OM3C01_VERIFY_OK`), `YmSu3Ks2SpeciesCasimirCtKp.om4c` (128B, `OM4C01_VERIFY_OK`, 3 NCs `rc=73,76,74`).
   - `src/omsci_ym_su3_ks_2species_casimir_ct_kp_bind.om`: `omega-inspector CLEAN`, Mac == Spark `E6_KS_2SP_CASIMIR_OM4_BIND_PASS`, 1-byte tamper `rc=61`.
   - `paper/ym_su3_ks_2species_casimir_ct_kp.omp` (672B): Mac == Spark bit-exact `e7efbad83ba80b48add7a3e6b11e317647a46047aa1c60356a1bfe9805d8f149` (`x0=0x2bc29a3bc42fcda2`, `root=0x002655925b201abf`), `PAPER_LINT: PASS` (strict mode `0`), `OVERFULL_HBOX=0`, `publish_bundle.sh --dry-run --zenodo-only` `PASS`.

## Reproduction Commands
```sh
{ printf 'target a64macos\n'; cat experiments/ym_wave_20261217/e6_ks_2species_casimir_ct_kp/ym_su3_ks_2species_casimir_ct_kp_cert.om; } | ~/.local/bin/omc > /tmp/e6_cert && chmod +x /tmp/e6_cert && codesign -s - -f /tmp/e6_cert && /tmp/e6_cert
evidentia_kernel_v2 --verify-v2 proofs/YmSu3Ks2SpeciesCasimirCtKp.omev2 --no-axioms
sh publish_bundle.sh --verify-proof proofs/YmSu3Ks2SpeciesCasimirCtKp.evp
```
