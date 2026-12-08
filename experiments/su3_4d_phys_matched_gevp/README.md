# Physically Matched 4D SU(3) $8\times 8$ GEVP & Cross-Grid Weight Transfer

## What This Unlocks

Imagine trying to check whether two pianos are tuned to the exact same note while recording one with a tiny lapel mic from 2 meters away and the other with a boom mic from 3 meters away. Unless I scale the microphones' spacing, aperture, and sampling window together, any shift in pitch could just be the different rooms and microphones talking instead of the physics.

In my previous two-spacing test (`experiments/su3_4d_gevp_cross_corr`), keeping loop sizes fixed in lattice grid steps made the probes physically shrink as the grid got finer. Here, **I match every physical scale across a $3:2$ lattice refinement on 8,800 brand-new 4D $\mathrm{SU}(3)$ configurations generated on DGX Spark's 48-SM GB10 GPU via 100% pure seeded `OM-2` (`vfio-pci` + ARM SMMUv3, zero C, zero CUDA, zero `nvidia.ko`)**, and test **zero-shot cross-grid weight transfer**:

- **Zero-shot cross-grid transfer works across lattice spacings:** Taking the $8$-probe eigenvector learned blindly on Grid 1 ($\beta = 5.85, L = 12$) and applying it zero-shot to untouched Grid 2 ($\beta = 6.0754, L = 18$) beat Grid 2's small-probe baseline `P00` by **`z = 17.04`** on the matched window `[0..6]` (`z = 23.96` on `step_0->1`) while agreeing closely with Grid 2's own locally trained GEVP (`z = -1.03` on `[0..6]`, `z = +0.59` on outward `[3..6]`).
- **Clean continuum scaling in physical units ($r_0 m$):** Unlike the earlier fixed-lattice-unit run, raw lattice masses now shrink monotonically by $2/3$ as the spacing shrinks (`0.7933 ± 0.1030` $\to$ `0.5650 ± 0.0571` on `[0.493, 0.985] r_0`). Converted into common $r_0$ units, both spacings agree closely on the outward matched window (**`r_0 m = 3.22 ± 0.42` vs `3.44 ± 0.35`, `z = -0.40`**), compatible with a common scalar $0^{++}$ state within holdout precision.
- **Drift-free, independent Monte Carlo statistics:** All four `2,000`-config discovery and holdout slices alternate 5 HOT + 5 COLD starts per half, run `200` thermalization sweeps + `4` over-relaxation steps per sweep, and clear the Madras–Sokal $\tau_{\mathrm{int}}(P_3)$ drift check (`max|z_drift_corr| <= 2.57`, `HOT_VS_COLD |z| <= 0.93`).

## Single Reproduction Command

```sh
sh experiments/su3_4d_phys_matched_gevp/verify_all.sh
```

This single command audits all three pure `OM-2` programs with `omega-inspector scan --strict`, compiles and replays the trainer & 4-arm evaluator on `8,800` live GB10 gauge logs (`SHA256SUMS.txt` + `freeze_sha256.txt`), verifies all 63 theorems and 6 broken-model negative controls in Lean 4 with `-DwarningAsError=true` and `#print axioms`, and checks `< 2e-5` parity with the independent Python oracle against `witness.json`.

## Summary Scorecards (Live 48-SM GB10 Ensembles)

| Ensemble | Configs (`Disc + Hold`) | Matched Probes & Lag | GEVP Rank / $\lambda_1$ | `BASE (P00) vs LOCAL` (`fit_[0..2t1]`) | `BASE (P00) vs XFER` (`fit_[0..2t1]`) | `LOCAL vs XFER` (`fit_[t1..2t1]`) | Outward `r_0 m` (`LOCAL` / `XFER`) | Max `|z_drift_corr|` |
|---|---|---|---|---:|---:|---:|---:|---:|
| **Haar $\beta = 0, L = 12$** | `800 + 0` (`16 x 50`) | Null control | `rank=6`, `0.0379 ± 0.0107` | — | — | — | `NO_SIGNAL_REJECTED` | `2.28` |
| **Grid 1 $\beta = 5.85, L = 12$** | `2,000 + 2,000` | $R\in\{2,4\}, n\in\{4..16\}, t_1=2$ | `rank=3`, `0.1820 ± 0.0071` | `+0.1512 ± 0.0159` (**`z=9.53`**) | `+0.1444 ± 0.0181` (**`z=8.00`**) | `-0.0045 ± 0.0116` (`z=-0.39`) | **`3.22 ± 0.42`** / **`3.24 ± 0.40`** | `1.54` / `2.48` |
| **Grid 2 $\beta = 6.0754, L = 18$** | `2,000 + 2,000` | $R\in\{3,6\}, n\in\{9..36\}, t_1=3$ | `rank=3`, `0.1357 ± 0.0073` | `+0.1992 ± 0.0127` (**`z=15.68`**) | `+0.1968 ± 0.0115` (**`z=17.04`**) | `+0.0063 ± 0.0106` (`z=+0.59`) | **`3.44 ± 0.35`** / **`3.40 ± 0.36`** | `1.25` / `2.57` |

- **Cross-grid outward continuum agreement (`[0.493, 0.985] r_0`):** `GEVP_LOCAL` shifts by `diff_r0m = -0.220 ± 0.544` (`z = -0.40`); `GEVP_XFER` shifts by `diff_r0m = -0.163 ± 0.542` (`z = -0.30`).
- **Zero-separation UV / $O(a^2)$ contact residual (`[0, 0.985] r_0`):** When $\tau = 0$ is included in `fit_[0..2t1]`, a residual short-distance shift remains (`3.618 ± 0.078` vs `3.981 ± 0.069`, `z = -3.50` for `GEVP_LOCAL`, compared with `4.232 ± 0.090` vs `5.194 ± 0.076`, `z = -8.16` for untuned `BASE`), disappearing once $\tau = 0$ is excluded.
- **Arvesen independent-pair null controls (`max|z|` across all $\tau$):** Grid 1 `1.23 / 1.50 / 1.33 / 1.18`; Grid 2 `0.92 / 1.15 / 1.07 / 1.04` (zero cross-chain leakage).

## Live 48-SM GB10 GPU & Formal Verification Receipts

### GPU Silicon Telemetry (`src/su3_gb10_vfio_phys.om` via VFIO v6)
- scope: FULL_WORKLOAD_GPU_PASS
- workload_kind: full_workload
- domain: lattice_qcd
- lattice_shape: 18^4x4_links
- payload_bytes: 30233088
- sm121_sass_kernels: 7 binaries (0.5 KiB to 22.8 KiB), 4,613 disassembled lines via nvdisasm -b SM121 with 0 invalid opcodes
- live_gpu_selftest: GPU_SELFTEST_PASS (staple_diff=3.995e-7, ape12_diff=3.831e-5, unit_err_max=6.277e-7, b585_6x4_plaq=0.5790, workload_kind=full_workload, payload_bytes=30233088, XID_DELTA=0)
- XID_DELTA=0
- nvidia_mods: 0
- post_test_vec_rc: 0
- vfio_daemon_pid: 201107 (unchanged pre/post)

### Lean 4 Formal Verification Receipt
- lean_version: 4.32.2 (also verified on 4.36.0 with `-DwarningAsError=true`)
- file: `proofs/Su3PhysMatchedGevpLaw.lean`
- theorem_count: 63
- sorry_count: 0
- native_decide_count: 0
- axioms: [propext]
- negative_controls: 6 broken-model negative controls refuted/rejected in Lean kernel (`neg_ctrl_1_unmatched_lag_bias`, `neg_ctrl_2_unmatched_ape_diffusion`, `neg_ctrl_3_raw_weight_transfer_breaks_invariance`, `neg_ctrl_4_nonpositive_weight_beats_ground_state`, `neg_ctrl_5_zero_corr_haar_trivial`, `neg_ctrl_6_naive_se_underestimates_autocorr_var`)

- Full mathematical derivation, thermalization tables, and imported-vs-established provenance ledger: [`DERIVATION.md`](DERIVATION.md) · Machine-readable summary: [`witness.json`](witness.json).

> **Author & Provenance Note:** M. Drake Stapleton is the sole human author. Reproduced in full by `sh experiments/su3_4d_phys_matched_gevp/verify_all.sh`.
