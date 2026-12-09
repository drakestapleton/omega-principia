# Physically Matched 3-Grid 4D $\mathrm{SU}(3)$ $8\times 8$ GEVP, Zero-Shot Transfer & Continuum Extrapolation

## What This Unlocks

With only two lattice spacings, a straight line in $a^2$ always passes through both points with zero degrees of freedom — you cannot tell whether the physics actually lies on a smooth $O(a^2)$ continuum trajectory or whether a hidden lattice artifact is bending the curve. Adding a **third, finer physically matched spacing** (`Grid 3`: $L = 24$, $\beta = 6.2662$, half the lattice spacing of Grid 1 and $3/4$ of Grid 2) unlocks both a genuine **3-point continuum extrapolation ($a^2 \to 0$ with $\mathrm{dof} = 1$)** and a **blind $2:1$ zero-shot operator-transfer stress test**.

On **2,000 brand-new $24^4$ 4D $\mathrm{SU}(3)$ configurations** (`95.55 MiB` link payload per lattice) generated on DGX Spark's 48-SM GB10 GPU via 100% pure seeded `OM-2` (`vfio-pci` + ARM SMMUv3, zero C, zero `gcc`, zero CUDA, zero `nvidia.ko`), holding the physical box ($L a = 2.955\,r_0$), loop radii ($\{0.493, 0.985\}\,r_0$), diffusive APE smearing ($n_{\mathrm{APE}} \in \{16, 32, 48, 64\}$), and GEVP lag ($t_1 = 4 \leftrightarrow 0.493\,r_0$) fixed:

- **Zero-shot cross-grid transfer holds across a full $2:1$ lattice refinement:** Applying the frozen 8-probe eigenvector learned blindly on coarse Grid 1 ($L = 12, \beta = 5.85$) zero-shot to untouched fine Grid 3 ($L = 24, \beta = 6.2662$) beats Grid 3's baseline `P00` by **`z = +12.86`** on `[0..8]` (`z = +11.07` on `step_0->4`) while matching Grid 3's own local GEVP on the outward window (`z = +0.97`). Transferring Grid 2 ($L = 18$) zero-shot onto Grid 3 beats `P00` by **`z = +12.11`** and is statistically indistinguishable from Grid 3's local GEVP (`z = +0.65` on `[0..8]`, **`z = -0.13`** on outward `[4..8]`).
- **Clean 3-point continuum extrapolation ($a^2 \to 0$):** Raw outward lattice masses shrink monotonically as the lattice gets finer (`0.7933 ± 0.1030` $\to$ `0.5650 ± 0.0571` $\to$ `0.4227 ± 0.0867`). In common $r_0$ units on `[0.493, 0.985] r_0`, all three spacings align cleanly (`3.221 ± 0.418`, `3.441 ± 0.348`, `3.433 ± 0.704`), yielding a 3-point linear $O(a^2)$ continuum limit of **`r_0 m_cont = 3.577 ± 0.587` ($\chi^2/\mathrm{dof} = 0.010/1$)** and constant plateau **`r_0 m_const = 3.362 ± 0.250` ($\chi^2/\mathrm{dof} = 0.175/2$)**. Applying Grid 1's single frozen eigenvector zero-shot across all three spacings yields **`r_0 m_cont = 3.485 ± 0.587` ($\chi^2/\mathrm{dof} = 0.021/1$)**.
- **Short-distance $O(a^2)$ contact residual confirmed on a 3-point line:** When $\tau = 0$ is included (`[0, 0.985] r_0`), a constant fit fails (`chi2 = 12.27/2` for `GEVP_LOCAL`, `74.19/2` for `BASE`), while a linear $O(a^2)$ fit cleanly captures all three spacings (`chi2 = 1.096/1` for `GEVP_LOCAL` with slope `-9.65 ± 2.89`; `chi2 = 0.643/1` for `BASE` with slope `-27.41 ± 3.20`, nearly $3\times$ steeper UV contamination).
- **Drift-free, independent Monte Carlo statistics:** Grid 3 discovery (`10 x 100`) and untouched holdout (`10 x 100`) alternate 5 HOT + 5 COLD starts per half (`nTherm = 200`, `nSep = 5`, `nOr = 4`), clearing Madras–Sokal drift (`max|z_drift_corr| = 1.15` disc / `1.32` hold), HOT-vs-COLD parity (`z = +0.69`), and Arvesen U-statistic null controls (`max|z| <= 0.70` across all $\tau \in [0..12]$).

## Single Reproduction Command

```sh
sh experiments/su3_4d_grid3_blind/verify_all.sh
```

This single command audits all 4 pure `OM-2` programs with `omega-inspector scan --strict --json`, verifies `prereg_sha256.txt`, `freeze_sha256.txt`, and `raw_logs/SHA256SUMS.txt`, replays Grid 3 discovery + dual zero-shot transfer (`G1->G3` and `G2->G3`) bit-for-bit, audits `proofs/Su3Grid3BlindTransferLaw.lean` in Lean 4, and cross-checks all 3-point continuum extrapolations against `witness.json`.

## Summary Scorecards

### 1. Grid 3 Untouched Holdout (`L = 24, beta = 6.2662`, `1,000` configs, `K = 10`)

| Comparison | Window | $a_3 m_{\mathrm{ref}}$ | $a_3 m_{\mathrm{test}}$ | $\Delta(a_3 m)$ | Paired $z$ | Verdict |
|---|---|---:|---:|---:|---:|---|
| `BASE (P00) vs LOCAL` | `fit_[0..8]` | `0.6592 ± 0.0238` | `0.4753 ± 0.0266` | `+0.1840 ± 0.0150` | **`+12.27`** | Strong UV reduction |
| `BASE (P00) vs XFER_G1` ($2:1$) | `fit_[0..8]` | `0.6592 ± 0.0238` | `0.4796 ± 0.0256` | `+0.1796 ± 0.0140` | **`+12.86`** | Zero-shot G1 wins |
| `BASE (P00) vs XFER_G2` ($4:3$) | `fit_[0..8]` | `0.6592 ± 0.0238` | `0.4744 ± 0.0260` | `+0.1848 ± 0.0153` | **`+12.11`** | Zero-shot G2 wins |
| `LOCAL vs XFER_G1` ($2:1$) | `fit_[0..8]` | `0.4753 ± 0.0266` | `0.4796 ± 0.0256` | `-0.0043 ± 0.0023` | `-1.88` | Minor $O(a^2)$ tilt |
| `LOCAL vs XFER_G1` ($2:1$) | `fit_[4..8]` | `0.4227 ± 0.0867` | `0.4120 ± 0.0818` | `+0.0107 ± 0.0110` | **`+0.97`** | Matches on outward |
| `LOCAL vs XFER_G2` ($4:3$) | `fit_[0..8]` | `0.4753 ± 0.0266` | `0.4744 ± 0.0260` | `+0.0008 ± 0.0013` | **`+0.65`** | Matches local GEVP |
| `LOCAL vs XFER_G2` ($4:3$) | `fit_[4..8]` | `0.4227 ± 0.0867` | `0.4235 ± 0.0862` | `-0.0008 ± 0.0062` | **`-0.13`** | Indistinguishable |

### 2. Three-Point Continuum Extrapolation ($a^2 \to 0$)

| Physical Window & Arm | Grid 1 ($a_1^2 = 0.0607\,r_0^2$) | Grid 2 ($a_2^2 = 0.0270\,r_0^2$) | Grid 3 ($a_3^2 = 0.0152\,r_0^2$) | Constant Fit ($\mathrm{dof}=2$) | Linear $a^2 \to 0$ Limit ($\mathrm{dof}=1$) |
|---|---:|---:|---:|---:|---:|
| **`[0.493, 0.985] r_0` `GEVP_LOCAL`** | `3.221 ± 0.418` | `3.441 ± 0.348` | `3.433 ± 0.704` | `3.362 ± 0.250` ($\chi^2=0.175$) | **`3.577 ± 0.587`** ($\chi^2=0.010$) |
| **`[0.493, 0.985] r_0` `XFER_G1`** | `3.221 ± 0.418` | `3.403 ± 0.362` | `3.346 ± 0.664` | `3.328 ± 0.253` ($\chi^2=0.109$) | **`3.485 ± 0.587`** ($\chi^2=0.021$) |
| **`[0, 0.985] r_0` `GEVP_LOCAL`** | `3.618 ± 0.078` | `3.981 ± 0.069` | `3.860 ± 0.216` | `3.823 ± 0.050` ($\chi^2=12.27$) | **`4.213 ± 0.127`** ($\chi^2=1.096$) |
| **`[0, 0.985] r_0` `BASE (P00)`** | `4.232 ± 0.090` | `5.194 ± 0.076` | `5.354 ± 0.193` | `4.844 ± 0.056` ($\chi^2=74.19$) | `5.905 ± 0.136` ($\chi^2=0.643$) |

## Live 48-SM GB10 GPU & Formal Verification Receipts

### GPU Silicon Telemetry (`src/su3_gb10_vfio_grid3.om` via VFIO v6)
- scope: FULL_WORKLOAD_GPU_PASS
- workload_kind: full_workload
- domain: lattice_qcd
- lattice_shape: 24^4x4_links
- payload_bytes: 95551488
- sm121_sass_kernels: 7 binaries (512 B to 22,784 B), 4,606 disassembled lines via `nvdisasm -b SM121` with `0` invalid opcodes
- live_gpu_selftest: GPU_SELFTEST_PASS (`staple_diff=3.995e-7`, `or_diff=1.205e-5`, `ape12_diff=3.831e-5`, `loop_diff_max=1.448e-6`, `unit_err_max=6.277e-7`, `ape_gi_max=5.05e-8`, `time_loc_diff=0.0`, `b585_6x4_plaq=0.5790`)
- grid3_chains: `20/20` (`10` discovery + `10` untouched holdout, `100` configs each, `~93.5 s/chain`)
- XID_DELTA=0
- nvidia_mods: 0
- post_test_vec_rc: 0
- vfio_daemon_pid: 201107 (unchanged pre/post)

### Lean 4 Formal Verification Receipt
- lean_version: 4.36.0 (`-DwarningAsError=true`)
- file: `proofs/Su3Grid3BlindTransferLaw.lean`
- theorem_count: 59
- sorry_count: 0
- native_decide_count: 0
- axioms: [propext, Classical.choice, Quot.sound]
- negative_controls: 7 broken-model negative controls refuted in Lean kernel (`neg_ctrl_1_unmatched_grid3_lag_bias`, `neg_ctrl_2_linear_ape_scaling_fails_diffusion`, `neg_ctrl_3_raw_weight_transfer_g1_to_g3_fails`, `neg_ctrl_4_collinear_a2_extrapolation_singular`, `neg_ctrl_5_o_a4_curvature_breaks_linear_identity`, `neg_ctrl_6_nonpositive_spectral_weight_beats_ground_state`, `neg_ctrl_7_naive_se_underestimates_autocorr_var`)

- Preregistration: [`PREREGISTRATION.md`](PREREGISTRATION.md) (`SHA-256: 757890f0...`) · Derivation & provenance ledger: [`DERIVATION.md`](DERIVATION.md) · Machine-readable summary: [`witness.json`](witness.json).

> **Author & Provenance Note:** M. Drake Stapleton is the sole human author. Reproduced in full by `sh experiments/su3_4d_grid3_blind/verify_all.sh`.
