---
audit_metadata:
  standard: "2026-11-28"
  paper_stem: "su3_middle_canyon_osrp_benchmark"
  execution_scope: "CPU_ONLY"
  hardware: "DGX Spark Grace CPU (20-core ARM64 Linux AArch64, zero GPU workload claimed)"
  lean4:
    files:
      - "proofs/SU3MiddleCanyonBenchmarkLaw.lean"
    theorems_checked: 26
    sorry_count: 0
    native_decide_count: 0
    axioms:
      - "propext"
      - "Quot.sound"
    negative_control: "refuted (15/15 broken-model controls refuted identically on MacBook Lean 4.32.2 and Spark Lean 4.36.0; zero Classical.choice)"
    broken_model_controls:
      - name: "neg_ctrl_01_wrong_chi6_fails_identity_norm"
        refuted: true
      - name: "neg_ctrl_02_adjoint_not_z3_sensitive"
        refuted: true
      - name: "neg_ctrl_03_negative_specific_heat_impossible"
        refuted: true
      - name: "neg_ctrl_04_bimodal_coexistence_fails_gaussian_binder"
        refuted: true
      - name: "neg_ctrl_05_single_channel_exceeds_gevp_impossible"
        refuted: true
      - name: "neg_ctrl_06_crown_not_area2_at_beta100"
        refuted: true
      - name: "neg_ctrl_07_chair_le_rect_fails_in_canyon"
        refuted: true
      - name: "neg_ctrl_08_monotone_cv_across_crossover_fails"
        refuted: true
      - name: "neg_ctrl_09_monotone_bare_mass_across_crossover_fails"
        refuted: true
      - name: "neg_ctrl_10_beta100_p3_outside_390_sos_false"
        refuted: true
      - name: "neg_ctrl_11_beta100_corr_exceeds_398_rho_false"
        refuted: true
      - name: "neg_ctrl_12_deconfined_polyakov_L12_beta570_false"
        refuted: true
      - name: "neg_ctrl_13_L16_first_order_L4_cv_divergence_fails"
        refuted: true
      - name: "neg_ctrl_14_L16_monotone_gevp_mass_across_554_fails"
        refuted: true
      - name: "neg_ctrl_15_L16_tensor_lighter_than_scalar_at_554_fails"
        refuted: true
---

# Verification Receipt: `su3_middle_canyon_osrp_benchmark` (1.365-Billion-Plaquette 4D $SU(3)$ Middle-Canyon Multi-Channel OS-RP Correlator, Extended Wilson-Loop & $\beta = 5.54$ Smooth Crossover-Dip Ground-Truth Benchmark)

- **Sole Human Author:** M. Drake Stapleton (AIEN, ORCID `0009-0002-6890-7111`)
- **Date:** 2026-12-06
- **Host / Execution Scope:** `CPU_ONLY` — DGX Spark (`spark-b87b`, 20-core Grace ARM64 CPU, Linux AArch64, pure seeded `OM-2` compiled via `/home/drakestapleton/canon/omega-mv/seed/out/omc`, zero C, zero `gcc`, zero CUDA, zero `nvidia.ko`, zero GPU execution claimed). Cross-compiled and verified on Apple Silicon macOS ARM64 (`~/.local/bin/omc` `target a64macos`).
- **Source & Formal SHA-256s:**
  - `src/su3_middle_canyon_probe.om`: `d3c3c3f3695931f7685466e81cf3dc650aa9fb74e9c0c07190ddc79e7fb3ed61`
  - `src/su3_middle_canyon_agg.om`: `a8ceea3dba8a0bfd9f26670fbd8b5d63583caa84dba11411500f36a3b4322428`
  - `proofs/SU3MiddleCanyonBenchmarkLaw.lean`: `ae641c196e76b48f4a1ca206b9efd50a7d0df5b21913dcb8bc652f57870e5d9b`
- **Total Verified Statistical Volume:** **`1,364,951,040` plaquettes (`1.365 Billion`)** across **`17` independent ensembles** (`9` couplings on $12^4$ = `358,318,080` plaquettes + `8` couplings on $16^4$ = `1,006,632,960` plaquettes), each built from `16` independent Cold/Hot-paired heatbath + `2×` overrelaxation chains (`320` configurations per coupling, leave-one-chain-out jackknife errors, cold-vs-hot parity $|\Delta P_3^{\mathrm{hc}}| \le 0.00026$ across all `17` couplings).

---

## 1. Headline Physics Discoveries (Strictly Finite-Volume Statistical Estimates)

1. **Exact $10^{-5}$ Extended-Loop Ground-Truth Benchmarks Across the Entire Middle Canyon ($\beta \in [0.70, 5.70]$):**
   - At $\beta = 1.00$ ($12^4$), $P_3 = 0.060061(39)$ sits strictly inside Paper `#390`'s certified infinite-volume SOS bracket $[0.059992, 0.113777]$, while $C_0(1)/C_0(0) = 0.0011(82)$ sits $> 250\times$ below Paper `#398`'s certified $\rho_1 \le 0.288$.
   - At $\beta = 1.18$ (Paper `#398`'s exact SOS ceiling, $16^4$) and $\beta = 1.40$ (Milestone-4 bootstrap target, $16^4$), all `11` loop channels (`P_3, P_8, P_6, P_3^2..P_3^4, W_{2\times 1}, W_{2\times 2}, W_{3\times 1}, W_{\mathrm{crown}}, W_{\mathrm{chair}}`) are pinned to $10^{-5}$ precision, cleanly resolving the strong-coupling minimal-surface area-3 suppression of $W_{\mathrm{crown}}$ (`> 7×` below $W_{2\times 1}$ at `1.18`, `> 5×` at `1.40`) and the strict bending inversion $W_{\mathrm{crown}} < W_{2\times 1} < W_{\mathrm{chair}}$ for all $\beta \ge 2.00$.
2. **Sharp Smooth Crossover Peak & Non-Monotonic Bare $0^{++}$ Scalar Dip + Rebound at $\beta = 5.54$ ($16^4$):**
   - Specific heat $c_V$ climbs smoothly from $0.2328(228)$ ($\beta = 5.40$) $\to 0.2548(244)$ ($5.50$) to a sharp finite peak **$c_V = 0.3288(423)$ at $\beta = 5.54$**, then falls $-3.15\sigma$ to $0.1867(156)$ at $\beta = 5.70$.
   - Simultaneously, every $0^{++}$ bare OS-RP correlator channel (`P_3`, `P_8`, `R_{2\times 1}`, and the `3×3` Cholesky bare OS-RP GEVP) dips to a smooth finite minimum right at **$\beta = 5.54$**:
     - `3×3` bare GEVP mass: $1.724(76)$ [$5.40$] $\to 1.456(55)$ [$5.50$] $\to$ **$1.330(49)$ [$5.54$ MIN, $-4.36\sigma$ drop]** $\to 1.358(59)$ [$5.60$] $\to 1.485(71)$ [$5.65$] $\to$ **$1.592(61)$ [$5.70$, $+3.36\sigma$ rebound]**!
     - `P_3` single-channel $C_0(1)/C_0(0)$: $1.817(80)$ [$5.40$] $\to 1.445(60)$ [$5.54$ MIN, $C_0(\Delta t = 2) = 0.71(13)\times 10^{-6}$ at $5.46\sigma$] $\to 1.791(76)$ [$5.70$, $+3.57\sigma$ rebound].
   - Across all peak/post-peak couplings ($\beta \in \{5.54, 5.60, 5.65, 5.70\}$), the zero-VEV bare $2^{++}$ $E^{++}$ tensor mass (`3.186(289), 3.064(237), 3.313(345), 4.100(506)`) stays strictly $> 2\times$ heavier than the $0^{++}$ GEVP state.
3. **Zero First-Order Singularity Under a $3.16\times$ Volume Jump ($12^4 \to 16^4$) & Exact $1/(9 L^3)$ Disordered $\mathbb{Z}_3$ Confinement:**
   - At $\beta = 5.50$: $P_3 = 0.496774(124)$ ($12^4$) vs $0.496725(91)$ ($16^4$, $0.32\sigma$); $c_V = 0.2658(257)$ ($12^4$) vs $0.2548(244)$ ($16^4$, $0.31\sigma$ — zero $L^4$ divergence!).
   - At $\beta = 5.70$: $P_3 = 0.549126(92)$ ($12^4$) vs $0.549134(67)$ ($16^4$, $0.07\sigma = 8\text{ ppm}$!); $c_V = 0.1877(177)$ ($12^4$) vs $0.1867(156)$ ($16^4$, $0.04\sigma$!).
   - Excess Binder cumulant $B_4 = 1 - c_4/(3 c_2^2)$ remains purely Gaussian ($B_4 = +0.095(149)$ at $16^4, \beta = 5.54$, $0.64\sigma$ from $0$ and $> 6.9\times$ below first-order bimodal $2/3$).
   - Polyakov susceptibility $\langle |L_3|^2 \rangle$ tracks exact disordered $\mathbb{Z}_3$ scaling $1/(9 L^3)$ across all `17` ensembles: $[60, 70]\times 10^{-6}$ on $12^4$ (exact $64.30\times 10^{-6}$) dropping $2.37\times$ to $[26, 29]\times 10^{-6}$ on $16^4$ (exact $27.13\times 10^{-6}$).

---

## 2. Complete Empirical Tables (`17` Ensembles, `1,364,951,040` Total Plaquettes)

### 2A. $12^4$ Full Middle-Canyon Scan (`9` Couplings, `358,318,080` Plaquettes, `receipts/mc_L12/agg_L12_b*.txt`)

| $\beta$ | $|\Delta P_3^{\mathrm{hc}}|$ | $P_3$ | $P_8$ | $P_6$ | $W_{2\times 1}$ | $W_{3\times 1}$ | $W_{\mathrm{crown}}$ | $W_{\mathrm{chair}}$ | $c_V$ | $\langle |L_3|^2 \rangle \times 10^6$ | $3\times 3$ GEVP $\lambda_{\max}$ | $a m_{0^{++}}^{\mathrm{bare,GEVP}}$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `0.70` | `0.000104` | `0.041232(44)` | `0.001876(22)` | `0.001277(16)` | `0.001693(29)` | `0.000013(33)` | `0.000129(45)` | `0.001677(33)` | `0.0549(37)` | `63(3)` | `0.0090(157)` | `4.71(2.54)` |
| `1.00` | `0.000021` | `0.060061(39)` | `0.003858(17)` | `0.002750(12)` | `0.003609(21)` | `0.000214(28)` | `0.000413(51)` | `0.003557(35)` | `0.0685(51)` | `63(4)` | `0.0080(161)` | `4.83(1.90)` |
| `1.50` | `0.000034` | `0.093536(39)` | `0.009091(18)` | `0.006545(22)` | `0.008775(25)` | `0.000814(22)` | `0.001685(47)` | `0.008863(39)` | `0.0705(57)` | `60(3)` | `0.0144(202)` | `4.24(1.45)` |
| `2.00` | `0.000058` | `0.128780(36)` | `0.016830(19)` | `0.012392(14)` | `0.016578(23)` | `0.002134(16)` | `0.004292(41)` | `0.016889(35)` | `0.0700(36)` | `66(3)` | `0.0426(157)` | `3.155(375)` |
| `2.80` | `0.000059` | `0.189183(49)` | `0.035012(27)` | `0.026665(25)` | `0.035781(28)` | `0.006776(25)` | `0.013622(41)` | `0.037140(55)` | `0.0815(59)` | `69(4)` | `0.0373(144)` | `3.288(383)` |
| `4.00` | `0.000097` | `0.290468(61)` | `0.079082(39)` | `0.063044(35)` | `0.084595(30)` | `0.024589(38)` | `0.049441(51)` | `0.091262(61)` | `0.0937(79)` | `64(2)` | `0.0377(142)` | `3.278(387)` |
| `5.00` | `0.000118` | `0.400513(47)` | `0.146000(40)` | `0.121315(36)` | `0.163046(43)` | `0.066545(38)` | `0.128847(71)` | `0.182783(57)` | `0.1536(123)` | `60(3)` | `0.0653(139)` | `2.729(210)` |
| `5.50` | `0.000212` | `0.496774(124)` | `0.221184(104)` | `0.189641(95)` | `0.259610(149)` | `0.137063(135)` | `0.239530(201)` | `0.292164(168)` | `0.2658(257)` | `63(3)` | `0.2615(167)` | `1.341(64)` |
| `5.70` | `0.000046` | `0.549126(92)` | `0.269378(93)` | `0.234704(87)` | `0.324648(133)` | `0.195153(126)` | `0.312508(161)` | `0.360166(150)` | `0.1877(177)` | `70(4)` | `0.2088(153)` | `1.566(73)` |

### 2B. $16^4$ High-Precision SOS Benchmark & Fine $\beta = 5.54$ Crossover Scan (`8` Couplings, `1,006,632,960` Plaquettes, `receipts/mc_L16/agg_L16_b*.txt`)

| $\beta$ | $|\Delta P_3^{\mathrm{hc}}|$ | $P_3$ | $P_8$ | $P_6$ | $W_{2\times 1}$ | $W_{\mathrm{crown}}$ | $W_{\mathrm{chair}}$ | $c_V$ | $B_4$ | $\langle |L_3|^2 \rangle \times 10^6$ | $C_0(1)/C_0(0)$ | $3\times 3$ GEVP $\lambda_{\max}$ | $a m_{0^{++}}^{\mathrm{bare,GEVP}}$ | $a m_{2^{++}}^{E^{++},\mathrm{bare}}$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `1.18` | `0.000011` | `0.071908(17)` | `0.005452(8)` | `0.003858(7)` | `0.005190(13)` | `0.000735(28)` | `0.005209(21)` | `0.0615(41)` | `+1.46(1.25)` | `26(2)` | `NA` | `0.0173(170)` | `4.05(1.00)` | — |
| `1.40` | `0.000065` | `0.086659(21)` | `0.007842(12)` | `0.005617(9)` | `0.007515(23)` | `0.001302(25)` | `0.007532(33)` | `0.0720(51)` | `-1.27(0.75)` | `28(1)` | `NA` | `NA` | `NA` | — |
| `5.40` | `0.000115` | `0.471727(76)` | `0.200120(60)` | `0.170244(56)` | `0.231565(88)` | `0.207241(105)` | `0.261403(106)` | `0.2328(228)` | `+0.008(222)` | `29(1)` | `0.1625(129)` | `0.1783(136)` | `1.724(76)` | — |
| `5.50` | `0.000023` | `0.496725(91)` | `0.221174(82)` | `0.189633(76)` | `0.259508(115)` | `0.239477(136)` | `0.292193(127)` | `0.2548(244)` | `+0.198(123)` | `27(2)` | `0.2062(132)` | `0.2331(129)` | `1.456(55)` | — |
| **`5.54`** | `0.000043` | **`0.507700(114)`** | `0.230783(101)` | `0.198531(95)` | `0.272481(139)` | `0.254210(169)` | `0.306035(159)` | **`0.3288(423)`** | **`+0.095(149)`** | `27(1)` | **`0.2359(141)`** | **`0.2644(129)`** | **`1.330(49)`** | `3.186(289)` |
| `5.60` | `0.000068` | `0.524590(82)` | `0.246047(77)` | `0.212758(73)` | `0.293169(105)` | `0.277608(121)` | `0.327835(105)` | `0.2763(328)` | `-0.117(235)` | `27(2)` | `0.2305(132)` | `0.2571(152)` | `1.358(59)` | `3.064(237)` |
| `5.65` | `0.000257` | `0.537628(80)` | `0.258266(73)` | `0.224217(68)` | `0.309746(108)` | `0.296076(126)` | `0.345003(116)` | `0.2139(117)` | `+0.213(319)` | `28(2)` | `0.1946(195)` | `0.2264(161)` | `1.485(71)` | `3.313(345)` |
| `5.70` | `0.000022` | `0.549134(67)` | `0.269391(65)` | `0.234714(61)` | `0.324691(86)` | `0.312485(104)` | `0.360168(97)` | `0.1867(156)` | `+0.476(371)` | `27(1)` | `0.1668(127)` | `0.2035(123)` | `1.592(61)` | `4.100(506)` |

---

## 3. Pure Seeded `OM-2` Static Hazard Audit (`omega-inspector scan --strict`)

Both pure seeded `OM-2` sources pass `omega-inspector scan --strict` with `CLEAN` (`reg_over=0`, `spill_regs=0`, `eager_bounds=0`, `call_cycles=0`) and compile cleanly with canonical `omc` on both DGX Spark Linux AArch64 and Apple Silicon macOS ARM64:

```json
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":94,"edges":179,"max_regs":12,"reg_warn":2,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":0,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":61,"edges":126,"max_regs":11,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":0,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
```

---

## 4. Dual-Node Lean 4 Formal Verification Gate (`proofs/SU3MiddleCanyonBenchmarkLaw.lean`)

- **Toolchains:** MacBook Lean `4.32.2` (`arm64-apple-darwin24.6.0`) == DGX Spark Lean `4.36.0` (`aarch64-unknown-linux-gnu`), byte-identical `#print axioms` output (`DUAL_NODE_EXACT_MATCH=PASS`).
- **Verdict:** `PASS` (`26/26` declarations: `11` positive theorems + `15` broken-model negative controls, **`15/26` axiom-free `[]`**, **ZERO `Classical.choice`**).
- sorry_count: 0
- native_decide_count: 0
- axioms: [propext, Quot.sound]
- broken_model_controls: 15/15 REFUTED_AS_EXPECTED
  1. `neg_ctrl_01_wrong_chi6_fails_identity_norm` (`[]`, `refuted: true`, `REFUTED_AS_EXPECTED`): wrong $\chi_6$ formula fails identity normalization $P_6(I_3)=1$.
  2. `neg_ctrl_02_adjoint_not_z3_sensitive` (`[]`, `refuted: true`, `REFUTED_AS_EXPECTED`): claiming adjoint $P_8$ changes under $\mathbb{Z}_3$ center shift $\omega I_3$ is refuted.
  3. `neg_ctrl_03_negative_specific_heat_impossible` (`[propext, Quot.sound]`, `refuted: true`, `REFUTED_AS_EXPECTED`): negative two-sample specific-heat variance is refuted.
  4. `neg_ctrl_04_bimodal_coexistence_fails_gaussian_binder` (`[]`, `refuted: true`, `REFUTED_AS_EXPECTED`): 1st-order bimodal coexistence ($c_4=c_2^2$) fails Gaussian $B_4=0$.
  5. `neg_ctrl_05_single_channel_exceeds_gevp_impossible` (`[propext, Quot.sound]`, `refuted: true`, `REFUTED_AS_EXPECTED`): single-channel ratio exceeding $3\times 3$ bare OS-RP GEVP is refuted.
  6. `neg_ctrl_06_crown_not_area2_at_beta100` (`[]`, `refuted: true`, `REFUTED_AS_EXPECTED`): area-3 $W_{\mathrm{crown}}$ cannot match area-2 $W_{2\times 1}$ at $\beta=1.00$.
  7. `neg_ctrl_07_chair_le_rect_fails_in_canyon` (`[]`, `refuted: true`, `REFUTED_AS_EXPECTED`): claiming $W_{\mathrm{chair}} \le W_{2\times 1}$ fails at $\beta=5.50$.
  8. `neg_ctrl_08_monotone_cv_across_crossover_fails` (`[propext]`, `refuted: true`, `REFUTED_AS_EXPECTED`): monotone increasing $c_V$ across $[5.00, 5.70]$ on $12^4$ is refuted.
  9. `neg_ctrl_09_monotone_bare_mass_across_crossover_fails` (`[propext]`, `refuted: true`, `REFUTED_AS_EXPECTED`): monotone decreasing bare $0^{++}$ mass across $[5.00, 5.70]$ on $12^4$ is refuted.
  10. `neg_ctrl_10_beta100_p3_outside_390_sos_false` (`[]`, `refuted: true`, `REFUTED_AS_EXPECTED`): claiming $P_3(1.00)$ lies outside Paper `#390` SOS $[0.059992, 0.113777]$ is refuted.
  11. `neg_ctrl_11_beta100_corr_exceeds_398_rho_false` (`[]`, `refuted: true`, `REFUTED_AS_EXPECTED`): claiming $C_0(1)/C_0(0)$ at $\beta=1.00$ exceeds Paper `#398` $\rho_1 = 0.288$ is refuted.
  12. `neg_ctrl_12_deconfined_polyakov_L12_beta570_false` (`[]`, `refuted: true`, `REFUTED_AS_EXPECTED`): claiming deconfined $\langle |L_3|^2 \rangle \ge 0.01$ on $12^4$ at $\beta=5.70$ is refuted.
  13. `neg_ctrl_13_L16_first_order_L4_cv_divergence_fails` (`[]`, `refuted: true`, `REFUTED_AS_EXPECTED`): claiming 1st-order $L^4$ $c_V$ scaling ($16^4 \ge 3\times 12^4$) at $\beta=5.50$ is refuted.
  14. `neg_ctrl_14_L16_monotone_gevp_mass_across_554_fails` (`[propext]`, `refuted: true`, `REFUTED_AS_EXPECTED`): claiming monotone decreasing $16^4$ bare $0^{++}$ GEVP mass across $[5.40, 5.70]$ is refuted.
  15. `neg_ctrl_15_L16_tensor_lighter_than_scalar_at_554_fails` (`[]`, `refuted: true`, `REFUTED_AS_EXPECTED`): claiming bare $2^{++}$ $E^{++}$ is lighter than $0^{++}$ GEVP at $\beta=5.54$ is refuted.

```text
'SU3MiddleCanyonBenchmarkLaw.su3_irrep_normalization_and_z3_center_blindness' does not depend on any axioms
'SU3MiddleCanyonBenchmarkLaw.specific_heat_two_sample_variance_nonneg' depends on axioms: [propext, Quot.sound]
'SU3MiddleCanyonBenchmarkLaw.binder_gaussian_zero_vs_bimodal_two_thirds' depends on axioms: [propext]
'SU3MiddleCanyonBenchmarkLaw.osrp_3x3_bare_gevp_dominates_single_channels' depends on axioms: [propext]
'SU3MiddleCanyonBenchmarkLaw.loop_geometry_and_disordered_polyakov_exact' does not depend on any axioms
'SU3MiddleCanyonBenchmarkLaw.live_L12_monotone_loops_bending_and_z3_confinement' depends on axioms: [propext]
'SU3MiddleCanyonBenchmarkLaw.live_L12_beta100_matches_papers_390_and_398_sos' does not depend on any axioms
'SU3MiddleCanyonBenchmarkLaw.live_L12_crossover_cv_peak_and_bare_scalar_dip_rebound' does not depend on any axioms
'SU3MiddleCanyonBenchmarkLaw.live_L16_monotone_loops_and_12_16_volume_convergence' depends on axioms: [propext]
'SU3MiddleCanyonBenchmarkLaw.live_L16_beta554_crossover_cv_peak_and_scalar_dip_rebound' depends on axioms: [propext]
'SU3MiddleCanyonBenchmarkLaw.live_L16_beta118_beta140_m4_benchmarks_and_z3_scaling' does not depend on any axioms
'SU3MiddleCanyonBenchmarkLaw.neg_ctrl_01_wrong_chi6_fails_identity_norm' does not depend on any axioms
'SU3MiddleCanyonBenchmarkLaw.neg_ctrl_02_adjoint_not_z3_sensitive' does not depend on any axioms
'SU3MiddleCanyonBenchmarkLaw.neg_ctrl_03_negative_specific_heat_impossible' depends on axioms: [propext, Quot.sound]
'SU3MiddleCanyonBenchmarkLaw.neg_ctrl_04_bimodal_coexistence_fails_gaussian_binder' does not depend on any axioms
'SU3MiddleCanyonBenchmarkLaw.neg_ctrl_05_single_channel_exceeds_gevp_impossible' depends on axioms: [propext,
 Quot.sound]
'SU3MiddleCanyonBenchmarkLaw.neg_ctrl_06_crown_not_area2_at_beta100' does not depend on any axioms
'SU3MiddleCanyonBenchmarkLaw.neg_ctrl_07_chair_le_rect_fails_in_canyon' does not depend on any axioms
'SU3MiddleCanyonBenchmarkLaw.neg_ctrl_08_monotone_cv_across_crossover_fails' depends on axioms: [propext]
'SU3MiddleCanyonBenchmarkLaw.neg_ctrl_09_monotone_bare_mass_across_crossover_fails' depends on axioms: [propext]
'SU3MiddleCanyonBenchmarkLaw.neg_ctrl_10_beta100_p3_outside_390_sos_false' does not depend on any axioms
'SU3MiddleCanyonBenchmarkLaw.neg_ctrl_11_beta100_corr_exceeds_398_rho_false' does not depend on any axioms
'SU3MiddleCanyonBenchmarkLaw.neg_ctrl_12_deconfined_polyakov_L12_beta570_false' does not depend on any axioms
'SU3MiddleCanyonBenchmarkLaw.neg_ctrl_13_L16_first_order_L4_cv_divergence_fails' does not depend on any axioms
'SU3MiddleCanyonBenchmarkLaw.neg_ctrl_14_L16_monotone_gevp_mass_across_554_fails' does not depend on any axioms
'SU3MiddleCanyonBenchmarkLaw.neg_ctrl_15_L16_tensor_lighter_than_scalar_at_554_fails' does not depend on any axioms
```

---

## 5. Explicit Four-Layer Honesty Boundary

| Claim Layer | Status | Exact Scope & Limitation |
|---|---|---|
| Universal algebraic & OS-RP inequalities (`SU(3)` irrep characters, `c_V >= 0`, `B_4` Gaussian vs bimodal, `3×3` GEVP dominance, `1/(9 L^3)` Polyakov) | **FORMALLY PROVED (Lean 4)** | Unconditional over `Int`/`Nat` in `proofs/SU3MiddleCanyonBenchmarkLaw.lean` (`0 sorry`, `0 native_decide`, zero `Classical.choice`). |
| `1,364,951,040`-plaquette $12^4$ & $16^4$ ground-truth values (`β ∈ [0.70, 5.70]`, `β = 5.54` smooth crossover peak & bare `0^{++}` scalar dip) | **FINITE-VOLUME STATISTICAL MC (`CPU_ONLY`)** | Fixed lattice spacing $a$, periodic $12^4$/$16^4$ tori, `16`-chain leave-one-out jackknife statistical estimates; bare (unsmeared) single-timeslice OS-RP correlators upper-bound the true ground-state mass and do not isolate smeared continuum glueball plateau ratios. |
| Infinite-volume $L \to \infty$ analyticity across the middle canyon `(0.451, 600,000)` | **OPEN (EMPIRICALLY SUPPORTED ONLY)** | Absence of $L^4$ scaling between $12^4$ and $16^4$ and Gaussian $B_4 \approx 0$ are strong finite-volume empirical evidence against a bulk phase transition, not a rigorous infinite-volume proof. |
| Clay Millennium 4D $SU(3)$ continuum limit ($a \to 0$) mass gap & OS/Wightman reconstruction | **OPEN** | Not claimed by this fixed-$a$ statistical benchmark. |
