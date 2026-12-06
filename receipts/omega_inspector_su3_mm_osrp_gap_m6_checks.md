# Omega Inspector Static, Dual-Kernel Lean 4 & 3-Node Capsule Receipts — `su3_mm_osrp_gap_m6`

Compute Scope: `CPU_ONLY` (`Accelerator: NOT_RUN`, `XID_DELTA=N/A`; pure seeded `OM-2` SDP/SOS solver, zero-float `OMSC01` capsule witness & fail-closed publisher + standalone zero-Mathlib Lean 4; zero GPU/VFIO execution in this paper).

Zero-Wolfram pure-Omega verification receipts via `~/.local/bin/omega-inspector`:

## 1. Static Audit (`omega-inspector scan --strict --json`, `rc=0 CLEAN` on all 3 `.om` files)
- `src/su3_mm_osrp_gap_m6.om` (SHA-256 `1fa0df859358d0688b12e77f3b701c6315ed7849a0a857185350d568c11c8ded`):
  `{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":256,"edges":466,"max_regs":15,"reg_warn":9,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":22,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}`
- `src/omsci_su3_mm_osrp_gap_m6.om` (SHA-256 `0ee2afdc12d94a743faeeca5992934b07f746ffb9bc19ce9b55d9e1a68acf4d2`, zero floats):
  `{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":98,"edges":173,"max_regs":15,"reg_warn":2,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":0,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}`
- `src/omsci_su3_mm_osrp_gap_m6_publish.om` (SHA-256 `74a71d5178cb7f80a33d47ccb7400efa04649387a25a88ab5a67d9f2ddc3e0ac`, zero floats):
  `{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":18,"edges":30,"max_regs":11,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":0,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}`

## 2. 3-Node Bit-Exact Execution & 672-Byte `OMSC01` Capsule Audit
- Full Pure-`OM-2` Combined Part A (Spectral Bridge A1/A2/A3) + Part B (`SysM6B_Louvre` `343`-var `67`-block `128`-bit `remErr=0` + `BP20` `20/20` + Depth-4 `t=8` `18^4` + `8x8`/`6x6` Gram) SDP/SOS Solver (`src/su3_mm_osrp_gap_m6.om`) — 3-Node Bit-Exact SHA-256 across Apple Silicon MacBook (`a64macos`), DGX Spark Grace (`aarch64`), and Raspberry Pi 5 `hub` (`aarch64`):
  - Default summary stdout (`23/23` couplings `pd=1`, `10/10` $\mathbb{Z}^4$ & $10^4/14^4/18^4$ torus audits PASS, `13/13` direct $t=4$ to $\beta=1.32$, `16/16` direct Depth-4 $t=8$ to $\beta=1.35$ [`+105.8%` past `#387` `0.6560`, `+61.8%` past `#447` `0.8345`], `8/8` `8x8` Gram to $\beta=1.22$, `10/10` `6x6` Gram to $\beta=1.24$, Louvre-6x6 $\beta=6.00$ $P_3 \le 0.739179 < 0.740$ & $W_{2\times 1} \le 0.720316 < 0.721$ with `128`-bit `remErr=0` on all `11/11` Louvre solves, Part A1/A2/A3, `9/9` live MC enclosed with `0` violations, honest `OPEN_136`):
    `e8a451d7c58521e7be5f33b9ca78eddd323325e5bb7e4f90251549e8b3fa028d`
  - Extracted exact integer Cholesky dual SOS certificate streams (Spark mode `1` & mode `2`):
    - `555` `SysM6B_Core` (`46`) + `SysM6A` (`509`) certificates: `22c2c1c093e7075b29f8fec6427f8a2ca027d4e40a66c4c0b41c7ee6801d081c`
    - `11` `SysM6B_Louvre` `343`-var `67`-block `128`-bit zero-residual certificates (`remErr=0` on all 11): `0b27fb5041cefea5b62f71d24de63d95e34de9f85fa4c69a29e161a180648c50`
- Zero-Float 672-Byte `OMSC01` Capsule (`paper/su3_mm_osrp_gap_m6.omp`) — 3-Node Bit-Exact SHA-256 across MacBook (`a64macos`), Spark Grace (`aarch64`), and Pi 5 `hub` (`aarch64`):
  - Capsule `.omp` (672 B): `09b3ea96f63c018baaf98932bf3f8f0172e40b60dab947113dc94dc58835a270`
  - Witness `.out`: `1de6bed8324379bb4bd4be6e5e1a2a94825d864cd5f37b9b8b742352bf358807`
- Verbatim `omega-inspector verify-capsule --json`:
  `{"tool":"omega-inspector","command":"verify-capsule","rc":0,"verdict":"PASS","omh08_x0":"0x5c140dbd7137faad","root_digest":"0xcdbe889e94bb7457"}`
- Internal capsule negative controls (`src/omsci_su3_mm_osrp_gap_m6.om`): `6/6 PASS` (`rc=61..66`) + `3/3` live integer certificate tamper rejections (`\beta=1.35` `P3_hi`, `\beta=1.35` `C_0x`, `\beta=6.00` `SysM6B_Core` 116-block `bg4/by4`) + Stage 0 algebra (`25/25` quartic, `25/25` Deltoid Cubic, `25/25` `Phi_SU3`, `Chain9` + NC, Part A1/A2/A3 witnesses, `6,250,000` Depth-4 pairs, periodic-$18^4$ torus audit `offset9=0/6, offset4_nc=PASS`).
- External 1-bit tamper control (`src/omsci_su3_mm_osrp_gap_m6_publish.om`): payload byte `192` flipped (`b[192] ^= 1`) -> `MAC_TAMPER_RC=61`, `MAC_TAMPER_BYTES=0`, `SPARK_TAMPER_RC=61`, `SPARK_TAMPER_BYTES=0`.
- Publisher 2-node bit-exact parity (`MacBook a64macos == Spark Grace aarch64`):
  - `paper/su3_mm_osrp_gap_m6.tex`: `6867bfdb7353c6f302f52687e2761a99fade963a823016e40c80bcd956f5b879`
  - `paper/su3_mm_osrp_gap_m6.zenodo.json`: `90ea14bf41fb7dd8c227591615f12d503e72feba4bd371b3032fe9a38fc4a2d5` (`jq empty` `JQ=PASS`)
  - `paper/su3_mm_osrp_gap_m6.cff`: `a9bda1c99755966d5bc1c7f9eee6f016007733af1b9b2185bf0f3fe35dc17dfd`
  - `paper/su3_mm_osrp_gap_m6.pdf`: `2346eadff939dba2e109c038fe3b9ea34af47c54b1088db201259db2a9f114c2` (`140,700` B)
- Solo-author voice gate: `PLURAL_TEX=0`, `PLURAL_ZEN=0`, `PLURAL_CFF=0`, `W0743=0`; Spark `tectonic` layout gate: `TECTONIC_RC=0`, `OVERFULL_HBOX=0`.

## 3. Unconditional Periodic Even Torus $(2M)^4$ & $L=\infty$ Bounds (`0` MC Violations)
Domain Hardening Summary (explicitly recorded in abstract, Section 1, and `neg_ctrl_01..20`):
- **Part A Three-Prong Spectral Bridge (`thm_05`, `thm_06`, `thm_07`, `thm_07b` — ALL `[]` ZERO axioms!):** (A1) Block-operator Schur-complement spectral-edge lifting `(\lambda - \alpha)(\lambda - \delta) \le \eta^2` (`\lambda(\delta=0.90) \le 0.998940 < 1` through `\beta=1.30`, sharp `\delta=1` converse `neg_ctrl_01`); (A2) unconditional full-Hilbert-space spectral-measure exclusion `\lambda^8 W_{\ge \lambda} \le r_8^8 G(0)` with zero assumptions on `V_8^\perp` across all `16` couplings `0.50..1.35` (`E_{=1}(1.35) \le 0.9961^8 < 0.9693 < 1`, sharp 2-state converse `neg_ctrl_02`); (A3) periodic-torus `(2M)^4` (`2M \ge 4`) & `L=\infty` static `q\bar{q}` potential bridge `(\lambda + \lambda^{2m+1}) - (\lambda^2 + \lambda^{2m}) = \lambda(1-\lambda)(1-\lambda^{2m-1}) \ge 0 \Rightarrow W_{2\times 1} \le P_3` (sharp `2^4` converse `neg_ctrl_03`), plus exact alternating Taylor bound `-\tfrac{1}{2}\ln W_{2\times 1}(6.00) \ge 0.16404`.
- **Part B1 Exact Deltoid Cubic + `Chain9` + `SysM6B_Louvre` (`343`-var `67`-block whole-PSD, `thm_02`, `thm_03a`, `thm_33`, `thm_34`):** Exact algebraic identity `27\Delta_4 + d^2 + 2dsq + r^3 s^2(r+12) = 0` (`9y^2 \le 2(1-x)^3`, `neg_ctrl_11` `U=iI_3`), `Chain9` `1902/1000 < 2\cos(\pi/10)` (`neg_ctrl_12`), `TOP-12` Open-Path, `Louvre 6x6`, `Deg-6`, and zero-twist `bg4/by4` (`neg_ctrl_06`), driving the unconditional periodic-torus `\beta=6.00` ceiling to **`P_3(6.00) \le 0.739189 < 0.740`** (`E[1-P_3] \ge 0.260811 > 0.260`, `-0.0488` sharper than Milestone 5's `0.787956`; `.om` 128-bit `0.739179`) and **`W_{2\times 1}(6.00) \le 0.720293 < 0.721`** (`.om` 128-bit `0.720316`), and feeding tighter frontier ceilings at `1.33/1.34/1.35` directly into `SysM6A` end-to-end (`thm_33`).
- **Part B2 Universal `BP20` `20/20` Bernstein–Putinar SOS + Depth-4 `t=8` on `18^4` (`thm_04`, `thm_09`):** All `20/20` zero-division exact-integer Cholesky Bernstein–Putinar SOS certificates universally prove `G_{HV} \le 725/100000` and `goT \le 200/100000` on `S^7 \times \mathrm{SU}(3)` with zero grid sampling (`neg_ctrl_13`), combined with `6,250,000`-pair Depth-4 `2`-state worst-case-path recursion (`neg_ctrl_10`), finite-torus `t=8` Hölder `G(1)^8 \le G(0)^7 G(8)`, and periodic `18^4` offset-9 disjointness (`0/28` collisions vs `6` at offset 4, `neg_ctrl_04`), certifying direct `t=4` (`13/13` to `1.32`), direct `t=8` (`16/16` to **`1.35`**, `+105.8%` past `#387`, `+61.8%` past `#447`), `8x8` Gram (`8/8` to `1.22`), and `6x6` Gram (`10/10` to `1.24`).

| $\beta$ | $P_{3,\mathrm{lo}}$ | Live Spark MC | $P_{3,\mathrm{hi}}$ | $W_{2\times 1,\mathrm{hi}}$ | $\chi_{8,\mathrm{hi}}$ | $r_2$ ($t=2$) | $r_4$ ($t=4$) | $r_8$ ($t=8$) | $r_{y8}$ ($t=8$) | Gram $q$ | Status (Both $(2M)^4$ & $L=\infty$) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 0.50 | 0.028523 | 0.029010 | 0.029331 | 0.010999 | 0.015302 | 0.0620 | 0.1020 | 0.1913 | 0.1724 | 8x8: 0.2274 | GAP_T4 ($a m_{\mathrm{eff}} > 2.7806$, MC PASS) |
| 0.70 | 0.039462 | 0.041232 | 0.042812 | 0.022476 | 0.036516 | 0.1060 | 0.1744 | 0.2755 | 0.2709 | 8x8: 0.3276 | GAP_T4 (`+6.7%` past #387, MC PASS) |
| 0.90 | 0.048209 | — | 0.059111 | 0.039900 | 0.080103 | 0.1793 | 0.2810 | 0.4038 | 0.4075 | 8x8: 0.4846 | GAP_T4 (`+7.8%` past #447, $a m_{\mathrm{eff}} > 1.7186$) |
| 1.00 | 0.050219 | 0.060278 | 0.069927 | 0.052445 | 0.120274 | 0.2387 | 0.3555 | 0.4855 | 0.4936 | 8x8: 0.5877 | GAP_T4 (`8x8` Gram, MC PASS) |
| 1.10 | 0.048573 | — | 0.084683 | 0.069864 | 0.185651 | 0.3318 | 0.4562 | 0.5830 | 0.5966 | 8x8: 0.7138 | GAP_T4 (`8x8` Gram, $a m_{\mathrm{eff}} > 1.1032$) |
| 1.15 | 0.043868 | — | 0.095449 | 0.082325 | 0.240641 | 0.4016 | 0.5225 | 0.6405 | 0.6595 | 8x8: 0.7954 | GAP_T4 (`8x8` Gram, $a m_{\mathrm{eff}} > 0.9122$) |
| 1.20 | 0.042704 | — | 0.108382 | 0.097544 | 0.307626 | 0.4935 | 0.6008 | 0.7030 | 0.7292 | 8x8: 0.8973 | GAP_T4 (`8x8` Gram `+0.05` past M5) |
| 1.22 | 0.042898 | — | 0.116780 | 0.106854 | 0.354177 | 0.5503 | 0.6443 | 0.7350 | 0.7662 | 8x8: 0.9627 | GAP_T4 (`8/8` `8x8` Gram `+0.07` past M5) |
| 1.23 | 0.043001 | — | 0.120886 | 0.111518 | 0.376795 | 0.5806 | 0.6665 | 0.7508 | 0.7844 | 6x6: 0.9386 | GAP_T4 (`6x6` Gram, $a m_{\mathrm{eff}} > 0.5436$) |
| 1.24 | 0.043163 | — | 0.125211 | 0.116446 | 0.401093 | 0.6168 | 0.6917 | 0.7681 | 0.8032 | 6x6: 0.9717 | GAP_T4 (`10/10` `6x6` Gram `+0.04` past M5) |
| 1.25 | 0.043377 | — | 0.130079 | 0.121949 | 0.428024 | 0.6545 | 0.7176 | 0.7857 | 0.8240 | — | GAP_T4 ($a m_{\mathrm{eff}} > 0.4238$) |
| 1.30 | 0.044349 | — | 0.154660 | 0.150794 | 0.565660 | 0.8956 | 0.8655 | 0.8790 | — | — | GAP_T4 (Part A1 $\lambda_{\delta=0.90} \le 0.998940 < 1$) |
| 1.32 | 0.044543 | — | 0.176447 | 0.174683 | 0.703292 | 1.0867 (ub) | 0.9674 | 0.9373 | — | — | GAP_T4 (`13/13` direct $t=4$ `+0.02` past M5) |
| 1.33 | 0.044643 | — | 0.185541 | 0.185077 | 0.760999 | 1.1500 (ub) | 1.0011 (ub) | 0.9569 | — | — | GAP_T8 (Louvre $\le 0.193142$, $a m_{\mathrm{eff}} > 0.0440$) |
| 1.34 | 0.044869 | — | 0.195464 | 0.195464 | 0.825905 | 1.2164 (ub) | 1.0359 (ub) | 0.9768 | — | — | GAP_T8 (Louvre $\le 0.195451$, $a m_{\mathrm{eff}} > 0.0234$) |
| 1.35 | 0.045106 | — | 0.197763 | 0.197763 | 0.894629 | 1.2824 (ub) | 1.0697 (ub) | 0.9961 | — | — | GAP_T8 (`16/16` $t=8$, `+105.8%` past #387, A2 $E_{=1} < 0.9693$) |
| 1.36 | 0.045241 | — | 0.200028 | 0.200028 | 0.969229 | 1.3648 (ub) | 1.1096 (ub) | 1.0179 (ub) | — | — | UNDECIDED (`OPEN_136`, `UNDECIDED_UPPER_BOUND_GT_1`, `neg_ctrl_05`) |
| 1.50 | 0.048350 | 0.093536 | 0.232501 | 0.232501 | 1.122605 | — | — | — | — | — | Canyon Louvre MC PASS ([Paper #376](https://doi.org/10.5281/zenodo.24865692), [Paper #412](https://doi.org/10.5281/zenodo.24886254)) |
| 2.00 | 0.058946 | 0.128832 | 0.345116 | 0.345116 | 1.739710 | — | — | — | — | — | Canyon Louvre MC PASS ([Paper #352](https://doi.org/10.5281/zenodo.24853198)) |
| 2.80 | 0.076607 | 0.189181 | 0.487808 | 0.487808 | 2.665975 | — | — | — | — | — | Canyon Louvre MC PASS ([Paper #352](https://doi.org/10.5281/zenodo.24853198)) |
| 4.00 | 0.100288 | 0.290468 | 0.621844 | 0.621844 | 3.751790 | — | — | — | — | — | Canyon Louvre MC PASS ([Paper #376](https://doi.org/10.5281/zenodo.24865692), [Paper #412](https://doi.org/10.5281/zenodo.24886254)) |
| 5.70 | 0.127956 | 0.549134 | 0.726359 | 0.726359 | 4.768231 | — | — | — | — | — | Canyon Louvre MC PASS ([Paper #376](https://doi.org/10.5281/zenodo.24865692), [Paper #412](https://doi.org/10.5281/zenodo.24886254)) |
| 6.00 | 0.132020 | 0.593700 | 0.739179 | 0.720316 | 4.902992 | — | — | — | — | — | Louvre $\beta=6.0 < 0.740$ (Lean $\le 0.739189$, $W_{2\times 1} \le 0.720293 < 0.721$, MC PASS) |

Cross-cited live Zenodo program DOIs (verified HTTP `200` via `receipt-lint-cli.js urls`):
- [Paper #432](https://doi.org/10.5281/zenodo.24891545) (direct predecessor Milestone 5, `continues`)
- [Paper #424](https://doi.org/10.5281/zenodo.24890086) (Milestone 4 bootstrap)
- [Paper #398](https://doi.org/10.5281/zenodo.24884642) (Milestone 3 bootstrap)
- [Paper #390](https://doi.org/10.5281/zenodo.24882700) (Milestone 2 bootstrap)
- [Paper #388](https://doi.org/10.5281/zenodo.24879616) (Milestone 1 infinite-volume bootstrap)
- [Paper #443](https://doi.org/10.5281/zenodo.24894684) (Unconditional full-Hilbert-space 4D $SU(3)$ mass gap across `(0, 0.6020]`)
- [Paper #447](https://doi.org/10.5281/zenodo.24896372) (Pure-Wilson 4D $SU(3)$ cluster convergence to $\beta_{\mathrm{KP}}=0.8340, \beta_{\mathrm{FP}}=0.8345$)
- [Paper #387](https://doi.org/10.5281/zenodo.24876950) ($\beta = 0.6560$ strong-coupling polymer ceiling)
- [Paper #404](https://doi.org/10.5281/zenodo.24885130) (Exact finite-$N=3$ dual-SOS bridge)
- [Paper #392](https://doi.org/10.5281/zenodo.24882894) ($\beta = 0.451$ Mathlib full-Hilbert spectral gap)
- [Paper #411](https://doi.org/10.5281/zenodo.24886182) (4D $SU(3)$ Wilson mass-gap / crossover synthesis)
- [Paper #412](https://doi.org/10.5281/zenodo.24886254) (Live 4D Spark MC cross-checks)
- [Paper #414](https://doi.org/10.5281/zenodo.24886895) (Foundational Balaban UV collapse)
- [Paper #425](https://doi.org/10.5281/zenodo.24890190) (Pure-Wilson $\beta=0.6990$ cluster breakthrough)
- [Paper #427](https://doi.org/10.5281/zenodo.24890312) (Balaban sub-1k UV collapse)
- [Paper #428](https://doi.org/10.5281/zenodo.24890345) (Mathlib Milestone 3 bridge)
- [Paper #376](https://doi.org/10.5281/zenodo.24865692) (Live 4D Spark MC cross-checks)
- [Paper #352](https://doi.org/10.5281/zenodo.24853198) (Live 4D Spark MC cross-checks)

## 4. Dual-Kernel Standalone Zero-Mathlib Lean 4 (`4.36.0` & `4.35.0`) Formal Proof Metadata
Verified on DGX Spark (`128 GB` RAM) across TWO independent Lean 4 kernels — **Spark Lean `4.36.0`** (`SPARK_436_RC=0`, `0` errors, `0` warnings, `7:49.85` wall / `1106.21s` user, measured peak RSS `8,450,920 KB` = `8.06 GiB` via `/usr/bin/time -v`, `#print axioms` SHA-256 `c35f357070fd4dfce942b53954c6e9ea9ad2615a28a586a0726a2675916fda47`) and **Spark Lean `4.35.0`** (`SPARK_435_RC=0`, `0` errors, `0` warnings, `11:57.08` wall / `1061.43s` user, measured peak RSS `6,296,880 KB` = `6.01 GiB` via `/usr/bin/time -v`, **byte-identical** `#print axioms` SHA-256 `c35f357070fd4dfce942b53954c6e9ea9ad2615a28a586a0726a2675916fda47`, `0` diff lines!) — across all `58/58` `#print axioms` theorems (`38` positive + `20` `neg_ctrl_01..20`, `0 sorry`, `0 native_decide`, strictly standard core axioms only: `18/58 []` zero axioms incl. Part A1/A2/A3 `thm_05`, `thm_06`, `thm_07`, `thm_07b`, `1/58 [propext]`, `5/58 [propext, Quot.sound]`, `34/58 [propext, Classical.choice, Quot.sound]`). Local Apple Silicon MacBook Lean `4.32.2` is honestly marked `NOT_RUN (exceeds 8 GB MacBook 1.5 GiB RSS safety ceiling; measured Spark peak RSS is 6.01 GiB on 4.35.0 and 8.06 GiB on 4.36.0 across all 580 full exact integer Cholesky certificates incl. 5 whole-block 343-var 67-block Louvre SDPs)`.

Honest Scope Boundary: This formalization proves exact Zero-Diagonal-RP, Zero-`br1`, Zero-`bf1/bf2`, Zero-`R_corn=0`, strict 2-state worst-case-path Milestone 6 observable brackets across $\beta \in [0.50, 6.00]$ (holding identically on BOTH finite periodic even tori $(2M)^4$ — $2M \ge 4$ for `SysM6B_Core`/`Louvre` & Part A3, $2M \ge 10$ for $t=4$, $2M \ge 18$ for Depth-4 $t=8$ and $8\times 8$/$6\times 6$ Gram — AND $L = \infty$, including the Louvre-6x6 periodic-torus $\beta = 6.00$ ceilings $P_3(6.00) \le 0.739189 < 0.740$ and $W_{2\times 1}(6.00) \le 0.720293 < 0.721$), Part A1 conditional Schur lifting through $\beta = 1.30$, Part A2 unconditional full-Hilbert-space spectral-measure exclusion across all 16 couplings $0.50..1.35$, Part A3 static $q\bar{q}$ potential bridge ($-\tfrac{1}{2}\ln W_{2\times 1}(6.00) \ge 0.16404$), direct $t=4$ through $\beta = 1.32$, direct Depth-4 $t=8$ through $\beta = 1.35$ (`+105.8%` past `#387`, `+61.8%` past `#447`), and unconditional $8\times 8$ Gram through $\beta = 1.22$ plus $6\times 6$ Gram through $\beta = 1.24$. At $\beta = 1.36$, upper bounds cross unity (`OPEN_136`, strictly `UNDECIDED_UPPER_BOUND_GT_1`, `neg_ctrl_05`). Finite-channel contraction, conditional Part A1 lifting, and unconditional Part A2 spectral-measure exclusion remain strictly distinct from unconditional full-Hilbert-space spectral gap $\Delta > 0$ above Paper `#443` (`0.6020`) and from the still-open Clay Millennium continuum limit ($a \to 0$, `neg_ctrl_20`).

```yaml
audit_metadata:
  compute_scope: CPU_ONLY
  lean_file: proofs/SU3MakeenkoMigdalGapM6Law.lean
  lean_sha256: 081ac5909d4431ebac5b8890c7aa9aebfd21273c499ae128dd9386789410f626
  lean_versions_verified: ["Spark 4.36.0 (rc=0, peak_rss=8.06GiB, axioms_sha=c35f357070fd4dfce942b53954c6e9ea9ad2615a28a586a0726a2675916fda47)", "Spark 4.35.0 (rc=0, peak_rss=6.01GiB, axioms_sha=c35f357070fd4dfce942b53954c6e9ea9ad2615a28a586a0726a2675916fda47)", "MacBook 4.32.2 (NOT_RUN: 6.01-8.06 GiB peak RSS exceeds 8GB-MacBook 1.5 GiB safety ceiling)"]
  theorem_count: 58
  positive_theorem_count: 38
  negative_control_count: 20
  sorry_count: 0
  native_decide_count: 0
  axioms: [propext, Classical.choice, Quot.sound]
  negative_control: refuted (20/20 Lean 4 broken-model controls + 3/3 live capsule integer-cert tamper rejections + 6/6 OMSC01 capsule guards rc=61..66 + external 1-bit payload tamper rc=61 0 B on MacBook and Spark)
  broken_model_controls:
    - { name: "neg_ctrl_01_part_a1_dark_mode_delta1_converse", refuted: true }
    - { name: "neg_ctrl_02_part_a2_two_state_spectral_sharp", refuted: true }
    - { name: "neg_ctrl_03_part_a3_small_torus_2x4_converse", refuted: true }
    - { name: "neg_ctrl_04_periodic_18x4_offset4_collision", refuted: true }
    - { name: "neg_ctrl_05_open_136_undecided_cutoff", refuted: true }
    - { name: "neg_ctrl_06_naive_bg6_rcorn_zero_shortcut_refuted", refuted: true }
    - { name: "neg_ctrl_07_torus_br1_counterexample", refuted: true }
    - { name: "neg_ctrl_08_bf1_wfold8_small_beta_obstruction", refuted: true }
    - { name: "neg_ctrl_09_diag_rp_glide_reflection_obstruction", refuted: true }
    - { name: "neg_ctrl_10_worst_path_2state_vs_path_average_refutation", refuted: true }
    - { name: "neg_ctrl_11_u3_violates_deltoid_cubic", refuted: true }
    - { name: "neg_ctrl_12_chain9_1903_exceeds_2cos_pi_10", refuted: true }
    - { name: "neg_ctrl_13_bp20_cert_tamper_fails", refuted: true }
    - { name: "neg_ctrl_14_louvre_b600_cert_tamper_fails", refuted: true }
    - { name: "neg_ctrl_15_louvre_b600_tightening_fails", refuted: true }
    - { name: "neg_ctrl_16_beta_135_cert_tamper_fails", refuted: true }
    - { name: "neg_ctrl_17_beta_135_tightening_fails", refuted: true }
    - { name: "neg_ctrl_18_sherman_morrison_8x8_and_6x6_sharp", refuted: true }
    - { name: "neg_ctrl_19_traceless_quartic_fails_non_traceless", refuted: true }
    - { name: "neg_ctrl_20_fixed_a_channel_gap_not_full_hilbert_or_clay", refuted: true }
```
