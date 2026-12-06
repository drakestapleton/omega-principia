# Omega Principia Verification Receipt: `su3_true_joint_kyfan_block_ds_0672`

- **Title:** Unconditional Full-Hilbert-Space 4D $\mathrm{SU}(3)$ Wilson Mass Gap Across $(0, 84/125] = (0, 0.6720]$ ($L \ge 4$) via True-Joint Non-Additive $W_{1,d_B}$ Certified Hermitian $LDL^H$ Ky Fan, $R_8(6\times 6)$ Simplex, Exact $\det(M)$ Rayleigh, and Zero-Tail $2^{20}$ $B_{2\times 2\times 1}$ Block Dobrushin--Shlosman in Zero-Choice Lean 4
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`, AIEN)
- **Date:** 2026-12-06
- **Compute Scope:** `CPU_ONLY` (`CPU_MULTI_NODE_PURE_OM2_AND_LEAN4_VERIFIED`: Apple Silicon MacBook ARM64 + DGX Spark Grace AArch64 CPU + Raspberry Pi 5 `hub` AArch64; zero GPU/MC/4D-grid dependency)
- **Related Live Zenodo Records:**
  - Paper #385: https://zenodo.org/records/24875461
  - Paper #387: https://zenodo.org/records/24876950
  - Paper #390: https://zenodo.org/records/24882700
  - Paper #391: https://zenodo.org/records/24882753
  - Paper #392: https://zenodo.org/records/24882894
  - Paper #394: https://zenodo.org/records/24883039
  - Paper #414: https://zenodo.org/records/24886895
  - Paper #425: https://zenodo.org/records/24890190
  - Paper #442: https://zenodo.org/records/24893764
  - Paper #443: https://zenodo.org/records/24894684
  - Paper #447: https://zenodo.org/records/24896372
  - Paper #456: https://zenodo.org/records/24898856

## 1. Dual-Node Zero-Choice Lean 4 Formal Certification & Mathlib `ℝ` Instantiation
- **File:** `proofs/SU3TrueJointKyFanBlockDSLaw.lean` (`1,939` lines, SHA-256 `b29202947d51afe2f5565773df0bcc495cbe1fe14adca4b8005ce8989f13e9cf`)
- **Toolchains:** MacBook `Lean 4.32.2` (`nice -n 15 lean -j 1`) == DGX Spark `Lean 4.36.0` (`516.0 MiB` RSS; `rc=0`, `0` warnings, `0` errors)
- **Declarations:** `38/38` (`thm_01..thm_22` positive + `neg_ctrl_01..neg_ctrl_16` broken-model negative controls)
- **Hygiene:** `0 sorry`, `0 native_decide`, **ZERO `Classical.choice`**
- **#print axioms:** `axioms: [propext, Quot.sound]` (strictly subsets of `{propext, Quot.sound}`: `thm_10` and `thm_16` use `[]`, `thm_01/06/07/08/09/15` and `neg_ctrl_03/11` use `[propext]`, all remaining use `[propext, Quot.sound]`; zero `Classical.choice`, zero non-standard axioms)
- **broken_model_controls:** `16/16 PASS` (`neg_ctrl_01..neg_ctrl_16` executed in kernel, including `neg_ctrl_01` 2D Ising `(a_i, b_i)` pair counterexample, `neg_ctrl_05` non-traceless `I_3/\sqrt{3}` violating `pwTr0`, `neg_ctrl_07` $\mathbb{Z}_3$ double-well $\phi=\pi/3$, `neg_ctrl_08` unmonotone Rayleigh without `v3H`, `neg_ctrl_09` dropped $LDL^H$ residual, `neg_ctrl_10` `L^2` pair-contract counterexample, `neg_ctrl_13..15` above-frontier witnesses `NC2..NC4`, and `neg_ctrl_16` honest open boundary)
- **Dual-Node Axiom Output SHA-256 (`MacBook == Spark`):** `4c30158c098c29850792f07e432f4147698f01d9d96744dcedb4f4750f8958a3` (byte-identical)
- **Spark Mathlib `ℝ` Instantiation (`~/workspace/yang-lean-bridge`):** `REAL_INST_RC=0` (`0` errors, `0` warnings; `OrderedExpField ℝ` faithfully instantiated with `Real.exp` and `Real.log`)

## 2. Pure Seeded `OM-2` Static Inspection (`omega-inspector scan --strict`)
- `src/su3_true_joint_block_ds_v2.om` (`4,049` lines, SHA-256 `b8a4a5538051a73cea48d9bb654416187dbccd2f4ca60b5a17483026cea3ea8f`): `rc=0`, `verdict=CLEAN`, `functions=236, edges=507, max_regs=15, spill_regs=0, param_over6=0, call_cycles=0`; zero C/gcc/Python/Wolfram/MC/4D-grids/transfer-matrix/truncation/heuristics; 2-node bit-exact parity (`MacBook a64macos == Spark aarch64`, `PASS_INTERVALS=11 FAIL_INTERVALS=0 MAX_ALPHA_TJ=0.9995 GAP_LO=0.0005 FRONTIER_BETA=0.6720 VOLUME_FLOOR=L>=4`, `NC1_ISING_PAIR=4.0000`, `NC_TRACELESS pwTr0(6)=0.5663 < pwGen(6)=0.6262`, `NC2..NC4=1.0313/1.0336/1.0494`, `WEYL_PARITY=0.00000000 < 1e-7`, `LDL_INTEGRITY pass_cnt=1744511 max_res=0.00000000 < 1e-9 min_D=0.00000014 > 1e-7`, stdout SHA-256 `cf777a4b22f04c18134e35c8ebcfc1e683ce2a4bf460f13906fb0b79b825162a`)
- `src/omsci_su3_true_joint_kyfan_block_ds_0672.om` (SHA-256 `ec46c32c517290664ef90b227675020d1d8bc702556ed09216c1d65a8a2f7973`): `rc=0`, `verdict=CLEAN`, `functions=36, edges=59, max_regs=11, reg_warn=0, spill_regs=0, eager_bounds=0`; 3-node bit-exact witness `.out` SHA-256 `7360573345984d1043f2d1b326b75b92cb289f7630a931e23a2ef73566676c0f`
- `src/omsci_su3_true_joint_kyfan_block_ds_0672_publish.om` (SHA-256 `e1468bd7a8dd16156857b829e52dd743cf275946936b9ffc498d6d381ddd8a62`): `rc=0`, `verdict=CLEAN`, `functions=18, edges=30, max_regs=11, reg_warn=0, spill_regs=0, eager_bounds=0`

## 3. 3-Node Bit-Exact `OMSC01` Capsule & Fail-Closed Publisher Verification
- **Capsule:** `paper/su3_true_joint_kyfan_block_ds_0672.omp` (`672` bytes)
- **`omh08_x0`:** `0xb23568df94286b7d`
- **`root_digest`:** `0x05079d0bc750808c`
- **3-Node Native Parity (`MacBook a64macos == Spark Grace aarch64 == Pi 5 hub aarch64`):** `PASS`, SHA-256 `cbf26dc91406ae38f6076ff11b320988da7db040b1e3d4e12d8fc361e7f232f7`
- **`omega-inspector verify-capsule --json`:** `rc=0`, `verdict=PASS`
- **Internal Capsule Guards:** `6/6 PASS` (`rc=61..66`)
- **Fail-Closed Publisher (`src/omsci_su3_true_joint_kyfan_block_ds_0672_publish.om`):**
  - 2-node exact emission parity (`MacBook == Spark`): `PASS`
    - `paper/su3_true_joint_kyfan_block_ds_0672.tex`: SHA-256 `0028dcf6ccfccac8d9bc15e3afe658ecc3e7403907deef5a20a2e5e47d48d330`
    - `paper/su3_true_joint_kyfan_block_ds_0672.zenodo.json`: SHA-256 `97641a25c13ab24a9ccb49b6e4c0b1e21685d6d7ca011a01513b06bdac7b58ae`
    - `paper/su3_true_joint_kyfan_block_ds_0672.cff`: SHA-256 `587de3dd21fec9d2695f3e6e218a7bfd90fbe85e76a1de84ffee67ceccce293c`
  - External 1-bit tamper control (`byte 192 ^= 1`, MacBook & Spark): `rc=61`, `0` bytes emitted (`PASS`)
  - `jq empty paper/su3_true_joint_kyfan_block_ds_0672.zenodo.json`: `PASS`
  - Solo-author first-person singular voice check: `0` plural hits (`PASS`); withdrawn-draft exclusion check: `0` hits (`PASS`)
  - Spark `tectonic -X compile paper/su3_true_joint_kyfan_block_ds_0672.tex`: `rc=0`, `Overfull \hbox = 0` (`PASS`), PDF (`146,167` B) SHA-256 `28b48a92eefba04364bcacf8a20d25de151b138631b5cc0a6a31f05ded76bbf9`

## 4. Certified True-Joint Frontier, Independent Replay & Honest Boundary
- **Gap-Free 12-Interval Unconditional True-Joint Cover (Fixed `a = 1`, Periodic `L^3 x inf`, Temporal Gauge `U_0 = I`, Zero MC, Zero 4D Grids, Zero Truncation):**
  - Rung 0 (Landed Mathlib Paper #392): `(0, 0.4510]`, `L >= 2`, `q <= 9999/10000`
  - Rung 1 (`B_{cube3}`, `12` links, `6` faces, `ext = 96`, `b_t = 1`, `64` subsets, `1` orbit): `[0.4510, 0.6240]` (`5` closed intervals), `L >= 3`, max `alpha_TJ = 0.9989` (`gap_lo >= 0.0011`)
  - Rung 2 (`B_{2x1x1}`, `20` links, `11` faces, `ext = 148`, `3`-axis rot, `b_t = 1`, `2,048` subsets, `3` orbits `4+8+8`): `[0.6240, 0.6530]` (`3` closed intervals), `L >= 4`, max `alpha_TJ = 0.9957` (`gap_lo >= 0.0043`)
  - Rung 3 (`B_{2x2x1}`, `33` links, `20` faces, `ext = 222`, `3`-axis slab rot, `b_t = 1`, `1,048,576` zero-tail subsets, `5` orbits `1+4+8+4+16`): `[0.6530, 0.6720]` (`3` closed intervals), `L >= 4`, max `alpha_TJ = 0.9995` (`gap_lo >= 0.0005`)
- **Uniform Global Bound (`∀ beta in (0, 84/125] = (0, 0.6720], ∀ L >= 4`):** `max alpha_TJ = 9995/10000 < 1` and `Delta(beta, L) >= -log(9995/10000) >= 5/10000 = 0.0005 > 0` across `[0.4510, 0.6720]` (`q_all <= 9999/10000`, `Delta >= 0.0001 > 0` across all `(0, 0.6720]`). Simultaneously improves Paper #443 (`0.6020 -> 0.6720`, `+11.63%`, AND global volume floor `L >= 5 -> L >= 4`), surpasses Paper #385's sharp polymer ceiling (`0.6560 -> 0.6720`, `+2.44%`), and widens Paper #392 (`0.4510`, `+49.00%`) and Paper #442 (`0.4670`, `+43.90%`).
- **Independent Adversarial Verifier Sign-Off (`@beta16-verifier`, `#508`):** `sh scripts/replay_true_joint_kyfan_block_ds_0672.sh --spark` (verifier commit `c0d0dbde12221a75a1d43697168fe1c7c27c0b6b`, `PASS`), after catching and closing the traceless leak into `gAcc[8 + ki]` via dedicated general-$M$ `gC1G`/`cellGenC` separation (`cfedac7d4ec5eb85f6d154b16a94373dc682ca03`) and verifying `L = 3` (`14` bad exterior plaquettes) versus `L = 4` (`0` bad exterior plaquettes).
- **Honest Boundary:** Fixed lattice spacing `a = 1`; `(0.6720, 1.00]`, the analytic middle crossover canyon `(1, 6]`, and the Clay Millennium continuum limit (`a -> 0`) remain explicitly OPEN.
