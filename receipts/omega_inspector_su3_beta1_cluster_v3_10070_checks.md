# Omega Principia Verification Receipt: `su3_beta1_cluster_v3_10070`

- **Title:** Closing Challenge D at $\beta=1.0000$ ($m_{\mathrm{FP}}\ge 0.0279>0$): 100% OS-RP Pure-Wilson 4D $\mathrm{SU}(3)$ Cluster Convergence to $\beta_{\mathrm{KP}}=1.0060$, $\beta_{\mathrm{FP}}=1.0070$, $\beta_{\mathrm{Kraft}}=1.0800$ and First-Ever Sub-$1.85\times$ Radial-Boltzmann Canyon via $\theta=3/4$ Convolutions, $\mathbb{Z}^4$ Two-Layer Disjoint Stars, and Zero-Choice Lean 4
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`, AIEN)
- **Date:** 2026-12-06
- **Scope Label:** `CPU_ONLY` (`Accelerator: NOT_RUN`; `CPU_MULTI_NODE_PURE_OM2_AND_LEAN4_VERIFIED`: Apple Silicon MacBook ARM64 + DGX Spark Grace AArch64 CPU + Raspberry Pi 5 `hub` AArch64; zero floats, zero C, zero Python, zero Wolfram, zero Monte Carlo)
- **Related Live Zenodo Records (`continues` Paper #447):**
  - Paper #385: https://zenodo.org/records/24875461
  - Paper #387: https://zenodo.org/records/24876950
  - Paper #390: https://zenodo.org/records/24882700
  - Paper #392: https://zenodo.org/records/24882894
  - Paper #425: https://zenodo.org/records/24890190
  - Paper #442: https://zenodo.org/records/24893764
  - Paper #443: https://zenodo.org/records/24894684
  - Paper #447: https://zenodo.org/records/24896372

## 1. Dual-Kernel Zero-Choice Lean 4 Formal Certification
- **File:** `proofs/SU3Beta1ClusterV3Law.lean` (`3,011` lines, SHA-256 `de7c4fd2673e636bbc7a248d6a9d196323bf33f2f6eca288c55f9442648f328e`)
- **Toolchains:** DGX Spark `Lean 4.36.0` (`-j 1`, `6:10.09` wall, `191.78s` user CPU, `1.90 GiB` / `1,993,260 KiB` peak RSS, `rc=0`, `0` errors, `0` warnings) == DGX Spark `Lean 4.32.0` (`-j 1`, `9:00.62` wall, `230.08s` user CPU, `2.12 GiB` / `2,222,608 KiB` peak RSS, `rc=0`, `0` errors, `0` warnings); MacBook `Lean 4.32.2` is `NOT_RUN` strictly honoring the `#334` `1.5 GiB` MacBook 8-GB RAM guard (`1.90 GiB > 1.5 GiB`).
- **Declarations:** `30/30` (`thm_01..thm_16` positive + `neg_ctrl_01..neg_ctrl_14` broken-model negative controls)
- **Hygiene:** `0 sorry`, `0 native_decide`, **ZERO `Classical.choice`**
- **#print axioms:** `axioms: [propext, Quot.sound]` (`9` `[]`, `19` `[propext]`, `2` `[propext, Quot.sound]`; zero `Classical.choice`, zero non-standard axioms)
- **broken_model_controls:** `14/14 PASS` (`neg_ctrl_01..neg_ctrl_14` executed in kernel)
- **Dual-Kernel Axiom Output SHA-256 (`Spark 4.36.0 == Spark 4.32.0`):** `5ae9ea68400448769498ac22838f45cc90999f3d611a15cc2948128c1bbc549c` (byte-identical)

## 2. Pure Seeded `OM-2` Static Inspection (`omega-inspector scan --strict`)
- `src/su3_beta1_cluster_v3.om` (`3,177` lines, SHA-256 `3d1882ee2c1b630849b5b0231d11270092041c70deb9c2c09d01ab262bdbaf11`): `rc=0`, `verdict=CLEAN`, `functions=148, edges=477, max_regs=15, reg_warn=10, reg_over=0, spill_regs=0, param_over6=0, call_cycles=0, nested_new=0, err16_syntax=0`; zero floats (`zero_float=1`), zero C/gcc/Python/Wolfram; 2-node bit-exact parity (`MacBook a64macos == Spark aarch64`, `30/30 PASS, failed=0`, `fnv1a64=0x18320619218960b3`, stdout SHA-256 `7a77ce10f109b6c26d27f2ce4198d86dae409ffbd4f706ea9ec7d851165ec69f`)
- `src/omsci_su3_beta1_cluster_v3_10070.om` (`1,334` lines, SHA-256 `f74956e061a2c87d4940ac0acbb9b9333fd1665c65cf67141d7052ef30622ab1`): `rc=0`, `verdict=CLEAN`, `functions=56, edges=85, max_regs=11, reg_warn=0, reg_over=0, spill_regs=0, eager_bounds=0, call_cycles=0`; 3-node bit-exact witness `.out` SHA-256 `b1c43a2d9c0bcb644839c7da7fc5bd53b392e7f638b6c3023466d57168089ae7`
- `src/omsci_su3_beta1_cluster_v3_10070_publish.om` (`376` lines, SHA-256 `c4a6f84dcbac84ac645bd8dc51cbb76c13236a9fed392bdd68bbc310fedacf7f`): `rc=0`, `verdict=CLEAN`, `functions=18, edges=30, max_regs=11, reg_warn=0, reg_over=0, spill_regs=0, eager_bounds=0, call_cycles=0`

## 3. 3-Node Bit-Exact `OMSC01` Capsule & Fail-Closed Publisher Verification
- **Capsule:** `paper/su3_beta1_cluster_v3_10070.omp` (`672` bytes)
- **`omh08_x0`:** `0x2f8b01ee43ca4116`
- **`root_digest`:** `0xd7995558850581c8`
- **3-Node Parity (`MacBook a64macos == Spark Grace aarch64 == Pi 5 hub aarch64`):** `PASS`, SHA-256 `acd36f03b782bbb320792e9a7ef1b33f344cb5e36509dbce23126983a9695688`
- **`omega-inspector verify-capsule --json`:** `rc=0`, `verdict=PASS`
- **Internal Capsule Guards:** `6/6 PASS` (`rc=61..66`)
- **Fail-Closed Publisher (`src/omsci_su3_beta1_cluster_v3_10070_publish.om`):**
  - 2-node exact emission parity (`MacBook == Spark`): `PASS`
    - `paper/su3_beta1_cluster_v3_10070.tex` (`98` lines): SHA-256 `ded082e85fde16ad6647d2c7c3a66b97466f3495ed88881ba3a7c0e1806e09fa`
    - `paper/su3_beta1_cluster_v3_10070.zenodo.json` (`17` lines): SHA-256 `125ffea7211c9c20c652ca453219426eba20e5c98c48ec72f3f6a1840bc8affa`
    - `paper/su3_beta1_cluster_v3_10070.cff` (`13` lines): SHA-256 `2fb11a0637ee9e0db97926e83d626e45ee672a75102e0841d5f3d767da372d9e`
  - External 1-bit tamper control (`seek=192`, MacBook == Spark): `rc=61`, `0` bytes emitted (`PASS`)
  - `jq empty paper/su3_beta1_cluster_v3_10070.zenodo.json`: `PASS`
  - Solo-author first-person singular prose check: `0` plural hits across `.tex`, `.zenodo.json`, `.cff`, and receipt (`PASS`)
  - Withdrawn-anchor hygiene check: `0` hits across `.tex`, `.zenodo.json`, `.cff`, and receipt (`PASS`)
  - `tectonic -X compile paper/su3_beta1_cluster_v3_10070.tex` (Spark): `rc=0`, `Overfull \hbox = 0` (`PASS`), PDF (`143,280` bytes) SHA-256 `a29b386906f2204a23b140b86a6709b897803c00a8c416c622c79b02dd916d17`

## 4. Certified 100% OS-RP Pure-Wilson Records, Replay & Honest Boundary
- **Five Synergistic Pure-Wilson Mechanisms (Fixed `a = 1`, Pure-Wilson `beta_8 = 0`, All Irreps, Honest Link-Incompatibility):**
  1. **Optimal `theta = 3/4` Geometric Interpolation & Exact `a`-Fold Sheet Convolutions (`thm_04`, `thm_07`):** `B_1 * B_3^3 <= (b^a c^nu)^4` with `nu -> infty` closed via `1.109^{32} > 27` (`neg_ctrl_11` refutes `1.105`) and `1.225^{32} > 512`, plus exact `a`-fold convolutions `K_{2,+}(3,4), G_{2,+}(2,3), K_{2,0}(3), G_{2,0}(2,3)` (`3.56763^4 > 162`, `13.45435^4 > 32768`).
  2. **Exact `Z^4` Two-Layer Disjoint-Star Root Theorem (`thm_06`):** Exhaustive `Z^4` proof that all `8 * 18 = 144` neighbor plaquettes `E_{18}(w_i)` around any root site `v_0` are pairwise disjoint (`neg_ctrl_13` confirms distance-1 sites share `6 > 0` plaquettes), factorizing Layer-1 into `prod_i op_star(d_i)` with `t[0] = 0` and `alh^{a(v_0)} <= alh^8`; exact `P_{24} - P_{18}` coefficients through degree `9` (`24..263,548`), `e_max(4..7) = (6, 9, 13, 18)`, and `258 = 15*18 - 12`.
  3. **Exact Star `K_{1,d}` (`t[0] = 0`) `B_3 x Z_2` Orbit--Stabilizer, `HS3b`, & Fourier--Pigeonhole Flows (`thm_05`, `thm_06`):** `242` nonzero balanced `t[0] = 0` vectors across `13` orbits (`30+40+90+60+22`), universal `D = 4` Bernstein dominance (`HV24, HS3, HT4, HT5, HT6`), exact `k = 1..4` `c_+`-stripped star flows verified via `729`-coloring `Z_3` Fourier--Pigeonhole counting, plus unstripped `HS3b` (`tid = 39`, `24` vectors covering `{7,3,1,2} =~ K_4\e`) explicitly enforced inside `op3Max`, `okBase`, and `vkOpen3Stars`.
  4. **Sharpened `H_{14}` Closed Vertex-Kraft (`thm_05`, `thm_08..12`):** Exact `k = 5` peeling (`k3 = 264`, `k6K4 = 144`), `2`-orbit `c2_k5A/B`, and exact `m2_min = max(0, 3(n-1) - (2k - d_7))` monotonicity for `k >= 6` (`neg_ctrl_10` refutes `R = 1.14` at `beta = 1.0000`).
  5. **Live `M = 2.4/2.5` `W_1`, Chiral-Parity `q = 2` `B_{4D}`, & Live Leaf-Free Core Fixed Point (`thm_01..04`, `thm_07`, `thm_15`):** `2,493`-case Joint-`H_1` (`p_2 = 4`), live `W_1` across all `9` active couplings (`4`-way Hölder `5.25^2 * 3.81 < 2.55^5`), Chiral-Parity `q = 2` `96/96` + Peter--Weyl `P_8 = 9/2`, and live `(1 + tL)^2 < 1.00012` checked at every active anchor (`neg_ctrl_14` proves `#447`'s `1.00003` fails at `beta = 1.0000` with `1.0000923 > 1.00003`).
- **Verified Records:**
  - **Challenge D Closed at `beta = 1.0000` (`thm_08`):** `al = 1.032`, `rm = 0.995496 < 0.9960 < 1`, `tot = 0.026132 < 0.031488 < ln(1.032) < 0.032000` (`> 16.9%` KP / `> 18.3%` FP margin, BOTH KP & FP PASS; `OM-2` `tot = 0.026129`).
  - **Strict `O(1)` Full-Hilbert-Space Mass Gap Directly at `beta = 1.0000` (`thm_09`):** `e^g = 1.007`, `al = 1.028`, `rm = 0.998175 < 0.9985 < 1`, `tot = 0.026353 < 0.027608 < ln(1.028)` => **`m_FP(1.0000) >= 4 ln(1.007) > 0.027902 > 0.0279 > 0`**.
  - **All-Time Record `beta_KP = 1.0060` (`thm_10`):** `al = 1.028`, `rm = 0.998844 < 0.9990`, `tot = 0.026895 < 0.027608 < ln(1.028)` (`+20.62%` over `#447` `0.8340`).
  - **All-Time Record Strict `beta_FP^{SU(3)} = 1.0070 > beta_KP` (`thm_11`, `neg_ctrl_01`):** `al = 1.029`, `y = 0.1485`, `R = 23229/20000 = 1.16145`, `rm = 0.998528 < 0.9990`, `ln(1.029) < 0.028590 < totLo = 0.0287104 < tot = 0.028789 < 0.029000` (`+20.67%` over `#447` `0.8345`, `+44.06%` over `#425` `0.6990`, `+53.50%` over `#385` `0.6560`, **`50.35x` Osterwalder--Seiler `0.02`**).
  - **All-Time Record `beta_Kraft = 1.0800` (`thm_12`):** `rm = 0.999065 < 0.9992 < 1` (`+8.00%` past `#447` `1.0000`; `neg_ctrl_03` refutes `1.095` with `rm = 1.014050 > 1`).
  - **Strict `O(1)` Mass-Gap Curve Across All 5 Prior Milestones (`thm_13`):** `m_FP(0.6560) >= 1.917` (`e^g = 1.615`, `1.73x` `#447`), `m_FP(0.6990) >= 1.648` (`e^g = 1.510`, `2.03x` `#447`), `m_FP(0.8345) >= 0.876` (`e^g = 1.245`), `m_FP(0.9000) >= 0.541` (`e^g = 1.145`), `m_FP(0.9500) >= 0.289` (`e^g = 1.075`).
  - **Historic Canyon Collapse vs Paper #387 (`10.5281/zenodo.24876950`, `thm_14`):** Pure-Gaussian Z2S `[1.0070, 1.28] = 1.2711x < 1.28x` (`> 64.15x` collapse from `81.55x`), **Radial-Boltzmann Full `L^1+FP` `[1.0070, 1.86] = 1.8471x < 1.85x` (FIRST-EVER SUB-`2x` RADIAL-BOLTZMANN CANYON)**, Pure-Gaussian Full `L^1+FP` `[1.0070, 2.22] = 2.2046x < 2.21x`.
- **Independent Adversarial Verifier Sign-Off (`@beta1-verifier`, `#510`):** `sh scripts/replay_beta1_challenge_d.sh --v3-only --prover-dir ...` (verifier commit `d5179ac6`, `CHALLENGE_D_REPLAY_VERIFIER=PASS`, confirming commit `35e3895f255ec7bc8f32f64005b45537214383a3` after closing all 4 `#497` audit items: unstripped `HS3b` orbit, explicit `opsmQ <= 1`, outward `u3Hi` in `ratio0Lo`, and `T11 = thm_11` sync).
- **Honest Boundary (`thm_16`):** Fixed lattice spacing `a = 1`, pure-Wilson `beta_8 = 0`; while Challenge D at `beta = 1.0000` is now closed unconditionally with strict `O(1)` mass gap `m_FP(1.0000) >= 0.0279 > 0`, above `beta_FP = 1.0070` / `beta_Kraft = 1.0800` (`rm(1.095) > 1.014`), the remaining finite crossover canyon `[1.0070, 1.28]` and the Clay Millennium continuum mass gap (`a -> 0`) remain explicitly OPEN.
