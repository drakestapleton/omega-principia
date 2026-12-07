# Audit Receipt — 4D SU(3) Balaban UV Floor Waves 2–3 (`su3_balaban_zother_peierls_coupled_4ch_uv`, Paper #489)

- **Date:** 2026-12-07
- **Author:** M. Drake Stapleton (ORCID: 0009-0002-6890-7111)
- **Compute Scope:** `CPU_ONLY` (`Accelerator: NOT_RUN`; Pure Seeded OM-2 + Dual-Node Lean 4 Zero-`Classical.choice` Verification + DGX Spark 20-Core Grace CPU; Zero C, Zero GCC, Zero Python, Zero Wolfram)
- **Upstream Baseline:** Paper #487 (`10.5281/zenodo.24912270`), `yang` `d4b386228a3687ed2d48743ad2a7c724baeea683`

## 1. Lean 4 Formal Verification Gate (`0 sorry`, `0 native_decide`, Zero `Classical.choice`)
- **Standalone Dual-Node Proof (`proofs/SU3BalabanZotherPeierlsCoupled4ChUVLaw.lean`):**
  - SHA-256: `aea7f98b687bed34a6d7bff24ef216e88ad92250d0f6bb05f42cf99af75b7b3b` (`302` lines, `16,433` bytes)
  - Verified byte-identically on BOTH DGX Spark Lean `4.36.0` (`0.67s`, `481.0 MiB` peak RSS `<= 1.5 GiB`, `0` swaps) AND MacBook Lean `4.32.2` (`nice -n 15 lean -j 1`): `0` errors, `0` warnings, `sorry_count: 0`, `native_decide_count: 0`
  - Byte-identical `#print axioms` output SHA-256 (Spark == MacBook): `ac8640cf9bf66c7184c5a017467361bbe3c8a7b7a36967f567d68303923f43e5`
  - `#print axioms` (`20/20` = `10` positive + `10` `neg_ctrl_01..10`): `18/20 []`, `2/20 [propext, Quot.sound]` (`axioms: [propext, Quot.sound]`, ZERO `Classical.choice`)
- broken_model_controls: 10 (`neg_ctrl_01_live_plf_rejects_beta15_beta20`, `neg_ctrl_02_drop_outer_tail_underestimates_z1_at_b4`, `neg_ctrl_03_drop_ch_quartic_underestimates_z1`, `neg_ctrl_04_finite_L_penalty_strictly_monotone`, `neg_ctrl_05_drop_r8_jacobian_shifts_z1`, `neg_ctrl_06_linear_n33_falsely_underestimates_xi`, `neg_ctrl_07_bfs_tree_has_7_four_chord_plaquettes`, `neg_ctrl_08_old_4e_and_504sq_fail_at_new_floors`, `neg_ctrl_09_honest_beta6_open_across_all_channels`, `neg_ctrl_10_buggy_u64_exp_and_mercator_ln_refuted`, all refuted in Lean 4 kernel and paired with `13/13` executed pure-`OM-2` controls).

## 2. Pure-OM-2 Static Scan & 3-Node Bit-Exact 672-byte `OMSC01` Capsule Parity
- **All `5/5` Pure-`OM-2` Source Files Pass `omega-inspector scan --strict --json` (`rc=0 CLEAN`):**
  - `src/omsci_su3_balaban_zother_peierls_coupled_4ch_uv.om`: `rc=0 CLEAN` (`max_regs=10`), SHA-256 `1ae77d28477fb6e247c92de81ac9de64ac23b4e6627ebe6d6e8d4163196cc723`
  - `src/omsci_su3_balaban_zother_peierls_coupled_4ch_uv_publish.om`: `rc=0 CLEAN` (`max_regs=9`), SHA-256 `3ec38ece706d82b4a923548dcdf2792318b4f8c40c3769c4bc588a7e7ca6bfe7`
  - `src/su3_uv_floor_wave3_zother_peierls.om`: `rc=0 CLEAN`, SHA-256 `3bd21b318d561b9f3d31b8591b65c2215f5d9129680da2a3e47020e5cb317033` → MacBook == Spark bit-exact `.out` SHA-256 `eacd27c90731018f16b9fa5c5d1394df9fada01f5b7bcab6fff71442044a6f44`
  - `src/su3_uv_floor_wave2_tree_peierls.om`: `rc=0 CLEAN`, SHA-256 `c1f7abf18bd501a281b89c6c24df5a7fb998ac5ad54bd10c46b892424f55234a` → Spark 20-core `.out` SHA-256 `3f7312d3509c...`
  - `src/su3_uv_floor_wave3_unified_joint_closure.om`: `rc=0 CLEAN` (`spill_regs=0`), SHA-256 `3d1f0c72547904d55e675f86d20c971b980532cc3dd4298b50b3071ae9755999` → MacBook == Spark bit-exact `.out` SHA-256 `fa69e692cf649f7c28b4f02318a6d783247886a9b7a87c16dde220d8e18897a3`
- **3-Node Bit-Exact `.omp` Capsule (`MacBook a64macos == DGX Spark aarch64 == Raspberry Pi 5 hub aarch64`):**
  - `paper/su3_balaban_zother_peierls_coupled_4ch_uv.omp` (`672-byte`): SHA-256 `621fa27fc8267d1e859b0a8f003c06a41a4d8484c800140132953b61bfa134dd`
  - `omh08_x0`: `0x8e49b9b613655b98`, `root_digest`: `0xdf1d81006ee36ff7`
  - Witness stdout SHA-256 (3-node identical): `7065e0a2fcbd3d352f91229aa58558e542f6e14b35456b38382d588b3b76b39b`
  - `omega-inspector verify-capsule`: `rc=0 PASS`; `6/6` internal tamper guards (`rc=61..66`); external 1-bit tamper (`byte 192 ^= 1`) `rc=61 FAIL`, publisher emits `0` bytes on BOTH MacBook and Spark.
- **2-Node Bit-Exact Fail-Closed Publisher (`MacBook == Spark`) & PDF Gate:**
  - `paper/su3_balaban_zother_peierls_coupled_4ch_uv.tex`: SHA-256 `ab46dd7537ac349c9b793cbd38080aea98dbcf515bc97ca2f4b472733561b5a8`
  - `paper/su3_balaban_zother_peierls_coupled_4ch_uv.zenodo.json`: SHA-256 `37c26ee73b119b39e52d6ef427245219fb6c7d1ec325c89d3a39928bdbc2f834` (`JQ_EMPTY=PASS`)
  - `paper/su3_balaban_zother_peierls_coupled_4ch_uv.cff`: SHA-256 `1dc0deb96d71a81ff6971903c6335ab923207282839dcb5dbaf2ca928641eea1`
  - `paper/su3_balaban_zother_peierls_coupled_4ch_uv.pdf` (`83,968` bytes): SHA-256 `1b4b318b466d9a63a7d72220756ec5de3554d3d2d640fe1a2e58e80c9dc62c50`, `tectonic rc=0`, `OVERFULL_HBOX=0`, `PLURAL_HITS=0`.

## 3. Cross-Cited Preprints (Canonical Live Zenodo URLs, Verified `HTTP 200`)
- Paper #487 (Wave 1 4D `SU(3)` Balaban UV Floor Collapse, `continues`): https://zenodo.org/records/24912270
- Paper #488 (Wave 1 Live 48-SM GB10 Sustained ~1-PFLOP Canyon): https://zenodo.org/records/24912545
- Paper #486 (Lemma #26 Haar-Jacobian Counterterm & 4-Channel Bridge): https://zenodo.org/records/24910628
- Paper #485 (Lemma #25 Saddle-Det Homotopy & `D_bdry <= 504`): https://zenodo.org/records/24910188
- Paper #483 (Lemma #24 Unconditional Chromatic Peierls): https://zenodo.org/records/24909603

## 4. Honest Mathematical Scope & Open Boundaries
- **Verified Scope:** Fixed lattice spacing `a > 0`; patched zero-overflow `exp_neg_fr` + `artanh` `ln_ge1` + `27 sqrt(3) / pi <= 14.885881`; unconditional temporal-gauge `Z_other/Z_Lambda` drop-in `49/16` Peierls (`ALL M >= 1: 44`, `L=4..inf: 38/35/34/33/33` `delta=5/4`; `42/40` `delta=1`); zero-hardcoding coupled 4-channel axial `D=1` KP (`ALL M >= 1: 36`, `L=4..inf: 31/28/27/26`, `delta=1: 34/32`) and `D_bdry=504` bipartite (`55/43`) & 2-species FP (`ALL M >= 1: 40`, `L=16/inf: 33`, `delta=1: 38/37`); exact bipartite `Xi(N_33)` (`BUD_SF: 0.027798 -> 0.030061`, `BUD_LF` `33.8x`); super-balanced `Q_4` tree `T*` (`M=1` `89/84/77/63`; finite-`M` `M=8,16` `86/81`).
- **Open Boundaries (NOT Proved):** Fixed `a > 0`; physical `β = 6.0` remains strictly open across all channels (`T*` SF `7.478 >> 0.0301`, Peierls `0`), `mode=3` (`28/27/25/30`) is a Gaussian-det benchmark pending full non-Gaussian remainder, All-`M` Loewner certification of `T*` is pending Wave 4, and the Clay Millennium continuum limit (`a -> 0`) remains explicitly OPEN.
- **Voice & Provenance:** Solo human author M. Drake Stapleton (`I`/`my`/`me`, `PLURAL_HITS=0`); AI tooling disclosed transparently in provenance section.
