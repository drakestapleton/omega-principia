# Experiment 5 Receipt: Zero-Spill SM121 Tile Kernel (su3_sd5_score), 5-Operator SU(3) Schwinger-Dyson Algebra, and Live 48-SM GB10 Grid-4 (30^4, beta=6.4315) VFIO Run

- **Date (UTC):** `2026-12-17`
- **Campaign:** `ym_wave_20261217` (Wave 1, Milestone 5)
- **Stem:** `ym_su3_tile_sd5_grid4`
- **Hardware Scope:** `FULL_WORKLOAD_GPU_PASS` (`verdict=PASS`, `workload_kind=training` [4D $SU(3)$ lattice gauge Monte Carlo sampling], `payload_bytes=233280000` [`222.47 MiB`], `lattice_shape=30^4x4`, NVIDIA DGX Spark GB10, 48-SM Blackwell SM121, 100% Pure Seeded `OM-2` Linux `vfio-pci` + ARM SMMUv3 via `omega-vfio-compute-48g-v6 36 --hold`, `PID_PRE=PID_POST=222061`, `PRE/POST test-vec-vfio rc=0`, `DMESG_XID_BASE=0`, `DMESG_XID_AFTER=0`, `XID_DELTA=0`, `NVIDIA_MODS=0`, `spark-window` `20261217T044808Z-e7f494`, `held_s=931`, `spark_window_status=quiet_machine`).
- **Honest Data-Loss Disclosure (Zero Fabrication):** All 8/8 pre-registered $30^4$ Grid-4 chains (`200` configs, `104-108 s/chain`) and 5/5 $16^4$ SD5 ensembles (`150,994,944` B each) completed cleanly before teardown. Calling `touch /tmp/omega_vfio_stop` triggered `OMEGA_GPU_VFIO_RUNG2A: FAIL step=53 rc=-11 (wfl0=0x0011dead)` followed by a sudden host reset before page-cache flush, wiping `/tmp/e5_logs` and `/tmp/e5_lat16`. Therefore, only the surviving persistent Spark window JSONs, landed `omega-mv` SM121 kernel, and verbatim task logs are certified here; the Grid-4 blind holdout GEVP fit and live $16^4 \to 8^4 \to 4^4$ blocked SD5 regression are marked `WIPED_ON_POST_UNLOAD_RESET` (`NOT_RUN` offline; zero fabricated tables).
- **Clay Continuum Boundary:** This is a Tile SM121 kernel, algebra, and live 48-SM Monte Carlo telemetry milestone; physical $\beta = 6.00$ and the Clay $a \to 0$ mass gap remain open (`clay_solved=0`, `as_to_0_open=1`).

## What This Unlocks
1. **Part 5A (`omega-mv` `c7193dd82`, Interplane `HTTP=200`):** Adds `TI_OP_SU3_SD5_SCORE` (`op = 21`) to `omega-mv/gpu/tile/{ir.om,emit_sm121.om,gate.om}`: `345` SM121 Blackwell SASS instructions (`5,632` B), `max_reg = 43`, `peak_regs = 50 <= 62`, `spills = 0`, `smem = 0`, `40` `f32` score inputs (`160` B/link) to `20` `f32` Gram+RHS outputs (`80` B/link), verified Mac == Spark bit-exact SHA-256 `1a2c8f63bdf62625cd39107a35ded3aad96e24675cdd7463d325ead023a5ad3a`, `TILEC_SELFTEST PASS (57/57, 23/23 controls)`, `TILE_UNIFIED_GATE PASS (locks=3/3, positive=61, sm121=4/4)`, and Spark `nvdisasm -b SM121` (`354` lines, `INVALID=0`).
2. **Part 5B Pure-Omega Grid-4 (`30^4`) & 5-Op SD RG Suite:** Ships `omega-inspector --strict CLEAN` `su3_gb10_vfio_grid4.om` (`7/7` SM121 SASS kernels, `nvdisasm -b SM121` `INVALID=0`, live `GPU_SELFTEST_PASS` on 48-SM GB10), `su3_sd5_rg_tomography.om` (`SD5_SELFTEST_PASS` Mac == Spark bit-exact across exact `1x1, 1x2, 2x2, chair, parallelogram` `132`-staple 8-generator Gell-Mann SD equations and $2^4$ gauge-covariant block-spin decimation), `su3_grid4_gevp_{train,eval}.om`, and `su3_continuum_extrap4.om`.
3. **Surviving Live 48-SM GB10 Grid-4 Telemetry (`233,280,000` B Link Payload):** Certifies `990.94 TFLOPS` VFIO bring-up (`PID_PRE=PID_POST=222061`, `XID_DELTA=0`), `8/8` $30^4$ chains at $\beta_4 = 6.4315$ (`104-108 s/chain`), and COLD-vs-HOT final-plaquette convergence (`mean_COLD = 0.6332547694`, `mean_HOT = 0.6331524314`, `|diff| = 0.0001023380 << 0.001` pre-registered gate).

## Verification & Parity Receipts
1. **Zero-Float Pure-OM-2 Certifier (`experiments/ym_wave_20261217/e5_tile_sd5_grid4/src/ym_su3_tile_sd5_grid4_cert.om`):**
   - `omega-inspector scan --strict --json`: `rc=0`, `verdict="CLEAN"`, `F64_COUNT=0`.
   - MacBook ARM64 (`raw_logs/cert_mac.txt`) == DGX Spark AArch64 (`raw_logs/cert_spark.txt`): bit-exact SHA-256 `33d4a2d3418b90f4cfa333ff602bc434ce243a74f80d520b18f93b09a1f8912e`, 3 Pillars + `6/6` negative controls PASS.
2. **Evidentia v2 (`OMEV02`) Zero-Axiom Formal Proof (`proofs/YmSu3TileSd5Grid4.{evp,omev2,goals.txt}`):**
   - `evidentia_kernel_v2 --verify-v2 proofs/YmSu3TileSd5Grid4.omev2 --no-axioms`: `OMEV02_KERNEL_V2_PASS profile=1 decls=67 slab_merkle_root=7d1b2c910989b3b91e7b5ebeeb3221ec369a79c91a593c9847e9df7f44d989b6 axiom_mask=0 declared_axioms=NONE`.
   - Cross-host bit-exact `.omev2` SHA-256 (`Mac == Spark`): `89de1d63e61b6460bd51b8a154d6359eed3a513d9c03c2e53fce345d8a5de72a`.
   - `sh publish_bundle.sh --verify-proof proofs/YmSu3TileSd5Grid4.evp`: `rc=0`.
   - **Broken-Proof Negative Controls (`proofs/e5_tile_sd5_neg/`):** `NegCircularE5.evp` (`rc=74`), `NegFakeCasimir32.evp` (`rc=76`), `NegFakeLwNorm.evp` (`rc=76`).
3. **OM-3, OM-4, and Pure-OM-2 Binder:**
   - `experiments/ym_wave_20261217/e5_tile_sd5_grid4/ym_su3_tile_sd5_grid4.om3c` (96B, `OM3C01_VERIFY_OK`).
   - `proofs/YmSu3TileSd5Grid4.om4c` (128B, `OM4C01_VERIFY_OK`, 3 negative controls `rc=73,76,74`).
   - `src/omsci_ym_su3_tile_sd5_grid4_bind.om`: `omega-inspector CLEAN`, Mac == Spark `E5_TILE_SD5_GRID4_OM4_BIND_PASS`, 1-byte tamper `rc=61`.

## Reproduction Commands
```sh
{ printf 'target a64macos\n'; cat experiments/ym_wave_20261217/e5_tile_sd5_grid4/src/ym_su3_tile_sd5_grid4_cert.om; } | ~/.local/bin/omc > /tmp/e5_cert && chmod +x /tmp/e5_cert && codesign -s - -f /tmp/e5_cert && /tmp/e5_cert
evidentia_kernel_v2 --verify-v2 proofs/YmSu3TileSd5Grid4.omev2 --no-axioms
sh publish_bundle.sh --verify-proof proofs/YmSu3TileSd5Grid4.evp
```
