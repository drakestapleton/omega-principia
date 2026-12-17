# Canyon Atlas v4 Receipt: Unified Ten-Milestone 4D SU(3) Yang-Mills Synthesis (E1 through E10)

- **Date (UTC):** `2026-12-17`
- **Campaign:** `ym_wave_20261217` (Wave 1 `E1..E5` + Wave 2 `E6..E10` + Unified Synthesis)
- **Stem:** `ym_su3_canyon_atlas_v4`
- **Hardware Scope:** `CPU_ONLY` synthesis certifier (`Mac == Spark` bit-exact; `E5` live 48-SM GB10 VFIO GPU telemetry `FULL_WORKLOAD_GPU_PASS`, `workload_kind=training`, `payload_bytes=233280000` across `8/8` $30^4$ Grid-4 chains at `990.94 TFLOPS`, `XID_DELTA=0`, archived in `docs/evidence/ym_20261217_e5_tile_sd5_grid4/RECEIPT.md` with honest disclosure of post-unload reset wiping `/tmp/e5_logs` and `/tmp/e5_lat16`).
- **Clay Continuum Boundary:** Pre-campaign Euclidean canyon `[1.45, 28.00]` (width `26.55`) narrows to `[1.46, 21.00]` (`-26.40%`, strictly global full-4D $D_{\mathrm{bdry}}=504$), `[1.46, 19.00]` (`-33.93%`, small-field-bordered $D_{\mathrm{bdry}}=504$), and `[1.46, 14.00]` (`-52.76%`, 2-step bordered RG). Unpolished $\beta=1.47$, large-field Peierls entropy on `[6, 13]`, and the continuum limit $a \to 0$ remain open (`clay_solved=0`, `as_to_0_open=1`).
- **Zenodo Status:** `STAGED_AWAITING_ZENODO_403_COOLDOWN` (`publish_bundle.sh --dry-run --zenodo-only` passed; `docs/library.json` untouched).

## What This Unlocks
1. **Hamiltonian Strong Coupling (`E1`, `E6`):** $\lambda^*(0.01) = 9.06511127 \times 10^{-4}$ (`2.91x` M14, `6,119x` KR100), $\Delta(\infty, 4\times 10^{-4}) \ge 3.298236$, first infinite-volume gap at $\lambda = 8\times 10^{-4}$ ($\Delta \ge 0.753628$).
2. **Euclidean IR & Unconditional MM-OSRP (`E4`, `E8`, `E10`):** First unconditional Makeenko-Migdal OSRP closure at **$\beta = 1.46$** (`E10` M14, Depth 8, Lag 16, `1,562,500` live $\mathbb{Z}^4$ walks, `2.4414T` pairs: `r16=0.9995, E16=0.99083170 < 1, m_bar >= 0.000573`), `95.6x` deeper margin at $\beta=1.45$ than M12, plus fail-closed Stieltjes-Hankel exclusion on Grids 1..3 (`2.58x`, `3.69x`, `1.83x`).
3. **Live 48-SM GB10 Silicon + Pure-OM-2 Tile (`E5`):** `TI_OP_SU3_SD5_SCORE` (`345` SM121 SASS insts, `0` spills, `nvdisasm INVALID=0`, `omega-mv` `c7193dd82`) + `8/8` $30^4$ Grid-4 chains (`990.94 TFLOPS`, `XID_DELTA=0`).
4. **Intermediate 2-Step RG & Full-4D $D_{\mathrm{bdry}}=504$ UV Descent (`E2`, `E3`, `E7`, `E9`):** All-$M$ full-4D $D_{\mathrm{bdry}}=504$ UV stability drops from $\beta_k \ge 28$ to **$\beta_k \ge 21$** (strictly global Symanzik LW) and **$\beta_k \ge 19$** (small-field-bordered LW), 2-step bordered RG closes at $\beta_0 = 14$, and small-field 2-step LW closes all $\beta_0 \in [6, 14]$.

## Verification & Parity Receipts
1. **Zero-Float Pure-OM-2 Certifier (`experiments/ym_wave_20261217/canyon_atlas_v4/ym_su3_canyon_atlas_v4_cert.om`):**
   - `omega-inspector scan --strict --json`: `rc=0`, `verdict="CLEAN"`, `F64_COUNT=0`.
   - MacBook ARM64 (`raw_logs/mac_arm64.txt`) == DGX Spark AArch64 (`raw_logs/spark_aarch64.txt`): bit-exact SHA-256 `217cd56c439124b24dcc5ac0ed7a5442ca0bd2f23097a3d33c352c565c0d0852`, `8/8` NCs PASS.
2. **Evidentia v2 (`OMEV02`) Zero-Axiom Formal Proof (`proofs/YmSu3CanyonAtlasV4.{evp,omev2,goals.txt}`):**
   - `evidentia_kernel_v2 --verify-v2 proofs/YmSu3CanyonAtlasV4.omev2 --no-axioms`: `OMEV02_KERNEL_V2_PASS profile=1 decls=62 slab_merkle_root=fa5b03aea04525583ccd633d1f659323c35434714630ea87233ec2fafb41f35c axiom_mask=0 declared_axioms=NONE`.
   - Cross-host bit-exact `.omev2` SHA-256 (`Mac == Spark`): `a15b2955efcc24e0cbbf6fdcff8fb28475a42620716b1ef3b2a81da909911aab`.
   - `sh publish_bundle.sh --verify-proof proofs/YmSu3CanyonAtlasV4.evp`: `rc=0`; 3 broken `.evp` NCs (`rc=74,76,76`).
3. **OM-3, OM-4, Binder, and Stage S9 `OMSC01` Capsule:**
   - `ym_su3_canyon_atlas_v4.om3c` (96B), `YmSu3CanyonAtlasV4.om4c` (128B, 3 NCs `rc=74,73,76`), binder `ATLAS_V4_OM4_BIND_PASS` (`rc=61` tamper).
   - `paper/ym_su3_canyon_atlas_v4.omp` (672B): Mac == Spark bit-exact `ff163d32ea894d45b2d9885f796410bcf9e5a4dfec49f7791217146309051329` (`x0=0xcd2ce37e491c5a99`, `root=0x8625f57c8afe2cdc`), `PAPER_LINT: PASS`, `OVERFULL_HBOX=0`, `publish_bundle.sh --dry-run --zenodo-only` `PASS`.

## Reproduction Commands
```sh
{ printf 'target a64macos\n'; cat experiments/ym_wave_20261217/canyon_atlas_v4/ym_su3_canyon_atlas_v4_cert.om; } | ~/.local/bin/omc > /tmp/atlas4_cert && chmod +x /tmp/atlas4_cert && codesign -s - -f /tmp/atlas4_cert && /tmp/atlas4_cert
evidentia_kernel_v2 --verify-v2 proofs/YmSu3CanyonAtlasV4.omev2 --no-axioms
sh publish_bundle.sh --verify-proof proofs/YmSu3CanyonAtlasV4.evp
```
