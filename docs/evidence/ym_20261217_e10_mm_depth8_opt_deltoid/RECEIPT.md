# Experiment 10 Receipt: Live Z^4 Depth-8 (1.56M Walks, Lag 16) Unconditional Cauchy-Schwarz M14 Closure at beta=1.46 and Quartic SU(3) Deltoid Variance Leverage

- **Date (UTC):** `2026-12-17`
- **Campaign:** `ym_wave_20261217` (Wave 2, Milestone 10)
- **Stem:** `ym_su3_mm_depth8_opt_deltoid`
- **Hardware Scope:** `CPU_ONLY` (bit-exact across Apple Silicon ARM64 `a64macos` and DGX Spark AArch64 `a64linux`; GPU `NOT_RUN`, `XID_DELTA=0` N/A)
- **Clay Continuum Boundary:** Unconditional Makeenko-Migdal OSRP Cauchy-Schwarz contraction now closes through $\beta = 1.46$ on exact committed M12 128-bit Cholesky inputs (`r16=0.9995, E16=0.99083170`). Unpolished $\beta=1.47$ (`r16=1.0109`), physical $\beta=6.00$, and the continuum limit $a \to 0$ remain open (`clay_solved=0`, `as_to_0_open=1`).
- **Zenodo Status:** `STAGED_AWAITING_ZENODO_403_COOLDOWN` (`publish_bundle.sh --dry-run --zenodo-only` passed; `docs/library.json` untouched).

## What This Unlocks
1. **First Unconditional MM-OSRP Closure at $\beta = 1.46$ (M14, Depth 8, Lag 16):** Live zero-recursion $\mathbb{Z}^4$ enumeration of all **1,562,500** Depth-8 walks (**2,441,406,250,000** pairs, `3,840` exact 5-state profiles, strict worst-case `maxH6` error bound) strictly improves ALL 5 couplings $\beta \in \{1.43..1.47\}$ over Depth 7 (`E4`) and flips **$\beta = 1.46$** from open (`r14=1.0021, E14=1.0294`) to unconditionally closed (**`r16=0.9995, E16=0.99083170 < 1`**), certifying an unconditional 1-step spectral gap $\bar{m}(1.46) \ge 0.000573 > 0$, while deepening $\beta = 1.45$ to `r16=0.9811, E16=0.73616116` (`95.6x` deeper margin than M12).
2. **Exact Depth-8 Geometry Discovery (`d8_wh = 3`) & `Torus-34^4` Disjointness:** Discovers that Depth 8 is the first depth where the worst-hit free-edge count jumps from `2` to `3` (`d8_wh=3`, `d8_nofree=30,512`, endpoint split `1,219,764 / 296,912 / 45,824`), and certifies `Torus-34^4` Depth-8 cone disjointness at offset `17` (`0` collisions vs `450` at offset `7`, `NC1`).
3. **Quartic $SU(3)$ Vandermonde-Deltoid Variance Profile:** Maps the exact quartic variance ceiling $y_{\mathrm{delt}}^2(x)$ vs quadratic $(1-x)/2$ across $x \in [0.00, 0.30]$ (`3.232x`, `4.170x`, `5.497x`, `6.375x`, `7.454x` tighter; outside witness $(0, 1/\sqrt{3})$ rejected at $D = +4/3$, `NC6`).

## Verification & Parity Receipts
1. **Zero-Float Pure-OM-2 Certifier (`experiments/ym_wave_20261217/e10_mm_depth8_opt_deltoid/ym_su3_mm_depth8_opt_deltoid_cert.om`):**
   - `omega-inspector scan --strict --json`: `rc=0`, `verdict="CLEAN"`, `F64_COUNT=0`.
   - MacBook ARM64 (`raw_logs/mac_arm64.txt`) == DGX Spark AArch64 (`raw_logs/spark_aarch64.txt`): bit-exact SHA-256 `69dbb83453a2bdb048589091ab003a9892c4142b8c8887e7fa8a0e68e4d02c38`, `8/8` NCs PASS.
2. **Evidentia v2 (`OMEV02`) Zero-Axiom Formal Proof (`proofs/YmSu3MmDepth8OptDeltoid.{evp,omev2,goals.txt}`):**
   - `evidentia_kernel_v2 --verify-v2 proofs/YmSu3MmDepth8OptDeltoid.omev2 --no-axioms`: `OMEV02_KERNEL_V2_PASS profile=1 decls=62 slab_merkle_root=e4195189840a7de25789b2523a8307039c0817ff1734ab5cc41939095e33a59d axiom_mask=0 declared_axioms=NONE`.
   - Cross-host bit-exact `.omev2` SHA-256 (`Mac == Spark`): `da79c06c9b4259665eb683407bc14f716425ac10f13fcdaedb999ce4496df274`.
   - `sh publish_bundle.sh --verify-proof proofs/YmSu3MmDepth8OptDeltoid.evp`: `rc=0`; 3 broken `.evp` NCs (`rc=74,76,76`).
3. **OM-3, OM-4, Binder, and Stage S9 `OMSC01` Capsule:**
   - `ym_su3_mm_depth8_opt_deltoid.om3c` (96B), `YmSu3MmDepth8OptDeltoid.om4c` (128B, 3 NCs `rc=74,73,76`), binder `E10_MM_DEPTH8_M14_OM4_BIND_PASS` (`rc=61` tamper).
   - `paper/ym_su3_mm_depth8_opt_deltoid.omp` (672B): Mac == Spark bit-exact `ad28dac6fded3aa28da5bb7de6e3ef4d7f1099803f9672e0094fc5600693a853` (`x0=0xedb621ed1c875136`, `root=0xf447abb4d8a6c90e`), `PAPER_LINT: PASS`, `OVERFULL_HBOX=0`, `publish_bundle.sh --dry-run --zenodo-only` `PASS`.

## Reproduction Commands
```sh
{ printf 'target a64macos\n'; cat experiments/ym_wave_20261217/e10_mm_depth8_opt_deltoid/ym_su3_mm_depth8_opt_deltoid_cert.om; } | ~/.local/bin/omc > /tmp/e10_cert && chmod +x /tmp/e10_cert && codesign -s - -f /tmp/e10_cert && /tmp/e10_cert
evidentia_kernel_v2 --verify-v2 proofs/YmSu3MmDepth8OptDeltoid.omev2 --no-axioms
sh publish_bundle.sh --verify-proof proofs/YmSu3MmDepth8OptDeltoid.evp
```
