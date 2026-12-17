# Experiment 8 Receipt: Zero-Float SU(3) Stieltjes-Hankel Multi-Lag Spectral Exclusion and Unconditional Makeenko-Migdal Holder Ladder

- **Date (UTC):** `2026-12-17`
- **Campaign:** `ym_wave_20261217` (Wave 2, Milestone 8)
- **Stem:** `ym_su3_hankel_mm_spectral_exclusion`
- **Hardware Scope:** `CPU_ONLY` (bit-exact across Apple Silicon ARM64 `a64macos` and DGX Spark AArch64 `a64linux`; GPU `NOT_RUN`, `XID_DELTA=0` N/A)
- **Clay Continuum Boundary:** Unconditional MM Holder-Hankel bounds hold at $\beta \in \{1.43, 1.44, 1.45\}$ and are strictly separated from empirical Monte Carlo Grid 1..3 holdout correlators. Unpolished $\beta=1.46$, physical $\beta=6.00$, and the continuum limit $a \to 0$ remain open (`clay_solved=0`, `as_to_0_open=1`).
- **Zenodo Status:** `STAGED_AWAITING_ZENODO_403_COOLDOWN` (`publish_bundle.sh --dry-run --zenodo-only` passed; `docs/library.json` untouched).

## What This Unlocks
1. **Unconditional MM Holder-Hankel Ladder ($\beta=1.45$):** Anchored to `E4`'s unconditional Depth-7 Lag-14 contraction ($E_{14} \le 0.776806$), certifies $c_1 \le 0.982121$, unconditional 1-step spectral gap $\bar{m} \ge 0.018040$ (`78.4x` M12), and the first sub-threshold Hausdorff exclusion at $\lambda_* = 0.985$ ($\Phi(0.985) = 0.959854 < 1$, sharply open at $\lambda_* = 0.980$: `1.030736 >= 1`, `NC4`).
2. **Exact Algebraic Cantelli-Stieltjes Dominance:** Proves $\Phi_{\mathrm{HS3}} < \Phi_1$ unconditionally on reflection-positive moments (`15/32 = 0.468750` vs `5/14 = 0.357143`, reduced ratio `16/21 < 1`).
3. **Fail-Closed 5-Lag Degree-4 Stieltjes Audit on Live Grids 1..3 (Matched $r_0 m < 1.0$):**
   - **Grid 1:** `detH3_pos=1`, `hs5_valid=1`, `10.17% -> 3.93%` (`2.58x` gain over Markov).
   - **Grid 2:** `detH3_pos=1`, `hs5_valid=1`, `14.58% -> 3.95%` (`3.69x` gain over Markov).
   - **Grid 3:** `9/9` $2\times 2$ minors positive, fail-closed $3\times 3$ Stieltjes gate catches Monte Carlo noise (`detH3_pos=0`), rejects the invalid degree-4 bound (`hs5_valid=0`), and safely falls back to the certified 3-lag Cantelli-Stieltjes bound (`25.33% -> 13.78%`, `1.83x` gain).

## Verification & Parity Receipts
1. **Zero-Float Pure-OM-2 Certifier (`experiments/ym_wave_20261217/e8_hankel_mm_spectral_exclusion/ym_su3_hankel_mm_spectral_exclusion_cert.om`):**
   - `omega-inspector scan --strict --json`: `rc=0`, `verdict="CLEAN"`, `F64_COUNT=0`.
   - MacBook ARM64 (`raw_logs/mac_arm64.txt`) == DGX Spark AArch64 (`raw_logs/spark_aarch64.txt`): bit-exact SHA-256 `85cb36f62f5d7c35560967ec0132fa061fb0922a08761bfb5ed4de05209fb5fb`, `8/8` NCs PASS.
2. **Evidentia v2 (`OMEV02`) Zero-Axiom Formal Proof (`proofs/YmSu3HankelMmSpectralExclusion.{evp,omev2,goals.txt}`):**
   - `evidentia_kernel_v2 --verify-v2 proofs/YmSu3HankelMmSpectralExclusion.omev2 --no-axioms`: `OMEV02_KERNEL_V2_PASS profile=1 decls=62 slab_merkle_root=bb653ac2dc3e8e17d4172e2db6160835023493c4ea82a10312b1e5cee26bb3ec axiom_mask=0 declared_axioms=NONE`.
   - Cross-host bit-exact `.omev2` SHA-256 (`Mac == Spark`): `bfbec98c915f5f1564206b4fa008f44a864b8da7828d80241bf152a4fc4ddd4c`.
   - `sh publish_bundle.sh --verify-proof proofs/YmSu3HankelMmSpectralExclusion.evp`: `rc=0`; 3 broken `.evp` NCs (`rc=74,76,76`).
3. **OM-3, OM-4, Binder, and Stage S9 `OMSC01` Capsule:**
   - `ym_su3_hankel_mm_spectral_exclusion.om3c` (96B), `YmSu3HankelMmSpectralExclusion.om4c` (128B, 3 NCs `rc=74,73,76`), binder `E8_HANKEL_MM_OM4_BIND_PASS` (`rc=61` tamper).
   - `paper/ym_su3_hankel_mm_spectral_exclusion.omp` (672B): Mac == Spark bit-exact `700ab7d53a78712a4849d0c9d487038ef0da89b966e88aee7cb4d08e517ff6a3` (`x0=0x942a141ee3513ad4`, `root=0x35540157726b59fe`), `PAPER_LINT: PASS`, `OVERFULL_HBOX=0`, `publish_bundle.sh --dry-run --zenodo-only` `PASS`.

## Reproduction Commands
```sh
{ printf 'target a64macos\n'; cat experiments/ym_wave_20261217/e8_hankel_mm_spectral_exclusion/ym_su3_hankel_mm_spectral_exclusion_cert.om; } | ~/.local/bin/omc > /tmp/e8_cert && chmod +x /tmp/e8_cert && codesign -s - -f /tmp/e8_cert && /tmp/e8_cert
evidentia_kernel_v2 --verify-v2 proofs/YmSu3HankelMmSpectralExclusion.omev2 --no-axioms
sh publish_bundle.sh --verify-proof proofs/YmSu3HankelMmSpectralExclusion.evp
```
