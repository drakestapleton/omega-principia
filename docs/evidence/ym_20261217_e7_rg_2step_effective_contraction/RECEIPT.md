# Experiment 7 Receipt: Two-Step (b=4) Symanzik Luscher-Weisz and Balaban RG Effective-Action Contraction with Exact Large-Field Entropy Isolation on beta in [6, 14]

- **Date (UTC):** `2026-12-17`
- **Campaign:** `ym_wave_20261217` (Wave 2, Milestone 7)
- **Stem:** `ym_su3_rg_2step_effective_contraction`
- **Hardware Scope:** `CPU_ONLY` (bit-exact across Apple Silicon ARM64 `a64macos` and DGX Spark AArch64 `a64linux`; GPU `NOT_RUN`, `XID_DELTA=0` N/A)
- **Clay Continuum Boundary:** Small-field 2-step ($b=4$) contraction closes across all $\beta_0 \in [6, 14]$ under Symanzik Luscher-Weisz; full 2-step bordered closure closes at $\beta_0 \ge 14$. The large-field Peierls entropy barrier across $\beta_0 \in [6, 13]$ and the continuum limit $a \to 0$ remain open (`clay_solved=0`, `as_to_0_open=1`).
- **Zenodo Status:** `STAGED_AWAITING_ZENODO_403_COOLDOWN` (`publish_bundle.sh --dry-run --zenodo-only` passed; `docs/library.json` untouched).

## What This Unlocks
1. **Two-Step ($b=4$) Fluctuation & Dimension-6 Contraction:** Anchored to `E3`'s certified $L=16$ 4D BZ Luscher-Weisz Hessian ($\gamma_{\mathrm{LW}} \le 0.849332$), two blocking steps give $\gamma_{\mathrm{LW}}^2 \le 0.721365$ (`-27.86%`), UV-shell variance contraction $0.504235$, and $b^{-4} = 1/16$ (`93.75%`) tree-level suppression of dimension-6 operators.
2. **Exact 12-Digit 2-Loop $SU(3)$ Asymptotic-Freedom Running:** Self-verified from `PI_LO/PI_HI`: $B_0 = 33/(4\pi^2) \in [0.835899765049, 0.835899765050]$, $B_1 = 459/(16\pi^4) \in [0.294505365931, 0.294505365932]$, yielding $\Delta\beta_2 \ge 1.158803$ (`1.1910` at $\beta_0=14$, `1.2462` at $\beta_0=6$).
3. **Sharp Separation at Physical $\beta_0 = 6.00$ & Full 2-Step Closure at $\beta_0 = 14$:**
   - Small-field 2-step Symanzik LW closes across ALL `9/9` points $\beta_0 \in [6, 14]$ ($\mathcal{R}_{\mathrm{SF}}^{\mathrm{LW}}(6) = 0.718033 < 1$), whereas Pure Wilson FAILS at $\beta_0 = 6.00$ ($\mathcal{R}_{\mathrm{SF}}^{W}(6) = 1.022348 \ge 1$, `NC3`).
   - Full 2-step bordered closure holds at $\beta_0 = 14$ ($\beta_{2,\mathrm{lo}} = 12.8090$, $S_{\mathrm{full}}^{\mathrm{LW}}(14) = 0.457122 < 1$) while failing at LW $\beta_0 = 13$ ($1.157688$) and Pure Wilson $\beta_0 = 14$ ($2.348611$, `NC7`), isolating the entire $\beta_0 \in [6, 13]$ obstruction to the large-field Peierls entropy barrier (`NC6`).

## Verification & Parity Receipts
1. **Zero-Float Pure-OM-2 Certifier (`experiments/ym_wave_20261217/e7_rg_2step_effective_contraction/ym_su3_rg_2step_effective_contraction_cert.om`):**
   - `omega-inspector scan --strict --json`: `rc=0`, `verdict="CLEAN"`, `F64_COUNT=0`.
   - MacBook ARM64 (`raw_logs/mac_arm64.txt`) == DGX Spark AArch64 (`raw_logs/spark_aarch64.txt`): bit-exact SHA-256 `e36e1d620dc847ea3ec45043e4d849337ab152df3a9e287eb3e6b7ff21011698`, `8/8` NCs PASS.
2. **Evidentia v2 (`OMEV02`) Zero-Axiom Formal Proof (`proofs/YmSu3Rg2StepEffectiveContraction.{evp,omev2,goals.txt}`):**
   - `evidentia_kernel_v2 --verify-v2 proofs/YmSu3Rg2StepEffectiveContraction.omev2 --no-axioms`: `OMEV02_KERNEL_V2_PASS profile=1 decls=64 slab_merkle_root=6c341ab1b305bbcca7f5db7e1aa216ed29fbcd9b918e119c956c24873cd43cd4 axiom_mask=0 declared_axioms=NONE`.
   - Cross-host bit-exact `.omev2` SHA-256 (`Mac == Spark`): `98b037e88fc85750707b4f6608d56e7c96ba4282ff7fab887eeba051a3e53f18`.
   - `sh publish_bundle.sh --verify-proof proofs/YmSu3Rg2StepEffectiveContraction.evp`: `rc=0`; 3 broken `.evp` NCs (`rc=74,76,76`).
3. **OM-3, OM-4, Binder, and Stage S9 `OMSC01` Capsule:**
   - `ym_su3_rg_2step_effective_contraction.om3c` (96B), `YmSu3Rg2StepEffectiveContraction.om4c` (128B, 3 NCs `rc=73,76,74`), binder `E7_RG_2STEP_OM4_BIND_PASS` (`rc=61` tamper).
   - `paper/ym_su3_rg_2step_effective_contraction.omp` (672B): Mac == Spark bit-exact `73333614206ec9dd6f5d9a5cc79947ef46af92d2e46b731df41a33ade6ed6442` (`x0=0xcfd52928d89ec13e`, `root=0x46efef142b636d28`), `PAPER_LINT: PASS`, `OVERFULL_HBOX=0`, `publish_bundle.sh --dry-run --zenodo-only` `PASS`.

## Reproduction Commands
```sh
{ printf 'target a64macos\n'; cat experiments/ym_wave_20261217/e7_rg_2step_effective_contraction/ym_su3_rg_2step_effective_contraction_cert.om; } | ~/.local/bin/omc > /tmp/e7_cert && chmod +x /tmp/e7_cert && codesign -s - -f /tmp/e7_cert && /tmp/e7_cert
evidentia_kernel_v2 --verify-v2 proofs/YmSu3Rg2StepEffectiveContraction.omev2 --no-axioms
sh publish_bundle.sh --verify-proof proofs/YmSu3Rg2StepEffectiveContraction.evp
```
