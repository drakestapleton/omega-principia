# Experiment 1 Receipt: Exact SU(3) Vacuum-Link Weingarten Norm Collapse & Stratified Continuous-Time Kotecky-Preiss (Infinite-Volume 3+1D Kogut-Susskind)

- **Date (UTC):** `2026-12-17`
- **Campaign:** `ym_wave_20261217` (Wave 1, Milestone 1)
- **Stem:** `ym_su3_ks_weingarten_ct_kp`
- **Hardware Scope:** `CPU_ONLY` (bit-exact across Apple Silicon ARM64 `a64macos` and DGX Spark AArch64 `a64linux`; GPU `NOT_RUN`, `XID_DELTA=0` N/A)
- **Clay Continuum Boundary:** Fixed lattice spacing `a = 1` on $\mathbb{Z}^3 \times \mathbb{R}$. Physical weak coupling $\beta = 6.00$ ($\lambda = 1.50$) and the continuum limit $a \to 0$ remain open (`clay_solved=0`, `as_to_0_open=1`).
- **Zenodo Status:** `STAGED_AWAITING_ZENODO_403_COOLDOWN` (single polite probe returned HTTP `403`; zero retries; `publish_bundle.sh --dry-run --zenodo-only` passed `files=10 om_files=4 sums_verified=1`; `docs/library.json` untouched).

## What This Unlocks
Replacing the uniform plaquette norm ceiling `||V_p|| <= 6` with the exact **Universal Vacuum-Link Weingarten Norm Theorem** (`||P_out V_p P_in|| = sqrt(2)` identically across 80 of 81 single-species link-transition tuples via degree-1 $SU(3)$ Haar Weingarten integration and $\mathbb{Z}_3$ triality orthogonality, strictly separated from $SU(2)$'s norm-squared `4`) cuts the continuous-time Kotecky-Preiss node-weight ratio by `2.77x` (`1052.662376 -> 378.990062`) and lifts the certified infinite-volume 3+1D $SU(3)$ mass-gap radius strictly past both prior discrete-slab (`M12`) and uniform continuous-time (`M14`) records across the full gap range $m \in [0.01, 5.25]$.

## Key Certified Numbers (Zero-Float `OM-2`, `F64_COUNT=0`)

| Metric | Value | Comparison |
|---|---:|---|
| 1-species vacuum-touching tuples (`||P_out V_p P_in|| = sqrt(2)`) | `80 / 81` | Only `(t11)^4` at ceiling `6` |
| 2-species `(\mathcal{F}, \mathcal{H})` tuples (`<= sqrt(2)`) | `1,295 / 1,296` | `3j` dim `1+5+3=9`, deg-2 Wg `16/8=2` |
| $SU(3)$ vs $SU(2)$ vacuum norm-squared | `2` vs `4` | $\mathbb{Z}_3$ triality kills $\mathbf{3} \otimes \mathbf{3} \to \mathbf{1}$ |
| Optimal fugacity / Y (`Q32` outward-rounded) | $\theta^* = 0.75, Y^* = 0.135$ | `W_node/Y`: `1052.66 -> 378.99` (`2.77x`) |
| $\lambda^*(m=0.01)$ on $\mathbb{Z}^3 \times \mathbb{R}$ | `7.50867283e-4` | `2.41x` M14 (`3.110e-4`), `1.985x` M12 (`3.783e-4`), `5,068x` KR($100^3$) |
| $\lambda^*(m=3.20)$ on $\mathbb{Z}^3 \times \mathbb{R}$ | `3.00911121e-4` | `2.47x` M14, `3,625,435x` M12 |
| $\Delta(\infty, \lambda = 4 \times 10^{-4})$ | `>= 2.368600` | `44.4%` of bare gap `16/3` (outside M12 & M14 domains) |
| $\Delta(\infty, \lambda = 7 \times 10^{-4})$ | `>= 0.145050` | `2.7%` of bare gap `16/3` |

## Verification & Parity Receipts

1. **Zero-Float Pure-OM-2 Certifier (`experiments/ym_wave_20261217/e1_ks_sw2_ct_kp/ym_su3_ks_sw2_ct_kp_cert.om`):**
   - `omega-inspector scan --strict --json`: `rc=0`, `verdict="CLEAN"`, `max_regs=26`, `reg_over=0`.
   - MacBook ARM64 (`raw_logs/mac_arm64.out`) == DGX Spark AArch64 (`raw_logs/spark_aarch64.out`): bit-exact SHA-256 `01103e3c70e01a3e145cf7ec6c77ab5950cc497e4898db7b899d5bf77c91193e`, `ALL_SU3_KS_WEINGARTEN_CT_KP_GATES_PASS=1` (3 Pillars + `NC1..NC8` PASS).
2. **Evidentia v2 (`OMEV02`) Zero-Axiom Formal Proof (`proofs/YmSu3KsWeingartenCtKp.{evp,omev2,goals.txt}`):**
   - `evidentia_kernel_v2 --verify-v2 proofs/YmSu3KsWeingartenCtKp.omev2 --no-axioms`: `OMEV02_KERNEL_V2_PASS profile=1 decls=77 slab_merkle_root=260400c3bafcf2f11dab89faf7fafbe4ef6a406bf6501bd58a528d9788657c2e axiom_mask=0 declared_axioms=NONE`.
   - Cross-host bit-exact `.omev2` SHA-256 (`Mac == Spark`): `c9276f72184dce42be12270fa7aa48dac9abfc64833a3827a209f95eb9c43ba9`.
   - `sh publish_bundle.sh --verify-proof proofs/YmSu3KsWeingartenCtKp.evp`: `rc=0`.
   - **Broken-Proof Negative Controls (`proofs/e1_wg_neg/`):**
     - `NegSu2EqualsSu3.evp`: `OMEV02_KERNEL_V2_REJECT rc=76`
     - `NegBadDeg2Wg.evp`: `OMEV02_KERNEL_V2_REJECT rc=76`
     - `NegSupercritGap.evp`: `OMEV02_KERNEL_V2_REJECT rc=76`
     - `NegCircularCert.evp`: `OMEV02_SOURCE_REJECT line=4 rc=74`
3. **OM-3, OM-4, and Pure-OM-2 Binder:**
   - `om3c --selftest`: `OM3C_SELFTEST_PASS checks=6/6`; `ym_su3_ks_sw2_ct_kp.om3c` (96B) `OM3C01_VERIFY_OK`, SHA-256 `46f673bc52d876f71628d368d746284c0be60a31af483f73a3fadff11b805dcd`.
   - `cap_check --check proofs/YmSu3KsWeingartenCtKp.om4cap`: `OM4_CAP_VALID objs=10/10 fields=14/14 obs=255 evidence_tier=2 claim_tier=2`; `cap_exec --emit-om4c` / `--verify-om4c`: `OM4C01_VERIFY_OK bytes=128`; negative controls `OM4_NEG_PROMO_RC=73`, `OM4_NEG_DOM_RC=74`, `OM4_NEG_SELF_RC=76`.
   - `src/omsci_ym_su3_ks_weingarten_ct_kp_bind.om`: `omega-inspector --strict CLEAN`; MacBook & Spark `E1_WG_OM4_BIND_PASS decls=77 axioms=0 om4c=128B obs=255 tiers=2/2`; 1-byte tamper `rc=61`.
4. **Stage S9 `OMSC01` Capsule & Preprint (`paper/ym_su3_ks_weingarten_ct_kp.{omp,tex,pdf,zenodo.json,cff}`):**
   - `src/omsci_ym_su3_ks_weingarten_ct_kp.om` & `_publish.om`: both `omega-inspector --strict CLEAN`.
   - 672-byte capsule `paper/ym_su3_ks_weingarten_ct_kp.omp`: `7/7` gates + `6/6` negative controls (`rc=61..66`), Mac == Spark bit-exact SHA-256 `3597c6ceed57da227d1c90c3fad651ff30f2f145ab71622790d50a7ed7fc90c8` (`omh08_x0=0x0228b498138e1a70`, `root_digest=0xf349ca8d1725f7b5`).
   - Strict paper prose lint (`omsci_paper_lint`, mode `0`, zero overrides): `PAPER_LINT: PASS`.
   - Reproducible `tectonic` PDF build: `OVERFULL_HBOX=0`.
   - `publish_bundle.sh --dry-run --zenodo-only`: `PUBLISH_BUNDLE_DRY_RUN: PASS stem=ym_su3_ks_weingarten_ct_kp files=10 om_files=4 sums_verified=1`.

## Reproduction Commands
```sh
# 1. Zero-float OM-2 certifier (macOS ARM64; drop target line on Linux AArch64)
{ printf 'target a64macos\n'; cat experiments/ym_wave_20261217/e1_ks_sw2_ct_kp/ym_su3_ks_sw2_ct_kp_cert.om; } | ~/.local/bin/omc > /tmp/e1_cert && chmod +x /tmp/e1_cert && codesign -s - -f /tmp/e1_cert && /tmp/e1_cert

# 2. Zero-axiom Evidentia v2 proof replay
evidentia_kernel_v2 --verify-v2 proofs/YmSu3KsWeingartenCtKp.omev2 --no-axioms
sh publish_bundle.sh --verify-proof proofs/YmSu3KsWeingartenCtKp.evp

# 3. Fail-closed OM-4 binder
cat proofs/YmSu3KsWeingartenCtKp.om4cap proofs/YmSu3KsWeingartenCtKp.om4c proofs/YmSu3KsWeingartenCtKp.omev2 proofs/YmSu3KsWeingartenCtKp.goals.txt proofs/YmSu3KsWeingartenCtKp.evp | /tmp/e1_bind
```
