# Experiment 3 Receipt: Two-Scale 5-Plane Axial-Gauge SU(3) UV Peierls Stability and Symanzik Luscher-Weisz Closure at beta_k >= 11

- **Date (UTC):** `2026-12-17`
- **Campaign:** `ym_wave_20261217` (Wave 1, Milestone 3)
- **Stem:** `ym_uv_axial_5plane_2scale_lw`
- **Hardware Scope:** `CPU_ONLY` (bit-exact across Apple Silicon ARM64 `a64macos` and DGX Spark AArch64 `a64linux`; GPU `NOT_RUN`, `XID_DELTA=0` N/A)
- **Clay Continuum Boundary:** Fixed lattice spacing `a = 1` on the strictly 5-plane axial-gauge problem (mask `31`, excluding plane `(2,3)`). Physical weak coupling $\beta = 6.00$ and the continuum limit $a \to 0$ remain open in both Arm A and Arm B (`clay_solved=0`, `as_to_0_open=1`).
- **Zenodo Status:** `STAGED_AWAITING_ZENODO_403_COOLDOWN` (prior polite probe in M1 returned HTTP `403`; skipped redundant probe; `publish_bundle.sh --dry-run --zenodo-only` passed; `docs/library.json` untouched).

## What This Unlocks
On the strictly 5-plane axial-gauge $SU(3)$ ultraviolet Peierls problem (bitmask `31 = {(0,1),(0,2),(0,3),(1,2),(1,3)}`, explicitly excluding `(2,3)`), pure-Wilson single-scale stability stalls at $\beta_k \ge 12$ (`S(12)=0.945078 < 1`; `S(11)=2.586181 > 1`). Separating pure-Wilson (**Arm A**) from tree-level Symanzik Luscher-Weisz (**Arm B**, $c_0 = 5/3$, $c_1 = -1/12$ on the exact same 5-plane mask `31`), exact zero-float 4D Brillouin-zone $3\times 3$ Hessian inversion ($L=8$: `4,096` modes; $L=16$: `65,536` modes) proves `100%` pointwise Loewner dominance $H_{\mathrm{LW},5}(k) \succeq H_{W,5}(k)$ with variance trace reduction $\gamma_{\mathrm{LW}} \le 0.849332$ (`-15.07%`, quartic `-27.86%`) and UV-shell variance fraction `83.61%`. Combining this with an exact global nonlinear $SU(3)$ Frobenius matrix SOS identity $S_{\mathrm{LW},5}(U) \ge S_{W,5}(U)$ (`c_act=1` globally; `c_act=55/48=1.145833` on small-field-bordered defects) breaks the strictly 5-plane $\beta_k = 12$ barrier down to **$\beta_k^{\mathrm{LW5}} \ge 11$** (`S(11)=0.641320 < 1`, `35.9%` margin; `S(12)=0.382058 < 0.50`; sharp failure at $\beta=10$ with `S(10)=1.717602`).

## Certified Arms (Zero-Float `OM-2`, `F64_COUNT=0`, Strict Mask `31`)

| Arm / Scope | $\beta=10$ $S_{\mathrm{tot}}$ | $\beta=11$ $S_{\mathrm{tot}}$ | $\beta=12$ $S_{\mathrm{tot}}$ | Certified Floor | Sharp Failure Witness |
|---|---:|---:|---:|---:|---|
| Arm A `PURE_WILSON_5PLANE` (`id=1`) | `70.444567` | `2.586181` | `0.945078` | `12` | Fails `beta=11` (`NC3`) and `beta=6.00` (`NC6`) |
| Arm B1 `SYMANZIK_LW_5PLANE_GLOBAL` (`c_act=1`) | `70.383615` | `2.531092` | `0.894825` | `12` | Tighter `beta=12` margin; fails `beta=11` (`NC4`) |
| Arm B2 `SYMANZIK_LW_5PLANE_BORDERED` (`c_act=55/48`) | `1.717602` | `0.641320` | `0.382058` | `11` | Breaks `beta=12` cliff; fails `beta=10` (`NC5`) and `beta=6.00` (`NC6`) |

## Verification & Parity Receipts
1. **Zero-Float Pure-OM-2 Certifier (`experiments/ym_wave_20261217/e3_uv_5plane_2scale_lw/ym_uv_axial_5plane_2scale_lw_cert.om`):**
   - `omega-inspector scan --strict --json`: `rc=0`, `verdict="CLEAN"`.
   - MacBook ARM64 (`raw_logs/mac_arm64.txt`) == DGX Spark AArch64 (`raw_logs/spark_aarch64.txt`): bit-exact SHA-256 `cc699ebe7edfd5291ccbda26045cc58950830abd3a2de3071d51bbf6f94aed01`, `ALL_UV_AXIAL_5PLANE_2SCALE_LW_GATES_PASS=1` (3 Pillars + `NC0..NC7` PASS).
2. **Evidentia v2 (`OMEV02`) Zero-Axiom Formal Proof (`proofs/YmUvAxial5Plane2ScaleLw.{evp,omev2,goals.txt}`):**
   - `evidentia_kernel_v2 --verify-v2 proofs/YmUvAxial5Plane2ScaleLw.omev2 --no-axioms`: `OMEV02_KERNEL_V2_PASS profile=1 decls=74 slab_merkle_root=e8829238757c59f66bd4c3a961dcd7871b4196460f8c799d1bf54ee5b1aa9e24 axiom_mask=0 declared_axioms=NONE`.
   - Cross-host bit-exact `.omev2` SHA-256 (`Mac == Spark`): `f16866ac1ef529b56cdd813d07c8acf04b095654770707982219bd6fa9a39f24`.
   - `sh publish_bundle.sh --verify-proof proofs/YmUvAxial5Plane2ScaleLw.evp`: `rc=0`.
   - **Broken-Proof Negative Controls (`proofs/e3_5p_neg/`):** `NegSixPlaneMask.evp` (`rc=76`), `NegBadC1Positive.evp` (`rc=76`), `NegCircularLw5.evp` (`rc=74`).
3. **OM-3, OM-4, Binder, and Stage S9 `OMSC01` Capsule:**
   - `ym_uv_axial_5plane_2scale_lw.om3c` (96B, `OM3C01_VERIFY_OK`), `YmUvAxial5Plane2ScaleLw.om4c` (128B, `OM4C01_VERIFY_OK`, 3 negative controls `rc=73,74,76`).
   - `src/omsci_ym_uv_axial_5plane_2scale_lw_bind.om`: `omega-inspector CLEAN`, Mac == Spark `E3_5P_OM4_BIND_PASS`, 1-byte tamper `rc=61`.
   - `paper/ym_uv_axial_5plane_2scale_lw.omp` (672B): Mac == Spark bit-exact `0573ee9ff7112f53146e43b2758ccfd64d952d6a0da19e6c6a392b238d189f0e` (`x0=0x48b9b9cdd518f80a`, `root=0xb0f53b4fdc983d10`), `PAPER_LINT: PASS` (strict mode `0`), `OVERFULL_HBOX=0`, `publish_bundle.sh --dry-run --zenodo-only` `PASS`.

## Reproduction Commands
```sh
{ printf 'target a64macos\n'; cat experiments/ym_wave_20261217/e3_uv_5plane_2scale_lw/ym_uv_axial_5plane_2scale_lw_cert.om; } | ~/.local/bin/omc > /tmp/e3_cert && chmod +x /tmp/e3_cert && codesign -s - -f /tmp/e3_cert && /tmp/e3_cert
evidentia_kernel_v2 --verify-v2 proofs/YmUvAxial5Plane2ScaleLw.omev2 --no-axioms
sh publish_bundle.sh --verify-proof proofs/YmUvAxial5Plane2ScaleLw.evp
```
