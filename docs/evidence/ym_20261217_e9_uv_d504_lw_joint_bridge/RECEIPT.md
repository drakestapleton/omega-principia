# Experiment 9 Receipt: Joint Full-4D D_bdry=504 bfsTree15 Codimension Stratification and Symanzik Luscher-Weisz All-M UV Stability Bridge

- **Date (UTC):** `2026-12-17`
- **Campaign:** `ym_wave_20261217` (Wave 2, Milestone 9)
- **Stem:** `ym_su3_uv_d504_lw_joint_bridge`
- **Hardware Scope:** `CPU_ONLY` (bit-exact across Apple Silicon ARM64 `a64macos` and DGX Spark AArch64 `a64linux`; GPU `NOT_RUN`, `XID_DELTA=0` N/A)
- **Clay Continuum Boundary:** All-$M$ full-4D $D_{\mathrm{bdry}}=504$ UV stability closes at $\beta_k \ge 21$ (strictly global Symanzik LW) and $\beta_k \ge 19$ (small-field-bordered Symanzik LW). The remaining bridge gap $[14, 19]$ to E7 ($\beta_0=14$), physical $\beta=6.00$, and the continuum limit $a \to 0$ remain open (`clay_solved=0`, `as_to_0_open=1`).
- **Zenodo Status:** `STAGED_AWAITING_ZENODO_403_COOLDOWN` (`publish_bundle.sh --dry-run --zenodo-only` passed; `docs/library.json` untouched).

## What This Unlocks
1. **Strictly Global Symanzik LW Full-4D $D_{\mathrm{bdry}}=504$ Collapse ($\beta_k \ge 25 \to \beta_k \ge 21$):** Uniting E2's live $M=4$ ($18,432$-plaquette) `bfsTree15` codimension stratification with E3's certified $L=16$ 4D BZ Green's stiffening ($\gamma_{\mathrm{LW}} \le 0.849332296355$, $c_{\mathrm{act}}=1$) drops all-$M$ full-4D UV stability by 4 units to **$\beta_k \ge 21$** (fails sharply at `20`, `114.28x` collapse vs `2400`, saving `>= 11.86` 2-loop dyadic RG scales vs `28` / `6.77` scales vs E2), lowers Gaussian $k^2$ scaling from `26` to `24`, and lowers internal-chord closure from `12` to `11` (fails `10`).
2. **Bordered Symanzik LW Bridge ($\beta_k \ge 19$, 5 Units From E7 $\beta_0=14$):** Under E3's small-field-bordered SOS bound ($c_{\mathrm{act}}=55/48$), all-$M$ full-4D $D_{\mathrm{bdry}}=504$ stability drops by 6 units to **$\beta_k \ge 19$** (fails sharply at `18`, `126.31x` collapse vs `2400`, saving `>= 15.21` 2-loop RG scales vs `28`), Gauss $k^2$ drops to `21`, and internal-chord closure drops to **$\beta_k \ge 9$** (fails `8`).
3. **Joint Necessity Proven (`NC6`):** Disabling `bfsTree15` fails at $\beta_k = 22$ even WITH global Symanzik LW (`closes_notree=0`), proving both codimension stratification and Symanzik stiffening are jointly essential.

## Verification & Parity Receipts
1. **Zero-Float Pure-OM-2 Certifier (`experiments/ym_wave_20261217/e9_uv_d504_lw_joint_bridge/ym_su3_uv_d504_lw_joint_bridge_cert.om`):**
   - `omega-inspector scan --strict --json`: `rc=0`, `verdict="CLEAN"`, `F64_COUNT=0`.
   - MacBook ARM64 (`raw_logs/mac_arm64.txt`) == DGX Spark AArch64 (`raw_logs/spark_aarch64.txt`): bit-exact SHA-256 `5fc4912058444535cef052e2114ff6aa019ee25c6b7fde5e61c9cb519242cd91`, `8/8` NCs PASS.
2. **Evidentia v2 (`OMEV02`) Zero-Axiom Formal Proof (`proofs/YmSu3UvD504LwJointBridge.{evp,omev2,goals.txt}`):**
   - `evidentia_kernel_v2 --verify-v2 proofs/YmSu3UvD504LwJointBridge.omev2 --no-axioms`: `OMEV02_KERNEL_V2_PASS profile=1 decls=62 slab_merkle_root=57451ab73f62bd06a272bdfe4e78dd9d5ea38133f7fbf8be42bd3cc03beb5d67 axiom_mask=0 declared_axioms=NONE`.
   - Cross-host bit-exact `.omev2` SHA-256 (`Mac == Spark`): `37ddb50ad305aed45328e9c59c6c307eb55f7c9f61bea9fdec7c19b7e8b5ef7c`.
   - `sh publish_bundle.sh --verify-proof proofs/YmSu3UvD504LwJointBridge.evp`: `rc=0`; 3 broken `.evp` NCs (`rc=74,76,76`).
3. **OM-3, OM-4, Binder, and Stage S9 `OMSC01` Capsule:**
   - `ym_su3_uv_d504_lw_joint_bridge.om3c` (96B), `YmSu3UvD504LwJointBridge.om4c` (128B, 3 NCs `rc=74,73,76`), binder `E9_D504_LW_BRIDGE_OM4_BIND_PASS` (`rc=61` tamper).
   - `paper/ym_su3_uv_d504_lw_joint_bridge.omp` (672B): Mac == Spark bit-exact `2485f2463f3e7cb55b124da78e1000c3b08a740b41369c0ae620ae42a065853f` (`x0=0xce3dbca76a31451e`, `root=0xff3860dca7e8aae4`), `PAPER_LINT: PASS`, `OVERFULL_HBOX=0`, `publish_bundle.sh --dry-run --zenodo-only` `PASS`.

## Reproduction Commands
```sh
{ printf 'target a64macos\n'; cat experiments/ym_wave_20261217/e9_uv_d504_lw_joint_bridge/ym_su3_uv_d504_lw_joint_bridge_cert.om; } | ~/.local/bin/omc > /tmp/e9_cert && chmod +x /tmp/e9_cert && codesign -s - -f /tmp/e9_cert && /tmp/e9_cert
evidentia_kernel_v2 --verify-v2 proofs/YmSu3UvD504LwJointBridge.omev2 --no-axioms
sh publish_bundle.sh --verify-proof proofs/YmSu3UvD504LwJointBridge.evp
```
