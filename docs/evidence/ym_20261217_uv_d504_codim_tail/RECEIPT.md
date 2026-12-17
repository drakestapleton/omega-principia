# Experiment 2 Receipt: Axial-Gauge Spanning-Tree Stratification of Full-4D D_bdry=504 SU(3) Balaban UV Hypergraph

- **Date (UTC):** `2026-12-17`
- **Campaign:** `ym_wave_20261217` (Wave 1, Milestone 2)
- **Stem:** `ym_su3_uv_d504_codim_tail`
- **Hardware Scope:** `CPU_ONLY` (bit-exact across Apple Silicon ARM64 `a64macos` and DGX Spark AArch64 `a64linux`; GPU `NOT_RUN`, `XID_DELTA=0` N/A)
- **Clay Continuum Boundary:** Fixed lattice spacing `a = 1` across all periodic $(2M)^4$ lattices ($M \ge 2$). Physical weak coupling $\beta = 6.00$ and the continuum limit $a \to 0$ remain open (`clay_solved=0`, `as_to_0_open=1`).
- **Zenodo Status:** `STAGED_AWAITING_ZENODO_403_COOLDOWN` (prior polite probe in M1 returned HTTP `403`; skipped redundant probe within 1h; `publish_bundle.sh --dry-run --zenodo-only` passed; `docs/library.json` untouched).

## What This Unlocks
Under zero-Jacobian 15-edge axial spanning-tree gauge fixing (`bfsTree15`, fixing 15 of 32 internal edges to $U_e = I$ per $2^4$ block), the 96 codimension-1 face boundary plaquettes touching any block stratify exactly into `40` 4-link, `22` 3-link, and `34` 2-link active plaquettes, while all `72` codimension-2 corner plaquettes carry `0` internal chords. Plugging this exact active-link partition into the 8-direction missing-neighbor Shearer recurrence lowers unconditional all-$M$ full-4D $D_{\mathrm{bdry}}=504$ UV stability from $\beta_k \ge 28$ down to **$\beta_k \ge 26$** under conservative Gaussian-variance $(k/4)^2$ scaling (`92.31x` below `2,400`) and **$\beta_k \ge 25$** under small-field norm / second-cumulant $(k/4)^4$ scaling (`96.00x` below `2,400`, saving `>= 5.105` exact 2-loop $SU(3)$ dyadic RG scales beyond `28`). Strictly scoped to the fixed-boundary-link internal-chord fluctuation step, corner couplings vanish and reduced face degree collapses from `84` to `35` (`cap = 1/140`), closing unconditionally at **$\beta_k \ge 12$** all-$M$.

## Certified Regimes (Zero-Float `OM-2`, `F64_COUNT=0`)

| Scope Regime | Certified $\beta_k$ Floor | Witness $R$ | Collapse vs `2400` | Sharp Failure Witness |
|---|---:|---:|---:|---|
| Uniform $k=4$ Chiral $(R_+, R_-, R_2)$ | `28` | `1.644 / 1.654 / 1.490` | `85.71x` | `cap=1.3060e-3 > 1.3040e-3`; fails `beta=27` (`NC1`) |
| `ALL_LINK_GAUSS_VAR_K2_CLOSURE` (`(k/4)^2`) | `26` | `1.620` | `92.31x` | `lhs=0.6307 > 0.6173`; fails `beta=25` |
| `ALL_LINK_SMALLFIELD_K4_CLOSURE` (`(k/4)^4`) | `25` | `1.600` | `96.00x` | `lhs=0.6354 > 0.6250`; fails `beta=24` (`NC2`); saves `>= 5.105` RG scales |
| `INTERNAL_CHORD_AXIAL_CLOSURE` (`(35, 0)`) | `12` | `2.000` | `200.00x` | `cap=1/140=7.1429e-3 > eps(12)=7.0661e-3`; fails `beta=11` (`NC3`) |

## Verification & Parity Receipts
1. **Zero-Float Pure-OM-2 Certifier (`experiments/ym_wave_20261217/e2_uv_d504_codim/ym_su3_uv_d504_codim_cert.om`):**
   - `omega-inspector scan --strict --json`: `rc=0`, `verdict="CLEAN"`.
   - MacBook ARM64 (`raw_logs/mac_arm64.out`) == DGX Spark AArch64 (`raw_logs/spark_aarch64.out`): bit-exact SHA-256 `e10a361891e702976067d5fa01b0b7c860dc018df2dda422d37a6169efbea5a8`, `ALL_SU3_UV_D504_CODIM_GATES_PASS=1` (3 Pillars + `NC1..NC8` PASS).
2. **Evidentia v2 (`OMEV02`) Zero-Axiom Formal Proof (`proofs/YmSu3UvD504CodimTail.{evp,omev2,goals.txt}`):**
   - `evidentia_kernel_v2 --verify-v2 proofs/YmSu3UvD504CodimTail.omev2 --no-axioms`: `OMEV02_KERNEL_V2_PASS profile=1 decls=80 slab_merkle_root=c862c505cb64744938674bf7406529d0ce764fc4ffe049bfb13be9f099c6c7f0 axiom_mask=0 declared_axioms=NONE`.
   - Cross-host bit-exact `.omev2` SHA-256 (`Mac == Spark`): `ff64ead24f1d088af6a9ee6ee6c20ab310e1d448e366e4980043208197d90b00`.
   - `sh publish_bundle.sh --verify-proof proofs/YmSu3UvD504CodimTail.evp`: `rc=0`.
   - **Broken-Proof Negative Controls (`proofs/e2_d504_neg/`):** `NegTreeChordsWrong.evp` (`rc=76`), `NegFakeIntChordDeg.evp` (`rc=76`), `NegCircularD504.evp` (`rc=74`).
3. **OM-3, OM-4, Binder, and Stage S9 `OMSC01` Capsule:**
   - `ym_su3_uv_d504_codim.om3c` (96B, `OM3C01_VERIFY_OK`), `YmSu3UvD504CodimTail.om4c` (128B, `OM4C01_VERIFY_OK`, 3 negative controls `rc=73,74,76`).
   - `src/omsci_ym_su3_uv_d504_codim_tail_bind.om`: `omega-inspector CLEAN`, Mac == Spark `E2_D504_OM4_BIND_PASS`, 1-byte tamper `rc=61`.
   - `paper/ym_su3_uv_d504_codim_tail.omp` (672B): Mac == Spark bit-exact `62416df581d72be29683ef5a41e57214c838bacf3c5a7f35c9ad9888aa1a5819` (`x0=0x7272ded0416a7a4a`, `root=0x01b9f325dea462c8`), `PAPER_LINT: PASS` (strict mode `0`), `OVERFULL_HBOX=0`, `publish_bundle.sh --dry-run --zenodo-only` `PASS`.

## Reproduction Commands
```sh
{ printf 'target a64macos\n'; cat experiments/ym_wave_20261217/e2_uv_d504_codim/ym_su3_uv_d504_codim_cert.om; } | ~/.local/bin/omc > /tmp/e2_cert && chmod +x /tmp/e2_cert && codesign -s - -f /tmp/e2_cert && /tmp/e2_cert
evidentia_kernel_v2 --verify-v2 proofs/YmSu3UvD504CodimTail.omev2 --no-axioms
sh publish_bundle.sh --verify-proof proofs/YmSu3UvD504CodimTail.evp
```
