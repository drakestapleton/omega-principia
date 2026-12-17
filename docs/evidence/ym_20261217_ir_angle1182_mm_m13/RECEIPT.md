# Experiment 4 Receipt: Zero-Float SU(3) Weyl-Haar Integration, Orbit-Seed Ring-Rate Audit to beta=1.1820, Quartic Vandermonde-Deltoid Identity, and Unconditional Depth-7 MM-OSRP M13 Spectral Exclusion at beta=1.45

- **Date (UTC):** `2026-12-17`
- **Campaign:** `ym_wave_20261217` (Wave 1, Milestone 4)
- **Stem:** `ym_su3_ir_angle_mm_m13`
- **Hardware Scope:** `CPU_ONLY` (bit-exact across Apple Silicon ARM64 `a64macos` and DGX Spark AArch64 `a64linux`; GPU `NOT_RUN`, `XID_DELTA=0` N/A)
- **Clay Continuum Boundary:** Fixed lattice spacing `a = 1`. Unconditional 4-link plaquette Glauber gap ($\beta \le 1.1502143$), conditional periodic Orbit-Seed ring-rate closure ($\beta \le 1.1820$, explicit local Wilson law premises), and Makeenko-Migdal OSRP contraction ($\beta \le 1.45$) are kept strictly separated; unpolished $\beta=1.46$ (`r14=1.0022`), physical $\beta = 6.00$, and the continuum limit $a \to 0$ remain open (`clay_solved=0`, `as_to_0_open=1`).
- **Zenodo Status:** `STAGED_AWAITING_ZENODO_403_COOLDOWN` (`publish_bundle.sh --dry-run --zenodo-only` passed; `docs/library.json` untouched).

## What This Unlocks
This milestone closes three infrared and Makeenko-Migdal gaps in 100% zero-float Pure Seeded Omega (`OM-2`, `F64_COUNT=0`, MacBook == Spark bit-exact):
1. **Zero-Float $256 \times 256$ $C^2$ Midpoint 2D $SU(3)$ Weyl-Chamber Vandermonde-Haar Integrator:** Certifies rigorous Haar enclosures ($Z(0) \in [5.889, 6.111]$ enclosing `6`) and single-plaquette character ratios $c_3(\beta) \in [0.0452, 0.0978]$ across $\beta \in [1.150, 1.185]$, separating single-plaquette Haar averages from 5-staple coupled local laws.
2. **Exact 128-Bit Integer Orbit-Seed Ring-Rate & `g=0` Cancellation Audit (Rows `40..56`):** Proves continuous conditional periodic extension from `SU3CoupledTable`'s `1.1680` wall (row 48 `ring=0.960878`, row 49 fails) across 7 new rows through **$\beta = 1.1820$** (row 55 `gap=0.838230 > 5/6`, `ring=0.806544`, sharp optimality `806,543` fails `NC2`, sharp algebraic obstruction at row 56 `gap=0.829480`, `6g=4,976,880 <= 5,000,000` `NC1`).
3. **Exact Quartic $SU(3)$ Vandermonde-Deltoid Identity & Unconditional Depth-7 (`97.656B`-Pair) MM-OSRP M13:** Proves $D_{SU(3)}(x,y) = 3(x^2+y^2)^2 + 6(x^2+y^2) - 8(x^3 - 3xy^2) - 1 = -J/27 \le 0$, tightening M12's quadratic $y^2 \le (1-x)/2$ ceiling by **`3.23x` at $x=0$** (`0.500 -> 0.154701`) and **`5.497x` at $x=0.20$** (`0.400 -> 0.072764`), and executes live zero-recursion $\mathbb{Z}^4$ Depth-7 walk enumeration (`312,500` walks, `97,656,250,000` pairs, `768` profiles, `d7_wh=2`, `d7_nofree=5,504`, `30^4` torus disjointness `off15=0` vs `off6=321`) to yield an **unconditional Cauchy-Schwarz Lag-14 contraction** at $\beta = 1.45$ (`r14 = 0.9822`, `E14 = 0.776806`, **`80.7x` deeper margin** than M12 `E12 = 0.997239`), unlocking the first sub-threshold Hausdorff spectral exclusion at $\beta = 1.45$: **`Phi(0.995) = 0.833277 < 1`** and **`Phi(0.99) = 0.894169 < 1`** (vs M12 `1.000000`).

## Certified M12 vs M13 Frontier Table (Zero-Float `OM-2`, Unconditional Cauchy-Schwarz)

| $\beta$ | M12 $r_{12}$ (Lag 12) | M13 $r_{14}$ (Lag 14) | M13 $E_{14}$ | M13 $\Phi(0.995)$ | M13 $\Phi(0.99)$ | Status |
|---|---:|---:|---:|---:|---:|---|
| `1.43` | `0.9783` | `0.9643` | `0.600618` | `0.644281` | `0.691363` | `CLOSED_PASS` |
| `1.44` | `0.9888` | `0.9728` | `0.679518` | `0.728916` | `0.782183` | `CLOSED_PASS` |
| `1.45` | `0.9998` | `0.9822` | `0.776806` | `0.833277` | `0.894169` | `CLOSED_PASS (80.7x margin, first Phi<1)` |
| `1.46` | `1.0234` | `1.0022` | `1.029827` | `1.000000` | `1.000000` | `HONEST_OPEN (unpolished inputs)` |
| `1.47` | `1.0374` | `1.0140` | `1.213309` | `1.000000` | `1.000000` | `NC5_OPEN_PASS` |

## Verification & Parity Receipts
1. **Zero-Float Pure-OM-2 Certifier (`experiments/ym_wave_20261217/e4_ir_angle_mm_m13/ym_su3_ir_angle_mm_m13_cert.om`):**
   - `omega-inspector scan --strict --json`: `rc=0`, `verdict="CLEAN"`.
   - MacBook ARM64 (`raw_logs/mac_arm64.txt`) == DGX Spark AArch64 (`raw_logs/spark_aarch64.txt`): bit-exact SHA-256 `bb94d5840f7d2c6981b9be415f75a8e35c8291d9c604d965102847cf92469738`, `ALL_SU3_IR_ANGLE_MM_M13_GATES_PASS=1` (3 Pillars + `NC0..NC7` PASS).
2. **Evidentia v2 (`OMEV02`) Zero-Axiom Formal Proof (`proofs/YmSu3IrAngleMmM13.{evp,omev2,goals.txt}`):**
   - `evidentia_kernel_v2 --verify-v2 proofs/YmSu3IrAngleMmM13.omev2 --no-axioms`: `OMEV02_KERNEL_V2_PASS profile=1 decls=77 slab_merkle_root=9a79b52c84e5652b5bda33425dcb3354bb002b4c744b021cd0de9f36544947be axiom_mask=0 declared_axioms=NONE`.
   - Cross-host bit-exact `.omev2` SHA-256 (`Mac == Spark`): `97f406c46fa9b38c3580334f06d568d9549d993110703fe02ac2e2552dce5bf4`.
   - `sh publish_bundle.sh --verify-proof proofs/YmSu3IrAngleMmM13.evp`: `rc=0`.
   - **Broken-Proof Negative Controls (`proofs/e4_ir_mm_neg/`):** `NegCircularE4.evp` (`rc=74`), `NegFakeDeltoidVertex.evp` (`rc=76`), `NegFakeRow56Closes.evp` (`rc=76`).
3. **OM-3, OM-4, Binder, and Stage S9 `OMSC01` Capsule:**
   - `ym_su3_ir_angle_mm_m13.om3c` (96B, `OM3C01_VERIFY_OK`), `YmSu3IrAngleMmM13.om4c` (128B, `OM4C01_VERIFY_OK`, 3 negative controls `rc=76,73,74`).
   - `src/omsci_ym_su3_ir_angle_mm_m13_bind.om`: `omega-inspector CLEAN`, Mac == Spark `E4_IR_MM_OM4_BIND_PASS`, 1-byte tamper `rc=61`.
   - `paper/ym_su3_ir_angle_mm_m13.omp` (672B): Mac == Spark bit-exact `6418db963278241900f92e4741e64fbe33c3e116c73bfc2b819d711de3009ad5` (`x0=0xfbc0b1455622bf66`, `root=0x9cb55978331d86cc`), `PAPER_LINT: PASS` (strict mode `0`), `OVERFULL_HBOX=0`, `publish_bundle.sh --dry-run --zenodo-only` `PASS`.

## Reproduction Commands
```sh
{ printf 'target a64macos\n'; cat experiments/ym_wave_20261217/e4_ir_angle_mm_m13/ym_su3_ir_angle_mm_m13_cert.om; } | ~/.local/bin/omc > /tmp/e4_cert && chmod +x /tmp/e4_cert && codesign -s - -f /tmp/e4_cert && /tmp/e4_cert
evidentia_kernel_v2 --verify-v2 proofs/YmSu3IrAngleMmM13.omev2 --no-axioms
sh publish_bundle.sh --verify-proof proofs/YmSu3IrAngleMmM13.evp
```
