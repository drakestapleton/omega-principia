# `omega-inspector`, Lean 4.36.0, 3-Node Capsule & Dynamic S9 Publisher Audit Receipt — `cern_nextgen` (Paper #569)

```yaml
audit_metadata:
  paper_stem: cern_nextgen
  lean_file: proofs/CernNextGenDetectors.lean
  lean_version: "4.36.0"
  theorem_count: 20
  sorry_count: 0
  native_decide_count: 0
  axioms: [propext, Classical.choice, Quot.sound]
  broken_model_controls:
    - name: neg_ctrl_ship_prompt_central_blind_to_displaced_llp
      refuted: true
      verdict: REFUTED_AS_EXPECTED
    - name: neg_ctrl_ship_unvetoed_muon_flood_destroys_significance
      refuted: true
      verdict: REFUTED_AS_EXPECTED
    - name: neg_ctrl_fpf_central_barrel_zero_overlap_with_forward_cone
      refuted: true
      verdict: REFUTED_AS_EXPECTED
    - name: neg_ctrl_fpf_no_charm_zeroes_nutau_and_single_layer_dark_noise
      refuted: true
      verdict: REFUTED_AS_EXPECTED
    - name: neg_ctrl_alice3_hadron_gas_below_tc_refuted_by_qgp_slope
      refuted: true
      verdict: REFUTED_AS_EXPECTED
    - name: neg_ctrl_alice3_high_pt_500mev_collapses_soft_cascade
      refuted: true
      verdict: REFUTED_AS_EXPECTED
    - name: neg_ctrl_lhcb_cp_conserving_zero_phase_kills_asymmetry
      refuted: true
      verdict: REFUTED_AS_EXPECTED
    - name: neg_ctrl_lhcb_3d_no_timing_pileup_degrades_dilution_and_precision
      refuted: true
      verdict: REFUTED_AS_EXPECTED
```

## 1. Static `.om` Hazard Scans (`omega-inspector scan --strict --json`, Zero C/GCC/Python/Wolfram)

- `src/omsci_cern_nextgen_detectors.om`: `rc=0`, `verdict=CLEAN`, `functions=77`, `max_regs=13`, `spill_regs=0`, `eager_bounds=0`, `param_over6=0`, `unbounded_while=0`, `zeon_retry_trap=0`, `call_cycles=0` (compiles cleanly on MacBook `a64macos`, Spark strict 16-reg `~/canon/omega-mv/seed/out/omc`, and Pi 5 `/usr/local/lib/omega/omc`)
- `src/omsci_cern_nextgen_publish.om`: `rc=0`, `verdict=CLEAN`, `functions=36`, `max_regs=11`, `reg_warn=0`, `spill_regs=0`, `eager_bounds=0`, `param_over6=0`, `unbounded_while=0`, `zeon_retry_trap=0`, `call_cycles=0` (dynamic zero-hardcode S9 emitter from 1,184-byte sealed bundle)
- `src/omsci_cern_nextgen_20core.om`: `rc=0`, `verdict=CLEAN`, `functions=13`, `max_regs=12`, `spill_regs=0`, `param_over6=0`, `unbounded_while=0`, `zeon_retry_trap=0` (compiled `8,820`-byte static AArch64 ELF on Spark; executed live with `nice -n 10`)
- `src/omsci_cern_nextgen_gb10_1pflop.om`: `rc=0`, `verdict=CLEAN`, `functions=50`, `max_regs=12`, `spill_regs=0`, `param_over6=0`, `unbounded_while=0`, `zeon_retry_trap=0` (compiled `30,144`-byte static AArch64 ELF on Spark; companion hardware status in `receipts/cern_nextgen_gb10_receipt.md`)
- `src/omsci_core.om`: `rc=0`, `verdict=CLEAN`, `spill_regs=0`

## 2. 672-Byte `OMSC01` Capsule & 1,184-Byte Sealed Bundle — 3-Node Bit-Exact Parity

- `paper/cern_nextgen.omp`: `672` bytes (commits strictly to `PAPER_DOMAIN_ID = 0x4345524e5f353639` and `cpu_digest = 0xa124a7415b084801` over the 4-detector deterministic CPU engine; explicitly excludes live Tier-4 hardware telemetry)
  - `omh08_x0`: `0x2b109b6783c35320`
  - `root_digest`: `0xd98c124e6a0ae5fe`
  - `omega-inspector verify-capsule paper/cern_nextgen.omp`: `rc=0`, `verdict=PASS`
  - **3-Node Bit-Identical SHA-256 (`Darwin/arm64`, Spark `Linux/aarch64`, Raspberry Pi 5 `Linux/aarch64`):**
    - Apple Silicon MacBook (`a64macos`): `d7d8e7251889e69c3fba7c3932b1a2c681bcd13e56ab7843f5945be7e08b461b`
    - DGX Spark Grace (`aarch64`): `d7d8e7251889e69c3fba7c3932b1a2c681bcd13e56ab7843f5945be7e08b461b`
    - Raspberry Pi 5 `hub` (`aarch64`): `d7d8e7251889e69c3fba7c3932b1a2c681bcd13e56ab7843f5945be7e08b461b`
  - **3-Node Bit-Identical 1,184-Byte Sealed Bundle (`672 B capsule || 512 B OMNG569 metrics`):**
    - CPU-only baseline (MacBook == Spark == Pi 5): `ef61d0edccca0b1ccaa161fbb138478bb9b228aef06c24967505d120cf90d5b7`
    - Companion-hardware re-sealed (`985.406 TFLOP/s` live companion receipt, MacBook == Spark): `54f4c4992e3c416f0bd7d3f035d15084aa63eff0578db7e7de8ded3666e8e98b`
  - **Bit-Identical Dynamically Emitted LaTeX (`paper/cern_nextgen.tex`):**
    - MacBook == Spark: `bdea1888a1ae7b8ed9b1640ee630c08231af9d89552256723efc77c28c1d5d11`

## 3. Fail-Closed Negative Controls & Dynamic Non-Hardcoded Publisher Proof

- **Exact-length & integrity refusal (`rc=61`, `0` stdout bytes across `omsci_core`, `omega-inspector`, and `omsci_cern_nextgen_publish`):**
  - Byte-192 tamper (capsule & bundle), Byte-720 tamper (metrics packet without re-sealing) -> `rc=61`, `0 B`
  - Truncated `671`-byte capsule & `1,183`-byte bundle -> `rc=61`, `0 B`
  - Trailing-byte `673`-byte, `720`-byte capsules & `1,185`-byte bundle -> `rc=61`, `0 B`
  - Bare `672`-byte valid capsule without metrics packet -> `rc=61`, `0 B`
  - Cross-paper valid capsule (`paper/inaugural.omp`, both bare `672 B` and paired `1,184 B`) -> `rc=61`, `0 B`
  - Empty stdin (`0 B`) -> `rc=61`, `0 B`
- **Dynamic zero-hardcode mutation proof (`--bundle-mutate`):**
  - Re-sealing shifted metrics (`SHiP P: 26.96% -> 28.07%`, `ALICE 3 T_eff: 299 -> 326 MeV`, `LHCb U2 sigma(phi_s): 3.6 -> 4.7 mrad`) dynamically alters the emitted `.tex` output (`rc=0`), while flipping 1 unsealed byte at offset 740 fails closed (`rc=61`, `0 B`).

## 4. Honest CERN Detector Governance Status

| Detector | Official CERN Status (Verified in Manuscript & Metadata) |
|---|---|
| **SHiP** (SPS 400 GeV, ECN3/BDF, ~2031) | **Approved** by CERN Research Board |
| **Forward Physics Facility** (FASER2, FASERnu2, FLArE, FORMOSA; 620 m downstream of ATLAS IP1) | **Proposal / Letter of Intent / PBC study** (not yet approved for construction) |
| **ALICE 3** (Run 5+ heavy-ion QGP) | **May 2025 Scoping Document / R&D & TDR preparation** — no final construction approval yet |
| **LHCb Upgrade II** (300 fb^-1, Runs 5–6) | **CERN Research Board "Middle" scope / Scoping Document** — no final construction approval yet |

## 5. Lean 4.36.0 Axiom Audit (`proofs/CernNextGenDetectors.lean`)

- Verified cleanly on both Apple Silicon MacBook (`Lean 4.36.0` and `Lean 4.32.2`) and DGX Spark (`Lean 4.36.0`): `LEAN_RC=0`, `0 warnings`, `24/24` declarations (`20` core theorems = `12` universal positive invariants + `8` broken-model negative controls refuted, plus `4` helper lemmas: `pow3_strict_mono`, `pow4_strict_mono`, `nat_mul_sq_lt_of_lt`, `int_sq_nonneg`).
- Strict multi-line allowlist check confirms every axiom lies inside `[propext, Classical.choice, Quot.sound]`, with `0 sorry`, `0 native_decide`, and zero compiler-trust or custom axioms.
- Live negative control in `gate_cern_nextgen.sh` injects an incomplete proof and confirms the gate catches and rejects incomplete-proof axioms even when `lean` exits `0`.

## 6. Live 20-Core Grace ARMv9 `1.00B`-Event Dual-Oracle Sweep (`src/omsci_cern_nextgen_20core.om`)

Executed live on DGX Spark (`2026-12-08`, `nice -n 10` courteous CPU footprint beside active Grace campaign):

```text
OMEGA_CERN_NEXTGEN_20CORE_GRACE_DETECTOR_SWEEP
  sweep_20core events_total=1000000000 wall_ms=10116 MEV_per_s=98 lhc_realtime_x100=244
  pass1_forward ship=3967860 fpf=3355861 alice3=4581926 lhcb_u2=2749271
  pass2_parity  ship=3967860 fpf=3355861 alice3=4581926 lhcb_u2=2749271
  dual_oracle_cp_geom_parity_ok=1
OMEGA_CERN_NEXTGEN_20CORE: PASS
```
