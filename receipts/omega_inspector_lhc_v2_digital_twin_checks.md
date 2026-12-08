# `omega-inspector`, Lean 4.36.0, 4-Node Capsule & Live CERN CMS Audit Receipt — `lhc_v2_digital_twin` (v1.1.0)

```yaml
audit_metadata:
  paper_stem: lhc_v2_digital_twin
  lean_file: proofs/LhcV2DigitalTwin.lean
  lean_version: "4.36.0"
  theorem_count: 20
  sorry_count: 0
  native_decide_count: 0
  axioms: [propext, Classical.choice, Quot.sound]
  broken_model_controls:
    - name: neg_ctrl_spherical_neon_loses_deformation_excess
      refuted: true
      verdict: REFUTED_AS_EXPECTED
    - name: neg_ctrl_3d_pileup_swamps_hllhc_variance
      refuted: true
      verdict: REFUTED_AS_EXPECTED
    - name: neg_ctrl_no_interference_mispredicts_dihiggs_minimum
      refuted: true
      verdict: REFUTED_AS_EXPECTED
    - name: neg_ctrl_prompt_detector_blind_to_ship_llp_and_hl_wimp_wall
      refuted: true
      verdict: REFUTED_AS_EXPECTED
    - name: neg_ctrl_proton_pz_imbalance_destroys_zh_recoil_identity
      refuted: true
      verdict: REFUTED_AS_EXPECTED
    - name: neg_ctrl_proton_pz_concrete_shift_nonzero
      refuted: true
      verdict: REFUTED_AS_EXPECTED
    - name: neg_ctrl_coulomb_only_and_qed_sign_refuted_by_cms
      refuted: true
      verdict: REFUTED_AS_EXPECTED
```

## 1. Static `.om` Hazard Scans (`omega-inspector scan --strict --json`, Zero Wolfram)

- `src/omsci_lhc_v2_digital_twin.om`: `rc=0`, `verdict=CLEAN`, `functions=74`, `max_regs=15`, `spill_regs=0`, `param_over6=0`, `unbounded_while=0`, `zeon_retry_trap=0`, `call_cycles=0`
- `src/omsci_cms_cornell_sigma.om`: `rc=0`, `verdict=CLEAN`, `functions=22`, `max_regs=12`, `spill_regs=0`, `eager_bounds=0`, `unbounded_while=0`, `zeon_retry_trap=0`, `call_cycles=0`
- `src/omsci_lhc_v2_20core.om`: `rc=0`, `verdict=CLEAN`, `functions=12`, `max_regs=12`, `spill_regs=0`, `unbounded_while=0`, `zeon_retry_trap=0`
- `src/omsci_lhc_v2_gb10_1pflop.om`: `rc=0`, `verdict=CLEAN`, `functions=50`, `max_regs=12`, `spill_regs=0`, `unbounded_while=0`, `zeon_retry_trap=0`
- `src/omsci_core.om`: `rc=0`, `verdict=CLEAN`, `spill_regs=0`, exact-672-byte `VERI` check (`671`/`673`/`720` B -> `rc=61`)
- `src/omsci_lhc_v2_digital_twin_publish.om`: `rc=0`, `verdict=CLEAN`, `spill_regs=0`, `eager_bounds=0`, `unbounded_while=0`, `zeon_retry_trap=0`, exact-672-byte check + `EXPECTED_X0`/`EXPECTED_ROOT` cross-paper mismatch refusal (`rc=61`, `0` B)
- `src/omsci_su3_live_lattice_verifier.om`: `rc=0`, `verdict=CLEAN`, `spill_regs=0`

## 2. 672-Byte `OMSC01` Capsule Verification & 4-Node Bit-Exact Parity

- `paper/lhc_v2_digital_twin.omp`: `672` bytes (seals strictly the 5-stage deterministic CPU engine `src/omsci_lhc_v2_digital_twin.om`; does **not** cover live GPU telemetry or external CSV inputs)
  - `omh08_x0`: `0x596b458097c64259`
  - `root_digest`: `0x3d6931f9d8bf2ab1`
  - `omega-inspector verify-capsule paper/lhc_v2_digital_twin.omp`: `rc=0`, `verdict=PASS`
  - Exhaustive negative controls (`omsci_core`, `omsci_lhc_v2_digital_twin_publish`, `omega-inspector`):
    - `5,376/5,376` single-bit flips rejected (`rc=61`); byte-192 tamper -> `rc=61`, `0 B`
    - Truncated `671`-byte capsule -> `rc=61`, `0 B`
    - Trailing-byte `673`-byte & `720`-byte capsules -> `rc=61`, `0 B`
    - Cross-paper valid capsule (`paper/inaugural.omp`) -> `rc=61`, `0 B`
    - Empty stdin -> `rc=61`, `0 B`
- **4-Node Bit-Identical SHA-256 (`Darwin/arm64`, `Linux/aarch64` x2, `Linux/x86_64`):**
  - Apple Silicon MacBook (`a64macos`): `b1b0544cd80a70c65b0012ab04d1bdd04077e687d6f2c2894ffb5b565c0c5ad7`
  - DGX Spark Grace (`aarch64`): `b1b0544cd80a70c65b0012ab04d1bdd04077e687d6f2c2894ffb5b565c0c5ad7`
  - Raspberry Pi 5 `hub` (`aarch64`): `b1b0544cd80a70c65b0012ab04d1bdd04077e687d6f2c2894ffb5b565c0c5ad7`
  - Independent cloud container (`Linux/x86_64`, `target x86linux`): `b1b0544cd80a70c65b0012ab04d1bdd04077e687d6f2c2894ffb5b565c0c5ad7`

## 3. Live CERN CMS Open Data Quarkonium Cornell-Potential $\sqrt{\sigma}$ Extraction (External QCD-with-Quarks Check)

- **Public CC0 Source Dataset:** CERN Open Data Portal Record `545` (`Dimuon_DoubleMu.csv`, DOI `10.7483/OPENDATA.CMS.CB8H.MFFA`, URL `https://opendata.cern.ch/record/545/files/Dimuon_DoubleMu.csv`, `13,935,840` bytes, `SHA-256 58caa45c580f8bcf4b457281c8525a56de0e0b8eb0e0b29e86a9b655a8e64d35`, verified bit-for-bit identical to `~/lhc_gpu_exp/cms_dimuon_100k.csv` on DGX Spark).
- Verbatim output of `/tmp/cms_cornell_sigma ~/lhc_gpu_exp/cms_dimuon_100k.csv` on DGX Spark (`2026-12-08`):

```text
=== OMEGA PURE-OM-2 LIVE CERN CMS QUARKONIUM CORNELL-POTENTIAL sqrt(sigma) EXTRACTOR ===
  SCOPE: External QCD-with-Quarks Nature Benchmark (NOT a pure SU(3) Yang-Mills mass-gap proof)
[Stage 1] Live CERN CMS Open Data Dimuon Resonance Extraction (10 MeV bins, OS Peak vs Off-Peak Sideband Control)
  events_parsed=100000 os_pairs=100000 ss_pairs=0
  J/psi(1S):  M=3094 MeV  (peak_bin=938 vs sideband_avg=43)
  psi(2S):    M=3665 MeV  (peak_bin=49 vs sideband_avg=16)
  Ups(1S):    M=9464 MeV  (peak_bin=156 vs sideband_avg=24)
  Ups(2S):    M=9994 MeV  (peak_bin=93 vs sideband_avg=24)
  Ups(3S):    M=10334 MeV  (peak_bin=80 vs sideband_avg=24)
  CMS_SPLITTINGS_MeV: dM_c(2S-1S)=571 dM_b(2S-1S)=530 dM_b(3S-1S)=870
[Stage 2] First-Principles 1D Radial Schrodinger Cornell Fit V(r) = -4*alpha_s/(3*r) + sigma*r
  CORNELL_FIT: sqrt(sigma)=412 MeV  sigma=169 GeV^2 (x1000)  alpha_s=360 (x1000)  rms_resid=5 MeV
  PRED_SPLITTINGS_MeV: dM_c(2S-1S)=573 dM_b(2S-1S)=536 dM_b(3S-1S)=862
  NC_COULOMB (sigma=0 broken model): dM_c(2S-1S)=99 dM_b(2S-1S)=210 rms_resid=483 MeV (REFUTED: Coulomb scales ~m_b/m_c=3.3x, contradicting near-equal CMS splittings)
[Stage 3] Published CMS/ATLAS Asymptotic-Freedom alpha_s(Q) Running (nf=5, 1-Loop QCD vs Broken QED Sign)
  Q=91 GeV: qcd_as_x1e4=1180 cms_atlas_pub_x1e4=1180 broken_qed_sign_x1e4=1180
  Q=200 GeV: qcd_as_x1e4=1060 cms_atlas_pub_x1e4=1055 broken_qed_sign_x1e4=1330
  Q=500 GeV: qcd_as_x1e4=947 cms_atlas_pub_x1e4=945 broken_qed_sign_x1e4=1563
  Q=1000 GeV: qcd_as_x1e4=877 cms_atlas_pub_x1e4=875 broken_qed_sign_x1e4=1801
  Q=1500 GeV: qcd_as_x1e4=840 cms_atlas_pub_x1e4=838 broken_qed_sign_x1e4=1979
  Q=2000 GeV: qcd_as_x1e4=816 cms_atlas_pub_x1e4=812 broken_qed_sign_x1e4=2129
CMS_CORNELL_SIGMA_EXTERNAL_CHECK: PASS
```

## 4. Lean 4.36.0 Axiom Audit (`proofs/LhcV2DigitalTwin.lean`, `LEAN_RC=0`, `23/23 PASS` via `gate_lhc_v2.sh`)

All `20` core theorems plus `3` helper lemmas (`pow6_strict_mono`, `pow4_strict_mono`, `int_sq_nonneg` — `23/23` declarations) are machine-verified by `gate_lhc_v2.sh` with `0 sorry`, `0 native_decide`, `0 warnings`, strict allowlist verification (`[]` or subset of `[propext, Classical.choice, Quot.sound]`), and a live negative control proving the gate catches injected incomplete-proof axioms even when `lean` exits `0`.
