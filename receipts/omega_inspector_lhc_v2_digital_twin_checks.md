# `omega-inspector`, Lean 4.36.0, 4-Node Capsule, Dynamic `OMEV01` Seal & Live CERN CMS Audit Receipt — `lhc_v2_digital_twin` (v1.2.0)

```yaml
audit_metadata:
  paper_stem: lhc_v2_digital_twin
  lean_file: proofs/LhcV2DigitalTwin.lean
  lean_version: "4.36.0"
  theorem_count: 24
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
    - name: neg_ctrl_broken_digest_and_hardcoded_publisher_refuted
      refuted: true
      verdict: REFUTED_AS_EXPECTED
```

## 1. Static `.om` Hazard Scans (`omega-inspector scan --strict --json`, Zero Wolfram)

- `src/omsci_lhc_v2_digital_twin.om`: `rc=0`, `verdict=CLEAN`, `functions=74`, `max_regs=15`, `spill_regs=0`, `param_over6=0`, `unbounded_while=0`, `zeon_retry_trap=0`, `call_cycles=0`
- `src/omsci_lhc_v2_evidence_seal.om`: `rc=0`, `verdict=CLEAN`, `functions=42`, `max_regs=11`, `spill_regs=0`, `eager_bounds=0`, `param_over6=0`, `unbounded_while=0`, `zeon_retry_trap=0`, `call_cycles=0`
- `src/omsci_lhc_v2_digital_twin_publish.om` (v1.2.0 dynamic zero-hardcoding publisher): `rc=0`, `verdict=CLEAN`, `functions=39`, `max_regs=11`, `spill_regs=0`, `eager_bounds=0`, `param_over6=0`, `unbounded_while=0`, `zeon_retry_trap=0`, `call_cycles=0`, exact-1,312-byte `[OMSC01+OMEV01]` bundle check + exact-672-byte `--verify-capsule` check + `EXPECTED_X0`/`EXPECTED_ROOT` cross-paper refusal (`rc=61`, `0` stdout bytes)
- `src/omsci_cms_cornell_sigma.om`: `rc=0`, `verdict=CLEAN`, `functions=22`, `max_regs=12`, `spill_regs=0`, `eager_bounds=0`, `unbounded_while=0`, `zeon_retry_trap=0`, `call_cycles=0`
- `src/omsci_lhc_v2_20core.om`: `rc=0`, `verdict=CLEAN`, `functions=12`, `max_regs=12`, `spill_regs=0`, `unbounded_while=0`, `zeon_retry_trap=0`
- `src/omsci_lhc_v2_gb10_1pflop.om`: `rc=0`, `verdict=CLEAN`, `functions=50`, `max_regs=12`, `spill_regs=0`, `unbounded_while=0`, `zeon_retry_trap=0`
- `src/omsci_core.om`: `rc=0`, `verdict=CLEAN`, `spill_regs=0`, exact-672-byte `VERI` check (`671`/`673`/`720` bytes -> `rc=61`)
- `src/omsci_su3_live_lattice_verifier.om`: `rc=0`, `verdict=CLEAN`, `spill_regs=0`

## 2. 672-Byte `OMSC01` Capsule + 640-Byte `OMEV01` Multi-Evidence Bundle & 4-Node Bit-Exact Parity

- **Preserved Immutable 672-byte `OMSC01` Capsule (`paper/lhc_v2_digital_twin.omp`):** seals strictly the 5-stage deterministic CPU engine `src/omsci_lhc_v2_digital_twin.om` (does **not** attest to live GPU telemetry or external CSV inputs).
  - `omh08_x0`: `0x596b458097c64259`
  - `root_digest`: `0x3d6931f9d8bf2ab1`
  - `omega-inspector verify-capsule paper/lhc_v2_digital_twin.omp`: `rc=0`, `verdict=PASS`
  - **4-Node Bit-Identical SHA-256 (`Darwin/arm64`, `Linux/aarch64` x2, `Linux/x86_64`):**
    - Apple Silicon MacBook (`a64macos`): `b1b0544cd80a70c65b0012ab04d1bdd04077e687d6f2c2894ffb5b565c0c5ad7`
    - DGX Spark Grace (`aarch64`): `b1b0544cd80a70c65b0012ab04d1bdd04077e687d6f2c2894ffb5b565c0c5ad7`
    - Raspberry Pi 5 `hub` (`aarch64`): `b1b0544cd80a70c65b0012ab04d1bdd04077e687d6f2c2894ffb5b565c0c5ad7`
    - Independent cloud container (`Linux/x86_64`, `target x86linux`): `b1b0544cd80a70c65b0012ab04d1bdd04077e687d6f2c2894ffb5b565c0c5ad7`
- **Dynamic 640-byte `OMEV01` Multi-Evidence Packet (`src/omsci_lhc_v2_evidence_seal.om`, exact `1,312`-byte sealed bundle `[OMSC01+OMEV01]`):**
  - Binds four explicitly separated verification tiers with zero hardcoded headline numbers in `src/omsci_lhc_v2_digital_twin_publish.om`:
    - Tier 1 (`Lean 4` axiom-audit log digest): `0x7cb1905329cdc7f1` (`24` core theorems + `3` helper lemmas = `27/27`, `8` broken-model controls)
    - Tier 2 (`CPU Digital Twin` stdout digest): `0xb6e81bc4a3050daf`
    - Tier 3 (`CERN CMS Open Data` canonical 22-line output block digest, bit-identical across live Spark CSV replay and verbatim receipt): `0xb5997f278744f8d0`
    - Tier 4 (`Archived Physical DGX Spark Hardware Receipt` digest, explicitly tagged `NOT_CPU_REPLAYED` via `ev_flags` bit 3): `0x818d9e8ff59fc3dd`
  - Goldilocks `ev_omh08_x0`: `0xe2eb8c3f7f169b87` | `mix64` `ev_chain_mac`: `0xfb1ec958b46f3cac`
  - Sealed `1,312`-byte bundle SHA-256 (bit-identical MacBook & Spark): `c1df4a474bfc0e4eb88a4e8197a614dce816cf4806645431d6f29fab63d3e0ae`
  - **Dynamic Non-Hardcoding Mutation Proof (`--demo-mutate`):** re-sealed `1,312`-byte mutated bundle (`ev_x0=0x6d3b5e55f5778d98`, `ev_mac=0xad8dcf2c67d04c96`) dynamically renders `\sqrt{\sigma}=419` MeV (replacing `412`), throughput `991.234` / title `991.2` / `0.991` (replacing `987.540`/`987.5`/`0.988`), `0.0781` / `+22.2%` flow (replacing `0.0752`/`+17.7%`), and `51.23%` di-Higgs (replacing `53.87%`).
  - **Exhaustive Fail-Closed Negative Controls (`rc=61`/`rc=64`, `0` stdout bytes):**
    - Capsule controls (`omsci_core`, `publish --verify-capsule`, `omega-inspector`): `5,376/5,376` single-bit flips, byte-192 tamper, `671`-byte truncation, `673`-byte & `720`-byte trailing bytes, cross-paper `paper/inaugural.omp`, empty stdin -> ALL `rc=61`, `0` stdout bytes.
    - Bundle controls (`publish --tex`): byte-192 capsule tamper, byte-712 `OMEV01` tier-1 digest tamper, byte-1120 `OMEV01` metric tamper, byte-1304 `OMEV01` MAC tamper, `1,311`-byte truncation, `1,313`-byte trailing byte, bare `672`-byte capsule without `OMEV01`, cross-paper `inaugural.omp + OMEV01`, unsealed mutated-bundle flip -> ALL `rc=61`, `0` stdout bytes.
    - Sealer receipt-tamper controls (`omsci_lhc_v2_evidence_seal`): injected non-zero hardware fault count -> `rc=61`, injected non-zero kernel-module count -> `rc=61`, injected incomplete-proof axiom -> `rc=64`, injected non-core custom axiom -> `rc=64`, broken CMS `rms_resid=99` -> `rc=61` (all `0` stdout bytes).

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

## 4. Lean 4.36.0 Axiom Audit (`proofs/LhcV2DigitalTwin.lean`, `LEAN_RC=0`, `27/27 PASS` via `gate_lhc_v2.sh`)

All `24` core theorems (including `omev01_bundle_exact_length_and_word_count`, universal `omev01_goldilocks_horner_sensitivity`, universal `omev01_dynamic_decimal_roundtrip`, and 8th broken-model negative control `neg_ctrl_broken_digest_and_hardcoded_publisher_refuted`) plus `3` helper lemmas (`pow6_strict_mono`, `pow4_strict_mono`, `int_sq_nonneg` — `27/27` declarations) are machine-verified by `gate_lhc_v2.sh` with `0` incomplete proofs, `0 native_decide`, `0 warnings`, multi-line strict allowlist verification (`[]` or subset of `[propext, Classical.choice, Quot.sound]`), a live incomplete-proof axiom negative control, and a live false-claim mutation control.
