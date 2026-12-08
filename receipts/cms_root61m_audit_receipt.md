# `omega-inspector`, Lean 4.36.0, 3-Node Capsule & Live 61.54M CERN CMS `.root` Audit Receipt — `cms_root61m` (Paper #568)

```yaml
audit_metadata:
  paper_stem: cms_root61m
  lean_file: proofs/CmsRoot61mCornell.lean
  lean_version: "4.36.0"
  theorem_count: 20
  sorry_count: 0
  native_decide_count: 0
  axioms: [propext, Classical.choice, Quot.sound]
  broken_model_controls:
    - name: neg_ctrl_32bit_tkey_truncates_2gib_root
      refuted: true
      verdict: REFUTED_AS_EXPECTED
    - name: neg_ctrl_pure_coulomb_sigma0_refuted_by_cms61m
      refuted: true
      verdict: REFUTED_AS_EXPECTED
    - name: neg_ctrl_same_sign_null_has_no_resonances
      refuted: true
      verdict: REFUTED_AS_EXPECTED
    - name: neg_ctrl_flat_continuum_refuted_by_z0_breit_wigner
      refuted: true
      verdict: REFUTED_AS_EXPECTED
    - name: neg_ctrl_qed_positive_beta_sign_refuted
      refuted: true
      verdict: REFUTED_AS_EXPECTED
    - name: neg_ctrl_exact_length_rejects_trunc_and_trailing_bytes
      refuted: true
      verdict: REFUTED_AS_EXPECTED
    - name: neg_ctrl_cross_paper_domain_tag_refused
      refuted: true
      verdict: REFUTED_AS_EXPECTED
```

## 1. Static `.om` Hazard Scans (`omega-inspector scan --strict --json`, Zero Wolfram)

- `src/omsci_cms_root61m_parser.om`: `rc=0`, `verdict=CLEAN`, `functions=82`, `max_regs=13`, `spill_regs=0`, `param_over6=0`, `unbounded_while=0`, `zeon_retry_trap=0`, `call_cycles=0` (`40 KiB` static AArch64 ELF on Spark)
- `src/omsci_cms_root61m_collider.om`: `rc=0`, `verdict=CLEAN`, `functions=49`, `max_regs=13`, `spill_regs=0`, `eager_bounds=0`, `param_over6=0`, `unbounded_while=0`, `zeon_retry_trap=0`, `call_cycles=0`
- `src/omsci_cms_root61m_publish.om`: `rc=0`, `verdict=CLEAN`, `functions=34`, `max_regs=12`, `spill_regs=0`, `eager_bounds=0`, `param_over6=0`, `unbounded_while=0`, `zeon_retry_trap=0`, `call_cycles=0` (`44 KiB` static AArch64 ELF on Spark)
- `src/omsci_cms_root61m_gb10_1pflop.om`: `rc=0`, `verdict=CLEAN`, `functions=50`, `max_regs=12`, `spill_regs=0`, `param_over6=0`, `unbounded_while=0`, `zeon_retry_trap=0`, `call_cycles=0` (`30 KiB` static AArch64 ELF on Spark)
- `src/omsci_core.om`: `rc=0`, `verdict=CLEAN`, `spill_regs=0`

## 2. 672-Byte `OMSC01` Capsule, 1,312-Byte Dynamic Bundle & 3-Node Bit-Exact Parity

- **`paper/cms_root61m.omp` (`672` bytes):**
  - `omh08_x0`: `0x3b0bd715c26e9b2b`
  - `root_digest`: `0x9a94fd30d76d87c3`
  - `S0` Paper #568 domain words: `o_lo=0x6792bdbeb6f00e3d`, `o_hi=0x64450c9dbd517c69`
  - `OMM61P01` 640-byte dynamic packet digest: `0x5e7e3c9a9c9216ce` (cross-bound into capsule stage `S7`, paired with live companion hardware receipt `receipts/cms_root61m_gb10_receipt.md`)
  - `omega-inspector verify-capsule paper/cms_root61m.omp`: `rc=0`, `verdict=PASS`
- **3-Node Bit-Identical SHA-256 (`Darwin/arm64`, Spark `Linux/aarch64`, Pi 5 `Linux/aarch64`):**
  - Apple Silicon MacBook (`a64macos`):
    - `cms_root61m.omp` (`672 B`): `c19ce6c1beae3d5131eeea225839ce1856f4543d4b18e5c73520d04fdc48781b`
    - `cms_root61m.bundle` (`1,312 B`): `1378c17680e122e98d5fc10973c9fe8e38c383a0ce76c6a0f147a7eefc924e08`
  - DGX Spark Grace (`aarch64`):
    - `cms_root61m.omp` (`672 B`): `c19ce6c1beae3d5131eeea225839ce1856f4543d4b18e5c73520d04fdc48781b`
    - `cms_root61m.bundle` (`1,312 B`): `1378c17680e122e98d5fc10973c9fe8e38c383a0ce76c6a0f147a7eefc924e08`
  - Raspberry Pi 5 `hub` (`aarch64`):
    - `cms_root61m.omp` (`672 B`): `c19ce6c1beae3d5131eeea225839ce1856f4543d4b18e5c73520d04fdc48781b`
    - `cms_root61m.bundle` (`1,312 B`): `1378c17680e122e98d5fc10973c9fe8e38c383a0ce76c6a0f147a7eefc924e08`
- **Fail-Closed Negative Controls & Dynamic Non-Hardcoding Proof (`gate_cms_root61m.sh`):**
  - `omsci_core VERI`: rejects `tamper192.omp`, `trunc671.omp`, `trail673.omp`, `trail720.omp`, and empty stdin with `rc=61`.
  - `omega-inspector verify-capsule`: accepts intact `cms_root61m.omp` (`rc=0`), rejects `tamper192.omp`, `trunc671.omp`, and `trail673.omp` with `rc=61`.
  - `omsci_cms_root61m_publish`: rejects `0 B`, `671 B`, bare `672 B`, `673 B`, `1,311 B`, `1,313 B`, capsule byte-192 tamper, packet payload byte tamper, and cross-paper `paper/inaugural.omp` (both bare and paired with a valid 640-byte packet) — ALL with `rc=61` and `0` stdout bytes.
  - Dynamic mutation proof (`--bundle-mutate`): re-sealing altered headline metrics (`61,549,999` events, `sqrt(sigma)=429 MeV`, `Z0=91,188 MeV`, `coul_rms=511 MeV`) passes verification and dynamically changes emitted LaTeX (`0` hardcoded headline numbers), while flipping 1 bit in the mutated bundle without re-sealing fails closed (`rc=61`, `0 B`).

## 3. Live 2.1 GiB CERN CMS `.root` Streaming Parse (External QCD-with-Quarks Check)

- **Public CC0 Source Dataset:** CERN Open Data Portal Record `12341` (`Run2012BC_DoubleMuParked_Muons.root`, DOI `10.7483/OPENDATA.CMS.LVG5.QT81`, URL `https://opendata.cern.ch/record/12341`, exact size `2,244,449,133` bytes, `SHA-256 f8a9d40dba9ee7131a4110f93b4e14a29f99255cbff777018848477f2f61b00b`).
- **Explicit Scope Boundary:** Real CMS dimuons probe QCD with dynamical quarks (pion ~0.14 GeV, string breaking ~1.2 fm, smooth crossover ~156 MeV), NEVER pure $SU(3)$ Yang-Mills; this is strictly an external nature check, never a pure Yang-Mills mass-gap proof.
- **Verbatim Live DGX Spark Output (`nice -n 10 /usr/bin/time -f ... omsci_cms_root61m_parser ~/cern_open_data/Run2012BC_DoubleMuParked_Muons.root`, `2026-12-08`):**

```text
=== OMEGA PURE-OM-2 61.5M CERN CMS .ROOT STREAMING PARSER & CORNELL/Z0 CALIBRATOR ===
  SCOPE: External QCD-with-Quarks Nature Benchmark (NOT a pure SU(3) Yang-Mills mass-gap proof)
[Stage 1] Live Pure-OM-2 Binary .root TFile + RFC1951 Inflate Stream
  events_parsed=61540413 os_pairs=38962019 ss_pairs=14223318 baskets_inflated=2093 tkeys_seen=3093 elapsed_ms=168584
  WINDOW_COUNTS: eta=269572 rho_omega=686838 phi=376314 jpsi=3509816 psi2s=331993 upsilon=1028452 z0=5844508 dy120=211391 dy200=35172
[Stage 2] High-Statistics Dimuon Resonance Spectrum (OS Peak vs. SS Null Control & Sideband)
  eta(548):     M=505 MeV  (os_peak=36575 ss_same_bin=8929 sideband_avg=37945)
  rho/omega:    M=795 MeV  (os_peak=47957 ss_same_bin=8266 sideband_avg=36511)
  phi(1020):    M=1034 MeV  (os_peak=50406 ss_same_bin=7204 sideband_avg=37349)
  J/psi(1S):    M=3104 MeV  (os_peak=349473 ss_same_bin=6931 sideband_avg=22731)
  psi(2S):      M=3685 MeV  (os_peak=21178 ss_same_bin=4246 sideband_avg=8664)
  Ups(1S):      M=9454 MeV  (os_peak=15250 ss_same_bin=1879 sideband_avg=3409)
  Ups(2S):      M=10025 MeV  (os_peak=8809 ss_same_bin=1993 sideband_avg=3409)
  Ups(3S):      M=10335 MeV  (os_peak=7093 ss_same_bin=2040 sideband_avg=3409)
  Z0(91.2 GeV): M=90899 MeV  (os_peak=182114 ss_same_bin=1807 sideband_avg=7595)
  CMS61M_SPLITTINGS_MeV: dM_c(2S-1S)=581 dM_b(2S-1S)=571 dM_b(3S-1S)=881
[Stage 3] Z(91.2 GeV) Electroweak Breit-Wigner Calibration vs. Flat-Continuum Control
  Z0_BW_FIT: M_Z=90800 MeV  Gamma_eff=4400 MeV  obs_FWHM=4800 MeV  bw_rms=4668  flat_null_rms=54631  bw_amp=179044
[Stage 4] First-Principles 1D Radial Schrodinger Cornell Fit V(r) = -4*alpha_s/(3*r) + sigma*r
  CORNELL_FIT: sqrt(sigma)=406 MeV  sigma=164 GeV^2 (x1000)  alpha_s=390 (x1000)  rms_resid=8 MeV
  PRED_SPLITTINGS_MeV: dM_c(2S-1S)=574 dM_b(2S-1S)=560 dM_b(3S-1S)=888
  NC_COULOMB (sigma=0 broken model): dM_c(2S-1S)=106 dM_b(2S-1S)=246 rms_resid=472 MeV (REFUTED: Coulomb scales ~m_b/m_c=3.3x, contradicting near-equal CMS splittings)
CMS_ROOT61M_PARSER: PASS zero_root_cpp=1 zero_python=1 zero_c=1
MAX_RSS_KIB=68160 WALL_S=168.65 USER_S=101.19 SYS_S=0.18
```

## 4. Lean 4.36.0 Axiom Audit (`proofs/CmsRoot61mCornell.lean`, `LEAN_RC=0`, `23/23 PASS`)

All `20` core theorems plus `3` helper lemmas (`int_sq_nonneg`, `nat_sq_strict_mono`, `nat_cube_strict_mono` — `23/23` declarations) verified cleanly on both Apple Silicon (`Lean 4.32.2`) and DGX Spark (`Lean 4.36.0`) with `0 sorry`, `0 native_decide`, `0 warnings`, strictly standard core axioms `[propext, Classical.choice, Quot.sound]`, and a live `sorry` negative control inside `gate_cms_root61m.sh`.

## 5. PDF Typography & Solo-Author Voice

- `tectonic -X compile paper/cms_root61m.tex --outdir paper`: `rc=0`, `OVERFULL_HBOX=0`, `paper/cms_root61m.pdf` (`102 KiB`).
- Solo-author voice audit across `paper/cms_root61m.{tex,zenodo.json,cff}`: `0` occurrences of `\b(we|our|us|ourselves)\b`.
