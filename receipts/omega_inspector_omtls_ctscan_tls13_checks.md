# `omega-inspector` Check Receipt (Paper #33: `omtls_ctscan_tls13`)

- **Witness (`src/omsci_omtls_ctscan_tls13.om`):** `CLEAN`, `rc=0`, `functions=20`, `call_cycles=0`, `zeon_retry_trap=0`, `nested_new=0`, `unbounded_while=0`, `spill_regs=0`
- **Publisher (`src/omsci_omtls_ctscan_tls13_publish.om`):** verified via `omega-inspector scan --strict --json` (`CLEAN`, `rc=0`)
- **Capsule (`paper/omtls_ctscan_tls13.omp`):** `672 B`, `omh08_x0=0x588c427a499e953a`, `root_digest=0x443ef225b6dae188`, 4-target bit-exact SHA-256 `dd66d71acf389171d8734873d0398f956dd21bc293921dc9bb9f516e7850bf38`
- **Lean 4.36.0 (`proofs/OmtlsCtscanTls13Law.lean`):** `18/18` declarations (`12` theorems + `6` broken-model negative controls) + source `Omtls.lean` (`15/15`), `0 sorry`, `0 native_decide`, standard axioms only.
