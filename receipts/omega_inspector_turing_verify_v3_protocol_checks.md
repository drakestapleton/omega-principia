# `omega-inspector` Check Receipt (Paper #350: `turing_verify_v3_protocol`)

- **Witness (`src/omsci_turing_verify_v3_protocol.om`):** `CLEAN`, `rc=0`, `functions=20`, `call_cycles=0`, `zeon_retry_trap=0`, `nested_new=0`, `unbounded_while=0`, `spill_regs=0`
- **Publisher (`src/omsci_turing_verify_v3_protocol_publish.om`):** verified via `omega-inspector scan --strict --json` (`CLEAN`, `rc=0`)
- **Capsule (`paper/turing_verify_v3_protocol.omp`):** `672 B`, `omh08_x0=0x8bd5540f5885ae9f`, `root_digest=0x90d7224c56632af9`, 4-target bit-exact SHA-256 `130650a4d72e7ac5d7d3834d02b4f981328cd7e56b64455d712738d5ae3a2531`
- **Lean 4.36.0 (`proofs/TuringVerifyV3ProtocolLaw.lean`):** `18/18` declarations (`12` theorems + `6` broken-model negative controls), `0 sorry`, `0 native_decide`, standard axioms only.
