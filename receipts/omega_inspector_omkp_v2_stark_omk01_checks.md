# `omega-inspector` Check Receipt (Paper #348: `omkp_v2_stark_omk01`)

- **Witness (`src/omsci_omkp_v2_stark_omk01.om`):** `CLEAN`, `rc=0`, `functions=20`, `call_cycles=0`, `zeon_retry_trap=0`, `nested_new=0`, `unbounded_while=0`, `spill_regs=0`
- **Publisher (`src/omsci_omkp_v2_stark_omk01_publish.om`):** verified via `omega-inspector scan --strict --json` (`CLEAN`, `rc=0`)
- **Capsule (`paper/omkp_v2_stark_omk01.omp`):** `672 B`, `omh08_x0=0xa814c4b8b3517951`, `root_digest=0x59e5c52f85563a83`, 4-target bit-exact SHA-256 `b4b579680d89920b3637a56dcf7748558f4b410f2a647ed4bfa9e69fb6ca74d8`
- **Lean 4.36.0 (`proofs/OmkpV2StarkOmk01Law.lean`):** `18/18` declarations (`12` theorems + `6` broken-model negative controls) + source `OmkpV2StarkEdge.lean` (`5/5`), `0 sorry`, `0 native_decide`, standard axioms only.
