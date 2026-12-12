# `omega-inspector` Check Receipt (Paper #32: `omega_shield_waf`)

- **Witness (`src/omsci_omega_shield_waf.om`):** `CLEAN`, `rc=0`, `functions=20`, `call_cycles=0`, `zeon_retry_trap=0`, `nested_new=0`, `unbounded_while=0`, `spill_regs=0`
- **Publisher (`src/omsci_omega_shield_waf_publish.om`):** verified via `omega-inspector scan --strict --json` (`CLEAN`, `rc=0`)
- **Capsule (`paper/omega_shield_waf.omp`):** `672 B`, `omh08_x0=0x016344e7bb1cb3c2`, `root_digest=0xfc7092d323652e0f`, 4-target bit-exact SHA-256 `630fc74dc58b9d7b17c8ada6e4b83a4a76329bb5491e913ef02b839b23cb2380`
- **Lean 4.36.0 (`proofs/OmegaShieldWafLaw.lean`):** `18/18` declarations (`12` theorems + `6` broken-model negative controls), `0 sorry`, `0 native_decide`, standard axioms only.
