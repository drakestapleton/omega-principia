# OMSC01, OM-3, OM-4, and Evidentia v2 Verification Receipt: Paper 627 (proof_carrying_physics_tile_compiler)

- **Claim ID:** DISC-20261216-002 (Paper 627, Bare-Silicon Systems and Formal Verification)
- **Author:** M. Drake Stapleton (ORCID 0009-0002-6890-7111)
- **Capsule SHA-256 (`paper/proof_carrying_physics_tile_compiler.omp`):** `dfdbda75836293890035065bd786af7d387aead062097aa73a7569e9cd0d42fb`
- **PDF SHA-256 (`paper/proof_carrying_physics_tile_compiler.pdf`):** `c5736298ae5039c6626cb046a96c48d0c0daf30ef2e4db7ef8cdb4d50df0a9df`
- **Evidentia v2 Slab SHA-256 (`proofs/ProofCarryingPhysicsTileCompiler.omev2`):** `b80c946fe1939d4c5bf85997e05d83a3c692244f5354729a00a320c2abe5fed1` (identical on Spark Linux `a64linux` and MacBook `a64macos`)
- **OM-4 Capsule SHA-256 (`proofs/ProofCarryingPhysicsTileCompiler.om4c`):** `7849f399e6b195c4fe1d739a6fd2ed5d941e574ede546a01eb1905c9ceb1c4ab` (128 bytes)
- **OM-4 Contract SHA-256 (`proofs/ProofCarryingPhysicsTileCompiler.om4cap`):** `ac5a90e6c075e780b213b22aa1eb0a49cc9cd64e1b8fec4113251cbf3a5d84da` (1,698 bytes)
- **Evidentia Goals SHA-256 (`proofs/ProofCarryingPhysicsTileCompiler.goals.txt`):** `2d720527ce6b6042d36b3731d673b566b29aa896657fa366fc862f0c2483df4e` (53 goals)
- **Publication Gate Status:** Pre-Zenodo build, Evidentia v2 CIC proofs, OM-3/OM-4 contracts, fail-closed binder, and 3-arch `OMSC01` replay complete; live Zenodo deposit `BLOCKED` at IP WAF `HTTP 403` (`ref=377947`).
- **Hardware Scope:** `HOST_VERIFIED` (DGX Spark Cortex-X925/Grace `a64linux`, Apple Silicon `a64macos`); `EXERCISED_EMULATED` (`qemu-x86_64` `x86linux`); Raspberry Pi 5 `NOT_RUN` (`No route to host`); Physical Intel/AMD GPUs `NOT_RUN`; Physical NVIDIA GB10 `BLOCKED_HARDWARE` (`XID_DELTA=0`).

## 1. Static Safety Scan (`omega-inspector scan --strict --json`)

### Witness (`src/omsci_proof_carrying_physics_tile_compiler.om`)
```json
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":27,"edges":59,"max_regs":13,"reg_warn":1,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":2,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
```

### Stage S9 Publisher (`src/omsci_proof_carrying_physics_tile_compiler_publish.om`)
```json
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":22,"edges":43,"max_regs":11,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":0,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
```

### OM-4 Fail-Closed Binder (`src/omsci_proof_carrying_physics_tile_compiler_bind.om`)
```json
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":17,"edges":23,"max_regs":12,"reg_warn":1,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":6,"unbounded_while":0,"witt_xor_guard":2,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
```

## 2. Evidentia v2 Formal Proofs (Zero External Verifier, `--no-axioms`)

- **Command:** `evidentia_kernel_v2 --verify-v2 proofs/ProofCarryingPhysicsTileCompiler.omev2 --no-axioms`
- **Result:** `OMEV02_KERNEL_V2_PASS profile=1 decls=84 slab_merkle_root=66b09d299bd532e3edd31843e817865d40d4ab39ff9953b053236ec3f6bea481 payload_sha256=4a50616da27eca39fc253e2435563c1f6f4027f6c96bd893e9752180acdfa109 kernel_sha256=a660e71cdff2f96a90afdcac826ab643e9eb45d270e970b9facb5808020f60dc io_mode=mapnew axiom_mask=0 declared_axioms=NONE`
- **Broken-Proof Negative Controls (6/6 Rejected by Kernel):**
  - `proofs/p627_neg/NegFakeZeroSpill.evp`: exit code `76` (`130 + 0 = 124` fake zero-spill claim refused)
  - `proofs/p627_neg/NegBadShannon.evp`: exit code `76` (`94*T + 7*T = 100*T` wrong entropy gap refused)
  - `proofs/p627_neg/NegCorruptE2M1Parity.evp`: exit code `76` (1-nibble NEON LUT corruption refused)
  - `proofs/p627_neg/NegWeakenedOm3Observer.evp`: exit code `76` (non-NET OM-3 observer bit leak refused)
  - `proofs/p627_neg/NegCircularCert.evp`: exit code `75` (circular self-reference replacement refused)
  - `proofs/p627_neg/NegBadCausal.evp`: exit code `76` (causality arithmetic-floor bypass refused)

## 3. OM-3 & OM-4 Contracts and Negative Controls

- **OM-4 Validator (`seed/ng/om4/cap_check.om`):** `OM4_CAP_VALID objs=10/10 fields=14/14 obs=255 evidence_tier=2 claim_tier=2`
  - Epistemic promotion (`evidence_tier=1`, `claim_tier=2`): exit code `73`
  - Domain overflow (`claimed_domain_hi=4097 > 4096`): exit code `74`
  - Self-certification (`self_cert=1`): exit code `76`
- **OM-4 Capsule (`seed/ng/om4/cap_exec.om`):** `OM4C01_VERIFY_OK bytes=128 obs=255 evidence=2 claim=2` (1-bit tamper exit code `61`)
- **OM-4 Pure-OM-2 Binder (`src/omsci_proof_carrying_physics_tile_compiler_bind.om`):** `P627_OM4_BIND_PASS theorems=53 axioms=0 om4c=128B obs=255 tiers=2/2` on both Spark `a64linux` and MacBook `a64macos` (claim tamper `rc=61`, OMEV02 tamper `rc=61`, trailing byte `rc=60`, short read `rc=60`)
- **OM-3 Compiler & Witness (`seed/ng/om3/om3c.om`):** `OM3C_SELFTEST_PASS checks=6/6 unit_cert=OK elim_parity=256/256 om3c01=OK tamper_rc=61 obs_rc=76 dom_rc=75`

## 4. OMSC01 Capsule Integrity & 1-Bit Tamper Controls

### Valid 672 B Capsule
```json
{"tool":"omega-inspector","command":"verify-capsule","rc":0,"verdict":"PASS","omh08_x0":"0x57f3acdda41edde9","root_digest":"0x9b6a7c18157cb456"}
```

### 1-Bit Tamper Negative Control (exit code: `61`)
```json
{"tool":"omega-inspector","command":"verify-capsule","rc":61,"verdict":"FAIL","omh08_x0":"0x57f3acdda41edde9","root_digest":"0x9b6a7c18157cb456"}
```
