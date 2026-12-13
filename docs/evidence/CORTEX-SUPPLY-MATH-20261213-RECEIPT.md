# Cortex-Supply Math Audit & Direction Sync Receipt (2026-12-13)

**Owner:** M. Drake Stapleton
**Repository:** `omega-principia` (Spark `main`, base commit `049c1a96`)
**What this unlocks:** Formally separates paused pure-math paper pillars (`PAUSED`) from the 14 sealed mathematical capsules (`ACTIVE_DEPENDENCY`) actively supplying Cortex M1 and Programmable Intelligence, with a Pure Seeded OM-2 fail-closed auditor, 4/4 negative controls, 2-node Spark/Mac capsule parity, and verified `discovery-monitor-droid` 8-pillar compatibility.

Defaults: `sorry_count=0`, `native_decide_count=0`, `axioms=[propext, Classical.choice, Quot.sound]`, `negative_controls=[neg_ctrl_crown_s3_impossible_in_1p1d, neg_ctrl_integer_welch_achievability_false, neg_ctrl_low_lambda_allows_invalid, neg_ctrl_2group_orbit3_refuted, neg_ctrl_15p_fails_k64_uncancelled]`.

---

## 1. Audited Cortex-Supply Math Capsules (14 Sealed Papers, 434 Lean 4 Theorems)

All 14 `OMSC01` 672-byte capsules (Core 5, 5 M3-M4 Bridges including newly verified unlinked bridge `#295`, and 4 Timeless Chain papers including newly verified unlinked bridge `#61`) were verified on Spark via `~/.local/bin/omega-inspector verify-capsule` (`14/14 PASS`, `rc=0`), matched bit-for-bit against read-only MacBook capsules (`14/14` SHA-256 identical), confirmed `0 sorry` and `0 native_decide` across all 14 Lean files in `proofs/`, and verified HTTP `200` on all 14 Zenodo URLs:

| Paper | Tier | Policy | `omh08_x0` | 672-Byte `.omp` SHA-256 (Spark == Mac) | Lean Proof | Thms | Live Zenodo URL |
|---|---|---|---|---|---|---:|---|
| **#20** | `CORE_5` | `PAUSED` | `0x9f37117b2b2e58c5` | `9f9e5d1833b3d38c085b1e8e35f7e5f36c1800ac3991ad35a2fcca9bbb0f1837` | `proofs/CausalLightconeEntropy.lean` | 14 | [zenodo.24730084](https://doi.org/10.5281/zenodo.24730084) |
| **#64** | `CORE_5` | `PAUSED` | `0x2a0bf4296a7c0b11` | `a36a817af8e1550a35f49a03940cf6aa8e12f07346f9026da76a32ce1428e572` | `proofs/IntegerWelchSuperpositionLaw.lean` | 51 | [zenodo.24729385](https://doi.org/10.5281/zenodo.24729385) |
| **#80** | `CORE_5` | `PAUSED` | `0x5d69b966af2832c8` | `ab6dfe7c60c2ef78bf166d2fb95acdebfb529d7cbcfa89fa3e0f39044740d4ed` | `proofs/NeuralTimelessDecoderLaw.lean` | 24 | [zenodo.24736819](https://doi.org/10.5281/zenodo.24736819) |
| **#140** | `CORE_5` | `PAUSED` | `0x645a8343bb67ac36` | `c0b1f3e1420b8d8d6a435af22b27831f9e88b316a0289eb9b66c5d90d21b7dea` | `proofs/HolonLorentzGaugeLaw.lean` | 18 | [zenodo.24754384](https://doi.org/10.5281/zenodo.24754384) |
| **#300** | `CORE_5` | `PAUSED` | `0x79896f5291005c8d` | `1ce88e9f279dece4a87b362bd214ffbbe9f7250304adfe8d566b2569a0a84483` | `proofs/OmegaRnsFp64OnBf16Hmma.lean` | 31 | [zenodo.24807457](https://doi.org/10.5281/zenodo.24807457) |
| **#191** | `M3_M4_BRIDGE` | `PAUSED` | `0x229ad12c32e60dba` | `21ff96abcd674377188e92b9d59051336722b0a45f9e72719edb4456f0cefcd8` | `proofs/QuantumDesignsWelchGerzonW11.lean` | 22 | [zenodo.24768119](https://doi.org/10.5281/zenodo.24768119) |
| **#287** | `M3_M4_BRIDGE` | `PAUSED` | `0xbbcadfd9c29238cc` | `94cc3cbb1db4e59b95954c478476ae8cc9bb06cf1dd6f066c2c1fc39d45b5ebf` | `proofs/OmegaFiniteToIEEEBridge.lean` | 37 | [zenodo.24803608](https://doi.org/10.5281/zenodo.24803608) |
| **#293** | `M3_M4_BRIDGE` | `PAUSED` | `0xf03ee919a92568fe` | `eeb0001a284107d3dc99aa4173707b307f9afc7b8960692f00065ea22a5e7304` | `proofs/OmegaRnsHmmaBridge.lean` | 43 | [zenodo.24804634](https://doi.org/10.5281/zenodo.24804634) |
| **#295** | `M3_M4_BRIDGE` | `PAUSED` | `0x9d111b862bb2adb4` | `6936a436fb137e3973bd2e5aac691e884e3de12df038cb0e5fba0e109221e6f0` | `proofs/GB10SM121FusedFmmVerify.lean` | 28 | [zenodo.24805125](https://doi.org/10.5281/zenodo.24805125) |
| **#494** | `M3_M4_BRIDGE` | `PAUSED` | `0xc30bc17e56ba34f5` | `4d5fb723c587bacda98a428f378092ab2c445a4af8a7de1df240356d9736444a` | `proofs/OMRnsFp64LiveGB10Law.lean` | 72 | [zenodo.24950450](https://doi.org/10.5281/zenodo.24950450) |
| **#60** | `TIMELESS_CHAIN` | `PAUSED` | `0x6499616ab6a17849` | `a434e9d5edcdf914c1ba29ce60ac4d044a3d88afec9b113810714b2052cc1d93` | `proofs/TimelessUnifiedIntelligenceLaw.lean` | 24 | [zenodo.24729443](https://doi.org/10.5281/zenodo.24729443) |
| **#61** | `TIMELESS_CHAIN` | `PAUSED` | `0x5f0ffbc97b1bb12a` | `f61707f783b1c0b2d2202fbe864bd64d54356c7396356cefedf8c6fd80d054f8` | `proofs/TimelessConstraintSolverLaw.lean` | 24 | [zenodo.24729428](https://doi.org/10.5281/zenodo.24729428) |
| **#65** | `TIMELESS_CHAIN` | `PAUSED` | `0xdfae520b23c26046` | `3fb273aed949a5e8528508cca8dd2f16f61e8134de83b232465592a4daf9c3b3` | `proofs/TimelessRealDecoderLaw.lean` | 24 | [zenodo.24729407](https://doi.org/10.5281/zenodo.24729407) |
| **#145** | `TIMELESS_CHAIN` | `ACTIVE` | `0x2d160cb841cc1e4d` | `cdc7f89238d099bbada3f0e6f158ddf0ba7cca7580635777f6a8eb86a94810ab` | `proofs/PfrBcgTr35b.lean` | 22 | [zenodo.24755073](https://doi.org/10.5281/zenodo.24755073) |

---

## 2. Core 5 Lean 4 Kernel Verification (Honest 2-Node Ledger)

All 14 Lean files pass zero-`sorry` and zero-`native_decide` static hygiene inspection. Live standalone Lean kernel execution on the 5 Core files (`axioms=[propext, Classical.choice, Quot.sound]` only):

| Core File | Spark `Lean 4.36.0` (`timeout 120s`) | Mac `Lean 4.32.2` (`timeout 120s`, bit-exact file SHA-256) | Axioms Verified |
|---|---|---|---|
| `proofs/CausalLightconeEntropy.lean` (`6588d46b...`) | `rc=124` (120s kernel `decide` timeout under concurrent Spark worker load) | **PASS (`rc=0`, < 10s)** | `[propext, Classical.choice, Quot.sound]` |
| `proofs/IntegerWelchSuperpositionLaw.lean` (`5e54f6af...`) | `rc=124` (120s kernel `decide` timeout under concurrent Spark worker load) | **PASS (`rc=0`, < 10s)** | `[propext, Classical.choice, Quot.sound]` |
| `proofs/NeuralTimelessDecoderLaw.lean` | **PASS (`rc=0`)** | `NOT_RUN` (already proved on Spark) | `[propext, Quot.sound]` |
| `proofs/HolonLorentzGaugeLaw.lean` | **PASS (`rc=0`)** | `NOT_RUN` (already proved on Spark) | `[propext, Classical.choice, Quot.sound]` |
| `proofs/OmegaRnsFp64OnBf16Hmma.lean` | **PASS (`rc=0`)** | `NOT_RUN` (already proved on Spark) | `[propext, Classical.choice, Quot.sound]` |

---

## 3. Pure-OM-2 Auditor, Gate & Cross-Platform Verification

- **Source:** `src/omsci_cortex_supply_audit.om` (`sha256=367567956bfba70ce52a80cc54cc317fb511bfedd3d9a4da0774546374d25308`)
- **Inspector strict scan (`omega-inspector scan src/omsci_cortex_supply_audit.om --strict --json`):** `rc=0`, `verdict=CLEAN`, `functions=37`, `edges=50`, `max_regs=14`, `reg_over=0`, `param_over6=0`, `decl_after_fn=0`, `nested_new=0`, `long_ident=0`, `eager_bounds=0`, `unbounded_while=0`, `call_cycles=0`, `zeon_retry_trap=0`.
- **Spark AArch64 ELF compile (`/home/drakestapleton/omega-mv/seed/out/omc`):** `rc=0`, `build/omsci_cortex_supply_audit` (`sha256=eda071fe75f00407959960d04daa52e7ce13a573ba866e00d5c24881ffe95c61`).
- **Mac ARM64 Mach-O cross-compile (`target a64macos` + `~/.local/bin/omc` + `codesign -s - -f`):** `rc=0` (`/tmp` verification binary `sha256=531ad27268d5209675528a0cd1c2809f299374f3b490c4d9f2f60b0859297a5d`), positive run against Mac read-only capsules printed `CORTEX_SUPPLY_AUDIT PASS rows=14 capsules=14 core5=5/5 policy=OK` (`rc=0`).
- **Full gate (`sh gate_cortex_supply_math.sh`):** `PASS` (`GATE_CORTEX_SUPPLY_MATH PASS capsules=14 neg_controls=4/4 droid_pillars=8/8`):
  - `14/14` `omega-inspector verify-capsule` PASS + 1-bit tamper negative control `rc=61`.
  - Positive Pure-OM-2 audit `rc=0` (`rows=14 capsules=14 core5=5/5 policy=OK`).
  - **NC-1** (1-bit capsule flip at byte 664): fail-closed **`rc=61`**.
  - **NC-2** (mutated `expected_x0_hex` and mutated `expected_omp_sha256`): fail-closed **`rc=62`**.
  - **NC-3** (Combinatorics flipped `ACTIVE`, Outreach flipped `ACTIVE`, `#67-#69` flipped `ACTIVE`): fail-closed **`rc=63`**.
  - **NC-4** (missing `#300` in TSV and missing `#300` `ACTIVE_DEPENDENCY` in `DIRECTION.md`): fail-closed **`rc=64`**.
  - **`discovery-monitor-droid` 8-pillar isolated sandbox check:** `8/8` pillars parsed identically against updated `docs/DIRECTION.md` (`selfplay-ai=ACTIVE`, `yang-mills=ACTIVE`, `bare-silicon=ACTIVE`, `combinatorics=PAUSED`, `number-theory=PAUSED`, `quantum-sorting=PAUSED`, `crypto=ARCHIVE`, `foundations=ARCHIVE`).
- **License & Notice:** `LICENSE` SHA-256 `c4cdd93ac70fe25b664c71dff5380032ad3d6b0b4474c43ad4d0edf7c7881fb2` (Apache-2.0 WITH LLVM-exception) and `NOTICE` verified intact.

---

## 4. Artifact Checksums

| File | SHA-256 |
|---|---|
| `specs/cortex_supply_math.tsv` | `3b45abf573d533679e430c35cf57f1d35cc1fb2106279a88707139e89e2a1117` |
| `src/omsci_cortex_supply_audit.om` | `367567956bfba70ce52a80cc54cc317fb511bfedd3d9a4da0774546374d25308` |
| `gate_cortex_supply_math.sh` | `b964a3ed7c8a3e8a812c0afa9c6a6304fb6a1f86f4cecd683f41111fc2c9afbc` |
| `docs/DIRECTION.md` | `d1ba56e3c802b44b82382c3c7a1b6b29a22facc11572fab659cfd3f2e717d78e` |
| `docs/direction.html` | `f210a0cc6c9d8191a13a44bc834591b5b236b968c15d49d3b5cf5d30f90afaeb` |
| `LICENSE` | `c4cdd93ac70fe25b664c71dff5380032ad3d6b0b4474c43ad4d0edf7c7881fb2` |
| `NOTICE` | `a685ba065dba0329c312479f6a2e82f08718e36a2ca5a14fb603e015a22e58f0` |
