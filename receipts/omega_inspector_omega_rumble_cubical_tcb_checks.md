# Verification Receipt: `omega_rumble_cubical_tcb` (M4B)

- **Date (UTC):** 2026-12-20
- **Branch / Worktree:** `m4-rumble` (off `spark/main` `e0d65ac7c71c2e2d43ab0e20d76bf3e67e9bab3d`, isolated worktree `/Users/drakestapleton/workspace/omega-principia-m4-rumble`)
- **Paper Title:** *Rumble (OMRB01): A Zero-Cache Cartesian Cubical Proof Checker with Native Evidentia v2 Invariants*
- **Source Repository Anchor:** `omega-evidentia` commit `69181258a07e7c653faab8c334f6f02946bd114d` (`INTERPLANE_HTTP=200`, `https://interplane.io/drakestapleton/omega-evidentia`)
- **Publish Mode:** `PUBLISHED` (`10.5281/zenodo.25449860`, concept `10.5281/zenodo.25449859`, URL `https://zenodo.org/records/25449860`, `HTTP 200`)

## 1. Static Inspector (`omega-inspector scan --strict --json`)

| Source File | Verdict | `rc` | Functions | Edges | `max_regs` | `call_cycles` | `spill_regs` |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| `src/omsci_omega_rumble_cubical_tcb.om` | `CLEAN` | `0` | `27` | `59` | `13` | `0` | `0` |
| `src/omsci_omega_rumble_cubical_tcb_bind.om` | `CLEAN` | `0` | `17` | `23` | `12` | `0` | `0` |
| `src/omsci_omega_rumble_cubical_tcb_publish.om` | `CLEAN` | `0` | `22` | `43` | `11` | `0` | `0` |

## 2. Evidentia v2 Native Proofs (`OMEV02`, Zero Axioms, Mac == Spark Bit-Exact)

- **M8 Invariants (`omega-evidentia:specs/native/rumble_invariants.evp`, 19 decls):**
  - `.omev2` SHA-256 (MacBook == Spark): `f2aed3e08c8476285388d49ed785028aca05142b92df3856b29e6e15edadd46e`
  - `slab_merkle_root=79da8bd2a994f502bcbc75844d9d74e2a4ccf75bcd3d0183a8c56f8813e23120`
  - `payload_sha256=15d8002f400afd2c7be1a78d30a621b87e7e7423e47ac09f48869d886fe1f20b`
  - `axiom_mask=0 declared_axioms=NONE`
- **Publication Gate (`proofs/OmegaRumbleCubicalTcb.evp`, 51 decls):**
  - Source: `9,862 B`, SHA-256 `4372ac38b52a083b67b1c9b39e69f4c3d1908b51309bbc3b78d71de121c47b9d`
  - Proof slab: `41,184 B`, SHA-256 `926b496255ddf9e62eb6e9dd48cfa01e15c6186936beb646266d85aa7b2c5eff` (MacBook == Spark bit-exact)
  - Goals table: `2,273 B`, SHA-256 `82abbc10661c6d1af980310db825159083aafe2a607f763a4f457d3660e5cb9b` (MacBook == Spark bit-exact)
  - Replay: `OMEV02_KERNEL_V2_PASS profile=1 decls=51 slab_merkle_root=d4e65002fcec6724d7d29c4e8a011049ed1c0b5cf0d60dc1988eee99b72dcfb0 payload_sha256=bc3f18d0055387d8409a050908f1bdde994e9fe6d369ac581bcb305b7b1eb719 axiom_mask=0 declared_axioms=NONE` (Spark `kernel_sha256=a660e71cdff2f96a90afdcac826ab643e9eb45d270e970b9facb5808020f60dc`)
  - Negative controls (identical MacBook and Spark): `NegAllowTrustPart` (`rc=76`), `NegBadS1Loop` (`rc=76`), `NegCircular` (`rc=74` at author), 1-byte `.omev2` tamper (`rc=74`)

## 3. OM-4, OM-3, Binder & 3-Platform `OMSC01` Capsule

- `proofs/OmegaRumbleCubicalTcb.om4cap` (`2,161 B`, `055694fe05afd1d144293bb4a5cff436b3d56e80ee6c54009aefb004d7b34c2a`): `OM4_CAP_VALID objs=10/10 fields=14/14 obs=255 evidence_tier=2 claim_tier=2`
- `proofs/OmegaRumbleCubicalTcb.om4c` (`128 B`, `4abb15408faca54271c1bc50b779551da5a8e3b5bf1a74c4ad784899acf41157`, `fnv64=0xc982fdc884d1883e`, `OM4C01_VERIFY_OK`)
- OM-3: `OM3C_SELFTEST_PASS checks=6/6 unit_cert=OK elim_parity=256/256 om3c01=OK tamper_rc=61 obs_rc=76 dom_rc=75`
- Binder: `RUMBLE_OM4_BIND_PASS decls=51 axioms=0 om4c=128B obs=255 tiers=2/2` (MacBook and Spark; `MUTANT_B` tamper `rc=61`)
- `OMSC01` 672-byte capsule (`paper/omega_rumble_cubical_tcb.omp`): `062eca1ac991f42d728a83ada6ee3de2850ec03fdf4c108a5fb6b99e59e7ceef` (`omh08_x0=0x503f6abd6fa90237`, `root_digest=0x8f45ac128670bb06`), bit-exact across `a64macos`, Spark `a64linux`, and Spark `qemu-x86_64` (`7/7 gates, 6/6 negative controls`)
- `omega-inspector verify-capsule`: `PASS`

## 4. Stage S9 PDF, Lint & Rule 24 Mutants

- `omsci_paper_lint` (stdin mode `0`): `PAPER_LINT: PASS`
- `tectonic`: `OVERFULL_HBOX=0` (`69.09 KiB`); Spark `discovery-fulfill --check-layout`: `PRINCIPIA_LAYOUT_PASS`; all 3 rendered pages visually inspected (zero overlap/clipping)
- Rule 24 mutants (4/4 caught): `MUTANT_A` (1-bit `.omp` byte 100 -> S9 `rc=62`, `0` B), `MUTANT_B` (1-byte `.om4c` tamper -> binder `rc=61`), `MUTANT_C` (em-dash -> `paper_lint` `rc=78`), `MUTANT_D` (`NegAllowTrustPart.evp` -> `evidentia_kernel_v2` `rc=76`)
- Live Zenodo release (`publish_bundle.sh --zenodo-only`): `ZENODO PUBLISHED: 10.5281/zenodo.25449860` (`concept=25449859`, `https://zenodo.org/records/25449860`, `HTTP 200`)
- Post-release download replay: `10` files downloaded from `https://zenodo.org/api/records/25449860` (`HTTP 200`); `pdf`/`tex`/`omp`/`evp`/`omev2` `BIT_EXACT`; `SHA256SUMS.txt` `9/9 OK`; downloaded `.omev2` replayed `OMEV02_KERNEL_V2_PASS profile=1 decls=51 slab_merkle_root=d4e65002fcec6724d7d29c4e8a011049ed1c0b5cf0d60dc1988eee99b72dcfb0 payload_sha256=bc3f18d0055387d8409a050908f1bdde994e9fe6d369ac581bcb305b7b1eb719 axiom_mask=0 declared_axioms=NONE`; downloaded `.omp` verified `{"tool":"omega-inspector","command":"verify-capsule","rc":0,"verdict":"PASS","omh08_x0":"0x503f6abd6fa90237","root_digest":"0x8f45ac128670bb06"}`

## 5. Honest Scope & Limitations

- Host verification scope: `HOST_VERIFIED` on MacBook ARM64 and DGX Spark Linux AArch64 (2x deterministic `rumble_kernel` builds: unsigned macOS `f21dea9178dc89c160c867245a3e94cc0d05f0c463e976c72a2c73642c1dd8ea`, signed `-i rumble_kernel` macOS `decc4e65537528ebe6dc48db8ce446aac937291988aa38360cfc3fe9f456c09f`, Linux AArch64 `42ab917bb31e929e11d6d75f2b3391593c9099a15f1257d5fb24e05d947733e5`). No GPU execution is claimed.
- Prior art explicitly cited: Angiuli et al. (ABCFLHL), redtt, cooltt, Cubical Agda, AnTT/Rattle.
- Limits disclosed: M8 bounded semantic subset (0-ary constructors and `S^1.loop` HIT endpoints; `WT_CON` argument children skipped during constant keying); residual TCB (`omc` + 408 B `seed0.hex`, hardware/OS, human spec review); pre-existing baseline notes (`tests/gate_rumble.om` `rc=5`, `src/evidentia_kernel_v2.om` `error 12` on MacBook `omc`).
