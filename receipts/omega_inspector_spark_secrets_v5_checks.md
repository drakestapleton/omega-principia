# OMSC01, OM-4, and Evidentia v2 Verification Receipt: The Spark Secrets v5.0.0 (`spark_secrets_v5`)

- **Record Target:** Zenodo Concept DOI `10.5281/zenodo.24032442` (parent Version 4 record `24474160`), Version `5.0.0` (LIVE PUBLISHED: `https://zenodo.org/records/25449389`, DOI `https://doi.org/10.5281/zenodo.25449389`)
- **Author:** M. Drake Stapleton (ORCID 0009-0002-6890-7111)
- **Worktree / Base Commit:** `/Users/drakestapleton/workspace/omega-principia-spark-secrets-v5` (branch `paper/spark-secrets-v5` off `spark/main` `968d11af`)
- **Primary Cited Source Commit:** `omega-mv` `80b2ef78a4961c125b8dca5b50860e9571fdde43`
- **Publication Gate Status:** LIVE PUBLISHED on Zenodo at `https://zenodo.org/records/25449389` (DOI `10.5281/zenodo.25449389`, Concept DOI `10.5281/zenodo.24032442` resolves to `25449389`, version `5.0.0`). All 16 released files downloaded from Zenodo, `15/15` `SHA256SUMS.txt` entries verified `OK`, and downloaded `SparkSecretsV5.omev2` + `spark_secrets_v5.omp` independently replayed cleanly (`OMEV02_KERNEL_V2_PASS`, `omega-inspector verify-capsule PASS`).
- **Hardware Scope:** `HOST_VERIFIED` (Apple Silicon `a64macos`, DGX Spark Grace `a64linux`); `EXERCISED_EMULATED` (`qemu-x86_64` `x86linux`); Raspberry Pi 5 `hub` `NOT_RUN` (SSH timeout to `192.168.1.192:22`); zero GPU runs were executed during this bundle build. Physical GPU measurements cited in the manuscript derive from previously landed hardware receipts (Papers 581, 586, 590, 591, `omega-mv` `305c74f94`, and Spark `L1354` to `L1365`). Bare-metal `SPARK.EFI` live GPU boot and physical B300 silicon remain `NOT_RUN`.

## 1. Artifact Manifest (SHA-256)

| File | SHA-256 |
|---|---|
| `paper/spark_secrets_v5.pdf` | `4ce9cdb443a71c42779ac0658e2b24b584f869520203128990b4b68de3f8dfb6` |
| `paper/spark_secrets_v5.tex` | `4dad34cbbc05a4024b977e1a3e7d798d7774b6dab9e4143a87894e1551754c20` |
| `paper/spark_secrets_v5.omp` | `1772412423bcd25f9c39fcb4f66c3acc21453674acd2920b263f287f4301cce2` |
| `paper/spark_secrets_v5.zenodo.json` | `6c0debb50973e0edeb431c01893d451bc32b320f7859d7460b9c8c77b8ab26c7` |
| `paper/spark_secrets_v5.cff` | `60b3aa37671e94d9cc0ec6deba52e16d4b2fac73a4f06b4d1192451eb0afb7f2` |
| `paper/spark_secrets_v5.publication.json` | `b2af280bcf7c5d4173d494e0faab119fbec86c4bbc1a09af9d8adc9a4d81f8e3` |
| `proofs/SparkSecretsV5.evp` | `ef30644c7925ee7edb4f39d778746a6521b1b1ff540e127b096a0e03e9e6b406` |
| `proofs/SparkSecretsV5.omev2` | `ee6a2e371d8f734ae86cf081b59f3b0f2ec5f8946f302faf6b1c21668cc1c22b` |
| `proofs/SparkSecretsV5.goals.txt` | `ac07bf38ef7b94a0c348c6b3f699bf7fdec7001d0d9e5c9423f53e3efaa5ee35` |
| `proofs/SparkSecretsV5.om4cap` | `0497f10bbe80bb412f5710624fa8e1087796b24153a84b9d9fa94097fe17355b` |
| `proofs/SparkSecretsV5.om4c` | `8102ed0c4f7913ff7c2a77da6ea11429d53f6d4146b18a517ad8079cb6eecf8d` |
| `proofs/SparkSecretsV5_neg_bad_count.evp` | `23bac5cce30c9d4af937f569678aabccef834e7674818214ae74c79188d5d8af` |
| `proofs/SparkSecretsV5_neg_circular.evp` | `5b1a862e18b583b6f912853d6b09d685bf571ed63d190f4e0afc3648a46a92cb` |
| `proofs/SparkSecretsV5_neg_bad_guard.evp` | `78b03b089d8f8b6123d1a5cbe2fc704efa0c84fd3dc8ccb4a910691213550aad` |
| `src/omsci_spark_secrets_v5.om` | `388aedca04e54eb91aede9d615320e56695030c36c866bba1557c429bb25b0a1` |
| `src/omsci_spark_secrets_v5_bind.om` | `237cb9c2d31baca7a3f8b89922d58f87d33f52605a52a05596b67220fb0a1b1b` |
| `src/omsci_spark_secrets_v5_publish.om` | `1853748513f64a3c69f1db36fb1d686e45d77311b00726639ee2545e003779e7` |

## 2. Static Safety Scan (`omega-inspector scan --strict --json`)

### Witness (`src/omsci_spark_secrets_v5.om`)
```json
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":27,"edges":59,"max_regs":13,"reg_warn":1,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":2,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
```

### Stage S9 Publisher (`src/omsci_spark_secrets_v5_publish.om`)
```json
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":22,"edges":43,"max_regs":11,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":0,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
```

### OM-4 Fail-Closed Binder (`src/omsci_spark_secrets_v5_bind.om`)
```json
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":17,"edges":23,"max_regs":12,"reg_warn":1,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":6,"unbounded_while":0,"witt_xor_guard":2,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
```

## 3. Evidentia `OMEV02` Proof & Cross-Host Replay

- **MacBook (`a64macos`):** `OMEV02_KERNEL_V2_PASS profile=1 decls=80 slab_merkle_root=07b41c9f038b03a7f489243fc386f44f9264220aab9e0e9a519a832eaca7e8be payload_sha256=cdb19c59baaf107afcbd2da7356022193418fdf0fca664beda0a64f7125bc9f3 io_mode=pread axiom_mask=0 declared_axioms=NONE`
- **DGX Spark (`a64linux`):** Rebuild from `SparkSecretsV5.evp` produced bit-identical `SparkSecretsV5.omev2` (`ee6a2e371d8f734ae86cf081b59f3b0f2ec5f8946f302faf6b1c21668cc1c22b`) and passed `OMEV02_KERNEL_V2_PASS profile=1 decls=80 axiom_mask=0 declared_axioms=NONE kernel_sha256=a660e71cdff2f96a90afdcac826ab643e9eb45d270e970b9facb5808020f60dc io_mode=mapnew`.
- **Theorems:** 60 goals in `proofs/SparkSecretsV5.goals.txt` (126,312-byte `.omev2` slab, zero imports, zero axioms).

## 4. `OMSC01` 672-Byte Capsule Cross-Node Parity

- `omh08_x0=0x38d3649c51cb1e32`, `root_digest=0xf8b6bb822d3d4ca8`
- Internal witness self-test: `OMSC01_WITNESS_GATE: PASS (7/7 gates, 6/6 negative controls)`
- MacBook (`a64macos`): `1772412423bcd25f9c39fcb4f66c3acc21453674acd2920b263f287f4301cce2`
- DGX Spark (`a64linux`): `1772412423bcd25f9c39fcb4f66c3acc21453674acd2920b263f287f4301cce2`
- DGX Spark `qemu-x86_64` (`x86linux`): `1772412423bcd25f9c39fcb4f66c3acc21453674acd2920b263f287f4301cce2`
- Raspberry Pi 5 `hub`: `NOT_RUN` (SSH timeout)

## 5. `OM-4` Capability Contract & Binder

- `cap_check --check proofs/SparkSecretsV5.om4cap`: `OM4_CAP_VALID objs=10/10 fields=14/14 obs=255 evidence_tier=2 claim_tier=2` (`rc=0`)
- `cap_check` negative controls: `--neg-emp-promote` (`rc=73`), `--neg-domain-extend` (`rc=74`), `--neg-indiv-regress` (`rc=73`), `--neg-self-cert` (`rc=76`)
- `cap_exec --emit-om4c`: `OM4C01_EMIT_OK bytes=128 fnv64=0xbd596ea567f973ba`
- `cap_exec --verify-om4c`: `OM4C01_VERIFY_OK bytes=128 obs=255 evidence=2 claim=2`
- `omsci_spark_secrets_v5_bind`: `SSV5_OM4_BIND_PASS theorems=60 axioms=0 om4c=128B obs=255 tiers=2/2` (`rc=0`)

## 6. Typesetting, Layout Check & Dry-Run

- `tectonic -Z continue-on-errors spark_secrets_v5.tex`: 3 pages, 83.6 KiB, `OVERFULL_HBOX: 0`
- Visual inspection of rendered `page-1.png`, `page-2.png`, and `page-3.png`: zero overlaps, clean Antigravity two-column layout, legible tables 1 to 4.
- Spark layout verifier (`discovery-fulfill --check-layout`): `PRINCIPIA_LAYOUT_PASS` (`rc=0`)
- `publish_bundle.sh --verify-proof proofs/SparkSecretsV5.evp`: `OMEV02_KERNEL_V2_PASS` (`rc=0`)
- `publish_bundle.sh --dry-run --zenodo-only --parent-id 24474160 --allow-stack-litany ... spark_secrets_v5 proofs/SparkSecretsV5.evp`:
  `PUBLISH_BUNDLE_DRY_RUN: PASS stem=spark_secrets_v5 files=15 om_files=3 sums_verified=1 newversion_parent=24474160 sandbox=0 draft=0`

## 7. Mutation Self-Check (5/5 Caught)

| Mutant | Mutation Applied (Temp Copy Only) | Check | Result |
|---|---|---|---|
| M1 | 1-bit flip in `spark_secrets_v5.omp` payload byte 128 | `omega-inspector verify-capsule` & `omsci_spark_secrets_v5_publish` | FAIL `rc=61` / FAIL `rc=61` (caught) |
| M2 | 1-bit flip in `SparkSecretsV5.omev2` byte 40 | `publish_bundle.sh --verify-proof` | FAIL `rc=64` (caught) |
| M3 | 3 broken `.evp` controls (`neg_bad_count`, `neg_circular`, `neg_bad_guard`) | `evidentia_kernel_v2 --verify-v2 --no-axioms` | REJECT `rc=76`, `rc=75`, `rc=76` (caught) |
| M4 | Inject `---` into `spark_secrets_v5.tex` (`Version~5 --- closes`) | `build/omsci_paper_lint` | FAIL `rc=78` `em_dash_tex` (caught) |
| M5 | 1-bit flip in `SparkSecretsV5.om4c` byte 12 | `omsci_spark_secrets_v5_bind` | FAIL `rc=61` (caught) |
