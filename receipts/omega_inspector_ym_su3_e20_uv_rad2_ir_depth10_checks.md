# Omega Inspector Checks: `ym_su3_e20_uv_rad2_ir_depth10`

Date: `2026-12-21`
Repository: `omega-principia`

## Static Scan (`omega-inspector scan --strict --json`)

| File | Verdict | RC | Functions | Edges | Max Regs |
| :--- | :--- | ---: | ---: | ---: | ---: |
| `experiments/ym_e20_uv_rad2_ir_depth10/ym_su3_e20_cert.om` | `CLEAN` | `0` | `91` | `221` | `51` |
| `src/omsci_ym_su3_e20_uv_rad2_ir_depth10_bind.om` | `CLEAN` | `0` | `17` | `23` | `12` |
| `src/omsci_ym_su3_e20_uv_rad2_ir_depth10.om` | `CLEAN` | `0` | `27` | `59` | `13` |

## Capsule, Proof, and Parity Checks

- Scope: `CPU_ONLY`, zero-float (`F64_COUNT=0`), `MAC_SPARK_BIT_EXACT=1`.
- Certifier: `experiments/ym_e20_uv_rad2_ir_depth10/ym_su3_e20_cert.om` (`f82cc2d02278742bdafe2aed2a723209cc6c21906c24ac7e1d533835c01ecae8`), output `experiments/ym_e20_uv_rad2_ir_depth10/raw_logs/e20_cert_mac_spark.txt` (`8ebf56ef3d229883c1266a377d033ce7f1038e0a8eae163846818b72bf3ee12f`), `ALL_YM_SU3_E20_GATES_PASS=1`.
- Capsule: `paper/ym_su3_e20_uv_rad2_ir_depth10.omp` (`672 B`, SHA-256 `baa1429971db149582615d97c456d68089a187d2faf67614443b419594b9f4ff`), `verify-capsule` `PASS` (`rc=0`), `omh08_x0=0x0c8c3b43ddce0884`, `root_digest=0x3f8a596af3969609`, 3-platform bit-exact (MacBook ARM64 == Spark AArch64 == Spark x86_64 `qemu-x86_64`).
- Evidentia v2: `proofs/YmSu3E20UvRad2IrDepth10.omev2` (`108,492 B`, SHA-256 `669f19f1ae2f61e7747649bc431b463025c5657a2e53f1b4bf1754038711a74c`), `OMEV02_KERNEL_V2_PASS`, `decls=109`, `axiom_mask=0`, `slab_merkle_root=8becafbf220d8a7e8bc34cfa09f8ec8a951ff078ce3a632191385b11210c5583`, Mac == Spark, 4/4 negative controls rejected (`rc=76, 76, 74, 74`).
- OM-4 / OM-3 / Binder: `proofs/YmSu3E20UvRad2IrDepth10.om4c` (`128 B`, SHA-256 `27802d2695149345a988fdf72bfd12e4dba1b53cf9b027032afa2f133841655b`, `fnv64=0x0447c258f68e5b85`), 3/3 negative controls rejected (`rc=74, 73, 76`), `OM3C_SELFTEST_PASS` (`6/6`), binder `E20_OM4_BIND_PASS` (`tamper_rc=61`, `extra_rc=60`).
- Open boundaries: `beta=1.47` (`r20=1.0093`, `E20=1.20189231`, `closed=0`), `beta6_open=1`, `clay_solved=0`, `as_to_0_open=1`.
