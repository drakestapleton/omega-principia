# Omega Inspector Checks: `ym_su3_e19_multistep_ape_vol_scaling`

Date: `2026-12-21`
Repository: `omega-principia`

## Static Scan (`omega-inspector scan --strict --json`)

| File | Verdict | RC | Functions | Edges | Max Regs |
| :--- | :--- | ---: | ---: | ---: | ---: |
| `experiments/ym_e19_multistep_ape/ym_su3_e19_sampler.om` | `CLEAN` | `0` | `116` | `283` | `29` |
| `experiments/ym_e19_multistep_ape/ym_su3_e19_aggregate.om` | `CLEAN` | `0` | `25` | `37` | `55` |
| `experiments/ym_e19_multistep_ape/ym_su3_e19_cert.om` | `CLEAN` | `0` | `5` | `6` | `43` |
| `src/omsci_ym_su3_e19_multistep_ape_vol_scaling_bind.om` | `CLEAN` | `0` | `17` | `23` | `12` |
| `src/omsci_ym_su3_e19_multistep_ape_vol_scaling.om` | `CLEAN` | `0` | `27` | `59` | `13` |

## Capsule, Proof, and Live Silicon Checks

- `paper/ym_su3_e19_multistep_ape_vol_scaling.omp` (`672 B`): `verify-capsule` `PASS` (`rc=0`), `omh08_x0=0x91402c77aed46360`, `root_digest=0x90bca40c27d945fc`, SHA-256 `849a994b7e1b5e83c99a22f9cf0b39f1fba793e3547e5c6b53bc4ae08ac460a0`, 3-platform bit-exact (MacBook ARM64 == Spark AArch64 == Spark x86_64 `qemu-x86_64`).
- `proofs/YmSu3E19MultistepApeVolScaling.omev2` (`111,388 B`, SHA-256 `a9d1fef0e9c080fd73e5fde64a46d3ba1107f8b349cafafb5acf974b12c14ada`): `OMEV02_KERNEL_V2_PASS`, `decls=115`, `axiom_mask=0`, `slab_merkle_root=3ad9823bf19f482ea73724a497500df6fd5741e399b0f438c14fa67b7b35e3f8`, Mac == Spark, 4/4 negative controls rejected (`rc=76, 76, 74, 74`).
- `proofs/YmSu3E19MultistepApeVolScaling.om4c` (`128 B`, SHA-256 `2d4630230fa4dc809da27e55e834cfb6294c791b431318bff226077fadda8183`, `fnv64=0x2e9fd06b8104fc1f`): `OM4C01_VERIFY_OK`, 3/3 negative controls rejected (`rc=74, 73, 76`), `OM3C_SELFTEST_PASS` (`6/6`), binder `E19_OM4_BIND_PASS` (`tamper_rc=61`, `extra_rc=60`).
- Live GB10 `TI_OP_SU3_SD5_SCORE` (`op=21`, `384` tiles, `7,680` f32 outputs / `30,720 B` out, `61,440 B` in, `5,520 B` SASS, `max_reg=43`, `insts=345`): `MICROKERNEL_SASS_PASS` (value-gate check under `--quiet none`, NOT a quiet-lock throughput claim), `max_abs_error_nano=0`, `stall_mutant=REJECTED`, `output_sha256=4f2c9c6c26759403d987c854783943df183b06b032209dbd777f1396092fab68`, `XID_DELTA=0`.
- Raw logs: `experiments/ym_e19_multistep_ape/raw_logs/spark_vol_scaling_aggregate.txt` (`607` lines) and `experiments/ym_e19_multistep_ape/raw_logs/gb10_su3_sd5_e19_live.txt`.
- Scope: `clay_solved=0`, `as_to_0_open=1`.
