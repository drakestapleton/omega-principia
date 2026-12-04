# SM121 Lossless NVFP4 Tile Specification — Wave 4 Track W4-4 (`INFO_DNA_SYNDROME_F4`)

- **Lane:** `adhm-pde` (Wave 4 Track W4-4: `INFO_CHANNEL_DNA` / Paper `#325` `phys_info_channel_dna_landauer`)
- **Pure-OM-2 Generator:** `src/omsci_phys_info_dna_sm121_tiles.om` (`sha256: 50761519193b3f0e6ce75abe7c2132afe319f60a64f287553b51e86834c81d87`, `omega-inspector --strict` `rc=0 CLEAN`, `max_regs=12`, `reg_over=0`, MacBook Mach-O `51,168 B`, Spark static zero-`libc` AArch64 ELF `8,584 B`)
- **Target Instruction:** Blackwell SM121 `OMMA.SF.SP.168128` NVFP4 (`E2M1`, 2:4 sparse) matching `@sm121-metal` `#10` payload geometry (`8,192 x 64 B = 524,288 B`).

## Exact Tile Packing Formula (`t in 0..8191`, `j in 0..63`)

1. **$\mathbb{F}_4$ DNA-Code Walsh–Hadamard Parity Matrix `A(t, j) in {-1, +1}`:**
   ```text
   A(t, j) = -1   if (((t >> 1) + j * 3) & 7) == 5
           = +1   otherwise
   ```
2. **Matched DNA Syndrome Correlator `B(t, j) in {-1, +1}`:**
   ```text
   B(t, j) = -A(t, j)  if ((t + j * 5) & 7) == 7
           = +A(t, j)  otherwise
   ```
3. **Lossless NVFP4 `E2M1` Nibbles & 64-Byte Tile Layout (identical to `@sm121-metal` `#10`):**
   - `+1 -> 0x2`, `-1 -> 0xA`, `0 -> 0x0` (proved lossless in `PhysInfoChannelDna.nvfp4_e2m1_info_dna_lossless_ternary`).
   - Bytes `0..31`: 64 packed `A(t, 2*b)` (low nibble) and `A(t, 2*b+1)` (high nibble), `b in 0..31`.
   - Bytes `32..47`: 32 packed `B(t, 2*b)` / `B(t, 2*b+1)` (`b in 0..15`), negated in `arm1_neg` (`mode=1`).
   - Bytes `48..51`: `0x44` (2:4 sparsity metadata).
   - Bytes `52..59`: `0x38` (unit E4M3 scale factor `1.0`).
   - Bytes `60..63`: little-endian `uint32` `iters_m1`.
   - In `arm2_zero` (`mode=2`): bytes `0..59 = 0x00`, bytes `60..63 = iters_m1`.

## Verified Bit-Exact CPU Reference Checksums (`524,288 B`, FNV-64)

| `iters_m1` | Arm | FNV-64 Checksum | `dot_sum_all_8192` | `tile0_dot` | `warp0_dot` | `t0_b0` | `t0_b32` |
|---|---|---|---|---|---|---|---|
| `1` | `arm0_pos` | `0x6331d7d1a13a2325` | `+196608` | `+24` | `+768` | `0x22` | `0x22` |
| `1` | `arm1_neg` | `0x77ae6bf1bf202325` | `-196608` | `-24` | `-768` | `0x22` | `0xaa` |
| `1` | `arm2_zero` | `0x9386ef1d4bb22325` | `0` | `0` | `0` | `0x00` | `0x00` |
| `15` | `arm0_pos` | `0x29f51c910b802325` | `+196608` | `+24` | `+768` | `0x22` | `0x22` |
| `15` | `arm1_neg` | `0x97527bf6400a2325` | `-196608` | `-24` | `-768` | `0x22` | `0xaa` |
| `15` | `arm2_zero` | `0x0787d42eea122325` | `0` | `0` | `0` | `0x00` | `0x00` |

- **Control assertions:** `pos_gt_0=1`, `neg_eq_minus_pos=1`, `zero_eq_0=1`, `dna_dmin=4`, `gc50=1`.
- **Live GPU Status (this lane):** `live_gpu_status: NOT_RUN` — staged cleanly for `@sm121-metal`'s Wave 4 live 48-SM GB10 (`SM121`) burn (`FULL_WORKLOAD_GPU_PASS`, `XID_DELTA=0`, `NVIDIA_MODS=0`).
