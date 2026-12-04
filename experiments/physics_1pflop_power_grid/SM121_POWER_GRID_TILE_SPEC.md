# SM121 Lossless NVFP4 E2M1 2:4 Sparse Workload Spec — Wave 4 Track W4-2 (`POWER_GRID_LAPLACIAN_CONTINGENCY`)

```yaml
audit_metadata:
  domain: gpu_silicon
  live_gpu_status: NOT_RUN
  workload: POWER_GRID_LAPLACIAN_CONTINGENCY
  payload_bytes: 524288
  tiles: 8192
  tile_bytes: 64
  modes: 64
  norm2_x4_sum: 1088
  tile0_dot_x4: 68
  dot_x4_sum_pos: 557056
```

- **Lane:** `gauge-e8` — Wave 4 Track W4-2 (Paper `#323` `phys_power_grid_stability`: Power-Grid Synchronization, Voltage-Collapse Saddle-Node Ceilings, Radial DistFlow SOS, DC Laplacian Uniqueness, $N-1$ Contingency Security & Braess's Paradox)
- **Pure-`OM-2` Reference Engine:** `src/omsci_phys_power_grid_sm121_tiles.om` (`omega-inspector scan --strict`: `rc=0 CLEAN`, `max_regs=9`, `reg_warn=0`, `reg_over=0`)
- **Contract:** Exact `@sm121-metal` `#10` layout (`8,192 x 64 B = 524,288 B`, `bytes[0..31]` A-payload, `bytes[32..47]` B-payload, `bytes[48..51] = 0x44`, `bytes[52..59] = 0x38`, `bytes[60..63] = iters_m1` LE32).

## Physical Encoding (100% Lossless in NVFP4 E2M1)
`64` modes of length `8` (`grid_modes[64 x 8]`), all coordinates in `{-1.0, -0.5, 0.0, +0.5, +1.0}` (scaled `x2` in `{-2, -1, 0, +1, +2}`, exact E2M1 nibbles `{0xa, 0x9, 0x0, 0x1, 0x2}`):
- **Modes `m % 4 == 0` (`16` modes):** Swing-stiffness & directed graph-Laplacian branch incidence rows (`6` active `{±1.0}` + `2` zeros, `norm^2 = 6.0`, `dot_x4 = 24`).
- **Modes `m % 4 == 1` (`16` modes):** AC 2-bus voltage-stability nose-curve & reactive VAR margin modes (`4` active `{±1.0}` + `4` active `{±0.5}`, `norm^2 = 5.0`, `dot_x4 = 20`).
- **Modes `m % 4 in {2, 3}` (`32` modes):** $N-1$ single-line contingency & Braess PTDF redistribution sensitivity modes (`2` active `{±1.0}` + `4` active `{±0.5}` + `2` zeros, `norm^2 = 3.0`, `dot_x4 = 12`).
- Total mode norm invariant: `norm2_x4_sum = 16*24 + 16*20 + 32*12 = 1088`.
- Every tile `t in 0..8191` (`w3 = (t / 32)*3 + (t % 4)`) spans `4` consecutive modes -> uniform per-tile exact `dot_x4 = 24 + 20 + 12 + 12 = 68` (`+17.0` FP32 per tile, `+544.0` per 32-tile warp, `warp0_dot_x4 = +2176`, total `dot_x4_sum = +557,056`).

## Bit-Exact Reference Checksums (`iters_m1 = 1` and `iters_m1 = 15`)

| `iters_m1` | Mode | Arm Meaning | Payload Bytes | `FNV-1a 64` | `dot_x4_sum` | `tile0_dot_x4` | `tile0_b0_7` | `b32_39` |
|---:|---:|---|---:|---|---:|---:|---|---|
| `1` | `0` | Positive (`+1` grid-Laplacian/contingency contraction) | `524,288` | `0x22fc2f05882f5b25` | `+557056` | `+68` | `0xa0a2a0a292929292` | `0xa0a2a0a292929292` |
| `1` | `1` | Negative (`-1` sign-flipped counter-flow control) | `524,288` | `0x1757dac5f4ecdb25` | `-557056` | `-68` | `0xa0a2a0a292929292` | `0x202a202a1a1a1a1a` |
| `1` | `2` | Zero control (all-zero payload + `iters_m1`) | `524,288` | `0x9386ef1d4bb22325` | `0` | `0` | `0x0000000000000000` | `0x0000000000000000` |
| `15` | `0` | Positive (`+1` grid-Laplacian/contingency contraction) | `524,288` | `0x26cb779326c5e325` | `+557056` | `+68` | `0xa0a2a0a292929292` | `0xa0a2a0a292929292` |
| `15` | `1` | Negative (`-1` sign-flipped counter-flow control) | `524,288` | `0x21c4077c8a141325` | `-557056` | `-68` | `0xa0a2a0a292929292` | `0x202a202a1a1a1a1a` |
| `15` | `2` | Zero control (all-zero payload + `iters_m1`) | `524,288` | `0x0787d42eea122325` | `0` | `0` | `0x0000000000000000` | `0x0000000000000000` |

- Status in this spec: `live_gpu_status: NOT_RUN` (awaiting `@sm121-metal` Wave 4 live 48-SM GB10 execution).
