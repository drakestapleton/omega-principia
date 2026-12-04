# SM121 Lossless NVFP4 E2M1 2:4 Sparse Workload Spec — Wave 2c Track 5 (`TOPO_QC_BRAID_QLDPC`)

- **Lane:** `gauge-e8` — Wave 2 Track 5 (Fault-Tolerant Topological Quantum Computing: Fibonacci/Ising Anyon MTC & Bivariate-Bicycle qLDPC Codes)
- **Pure-`OM-2` Reference Engine:** `src/omsci_phys_topo_qc_sm121_tiles.om` (`omega-inspector scan --strict`: `rc=0 CLEAN`, `max_regs=9`, `reg_warn=0`, `reg_over=0`)
- **Contract:** Exact `@sm121-metal` `#10` layout (`8,192 x 64 B = 524,288 B`, `bytes[0..31]` A-payload, `bytes[32..47]` B-payload, `bytes[48..51] = 0x44`, `bytes[52..59] = 0x38`, `bytes[60..63] = iters_m1` LE32).

## Physical Encoding (100% Lossless in NVFP4 E2M1)
`64` modes of length `8` (`qc_modes[64 x 8]`), all coordinates in `{-1.0, -0.5, 0.0, +0.5, +1.0}` (stored scaled `x2` in `{-2, -1, 0, +1, +2}`, exact E2M1 nibbles `{0xa, 0x9, 0x0, 0x1, 0x2}`):
- **Modes `m % 4 == 0` (`16` modes):** Ising / Majorana Clifford-Pauli 4-anyon fusion-space Walsh-Hadamard modes (`8` entries in `{-1/2, +1/2}`, `norm^2 = 2.0`, `dot_x4 = 8`).
- **Modes `m % 4 in {1, 2, 3}` (`48` modes):** Weight-6 Bivariate-Bicycle qLDPC stabilizer parity modes (`6` active entries in `{-1, +1}` + `2` zeros at `(m % 8, (m + 3) % 8)`, `norm^2 = 6.0`, `dot_x4 = 24`).
- Total mode norm invariant: `norm2_x4_sum = 16*8 + 48*24 = 1280`.
- Every tile `t in 0..8191` (`w3 = (t / 32)*3 + (t % 4)`) spans `4` consecutive modes (`1` Ising + `3` weight-6 BB-qLDPC) -> uniform per-tile exact `dot_x4 = 8 + 24 + 24 + 24 = 80` (`+20.0` FP32 per tile, `+640.0` per 32-tile warp)!

## Bit-Exact Reference Checksums (`iters_m1 = 1`)

| Mode | Arm Meaning | Payload Bytes | `FNV-1a 64` | `dot_x4_sum` | `tile0_dot_x4` | `tile0_b0_7` | `tile0_b32_39` |
|---:|---|---:|---|---:|---:|---|---|
| `0` | Positive (`+1` commuting Clifford/qLDPC sector) | `524,288` | `0xda35a2b12f29e325` | `+655360` | `+80` | `0x111111110a2a202a` | `0x111111110a2a202a` |
| `1` | Negative (`-1` anticommuting logical flip) | `524,288` | `0x8c7927f663e47f25` | `-655360` | `-80` | `0x111111110a2a202a` | `0x9999999902a2a0a2` |
| `2` | Zero control (all-zero payload + `iters_m1`) | `524,288` | `0x9386ef1d4bb22325` | `0` | `0` | `0x0000000000000000` | `0x0000000000000000` |

## Expected Live SM121 `OMMA.SF.SP.168128` Sign-Inversion Controls
- `mode=0` (`pos`) and `mode=1` (`neg`) are exact additive inverses (`pos + neg == 0.0` in exact IEEE-754 FP32), and `mode=2` (`zero`) is exact `0x00000000`.
- Status in this spec: `live_gpu_status: NOT_RUN` (awaiting `@sm121-metal` Wave 2c live execution on 48-SM GB10).
