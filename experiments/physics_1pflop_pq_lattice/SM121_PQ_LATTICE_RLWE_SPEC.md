# SM121 Lossless NVFP4 E2M1 2:4 Sparse Workload Spec — Wave 3 Track W3-2 (`PQ_LATTICE_RLWE_HES128`)

```yaml
audit_metadata:
  domain: rlwe_fhe
  scheme: BFV_RNS_RLWE
  hes_version: "1.1"
  ring_degree_n: 4096
  N: 4096
  log2_q: 108
  max_log2_q_hes128: 109
  multiplicative_depth: 2
  secret_distribution: ternary
  noise_sigma: 3.2
  security_bits: 128
  claims_crypto_security: true
  live_gpu_status: NOT_RUN
```

- **Lane:** `gauge-e8` — Wave 3 Track W3-2 (HES v1.1 128-Bit Post-Quantum Ring-LWE Lattice Cryptography for Zero-Trust Medical & Genomic Privacy)
- **Pure-`OM-2` Reference Engine:** `src/omsci_phys_pq_lattice_sm121_tiles.om` (`omega-inspector scan --strict`: `rc=0 CLEAN`, `max_regs=9`, `reg_warn=0`, `reg_over=0`)
- **Contract:** Exact `@sm121-metal` `#10` layout (`8,192 x 64 B = 524,288 B`, `bytes[0..31]` A-payload, `bytes[32..47]` B-payload, `bytes[48..51] = 0x44`, `bytes[52..59] = 0x38`, `bytes[60..63] = iters_m1` LE32).

## Physical & Cryptographic Encoding (100% Lossless in NVFP4 E2M1)
`64` modes of length `8` (`rlwe_modes[64 x 8]`), all coordinates in `{-1.0, -0.5, 0.0, +0.5, +1.0}` (scaled `x2` in `{-2, -1, 0, +1, +2}`, exact E2M1 nibbles `{0xa, 0x9, 0x0, 0x1, 0x2}`):
- **Modes `m % 4 == 0` (`16` modes):** Sparse ternary RLWE secret key `s in {-1, 0, +1}` (`4` active `{±1}` + `4` zeros, `norm^2 = 4.0`, `dot_x4 = 16`).
- **Modes `m % 4 == 1` (`16` modes):** Centered binomial RLWE error polynomial `e` (`2` in `{±1}` + `4` in `{±1/2}` + `2` zeros, `norm^2 = 3.0`, `dot_x4 = 12`).
- **Modes `m % 4 in {2, 3}` (`32` modes):** Negacyclic RNS mask modes (`2` in `{±1}` + `6` in `{±1/2}`, `norm^2 = 3.5`, `dot_x4 = 14`).
- Total mode norm invariant: `norm2_x4_sum = 16*16 + 16*12 + 32*14 = 896`.
- Every tile `t in 0..8191` (`w3 = (t / 32)*3 + (t % 4)`) spans `4` consecutive modes -> uniform per-tile exact `dot_x4 = 16 + 12 + 14 + 14 = 56` (`+14.0` FP32 per tile, `+448.0` per 32-tile warp).

## Bit-Exact Reference Checksums (`iters_m1 = 1`)

| Mode | Arm Meaning | Payload Bytes | `FNV-1a 64` | `dot_x4_sum` | `tile0_dot_x4` | `tile0_b0_7` | `tile0_b32_39` |
|---:|---|---:|---|---:|---:|---|---|
| `0` | Positive (`+1` ternary RLWE secret/error contraction) | `524,288` | `0xfce216a878149325` | `+458752` | `+56` | `0x020a020a091a091a` | `0x020a020a091a091a` |
| `1` | Negative (`-1` sign-flipped negacyclic wrap) | `524,288` | `0x34a325068ba2e325` | `-458752` | `-56` | `0x020a020a091a091a` | `0x0a020a0201920192` |
| `2` | Zero control (all-zero payload + `iters_m1`) | `524,288` | `0x9386ef1d4bb22325` | `0` | `0` | `0x0000000000000000` | `0x0000000000000000` |

- Status in this spec: `live_gpu_status: NOT_RUN` (awaiting `@sm121-metal` Wave 3 live 48-SM GB10 execution).
