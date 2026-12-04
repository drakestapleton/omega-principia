# Lossless NVFP4 E2M1 2:4 Sparse $E_8$ Root-Gram & Chiral Projection Tile Spec for `@sm121-metal`

- **Pure-OM-2 Reference Engine:** `src/omsci_phys_gauge_e8_tile_ref.om` (`omega-inspector scan --strict` `rc=0 CLEAN`, `max_regs=14`, `reg_over=0`, `witt_xor_guard=0`, zero C/gcc/Python/libc).
- **Buffer Geometry:** `8,192` tiles × `64 B` = `524,288 B` (`512 KiB`), exact match to `@sm121-metal` (#10) and `src/omsci_lhc_1pflop_highforce_gb10.om`.

## 1. Exact Lossless NVFP4 E2M1 Mapping for $E_8$ Roots

All 240 roots of $E_8 \subset \mathbb{R}^8$ have coordinates in $\{-1, -\frac{1}{2}, 0, +\frac{1}{2}, +1\}$ (stored as scaled integers $v_{\times 2} \in \{-2, -1, 0, +1, +2\}$), which map **100% losslessly** to NVFP4 E2M1 nibbles:

| $E_8$ coordinate | $v_{\times 2}$ | NVFP4 E2M1 nibble |
|---:|---:|---:|
| `+1.0` | `+2` | `0x2` |
| `+0.5` | `+1` | `0x1` |
| `0.0` | `0` | `0x0` |
| `-0.5` | `-1` | `0x9` |
| `-1.0` | `-2` | `0xA` |

## 2. Canonical 120 Positive $E_8$ Roots $\Phi^+(E_8)$ (`r = 0..119`)

- `r = 0..55`: 56 positive integer roots $+e_i \pm e_j$ for the 28 lexicographic pairs $0 \le i < j \le 7$ (`r = 2*p` has $+e_i + e_j$, `r = 2*p + 1` has $+e_i - e_j$).
- `r = 56..119`: 64 positive half-integer spinor roots $\frac{1}{2}(+1, s_1, \dots, s_7)$ where $s_{b+1} = -1$ iff bit $b$ of `k = r - 56` is `1` (`b = 0..5`), and $s_7 = (-1)^{\mathrm{popcount}(k)}$ so the total number of minus signs is even.
- `r = 120..239`: exact negatives $-\Phi^+(E_8)$ (240 total roots; verified exact Gram spectrum `{+2: 240, +1: 13440, 0: 30240, -1: 13440, -2: 240}`, exact spherical 7-design moments `(60, 36, 30)` with degree-8 anisotropy `57/2 != 39`, exact $E_8 \to E_6 \times SU(3)$ partition `240 = 72 + 6 + 27 + 27 + 27 + 81`, and exact cancellation of all 13 linear/cubic/mixed $U(1)_Y \times U(1)_\chi \times U(1)_\psi$ anomalies + 6 even $SU(2)_L$ doublets on each 27-root generation).

## 3. Exact 64-Byte Per-Tile Packing (`t = 0..8191`, `w = t / 32`, `lane = t % 32`, `w3 = 3*w + (lane % 4)`)

- **Mode `2` (zero control):** bytes `0..59 = 0x00`, bytes `60..63 = iters_m1` (LE `u32`).
- **Modes `0` (positive) and `1` (sign-inverted B):**
  - **Bytes `0..31` (`R4..R7` sparse A, `R8..R11` aux A):** 64 nibbles = 8 complete 8D $E_8$ positive roots. For byte `b = 0..31` (`j0 = 2*b`), `r_idx = (w3 + j0/8) % 120`, `c0 = j0 % 8`, low nibble = `e2m1(v[r_idx][c0], flip=0)`, high nibble = `e2m1(v[r_idx][c0+1], flip=0)`.
  - **Bytes `32..47` (`R12..R15` dense B):** 32 nibbles = 4 complete 8D $E_8$ positive roots. For byte `b = 0..15` (`j0 = 2*b`), `r_idx = (w3 + j0/8) % 120`, `c0 = j0 % 8`, low nibble = `e2m1(v[r_idx][c0], flip=mode)`, high nibble = `e2m1(v[r_idx][c0+1], flip=mode)`.
  - **Bytes `48..51` (`R2` meta_E):** `0x44, 0x44, 0x44, 0x44` (2:4 sparse indices `{0, 1}` per 4-group).
  - **Bytes `52..59` (`R3` scale_A, `R58` scale_B):** `0x38` × 8 (`1.0` in FP8 E4M3).
  - **Bytes `60..63`:** `iters_m1` (LE `u32`).

## 4. Bit-Exact CPU Reference Checksums (`iters_m1 = 1`)

Verified bit-identically on macOS Apple Silicon (`a64macos`) and DGX Spark (`aarch64` static ELF):

| Arm (`mode`) | `fnv64` (524,288 B) | `dot_x4_sum` | `tile0_dot_x4` | `tile0_b0_7` | `tile0_b32_39` |
|---:|---|---:|---:|---|---|
| `0` (pos) | `0x41432f97e8e7e065` | `+262144` | `+32` (`+8.0`) | `0x22000000a2000000` | `0x22000000a2000000` |
| `1` (sign-inv) | `0xba3ddcc8cd175e25` | `-262144` | `-32` (`-8.0`) | `0x22000000a2000000` | `0xaa0000002a000000` |
| `2` (zero) | `0x9386ef1d4bb22325` | `0` | `0` (`0.0`) | `0x0000000000000000` | `0x0000000000000000` |
