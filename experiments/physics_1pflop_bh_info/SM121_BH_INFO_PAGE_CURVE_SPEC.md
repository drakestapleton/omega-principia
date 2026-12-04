# Lossless NVFP4 E2M1 2:4 Sparse Black-Hole Page-Curve Scrambling Tensor Tile Specification (Wave 3 Track W3-1)

- **Lane:** `gravity-causal` (Wave 3 Track W3-1: Black-Hole Information Paradox, Exact Page Curve, Hawking Area Theorem & GSL)
- **Pure Seeded `OM-2` Reference Source:** `src/omsci_phys_bh_info_sm121_tiles.om` (`sha256: a43a3fe47fc59217d5b2a507a91599843ff1b5996ceec61dddb7bbbe25a8cc90`, `omega-inspector scan --strict --json`: `rc=0 CLEAN`, `max_regs=12`, `reg_over=0`, `witt_xor_guard=0`, `0` hazards)
- **Geometry / Payload:** `8,192 x 64 B = 524,288 B` (`OMMA.SF.SP.168128` 2:4 sparse NVFP4 E2M1, exact match to `@sm121-metal` #10)

## Exact 64-Byte Per-Tile Layout (`t in 0..8191`)
- **Bytes `0..31` (32 B = 64 nibbles, `R4..R11`):** Sparse Matrix `A` — 64 lossless NVFP4 E2M1 nibbles `q0 | (q1 << 4)` encoding `bh_a_entry(t, j) in {-1, +1}` (`+1 -> 0x2`, `-1 -> 0xA`, `0 -> 0x0`).
- **Bytes `32..47` (16 B = 32 nibbles, `R12..R15`):** Dense Matrix `B` — 32 lossless NVFP4 E2M1 nibbles encoding `bh_b_entry(t, j)` (sign-inverted on `mode=1`, zeroed on `mode=2`).
- **Bytes `48..51` (4 B, `R2`):** `0x44444444` (2:4 sparsity metadata).
- **Bytes `52..59` (8 B, `R3`/`R58`):** `0x38`×8 (exact unit E4M3 block scale `1.0`).
- **Bytes `60..63` (4 B):** Little-endian `u32 iters_m1`.

## Exact Page-Curve & Hayden–Preskill Scrambling Tensor Formula (`t in 0..8191`, `j in 0..63`)
- Evaporation step and scrambling sector from tile index `t`:
  - `k = t & 63` (number of radiated qubits out of $n = 64$, Page time at $k = 32$),
  - `sec = (t >> 6) & 127`,
  - `sc = (j * (k + 1)) >> 3`,
  - `bit = (j + sec + (k >> 1) + sc) & 1`.
- **`bh_a_entry(t, j)`:** If `k >= 32` (post-Page QES Island saddle), flip `bit = 1 - bit`. Encode `+1` if `bit == 0`, else `-1`.
- **`bh_b_entry(t, j)` (`j = 0..31`):** Equals `bh_a_entry(t, j)` on the post-Page Hayden–Preskill recovery saddle (`k >= 32`, full dot `+32`), and equals `-bh_a_entry(t, j)` when `k < 32` (pre-Page thermal hiding) AND `(j & 3) == 3` (`dot = +16`). Total across all `8,192` tiles: `4096*32 + 4096*16 = +196,608`; `warp0` (`k=0..31`): `32*16 = +512`.

## Verified Bit-Exact CPU Reference Checksums (MacBook `a64macos` Pure `OM-2`)
- **`iters_m1 = 1`:**
  - `mode = 0` (pos): `fnv64 = 0x144c26d8c1132325`, `dot_sum_all_8192 = +196608`, `tile0_dot = +16`, `warp0_dot = +512`, `t0_b0 = 0xa2`, `t0_b32 = 0xa2`
  - `mode = 1` (sign-inv): `fnv64 = 0x7cb3554307092325`, `dot_sum_all_8192 = -196608`, `tile0_dot = -16`, `warp0_dot = -512`, `t0_b0 = 0xa2`, `t0_b32 = 0x2a`
  - `mode = 2` (zero): `fnv64 = 0x9386ef1d4bb22325`, `dot_sum_all_8192 = 0`, `tile0_dot = 0`, `warp0_dot = 0`, `t0_b0 = 0x00`, `t0_b32 = 0x00`
- **`iters_m1 = 15`:**
  - `mode = 0` (pos): `fnv64 = 0x3e34c259db2e2325`, `dot_sum_all_8192 = +196608`, `tile0_dot = +16`, `warp0_dot = +512`, `t0_b0 = 0xa2`, `t0_b32 = 0xa2`
  - `mode = 1` (sign-inv): `fnv64 = 0x871d0f7d5b2e2325`, `dot_sum_all_8192 = -196608`, `tile0_dot = -16`, `warp0_dot = -512`, `t0_b0 = 0xa2`, `t0_b32 = 0x2a`
  - `mode = 2` (zero): `fnv64 = 0x0787d42eea122325`, `dot_sum_all_8192 = 0`, `tile0_dot = 0`, `warp0_dot = 0`, `t0_b0 = 0x00`, `t0_b32 = 0x00`
