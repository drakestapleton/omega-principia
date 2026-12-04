# Lossless NVFP4 E2M1 2:4 Sparse Gravitational-Wave Matched-Filter Bank Tile Specification (Wave 2 Track 8)

- **Lane:** `gravity-causal` (Wave 2 Track 8: Cosmology, Dark Energy, Buchdahl Compactness & GW Binary Inspiral)
- **Pure Seeded `OM-2` Reference Source:** `src/omsci_phys_cosmo_astro_sm121_tiles.om` (`sha256: e3d648cfe264ec91cc7c399834c148673f9f6da9e4f80da3c9994e61b77a5b5c`, `omega-inspector scan --strict --json`: `rc=0 CLEAN`, `max_regs=12`, `reg_over=0`, `0` hazards)
- **Geometry / Payload:** `8,192 x 64 B = 524,288 B` (`OMMA.SF.SP.168128` 2:4 sparse NVFP4 E2M1, exact match to `@sm121-metal` #10)

## Exact 64-Byte Per-Tile Layout (`t in 0..8191`)
- **Bytes `0..31` (32 B = 64 nibbles, `R4..R11`):** Sparse Matrix `A` — 64 lossless NVFP4 E2M1 nibbles `q0 | (q1 << 4)` encoding `gw_a_entry(t, j) in {-1, +1}` (`+1 -> 0x2`, `-1 -> 0xA`, `0 -> 0x0`).
- **Bytes `32..47` (16 B = 32 nibbles, `R12..R15`):** Dense Matrix `B` — 32 lossless NVFP4 E2M1 nibbles encoding `gw_b_entry(t, j)` (sign-inverted on `mode=1`, zeroed on `mode=2`).
- **Bytes `48..51` (4 B, `R2`):** `0x44444444` (2:4 sparsity metadata).
- **Bytes `52..59` (8 B, `R3`/`R58`):** `0x38`×8 (exact unit E4M3 block scale `1.0`).
- **Bytes `60..63` (4 B):** Little-endian `u32 iters_m1`.

## Exact Gravitational-Wave Matched-Filter Bank Formula (`t in 0..8191`, `j in 0..63`)
- Binary component masses & chirp phase offset from tile index `t`:
  - `m1 = 1 + (t & 7)`, `m2 = 1 + ((t >> 3) & 7)`, `ph = (t >> 6) & 63`,
  - `gap = (m1 - m2)^2` (symmetric-mass-ratio gap $M^2 - 4 m_1 m_2$),
  - Quadratic chirp phase: `theta = ph + j * m1 + ((j * j) >> 3) * m2`, `bit = (theta >> 1) & 1`.
- **`gw_a_entry(t, j)`:** If `gap > 4`, flip `bit ^= 1`. Encode `+1` if `bit == 0`, else `-1`.
- **`gw_b_entry(t, j)` (`j = 0..31`):** Equals `-gw_a_entry(t, j)` when `gap > 0` (`m1 != m2`) AND `(j & 3) == 1`, and `gw_a_entry(t, j)` otherwise. Equal-mass chirp-ceiling binaries (`gap == 0`, $\eta = 1/4$) achieve peak matched-filter dot `+32`; unequal-mass binaries (`gap > 0`) achieve `+16` (`1024*32 + 7168*16 = +147456`).

## Verified Bit-Exact CPU Reference Checksums (MacBook `a64macos` Pure `OM-2`)
- **`iters_m1 = 1`:**
  - `mode = 0` (pos): `fnv64 = 0xc756de5ff816a325`, `dot_sum_all_8192 = +147456`, `tile0_dot = +32`, `warp0_dot = +576`, `t0_b0 = 0x22`, `t0_b32 = 0x22`
  - `mode = 1` (sign-inv): `fnv64 = 0xbad8c9756c56a325`, `dot_sum_all_8192 = -147456`, `tile0_dot = -32`, `warp0_dot = -576`, `t0_b0 = 0x22`, `t0_b32 = 0xaa`
  - `mode = 2` (zero): `fnv64 = 0x9386ef1d4bb22325`, `dot_sum_all_8192 = 0`, `tile0_dot = 0`, `warp0_dot = 0`, `t0_b0 = 0x00`, `t0_b32 = 0x00`
- **`iters_m1 = 15`:**
  - `mode = 0` (pos): `fnv64 = 0xb03e6d4663af6325`, `dot_sum_all_8192 = +147456`, `tile0_dot = +32`, `warp0_dot = +576`, `t0_b0 = 0x22`, `t0_b32 = 0x22`
  - `mode = 1` (sign-inv): `fnv64 = 0x842f3a0dd6f3e325`, `dot_sum_all_8192 = -147456`, `tile0_dot = -32`, `warp0_dot = -576`, `t0_b0 = 0x22`, `t0_b32 = 0xaa`
  - `mode = 2` (zero): `fnv64 = 0x0787d42eea122325`, `dot_sum_all_8192 = 0`, `tile0_dot = 0`, `warp0_dot = 0`, `t0_b0 = 0x00`, `t0_b32 = 0x00`
