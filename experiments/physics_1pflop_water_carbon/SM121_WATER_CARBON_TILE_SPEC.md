# Lossless NVFP4 E2M1 2:4 Sparse Clean Water RO Membrane-Pore & DAC Sorbent-Lattice Tile Specification (Wave 2 Track 7)

- **Lane:** `adhm-pde` (Wave 2 Track 7: Clean Water Desalination & Direct-Air Carbon Capture)
- **Pure Seeded `OM-2` Reference Source:** `src/omsci_phys_water_carbon_sm121_tiles.om` (`omega-inspector scan --strict --json`: `rc=0 CLEAN`, `max_regs=12`, `reg_over=0`, `0` hazards)
- **Geometry / Payload:** `8,192 x 64 B = 524,288 B` (`OMMA.SF.SP.168128` 2:4 sparse NVFP4 E2M1, exact match to `@sm121-metal` #10)

## Exact 64-Byte Per-Tile Layout (`t in 0..8191`)
- **Bytes `0..31` (32 B = 64 nibbles, `R4..R11`):** Sparse Matrix `A` — 64 lossless NVFP4 E2M1 nibbles `q0 | (q1 << 4)` encoding `wc_a_entry(t, j) in {-1, +1}` (`+1 -> 0x2`, `-1 -> 0xA`, `0 -> 0x0`).
- **Bytes `32..47` (16 B = 32 nibbles, `R12..R15`):** Dense Matrix `B` — 32 lossless NVFP4 E2M1 nibbles encoding `wc_b_entry(t, j)` (sign-inverted on `mode=1`, zeroed on `mode=2`).
- **Bytes `48..51` (4 B, `R2`):** `0x44444444` (2:4 sparsity metadata).
- **Bytes `52..59` (8 B, `R3`/`R58`):** `0x38`×8 (exact unit E4M3 block scale `1.0`).
- **Bytes `60..63` (4 B):** Little-endian `u32 iters_m1`.

## Exact RO Membrane-Pore & DAC Sorbent-Lattice Formula (`t in 0..8191`, `j in 0..63`)
- `shift = (t >> 2) & 15` (4-thread K-group aligned pore-lattice shift), `stage = (t >> 6) & 3` (4-stage RO/DAC operating regime).
- `r = ((j & 7) + shift) & 7`, `c = ((j >> 3) + (shift >> 1)) & 7`, `act = (((r + 2 * c) % 3) != 2 ? 1 : 0)` (selective membrane-pore / active sorbent site mask), `par = (r + c + stage) & 1`.
- **`wc_a_entry(t, j)`:** Selective pore/sorbent sites (`act == 1`) encode `(-1)^par`; rejected/fouled boundary sites (`act == 0`) encode `(-1)^(par + 1)`.
- **`wc_b_entry(t, j)` (`j = 0..31`):** Aligned `+wc_a_entry(t, j)` on selective transport sites and flips sign (`-wc_a_entry(t, j)`) strictly on fouled/rejected boundary sites (`act == 0 && (j & 3) == 3`).

## Verified Bit-Exact CPU Reference Checksums (MacBook `a64macos` Pure `OM-2`)
- **`iters_m1 = 1`:**
  - `mode = 0` (pos): `fnv64 = 0x62d6958fd42fc325`, `dot_sum_all_8192 = +219136`, `tile0_dot = +28`, `warp0_dot = +856`, `t0_b0 = 0xa2`, `t0_b32 = 0xa2`
  - `mode = 1` (sign-inv): `fnv64 = 0xaeb1f3b756b60325`, `dot_sum_all_8192 = -219136`, `tile0_dot = -28`, `warp0_dot = -856`, `t0_b0 = 0xa2`, `t0_b32 = 0x2a`
  - `mode = 2` (zero): `fnv64 = 0x9386ef1d4bb22325`, `dot_sum_all_8192 = 0`, `tile0_dot = 0`, `warp0_dot = 0`, `t0_b0 = 0x00`, `t0_b32 = 0x00`
- **`iters_m1 = 15`:**
  - `mode = 0` (pos): `fnv64 = 0x45f3bdcc1e66c325`, `dot_sum_all_8192 = +219136`, `tile0_dot = +28`, `warp0_dot = +856`
  - `mode = 1` (sign-inv): `fnv64 = 0x05a6e8ca29538325`, `dot_sum_all_8192 = -219136`, `tile0_dot = -28`, `warp0_dot = -856`
  - `mode = 2` (zero): `fnv64 = 0x0787d42eea122325`, `dot_sum_all_8192 = 0`, `tile0_dot = 0`, `warp0_dot = 0`
