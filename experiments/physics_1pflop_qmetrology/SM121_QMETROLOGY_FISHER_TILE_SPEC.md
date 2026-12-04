# Lossless NVFP4 E2M1 2:4 Sparse Quantum-Metrology Spin-Squeezing Fisher-Matrix Tile Specification (Wave 4 Track W4-1)

- **Lane:** `gravity-causal` (Wave 4 Track W4-1: Quantum Metrology, Heisenberg Limit, Spin Squeezing & Dephasing Crossover)
- **Pure Seeded `OM-2` Reference Source:** `src/omsci_phys_qmetrology_sm121_tiles.om` (`sha256: 8224afa28cfe9733dcffecc298e9a1d07ac63f37d8029730cab3ba67dd236500`, `omega-inspector scan --strict --json`: `rc=0 CLEAN`, `max_regs=12`, `reg_over=0`, `witt_xor_guard=0`, `0` hazards)
- **Geometry / Payload:** `8,192 x 64 B = 524,288 B` (`OMMA.SF.SP.168128` 2:4 sparse NVFP4 E2M1, exact match to `@sm121-metal` #10)

## Exact 64-Byte Per-Tile Layout (`t in 0..8191`)
- **Bytes `0..31` (32 B = 64 nibbles, `R4..R11`):** Sparse Matrix `A` — 64 lossless NVFP4 E2M1 nibbles `q0 | (q1 << 4)` encoding `qm_a_entry(t, j) in {-1, +1}` (`+1 -> 0x2`, `-1 -> 0xA`, `0 -> 0x0`).
- **Bytes `32..47` (16 B = 32 nibbles, `R12..R15`):** Dense Matrix `B` — 32 lossless NVFP4 E2M1 nibbles encoding `qm_b_entry(t, j)` (sign-inverted on `mode=1`, zeroed on `mode=2`).
- **Bytes `48..51` (4 B, `R2`):** `0x44444444` (2:4 sparsity metadata).
- **Bytes `52..59` (8 B, `R3`/`R58`):** `0x38`×8 (exact unit E4M3 block scale `1.0`).
- **Bytes `60..63` (4 B):** Little-endian `u32 iters_m1`.

## Exact Spin-Squeezing Fisher-Score Formula (`t in 0..8191`, `j in 0..63`)
- Ensemble parameters from tile index `t`:
  - `ns = 2 + (t & 15)` (ensemble size $N \in [2, 17]$),
  - `ms = (t >> 4) & 3` (`0,1`: sub-SQL spin-squeezed/GHZ sector; `2,3`: SQL/dephasing sector),
  - `ph = (t >> 6) & 127`,
  - `sc = (j * ns) >> 2`, `bit = (j + ph + sc) & 1`.
- **`qm_a_entry(t, j)`:** If `ms >= 2`, flip `bit = 1 - bit`. Encode `+1` if `bit == 0`, else `-1`.
- **`qm_b_entry(t, j)` (`j = 0..31`):** Equals `qm_a_entry(t, j)` on the sub-SQL Heisenberg/squeezed sector (`ms < 2`, full dot `+32`), and equals `-qm_a_entry(t, j)` when `ms >= 2` (SQL/dephased sector) AND `(j & 3) == 2` (`dot = +16`). Total across all `8,192` tiles: `4096*32 + 4096*16 = +196,608`; `warp0` (`t=0..31`, all `ms < 2`): `32*32 = +1024`.

## Verified Bit-Exact CPU Reference Checksums (MacBook `a64macos` Pure `OM-2`)
- **`iters_m1 = 1`:**
  - `mode = 0` (pos): `fnv64 = 0xfc1fdc61889a2325`, `dot_sum_all_8192 = +196608`, `tile0_dot = +32`, `warp0_dot = +1024`, `t0_b0 = 0xa2`, `t0_b32 = 0xa2`
  - `mode = 1` (sign-inv): `fnv64 = 0x9d272f858cf42325`, `dot_sum_all_8192 = -196608`, `tile0_dot = -32`, `warp0_dot = -1024`, `t0_b0 = 0xa2`, `t0_b32 = 0x2a`
  - `mode = 2` (zero): `fnv64 = 0x9386ef1d4bb22325`, `dot_sum_all_8192 = 0`, `tile0_dot = 0`, `warp0_dot = 0`, `t0_b0 = 0x00`, `t0_b32 = 0x00`
- **`iters_m1 = 15`:**
  - `mode = 0` (pos): `fnv64 = 0x258630121d292325`, `dot_sum_all_8192 = +196608`, `tile0_dot = +32`, `warp0_dot = +1024`, `t0_b0 = 0xa2`, `t0_b32 = 0xa2`
  - `mode = 1` (sign-inv): `fnv64 = 0x3bb78efa6d292325`, `dot_sum_all_8192 = -196608`, `tile0_dot = -32`, `warp0_dot = -1024`, `t0_b0 = 0xa2`, `t0_b32 = 0x2a`
  - `mode = 2` (zero): `fnv64 = 0x0787d42eea122325`, `dot_sum_all_8192 = 0`, `tile0_dot = 0`, `warp0_dot = 0`, `t0_b0 = 0x00`, `t0_b32 = 0x00`
