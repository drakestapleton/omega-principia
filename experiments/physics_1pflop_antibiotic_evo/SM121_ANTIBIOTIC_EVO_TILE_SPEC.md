# Lossless NVFP4 E2M1 2:4 Sparse Multi-Drug Collateral-Sensitivity & Adaptive Containment Tile Specification (Wave 3 Track W3-4)

- **Lane:** `adhm-pde` (Wave 3 Track W3-4: Antibiotic-Resistance Suppression, Collateral-Sensitivity Cycling & Adaptive Cancer Containment)
- **Pure Seeded `OM-2` Reference Source:** `src/omsci_phys_antibiotic_evo_sm121_tiles.om` (`omega-inspector scan --strict --json`: `rc=0 CLEAN`, `max_regs=12`, `reg_over=0`, `0` hazards)
- **Geometry / Payload:** `8,192 x 64 B = 524,288 B` (`OMMA.SF.SP.168128` 2:4 sparse NVFP4 E2M1, exact match to `@sm121-metal` #10)

## Exact 64-Byte Per-Tile Layout (`t in 0..8191`)
- **Bytes `0..31` (32 B = 64 nibbles, `R4..R11`):** Sparse Matrix `A` — 64 lossless NVFP4 E2M1 nibbles `q0 | (q1 << 4)` encoding `evo_a_entry(t, j) in {-1, +1}` (`+1 -> 0x2`, `-1 -> 0xA`, `0 -> 0x0`).
- **Bytes `32..47` (16 B = 32 nibbles, `R12..R15`):** Dense Matrix `B` — 32 lossless NVFP4 E2M1 nibbles encoding `evo_b_entry(t, j)` (sign-inverted on `mode=1`, zeroed on `mode=2`).
- **Bytes `48..51` (4 B, `R2`):** `0x44444444` (2:4 sparsity metadata).
- **Bytes `52..59` (8 B, `R3`/`R58`):** `0x38`×8 (exact unit E4M3 block scale `1.0`).
- **Bytes `60..63` (4 B):** Little-endian `u32 iters_m1`.

## Exact Multi-Drug Fitness-Landscape Formula (`t in 0..8191`, `j in 0..63`)
- `shift = (t >> 2) & 15` (4-thread K-group aligned genotype/drug rotation), `regime = (t >> 6) & 3` (4-regime cycling/adaptive phase).
- `g = ((j & 7) + shift) & 7` (3-bit mutation hypercube genotype), `d = ((j >> 3) + (shift >> 1)) & 7` (drug-protocol phase), `act = (((g + 3 * d) % 5) != 4 ? 1 : 0)` (collateral-sensitivity active mask), `par = (g + d + regime) & 1`.
- **`evo_a_entry(t, j)`:** Collateral-sensitivity active sites (`act == 1`) encode `(-1)^par`; cross-resistant escape loci (`act == 0`) encode `(-1)^(par + 1)`.
- **`evo_b_entry(t, j)` (`j = 0..31`):** Aligned `+evo_a_entry(t, j)` on collateral-kill sites and flips sign (`-evo_a_entry(t, j)`) strictly on cross-resistant escape loci (`act == 0 && (j & 3) == 3`).

## Verified Bit-Exact CPU Reference Checksums (MacBook `a64macos` Pure `OM-2`)
- **`iters_m1 = 1`:**
  - `mode = 0` (pos): `fnv64 = 0xe5416af358ad6325`, `dot_sum_all_8192 = +237568`, `tile0_dot = +30`, `warp0_dot = +904`, `t0_b0 = 0xa2`, `t0_b32 = 0xa2`
  - `mode = 1` (sign-inv): `fnv64 = 0x08af93aacf92a325`, `dot_sum_all_8192 = -237568`, `tile0_dot = -30`, `warp0_dot = -904`, `t0_b0 = 0xa2`, `t0_b32 = 0x2a`
  - `mode = 2` (zero): `fnv64 = 0x9386ef1d4bb22325`, `dot_sum_all_8192 = 0`, `tile0_dot = 0`, `warp0_dot = 0`, `t0_b0 = 0x00`, `t0_b32 = 0x00`
- **`iters_m1 = 15`:**
  - `mode = 0` (pos): `fnv64 = 0x8caaaee4fd7be325`, `dot_sum_all_8192 = +237568`, `tile0_dot = +30`, `warp0_dot = +904`
  - `mode = 1` (sign-inv): `fnv64 = 0x7b81466e97902325`, `dot_sum_all_8192 = -237568`, `tile0_dot = -30`, `warp0_dot = -904`
  - `mode = 2` (zero): `fnv64 = 0x0787d42eea122325`, `dot_sum_all_8192 = 0`, `tile0_dot = 0`, `warp0_dot = 0`
