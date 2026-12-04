# Lossless NVFP4 E2M1 2:4 Sparse Clean Fusion MHD Grad–Shafranov & Boozer Quasisymmetry Tile Specification (Wave 2 Track 1)

- **Lane:** `gravity-causal` (Wave 2 Track 1: Clean Fusion Energy)
- **Pure Seeded `OM-2` Reference Source:** `src/omsci_phys_fusion_mhd_sm121_tiles.om` (`omega-inspector scan --strict --json`: `rc=0 CLEAN`, `max_regs=12`, `reg_over=0`, `0` hazards)
- **Geometry / Payload:** `8,192 x 64 B = 524,288 B` (`OMMA.SF.SP.168128` 2:4 sparse NVFP4 E2M1, exact match to `@sm121-metal` #10)

## Exact 64-Byte Per-Tile Layout (`t in 0..8191`)
- **Bytes `0..31` (32 B = 64 nibbles, `R4..R11`):** Sparse Matrix `A` — 64 lossless NVFP4 E2M1 nibbles `q0 | (q1 << 4)` encoding `mhd_a_entry(t, j) in {-1, +1}` (`+1 -> 0x2`, `-1 -> 0xA`, `0 -> 0x0`).
- **Bytes `32..47` (16 B = 32 nibbles, `R12..R15`):** Dense Matrix `B` — 32 lossless NVFP4 E2M1 nibbles encoding `mhd_b_entry(t, j)` (sign-inverted on `mode=1`, zeroed on `mode=2`).
- **Bytes `48..51` (4 B, `R2`):** `0x44444444` (2:4 sparsity metadata).
- **Bytes `52..59` (8 B, `R3`/`R58`):** `0x38`×8 (exact unit E4M3 block scale `1.0`).
- **Bytes `60..63` (4 B):** Little-endian `u32 iters_m1`.

## Exact Fusion MHD Physics Formula (`t in 0..8191`, `j in 0..63`)
- Exact Double-Null D-Shaped Tokamak Equilibrium at $(R_a = 5, R_X = 3, Z_X = 4, k = 1)$:
  $$\psi(R, Z) = 2 (R^2 - 9)\big(16(R^2 - 41) + 32 Z^2\big), \qquad \psi(5, 0) = -8192, \quad \psi(3, \pm 4) = 0.$$
- `shift = (t >> 2) & 15` (4-thread K-group aligned flux-surface grid shift), `qs_n = (t >> 6) & 3` (Boozer helical mode $N \in \{0, 1, 2, 3\}$ with $M = 1$).
- `r_u = 1 + ((j + shift) & 7)`, `z_u = (((j >> 3) + (shift >> 1)) & 7) - 3`, `hel = (r_u + qs_n * z_u) & 1`.
- **`mhd_a_entry(t, j)`:** Confined plasma core ($\psi < 0$) encodes `(-1)^(hel+1)`, scrape-off layer ($\psi \ge 0$) encodes `(-1)^hel`.
- **`mhd_b_entry(t, j)` (`j = 0..31`):** Equals `-mhd_a_entry(t, j)` strictly on scrape-off-layer points ($\psi > 0$) with `(j & 3) == 3`, and `mhd_a_entry(t, j)` otherwise.

## Verified Bit-Exact CPU Reference Checksums (MacBook `a64macos` Pure `OM-2`)
- **`iters_m1 = 1`:**
  - `mode = 0` (pos): `fnv64 = 0x1115b8d884038325`, `dot_sum_all_8192 = +178176`, `tile0_dot = +24`, `warp0_dot = +736`, `t0_b0 = 0x2a`, `t0_b32 = 0x2a`
  - `mode = 1` (sign-inv): `fnv64 = 0xe92fcc937fbf0325`, `dot_sum_all_8192 = -178176`, `tile0_dot = -24`, `warp0_dot = -736`, `t0_b0 = 0x2a`, `t0_b32 = 0xa2`
  - `mode = 2` (zero): `fnv64 = 0x9386ef1d4bb22325`, `dot_sum_all_8192 = 0`, `tile0_dot = 0`, `warp0_dot = 0`, `t0_b0 = 0x00`, `t0_b32 = 0x00`
- **`iters_m1 = 15`:**
  - `mode = 0` (pos): `fnv64 = 0x8983598baa229325`, `dot_sum_all_8192 = +178176`, `tile0_dot = +24`, `warp0_dot = +736`
  - `mode = 1` (sign-inv): `fnv64 = 0xb7ada6f274e35325`, `dot_sum_all_8192 = -178176`, `tile0_dot = -24`, `warp0_dot = -736`
  - `mode = 2` (zero): `fnv64 = 0x0787d42eea122325`, `dot_sum_all_8192 = 0`, `tile0_dot = 0`, `warp0_dot = 0`
