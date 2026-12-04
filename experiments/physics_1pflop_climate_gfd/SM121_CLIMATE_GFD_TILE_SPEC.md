# Lossless NVFP4 E2M1 2:4 Sparse Planetary Climate & Geophysical Fluid Dynamics Tile Specification (Wave 2 Track 3)

- **Lane:** `gravity-causal` (Wave 2 Track 3: Planetary Climate & GFD)
- **Pure Seeded `OM-2` Reference Source:** `src/omsci_phys_climate_gfd_sm121_tiles.om` (`omega-inspector scan --strict --json`: `rc=0 CLEAN`, `max_regs=12`, `reg_over=0`, `0` hazards)
- **Geometry / Payload:** `8,192 x 64 B = 524,288 B` (`OMMA.SF.SP.168128` 2:4 sparse NVFP4 E2M1, exact match to `@sm121-metal` #10)

## Exact 64-Byte Per-Tile Layout (`t in 0..8191`)
- **Bytes `0..31` (32 B = 64 nibbles, `R4..R11`):** Sparse Matrix `A` — 64 lossless NVFP4 E2M1 nibbles `q0 | (q1 << 4)` encoding `gfd_a_entry(t, j) in {-1, +1}` (`+1 -> 0x2`, `-1 -> 0xA`, `0 -> 0x0`).
- **Bytes `32..47` (16 B = 32 nibbles, `R12..R15`):** Dense Matrix `B` — 32 lossless NVFP4 E2M1 nibbles encoding `gfd_b_entry(t, j)` (sign-inverted on `mode=1`, zeroed on `mode=2`).
- **Bytes `48..51` (4 B, `R2`):** `0x44444444` (2:4 sparsity metadata).
- **Bytes `52..59` (8 B, `R3`/`R58`):** `0x38`×8 (exact unit E4M3 block scale `1.0`).
- **Bytes `60..63` (4 B):** Little-endian `u32 iters_m1`.

## Exact Climate GFD Physics Formula (`t in 0..8191`, `j in 0..63`)
- Exact Phillips 2-layer baroclinic discriminant $\Delta_{\mathrm{Ph}}/4 = \beta^2 F^2 + K^4(K^4 - 4 F^2) u^2$:
  - `shift = (t >> 2) & 15`, `beta = 1 + ((t >> 6) & 3)`, `u = 1 + ((t >> 8) & 3)`,
  - `k2 = 1 + ((j + shift) & 3)`, `fv = 1 + (((j >> 2) + (shift >> 2)) & 3)`, `par = (k2 + fv) & 1`.
- **`gfd_a_entry(t, j)`:** Unstable baroclinic modes ($\Delta_{\mathrm{Ph}} < 0$) encode `(-1)^(par+1)`, stable modes ($\Delta_{\mathrm{Ph}} \ge 0$) encode `(-1)^par`.
- **`gfd_b_entry(t, j)` (`j = 0..31`):** Equals `-gfd_a_entry(t, j)` strictly on baroclinically unstable modes ($\Delta_{\mathrm{Ph}} < 0$) with `(j & 3) == 1`, and `gfd_a_entry(t, j)` otherwise.

## Verified Bit-Exact CPU Reference Checksums (MacBook `a64macos` Pure `OM-2`)
- **`iters_m1 = 1`:**
  - `mode = 0` (pos): `fnv64 = 0x32643836b4212b25`, `dot_sum_all_8192 = +174080`, `tile0_dot = +20`, `warp0_dot = +640`, `t0_b0 = 0xaa`, `t0_b32 = 0xaa`
  - `mode = 1` (sign-inv): `fnv64 = 0x3d3636a131862b25`, `dot_sum_all_8192 = -174080`, `tile0_dot = -20`, `warp0_dot = -640`, `t0_b0 = 0xaa`, `t0_b32 = 0x22`
  - `mode = 2` (zero): `fnv64 = 0x9386ef1d4bb22325`, `dot_sum_all_8192 = 0`, `tile0_dot = 0`, `warp0_dot = 0`, `t0_b0 = 0x00`, `t0_b32 = 0x00`
- **`iters_m1 = 15`:**
  - `mode = 0` (pos): `fnv64 = 0xaafccde1fc553325`, `dot_sum_all_8192 = +174080`, `tile0_dot = +20`, `warp0_dot = +640`
  - `mode = 1` (sign-inv): `fnv64 = 0xbcda6553cbcf8325`, `dot_sum_all_8192 = -174080`, `tile0_dot = -20`, `warp0_dot = -640`
  - `mode = 2` (zero): `fnv64 = 0x0787d42eea122325`, `dot_sum_all_8192 = 0`, `tile0_dot = 0`, `warp0_dot = 0`
