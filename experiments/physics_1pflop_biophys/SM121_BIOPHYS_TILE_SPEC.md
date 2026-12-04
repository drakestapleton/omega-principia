# Lossless NVFP4 E2M1 2:4 Sparse Biomolecular Dill HP-Lattice Contact-Hamiltonian & Excitable-Media Tile Specification (Wave 2 Track 4)

- **Lane:** `adhm-pde` (Wave 2 Track 4: Mathematical Biophysics, Cardiac Excitable Media & Epidemic Control PDEs)
- **Pure Seeded `OM-2` Reference Source:** `src/omsci_phys_biophys_sm121_tiles.om` (`omega-inspector scan --strict --json`: `rc=0 CLEAN`, `max_regs=12`, `reg_over=0`, `0` hazards)
- **Geometry / Payload:** `8,192 x 64 B = 524,288 B` (`OMMA.SF.SP.168128` 2:4 sparse NVFP4 E2M1, exact match to `@sm121-metal` #10)

## Exact 64-Byte Per-Tile Layout (`t in 0..8191`)
- **Bytes `0..31` (32 B = 64 nibbles, `R4..R11`):** Sparse Matrix `A` — 64 lossless NVFP4 E2M1 nibbles `q0 | (q1 << 4)` encoding `biophys_a_entry(t, j) in {-1, +1}` (`+1 -> 0x2`, `-1 -> 0xA`, `0 -> 0x0`).
- **Bytes `32..47` (16 B = 32 nibbles, `R12..R15`):** Dense Matrix `B` — 32 lossless NVFP4 E2M1 nibbles encoding `biophys_b_entry(t, j)` (sign-inverted on `mode=1`, zeroed on `mode=2`).
- **Bytes `48..51` (4 B, `R2`):** `0x44444444` (2:4 sparsity metadata).
- **Bytes `52..59` (8 B, `R3`/`R58`):** `0x38`×8 (exact unit E4M3 block scale `1.0`).
- **Bytes `60..63` (4 B):** Little-endian `u32 iters_m1`.

## Exact Biomolecular HP-Lattice Contact-Hamiltonian Formula (`t in 0..8191`, `j in 0..63`)
- Exact 8-residue Dill HP-Lattice native sequence `H-H-P-H-H-P-H-H` (`hp_is_h(i) = 0` for `i in {2, 5}`, `1` otherwise), self-avoiding native fold `(0,0),(0,1),(0,2),(1,2),(1,1),(2,1),(2,0),(1,0)` with exact hydrophobic core contact energy $E_{\mathrm{native}} = -3$ vs unfolded coil $E_{\mathrm{coil}} = 0$.
- `shift = (t >> 2) & 15` (4-thread K-group aligned residue/contact rotation), `strain = (t >> 6) & 3` (4-variant fold/epidemic regime index).
- `r = ((j & 7) + shift) & 7`, `c = ((j >> 3) + (shift >> 1)) & 7`, `hr = hp_is_h(r)`, `hc = hp_is_h(c)`, `par = (r + c + strain) & 1`.
- **`biophys_a_entry(t, j)`:** Hydrophobic-hydrophobic pairs (`hr * hc == 1`) encode `(-1)^par`; polar/solvent pairs (`hr * hc == 0`) encode `(-1)^(par + 1)`.
- **`biophys_b_entry(t, j)` (`j = 0..31`):** Stabilizes all hydrophobic-hydrophobic pairs (`+biophys_a_entry(t, j)`) and flips sign (`-biophys_a_entry(t, j)`) strictly on solvent-exposed polar mismatch sites (`hr * hc == 0 && (j & 3) == 3`).

## Verified Bit-Exact CPU Reference Checksums (MacBook `a64macos` Pure `OM-2`)
- **`iters_m1 = 1`:**
  - `mode = 0` (pos): `fnv64 = 0x87e68cc408ee4325`, `dot_sum_all_8192 = +204800`, `tile0_dot = +28`, `warp0_dot = +768`, `t0_b0 = 0xa2`, `t0_b32 = 0xa2`
  - `mode = 1` (sign-inv): `fnv64 = 0xa4629ea134494325`, `dot_sum_all_8192 = -204800`, `tile0_dot = -28`, `warp0_dot = -768`, `t0_b0 = 0xa2`, `t0_b32 = 0x2a`
  - `mode = 2` (zero): `fnv64 = 0x9386ef1d4bb22325`, `dot_sum_all_8192 = 0`, `tile0_dot = 0`, `warp0_dot = 0`, `t0_b0 = 0x00`, `t0_b32 = 0x00`
- **`iters_m1 = 15`:**
  - `mode = 0` (pos): `fnv64 = 0xec32aa33d8f74325`, `dot_sum_all_8192 = +204800`, `tile0_dot = +28`, `warp0_dot = +768`
  - `mode = 1` (sign-inv): `fnv64 = 0x26510b8ca7d8c325`, `dot_sum_all_8192 = -204800`, `tile0_dot = -28`, `warp0_dot = -768`
  - `mode = 2` (zero): `fnv64 = 0x0787d42eea122325`, `dot_sum_all_8192 = 0`, `tile0_dot = 0`, `warp0_dot = 0`
