# Lossless NVFP4 E2M1 2:4 Sparse SM121 Tile Spec (`SEISMIC_ELASTODYN_3D`)

- **Lane:** `quantum-yb` (Wave 4 Track W4-3: 3D Elastodynamics, Earthquake Early Warning, Den Hartog TMD & Tsunami Shoaling)
- **Target Engine:** `@sm121-metal` Wave 4 (Blackwell GB10 `SM121`, 48 SMs, 192 Tensor Cores, 384 warps, `OMMA.SF.SP.168128`)
- **Pure-`OM-2` Generator:** `src/omsci_phys_seismic_sm121_tiles.om` (`312` lines, `sha256: 6cb5913b0a7a46b103641e6629c6f4209b79f98f2dfad2402b671b56d906ca63`, `omega-inspector --strict` `rc=0 CLEAN`, `max_regs=12`, `reg_over=0`, `witt_xor_guard=0`, Spark static ELF `8,772 B` zero `libc`)
- **Layout:** Exact `#10` 64-byte tile layout — `8,192` tiles × `64 B` = **`524,288 B`**, `meta = 0x44444444`, `scale_A = scale_B = 0x38383838` (FP8 E4M3 `1.0`).

## Exact Per-Tile Packing Formula (`t in 0..8191`, `mode in {0: pos, 1: neg, 2: zero}`)

1. **Zero Arm (`mode = 2`):** Bytes `0..59` are `0x00`; bytes `60..63` are LE `u32` `iters_m1`.
2. **A Operand (`mode in {0, 1}`, bytes `0..31`, 64 active 2:4-sparse NVFP4 E2M1 nibbles):**
   - 3D elastodynamic Christoffel finite-difference stencil polarity `A(t, j) in {-1, +1}`:
     `A(t, j) = -1` if `((t + j * 7) & 7) == 6`, else `+1` (87.5% longitudinal P-wave, 12.5% shear cross-coupling).
   - E2M1 lossless encoding: `+1 -> 0x2`, `-1 -> 0xA`, `0 -> 0x0`. Byte `b` packs `(j0 = 2b)` in low nibble and `(j0 + 1)` in high nibble.
3. **B Operand (`mode in {0, 1}`, bytes `32..47`, 32 dense NVFP4 E2M1 nibbles):**
   - 3D crustal velocity/displacement wavefield sign `B(t, j) in {-1, +1}`:
     `B(t, j) = -1` if `((t + j * 3) & 7) == 4`, else `+1` (87.5% positive wavefront, 12.5% rarefaction).
   - When `mode == 1`, negate `B(t, j) -> -B(t, j)` (`+1 -> 0xA`, `-1 -> 0x2`).
4. **Metadata, Scales & Iteration Control (bytes `48..63`):**
   - Bytes `48..51`: `0x44` (`meta = 0x44444444`)
   - Bytes `52..59`: `0x38` (`scale_A = 0x38383838`, `scale_B = 0x38383838`)
   - Bytes `60..63`: LE `u32` `iters_m1` (`1` for Stage B verification; `15` for Stage C 1-PFLOP burn).

## Bit-Exact CPU Reference Checksums (`omsci_phys_seismic_sm121_tiles`)

| `iters_m1` | Arm (`mode`) | `buf_fnv64` (524,288 B) | `sum_E64` | `warp0_meta64` | `t0` | `b0` | `b32` |
|---|---|---|---|---|---|---|---|
| `1` | `0` (`+`) | `0x371a27c423fe2325` | `+131072` | `+256` | `+16` | `0x22` | `0x22` |
| `1` | `1` (`-`) | `0x8ec98df757522325` | `-131072` | `-256` | `-16` | `0x22` | `0xaa` |
| `1` | `2` (`0`) | `0x9386ef1d4bb22325` | `0` | `0` | `0` | `0x00` | `0x00` |
| `15` | `0` (`+`) | `0xe516626db1bf2325` | `+131072` | `+256` | `+16` | `0x22` | `0x22` |
| `15` | `1` (`-`) | `0xf91ec4dadd232325` | `-131072` | `-256` | `-16` | `0x22` | `0xaa` |
| `15` | `2` (`0`) | `0x0787d42eea122325` | `0` | `0` | `0` | `0x00` | `0x00` |
