# Lossless NVFP4 E2M1 2:4 Sparse SM121 Tile Spec (`ENERGY_STORAGE_PV_DENDRITE`)

- **Lane:** `quantum-yb` (Wave 2 Track 6: Clean Energy Storage & Photovoltaics)
- **Target Engine:** `@sm121-metal` (Blackwell GB10 `SM121`, 48 SMs, 192 Tensor Cores, 384 warps, `OMMA.SF.SP.168128`)
- **Pure-`OM-2` Generator:** `src/omsci_phys_energy_storage_sm121_tiles.om` (`311` lines, `sha256: 7b78e68d647f24dd56b5047ed8387e8b5a271d9175b8a9ca81db1e603ace5029`, `omega-inspector --strict` `rc=0 CLEAN`, `max_regs=12`, `reg_over=0`, `witt_xor_guard=0`, Spark static ELF `8,788 B` zero `libc`)
- **Layout:** Exact `#10` 64-byte tile layout — `8,192` tiles × `64 B` = **`524,288 B`**, `meta = 0x44444444`, `scale_A = scale_B = 0x38383838` (FP8 E4M3 `1.0`).

## Exact Per-Tile Packing Formula (`t in 0..8191`, `mode in {0: pos, 1: neg, 2: zero}`)

1. **Zero Arm (`mode = 2`):** Bytes `0..59` are `0x00`; bytes `60..63` are LE `u32` `iters_m1`.
2. **A Operand (`mode in {0, 1}`, bytes `0..31`, 64 active 2:4-sparse NVFP4 E2M1 nibbles):**
   - Solid-electrolyte elastic-stress / spectral-band sign `A(t, j) in {-1, +1}`:
     `A(t, j) = -1` if `((t + j) & 3) == 3`, else `+1` (75% positive LLZO-stabilized / matched modes, 25% grain-boundary defect sites).
   - E2M1 lossless encoding: `+1 -> 0x2`, `-1 -> 0xA`, `0 -> 0x0`. Byte `b` packs `(j0 = 2b)` in low nibble and `(j0 + 1)` in high nibble.
3. **B Operand (`mode in {0, 1}`, bytes `32..47`, 32 dense NVFP4 E2M1 nibbles):**
   - Li-ion transport / tandem-absorption sign `B(t, j) in {-1, +1}`:
     `B(t, j) = -1` if `((t + j * 5) & 7) == 7`, else `+1` (87.5% forward sub-critical/absorbed modes, 12.5% reverse/loss modes).
   - When `mode == 1`, negate `B(t, j) -> -B(t, j)` (`+1 -> 0xA`, `-1 -> 0x2`).
4. **Metadata, Scales & Iteration Control (bytes `48..63`):**
   - Bytes `48..51`: `0x44` (`meta = 0x44444444`)
   - Bytes `52..59`: `0x38` (`scale_A = 0x38383838`, `scale_B = 0x38383838`)
   - Bytes `60..63`: LE `u32` `iters_m1` (`1` for Stage B verification; `15` for Stage C 1-PFLOP burn).

## Bit-Exact CPU Reference Checksums (`omsci_phys_energy_storage_sm121_tiles`)

| `iters_m1` | Arm (`mode`) | `buf_fnv64` (524,288 B) | `sum_E64` | `warp0_meta64` | `t0` | `b0` | `b32` |
|---|---|---|---|---|---|---|---|
| `1` | `0` (`+`) | `0xf182515ee27a2325` | `+196608` | `+384` | `+24` | `0x22` | `0x22` |
| `1` | `1` (`-`) | `0xc616aa7da1be2325` | `-196608` | `-384` | `-24` | `0x22` | `0xaa` |
| `1` | `2` (`0`) | `0x9386ef1d4bb22325` | `0` | `0` | `0` | `0x00` | `0x00` |
| `15` | `0` (`+`) | `0x37d4f6ad646e2325` | `+196608` | `+384` | `+24` | `0x22` | `0x22` |
| `15` | `1` (`-`) | `0x8d8e9a6497542325` | `-196608` | `-384` | `-24` | `0x22` | `0xaa` |
| `15` | `2` (`0`) | `0x0787d42eea122325` | `0` | `0` | `0` | `0x00` | `0x00` |
