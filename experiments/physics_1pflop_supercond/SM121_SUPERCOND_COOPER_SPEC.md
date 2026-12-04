# Lossless NVFP4 E2M1 2:4 Sparse Hubbard $\eta$-Pairing & Flat-Band Cooper-Pair Tile Spec (Wave 2 Track 2)

- **Pure-OM-2 Reference Engine:** `src/omsci_phys_supercond_sm121_tiles.om` (`omega-inspector scan --strict` `rc=0 CLEAN`, `max_regs=15`, `reg_over=0`, zero C/gcc/Python/libc).
- **Buffer Geometry:** `8,192` tiles × `64 B` = `524,288 B` (`512 KiB`), exact match to `@sm121-metal` (#10).

## 1. Exact Lossless NVFP4 E2M1 Encoding

64 exact superconducting Cooper-pair modes (`32` bipartite Yang $\eta$-pairing checkerboard modes in `{-0.5, +0.5}` with $\|v\|^2 = 2$ + `32` Lieb/Creutz flat-band Compact Localized State plaquette rings in `{-1.0, 0.0, +1.0}` with $\|v\|^2 = 4$; total `norm2_x4_sum = 768`) map **100% losslessly** to NVFP4 E2M1 nibbles `{+1.0->0x2, +0.5->0x1, 0.0->0x0, -0.5->0x9, -1.0->0xA}` with `meta=0x44444444`, `scale=0x38`x8, bytes `60..63=iters_m1` (LE `u32`).

## 2. Bit-Exact CPU Reference Checksums (`iters_m1 = 1`)

| Arm (`mode`) | `fnv64` (524,288 B) | `dot_x4_sum` | `tile0_dot_x4` | `tile0_b0_7` | `tile0_b32_39` |
|---:|---|---:|---:|---|---|
| `0` (pos) | `0x23fa92491e14af25` | `+393216` | `+32` (`+8.0`) | `0x9191919199919991` | `0x9191919199919991` |
| `1` (sign-inv) | `0x3f8d9aa787eead25` | `-393216` | `-32` (`-8.0`) | `0x9191919199919991` | `0x1919191911191119` |
| `2` (zero) | `0x9386ef1d4bb22325` | `0` | `0` (`0.0`) | `0x0000000000000000` | `0x0000000000000000` |
