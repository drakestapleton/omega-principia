# Email Draft for `fmm.univ-lille.fr` (Alexandre Sedoglavic)

- **To:** `Alexandre.Sedoglavic@univ-lille.fr`
- **From:** `M. Drake Stapleton <drake@aienos.com>`
- **Subject:** `71 New Strict Bilinear Matrix Multiplication Rank Upper Bounds (47 Universal-Ring Z_T + 24 Exact Dyadic Z[1/2], up to -148 Mults)`
- **Attachment:** `stapleton-lille-fmm-2026-12.tar.gz`

---

Dear Prof. Sedoglavic,

I am writing to submit **71 deduplicated exact bilinear matrix multiplication schemes** that strictly improve the live December 2026 upper bounds in the University of Lille Fast Matrix Multiplication table (`https://fmm.univ-lille.fr/`).

Across all 71 formats, my schemes save **3,336 multiplications** relative to the live Lille table, cleanly separated by coefficient ring:

1. **47 Pure-Ternary Universal-Ring Schemes (`Z_T = {-1, 0, +1}`, `scale = 1`):**
   - Valid over **every commutative ring** (including $\mathbb{Z}$ and $\mathbb{F}_2$), with every entry of $U, V, W$ strictly in $\{-1, 0, +1\}$.
   - Highlights: `<15, 20, 31 : 5226>` (`-90` vs `5316`), `<9, 16, 32 : 2676>` (`-80` vs `2756`), `<18, 20, 31 : 6180>` (`-67` vs `6247`), `<7, 20, 31 : 2688>` (`-65` vs `2753`), `<7, 24, 31 : 3170>` (`-64` vs `3234`), `<9, 20, 32 : 3342>` (`-63` vs `3405`), `<15, 19, 20 : 3348>` (`-61` vs `3409`), `<15, 20, 32 : 5379>` (`-61` vs `5440`), `<16, 18, 19 : 3144>` (`-60` vs `3204`), plus the 4 newly added Paper #274 (`https://doi.org/10.5281/zenodo.24785485`) pure-`Z_T` schemes `<7, 24, 32 : 3307>`, `<11, 18, 25 : 2970>`, `<11, 18, 26 : 3081>`, and `<15, 19, 26 : 4383>` (`-39` mults combined).
2. **24 Exact Dyadic Schemes (`Z[1/2]`, `scale = 64`):**
   - Valid over every ring where $2$ is invertible ($\mathbb{Q}, \mathbb{R}, \mathbb{C}, \mathbb{F}_p$ for odd $p$).
   - Flagship highlights:
     - **`<15, 19, 29 : 4687>`** (`-148` vs live Lille `4835`, Paper #260, `https://doi.org/10.5281/zenodo.24773093`)
     - **`<18, 19, 30 : 5620>`** (`-120` vs `5740`, Paper #260, `https://doi.org/10.5281/zenodo.24773093`)
     - **`<13, 15, 30 : 3390>`** (`-100` vs `3490`, Paper #260, `https://doi.org/10.5281/zenodo.24773093`)
     - **`<15, 19, 30 : 4750>`** (`-100` vs `4850`, Paper #260, `https://doi.org/10.5281/zenodo.24773093`)
     - **`<12, 19, 30 : 3880>`** (`-80` vs `3960`, Paper #260, `https://doi.org/10.5281/zenodo.24773093`)
     - **`<13, 15, 24 : 2720>`** (`-80` vs `2800`, Paper #260, `https://doi.org/10.5281/zenodo.24773093`)
     - **`<12, 13, 30 : 2720>`** (`-79` vs `2799`, Paper #257, `https://doi.org/10.5281/zenodo.24772755`)
     - **`<12, 17, 19 : 2271>`** (`-77` vs `2348`, Paper #257, `https://doi.org/10.5281/zenodo.24772755`)

The attached archive (`stapleton-lille-fmm-2026-12.tar.gz`) contains:
1. `schemes_ZT/` (47 flat sparse integer witnesses over `{-1, 0, +1}`) and `schemes_Zhalf/` (24 flat sparse integer witnesses over `Z[1/2]` at `scale = 64`).
2. `export_to_lille_mpl.py`: A standalone zero-dependency converter from any flat witness in the archive to your exact Lille/Maple `TriadSet` `.mpl` tensor format, plus pre-exported flagship `.mpl.bz2` files in `maple_flagships/`.
3. `LILLE_CLEANROOM_VERIFY.log`: Full clean-room exact integer Brent-equation verification transcript confirming `bad = 0` across every tensor entry of all 71 schemes.
4. `lille_71_world_records.csv` and `LILLE_71_SUMMARY.md`: Complete table of live Lille baselines, new ranks, savings, coefficient rings, and archived Zenodo DOIs (OMSC01 Papers #175, #178–#181, #190, #253, #257, #260–#262, #274).

All constructions and accompanying Lean 4 structural theorems (zero `sorry`, zero `native_decide`) are archived under the Zenodo DOIs listed in `lille_71_world_records.csv` and at `https://github.com/drakestapleton/omega-principia`.

Best regards,

M. Drake Stapleton
ORCID: 0009-0002-6890-7111
drake@aienos.com
https://github.com/drakestapleton/omega-principia
