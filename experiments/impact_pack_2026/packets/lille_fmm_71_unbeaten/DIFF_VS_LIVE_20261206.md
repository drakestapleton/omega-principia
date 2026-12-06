# Exact Diff vs Live Lille FMM Multiplication Table (`2026-12-06`)

- **Live Source Audited:** `https://fmm.univ-lille.fr/` (fetched `2026-12-06`, `5,426` cataloged `(a,b,c)` formats)
- **Audit Scope:** All 71 schemes listed in `lille_71_world_records.csv` (`46` over `Z_T = {-1, 0, +1}`, `25` over `Z[1/2]` at exact integer scale `64`)
- **Result:** **71 / 71 STRICTLY BEAT** the live `2026-12-06` Lille FMM table (**`0` lost, `0` tied, `-3,337` total multiplications saved**).

## Top-10 Flagship Improvements (Full 71 Rows in `lille_71_world_records.csv`)

| Canonical Format `(a,b,c)` | Live `2026-12-06` Rank | My New Rank `r` | Savings `Δr` | Coefficient Ring | Zenodo Archive DOI | Staged Witness |
|:---|---:|---:|---:|:---|:---|:---|
| `<15, 19, 29>` | `4835` | **`4687`** | **`-148`** | `Z[1/2]` (scale 64) | `10.5281/zenodo.24773093` | `WR_19x15x29_r4687_Zhalf.txt` |
| `<18, 19, 30>` | `5724` | **`5620`** | **`-104`** | `Z[1/2]` (scale 64) | `10.5281/zenodo.24773093` | Full pack in `upstream_submissions/lille_fmm/` |
| `<13, 15, 30>` | `3490` | **`3390`** | **`-100`** | `Z[1/2]` (scale 64) | `10.5281/zenodo.24773093` | Full pack in `upstream_submissions/lille_fmm/` |
| `<15, 19, 30>` | `4850` | **`4750`** | **`-100`** | `Z[1/2]` (scale 64) | `10.5281/zenodo.24773093` | Full pack in `upstream_submissions/lille_fmm/` |
| `<15, 20, 31>` | `5316` | **`5226`** | **`-90`** | `Z_T = {-1,0,+1}` | `10.5281/zenodo.24767259` | `WR_15x20x31_r5226_ZT.txt` |
| `<9, 16, 32>` | `2756` | **`2676`** | **`-80`** | `Z_T = {-1,0,+1}` | `10.5281/zenodo.24767972` | `WR_9x16x32_r2676_ZT.txt` |
| `<12, 19, 30>` | `3960` | **`3880`** | **`-80`** | `Z[1/2]` (scale 64) | `10.5281/zenodo.24773093` | Full pack in `upstream_submissions/lille_fmm/` |
| `<13, 15, 24>` | `2800` | **`2720`** | **`-80`** | `Z[1/2]` (scale 64) | `10.5281/zenodo.24773093` | Full pack in `upstream_submissions/lille_fmm/` |
| `<12, 13, 30>` | `2799` | **`2720`** | **`-79`** | `Z[1/2]` (scale 64) | `10.5281/zenodo.24772755` | Full pack in `upstream_submissions/lille_fmm/` |
| `<9, 16, 19>` | `1702` | **`1674`** | **`-28`** | `Z_T = {-1,0,+1}` | `10.5281/zenodo.24766898` | `WR_9x16x19_r1674_ZT.txt` |

## Independent Pure-OM-2 Exact Brent Verification (`verify_top_records.om`)

- **`<9, 16, 19: 1674>` over `Z_T = {-1, 0, +1}`:**
  - Verified all **`7,485,696`** exact integer Brent equations (`(9*16)*(16*19)*(9*19) = 144 * 304 * 171`): **`bad = 0`**.
  - 1-entry sign-flip tamper negative control (`u[0] -> -u[0]`): caught immediately with **`tamper_bad = 24`**.
  - Bit-exact `MacBook == Spark` SHA-256 parity confirmed.
