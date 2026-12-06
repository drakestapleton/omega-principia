# Ready-to-Send Email Draft — Lille Fast Matrix Multiplication Table (`fmm.univ-lille.fr`)

> **STATUS: DRAFT ONLY — DO NOT AUTO-SEND.** Review and send manually from `drake@aienos.com`.

- **To:** Alexandre Sedoglavic (`alexandre.sedoglavic@univ-lille.fr`)
- **Subject:** 71 new exact matrix multiplication schemes over `Z_T = {-1,0,+1}` and `Z[1/2]` (verified vs live `fmm.univ-lille.fr`, Dec 6, 2026)
- **Attachments:** `lille_71_world_records.csv` + representative plain-ASCII schemes (`WR_9x16x19_r1674_ZT.txt`, `WR_9x16x32_r2676_ZT.txt`, `WR_15x20x31_r5226_ZT.txt`, `WR_19x15x29_r4687_Zhalf.txt`, full 71-scheme archive available at the linked Zenodo DOIs)

---

Dear Prof. Sedoglavic,

I am writing to submit 71 new exact matrix multiplication schemes (`46` over the ternary integers `Z_T = {-1, 0, +1}` and `25` over dyadic rationals `Z[1/2]` scaled to exact integers) that strictly improve the current `fmm.univ-lille.fr` table as verified today (`2026-12-06`), saving `3,337` multiplications in total across the 71 formats (`0` ties, `0` superseded).

Representative flagship improvements include:

- `<15, 19, 29>`: rank `4687` over `Z[1/2]` (live table: `4835`, `-148`; DOI `10.5281/zenodo.24773093`)
- `<18, 19, 30>`: rank `5620` over `Z[1/2]` (live table: `5724`, `-104`; DOI `10.5281/zenodo.24773093`)
- `<15, 20, 31>`: rank `5226` over `Z_T = {-1, 0, +1}` (live table: `5316`, `-90`; DOI `10.5281/zenodo.24767259`)
- `<9, 16, 32>`: rank `2676` over `Z_T = {-1, 0, +1}` (live table: `2756`, `-80`; DOI `10.5281/zenodo.24767972`)
- `<9, 16, 19>`: rank `1674` over `Z_T = {-1, 0, +1}` (live table: `1702`, `-28`; DOI `10.5281/zenodo.24766898`)

Each scheme is formatted as plain-ASCII rank-1 triads `(u, v, w)` and satisfies all exact integer Brent tensor equations with zero rounding error (for example, all `7,485,696` Brent equations of `<9, 16, 19: 1674>` verify identically to zero error in exact integer arithmetic).

The attached `lille_71_world_records.csv` lists all 71 `(a, b, c)` formats, live ranks, new ranks, coefficient rings, and permanent Zenodo archive DOIs. I am happy to convert the full 71-scheme bundle directly into Maple / `fmm.univ-lille.fr` JSON or `.m` format if that makes ingestion easier.

**Provenance note:** I am the sole human author; flip-graph search orchestration and packaging used AI coding assistants alongside my deterministic pure-Omega (`OM-2`) solvers, with every scheme verified mechanically against the exact integer Brent equations.

Thank you for maintaining the Lille FMM catalog.

Best regards,  
M. Drake Stapleton  
`drake@aienos.com`  
ORCID: `0009-0002-6890-7111`
