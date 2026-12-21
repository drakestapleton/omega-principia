# E16 Omega Inspector, Evidentia v2, OM-4, OM-3, OMSC01 & Zenodo Receipt

- **Paper:** `ym_su3_e16_canyon_shrink_ks_uv_ir`
- **Title:** Joint $SU(3)$ Yang-Mills Canyon Shrinkage: 4-Level Telescoping Kogut-Susskind CT-KP, Improved-Action UV Floors, and Depth-9 Makeenko-Migdal
- **Author:** M. Drake Stapleton (`ORCID 0009-0002-6890-7111`)
- **Zenodo LIVE:** `https://zenodo.org/records/25469542` (`DOI 10.5281/zenodo.25469542`, concept `10.5281/zenodo.25469541`, `HTTP 200`, `13` files, `12/12` `SHA256SUMS.txt` OK)
- **Scope:** `CPU_ONLY`, `clay_solved=0`, `as_to_0_open=1`, `ir_b147_open=1`, `ks_lam1e3_open=1`

## 1. Certifier (`ym_su3_e16_canyon_shrink_cert.om`)
- `omega-inspector scan --strict --json`: `CLEAN rc=0` (`functions=103`, `max_regs=50`, `reg_over=0`, `err11_ambig=0`, `zeon_retry_trap=0`)
- Mac ARM64 == Spark AArch64 bit-exact SHA-256: `6fd92f7bbe47dac08aefdc6f641c38ae1fd9afc3ebd1519892cf188bd0c15415` (`EXIT=0`, `ALL_YM_SU3_E16_CANYON_SHRINK_GATES_PASS=1`)
- **Pillar 1 (KS 4-level telescoping + exact `2^4` species-mixed `max_mix4_diff`):**
  - `671 + 544 + 80 + 1 = 1296`, `tele_exact=1`, exact E6 repro `906,511,127`
  - `m=0.01`: `lam_e16=984,768,627` (`+8.63%` over E6); beats E6 across `7/7` masses (`+4.53%` to `+10.37%`)
  - `Delta(infty,4e-4) >= 3.435597` (`+0.137360`), `Delta(infty,8e-4) >= 1.117968` (`+0.364339`, `+48.3%`), `lam=1e-3` open
- **Pillar 2 (UV all-`M` `D_bdry=504` improved actions, `M2_MASS=600000000000`):**
  - Wilson `k4=25, k2=26, ich=12`; LW Global `gam_hi=849,332,296,355, k4=21, k2=24, ich=11`; LW Bordered `k4=19, k2=21, ich=9` (exact E3/E9 parity)
  - Symanzik-`1/6` Global (`c_act=1`): `gam_hi=753,715,854,626, k4=19, k2=23, ich=10`
  - Iwasaki Global (`c_act=1`): `gam_hi=634,911,850,034, k4=16, k2=21, ich=8, saved28_lo=20.205877, gap14=2, gap6=10`
  - Scope note: radius-2 rectangle block couplings in `D_bdry=504` remain a separate RG step.
- **Pillar 3 (IR live `Z^4` Makeenko-Migdal Depth-9, `7,812,500` walks, `19,200` profiles, torus `38^4`):**
  - `off19_coll=0`, `off8_nc_coll=681`, `E18 < E16` at `5/5` betas (`1.43..1.47`)
  - `beta=1.46`: `r18=0.9986, E18=0.97357475` (`m_bar >= 0.001468`, `2.56x` E10)
  - `beta=1.47`: `r18=1.0096 < 1.0109, E18=1.18607251 < 1.18823175`, honestly OPEN (`closed=0`)
- Negative controls: `10/10` PASS (`NC6`: unstratified Iwasaki fails at `beta=16`).

## 2. Evidentia v2 (`OMEV02`), OM-4, OM-3, Binder & 3-Platform `OMSC01`
- `proofs/YmSu3E16CanyonShrinkKsUvIr.evp`: `10,907 B`, `d7219d7c89283bed10363ea8580203927daf804ee61ed7b719acc6afb38de7cd`
- `proofs/YmSu3E16CanyonShrinkKsUvIr.omev2`: `95,016 B`, `3b76439207338c9b1cf3557625f337bfa02995e1f7d5d99b7ee1d71f9ea3b094` (Mac == Spark bit-exact, `decls=93`, `69` theorems, `slab_merkle_root=b0ccca049a80ec6713c8c906c29d19820c1a7751d5b0f9171562933328a41f2d`, `axiom_mask=0`)
- `proofs/YmSu3E16CanyonShrinkKsUvIr.goals.txt`: `6,135 B`, `9f3f5480f294cafcefd7e1fcdbf678ca71c1ff968501a0d9b1c08178b3c7d664`
- Evidentia neg controls (Mac == Spark): `NegClaimB147Closes` (`kernel=76`), `NegClaimClaySolved` (`kernel=76`), `NegCircular` (`author=74`), 1-byte tamper (`rc=74`)
- OM-4: `.om4cap` (`2,115 B`, `bbcd6046b790db0a1a254be6b749250229564fb2681534ae99658083aefd3d7f`) `rc=0`; `.om4c` (`128 B`, `96e05788236ff7e1142d9b35e6c51599f0405f28457bab552d3bd41127a43cf8`, `fnv64=0x9784530ceeb397bb`) `rc=0`; 3 neg controls `rc=76,72,74`
- OM-3: `6/6` selftest `PASS rc=0`
- Binder: `CLEAN rc=0`, Mac == Spark `PASS rc=0`, tamper `rc=61`, extra-byte `rc=60`
- Witness (`7/7` gates, `6/6` neg controls): 3-platform bit-exact `paper/ym_su3_e16_canyon_shrink_ks_uv_ir.omp` (`672 B`, `386839b9d3afe10e20374682ac8cf399ae40330ffa9936bdcbfbba5e5887a1f2`, `omh08_x0=0x9654c4d302f86844`, `root_digest=0x2cc1236378b64aec`) across Mac ARM64, Spark AArch64, and Spark x86_64 (`target x86linux`).
- S9 Publisher: `CLEAN rc=0`, `PAPER_LINT: PASS` (`.tex` and `.zenodo.json`), `TECTONIC_RC=0`, `OVERFULL_HBOX=0` (2 balanced pages), Spark `PRINCIPIA_LAYOUT_PASS`, visually inspected via `read_file`.

## 3. Rule 24 Mutation Self-Check (`6/6` caught + runtime `M2b`)
- `M1`: flipped `NC4` SOS inequality in cert -> `rc=1`
- `M2`: zeroed `ret best` -> compile `error 6`
- `M2b`: zeroed `max_mix4_diff` return only -> runtime drift `lam_e16(0.01)=1,031,176,122` vs `984,768,627` (`sha=de7a81f0... != 6fd92f7b...`)
- `M3`: `NegClaimB147Closes.evp` -> Evidentia `rc=76`
- `M4`: 1-byte flip in `bundle.bin` header -> binder `rc=61`
- `M5`: 1-byte flip in `.omp` fed to S9 publisher -> `rc=62`
- `M6`: injected em dash into `.tex` -> `omsci_paper_lint` `rc=78`

## 4. Post-Release Zenodo Download Verification
- Downloaded all `13` files from `https://zenodo.org/api/records/25469542`
- `SHA256SUMS.txt`: `12/12 OK`
- `BIT_EXACT`: `.pdf`, `.tex`, `.omp`, `.evp`, `.omev2`
- Replayed downloaded `.omev2`: `OMEV02_KERNEL_V2_PASS profile=1 decls=93 axiom_mask=0`
- Verified downloaded `.omp`: `OMSC01_VERIFY: PASS omh08_x0=0x9654c4d302f86844 root_digest=0x2cc1236378b64aec`
