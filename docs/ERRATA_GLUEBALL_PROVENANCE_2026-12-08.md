# Errata and Provenance Audit: Older 4D $\mathrm{SU}(3)$ Monte Carlo Glueball and String-Tension Papers

- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`, AIEN / Omega Principia)
- **Date:** 2026-12-08 (UTC)
- **Trigger:** Independent external adversarial audit in PR #2 (`drakestapleton/omega-principia#2`, audited at commit `491df164ab4a2274e609d1b75028549e35b43b48`), followed by my own line-by-line source, manuscript, and physics audit at commit `5ac2f5af`.
- **Scope:** All earlier empirical Monte Carlo (MC) 4D $\mathrm{SU}(3)$ glueball, static-potential, string-tension, center-vortex, monopole, flux-tube, and equation-of-state papers in this repository (**Class B**), explicitly separated from the Lean 4 + Mathlib analytical Yang–Mills mass-gap and Balaban UV closure modules (**Class A**, Modules #1–#57).
- **Policy:** Historical published PDFs, Zenodo deposits, and old receipts are preserved untouched as historical records. This erratum overrides their empirical claims where defects are confirmed below; I make no excuses for confirmed flaws.

---

## 1. Executive Summary of Confirmed Defects

Every single defect raised by the external auditor in PR #2 regarding the older Monte Carlo glueball and string-tension corpus is **CONFIRMED**, and my line-by-line source audit uncovered **five additional internal discrepancies** (an APE backward-staple gauge-covariance bug in `src/su3_glueball_corr.om`, an operator-basis misdescription in Paper #418, a misattributed Sommer scale $r_0/a$ in `src/su3_glueball_mass_fit.om`, an unattributed/non-existent Paper #407 $t_0/a^2$ value at $\beta=6.20$, and a synthesis misquote of Paper #418 in Paper #431):

| # | Defect Category | Verdict | Exact Source / Manuscript Citations |
|---|---|---|---|
| 1 | `src/su3_glueball_corr.om` printed `status=PASS` unconditionally even when every $0^{++}$ channel was pure `NOISE`, omitted `seed` and total `sweeps` from `META`, and had a non-gauge-covariant backward spatial APE staple bug (`stepC s L nu 0`). | **CONFIRMED & FIXED** | Pre-fix (commit `5ac2f5af`) `src/su3_glueball_corr.om:54-63, 79, 1312, 1788, 1827-1843, 1887-1901`; post-fix lines `56-77, 93-94, 1328, 1800-1819, 1897-2132` (hardened in this commit; see §2 & §6). |
| 2 | Paper #418 configuration-count contradiction (`6,400` total incl. finite-$T$ vs `6,600` zero-$T$ excl. finite-$T$), plus operator-basis misdescription (`{2,5,9,14}` vs `{2,6}` $\times$ `{1x1, 2x2}`), misattributed $r_0/a$ and $t_0/a^2(6.20)$, missing error bars, hardcoded-literal `OMSC01` capsule, and synthesis misquote (`1.44`). | **CONFIRMED** | `src/su3_glueball_mass_fit.om:10-18, 119-164`; `src/omsci_su3_glueball_mass_canyon.om:35-37, 306-390`; `src/su3_glueball_mass_canyon.om:121, 1238-1246, 2321, 2374`; `paper/su3_glueball_mass_canyon.tex:13, 17, 28, 35-40, 48`; `paper/su3_middle_canyon_unified_synthesis.tex:44`. |
| 3 | Zero raw MC engine logs, PRNG seeds, or sweep transcripts committed for Paper #418 or the other older Middle-Canyon MC papers (#352, #355, #376, #389, #395, #400, #401, #406, #407, #409, #413, #416, #418). | **CONFIRMED** | `git log --stat -- src/su3_glueball* paper/su3_glueball*` (`4e3326ee`, `87e42c62`, `552d7588`); `receipts/omega_inspector_su3_glueball_mass_canyon_checks.md:1-57`; `receipts/omega_inspector_su3_static_potential_casimir_checks.md:1-51`. |
| 4a | **Physics Red Flag 1 — Tiny physical box sizes ($0.68\text{--}0.93\,\mathrm{fm}$) presented as continuum/asymptotic physics.** | **CONFIRMED** | `paper/su3_glueball_mass_canyon.tex:13, 39-40, 48`; `paper/su3_static_potential_casimir.tex:13, 40-43, 51`; `paper/su3_wilson_flow_topology.tex:70` (self-contradiction); `paper/su3_dmcg_center_dominance.tex:45`; `paper/su3_kstring_casimir_nality.tex:48-51`. |
| 4b | **Physics Red Flag 2 — Mutually inconsistent $a^2\sigma(\beta=6.00)$ values spanning `0.0461` to `0.0972` ($>2.1\times$ spread) across repo papers vs literature $\approx 0.047$.** | **CONFIRMED** | `paper/su3_dmcg_center_dominance.tex:45` (`0.0461`); `paper/yang_mills_su3_gb10_sm121_ozaki_scaling.tex:72,78` (`0.0513`, `0.0681`); `paper/su3_static_potential_casimir.tex:40-41,51` (`0.0629`, `0.0576`, mis-cited `0.0513`); `paper/yang_mills_su3_highstats_12op_gevp_scaling.tex:43` (`0.0669`); `receipts/su3_wave2_gevp16_b600_400cfg.txt:105,109` (`0.0781`, `0.0669`); `paper/su3_thooft_vortex_string_tension.tex:13,40,53` (`0.0863`, `0.0972`, `0.110`). |
| 4c | **Physics Red Flag 3 — Short-distance Wilson loops and Creutz ratios dominated by the $1/R$ Coulomb term (73.6% Coulomb at $R=2$, 48.1% at $R=3$, 31.7% at $R=4$) and unplateaued finite-$T$ ($T=1\text{--}3$) bias.** | **CONFIRMED** | `paper/su3_static_potential_casimir.tex:37-43, 53, 73-77`; `src/su3_potential_casimir_fit.om:382-476, 518-540`; `paper/su3_kstring_casimir_nality.tex:29, 48-51, 61`; `paper/yang_mills_su3_highstats_12op_gevp_scaling.tex:39-44`; `paper/su3_glueball_mass_canyon.tex:52, 62-67`; `src/su3_glueball_mass_canyon.om:2050-2059`. |
| 4d | **Physics Red Flag 4 — "Strict monotonicity" and "clean" physical effects claimed on $0.02\sigma\text{--}1.0\sigma$ differences (including $\sim 0.1\text{--}0.2\sigma$ noise) and sealed as bare-integer Lean 4 `decide` theorems with all error bars stripped.** | **CONFIRMED** | `paper/su3_glueball_mass_canyon.tex:13, 36-40, 48, 50, 52, 66-67`; `proofs/SU3GlueballMassCanyonLaw.lean:234-297`; `src/omsci_su3_glueball_mass_canyon.om:366-375`; `paper/su3_thooft_vortex_string_tension.tex:13, 38-41, 55`; `paper/su3_eos_trace_anomaly.tex:13, 52, 67-68`; `paper/su3_flux_tube_string_widening.tex:13, 38-41, 53`; `paper/su3_static_potential_casimir.tex:68-69`. |

---

## 2. Engine Audit: `src/su3_glueball_corr.om`

### 2.1 What Actually Worked
The external auditor confirmed (PR #2 Finding #3) that the Cabibbo–Marinari 3-subgroup heatbath + overrelaxation kernel in `src/su3_glueball_corr.om` compiles cleanly (under `aarch64` / `a64macos` `omc`), passes its self-test, and reproduces literature 4D $\mathrm{SU}(3)$ Wilson-action spatial plaquettes at $L=8$ ($\beta=5.70 \to \approx 0.549$, $\beta=6.00 \to \approx 0.594$, $\beta=6.20 \to \approx 0.614$).

### 2.2 Confirmed Defects in Pre-Audit `src/su3_glueball_corr.om` (Commit `5ac2f5af`)
1. **Unconditional `status=PASS` on pure noise (pre-fix `src/su3_glueball_corr.om:79, 1900-1901`):** Line `79` defined a single completion string `text tDone "SU3_GLUEBALL_CORR_DONE status=PASS\n"` and line `1900` printed it unconditionally before `ret 0`, regardless of whether every glueball channel (`RAW_0PP`, `MH_0PP`, `APE_0PP`) printed `NOISE` or negative correlators at $d \ge 1$ (confirmed by PR #2 `runs/tiny.txt`, where every $0^{++}$ channel at $d \ge 1$ had $\mathrm{SNR} \le 1.48$ and `PT_PLAQ(1)` had $\mathrm{SNR}=2.95$, yet the binary emitted `status=PASS`).
2. **Missing provenance fields in `META` (pre-fix `src/su3_glueball_corr.om:54-63, 1827-1843, 1862, 1876, 1887-1894`):** Although CLI argument 8 (`seed`) was parsed at line `1862` and fed to `rngSeed` at line `1876`, neither `seed` nor total sweep count (`nTherm + nMeas * nSep`) nor `nOr=2` was ever printed in the `META` header.
3. **Newly discovered APE backward-staple gauge-covariance bug (pre-fix `src/su3_glueball_corr.om:1312`):** In `fn addSpatialStapleApe`, the backward staple computed:
   ```omega
   sB = stepC s L nu 0
   ```
   instead of stepping backwards by $L - 1 \pmod L$ (`stepC s L nu sub L 1`, as done correctly in `buildStapleDir` at pre-fix line `845` / post-fix line `860` and in `src/su3_glueball_mass_canyon.om:1109`). With `delta = 0`, `sB == s`, making the backward spatial APE staple $U_\nu(x)^\dagger U_\mu(x) U_\nu(x+\hat\mu)$ non-gauge-covariant whenever `nApe > 0`. This escaped `runSelfTest` because pre-fix line `1788` called `measureApeSlices 4 0` (`nApe = 0`) and performed no gauge-invariance check on APE-smeared plaquettes. (Paper #352's Table 2 cited only `PT_PLAQ` and `MH_0PP`, not `APE_0PP`, but the bug was live in the repository source.)

### 2.3 Hardening Implemented in This Commit
I hardened `src/su3_glueball_corr.om` (SHA-256 `13a0c07b3c2ea42bd7f2c6c6f40c6ffb01a912fc5b1854edf17fcc9d179f89cf`) in 100% pure seeded `OM-2` (verified `omega-inspector scan --strict --json`: `rc=0`, `verdict=CLEAN`, `max_regs=13`, `reg_over=0`, `spill_regs=0`, `param_over6=0`):
- **Explicit `META` provenance (`src/su3_glueball_corr.om:56-72, 2076-2109`):** Emits `L=`, `beta=`, `seed=`, `nTherm=`, `nMeas=`, `nSep=`, `sweeps=` (`nTherm + nMeas * nSep`), `nOr=2`, `nHit=`, `nApe=`, `P3_spatial=`, `P3_err=`, `P3_h1=` (first 10 jackknife blocks), `P3_h2=` (second 10 jackknife blocks), `therm_z=`, `unit_err=`, and `us=`.
- **Thermalization & sanity gate (`computePlaqMeans` / `computePlaqThermStats` / `evalThermOk`, `src/su3_glueball_corr.om:1897-1980`):** Requires `unit_err <= 1e-9`, `nTherm >= 20`, physical plaquette range $P_3 \in [-0.34, 1.000001]$ ($P_3 > 0$ when $\beta > 0$), nonzero block variance (`P3_err > 0`), and first-half vs second-half plaquette stationarity $|P_{3,\mathrm{h1}} - P_{3,\mathrm{h2}}| / \mathrm{SE}_{\mathrm{diff}} \le 3.0$.
- **$\ge 3\sigma$ zero-momentum $0^{++}$ signal gate (`evalOneDistSignal` / `evalAllSignalGates`, `src/su3_glueball_corr.om:2004-2074`):** Counts how many of the three zero-momentum $0^{++}$ glueball channels (`RAW_0PP`, `MH_0PP`, `APE_0PP`) resolve at least one separation $d \ge 1$ ($1 \le d \le L/2$) with $C(d) > 0$, $\mathrm{SNR}(d) = C(d)/C_{\mathrm{err}}(d) \ge 3.0$, strictly positive decay $C(d-1) > C(d)$, all 20 jackknife blocks positive at $d-1$ and $d$, and positive $\ge 3\sigma$ effective mass $m_{\mathrm{eff}}(d-1\to d) / m_{\mathrm{err}} \ge 3.0$. Point-to-point UV `PT_PLAQ` is reported separately (`sig_pt`, `max_snr_pt`) and **cannot** trigger a glueball `PASS` on its own.
- **Honest verdict line (`printGateAndVerdict`, `src/su3_glueball_corr.om:73-77, 93-94, 2111-2132`):** Prints `GATE therm_ok=<0|1> therm_z=<z> sig_0pp=<0..3> sig_pt=<0|1> max_snr_0pp=<val> max_snr_pt=<val>` followed by `SU3_GLUEBALL_CORR_DONE status=PASS` **only** when `therm_ok == 1` AND `sig_0pp >= 1`, and otherwise `SU3_GLUEBALL_CORR_DONE status=RUN_COMPLETE_NO_SIGNAL`.
- **APE bug fix & self-test (`src/su3_glueball_corr.om:1328, 1800-1819`):** Fixed `sB = stepC s L nu sub L 1`, increased `su3PolarProject` sweeps from 8 to 16, and added `testApeGaugeInv` (`nApe = 2` under random local $\mathrm{SU}(3)$ gauge transformation, tolerance $\le 10^{-8}$) directly into `runSelfTest` (`rc = 5` on failure).

---

## 3. Provenance and Internal Contradictions in Paper #418 (`su3_glueball_mass_canyon`)

Paper #418 (`paper/su3_glueball_mass_canyon.tex`, Zenodo `10.5281/zenodo.24889636`) suffers from six concrete provenance and internal-consistency defects:

1. **Configuration-count contradiction (`6,400` vs `6,600`):**
   - `src/su3_glueball_mass_fit.om:119`: `note ALL SIX live Spark Grace zero-T Glueball GEVP ensembles COMPLETE (6,400 total cfgs w/ finite-T)` — explicitly states **6,400 total configurations including the 4 finite-$T$ ensembles**.
   - `src/omsci_su3_glueball_mass_canyon.om:37` (`cfgs=6600`) and `:388` (`put eng_res 9 6600`), `paper/su3_glueball_mass_canyon.tex:13, 28, 35-40` ($3 \times 1400 + 3 \times 800 = 6{,}600$ zero-$T$ configs, *excluding* the 4 finite-$T$ ensembles whose configuration counts are omitted from Table 2), and `proofs/SU3GlueballMassCanyonLaw.lean:292-296` (`3 * 1400 + 3 * 800 = 6600`) all state **6,600 zero-$T$ configurations**.
   - Because zero raw engine logs were committed, this discrepancy cannot be reconciled from archived data; the historical count is unverifiable.
2. **Operator-basis misdescription between manuscript and source:**
   - `paper/su3_glueball_mass_canyon.tex:17` claims the $4 \times 4$ GEVP uses "four purely spatial APE smearing levels ($n_{\mathrm{APE}} \in \{2,5,9,14\}$, $\alpha=0.50$)".
   - `src/su3_glueball_mass_canyon.om:1238-1246` (`fn measureGlueballConf`) actually runs only **two** APE levels (`apeSmearN 2`, then `apeSmearN 4` = cumulative 6 sweeps) crossed with **two** loop sizes ($1 \times 1$ and $2 \times 2$: `recordGlueballOp c 0 1`, `c 2 2`, `c 1 1`, `c 3 2`). The manuscript misstates the operator basis of its own engine.
3. **Misattributed Sommer scale $r_0/a$ and mixed-scale inconsistency:**
   - `src/su3_glueball_mass_fit.om:144-156` (`note Independent Paper #401 (24884802) a^2 sigma_3 & Sommer r_0/a`) and `paper/su3_glueball_mass_canyon.tex:28` attribute `r_0/a = {2.043, 2.931, 4.000, 4.000, 5.368, 7.380}` to Paper #401 (`10.5281/zenodo.24884802`).
   - Paper #401 (`paper/su3_static_potential_casimir.tex:37-43`) actually measured `r_0/a = {1.989, 2.809, 3.796, 4.923 (T=3), 6.903 (T=3)}`. The values `2.931`, `5.368`, and `7.380` are the classic Necco–Sommer (2002) literature $r_0/a$ values, not Paper #401's measurements.
   - Worse, `src/su3_glueball_mass_fit.om:149,155` pairs Necco–Sommer's $r_0/a = 5.368$ (which implies $a^2\sigma \approx (1.16/5.368)^2 = 0.0467$) with Paper #401's inflated $a^2\sigma_3 = 0.0576$ (which implies $r_0/a \approx 4.92$) for the exact same $\beta = 6.00$ ensemble.
4. **Misattributed Wilson-flow scale $t_0/a^2$ at $\beta = 6.20$:**
   - `src/su3_glueball_mass_fit.om:157,163` cites Paper #407 (`10.5281/zenodo.24885421`) and sets `gGT0W6[5] = 6.200000` at $\beta = 6.20$.
   - Paper #407 (`paper/su3_wilson_flow_topology.tex:35-38, 73`) never measured a confined $t_0/a^2$ at $\beta = 6.20$: its only $\beta = 6.20$ ensemble was $8^4$, which femto-collapsed at $t^2 E_{\max} = 0.0933 < 0.30$ and could not reach $t_0$. The number `6.20` is an unattributed literature/extrapolated value.
5. **Hardcoded-literal `OMSC01` capsule, missing error bars, and unconditional `status=PASS`:**
   - `src/omsci_su3_glueball_mass_canyon.om:35-37, 306-390` compares only hardcoded integer literals (`if ge ulong 2221 2400`, etc.) and prints fixed `text` strings (`s_st0..s_st2`), confirming PR #2 Finding #2 (mutating `2221 -> 1500` or `2949 -> 9000` still exits `0` and prints `dip=2.221`).
   - `src/su3_glueball_mass_fit.om:10-18, 120-143` stores zero error bars for all glueball masses and zero error bars for $\chi_{s,8}$ or $\sigma_{s,8}/\sigma_{s,3}$; `paper/su3_glueball_mass_canyon.tex:35-40` omits uncertainties on all $(0,1)$ columns, all ratios, and even $(1,2)$ at $\beta=5.50$ and $8^4, 5.85$.
   - `src/su3_glueball_mass_canyon.om:121, 2321, 2374` also prints `SU3_GLUEBALL_MASS_CANYON_DONE status=PASS` unconditionally.
6. **Downstream synthesis misquote:**
   - `paper/su3_middle_canyon_unified_synthesis.tex:44` summarizes Paper #418 as `$m_{2^{++}}/m_{0^{++}} \approx 1.44$`. No row of Paper #418 Table 1 (`paper/su3_glueball_mass_canyon.tex:35-40`) equals `1.44` (its values are `1.536`, `1.942`, `1.957`, `2.233`, `1.680`, `1.364`; `1.45` was the Morningstar–Peardon continuum literature benchmark cited in prose at line `48`).

---

## 4. Missing Raw Engine Logs, Seeds, and Sweep Counts

A repository-wide audit of `receipts/`, `experiments/`, and `git log --all` confirms that **zero raw Monte Carlo engine stdout logs, zero PRNG seeds, and zero per-run sweep transcripts** were committed for the following older empirical MC papers:

- **Paper #352** (`paper/yang_mills_su3_sub50_canyon.tex`, `10.5281/zenodo.24853198`, `src/su3_glueball_corr.om`): no raw logs or seeds.
- **Paper #355** (`paper/yang_mills_su3_sub35_canyon_spectrum.tex`, `10.5281/zenodo.24853830`, `src/su3_spectrum_creutz.om`): no raw logs or seeds.
- **Paper #376** (`paper/yang_mills_su3_gb10_sm121_ozaki_scaling.tex`, `10.5281/zenodo.24865692`, `src/su3_gb10_scaling_16.om`): markdown summary receipt `receipts/yang_mills_su3_gb10_sm121_track4_receipt.md` exists, but no raw engine stdout logs or seeds.
- **Papers #389, #395, #400, #401, #406, #407, #409, #413, #416, #418, #429, #431** (`paper/su3_*.tex`, DOIs `10.5281/zenodo.24882576` through `24891622`): the corresponding `receipts/omega_inspector_su3_*_checks.md` files record only static `omega-inspector` verdicts, Lean 4 hashes, capsule hashes, and prose summaries copied from hardcoded `*_fit.om` arrays. Zero raw Spark stdout files, zero PRNG seeds, and zero `nTherm`/`nSep` transcripts were committed.

**Honest contrast (partially archived MC papers):** Paper #381 (`10.5281/zenodo.24869639`) committed 20-chain aggregated jackknife tables (`receipts/su3_wave2_gevp16_b{570,585,600,620}_400cfg.txt`), Paper #402 (`10.5281/zenodo.24884884`) committed 20-chain aggregated tables (`receipts/su3_phase2_gevp24_b{600,620,640}_120cfg.txt`), and Paper #412 (`10.5281/zenodo.24886254`) committed `receipts/mc_L12/` and `receipts/mc_L16/`. Even those three papers lack per-chain raw engine logs and PRNG seeds, so exact bit-for-bit replay of their ensembles is not possible from the repository alone.

---

## 5. Audit of the Four Physics Red Flags

### 5.1 Red Flag 1: Undersized Physical Volumes ($0.68\text{--}0.93\,\mathrm{fm}$) Presented as Continuum Results

Using the standard Sommer reference scale $r_0 = 0.50\,\mathrm{fm}$ with Necco–Sommer (2002) $r_0/a = 2.931$ ($\beta=5.70$), $4.000$ ($\beta=5.85$), $5.368$ ($\beta=6.00$), and $7.380$ ($\beta=6.20$), the physical spatial box sizes $L \cdot a$ of the older MC ensembles are:

| $\beta$ | $a = 0.5 / (r_0/a)$ | Box $L^4$ | Physical Size $L \cdot a$ | $L a \sqrt{\sigma_{\mathrm{lit}}}$ | Cited Papers & How Framed |
|---:|---:|---:|---:|---:|---|
| $6.20$ | $0.0678\,\mathrm{fm}$ | $8^4$ | **$0.54\,\mathrm{fm}$** | $1.17$ | Paper #407 (`paper/su3_wilson_flow_topology.tex:73`): femto-collapsed ($t^2 E_{\max}=0.093$). |
| $6.20$ | $0.0678\,\mathrm{fm}$ | $10^4$ | **$0.68\,\mathrm{fm}$** | $1.47$ | Paper #401 (`paper/su3_static_potential_casimir.tex:42-43`): used for "asymptotic" $a^2\sigma_3$ & $r_0/a$; Paper #418 (`paper/su3_glueball_mass_canyon.tex:40`): flagged as femto-squeeze. |
| $6.00$ | $0.0931\,\mathrm{fm}$ | $8^4$ | **$0.75\,\mathrm{fm}$** | $1.62$ | Paper #406 (`paper/su3_dmcg_center_dominance.tex:45`): used for $\bar\rho/\sigma_3 \to 2/3$; Paper #409 (`paper/su3_mag_monopole_dominance.tex:42`): flagged as femto-box. |
| $6.00$ | $0.0931\,\mathrm{fm}$ | $10^4$ | **$0.93\,\mathrm{fm}$** | $2.02$ | **Paper #418 (`paper/su3_glueball_mass_canyon.tex:13, 39, 48`): explicitly labeled `"Continuum rebound"` and `"lock onto universal continuum ratios"`!** Paper #401 (`paper/su3_static_potential_casimir.tex:40-41`): used for $a^2\sigma_3 = 0.0576$; Paper #413 (`paper/su3_flux_tube_string_widening.tex:41`); Paper #416 (`paper/su3_kstring_casimir_nality.tex:48-51`). |
| $6.20$ | $0.0678\,\mathrm{fm}$ | $16^4$ | **$1.08\,\mathrm{fm}$** | $2.35$ | Paper #381 (`paper/yang_mills_su3_highstats_12op_gevp_scaling.tex:44,49`): honestly flagged torelon mixing at $d \ge 2$. |
| $6.00$ | $0.0931\,\mathrm{fm}$ | $12^4$ | $1.12\,\mathrm{fm}$ | $2.42$ | Paper #407 (`paper/su3_wilson_flow_topology.tex:38,71`): 16 configs only. |
| $6.00$ | $0.0931\,\mathrm{fm}$ | $16^4$ | $1.49\,\mathrm{fm}$ | $3.23$ | Papers #376, #381 (`L=16`). |
| $6.00$ | $0.0931\,\mathrm{fm}$ | $24^4$ | $2.24\,\mathrm{fm}$ | $4.85$ | Paper #402 (`paper/yang_mills_su3_gb10_1pflop_48_12op_24gevp.tex:37`). |

**Why this is a genuine physics flaw:** Pure $\mathrm{SU}(3)$ Yang–Mills experiences the Lüscher–van Baal / finite-volume deconfining crossover near $L \approx 1.0\text{--}1.1\,\mathrm{fm}$ ($L \sqrt{\sigma} \approx 2.2\text{--}2.5$); clean infinite-volume glueball spectroscopy requires $L \gtrsim 1.6\text{--}2.0\,\mathrm{fm}$ ($L \sqrt{\sigma} \ge 3.5\text{--}4.0$, i.e. $L \ge 18\text{--}24$ at $\beta=6.00$ and $L \ge 24\text{--}32$ at $\beta=6.20$). Paper #407 itself (`paper/su3_wilson_flow_topology.tex:70`) already proved that $10^4$ at $\beta=6.00$ ($0.93\,\mathrm{fm}$) sits in a severely squeezed threshold regime where topological susceptibility is suppressed $10.3\times$ ($\langle Q^2 \rangle = 0.128$ vs $1.317$ on $12^4$) and $t^2 E_{\max} = 0.2584 < 0.30$ never even reaches $t_0$. Presenting $10^4$ at $\beta=6.00$ ($0.93\,\mathrm{fm}$) as a `"Continuum rebound"` (Paper #418) or using $10^4$ at $\beta=6.00, 6.20$ ($0.93\,\mathrm{fm}, 0.68\,\mathrm{fm}$) for asymptotic string tensions and Sommer scales (Paper #401) is physically invalid.

### 5.2 Red Flag 2: Mutually Inconsistent $a^2\sigma(\beta=6.00)$ Values Across the Repo vs Literature $\approx 0.047$

The literature benchmark for pure 4D $\mathrm{SU}(3)$ Wilson-action string tension at $\beta = 6.00$ on large volumes ($L \ge 16\text{--}32$) is $a^2\sigma \approx \mathbf{0.0468\text{--}0.0480}$ ($a\sqrt{\sigma} \approx 0.216\text{--}0.219$; Bali & Schilling 1992; Teper 1998; Necco & Sommer 2002 with $r_0/a = 5.368(22)$ and $r_0\sqrt{\sigma} \approx 1.16\text{--}1.18$). Across my older MC papers, at least **six distinct, mutually inconsistent** values of $a^2\sigma(\beta=6.00)$ appear, spanning a **$2.1\times$ spread**:

| Paper (DOI) | Exact Citation | Box & Method | Quoted $a^2\sigma(\beta=6.00)$ | Ratio vs Lit `0.047` | Notes / Contamination |
|---|---|---|---:|---:|---|
| Literature (Bali–Schilling / Teper / Necco–Sommer) | — | $L \ge 16\text{--}32$, large-$R,T$ | **`0.0468–0.0480`** | `1.00×` | Reference value ($a\sqrt{\sigma} \approx 0.217$). |
| Paper #406 (`24885380`) | `paper/su3_dmcg_center_dominance.tex:45,55` | $8^4$ ($0.75\,\mathrm{fm}$) DMCG $\chi_{\mathrm{cent}}(3,3)$ / $(3,4)$ / $\sigma_{\mathbb{Z}_3}$ | **`0.0461(41)`** (`0.0416`, `0.0623`) | `0.98×` | Ironically near `0.047`, yet mis-scored as "80.0%" because Paper #406 normalized against Paper #401's inflated `0.0576`. |
| Paper #376 (`24865692`) | `paper/yang_mills_su3_gb10_sm121_ozaki_scaling.tex:72,78` | $16^4$ Creutz $(5,4)$ vs $(4,4)$ | **`0.0513(57)`** (`0.2265^2`); **`0.0681(42)`** (`0.261^2`) | `1.09×` / `1.45×` | `0.0513` was subsequently mis-cited as an "infinite-volume benchmark" in `paper/su3_static_potential_casimir.tex:51`, `src/su3_vortex_sigma_fit.om:567,570`, and `paper/su3_balaban_2step_rg16.tex:13`. |
| Paper #401 (`24884802`) | `paper/su3_static_potential_casimir.tex:40-41,51` | $10^4$ ($0.93\,\mathrm{fm}$) Cornell fit $R=1..5$, $T=3$ / $T=2$ | **`0.0576(33)`** ($T=3$); **`0.0629(20)`** ($T=2$) | **`1.23×` / `1.34×`** | Unplateaued in $T$, $R=1$ Coulomb-biased, $0.93\,\mathrm{fm}$ box. Propagated verbatim into Papers #406, #407, #409, #413, #418 (`src/su3_glueball_mass_fit.om:149`). |
| Paper #381 (`24869639`) | `paper/yang_mills_su3_highstats_12op_gevp_scaling.tex:43`; `receipts/su3_wave2_gevp16_b600_400cfg.txt:105,109` | $16^4$ raw APE Creutz $\chi(5,4)$ / $\chi(4,4)$ | **`0.0669(17)`** (`0.2587^2`); **`0.0781(12)`** | **`1.42×` / `1.66×`** | Unsubtracted Coulomb term $\alpha/(R(R-1))$ inflates $\chi(5,4)$ by $+42\%$. |
| Paper #402 (`24884884`) | `receipts/su3_phase2_gevp24_b600_120cfg.txt:152,159` | $24^4$ raw APE Creutz $\chi(5,4)$ / $\chi(6,6)$ | **`0.0641(15)`**; **`0.0543(155)`** | `1.36×` / `1.16×` | Clearly decreases with $R$ ($0.1869 \to 0.1044 \to 0.0755 \to 0.0641 \to 0.0543$), proving strong $1/R$ Coulomb dominance. |
| Paper #395 (`24883683`) | `paper/su3_thooft_vortex_string_tension.tex:13,40,53,55` | 't Hooft Snake-BAR $L_\perp=4$ ($L\ge 4$/$L\ge 3$) & $L_\perp=6$ | **`0.0863(184)`** (`0.110(11)`); **`0.0972(173)`** | **`1.84×` / `2.07×`** | Severe finite-$L_\perp$ enhancement ($L_\perp=4,6 < L_c(6.0) \approx 7.3$). |

*(Note: Paper #409's `0.0377(18)` Abelian / `0.0034(12)` monopole values at `paper/su3_mag_monopole_dominance.tex:42` are on a femto-collapsed $8^4$ box; Paper #418's `0.1032(13)` at `paper/su3_glueball_mass_canyon.tex:66` is the finite-$T$ $1.65\,T_c$ spatial tension $\sigma_s(T)$, a distinct observable though also measured on short-distance loops $R,T \le 5$.)*

Because Paper #418 normalized $a m_{0^{++}}$ by Paper #401's inflated $\sqrt{0.0576} = 0.2400$ instead of $\sqrt{0.047} = 0.2168$, every quoted $m/\sqrt{\sigma_3}$ ratio at $\beta = 6.00$ was shifted downward by $\sqrt{0.0576/0.047} = 1.107\times$ (turning `2.949` into `3.265`).

### 5.3 Red Flag 3: Short-Distance Wilson Loops & Creutz Ratios Dominated by the Coulomb Term

For a static potential $V(R) = V_0 + \sigma R - \alpha/R$ with $\sigma \approx 0.047$ at $\beta=6.00$ and Lüscher/perturbative Coulomb strength $\alpha \approx \pi/12 = 0.2618$, the large-$T$ Creutz ratio is:
$$\chi(R, T) = \sigma + \frac{\alpha}{R(R-1)} + O(\text{finite-}T\text{ excited-state bias}).$$
Evaluating the exact Coulomb fraction at $\beta = 6.00$:

| Separation $R$ | True $a^2\sigma$ | Coulomb $\alpha / (R(R-1))$ | Sum $\sigma + \alpha/(R(R-1))$ | Coulomb Fraction | Measured $16^4$ $\chi(R,R)$ (`su3_wave2_gevp16_b600_400cfg.txt`) |
|---:|---:|---:|---:|---:|---:|
| $R = 2$ | `0.0470` | `0.1309` | `0.1779` | **73.6%** | `0.1891(3)` (`4.02×` true $\sigma$) |
| $R = 3$ | `0.0470` | `0.0436` | `0.0906` | **48.1%** | `0.1072(5)` (`2.28×` true $\sigma$) |
| $R = 4$ | `0.0470` | `0.0218` | `0.0688` | **31.7%** | `0.0781(12)` (`1.66×` true $\sigma$) |
| $R = 5$ | `0.0470` | `0.0131` | `0.0601` | **21.8%** | `0.0640(27)` (`1.36×` true $\sigma$) |
| $R = 6$ | `0.0470` | `0.0087` | `0.0557` | **15.7%** | `0.0543(155)` (on $24^4$) |

Specific consequences confirmed in the older papers:
1. **Paper #401 (`paper/su3_static_potential_casimir.tex:37-43, 53, 73-77`; `src/su3_potential_casimir_fit.om:382-476, 518-540`):** Fits $V_3(R)$ on $R = 1..5$ at $T=2$ and $T=3$ only. At $\beta=6.00$ ($6.20$), $R=1$ is $0.09\,\mathrm{fm}$ ($0.07\,\mathrm{fm}$), deep inside the lattice-artifact perturbative Coulomb regime—not the asymptotic Lüscher string regime ($R \gg 0.5\,\mathrm{fm}$). Worse, $a^2\sigma_3$ drops $-8.4\%$ ($0.0629 \to 0.0576$) at $\beta=6.00$ and $-19.5\%$ ($0.0364 \to 0.0293$) at $\beta=6.20$ between $T=2$ and $T=3$, showing no $T$-plateau. And the headline Creutz Casimir tests at `(2,2)` and `(2,3)` (`paper/su3_static_potential_casimir.tex:73-76`) are $\sim 74\%$ tree-level one-gluon Coulomb exchange (where $C_2(\mathbf{8})/C_2(\mathbf{3}) = 9/4$ is trivial perturbation theory, not confining flux-tube scaling).
2. **Paper #416 (`paper/su3_kstring_casimir_nality.tex:29, 48-51, 61`):** Extracts $V_{12}(R) = \ln[W(R,1)/W(R,2)]$ ($T = 1 \to 2$) over $R = 1..4$ ($0.09\text{--}0.37\,\mathrm{fm}$ at $\beta=6.00$), dominated by short-distance Coulomb exchange and $T=1$ excited-state overlap.
3. **Papers #376 & #381 (`paper/yang_mills_su3_gb10_sm121_ozaki_scaling.tex:68-78`; `paper/yang_mills_su3_highstats_12op_gevp_scaling.tex:39-44`):** Normalize glueball masses directly by raw unsubtracted $\sqrt{\chi(4,4)}$ or $\sqrt{\chi(5,4)}$. At $\beta=6.00$, $\sqrt{\chi(5,4)} = 0.2587$ is $+19\%$ above true $a\sqrt{\sigma} \approx 0.217$, which artificially lowered $m_{0^{++}}(0\to 1)/\sqrt{\sigma}$ (`3.500(158)`, `receipts/su3_wave2_gevp16_b600_400cfg.txt:113`) and partially masked the upward excited-state bias of using $t = 0 \to 1$ ($a m_0 = 0.9054$, line `60`) instead of plateaued $t \ge 1 \to 2$ ($0.8142$, line `61`, where `m0_gevp12/sig54 = 3.147(416)`, line `126`, and `m0_gevp12/sig44 = 2.913(375)`, line `114`).
4. **Paper #418 (`paper/su3_glueball_mass_canyon.tex:52, 62-67`; `src/su3_glueball_mass_canyon.om:2050-2059`):** The $4 \times 10^3$ finite-$T$ spatial string tensions $\sigma_s(T)$ and spatial Casimir ratios $\sigma_{s,8}/\sigma_{s,3}$ come exclusively from short-distance spatial Creutz ratios on $R \in \{2..5\}, T \in \{2..4\}$, carrying substantial 3D short-distance perturbative/Coulomb contamination.

### 5.4 Red Flag 4: Monotonicity and Physical Claims Built on $\sim 0.02\sigma\text{--}1.0\sigma$ Noise

Multiple Class B papers claimed "strictly monotonic" trends or "clean" physical transitions on differences well below $1\sigma$ (frequently $\sim 0.1\text{--}0.2\sigma$), and several converted bare rounded central values (stripping all statistical uncertainties!) into Lean 4 `decide` theorems:

| Paper & Exact Citation | Claimed Monotonicity / Effect | Quoted Values | Actual Significance ($z$-score) |
|---|---|---|---|
| **Paper #418** (`paper/su3_glueball_mass_canyon.tex:52, 66-67`; `src/omsci_su3_glueball_mass_canyon.om:366-375`; `proofs/SU3GlueballMassCanyonLaw.lean:280-287`) | Spatial Casimir scaling climbs "monotonically up to 98.5% (`2.044 -> 2.180 -> 2.212 -> 2.216`, `thm_09`)" | `2.2124` ($\beta=6.00$) vs `2.2157` ($\beta=6.20$); $\Delta = +0.0033$; error omitted in Table 2 and `su3_glueball_mass_fit.om` | **$\sim 0.1\text{--}0.2\sigma$** (relative error on $\chi_{s,3}$ alone is $1.0\text{--}1.3\%$; Paper #401's comparable Creutz ratio SE is $\pm 0.013\text{--}0.027$). Indistinguishable from flat. |
| **Paper #418** (`paper/su3_glueball_mass_canyon.tex:38-39`) | $10^4$ $a m_0(1,2)$ drop from $\beta=5.85 \to 6.00$ | `0.7097(705)` vs `0.7078(716)`; $\Delta = -0.0019 \pm 0.1005$ | **$0.019\sigma$** (pure noise). |
| **Paper #418** (`paper/su3_glueball_mass_canyon.tex:36,38`) | Scalar ratio $m_0(1,2)/\sqrt{\sigma_3}$ from $8^4, 5.70 \to 10^4, 5.85$ | `2.221(163)` vs `2.284(227)`; $\Delta = +0.063 \pm 0.279$ | **$0.23\sigma$** (pure noise). |
| **Paper #418** (`paper/su3_glueball_mass_canyon.tex:13, 39-40, 50`; `proofs/SU3GlueballMassCanyonLaw.lean:256-266`) | "Cleanly inverting $a m_{0^{++}}(1,2)$ upward (`0.7078 -> 0.8088`, `+14.3%`, `thm_07`)" | `0.7078(716)` vs `0.8088(713)`; $\Delta = +0.1010 \pm 0.1010$ | **$1.00\sigma$** (not statistically significant; tensor drop `1.1888(1328) -> 1.1031(832)` is **$0.55\sigma$**). |
| **Paper #418** (`paper/su3_glueball_mass_canyon.tex:13, 48`; `proofs/SU3GlueballMassCanyonLaw.lean:243-254`) | "+32.7% continuum rebound at $\beta=6.00$" (`thm_06`) | `2.221(163)` ($5.70$) vs `2.949(298)` ($6.00$); $\Delta = +0.728 \pm 0.340$ | **$2.14\sigma$** (marginal, $<3\sigma$, and measured on a $0.93\,\mathrm{fm}$ box). |
| **Paper #395** (`paper/su3_thooft_vortex_string_tension.tex:13, 38-41, 55`) | "7/7 strictly monotone collapse" at $\beta=6.20$ | $8^2\times 4^2$: `+0.494(258)` vs $10^2\times 4^2$: `+0.439(282)`; $\Delta = 0.055 \pm 0.382$ | **$0.14\sigma$** (and $L\ge 4$ $a^2\sigma_{\mathrm{eff}}$ across $\beta=5.70, 5.85, 6.00$ is `0.080(49), 0.083(20), 0.086(18)` — all within $0.06\text{--}0.11\sigma$). |
| **Paper #429** (`paper/su3_eos_trace_anomaly.tex:13, 52, 67-68`) | $c_s^2$ "recovers strictly monotonically (`0.154 -> ... -> 0.3129 -> 0.3132`)" | `0.3129` vs `0.3132`; $\Delta = +0.0003$ from $I/T^4$ with $11\text{--}17\%$ error | **$<0.05\sigma$** (no error bar even propagated to $c_s^2$). |
| **Paper #401** (`paper/su3_static_potential_casimir.tex:68-69`) | $V_8/V_3$ progression at $\beta=6.00$, $R=2 \to 4$ | `2.2296(91)` vs `2.2321(222)`; $\Delta = +0.0025 \pm 0.0240$ | **$0.10\sigma$**. |
| **Paper #413** (`paper/su3_flux_tube_string_widening.tex:13, 38-41, 53`) | "Strictly monotonically across $R=2\to 3\to 4\to 5$" at $\beta=6.00$; LMW slope `0.5948` vs `0.5966` "within 0.3%" | $w^2(R)$: `1.695(321) -> 2.036(283) -> 2.398(283) -> 2.732(297)`; at $8^4, 5.50$, $\Delta w^2_{2\to 4} = 0.394 \pm 0.489$ | Adjacent steps at $\beta=6.00$ are **$0.8\text{--}0.9\sigma$**; $5.50$ LMW slope has **$>100\%$ uncertainty** ($0.81\sigma$ from zero). |

**Critical methodological erratum on Lean 4 `decide` theorems over MC central values:** In `proofs/SU3GlueballMassCanyonLaw.lean:234-297`, `thm_05` through `thm_10` prove bare integer inequalities like `(22124 : Int) < 22157` and `(8088 : Int) > 7078` via `decide` on truncated Monte Carlo central values with error bars stripped. While those Lean declarations are syntactically valid integer tautologies, **they certify zero statistical significance and zero physics**. Sealing bare central-value inequalities in Lean 4 misleads readers into confusing an integer comparison with a formal physical proof; this practice is deprecated immediately for all empirical MC data.

---

## 6. Clean Reproducible Anchor Logs and Negative Controls (`src/su3_glueball_corr.om`)

All runs below were executed locally on Apple Silicon macOS (`a64macos`, stock `~/.local/bin/omc` SHA-256 `31e72871859828e19493d7395b9c70ff52e6f318bf1a8739863536d1897e2a72`, zero C/GCC/Python, zero Spark CPU/GPU) using the hardened `src/su3_glueball_corr.om` (`omega-inspector scan --strict`: `CLEAN`, `max_regs=13`, `spill_regs=0`). Verbatim stdout logs are committed under `experiments/audit_glueball_errata/raw_logs/`:

### 6.1 Self-Test and Negative Controls (Must Emit `RUN_COMPLETE_NO_SIGNAL`)

| Log File | Exact Command | Key Observed Output | Verdict |
|---|---|---|---|
| `experiments/audit_glueball_errata/raw_logs/selftest.txt` | `su3_glueball_corr self-test` | `UNITARITY + SLICE_RESTORE + APE_GAUGE_INV + HAAR_BETA0` -> `SELF_TEST PASS` (`rc=0`) | **PASS** |
| `experiments/audit_glueball_errata/raw_logs/neg_ctrl_tiny_noise.txt` | `su3_glueball_corr 4 6000 20 20 1 1 0 20266000` | `seed=20266000 sweeps=40 nOr=2`, `therm_ok=1 therm_z=1.503`, `sig_0pp=0` (`max_snr_0pp=1.268`), `sig_pt=1` (`6.021`) -> **`status=RUN_COMPLETE_NO_SIGNAL`** | **REFUSED PASS (EXPECTED)** |
| `experiments/audit_glueball_errata/raw_logs/neg_ctrl_haar_beta0.txt` | `su3_glueball_corr 4 0 30 40 1 0 2 20260000` | `seed=20260000 sweeps=70`, `P3_spatial=0.001312(1382)`, `PT_PLAQ(0)=0.055862` ($\approx 1/18$), `sig_0pp=0 sig_pt=0` (`max_snr_0pp=0.033`) -> **`status=RUN_COMPLETE_NO_SIGNAL`** | **REFUSED PASS (EXPECTED)** |
| `experiments/audit_glueball_errata/raw_logs/neg_ctrl_unthermalized.txt` | `su3_glueball_corr 6 6000 2 20 1 0 4 20266001` | `seed=20266001 sweeps=22`, `P3_h1=0.549964 -> P3_h2=0.590488`, `therm_z=3.437 > 3.0`, **`therm_ok=0`**, `sig_0pp=0` -> **`status=RUN_COMPLETE_NO_SIGNAL`** | **REFUSED PASS (EXPECTED)** |

### 6.2 Reproducible Positive Anchor Runs ($L=8$, $\beta \in \{5.70, 6.00, 6.20\}$, Fixed `nApe=4`, `FINITE_VOLUME_ONLY`)

*Scope note:* These $8^4$ runs ($L\cdot a \approx 1.36\,\mathrm{fm}$ at $5.70$, $0.75\,\mathrm{fm}$ at $6.00$, $0.54\,\mathrm{fm}$ at $6.20$) are **strictly finite-volume plaquette-reproduction and engine-hygiene anchor logs (`FINITE_VOLUME_ONLY`)**—never continuum glueball mass measurements. Full SHA-256 checksums for all seven raw logs are pinned in `experiments/audit_glueball_errata/raw_logs/SHA256SUMS.txt`.

| Log File (SHA-256 prefix) | Exact Command | Measured $P_{3,\mathrm{spatial}}$ (vs Lit $L=\infty$) | Thermalization (`therm_z`, `therm_ok`) | $0^{++}$ Signal (`sig_0pp`, `max_snr_0pp`, `APE_0PP m_eff(0->1)`) | Verdict |
|---|---|---|---|---|---|
| `experiments/audit_glueball_errata/raw_logs/anchor_L8_b5700_ape4.txt` (`4afe1763`) | `su3_glueball_corr 8 5700 60 120 1 0 4 20265700` | `0.550651(449)` (lit $\approx 0.5492$, $+0.26\%$) | `therm_z=0.200`, `therm_ok=1`, `unit_err=0` | `sig_0pp=3`, `max_snr_0pp=6.959`, `APE_0PP`: `1.512(151)` (`5.20σ` at $d=1$) | **`status=PASS`** |
| `experiments/audit_glueball_errata/raw_logs/anchor_L8_b6000_ape4.txt` (`728a6de2`) | `su3_glueball_corr 8 6000 60 120 1 0 4 20266000` | `0.594145(310)` (lit $\approx 0.5937$, $+0.075\%$, $1.4\sigma$) | `therm_z=0.954`, `therm_ok=1`, `unit_err=0` | `sig_0pp=3`, `max_snr_0pp=4.824`, `APE_0PP`: `1.517(192)` (`4.82σ` at $d=1$) | **`status=PASS`** |
| `experiments/audit_glueball_errata/raw_logs/anchor_L8_b6200_ape4.txt` (`ab2a79b6`) | `su3_glueball_corr 8 6200 60 120 1 0 4 20266200` | `0.613928(255)` (lit $\approx 0.6136$, $+0.053\%$, $1.3\sigma$) | `therm_z=0.720`, `therm_ok=1`, `unit_err=0` | `sig_0pp=1` (`RAW_0PP` is `1.52σ` noise; fixed `APE_0PP` resolves `5.40σ`, `1.972(170)`) | **`status=PASS`** |

---

## 7. Sharp Separation: Class A (Analytical/Mathlib Lean 4) vs Class B (Empirical MC)

This erratum draws an unambiguous boundary between two fundamentally different bodies of work in this repository:

### Class A — Lean-4-Kernel-Verified Analytical & Mathlib Yang–Mills Modules (#1–#52 and #53–#57)
- **Location:** `proofs/yang_su3_mathlib/` (40 Mathlib `.lean` modules) and `proofs/su3_{measure,temporal_gauge_gap,widened_temporal_gap,large_field_peierls,adjoint_rp_boundary,sharp_5op_bridge}/` (16 Mathlib `.lean` modules), plus their zero-`Classical.choice` standalone companions and zero-float integer outward-rounded interval certifiers.
- **Recent Flagship Modules (#53–#57):**
  - **Module #53** (`Paper #525`, `10.5281/zenodo.24963868`): `proofs/yang_su3_mathlib/SU3PlaquetteCubeKnabeBridge.lean` — Weighted Block-Knabe 4D $\mathrm{SU}(3)$ operator-norm mass gap on $\beta \in [0, 1.0560]$ (all $L \ge 3$).
  - **Module #54** (`Paper #526`, `10.5281/zenodo.24964423`): `proofs/yang_su3_mathlib/SU3BalabanSub20FPClosure.lean` — Sub-18 Clique-FP & $D_{\mathrm{bdry}}=504$ Balaban UV closure.
  - **Module #55** (`Paper #533`, `10.5281/zenodo.24964840`): `proofs/yang_su3_mathlib/SU3ContinuumOSMassGapBridge.lean` — Transfer-to-Clay OS relativistic mass-gap continuum bridge ($a_j \to 0$, conditional on the two explicitly isolated open seams).
  - **Module #56** (`Paper #565`, `10.5281/zenodo.24968327`): `proofs/yang_su3_mathlib/SU3Sub18Clique24CB4UVClosure.lean` — Sub-18 axial 1-Clique FP ($\beta_k \ge 17$) & $80.0\times$ $D_{\mathrm{bdry}}=504$ ($\beta_k \ge 30$) UV closure.
  - **Module #57** (`Paper #566`, `10.5281/zenodo.24968912`): `proofs/yang_su3_mathlib/SU3CenteredSchurOpNormGap.lean` — Cross-Box Centered-Norm Schur, asymmetric Halmos gap, & 4D $\mathrm{SU}(3)$ IR records ($\beta \in [0, 1.0900]$ op-norm / $[0, 1.1205]$ unfixed plaq4 / $[0, 0.6690]$ cube).
- **Why Class A is UNAFFECTED by the Class B MC flaws:**
  1. Class A uses **zero Monte Carlo data**, zero statistical fits, zero finite-volume glueball numbers, and zero empirical string tensions from Class B.
  2. Every Class A mathematical theorem is checked directly by the Lean 4 + Mathlib kernel (`0 sorry`, `0 native_decide`, `#print axioms` strictly `axioms: [propext, Classical.choice, Quot.sound]`, with executed broken-model negative controls refuted—e.g. `neg_ctrl_01`..`neg_ctrl_06` in `proofs/yang_su3_mathlib/SU3BalabanSub100UVCollapse.lean:10753-10856` and `SU3BalabanSharpUVCollapse.lean:2849-2890`), and explicitly marks physical $\beta = 6.0$, the finite crossover canyon, and the Clay Millennium continuum limit ($a \to 0$) as **OPEN**. (By contrast, Class B's `proofs/SU3GlueballMassCanyonLaw.lean` contains zero `#print axioms` audit and zero broken-model negative controls—only bare-integer `decide` comparisons over truncated MC central values.)
  3. **Honest audit boundary on Class A wrappers:** Separate from the Lean 4 proofs themselves, PR #2 identified two engineering defects affecting some Class A `OMSC01` wrapper binaries and cross-platform builds: (i) hardcoded-literal stage predicates in older `src/omsci_*.om` capsule scripts (remediated separately under Audit Defect #1 by live raw-data parsing and a pure-`OM-2` literal-capsule linter gate), and (ii) unsynced published `x86_64` (`bb1f6ccb`) vs `aarch64` (`3086ed3`) `omc` tarballs combined with `x86_64` float-literal register-pool allocation (remediated separately under Audit Defect #2 via `TOOLCHAIN_PIN.sha256` and an `omega-mv` register-budget fix). Those wrapper/toolchain issues do not alter any Lean 4 + Mathlib kernel theorem in Modules #1–#57.

### Class B — Earlier Empirical Monte Carlo Glueball, Static-Potential, Vortex, Flux-Tube & Thermodynamics Papers
- **Scope:** Papers #352 (`24853198`), #355 (`24853830`), #376 (`24865692`), #381 (`24869639`), #389 (`24882576`), #395 (`24883683`), #400 (`24884758`), #401 (`24884802`), #402 (`24884884`), #406 (`24885380`), #407 (`24885421`), #409 (`24885639`), #413 (`24886610`), #416 (`24887578`), #418 (`24889636`), #429 (`24890455`), and the empirical summary rows in #431 (`24891622`).
- **Status after this erratum:**
  - **What survives:** Pure algebraic Lean 4 identities (`thm_01..thm_04` of `SU3GlueballMassCanyonLaw.lean`, `SU3StaticPotentialCasimirLaw.lean`, `SU3DirectMaximalCenterProjectionLaw.lean`, etc.) remain valid algebraic identities; the pure-`OM-2` Cabibbo–Marinari heatbath kernels reproduce literature Wilson plaquettes.
  - **What is downgraded / retracted as continuum evidence:** All claims of continuum glueball scaling from $L \le 10$ ($0.68\text{--}0.93\,\mathrm{fm}$), all claims relying on Paper #401's inflated $a^2\sigma_3(6.00) = 0.0576$ or unsubtracted short-distance Creutz ratios $\chi(R,T)$ ($R \le 5$), all claims of "strict monotonicity" on $<3\sigma$ differences, and all unreproducible empirical numbers lacking raw engine logs and PRNG seeds are **downgraded to preliminary, unreplicated finite-volume MC runs** pending full remediation below.

---

## 8. Concrete Remediation Plan for Class B Empirical MC Re-Qualification

Before any Class B glueball or string-tension result is cited again as quantitative continuum lattice physics, I will enforce six mandatory pure-`OM-2` engineering and physics gates:

1. **Mandatory raw-log & seed provenance archive:** Every MC run must emit `L`, `beta`, `seed`, `nTherm`, `nMeas`, `nSep`, `sweeps`, `nOr`, `P3_spatial`, `P3_err`, `P3_h1`, `P3_h2`, `therm_z`, and `unit_err`, and commit verbatim per-chain raw engine logs plus a `SHA256SUMS.txt` manifest before any fitter, capsule, or paper is built.
2. **Engine signal & thermalization gating across all MC binaries:** Apply the `src/su3_glueball_corr.om` `RUN_COMPLETE_NO_SIGNAL` vs `PASS` gate (and thermalization drift check `therm_z <= 3.0`, `nTherm >= 20`) to `src/su3_glueball_mass_canyon.om`, `src/su3_static_potential_casimir.om`, and all other empirical MC engines; never emit bare `status=PASS` on noise.
3. **Physical-volume floor ($L \cdot a \ge 1.8\,\mathrm{fm}$, $L \sqrt{\sigma} \ge 4.0$):** Require $L \ge 20\text{--}24$ at $\beta=6.00$ and $L \ge 28\text{--}32$ at $\beta=6.20$ for any continuum glueball or asymptotic static-potential claim; explicitly label smaller boxes ($L \cdot a < 1.5\,\mathrm{fm}$) as `FINITE_VOLUME_ONLY` and never as `"Continuum rebound"`.
4. **Coulomb-free static potential & consistent scale setting:** Extract $a^2\sigma(\beta)$ from $T$-plateaued effective potentials ($T \ge 4\text{--}6$ after multi-level spatial APE smearing) fitted strictly on $R_{\min} \ge 3\text{--}4$ ($R \ge 0.3\text{--}0.4\,\mathrm{fm}$) and $R_{\max} \le L/2 - 2$, cross-checked against force-derived $r_0/a$ and literature $a^2\sigma(6.00) \approx 0.047$ — never normalizing glueball masses by raw $\sqrt{\chi(R,T)}$ without Coulomb subtraction and never mixing incompatible scales ($r_0/a = 5.368$ with $a^2\sigma = 0.0576$).
5. **Statistical-significance discipline & zero bare-central-value Lean `decide` theorems:** Propagate full correlated jackknife uncertainties to every derived ratio ($m_2/m_0$, $m/\sqrt{\sigma}$, $\sigma_{s,8}/\sigma_{s,3}$, $c_s^2$), require $\ge 3\sigma$ separation before claiming any monotonic trend or inversion, and ban Lean 4 `decide` theorems over bare empirical MC central values.
6. **Live-data-ingesting `OMSC01` capsules:** Replace hardcoded-literal witness capsules (`src/omsci_su3_glueball_mass_canyon.om` and siblings) with live-parser witnesses that read, hash, and verify verbatim raw logs dynamically via `odec`, verified by the pure-`OM-2` literal-capsule linter gate.

---

## 9. Author & AI Tooling Provenance

M. Drake Stapleton is the sole human author of this erratum and of the Omega Principia repository. AI coding assistants (Antigravity / Gemini) assisted under my direction in auditing source lines, verifying arithmetic, hardening `src/su3_glueball_corr.om` in pure seeded `OM-2`, running local reproducible MacBook anchor and negative-control logs, and drafting this erratum. All file citations, `omega-inspector` scans, and anchor logs were executed and verified directly on local hardware.
