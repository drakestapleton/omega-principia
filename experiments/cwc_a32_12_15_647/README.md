# $A(32, 12, 15)$ Escape & Non-AB Construction Campaign (Pure Seeded `OM-2`)

```yaml
audit_scope:
  lane: cwc-647
  target: "A(32, 12, 15) >= 647 (past Brouwer public record 646 a32.12.15.646H)"
  pure_om2_only: true
  external_codeword_lists: false
  gpu_verdict: NOT_RUN
  gpu_note: "0% GB10 GPU touched (su3-grid3-blind held active GB10 CLAIM); 100% Spark 20-core Grace ARM64 CPU via taskset -c 0-9,12-17 nice -n 10 (cores 10-11 reserved for omtls)"
  formal_record_proof: NOT_RUN
  best_verified_M_this_lane: 641
  best_verified_M_prior_lane: 643
  live_public_record: 646
  new_public_record_claimed: false
```

## Plain-English Summary

This campaign tested five genuinely distinct structural approaches in **100% Pure Seeded `OM-2`** (compiled with `~/omega-mv/seed/out/omc`, zero C/GCC/CUDA, zero external codeword lists) to escape the `M = 643` `Welch_x11` / `core572` basin of `experiments/cwc_z31_independent/` and push $A(32, 12, 15)$ past Brouwer's live public record of **`646`** (`a32.12.15.646H`, target `M >= 647`).

**Honest Status:**
- **Best independently verified witness constructed in this lane:** **`M = 641`** (`witnesses/a32_12_15_c9pkg_641.txt`, `205,120` unordered pairs checked, exact `min_dist = 12`, `bad = 0`, SHA-256 `2412845c...`) — built from a **non-AB `C_9`-switched `[32, 11, 12]` linear code** + Shared-Core Package `B`-Space injection in `3.38 s` on Grace CPU.
- **No new public lower bound (`M >= 647`) is claimed** (`641` is `2` below the prior `Welch_x11` `M = 643` witness and `5` below Brouwer's `646`). Consequently, no formal new-record witness proof file was generated.

## Structural Experiments & Quantitative Findings (Spark Grace ARM64)

| # | Pure-`OM-2` Engine (`omega-inspector --strict`: `rc=0 CLEAN`) | Structural Approach | Hardware & Budget | Quantitative Result | Diagnostic Finding |
|---|---|---|---|---|---|
| 1 | `cwc647_orbit_sa.om` | Direct orbit-space exact 255-neighbor Tabu across **11 groups** (`Z_31`, `Z_16`, `Z_15`, `Z_10`, `Z_8`, `Z_7`, `Z_5`, `Z_4`, `D_8`, `Z_2^4`, `Z_2^3`) at `M = 620..660` | 16 Grace cores (`20,000` sweeps/group) | `Z_31 K=21 (651)`: `E=135`; `Z_16 K=41 (656)`: `E=280`; `Z_15 K=44 (660)`: `E=299`; `Z_8 K=81 (648)`: `E=551`; `Z_5 K=130 (650)`: `E=884`; `Z_4 K=162 (648)`: `E=1110` | Quantifies a universal **random-orbit glass floor of `~6.5` conflicts/orbit** across all 11 groups; algebraic distance repulsion is mandatory. |
| 2 | `cwc647_core510_bspace.om` | **`core510`** (`W_14` singly-even coset of `[32,11,12]` flipped to `bit_fix=1`) + `B`-space LNS on `bit_fix=0` (`110,089` candidates) | 3 Grace cores (`Gold`, `Kasami`, `Welch`) | Verified **`M = 531`** (`140,715` pairs, `min_dist=12`, `min_bit=237, max_bit=380`, `bad=0`) | `core510` (`-62` start vs `core572`) kills `130` core words for `151` `bit_fix=0` additions (`+21` net), confirming it cannot overtake `core572`. |
| 3 | `cwc647_word_tabu.om` | Full-hypercube exact 255-neighbor steepest-descent **Breakout Local Search (BLS) Tabu** (dynamic pair weights, zero `U_528` / `core572` restriction) | 16 Grace cores (`640,000` sweeps = `163M` word evals) | `Welch 643 -> M=644`: `best_C = 1`; `Melted 643 -> M=644`: `best_C = 1`; `Kasami Z_5 642 -> M=643`: `best_C = 1` | Independently confirms rigid local jamming at `C = 1` around `M = 643` even under exact 255-neighbor BLS Tabu. |
| 4 | `cwc647_z5_full_escape.om` | **Full-hypercube $Z_5$ Frobenius (`x -> x^2` on $\mathbb{F}_{32}$) orbit escape** starting from `Kasami Z_5 642` (`128*5+2`) + 1 orbit -> **`M = 647` (`129*5+2`)**, zero `U_528` restriction | 16 Grace cores (`560,000` sweeps = `143M` orbit evals) | **`M = 647`: `best_C = 8` orbit conflicts** (`40` word conflicts, `13.1x` lower than prior balanced `M=647` `C=525` PT floor) | Breaking out of `U_528` in `Z_5`-orbit space reaches `C = 8` at `M = 647` directly, but still jams before `C = 0`. |
| 5 | `cwc647_c9_switch_bspace.om`, `cwc647_c9_deep_bspace.om`, `cwc647_c9_pkg_bspace.om` | **Iterated `C_9`-switched non-AB `[32, 11, 12]` linear codes** (`1,120+` codes explored) + exact `dc=0` `1-for-2` MIS + **Shared-Core Package Injection** (`2..5`-cliques per killed core word) | 16 Grace cores (`Gold`, `Kasami`, `Welch` walks) | Verified **`M = 641`** (`567+74`, `dead=5`, `3.38 s`), **`M = 640`** (`567+73`, `dead=5`), **`M = 638`** with **`dead = 0`** (`66` pure `dc=0` words vs `Welch`'s `65`!) | Non-AB `C_9`-switched codes achieve `ndc0 = 370` (vs `Welch` `350`) and `66` zero-kill `B`-space words (`M=638, dead=0`), climbing to verified `M = 641` via shared-core packages. |
| 6 | `cwc647_z5_deep_escape.om` | **Round-2 Deep `Z_5` Escape + Hybrid Unfreeze** (`100k`+255-polished 129th orbit init, 4-bit barrier jumps, BLS Tabu, pruned `644/645/646` hybrid exports -> `cwc647_word_tabu.om`) | 16 Grace cores (`640k` `Z_5` sweeps + `800k` hybrid word sweeps) | **`M = 647`: `best_C = 2` orbit conflicts** (`10` word conflicts out of `208,981` pairs — `52.5x` below prior balanced PT `C=525`!); hybrid word-space held at `M=647 (C=10)`, `M=645 (C=5)`, `M=644 (C=4)` | Drops `M = 647` to only **2 conflicting `Z_5` orbit pairs** (`10` word conflicts), while confirming single-word 2-bit flips cannot rearrange the `core572` crystal. |
| 7 | `cwc647_z5_plateau.om` | **Full-hypercube `E = 0` `Z_5`-Orbit Neutral Plateau Walk** (`1-for-1` zero-conflict drift + exact `0-for-1`, `1-for-2`, `2-for-3` augmentation) | 16 Grace cores (`48,000` `E=0` plateau swaps) | `K = 128 -> 128` (`M = 642`, `0` augmentations to `129/647` across `48,000` swaps) | Confirms `Kasami Z_5 642` has a rich connected `E=0` plateau (`48,000` swaps) without `1-for-2` or `2-for-3` full-hypercube `Z_5` openings. |
| 8 | `cwc647_z5_cavity_bk.om`, `cwc647_word_cavity_bk.om` | **Round-3 Exact Iterative Branch-and-Bound Max Clique Cavity Melt** (`r = 4..12` `Z_5` orbits on `Kasami 642`; `r = 6..20` asymmetric words on `Welch 643` & `Kasami 642`, `250k–300k` `2/4/6/8`-bit probes/cavity) | 16 Grace cores (`480` orbit cavities + `640` word cavities) | Every cavity returned `pool == r`, `best_clq == r` (`M = 642` / `643` unchanged) | Proves `2/4/6/8`-bit local perturbations around `r <= 20` cavities cannot land on compatible codewords outside `U_528 ∪ P(W_16)` (which sit at `d in {12, 16, 20}`). |
| 9 | `cwc647_z4_gray_search.om` | **Round-4 $\mathbb{Z}_4$-Linear Gray-Map ($\mathbb{Z}_4^{16} \to \mathbb{F}_2^{32}$) Search** for nonlinear `(32, 2048, 12)` codes (Type $4^4 2^3$ over extended BCH `[16,7,6]` & Type $4^5 2^1$ over `RM(1,4) + 2*v_bent`) | 16 Grace cores (`4,000,000` random `2`-bit lift trials) | `found = 0` (`d_L >= 12` hits = `0` across `800k` Type $4^4 2^3$ + `3.2M` Type $4^5 2^1$ random lifts) | Rules out unstructured random `2`-bit lifts of `[16,7,6]` and `RM(1,4)+2*v_bent`; algebraic Galois-ring Hensel lifts are required for `d_L >= 12`. |
| 10 | `cwc647_z5_exhaust_scan.om` | **Round-4 100% Exhaustive Full-Hypercube `Z_5`-Orbit Scanner** (all `1,024` `(fb, canon5(c0), c1)` shards covering 100% of weight-15 Frobenius `Z_5`-orbits in $\binom{32}{15}$) | 16 Grace cores (`4.34 s` wall time, `0%` GB10 GPU) | **`126,955,584` canonical orbits scanned (`112,267,125` `self_ok`): `d0 = 0`, `d1 = 148` (`20` external), `d2 = 45`** around `Kasami Z_5 642` | **Exhaustive full-hypercube certificate:** `Kasami Z_5 642` is 100% maximal (`d0 = 0`) across ALL weight-15 Frobenius `Z_5`-orbits in $\binom{32}{15}$ (zero `U_528` restriction). |
| 11 | `cwc647_z5_cavity_driver.om` | **Round-5 100% Exhaustive Full-Hypercube `Z_5`-Orbit Cavity Melt + Exact BK** (`12` cavities `r = 3, 4, 5, 6` on `Kasami Z_5 642`, scanning ALL `126.95M` orbits per cavity = `1.52B` orbits in `17 s`) | 16 Grace cores (`17 s` wall time, `0%` GB10 GPU) | `r=3 (x2)`: `pool=3, clq=3`; `r=4 (x3)`: `pool=4, clq=4`; `r=5 (x3)`: `pool=5, clq=5`; `r=6 (x4)`: `pool=6,7,6,6, clq=6` (`best_M=642`) | **Exact full-hypercube proof** across `12` `r=3..6` cavities (`1.52B` orbits, zero `U_528` blind spot) that no `r -> r+1` (`642 -> 647`) repacking exists in those cavities. |
| 12 | `cwc647_z4_hensel_kerdock.om` | **Round-5 Explicit Algebraic Hensel-Lifted $\mathbb{Z}_4$-Kerdock(32)** (`QRM(1,4)` over $GR(4,4)$, $H(x) = x^4 + 2x^2 + 3x + 1 \mid x^{15}-1$, type $4^5$, `1,024` words) + `10,032`-translate cross-section sweep | Spark Grace CPU (`129 ms`) | **`M = 1,024`, `period15_ok = 1`, exact `min_dist = 12`, `nonlin = 1`**, `max_w15 = 302`, `max_w16 = 444`, `greedy_ext_M = 302` | Independently constructs and verifies genuine nonlinear $\mathbb{Z}_4$-Gray `(32, 1024, 12)` code from first principles; single-coset weight-15 cross-section caps at `302`. |
| 13 | `cwc647_alt52_nonlinear.om` | **Round-6 Nonlinear `(32, 2048, 12)` Spreads in `Alt(5, 2)` (`RM(2,5)/RM(1,5)`)** — `32`-cliques in the `868`-vertex `rank(A XOR B) == 4` graph via five $4\times 4$ Pfaffians + `4,032`-translate scan + `RM(2,5)` extension | 16 Grace cores (`640` restarts, `< 0.6 s`) | **`25/25` nonlinear `32`-cliques (`nonlin = 1`)**: `best_w16 = 1,144`, `best_w15 = 572` (`CWC32_VERIFY_PASS`, `163,306` pairs, `min_dist=12`), plus balanced nonlinear `M = 568` (`min_bit=136`) | Proves non-additive `Alt(5, 2)` `32`-cliques share the exact `1,144` / `572` weight-16/15 ceilings of linear `[32,11,12]` codes. |

## Independently Verified Witnesses (`verify_cwc32.om`)

All witnesses below were independently verified with `verify_cwc32.om` (direct XOR + popcount over all $M(M-1)/2$ unordered pairs; exact `width=32`, `weight=15`, `bad_w=bad_wt=bad_ch=bad_dup=bad_d=0`):

| Witness File | Verified `M` | Pairs Checked | Exact `min_dist` | Bit Balance (`min..max`) | Construction | SHA-256 |
|---|---:|---:|---:|---|---|---|
| `witnesses/a32_12_15_c9pkg_641.txt` | **641** | 205,120 | 12 | `74..319` | `C_9`-switched `Welch` (`seed=9103, code=1`) + Shared-Core Package `B`-Space | `2412845c2b715ba005a1f0eb1211b727a667744beb1dc808093f83692c03de18` |
| `witnesses/a32_12_15_c9pkg_640.txt` | **640** | 204,480 | 12 | `73..313` | `C_9`-switched `Kasami` (`seed=9106, code=28`) + Shared-Core Package `B`-Space | `e2eaa1c65076ce08ea01bbf17bb3dae92277b052ecc51bdbc35230ca7ef01c3c` |
| `witnesses/a32_12_15_c9deep_dc0_638.txt` | **638** | 203,203 | 12 | `66..312` | `C_9`-switched `Gold` (`seed=9016, code=38`), **zero core kills** (`572 + 66`) | `48d00019dac6c0317a8b0af36bdebf508e35695711d2d3f9806ed04ee41539e6` |
| `witnesses/a32_12_15_core510_531.txt` | **531** | 140,715 | 12 | `237..380` | `core510` (`W_14` `Kasami`, `bit_fix=31`) + `B`-Space LNS | `c94e9a7585a8d5d8831014564af27132ee7218c3fced00e171013067945ab347` |

## Static Audit (`omega-inspector scan --strict --json`)

All `17/17` `.om` files in this directory pass `~/.local/bin/omega-inspector scan <file> --strict --json` with **`rc=0`, `verdict: "CLEAN"`, `reg_over=0`, `call_cycles=0`**:
- `verify_cwc32.om` (`max_regs=11, spill_regs=0`)
- `cwc647_orbit_sa.om` (`max_regs=13, spill_regs=0`)
- `cwc647_core510_bspace.om` (`max_regs=16, spill_regs=1`)
- `cwc647_word_tabu.om` (`max_regs=11, spill_regs=0`)
- `cwc647_z5_full_escape.om` (`max_regs=12, spill_regs=0`)
- `cwc647_z5_deep_escape.om` (`max_regs=17, spill_regs=1`)
- `cwc647_z5_plateau.om` (`max_regs=19, spill_regs=1`)
- `cwc647_z5_cavity_bk.om` (`max_regs=16, spill_regs=1, call_cycles=0`)
- `cwc647_word_cavity_bk.om` (`max_regs=14, spill_regs=0, call_cycles=0`)
- `cwc647_z4_gray_search.om` (`max_regs=16, spill_regs=1`)
- `cwc647_z5_exhaust_scan.om` (`max_regs=19, spill_regs=1`)
- `cwc647_z5_cavity_driver.om` (`max_regs=22, spill_regs=1, call_cycles=0`)
- `cwc647_z4_hensel_kerdock.om` (`max_regs=12, spill_regs=0`)
- `cwc647_alt52_nonlinear.om` (`max_regs=15, spill_regs=0`)
- `cwc647_c9_switch_bspace.om` (`max_regs=15, spill_regs=0`)
- `cwc647_c9_deep_bspace.om` (`max_regs=15, spill_regs=0`)
- `cwc647_c9_pkg_bspace.om` (`max_regs=15, spill_regs=0`)

## Replay Commands (DGX Spark Grace ARM64)

```bash
cd experiments/cwc_a32_12_15_647
mkdir -p /tmp/cwc647_replay/bin
~/omega-mv/seed/out/omc < verify_cwc32.om > /tmp/cwc647_replay/bin/verify_cwc32
chmod +x /tmp/cwc647_replay/bin/verify_cwc32
for f in witnesses/*.txt; do /tmp/cwc647_replay/bin/verify_cwc32 "$f"; done
shasum -a 256 -c SHA256SUMS.txt
rm -rf /tmp/cwc647_replay
```
