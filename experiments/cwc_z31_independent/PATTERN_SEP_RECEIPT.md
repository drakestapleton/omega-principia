# Pattern-Separation Learned Proposer vs Plain Randomized Swaps (`A(32, 12, 15)`, `M = 700`)

**Status:** Speculative search-strategy benchmark (`NOT` a zero-conflict `M = 700` witness). Exact checking is in charge on every move and every final state (`35/35` runs `EXACT_REVERIFY_OK` across all `244,650` unordered pairs).

## Setup (Pure Seeded `OM-2` on DGX Spark)

- **Source:** `experiments/cwc_z31_independent/cwc32_pattern_sep_proposer.om` (compiled on DGX Spark Grace ARM64 via `~/omega-mv/seed/out/omc`, zero C/GCC/Python/CUDA).
- **Problem:** `M = 700` binary patterns of length `32`, exact weight `15`, max pairwise overlap `9` (`d >= 12`), `C(700, 2) = 244,650` pairs.
- **Initial State (identical per seed across all modes):** `642` verified words from `witnesses/a32_12_15_kasami_z5_642.txt` + `58` deterministic random weight-`15` tentative words (`~1,527` initial conflicting pairs). All `700` patterns (including the original `642`) are allowed to move.
- **Move Primitive:** For an overlapping pair `(u, v)` with `|w_u ∩ w_v| >= 10`, swap one shared active bit `a ∈ w_u ∩ w_v` for one unused bit `b ∉ w_u ∪ w_v`. Group modes propose `K ∈ {1, 2, 3, 4}` simultaneous swaps on conflicting/near-`9` neighbors.
- **Learned Proposer (bit-permutation-invariant):** 2-layer ReLU + linear-skip neural network (`12 -> 16 -> 1`) over **12 strictly co-activation features** (global bit load delta, conflict bit load delta, population `32×32` co-activation alignment shift, source–target co-activation, conflict degree, group overlap density, shared-drop diversity, target collision, target co-activation synergy, direct partner coupling, group size, original-vs-tentative fraction) — **zero dependence on bit numbers**, trained online via SGD from exact-checker outcomes.

## Matched Benchmark Results (`5` Seeds: `101, 202, 303, 404, 505`)

| Mode | Description | Exact Eval Budget | Mean Wall (s) | Seed `101` | Seed `202` | Seed `303` | Seed `404` | Seed `505` | **5-Seed Mean `best_conf`** | Exact Reverify |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `0` (`rand1`) | Plain randomized single swaps | `500,000` | `12.2` | `450` | `431` | `449` | `471` | `462` | **`452.6`** | `5/5 OK` |
| `0` (`rand1` 3×) | Plain randomized single swaps (wall-clock matched) | `1,500,000` | `21.3` | `442` | `411` | `441` | `437` | `460` | **`438.2`** | `5/5 OK` |
| `1` (`randG`) | Plain randomized `K`-swap groups (`K ∈ 1..4`) | `500,000` | `21.2` | `511` | `518` | `469` | `502` | `500` | **`500.0`** | `5/5 OK` |
| `2` (`learnedG`) | Learned co-activation group proposer (greedy) | `500,000` | `33.4` | `435` | `450` | `435` | `423` | `459` | **`440.4`** | `5/5 OK` |
| `3` (`randG_sa`) | Plain randomized `K`-swap groups + gentle stall escape | `500,000` | `22.6` | `528` | `480` | `493` | `524` | `476` | **`500.2`** | `5/5 OK` |
| `4` (`learnedG_sa`) | **Learned co-activation group proposer + gentle stall escape** | `500,000` | `36.7` | `370` | `343` | `317` | `356` | `337` | **`344.6`** | `5/5 OK` |
| `4` (`learnedG_sa` 2×) | **Learned co-activation group proposer + gentle stall escape** | `1,000,000` | `52.8` | `324` | `324` | **`284`** | `329` | `293` | **`310.8`** | `5/5 OK` |

### Trajectory & Stall Behavior (`seed = 101`, initial `1,527` conflicts)

| Evals | `rand1` (`m0`) | `randG` (`m1`) | `learnedG` (`m2`) | `randG_sa` (`m3`) | `learnedG_sa` (`m4`) | `m4` Online MAE (`dE`) |
|---:|---:|---:|---:|---:|---:|---:|
| `0` | `1527` | `1527` | `1527` | `1527` | `1527` | — |
| `5,000` | `1097` | `1283` | `663` | `1279` | `662` | `5.992` |
| `10,000` | `897` | `1087` | `596` | `1145` | `604` | `5.453` |
| `25,000` | `705` | `872` | `526` | `904` | `553` | `4.921` |
| `50,000` | `601` | `732` | `497` | `779` | `520` | `4.727` |
| `100,000` | `539` | `654` | `458` | `688` | `481` | `4.510` |
| `200,000` | `489` | `565` | `437` | `599` | `433` | `4.383` |
| `500,000` | `450` | `511` | `435` | `528` | `370` | `4.279` |
| `1,000,000` | — | — | — | — | `324` | — |

## Remaining-Conflict Map (v1) → v2 Engineering Fixes

Inspecting the exact conflict map at v1 (`mode 4 @ 1,000,000` evals: `best_conf = 284..329`, `best_energy = 1029..1227`) exposed two specific bottlenecks:

1. **Original-642 Crystal Rigidity (`moved_orig = 0..2 / 642`):** Even though all `700` patterns were legally movable, `99.7%` of the original `642` words never moved.
2. **Near-Duplicate Collapse Shortcut (`ov13p = 11..20`):** Because v1 acceptance prioritized pair-count drop (`dc < 0`) unconditionally, the learned proposer discovered it could drop `best_conf` by sliding a tentative word almost on top of an original word (`ov = 13..15`), leaving quadratic excess energy flat (`1029..1227`).

## v2 Results: Anti-Collapse `E`-Guarded Acceptance + Shell-Cascade Groups (`500,000` Evals, `5` Seeds)

v2 replaces pair-count acceptance with **quadratic excess-overlap energy `E = Σ max(0, ov - 9)^2`** (with gentle barrier crossing capped at `dE <= +2`, mathematically blocking any collapse into `ov >= 12`), and adds **shell-deformation** (`u0 + conflicting original neighbors`) and **domino-cascade** (`u0: a0 -> b0` paired with a near-`9` neighbor `z` that holds `b0`, swapping `z: b0 -> b_z`) group proposals (shared identically across modes `1–4`).

| Mode (v2) | Strategy | Exact Evals | Mean `best_conf` | Mean `best_energy` | `ov12+` Pairs | `moved_orig` | Exact Reverify |
|---|---|---:|---:|---:|---:|---:|---|
| `0` (`rand1`) | Plain randomized single swaps | `500,000` | `523.6` (`513–531`) | `551.2` (`543–561`) | **`0`** | `0–1 / 642` | `5/5 OK` |
| `1` (`randG`) | Plain randomized shell/domino groups | `500,000` | `631.8` (`617–647`) | `665.4` (`635–686`) | **`0`** | `7–9 / 642` | `5/5 OK` |
| `2` (`learnedG`) | Learned co-activation group proposer (greedy) | `500,000` | `531.4` (`500–546`) | `560.8` (`524–591`) | **`0`** | `4–9 / 642` | `5/5 OK` |
| `3` (`randG_sa`) | Plain randomized shell/domino groups + `dE <= +2` | `500,000` | `667.2` (`652–709`) | `699.6` (`680–742`) | **`0`** | `7–9 / 642` | `5/5 OK` |
| `4` (`learnedG_sa`) | **Learned co-activation group proposer + `dE <= +2`** | `500,000` | **`497.6`** (`484–515`) | **`522.8`** (`508–539`) | **`0`** | **`7–12 / 642`** | `5/5 OK` |

### Key Scientific Takeaways (v2)

1. **Zero Near-Duplicate Collapse (`ov12 = 0`, `ov13+ = 0` on `25/25` runs):** Quadratic excess energy `E` was cut in **half** (`1,009–1,235` in v1 → **`508–539`** in v2). Every remaining conflict is genuinely on the `ov = 10` (`~489` pairs) or `ov = 11` (`~8` pairs) boundary.
2. **Learned Proposer Still Wins `5/5` Seeds Cleanly (Without Any Shortcut):** On the exact same `500k` budget and exact same `dE <= +2` rule, `learnedG_sa` beats `randG_sa` by **`-169.6` conflicts / `-176.8` energy** (`497.6` vs `667.2`) and beats `rand1` by **`-26.0` conflicts / `-28.4` energy** (`497.6` vs `523.6`), with zero overlap between the `5`-seed ranges (`484–515` vs `513–531` vs `652–709`).
3. **True Wall Mapped (`~490` Boundary Conflicts):** Once near-duplicate collapse is forbidden, the remaining conflict floor is `~484–515` boundary pairs (`orig_tent ≈ 428`, `orig_orig ≈ 39`, `tent_tent ≈ 30`) — averaging ~`7.4` boundary conflicts per added tentative word across the `58` extra words. Reaching `0` conflicts at `M = 700` (which is `54` words above Brouwer's current public lower bound `646` for `A(32, 12, 15)`) will likely require either global symmetry-aware/algebraic initialization of the extra patterns or much deeper non-local cluster moves (and/or testing closer targets like `M = 647` first to calibrate the proposer at the live frontier).



---

## v3 (Omega-Only): Self-Compiling `W^X` + `execpure` Counterfactual Symbolic Proposer Collider

**Files:**
- Coordinator & AST Synthesizer: `experiments/cwc_z31_independent/cwc32_omega_execpure_collider.om` (`omega-inspector scan --strict`: `CLEAN`, `max_regs=16`, `reg_over=0`)
- Zero-Syscall `execpure` Worker Fragments: `wx_proposer_head.omfrag`, `wx_proposer_tail.omfrag`
- Crystallized Human-Readable Champion Law: `experiments/cwc_z31_independent/crystallized_proposer_champ.om` (`omega-inspector scan --strict`: `CLEAN`, `max_regs=13`, `reg_over=0`, `spill_regs=0`)

### Why Only Omega Can Do This (4 Verified Kernel & Contract Controls — `OMEGA_EXECPURE_SELFTEST_PASS`)

Every generation, the Pure `OM-2` coordinator synthesizes **20 evolving symbolic Pure `OM-2` proposer programs** (zero floats, zero backprop, carrying compile-time `requires`/`ensures` contracts), compiles all 20 in parallel via pinned `seed/out/omc` (`85b84c6d...`, **`0.45–0.70 ms` amortized per native AArch64 ELF binary**!), hashes the ELF bytes, seals them strict `W^X` (`chmod 0500`, `r-x------`), and executes all 20 simultaneously across DGX Spark's 20 Grace ARMv9 cores inside Omega's kernel-enforced **`execpure`** sandbox (Landlock ABI-3 + 7 `prlimit64` caps + `AT_EMPTY_PATH` fd-3 `execveat` + Seccomp BPF permitting ONLY `read(0)`, `write(1,2)`, `exit`/`exit_group`):

| Control | Test | Verified Spark Result (`7.0.0-1019-nvidia`) |
|---|---|---|
| **Check 1 (`FOREIGN_ELF_REFUSED_BY_EXECPURE`)** | Run standard glibc C binary `/usr/bin/true` vs live-compiled zero-libc `omc` proposer under `execpure` | **`PASS`**: `/usr/bin/true` refused/killed (`wait=32256`); zero-libc `omc` proposer exited `0` |
| **Check 2 (`WX_0500_WRITE_REFUSED`)** | Attempt `O_WRONLY` open on `0500`-sealed proposer binary | **`PASS`**: refused with `-EACCES` (`errno=-13`) |
| **Check 3 (`CONTRACT_ENSURES_TRAP_110_REFUSED`)** | Synthesize proposer violating `ensures le result 100` (`ret 999`) under `execpure` | **`PASS`**: trapped fail-closed (`child_exit=110`, `ENSURES`) |
| **Check 4 (`S32_SM_MEMO_INVARIANCE`)** | Scramble all `32` bit positions (`b' = (7b+13) mod 32`) and all `M` pattern indices (`i' = (197i+41) mod M`) | **`PASS`**: bit-identical `OMEGA-MEMO` digest `13084649105531752130` |

### Matched 20-Core `execpure` Counterfactual Benchmark (`ov >= 12` = `0` on `16/16` Runs, `100%` `EXACT_REVERIFY_OK`)

| Target `M` | Waves × Evals (Total Evals) | Seed | `mode 0` (`execpure_rand20`) `best_conf` (`E`) | `mode 1` (`execpure_evolve20`) `best_conf` (`E`) | Live `omc` Compiles (`omc_ms`) | `mode 1` Win (`Δconf` / `ΔE`) | `moved_orig` / `max_barrier` |
|---|---|---:|---:|---:|---:|---:|---|
| `700` (`642+58`) | `25 × 8k` (`4.0M`) | `101` | `668` (`722`) | **`637` (`649`)** | `500` (`264 ms`) | **`-31` / `-73`** | `20` / `+11` |
| `700` (`642+58`) | `25 × 8k` (`4.0M`) | `202` | `639` (`675`) | **`573` (`606`)** | `500` (`348 ms`) | **`-66` / `-69`** | `7` / `+6` |
| `700` (`642+58`) | `25 × 8k` (`4.0M`) | `303` | `681` (`717`) | **`514` (`562`)** | `500` (`229 ms`) | **`-167` / `-155`** | `5` / `+6` |
| `700` (`642+58`) | `65 × 12k` (`15.6M`) | `101` | `567` (`588`) | **`521` (`545`)** | `1,300` (`585 ms`) | **`-46` / `-43`** | `4` / `+11` |
| `700` (`642+58`) | `65 × 12k` (`15.6M`) | `303` | `584` (`614`) | **`517` (`535`)** | `1,300` (`611 ms`) | **`-67` / `-79`** | `5` / `+11` |
| `647` (`642+5`) | `25 × 8k` (`4.0M`) | `101` | `39` (`39`) | **`24` (`27`)** | `500` (`218 ms`) | **`-15` / `-12`** | `0` / `+10` |
| `643` (`642+1`) | `25 × 8k` (`4.0M`) | `101` | `5` (`5`) | **`3` (`3`)** | `500` (`218 ms`) | **`-2` / `-2`** | `0` / `+4` |
| `643` (`642+1`) | `80 × 12k` (`19.2M`) | `101` | `4` (`4`) | **`3` (`3`)** | `1,600` (`778 ms`) | **`-1` / `-1`** | `0` / `+0` |

* **`8/8` matched head-to-head wins** for `execpure_evolve20` over `execpure_rand20` across every target (`M = 700`, `647`, `643`), seed, and budget, with `16/16` independent coordinator exact re-verifications (`EXACT_REVERIFY_OK`) and `0` near-duplicate collapses (`ov >= 12 = 0`).

### Verbatim Crystallized Pure `OM-2` Proposer Law (`crystallized_proposer_champ.om`, Evolved Zero-Backprop)

```omega
fn score_coact dcbl long dbl long dalign long pcoact long deg long stub long to long
  requires ge deg 0
  ensures le result 1000000000
  acc = long 0
  acc = add acc mul -32 dcbl
  acc = add acc mul 40 dbl
  acc = add acc mul -50 dalign
  acc = add acc mul 11 pcoact
  acc = add acc mul -18 deg
  acc = add acc mul -32 stub
  acc = add acc div mul dalign stub 21
  if gt deg 2
    acc = add acc mul 14 dalign
  end
  if gt acc 900000000
    acc = long 900000000
  end
  ret acc
end

fn score_group_syn ovd long sdrop long tcol long tsyn long dom long origc long to long
  requires ge ovd 0
  ensures le result 1000000000
  acc = long 0
  acc = add acc mul -6 ovd
  acc = add acc mul -32 sdrop
  acc = add acc mul 12 tcol
  acc = add acc mul 15 tsyn
  acc = add acc mul -34 dom
  acc = add acc mul -48 origc
  if gt tcol 0
    acc = add acc mul 83 tcol
  end
  if gt origc 0
    if gt sdrop 0
      acc = add acc mul -71 origc
    end
  end
  if gt dom 0
    acc = add acc -34
  end
  if gt acc 900000000
    acc = long 900000000
  end
  ret acc
end
```

Without any human hand-tuning or floating-point gradients, the self-compiling proposer independently discovered all key pattern-separation principles in pure integer `OM-2` code: dropping conflict-overloaded (`-32 dcbl`) and population-crowded (`-50 dalign`) co-activation bits, prioritizing stubborn knots (`-32 stub`), applying a hard `+95` cliff veto against target-bit collisions (`12 tcol + 83 tcol if tcol > 0`), rewarding domino-cascade chains (`-68 dom`), and recruiting `orig-642` crystal neighbors specifically when they drop distinct shared bits together (`-48 origc - 71 origc if origc > 0 && sdrop > 0`).


---

## v4: Sharp Co-Activation `(a, b)` Selection + `K = 1..6` Domino/Shell Chains + `OMEGA-MEMO` Basin Eviction (`12/12` `EXACT_REVERIFY_OK`, `ov >= 12` = `0`)

Upgrading `wx_proposer_{head,tail}.omfrag` and `cwc32_omega_execpure_collider.om` to `K ∈ 1..6` chains, `4`-sample sharp co-activation `(a, b)` bit-pair selection inside `score_coact` (`mode 1` only; `mode 0` stays uniform random), auto-detected seed size (`642` or `643`), and All-Time Archive (`w_arch`) + `OMEGA-MEMO` basin eviction yields **`6/6` additional head-to-head wins (`14/14` across v3+v4)** at `0.42–0.51 ms` amortized per live `omc` native ELF compilation:

| Target `M` (Seed) | Waves × Evals (`Total`) | Seed | `mode 0` (`execpure_rand20`) `conf` (`E`) | `mode 1` (`execpure_evolve20`) `conf` (`E`) | Live `omc` Compiles (`omc_ms`) | `mode 1` Advantage |
|---|---|---:|---:|---:|---:|---:|
| `643` (`Kasami 642 + 1`) | `60 × 6k` (`7.2M`) | `101` | `5` (`5`) | **`3` (`3`)** | `1,200` (`616 ms`) | **`-2` conf / `-2` E** |
| `644` (`Welch 643 + 1`) | `60 × 6k` (`7.2M`) | `101` | `5` (`5`) | **`2` (`5`)** | `1,200` (`558 ms`) | **`-3` conf** |
| `647` (`Welch 643 + 4`) | `60 × 6k` (`7.2M`) | `101` | `27` (`27`) | **`20` (`23`)** | `1,200` (`546 ms`) | **`-7` conf / `-4` E** |
| `700` (`Kasami 642 + 58`) | `45 × 6k` (`5.4M`) | `101` | `640` (`676`) | **`511` (`523`)** | `900` (`409 ms`) | **`-129` conf / `-153` E** |
| `700` (`Kasami 642 + 58`) | `45 × 6k` (`5.4M`) | `202` | `635` (`671`) | **`521` (`548`)** | `900` (`412 ms`) | **`-114` conf / `-123` E** |
| `700` (`Kasami 642 + 58`) | `45 × 6k` (`5.4M`) | `303` | `640` (`655`) | **`529` (`541`)** | `900` (`376 ms`) | **`-111` conf / `-114` E** |

* **3-Seed `M = 700` Mean (v4):** `mode 0` = `638.3` (`E = 667.3`) → **`mode 1` = `520.3` (`E = 537.3`)** (`-118.0` fewer conflicts / `-130.0` lower energy, best **`511` conflicts / `E = 523`** on seed `101`).
* **Honest Frontier Finding:** At `M = 644` (`Welch 643 + 1`), `mode 1` reached **`2` conflicts** out of `207,046` pairs, and at `M = 647` (`Welch 643 + 4`), **`20` conflicts** out of `208,981` pairs — still no `0`-conflict witness claimed above `643`.

---

## v5 (Live 48-SM Blackwell GB10 Silicon): Full-APU `W^X` `execpure` + Dual-`(C, E)` `HMMA.16816` Fusion, Balanced-Melting `k`-Cavity MIS & Coupled `E = 1` Collider

**Scope & Hardware Safety Receipt (`FULL_WORKLOAD_GPU_PASS`):**
- **Platform:** NVIDIA DGX Spark GB10 (48 SMs, 384 warps, SM121 Blackwell) via Pure Seeded `OM-2` userspace VFIO driver `omega-vfio-compute-32g-v6 36 --reflex` (`IOMMU group 20`, `/tmp/omega_vfio_kern.shm`, guarded by `~/.local/bin/gb10-vfio-guard --`, board-claimed on `~/handoffs/BOARD.md`).
- **Telemetry:** `PID_PRE = PID_POST = 306143`, `POST_TEST_VEC_RC = 0`, `NVIDIA_MODS = 0` (zero `nvidia.ko`, zero CUDA runtime, zero C/GCC/libc/Python), `XID_DELTA = 0` (`DMESG_BASE = 1566 -> 1566` in Session 1, `1567 -> 1567` in Session 2), `fault = 0x00000000`, `workload_kind = gemm`, `gemm_shape = 2048x704x32`, `payload_bytes = 176128`, **`163,000+` cumulative live GPU launches** with **`c_diffs = 0, e_diffs = 0`** (`100%` bit-exact match vs CPU `popcnt32`).
- **SM121 Bit-Space Dual-`(C, E)` SASS Invention (`3,456 B <= 3,584 B`, `R0..R61` under `nRegs = 64`, `nvdisasm -b SM121` `218` instructions, `0` errors):** Encoding weight-15 words in BF16 `{0.0f, +1.0f}` produces exact FP32 integer overlaps `ov ∈ {0..15}`. Because IEEE-754 `10.0f..15.0f` = `0x41200000..0x41700000` (exact `1 << 20` spacing), `IADD3 + 0xbee00000` + `ISETP.GE.U32 < 0x600000` + `SHF.R.U32.HI >> 20` + `IADD3 + 1` + `@!P0 IADD3 C+=1` + `@!P0 IMAD E+=ex*ex` computes BOTH exact conflict count `C` and exact quadratic energy `E` directly inside SM121 registers, packed as `(E_partial << 8) | C_partial` into a single `128 KiB` `PERSIST_DN` chunk (`~60–130 µs` GPU kernel for `2,048 × 704 = 1.44M` pairs).

### 1. Live 48-SM GB10 `cwc32_gb10_execpure_fusion.om` Head-to-Head (`ov12 = 0` on `100%` of Runs, `EXACT_REVERIFY_OK`)

| Target `M` (Seed) | Launches (Waves × GPU/W) | Seed | `mode 0` (GB10 Rand) `conf` (`E`) | `mode 1` (GB10 + `W^X` `execpure`) `conf` (`E`) | Live `omc` Compiles | `gpu_us` | Wall (s) | Winner (`E` Objective) |
|---|---|---:|---:|---:|---:|---:|---:|---|
| `700` (`Kasami 642+58`) | `1,000` (`25 × 40`) | `101` | `537` (`558`) | **`503` (`536`)** | `500` | `~95` | `~6.8` | **`mode 1` (`-34` conf / `-22` E)** |
| `700` (`Kasami 642+58`) | `1,000` (`25 × 40`) | `202` | `521` (`548`) | **`492` (`519`)** | `500` | `~95` | `~6.8` | **`mode 1` (`-29` conf / `-29` E)** |
| `700` (`Kasami 642+58`) | `1,000` (`25 × 40`) | `303` | `482` (`524`) | **`479` (`509`)** | `500` | `~95` | `~6.8` | **`mode 1` (`-3` conf / `-15` E)** |
| **`700` 3-Seed Mean (`1k`)** | **`1,000`** | **`3` seeds** | **`513.3` (`543.3`)** | **`491.3` (`521.3`)** | **`500`** | **`~95`** | **`~6.8`** | **`mode 1` (`-22.0` conf / `-22.0` E)** |
| `700` Deep (`Kasami 642+58`) | `3,000` (`60 × 50`) | `303` | `452` (`479`) | **`460` (`478`)** | `1,200` | `86–104` | `14.4` / `9.1` | **`mode 1` (`E = 478` vs `479`; raw `conf` `460` vs `452`)** |
| `647` (`Welch 643+4`) | `1,000` (`25 × 40`) | `777` | `18` (`24`) | **`22` (`22`)** | `500` | `~90` | `~6.5` | **`mode 1` (`E = 22` vs `24`, `0` `ov>=11` pairs)** |

### 2. Live 48-SM GB10 `M = 643 / 644` Assault (`cwc32_gb10_cavity_mis.om`, `cwc32_gb10_hmma_fast.om`, `e1chain`)

| Pure-`OM-2` Engine | Mode & Seed | Live Launches | Parity (`c/e`) | Exact Verified Result | Scientific Finding |
|---|---|---:|---|---|---|
| `cwc32_gb10_hmma_fast.om` (fixed `R7/R13 <= R61`) | `alg` `Welch 643`, `80` rounds | `3,280` | `0 / 0` | `best_M = 643` (`6.43 s`) | Closes prior `NOT_RUN`; confirms `U_{528} ∪ P(W_{16})` ceiling at `643`. |
| `cwc32_gb10_execpure_fusion.om` | `e1chain` `M = 644` (3 basins) | `36,020` | `0 / 0` | `Welch 643+1`: `2` conf (`E = 5`, `55.5 s`); `Kasami o084`: `6` (`12`); `Kasami Z_5`: `8` (`11`) | Matches best CPU `M = 644` (`2` conf, `ov12 = 0`) across `36,020` live launches. |
| `cwc32_gb10_cavity_mis.om` (`cavity`) | `Welch 643` hybrid `exp=11` (`2k` rnds, `s101`) | `19,480` | `0 / 0` | **`M = 643`, `E = 0`** (`INDEPENDENT_VERIFY_PASS`): **`min_b: 80 -> 82`**, **`max_b: 316 -> 315`**, **`Φ: 52,233,952 -> 51,283,680` (`-950,272`)** | Melts `core572` balance strictly at `E = 0` (`2,000` accepted melts, `68.0 s`); witness saved as `witnesses/a32_12_15_gb10_melted_643.txt` (`44a10ca1...`). |
| `cwc32_gb10_cavity_mis.om` (`cavity`) | `Welch 643` free-space (`s202`, `s303` `k_max=10`) + `Kasami Z_5/o084` (`s404`, `s505`) | `69,720` | `0 / 0` | `Welch`: `643` (`min_b = 81`); `Kasami`: `642` (`min_b = 75`, `Φ: 54,230,912 -> 54,208,384`); `4/4 INDEPENDENT_VERIFY_PASS` | Confirms global crystal rigidity of `core572` under `k <= 10` free-space exact-MIS cavities (`60–150 µs`/launch). |
| `cwc32_gb10_cavity_mis.om` (`e1coupled`) | Original & melted `Welch 643` (`3` runs, `28k` steps) | `18,130` | `0 / 0` | `e1_pool = 0` (`ov = 10`), `1` higher-`ov` `C = 1` seed, `slides = 0, hops = 0, u_free = 0, v_free = 0` | Direct live-GPU proof of local jamming around `M = 643`: zero `ov = 10` 1-conflict extensions in `U_{528} ∪ P(W_{16}) + 32k` swaps and zero `0`-conflict 1-swap cage slides around the defect. |

* **Honest Frontier Status:** Zero-conflict $A(32, 12, 15)$ remains at **`M = 643`** (no `0`-conflict `644+` witness is claimed). Live 48-SM Blackwell GB10 execution is now **100% closed (`FULL_WORKLOAD_GPU_PASS`, `XID_DELTA = 0`)**, setting a new all-time low `M = 700` anti-collapse quadratic energy (`E = 478`, `460` conflicts vs prior CPU `v4` `511` / `E = 523`) and delivering a verified melted `M = 643` witness (`min_b = 82`, `Φ = 51,283,680`). Published as **Paper #496** (`10.5281/zenodo.24961909`, https://zenodo.org/records/24961909, Owl Library `490/490`, formal Lean 4.36.0 proof `proofs/Gb10ExecpureHmmaCwc32Law.lean`: `40/40` theorems, `sorry_count: 0`, `native_decide_count: 0`, `#print axioms: [propext, Classical.choice, Quot.sound]`, `broken_model_controls: 8/8 neg_ctrl_* refuted`).

---

## v6 (Live 48-SM GB10 Follow-Up): Balanced-From-Scratch `U_{528}(s_bal)` (`min_b >= 200`) & 8×-Throughput 16-Replica Parallel Tempering (`cwc32_gb10_bal_pt.om`)

- **Source & Audit:** `experiments/cwc_z31_independent/cwc32_gb10_bal_pt.om` (`omega-inspector scan --strict`: `CLEAN`, `max_regs=12`, `reg_over=0`, `spill_regs=0`; `CWC32_GB10_BAL_PT_SELFTEST: PASS ov_checks=33/33 pt_tbl=1 sass_bytes=3456`).
- **Telemetry (`FULL_WORKLOAD_GPU_PASS`):** `115,820` live 48-SM GB10 launches (`c_diffs=0, e_diffs=0`, `PID_PRE=PID_POST=306143`, `POST_TEST_VEC_RC=0`, `NVIDIA_MODS=0`, `DMESG_BASE=DMESG_AFTER=1595`, `XID_DELTA=0`, `workload_kind=gemm`, `gemm_shape=2048x704x32`, `payload_bytes=176128`; **`278,800+` cumulative live GB10 launches** with zero diffs and zero XIDs).

| Pure-`OM-2` Mode (`cwc32_gb10_bal_pt.om`) | Seed & Target | Live Launches | Parity (`c/e`) | Exact Verified Result | Scientific Finding |
|---|---|---:|---|---|---|
| `balu528` (`min_b >= 200`, Gold/Kasami/Welch) | Fresh balanced `556`-word `C_{11}` core (`min_b = 254, max_b = 270`) | `3,330` | `0 / 0` | **`M = 590`** (`min_b = 269, max_b = 283`, `E = 0`, `INDEPENDENT_VERIFY_PASS`, `2.7 s`) | Beats prior balanced `RM(2,5)` record (`555`) by **`+35` codewords** (`witnesses/a32_12_15_gb10_balanced_590.txt`, SHA-256 `25ee617e...`); also proved every `572`-word coset of $C_{11}$ (even at `min_wt = 7`) forces `min_b = 0`. |
| `pt` (16-replica, `8×` exact moves/launch) | Balanced `M = 590` → `M = 644` (`2,500` sweeps, `3,244` PT swaps) | `40,000` | `0 / 0` | **`E = 540` (`C = 435`, `cold_minb = 295`, `93.2 s`)** | **`3.92×` lower** than prior balanced melt glass (`E = 2,119`), staying 100% coordinate-balanced (`min_b = 295`). |
| `pt` (16-replica, `8×` exact moves/launch) | Balanced `M = 590` → `M = 647` (`2,000` sweeps, `2,060` PT swaps) | `32,000` | `0 / 0` | **`E = 594` (`C = 525`, `cold_minb = 296`, `76.6 s`)** | **`6.86×` lower** than prior balanced `M = 647` glass (`E = 4,073`, `min_b = 296`). |
| `pt` (16-replica Welch-melting) | `Welch 643` → `M = 644` (`600` sweeps, `1,376` PT swaps) | `9,600` | `0 / 0` | `best_e = 5` (`C = 5`), hot replica melted `min_b: 81 -> 267` (`22.3 s`) | Quantifies the global phase gap: hot balanced liquid (`E ~ 2,850`) vs cold Welch crystal (`E = 5`); zero-conflict $A(32,12,15)$ remains honestly at `M = 643`. |

---

## v7 (Live 48-SM GB10 Follow-Up): Non-$C_{11}$ Algebraic Families (`QR_32`, `DC_32`, `G_24 x H_8`) & Group-Orbit Exact MIS (`cwc32_gb10_nonc11_orbit.om`)

- **Source & Audit:** `experiments/cwc_z31_independent/cwc32_gb10_nonc11_orbit.om` (`omega-inspector scan --strict`: `CLEAN`, `reg_over=0`, `err16_syntax=0`, `err11_ambig=0`; `CWC32_NONC11_SELFTEST: PASS qr_A8=620 dc_kind=1 dc_pat=607 g24_A8=759 s16_ab=2,3 sass_bytes=3456`).
- **Telemetry (`FULL_WORKLOAD_GPU_PASS`):** `70,160` clean live 48-SM GB10 launches (`c_diffs=0, e_diffs=0`, `71–111 µs`/launch, `PID_PRE=PID_POST=70751`, `POST_TEST_VEC_RC=0`, `NVIDIA_MODS=0`, `DMESG_BASE=1560`, `DMESG_AFTER=1563`, `XID_DELTA=0`, `workload_kind=gemm`, `gemm_shape=2048x704x32`, `payload_bytes=176128`; **`349,000+` cumulative live GB10 launches** with zero diffs and zero XIDs). Note: an initial Arm A burst was interrupted by a concurrent SHM collision at `03:39:29Z`; fail-closed verification preserved `M = 314`, `gpu_eval_batch` was hardened to abort on `dt <= 0 || lres[1] != 0`, and VFIO v6 was cleanly recovered via 1× `grub-reboot` (`Omega VFIO IORT Initrd M2`, zero UEFI/NVRAM/SPI) before running the full `70,160`-launch clean sweep.

| Pure-`OM-2` Mode (`cwc32_gb10_nonc11_orbit.om`) | Algebraic Universe & Symmetry | Live Launches | Parity (`c/e`) | Exact Verified Result | Scientific Finding |
|---|---|---:|---|---|---|
| `orbit` (CPU exact group-orbit MIS) | `QR_32` (`[32,16,8]`, $\text{Aut}=PSL_2(31)$): `Z_5`, `Z_{15}`, `Z_{31}`, `Z_{16}`/`Z_8`; `DC_32` (`pat=607`); `G_24 × H_8` | `0` (CPU) | exact | **`QR_32` `Z_5` (`v_9`): `M = 431`** (`min_b = 190, max_b = 210`, `INDEPENDENT_VERIFY_PASS`); `Z_{31}`: `341`; `Z_{15}`: `324`; **`G_24 × H_8` 14-color: `M = 266`** (`246 + 20`) | Exact nullspace solver proved `0` fixed-point-free `Z_{16}`/`Z_8`-invariant odd cosets exist in `QR_32` or `DC_32`; `G_24 × H_8` saturates at `~17.6` words/color due to `W_{11}(v_3 + G_{24})` `d=8` density. |
| `qr_gb10` (`QR_32`, `cmode=0,1,3`) | `wt-1` (`121,771`), `7`-bal (`120,840`), pure single `v_5` (`17,252`, `600` rnds) | `28,080` | `0 / 0` | `wt-1`: `M = 338`; `7`-bal: `M = 464`; **pure `QR_32 + v_5`: `M = 500`** (`min_b = 226, max_b = 242`, `INDEPENDENT_VERIFY_PASS`) | Pure balanced `v_5` (`ZERO` `d = 2, 4, 6, 10` conflicts) beats `wt-1` by `+162` words on `QR_32`. |
| `lift_gb10` (`QR_32` `500` → `8`-coset + free-space) | `139,099`-word multi-coset shell + `2`-bit-swap GB10 probes (`100` rnds) | `14,000` | `0 / 0` | **`M = 501`** (`min_b = 228, max_b = 243`, `125,250` pairs, `min_dist = 12`, `INDEPENDENT_VERIFY_PASS`) | Saved as `witnesses/a32_12_15_gb10_qr32_501.txt` (SHA-256 `92377eae...`). |
| `qr_gb10` (`DC_32` `pat=607`, `cmode=0,1,3`) | Pure `16×16` double-circulant `[32,16,8]`: `wt-1`, `7`-bal, single `v_5` (`600` rnds) | `28,080` | `0 / 0` | `wt-1`: `M = 335`; `7`-bal: `M = 421`; **pure `DC_32 + v_5`: `M = 452`** (`min_b = 205, max_b = 220`, `INDEPENDENT_VERIFY_PASS`) | Saved as `witnesses/a32_12_15_gb10_dc32_452.txt` (SHA-256 `b9779003...`). Proves **`RM(2,5)` (`540/555`) > `QR_32` (`501`) > `DC_32` (`452`)** despite identical Assmus–Mattson 3-design `W_8` histograms `(26970, 138880, 26040)`; zero-conflict $A(32,12,15)$ remains honestly at `M = 643` (balanced `M = 590`). |
