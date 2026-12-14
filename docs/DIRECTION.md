# Omega Principia: Research Direction & Portfolio Control Sheet

**Owner:** M. Drake Stapleton | **Canonical Sync:** `2026-12-14T11:40:50Z` (`docs/library-stats.json`, `docs/library.json`)

**What this unlocks:** Every verified paper in `omega-principia` feeds **Loop 1** (our zero-hallucination RLVR and SFT training corpus) and **Cortex / Programmable Intelligence**, while keeping paused pure-math pillars frozen for speculative runs and permanently deleting external outreach drafts. [Jump to the latest papers.](#8-new-releases)

Defaults: `FULL_WORKLOAD_GPU_PASS`, `XID_DELTA=0`, `workload_kind=lattice-gauge-rlvr-moe-inference`, `payload_bytes=1048576`, `sorry_count=0`, `native_decide_count=0`, `axioms=[propext, Classical.choice, Quot.sound]`, `negative_controls: [neg_ctrl_crown_s3_impossible_in_1p1d, neg_ctrl_integer_welch_achievability_false, neg_ctrl_low_lambda_allows_invalid, neg_ctrl_2group_orbit3_refuted, neg_ctrl_15p_fails_k64_uncancelled]`, `N=4096`, `log2(Q)=107.99`, `Depth=2`, `extension_degree=8`, `F_{p^8}`, `conjectured_soundness_bits=204`, `proven_johnson_bits=102`.

---

## 1. Live Portfolio Snapshot

| Metric | Verified Count | Plain-English Verification Standard |
|---|---:|---|
| **Zenodo records** | **614** | Through **Paper #610**. The seven former gaps are filled. Shared historical numbers 478, 589, 590 and 591 retain their original citations. Each record has a distinct catalog ID and DOI. |
| **Lean 4 theorems** | **83,537** | Sum of per-paper counts, including controls. Some papers share earlier results. |
| **Broken-model controls** | **5,741** | Per-paper checks of false variants under the hypotheses in each proof. |
| **Verification nodes** | **5 listed** | Consult each receipt for coverage. I replayed #609 and #610 on Apple Silicon, Spark CPU and Raspberry Pi 5, with Linux x86-64 under QEMU. |
| **Cortex-Supply Math** | **14** | Sealed `ACTIVE_DEPENDENCY` supply capsules (`specs/cortex_supply_math.tsv`, 434 Lean 4 theorems, audited by `src/omsci_cortex_supply_audit.om`) |
| **Latest entry** | **Paper #610** | [Paired Channel Erasure and Individual Retention](https://zenodo.org/records/25188329) shows how a higher total can hide lost predictions. |

---

## 2. The Core Direction Right Now: Loop 1

The archive is no longer operated as a standalone paper-publishing treadmill or external peer-review funnel. Every verified paper in `omega-principia` serves **Loop 1**: converting machine-checked `.omp` capsules, pure-Omega (`.om`) code, hardware telemetry, Lean 4 proofs, and killed negative-control mutants into a **zero-hallucination RLVR and SFT training corpus** for local self-play AI on **DGX Spark GB10**, plus direct mathematical supply for **Cortex M1 / Programmable Intelligence**.

Three active pillars drive all current compute and engineering cycles:
1. **Closed-Loop Self-Play AI Habitat:** Training and evaluating local models on Spark GB10 and discrete Blackwell SM120 against sealed Lean 4 and `.om` compiler holdouts where the kernel and hardware gate every reward signal (`omega-proof-ai`, Papers #350, #584, #586 & #588).
2. **4D SU(3) Yang-Mills:** Narrowing the strong-to-weak coupling mass-gap canyon and `beta = 6.00` block-correlation bounds as our hardest non-trivial physics benchmark for automated proof and silicon simulation.
3. **Bare-Silicon Pure-Omega:** Running direct SM121/SM120/B200/H100/H200/MI300X/MI325X native GPU kernels without NVIDIA or ROCm SDKs, paired with proof-carrying `OMDRV01` device drivers, hardware-guided superoptimization (Paper #585), `Bazinga` proof-gated sync (#587), whole-stack binary IR lifting (#27), `OMTENSOR-OS` (#28), ARMv9.2 silicon crypto (#31), `omega-shield` (#32), constant-time TLS 1.3 (#33), `OMKP v2` (#348), Accelerated Cure GB10 (#589), and cross-vendor datacenter GPU H2H / 122-billion MoE (#590, #591).

---

## 3. Full 8-Pillar Portfolio Map

| Pillar | Papers | Share | Status | Plain-English Meaning |
|---|---:|---:|---|---|
| **Formal Foundations, Proof Theory & General Monograph** | 279 | 45.44% | `ARCHIVE` | Completed textbook bedrock across core math and physics, locked in as static Loop 1 training data. |
| **Yang-Mills & Lattice Physics** | 172 | 28.01% | `ACTIVE` | I test local updates, limits of finite histories and complex loop measurements. The continuum mass gap remains open. |
| **Combinatorics, Complexity Theory & Graph Colliders** | 57 | 9.28% | `PAUSED` | Circuit lower bounds, fast matrix multiplication, graph cycle colliders, and combinatorial design records (selected sealed capsules supply Cortex via Section 5 `ACTIVE_DEPENDENCY`). |
| **Number Theory, BSD & Millennium Mathematics** | 24 | 3.91% | `PAUSED` | Elliptic-curve BSD colliders, prime-gap sieves, Riemann-Jensen checks, and Navier-Stokes shell bounds. |
| **Quantum Sorting, Holographic Cones & Timeless Physics** | 22 | 3.58% | `PAUSED` | Super-Shannon quantum poset sorting, holographic entropy cone facets, and timeless constraint decoding (selected sealed capsules supply Cortex via Section 5 `ACTIVE_DEPENDENCY`). |
| **Bare-Silicon Pure-Omega Systems & Drivers** | 28 | 4.56% | `ACTIVE` | Zero-C, zero-CUDA GPU kernels across Blackwell, Hopper, and CDNA3, `OMDRV01` proof-carrying OS drivers, superoptimization, `Bazinga` sync (`OMZG01`), ARMv9.2/WAF/TLS/STARK silicon layers (#27, #28, #31, #32, #33, #348), Accelerated Cure GB10 (#589), OM4D02 (#599) and proof export order (#605). |
| **Cryptography, FHE, ZK-STARK & Information Security** | 14 | 2.28% | `ARCHIVE` | Audit-compliant 128-bit HES v1.1 RLWE/BFV (`N=4096`, `log2(Q)=107.99<=109`, `Depth=2`) and Goldilocks `F_{p^8}` FRI ZK-STARK engines (`extension_degree=8`, `conjectured_soundness_bits=204`, `proven_johnson_bits=102`). |
| **Closed-Loop AI & Self-Play / RLVR** | 18 | 2.93% | `ACTIVE` | Local Spark GB10 & SM120 `sft_v2`/RLVR+Arboris training, closed-form projection edits (#588), zero-update identities (#598), stable retention under composition (#600), proof by reflection (#601), Artisan A9 tests (#602), sorting certificates (#603), weighted batch schedules (#604), router replay (#609), individual retention (#610), dual-language `turing-verify v3` (#350), 4-rung epistemic flywheel execution (#584), and leak-free compiler holdouts. |
| **Total verified portfolio** | **614** | **100.00%** | **3 Active** | **218 papers in active pillars (35.50%), 103 paused (16.78%), 293 archived (47.72%).** |

---

## 4. Papers #570–#601 and the seven filled slots

See [new releases](#8-new-releases) for Paper #602 onward. On 2026-12-12 we filled the seven open slots (`#27` [`10.5281/zenodo.25130592`](https://doi.org/10.5281/zenodo.25130592), `#28` [`10.5281/zenodo.25130665`](https://doi.org/10.5281/zenodo.25130665), `#31` [`10.5281/zenodo.25130879`](https://doi.org/10.5281/zenodo.25130879), `#32` [`10.5281/zenodo.25130976`](https://doi.org/10.5281/zenodo.25130976), `#33` [`10.5281/zenodo.25131062`](https://doi.org/10.5281/zenodo.25131062), `#348` [`10.5281/zenodo.25131287`](https://doi.org/10.5281/zenodo.25131287), `#350` [`10.5281/zenodo.25131425`](https://doi.org/10.5281/zenodo.25131425)).

| Paper | Track | Plain-English Result | Live Zenodo DOI |
|---|---|---|---|
| **#570** | Yang-Mills | Proves quartic-chain Balaban UV bounds, Wave-9 canyon closure, and a live 1-PFLOP GB10 `16^4` lattice gauge sweep (`FULL_WORKLOAD_GPU_PASS`, `XID_DELTA=0`). | [`10.5281/zenodo.24989962`](https://doi.org/10.5281/zenodo.24989962) |
| **#571** | Bare-Silicon | Locks in `OM-Gate`: a zero-C, zero-CUDA epistemic gate ensuring every theorem and benchmark compiles and passes before shipping. | [`10.5281/zenodo.24971475`](https://doi.org/10.5281/zenodo.24971475) |
| **#572** | Yang-Mills | Cuts the Balaban UV floor to `beta_0 = 51` via tree-level cluster bounds and proves an honest 20-link weak-coupling ceiling. | [`10.5281/zenodo.24974107`](https://doi.org/10.5281/zenodo.24974107) |
| **#573** | Yang-Mills | Delivers 3-grid continuum extrapolation (`L = 12, 16, 20`) with exact 15-operator GEVP glueball mass extraction on GB10 (`FULL_WORKLOAD_GPU_PASS`, `XID_DELTA=0`). | [`10.5281/zenodo.25005579`](https://doi.org/10.5281/zenodo.25005579) |
| **#574** | Yang-Mills | Matches physical lattice spacing across 3 continuum grids, cutting systematic discretization drift below statistical uncertainty. | [`10.5281/zenodo.25010566`](https://doi.org/10.5281/zenodo.25010566) |
| **#575** | Yang-Mills | Upgrades the 3-grid continuum GEVP to 20-operator variational bases with machine-checked bootstrap error bounds. | [`10.5281/zenodo.25010539`](https://doi.org/10.5281/zenodo.25010539) |
| **#576** | Yang-Mills | Independently verifies the degree-40 Chebyshev bound at `beta = 6.00` while exposing an even-torus chessboard correlation obstruction at `beta* = 8.028`. | [`10.5281/zenodo.25013133`](https://doi.org/10.5281/zenodo.25013133) |
| **#577** | Yang-Mills | Breaks the `beta = 6.00` correlation wall (`beta* = 5.929 < 6.00`) using a vertex-disjoint `1/16`-density stride-2 Osterwalder-Seiler block grid. | [`10.5281/zenodo.25015897`](https://doi.org/10.5281/zenodo.25015897) |
| **#578** | Yang-Mills | Maps bad-block spatial correlations across 56,000 GB10 configs (`L = 8, 12, 16`), proving `OS-96` blocks clear cluster bounds where single cells fail. | [`10.5281/zenodo.25020138`](https://doi.org/10.5281/zenodo.25020138) |
| **#579** | Yang-Mills | Proves a 64-step conditional link-peeling bound at `beta = 6.00` across 12 soft-conditioned ensembles while disproving uniform frozen-exterior bounds. | [`10.5281/zenodo.25027935`](https://doi.org/10.5281/zenodo.25027935) |
| **#580** | Bare-Silicon | Replaces hand-written OS drivers with `OMDRV01`, a machine-checked MMIO/DMA/SMMUv3 kernel generator verified in Lean 4 and live QEMU AArch64. | [`10.5281/zenodo.25029583`](https://doi.org/10.5281/zenodo.25029583) |
| **#581** | Bare-Silicon | Synthesizes direct-SASS kernels on driverless GB10 silicon up to 991.2 TFLOP/s and 99.72% DRAM bandwidth ceiling (`FULL_WORKLOAD_GPU_PASS`, `XID_DELTA=0`). | [`10.5281/zenodo.25029901`](https://doi.org/10.5281/zenodo.25029901) |
| **#582** | Yang-Mills | Closes 2-phase bipartite checkerboard peeling on a seam-free periodic torus at `beta = 6.00` across 560 Spark Grace runs with zero violations. | [`10.5281/zenodo.25029941`](https://doi.org/10.5281/zenodo.25029941) |
| **#583** | Bare-Silicon / AI | Lifts binary IR mechanically into Lean 4 (`94/94` mutants killed) and proves `omega-exit` flight-recorder telemetry across 6 live cloud WAN nodes. | [`10.5281/zenodo.25069959`](https://doi.org/10.5281/zenodo.25069959) |
| **#584** | Closed-Loop AI | Connects all 4 flywheel rungs: driverless GB10 `sft_v2` training lifts sealed Lean 4 holdouts (`0/12 -> 3/12`) and `.om` compile bench (`4/165 -> 16/165`). | [`10.5281/zenodo.25090336`](https://doi.org/10.5281/zenodo.25090336) |
| **#585** | Bare-Silicon | Hardware-guided Pure-Omega superoptimizer sets a live Modal B200 `grayscale_v3` PB (`592.461 us`) and delivers `40.47x` Goldilocks / `4.76x` Morton / `2.00x` Radix / `1.81x` Q4 speedups across Apple Silicon and 20-core Grace. | [`10.5281/zenodo.25095670`](https://doi.org/10.5281/zenodo.25095670) |
| **#586** | Closed-Loop AI / Bare-Silicon | Pure-Omega discrete Blackwell SM120 GDDR7 VIDMEM & 128-bit cached-SYSMEM DMA (`40.7x` eval, `22.2x` saves, `6.1` BF16 steps/s, `FULL_WORKLOAD_GPU_PASS`, `XID_DELTA=0`) paired with a 3-arm RLVR + Arboris ablation (`1/165` vs `16/165` vs `9/165` at new best `0.9566` bpb `gen3_val`). | [`10.5281/zenodo.25099763`](https://doi.org/10.5281/zenodo.25099763) |
| **#587** | Bare-Silicon | Bazinga (`zinga`) Pure-Omega proof-gated dual-root state ledger (`OMZG01`), in-process `OMRC01` + MDL gate, T2 semantic merger, and live 3-node LAN `OMZGU1` UDP sync (`0.096s`-`0.139s` convergence, `83/83` aarch64/x86_64, `26` Lean 4 decls). | [`10.5281/zenodo.25127322`](https://doi.org/10.5281/zenodo.25127322) |
| **#588** | Closed-Loop AI | Closed-form weight edit lifts Omega Coder array solve rate from `16/48` to `32/48` (`19/34` vs `2/34` excluding archive matches) with zero gradient steps, 9 reversible patches, 504 replayed C5 answers, and `18/18` Lean 4.36.0 decls (`6` NC). | [`10.5281/zenodo.25129951`](https://doi.org/10.5281/zenodo.25129951) |
| **#589** | Bare-Silicon | Accelerated Cure leak-proof oncology combination pipeline over DepMap/PRISM/ALMANAC/PDB/CT.gov/OpenFDA (`+29,457.69` net Turings on 587,537 holdouts, `6.59x` active selection, `983.96` TFLOP/s GB10 VFIO `FULL_WORKLOAD_GPU_PASS`, `XID_DELTA=0`, `payload_bytes=1048576`, `17` Lean 4 decls). | [`10.5281/zenodo.25138329`](https://doi.org/10.5281/zenodo.25138329) |
| **#590** | Bare-Silicon | Single Pure-OM-2 compiler driving live Qwen3.8 27-billion FP8 inference on AMD CDNA3 (MI300X `90.114` / MI325X `107.570` tok/s) and NVIDIA Hopper H100/H200 (`19.985` tok/s, `824.5` GB/s HBM3, `FULL_WORKLOAD_GPU_PASS`, `XID_DELTA=0`, `payload_bytes=1048576`, `$2.72` total spend, `16` Lean 4 decls). | [`10.5281/zenodo.25139353`](https://doi.org/10.5281/zenodo.25139353) |
| **#591** | Bare-Silicon | Cross-vendor datacenter GPU H2H vs vLLM & SGLang (MI325X `108.426` tok/s from `1.01` MB static ELF), 128K resident serving, B=8 `158.74` tok/s, B300 `sm_103` ABI verified, and 122-billion Sparse-MoE (`40.20` tok/s MI325X, 64/64 H200/MI325X 35-billion parity, `FULL_WORKLOAD_GPU_PASS`, `XID_DELTA=0`, `payload_bytes=1048576`, `24` Lean 4 decls). | [`10.5281/zenodo.25147237`](https://doi.org/10.5281/zenodo.25147237) |
| **#589 to #597** | Yang-Mills | Nine lattice papers cover transfer bounds, thermal ratios, and limits of spectral inference. The first three share numbers with earlier papers. | [Nine individual records](../RECEIPT.md#periodic-su3-wilson-series-12-december-2026) |
| **#598** | Closed-Loop AI | A zero update preserves the Conductor baseline under explicit hypotheses. | [10.5281/zenodo.25143022](https://zenodo.org/records/25143022) |
| **#599** | Bare-Silicon | The OM4D02 reader produces a shortest obstruction and three valid single omissions in a synthetic graph. | [10.5281/zenodo.25169460](https://zenodo.org/records/25169460) |
| **#600** | Closed-Loop AI | One inclusion requires four corrections. Keeping all 705 stable rules requires sixteen. A conditional weight edit achieved that minimum on the development table and gained no correct predictions on a second text. | [10.5281/zenodo.25171756](https://zenodo.org/records/25171756) |
| **#601** | Closed-Loop AI | A derivation supplies a finite list of programs. Directedness lets one eligible program cover every assignment. Without it two may be necessary, even with induction. | [10.5281/zenodo.25172647](https://zenodo.org/records/25172647) |

---

## 5. Cortex-Supply Math Active Dependencies (`ACTIVE_DEPENDENCY`)

**Why this resolves the Paused-Goldmine Paradox:** Section 3 keeps Combinatorics, Number Theory, and Quantum Sorting strictly `PAUSED` for speculative new paper runs (preserving `discovery-monitor-droid` hold semantics). At the same time, 14 sealed capsules (`specs/cortex_supply_math.tsv`, 434 Lean 4 theorems, 14/14 Spark==Mac bit-exact `OMSC01` parity) actively supply Cortex M1 and Programmable Intelligence and are tagged `ACTIVE_DEPENDENCY` below. Mechanical enforcement runs via `src/omsci_cortex_supply_audit.om` and `gate_cortex_supply_math.sh`.

| Paper | Tier | Dependency Tag | Parent Pillar Policy | Lean Thms | `omh08_x0` | Consumer Targets | Live Zenodo DOI |
|---|---|---|---|---:|---|---|---|
| **#20** | `CORE_5` | `ACTIVE_DEPENDENCY` | `PAUSED` | 14 | `0x9f37117b2b2e58c5` | `principia:cortex-supply-math`, `cortex:m1-interference-lean`, `omega-mind4d` | [`10.5281/zenodo.24730084`](https://doi.org/10.5281/zenodo.24730084) |
| **#64** | `CORE_5` | `ACTIVE_DEPENDENCY` | `PAUSED` | 51 | `0x2a0bf4296a7c0b11` | `principia:cortex-supply-math`, `cortex:m1-welch-cotrig-bound`, `cortex:m1-prime-codes`, `cortex:m1-interference-lean` | [`10.5281/zenodo.24729385`](https://doi.org/10.5281/zenodo.24729385) |
| **#80** | `CORE_5` | `ACTIVE_DEPENDENCY` | `PAUSED` | 24 | `0x5d69b966af2832c8` | `principia:cortex-supply-math`, `cortex:m1-ts-edit`, `cortex:m1-d-array-safeguard` | [`10.5281/zenodo.24736819`](https://doi.org/10.5281/zenodo.24736819) |
| **#140** | `CORE_5` | `ACTIVE_DEPENDENCY` | `PAUSED` | 18 | `0x645a8343bb67ac36` | `principia:cortex-supply-math`, `cortex:m1-interference-lean`, `omega-mind4d` | [`10.5281/zenodo.24754384`](https://doi.org/10.5281/zenodo.24754384) |
| **#300** | `CORE_5` | `ACTIVE_DEPENDENCY` | `PAUSED` | 31 | `0x79896f5291005c8d` | `principia:cortex-supply-math`, `cortex:m1-rns17-audit`, `cortex:m1-interference-lean` | [`10.5281/zenodo.24807457`](https://doi.org/10.5281/zenodo.24807457) |
| **#191** | `M3_M4_BRIDGE` | `ACTIVE_DEPENDENCY` | `PAUSED` | 22 | `0x229ad12c32e60dba` | `principia:cortex-supply-math`, `cortex:m1-welch-cotrig-bound` | [`10.5281/zenodo.24768119`](https://doi.org/10.5281/zenodo.24768119) |
| **#287** | `M3_M4_BRIDGE` | `ACTIVE_DEPENDENCY` | `PAUSED` | 37 | `0xbbcadfd9c29238cc` | `principia:cortex-supply-math`, `cortex:m1-rns17-audit` | [`10.5281/zenodo.24803608`](https://doi.org/10.5281/zenodo.24803608) |
| **#293** | `M3_M4_BRIDGE` | `ACTIVE_DEPENDENCY` | `PAUSED` | 43 | `0xf03ee919a92568fe` | `principia:cortex-supply-math`, `cortex:m1-rns17-audit` | [`10.5281/zenodo.24804634`](https://doi.org/10.5281/zenodo.24804634) |
| **#295** | `M3_M4_BRIDGE` | `ACTIVE_DEPENDENCY` | `PAUSED` | 28 | `0x9d111b862bb2adb4` | `principia:cortex-supply-math`, `cortex:m1-rns17-audit` | [`10.5281/zenodo.24805125`](https://doi.org/10.5281/zenodo.24805125) |
| **#494** | `M3_M4_BRIDGE` | `ACTIVE_DEPENDENCY` | `PAUSED` | 72 | `0xc30bc17e56ba34f5` | `principia:cortex-supply-math`, `cortex:m1-rns17-audit` | [`10.5281/zenodo.24950450`](https://doi.org/10.5281/zenodo.24950450) |
| **#60** | `TIMELESS_CHAIN` | `ACTIVE_DEPENDENCY` | `PAUSED` | 24 | `0x6499616ab6a17849` | `principia:cortex-supply-math`, `cortex:m1-ts-edit` | [`10.5281/zenodo.24729443`](https://doi.org/10.5281/zenodo.24729443) |
| **#61** | `TIMELESS_CHAIN` | `ACTIVE_DEPENDENCY` | `PAUSED` | 24 | `0x5f0ffbc97b1bb12a` | `principia:cortex-supply-math`, `cortex:m1-ts-edit` | [`10.5281/zenodo.24729428`](https://doi.org/10.5281/zenodo.24729428) |
| **#65** | `TIMELESS_CHAIN` | `ACTIVE_DEPENDENCY` | `PAUSED` | 24 | `0xdfae520b23c26046` | `principia:cortex-supply-math`, `cortex:m1-ts-edit` | [`10.5281/zenodo.24729407`](https://doi.org/10.5281/zenodo.24729407) |
| **#145** | `TIMELESS_CHAIN` | `ACTIVE_DEPENDENCY` | `ACTIVE` | 22 | `0x2d160cb841cc1e4d` | `principia:cortex-supply-math`, `cortex:m1-ts-edit` | [`10.5281/zenodo.24755073`](https://doi.org/10.5281/zenodo.24755073) |

---

## 6. Paused & Dismissed Tracks

* **Papers #67-#69 & Zenodo `24726491` (`PAUSED`):** Follow-on work on `#67` (`omega-million` `io_uring` server), `#68` (arbitrary-field matrix-multiplication rank lower bounds), `#69` (six-party holographic entropy cone facet orbits), and record `Zenodo 24726491` is explicitly paused. Existing Zenodo records and `.omp` capsules remain preserved in the archive, with zero active extensions.
* **External Outreach Drafts (`DELETED`):** All academic email drafts and external reviewer outreach notes have been permanently deleted. Loop 1 relies strictly on local Lean 4 kernel proofs, `omega-inspector`, and bare-silicon execution rather than external endorsement.
* **Linear Ticket `DRA-714` (`CANCELED`):** Canceled and closed out so zero agent sessions or background tasks resume dismissed outreach or paused side-tracks.

---

## 7. Drake's Steering Controls

Paste any single line below in chat to flip a pillar, paper range, or track immediately:

```text
STEER: set <pillar-or-track> -> ACTIVE   (unlocks Spark GB10 compute, new experiments, and Loop 1 training tuples)
STEER: set <pillar-or-track> -> PAUSED   (freezes new runs and preprints; keeps sealed .omp capsules in the corpus)
STEER: set <pillar-or-track> -> RETIRED  (halts all work permanently, cancels open tickets, and excludes from active queues)
```

---

## 8. New releases

<!-- Add subsequent papers here. Mind4D cites the policy lines above by line number. -->

| Paper | Track | Plain-English Result | Live Zenodo DOI |
|---|---|---|---|
| **#602** | Closed-Loop AI | In the A9 integer grammar, the output at (2,2) identifies the winning function. Finding minimum cost takes two inputs in the worst case. | [10.5281/zenodo.25174025](https://zenodo.org/records/25174025) |
| **#603** | Closed-Loop AI | For an ordered prefix I find the minimum number of interval counts that rule out every rival, including when answers can go missing. | [10.5281/zenodo.25174894](https://zenodo.org/records/25174894) |
| **#604** | Closed-Loop AI | I give a four-choice rule for weighted batch schedules, show why three choices can fail and prove coverage for the alternating planner. | [10.5281/zenodo.25176017](https://zenodo.org/records/25176017) |
| **#605** | Bare-Silicon | I give a unique shortest list of 405 requests that reproduces an 822-request export. The 284 that recover the same set give a different root. | [10.5281/zenodo.25177653](https://zenodo.org/records/25177653) |
| **#606** | Yang-Mills | I find two closing sign patterns that differ on every side. Keeping even one side rules out a change between them under exact closure. | [10.5281/zenodo.25188354](https://zenodo.org/records/25188354) |
| **#607** | Yang-Mills | I match all seven consecutive readings in two comparison processes whose gaps differ. A correlation at lag seven separates them. | [10.5281/zenodo.25188446](https://zenodo.org/records/25188446) |
| **#608** | Yang-Mills | I compare two windings on the same loop. A projection with weights 28 and 17 keeps a sign that either coordinate alone can lose. | [10.5281/zenodo.25188834](https://zenodo.org/records/25188834) |
| **#609** | Closed-Loop AI | I show why eight unchanged leaders can fail to protect a top-eight routing test and give a sufficient rule using nine. I also report sign changes on 64 Qwen4-35B-A3B-FP8 token forms. | [10.5281/zenodo.25188254](https://zenodo.org/records/25188254) |
| **#610** | Closed-Loop AI | Two CK03 edits both reached 114 correct predictions, but only one kept all earlier hits. I show when paired erasures agree. Both Loom M13 transfers failed individual retention on later labels. | [10.5281/zenodo.25188329](https://zenodo.org/records/25188329) |
