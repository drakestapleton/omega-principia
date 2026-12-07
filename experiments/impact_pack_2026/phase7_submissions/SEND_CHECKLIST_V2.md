# Master External Submission Checklist v2 (`SEND_CHECKLIST_V2.md`)

**Author & Sender:** M. Drake Stapleton (`drake@aienos.com`, ORCID `0009-0002-6890-7111`)  
**Audit Date (UTC):** `2026-12-07`  
**Status:** **7 verified external world-record submission packets ready below — ZERO emails sent and ZERO new external PRs opened automatically.** All existing tarballs in `experiments/impact_pack_2026/ready_to_email/` remain byte-for-byte untouched.

---

## What This Unlocks Today

This checklist puts all **7 verified external world-record packets** in one ranked dispatch sheet—combining the **3 brand-new Phase-7 breakthroughs** (unconditional 3-prime gaps $H_2 \le 182{,}468$ + 4-channel $M_{50,1/25} = 4.005404$, Open Erdős Problem #302 $< 0.850720$, and reclaimed `CA(2864; 3, 15, 12)`) with the **4 audited Dec-6 bundles** (Brouwer CWC, Lille FMM refreshed with `fmm-schema.json`, `codetables.de` QECC, and LABS). Every new packet unpacks standalone and verifies from scratch in 0.2–30 seconds with standard-library Python 3 (zero third-party packages, zero floats on certified bounds) AND with a standalone pure seeded Omega (`OM-2`) verifier confirmed bit-identical across Apple Silicon macOS and DGX Spark Grace AArch64.

---

## Live Status of Active External PR (`chrispbsmolen/ca-tools#199`)

- **PR URL:** `https://github.com/chrispbsmolen/ca-tools/pull/199` (HTTP `200`)
- **Live Status (checked once via `gh pr view 199 -R chrispbsmolen/ca-tools` on `2026-12-07`):**
  - **`state: MERGED`** at **`2026-12-07T00:45:36Z`** (`5/5` active GitHub Actions checks **`SUCCESS`**, including `verify`: `Result: PASS. 14 of 14 claims passed`, **`-148` rows saved**).
  - Live merged `submissions/stapleton-omega-2026-12/claims.csv` returns HTTP `200` on `main`; the repository automation commented at `2026-12-07T12:40:55Z` (`Applied: 14 rows appended to table/ca_table.csv`).
- **Reclaimed Follow-Up Readiness (`CA(2864; 3, 15, 12)`):**
  - Live `table/ca_table.csv` (`main`, `2026-12-07`) still lists **`N = 2912`** (`pr-91`, Justus Jeserigk) as the best entry for `(t=3, v=12, k=15)`, while upstream PR `#191` proposed `N = 2897`.
  - My reclaimed witness `CA_2864_3_15_12.txt` (SHA-256 `11c8b415c42cfadfad5f86ba29b81a9e18bef1efa17d89931c3d61664358aebc`) strictly beats live `2912` by **`-48` rows** (and beats PR `#191`'s `2897` by **`-33` rows**), with `0` missing of `786,240` ordered 3-tuples. It is packaged below as **Rank #3** (`ca2864_followup.tar.gz`) with full Justus Jeserigk starting-array lineage credit and exact PR #199 `claims.csv` schema.

---

## Ranked Dispatch Table (Ordered by Immediate External Impact)

| Rank | Breakthrough & Headline Margin | Channel & `To:` | Exact `Subject:` / PR Title | Archive Path (`.tar.gz`) | Size | Verified Archive SHA-256 | Ready Draft / Guide |
|---:|:---|:---|:---|:---|---:|:---|:---|
| **1** | **Polymath8b Unconditional 3-Prime Gaps $H_2 \le 182{,}468$ ($M_{16000,0} = 8.002966 > 8$, $2.18\times$ vs $398{,}130$, $2.17\times$ vs Stadlmann $396{,}504$) & 4-Channel $M_{50,1/25} = 4.005404 > 4.0043$** | Email: **Terence Tao** (`tao@math.ucla.edu`), **James Maynard** (`james.maynard@maths.ox.ac.uk`) | `Exact-BigInt sieve certificates: unconditional M_{16000,0} > 8 (H_2 <= 182,468) and 4-channel M_{50,1/25} = 4.005404` | `experiments/impact_pack_2026/phase7_submissions/polymath8b_h2_182468_m50_4ch.tar.gz` | `105 KB` (`107,922` B) | `398406e12a6efb257da096e50104c33802fbdc887b71e61634650b94966b9a30` | `polymath8b_h2_182468_m50_4ch/EMAIL_DRAFT_TAO_MAYNARD.md` |
| **2** | **Open Erdős Problem #302 `< 0.850720`** ($5975129\ldots / 7023614\ldots = 0.8507199251\ldots$; $-0.010132$ vs $0.860852$, $-0.049280$ vs $9/10$; full 112,476-gadget / 204-jump witness, 2s checker) | Email: **Thomas Bloom** (`erdosproblemsonline@gmail.com`) + Forum: `https://erdosproblems.com/302` *(NO PR to `teorth/erdosproblems`)* | `Erdős Problem #302: Independently verifiable exact-rational upper bound < 0.850720 (2s Python3 checker + full witness)` | `experiments/impact_pack_2026/phase7_submissions/erdos302_p31_0850720.tar.gz` | `2.9 MB` (`3,030,594` B) | `0a4a94d0a66a8104ffa1d3f4b6ad7ac341aed6f8bc5c51def95be1b7b98385fe` | `erdos302_p31_0850720/EMAIL_DRAFT_BLOOM.md` & `FORUM_POST_ERDOS302.md` |
| **3** | **Reclaimed `CA(2864; 3, 15, 12)`** (`-48` rows vs live `ca_table.csv` `2912`, `-33` vs PR `#191` `2897`; follows merged PR `#199`) | Fork PR #2: `https://github.com/chrispbsmolen/ca-tools` (`submissions/stapleton-omega-2026-12-ca2864/`) | `Add CA(2864; 3, 15, 12) (-48 rows vs live table 2912, -33 vs PR #191)` | `experiments/impact_pack_2026/phase7_submissions/ca2864_followup.tar.gz` | `30 KB` (`30,649` B) | `5c4b72199aabed3308a385cf7d29e61dfab58e3632dbb2fbdb66a43147e4aa06` | `ca2864_followup/PR_DRAFT_CA2864.md` |
| **4** | **Brouwer Binary Constant-Weight Codes (`13/13` live-unbeaten, `+104` codewords)** (`A(30,10,15) >= 1523`, `+65`; checked vs `Andw.html`) | Email: **Andries E. Brouwer** (`aeb@cwi.nl`) | `13 new lower bounds for binary constant-weight codes A(n,d,w) (checked against Andw.html, Dec 6, 2026)` | `experiments/impact_pack_2026/ready_to_email/brouwer_cwc_13_unbeaten.tar.gz` *(untouched)* | `82 KB` (`84,183` B) | `f6d45ec791f4d4f793eca318ab2613eec476f5a9f5e0e937e5929729a3275215` | `../packets/brouwer_cwc_13_unbeaten/EMAIL_DRAFT_BROUWER.md` |
| **5** | **Lille Fast Matrix Multiplication (`71/71` live-unbeaten, `-3,337` multiplications)** (`<9,16,19:1674>`, `<9,16,32:2676>`, plus new `fmm-schema.json` from commit `7570ea9a`) | Email: **Alexandre Sedoglavic** (`alexandre.sedoglavic@univ-lille.fr`) | `71 new exact matrix multiplication schemes over Z_T = {-1,0,+1} and Z[1/2] (verified vs live fmm.univ-lille.fr, Dec 6, 2026)` | **Recommended v2 (with `fmm-schema.json`):** `experiments/impact_pack_2026/phase7_submissions/lille_fmm_71_unbeaten_v2_schema.tar.gz`<br>**Original (untouched):** `experiments/impact_pack_2026/ready_to_email/lille_fmm_71_unbeaten.tar.gz` | `754 KB` (`772,188` B)<br>`752 KB` (`770,075` B) | `8f0b0d31fff4510fb2b0a2c52228d0651e4de3660aaa4048d2b43bc4d093aa45`<br>`c837f87219bc371e3dec3d00d5424ce9eddcea0e85b5033ecefb9f0fbfcd0d7c` | `../packets/lille_fmm_71_unbeaten/EMAIL_DRAFT_LILLE.md` |
| **6** | **`codetables.de` Binary QECC (`8` roots spanning `162` entries, `+1` distance)** (`[[189,131,10]]_2`, `[[252,192,10]]_2`, `[[189,137,9]]_2`, + Magma verifier) | Email: **Markus Grassl** (`markus.grassl@ug.edu.pl`) | `New binary QECC lower bounds ([[189,131,10]]_2, [[252,192,10]]_2, [[189,137,9]]_2, + 5 roots spanning 162 entries; checked live Dec 6, 2026)` | `experiments/impact_pack_2026/ready_to_email/codetables_qecc_162_unbeaten.tar.gz` *(untouched)* | `15 KB` (`15,567` B) | `38d04d4818dc70ae498590ee5d41bb321677a8554663a033d35758c96e74965a` | `../packets/codetables_qecc_162_unbeaten/EMAIL_DRAFT_CODETABLES.md` |
| **7** | **LABS World Records (`N=235` skew-symmetric `E=3005, F=9.1889`, `-96`, + 7 W5 records `-1,260` energy)** (axiom-free Lean 4.36.0 proof `LabsWorldRecordsW5.lean`) | Email: **Janez Brest** (`janez.brest@um.si`), **Borko Bošković** (`borko.boskovic@um.si`), **Miroslav Dimitrov** (`miroslav.dimitrov@math.bas.bg`) | `New LABS world records: skew-symmetric N=235 (E=3005, F=9.1889, -96) + 7 records N in [376, 442] (-1,260 total)` | `experiments/impact_pack_2026/ready_to_email/labs_n235_w5_unbeaten.tar.gz` *(untouched)* | `2.2 KB` (`2,236` B) | `4e77fba241c5348bd9d8f1826ae3e4f5e9f4b868a6ee813f351bfea180cb82e4` | `../packets/labs_n235_w5_unbeaten/EMAIL_DRAFT_LABS.md` |

---

## Verified Standalone Command Receipts (New Phase-7 Packets)

Every Phase-7 archive was unpacked into a fresh empty directory (`/tmp/p7_unpack_verify`), checked via `shasum -a 256 -c SHA256SUMS.txt`, verified via standard-library Python 3, scanned via `omega-inspector scan --strict`, and executed natively on BOTH Apple Silicon macOS (`a64macos`) and DGX Spark Grace CPU (`aarch64`, zero GPU touch) with bit-exact stdout parity:

| Packet | Fresh-Unpack Python 3 Stdlib Verification (Zero Floats on Bounds) | `omega-inspector scan --strict` (Pure OM-2) | Cross-Architecture Bit-Exact Parity (`MacBook == Spark Grace` Stdout SHA-256) | Tamper / Negative Controls |
|:---|:---|:---|:---|:---|
| **1. `polymath8b_h2_182468_m50_4ch`** | `python3 verify_polymath8b_exact.py` -> `ALL_CHECKS_PASSED=1` (`29.88 s`; SHA-256 `c49ed286...`) | `verify_polymath8b_phase7.om` (`b96a2d6f...`): **`CLEAN`** (`functions=109, max_regs=14, reg_over=0, spill_regs=0, eager_bounds=0, call_cycles=0`) | **`fe47809e899c0ff5a840221b7685f7e109100fe534b647278536e97a6f87b280`** (`ALL_PURE_OM2_CHECKS_PASSED=1`, exact match MacBook == Spark) | **6/6 PASS** (untilted $g \to 0<8$; 1-weight flip SHA mismatch; $P_4=0 \to 3.895683<4$; all-0 tamper $\to 3.917280<4$; corrupt $k=16000$ & $k=50$ tuples blocked mod 2) |
| **2. `erdos302_p31_0850720`** | `python3 verify_erdos302_exact.py` -> `ALL_ERDOS302_CHECKS_PASSED=1` (`2.02 s`; SHA-256 `2d48a55b...`) | `verify_erdos302_phase7.om` (`f6797eae...`): **`CLEAN`** (`functions=63, max_regs=12, reg_over=0, spill_regs=0, eager_bounds=0, call_cycles=0`) | **`9a84206c381d58fccf4c5e95deefeb3e99a63d91f8b1d5aed37462b8d4218761`** (`ALL_PURE_OM2_ERDOS302_CHECKS_PASSED=1`, exact match MacBook == Spark) | **6/6 PASS** (bad triple `(2,3,5)`; collapsed kite; collapsed Crown-8; bad SC10 pair `{A,H}`; inflated dual & fake `K=6`; honest `> 0.8500`) |
| **3. `ca2864_followup`** | `python3 verify_ca2864.py` -> `ALL_CA2864_CHECKS_PASSED=1` (`0.20 s`; SHA-256 `526b89e9...`) | `verify_ca2864.om` (`0028167a...`): **`CLEAN`** (`functions=15, max_regs=11, reg_warn=0, reg_over=0, spill_regs=0, eager_bounds=0, call_cycles=0`) | **`bd06847267935d0543bd00eb19c16a923415838a3d0cc5a5fc4dc707a32512d0`** (`ALL_PURE_OM2_CA2864_CHECKS_PASSED=1`, exact match MacBook == Spark) | **3/3 PASS** (drop row 0 -> `171` missing; flip cell `(0,0)` -> `3` missing; out-of-range symbol `12` rejected) |

---

## Master Refresh Audit — Schema, Untouched Archives & Live HTTP `200` Check (`2026-12-07`)

### 1. Commit `7570ea9a` Lille FMM JSON Schema Audit
- File: `experiments/impact_pack_2026/packets/lille_fmm_71_unbeaten/fmm-schema.json`
- SHA-256: `9f075d50ce63e2af0e8be860cdb7a0b5ffe6c2d3c95989e7bfb685616323ec4b` (`5,032` bytes, valid JSON Schema, top-level keys `['$schema', '$id', 'title', 'description', 'type', 'required', 'properties', '$defs']`).
- Live GitHub permalink: `https://github.com/drakestapleton/omega-principia/blob/7570ea9a5c01dbb027b3534c0d9c10120609d887/experiments/impact_pack_2026/packets/lille_fmm_71_unbeaten/fmm-schema.json` (**HTTP `200`**).
- Because the original `experiments/impact_pack_2026/ready_to_email/lille_fmm_71_unbeaten.tar.gz` predates commit `7570ea9a`, I preserved it byte-for-byte untouched and staged `lille_fmm_71_unbeaten_v2_schema.tar.gz` (SHA-256 `8f0b0d31fff4510fb2b0a2c52228d0651e4de3660aaa4048d2b43bc4d093aa45`) inside `phase7_submissions/` with `fmm-schema.json` included.

### 2. Primary External URLs & Zenodo DOIs Verified HTTP `200` (`2026-12-07`)

All **43/43 distinct cited Zenodo DOIs** across the 4 existing bundles and 3 new Phase-7 packets plus all primary external target URLs were verified live **HTTP `200`** on `2026-12-07`:

- **Primary Phase-7 & Reference URLs (all live HTTP `200`):**
  - Paper #492 (`10.5281/zenodo.24943288`, Polymath8b `H_2 <= 182,468`, 4-ch `M_{50,1/25}`, Erdős #302 `< 0.850720`, `CA(2864)`): `https://zenodo.org/records/24943288`
  - Paper #482 (`10.5281/zenodo.24909567`, Phase-6 Erdős #302 `< 0.851938` & reclaimed `CA(2864; 3, 15, 12)`): `https://zenodo.org/records/24909567`
  - Paper #478 (`10.5281/zenodo.24908513`, Phase-5 Erdős #302 `< 0.855802`): `https://zenodo.org/records/24908513`
  - Paper #471 (`10.5281/zenodo.24906382`, Phase-4 Erdős #302 `< 0.859996`): `https://zenodo.org/records/24906382`
  - LABS W5 (`10.5281/zenodo.24748121`, `N=235` + 7 records): `https://zenodo.org/records/24748121`
  - Merged PR `#199` (`chrispbsmolen/ca-tools`): `https://github.com/chrispbsmolen/ca-tools/pull/199`
  - Open Erdős #302 page: `https://erdosproblems.com/302`
  - Polymath8b reference: `https://arxiv.org/abs/1407.4897`
  - Stadlmann (2022) reference ($H_2 \le 396{,}504$): `https://arxiv.org/abs/2212.10867`
  - External canonical tables: `https://www.win.tue.nl/~aeb/codes/Andw.html`, `https://fmm.univ-lille.fr/`, `https://www.codetables.de/`
- **Complete 43/43 Cited Zenodo Record IDs Confirmed HTTP `200` (`10.5281/zenodo.<ID>`):**
  `24748121`, `24765445`, `24765817`, `24766040`, `24766063`, `24766181`, `24766202`, `24766421`, `24766898`, `24767259`, `24767267`, `24767274`, `24767295`, `24767422`, `24767806`, `24767972`, `24768942`, `24770388`, `24770556`, `24770766`, `24770844`, `24770917`, `24771159`, `24771241`, `24771326`, `24772322`, `24772755`, `24772820`, `24772883`, `24773093`, `24773101`, `24773104`, `24773141`, `24773182`, `24773192`, `24773229`, `24773241`, `24785485`, `24787920`, `24906382`, `24908513`, `24909567`, `24943288`.

---

## Anti-Overclaim & Provenance Verification

- **Anti-Overclaim & Lean 4 Companion Provenance:**
  - Paper #492 companion Lean 4.36.0 / Mathlib4 formalization (`proofs/OmegaPhase7ExactLaw.lean` & `proofs/mathlib_r7/OmegaPhase7MathlibLaw.lean`): `101` theorems, `sorry_count: 0`, `native_decide_count: 0`, `axioms: [propext, Classical.choice, Quot.sound]`, `42` broken-model negative controls (`neg_ctrl_*`) refuted. Companion LABS proof `proofs/LabsWorldRecordsW5.lean`: `sorry_count: 0`, `native_decide_count: 0`, `axioms: []` (axiom-free).
  - Polymath8b: cites BOTH Polymath8b ($H_2 \le 398{,}130$) and Julia Stadlmann (`arXiv:2212.10867`, $H_2 \le 396{,}504$); writes $H(16{,}000) \le 182{,}468$ (not `=`); states exact rational digit counts (`475`-digit for $M_{50,1/25}$, `507/506`-digit for $M_{54,0}$); cites Bombieri–Vinogradov and Polymath8b Theorems 3.2 and 3.12 as external analytic inputs; explicitly separates Lean 4 algebraic theorems from the standalone dual exact verifiers.
  - Erdős #302: explicitly states that Problem #302 and the $1/2$ conjecture remain open, explicitly proves $> 0.8500$ via negative control `NC6`, and honors `teorth/erdosproblems` `CONTRIBUTING.md` (email to Thomas Bloom + forum post, zero invalid GitHub PR).
  - Covering arrays: credits Justus Jeserigk's `CA_2912_3_15_12.txt` (`pr-91`) explicitly in `claims.csv` and `PR_DRAFT_CA2864.md`, and notes both live `2912` (`-48`) and PR `#191` `2897` (`-33`).
- **Solo-Author Voice & Tooling Disclosure:** Every draft uses first-person singular (`I`/`my`/`me`) for M. Drake Stapleton as sole human author, with transparent non-author AI tooling disclosure and zero AI co-authorship.
- **License:** `Apache-2.0 WITH LLVM-exception`.
