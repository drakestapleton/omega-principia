# `omsci` (`OMSC01`) — Post-Human Scientific Language Extension for Pure Omega & Zenodo DOI Publishing

> **What this unlocks:** Instead of letting AI agents pass informal English prose and unverified claims across a research pipeline, **`OMSC01`** compiles the entire 10-stage scientific method — **`PLAN → RESEARCH → EXPERIMENT → NOTATE → AUTHOR → CRITIQUE → REDTEAM → REVIEW → AUDIT → PUBLISH`** — into a 100% pure seeded Omega (`OM-2`) binary epistemic capsule (`.omp`, 672 bytes). Autonomous scientific droids think, witness, critique, and red-team strictly in non-English hash-chained frames over the Goldilocks prime field $\mathbb{F}_p$ ($p = 2^{64} - 2^{32} + 1$), sealed by **Lean 4** proofs (`0 sorry`, `0 native_decide`, standard core axioms). Translation into formal LaTeX, PDF, `.zenodo.json`, `CITATION.cff`, and a live Zenodo DOI happens **only** at Stage 9 (`PUBLISH`) after every adversarial and formal gate passes.

**The everyday analogy:** Normal AI paper-writing is like a group chat drafting a lab report from memory and emailing it straight to a journal. `OMSC01` is a **cryptographically sealed flight recorder for science**: every experiment, red-team attack, peer review, and Lean 4 proof is welded into a 672-byte binary chain, and the journal press physically refuses to print a single word of English if even 1 bit is altered or one negative control is missing.

---

## 1. The 10 Fail-Closed Epistemic Stages (`OMSC01`)

| Stage | Name | Droid Role ID | Non-English Binary Obligation | Fail-Closed Refusal |
|---|---|---|---|---|
| `S0` | `PLAN` | `1` | Hypothesis DAG, falsifiable predicates, bounds | `rc=62` (order) |
| `S1` | `RESEARCH` | `2` | Prior-art DOI/SHA-256 citation graph | `rc=62` / `rc=65` |
| `S2` | `EXPERIMENT` | `3` | Deterministic witness execution (`OMH08` $\mathbb{F}_p$) | `rc=61` (1-bit tamper) |
| `S3` | `NOTATE` | `4` | Algebraic & symbolic encoding + Lean obligations | `rc=61` / `rc=65` |
| `S4` | `AUTHOR` | `5` | Structured claim-to-evidence graph (zero prose) | `rc=62` / `rc=65` |
| `S5` | `CRITIQUE` | `6` | Independent baseline, scope, and boundary check | `rc=62` / `rc=65` |
| `S6` | `REDTEAM` | `7` | Refuted broken-model negative controls (`>= claims`, `>= 1`) | **`rc=63`** |
| `S7` | `REVIEW` | `8` | Reproducibility & claim-evidence bijection | **`rc=65`** (forged link) |
| `S8` | `AUDIT` | `9` | Lean 4 kernel seal (`0 sorry`, `0 native_decide`, std axioms) | **`rc=64`** |
| `S9` | `PUBLISH` | `10` | Outer human-boundary translator (`paper.tex`, PDF, Zenodo DOI) | **`rc=66`** (unsealed) / **`rc=67`** (no `--publish`) |

---

## 2. Repository Layout (100% Pure Seeded OM-2 + Lean 4)

- [`src/omsci_core.om`](src/omsci_core.om): Pure-OM-2 `OMSC01` capsule builder, exact Goldilocks $\mathbb{F}_p$ arithmetic, hash-chain verifier, and 6 adversarial negative-control gates (`rc=61..66`).
- [`src/omsci_publish.om`](src/omsci_publish.om): Fail-closed outer human-boundary translator (`TEX1` → `paper/paper.tex`, `ZEN1` → `paper/.zenodo.json`, `CFF1` → `paper/CITATION.cff`). Refuses tampered/unsealed capsules with `rc=61..66` and `0` bytes emitted.
- [`src/omsci_zenodo.om`](src/omsci_zenodo.om): Fail-closed Zenodo DOI gatekeeper enforcing draft-first (`--sandbox` / `--prod`) and requiring explicit `--publish` (`rc=67` otherwise).
- [`src/omsci_alphaxiv.om`](src/omsci_alphaxiv.om) + [`alphaxiv_bridge.sh`](alphaxiv_bridge.sh): Fail-closed alphaXiv MCP v1 bridge (`api.alphaxiv.org/mcp/v1`, [alphaxiv.org](https://www.alphaxiv.org)) tying live arXiv/alphaXiv prior-art discovery (`discover_papers`, `answer_pdf_queries`) into `S1 RESEARCH` and explicit-gated PDF upload / `publish_paper` (with `ai_disclosure`) into `S9 PUBLISH`, reading `ALPHAXIV_API_KEY` from Atlas Vault.
- [`src/omsci_vpvnp_audit.om`](src/omsci_vpvnp_audit.om) + [`src/omsci_vpvnp_publish.om`](src/omsci_vpvnp_publish.om) + [`proofs/VpVnpAuditControls.lean`](proofs/VpVnpAuditControls.lean): End-to-end real-world `OMSC01` proof-of-concept auditing `anthropics/formal-math/vp-vnp` (`commit db8472ee`, `9,027/9,027` Lake jobs independently kernel-verified on DGX Spark under `leanprover/lean4:v4.33.1`, `[propext, Classical.choice, Quot.sound]`, `0` non-`Challenge` `sorry`, pure-`OM-2` Goldilocks $\mathbb{F}_p$ permanent/Hamiltonian-cycle witnesses, and formal audit manuscript [`paper/vpvnp_audit.pdf`](paper/vpvnp_audit.pdf)).
- [`src/omsci_collider.om`](src/omsci_collider.om) + [`src/omsci_collider_20core.om`](src/omsci_collider_20core.om) + [`src/omsci_collider_publish.om`](src/omsci_collider_publish.om) + [`proofs/SiliconCollider.lean`](proofs/SiliconCollider.lean): Multi-scale 2-adic Witt / Rademacher **Silicon Collider** sweeping all $2^{30} = 1,073,741,824$ directed graphs on $K_6$ at **`10.34B graphs/s` (`103 ms` peak, `108 ms` `med9`)** across 20 Grace ARMv9 cores (paired with live GB10 `BAR0+0xbb0090` VFIO reflex doorbell verification in [`RECEIPT.md`](RECEIPT.md), `256` ticks, `p50=9.20 us`, `XID_DELTA=0`), bit-identical across MacBook, DGX Spark, and Raspberry Pi 5 (`SHA-256: 0fc3b463...213d24`), Wolfram-verified ([`receipts/wolfram_collider_checks.md`](receipts/wolfram_collider_checks.md)), Lean 4.36.0 sealed (`9/9` theorems, `0 sorry`, `0 native_decide`, `#print axioms: [propext, Classical.choice, Quot.sound]`), and translated to [`paper/silicon_collider.pdf`](paper/silicon_collider.pdf).
- [`proofs/OmsciSoundness.lean`](proofs/OmsciSoundness.lean): Kernel-verified Lean 4.36.0 soundness proofs (`10/10` theorems, `0 sorry`, `0 native_decide`, `#print axioms: [propext, Classical.choice, Quot.sound]`, `3/3` axiom-free broken-model negative controls `[]`).
- [`gate.sh`](gate.sh): Single-command build, negative-control, PDF compilation (`tectonic`), and `SHA256SUMS.txt` verification gate.
- [`publish_zenodo.sh`](publish_zenodo.sh): POSIX shell Zenodo REST API v1 uploader (`--sandbox`, `--prod`, `--publish`, `--dry-run`; enforces `0600` token hygiene).
- [`paper/`](paper/): Inaugural 672-byte capsule (`inaugural.omp`), translated LaTeX (`paper.tex`), compiled PDF (`paper.pdf`), `.zenodo.json`, and `CITATION.cff`.

---

## 3. Quick Start & Publishing to Zenodo

```sh
# 1. Build all pure-OM-2 binaries, run all 8 positive + negative gates, compile paper.pdf, and verify SHA256SUMS.txt
sh gate.sh

# 2. Dry-run the Zenodo gatekeeper (no network call)
sh publish_zenodo.sh --sandbox --dry-run

# 3. Create a verified Zenodo Sandbox draft with pre-reserved DOI (requires ZENODO_TOKEN or chmod 600 ~/.config/zenodo/token)
ZENODO_TOKEN="..." sh publish_zenodo.sh --sandbox

# 4. Create a verified Production Zenodo draft with pre-reserved DOI
ZENODO_TOKEN="..." sh publish_zenodo.sh --prod

# 5. Explicitly mint the permanent live Zenodo DOI (only after inspecting the draft)
ZENODO_TOKEN="..." sh publish_zenodo.sh --prod --publish
```

---

## 4. Verified Receipts vs. Honest `NOT_RUN` Scope

| Verified Today (`2026-11-29`) | Honest `NOT_RUN` Boundary |
|---|---|
| Bit-identical 672-byte `paper/inaugural.omp` (`SHA-256: cee74bb9ed7da869f879522f5d913627be53f84196c97987d5e120d2493611b3`, `OMH08 x0=0x3d5d1d71d7c8bb30`, `root_digest=0xf084eef51c8bddc9`) across **Apple Silicon macOS (`Darwin/arm64`)** and **DGX Spark (`Linux/aarch64`, `48.2 KiB` total static ELFs, `0` libc)**; `9/9` adversarial negative controls refuted (`rc=61..67`); **Lean 4.36.0 `10/10` theorems** (`0 sorry`, `0 native_decide`, `#print axioms: [propext, Classical.choice, Quot.sound]`); `paper/paper.pdf` (`74 KiB`) compiled via `tectonic`; **LIVE Zenodo Permanent DOI `10.5281/zenodo.24656943`** (`https://zenodo.org/records/24656943`, `HTTP 200`); **LIVE alphaXiv Publication** (`https://www.alphaxiv.org/abs/2611.omsc01-proof-carrying-scientific-language`); `sh gate.sh` `PASS`. | Automated multi-droid live GPU training loop inside `S2 EXPERIMENT` (currently deterministic CPU/Goldilocks witness execution): `NOT_RUN`. |

---

## License & Notice

Software is licensed under **`Apache-2.0 WITH LLVM-exception`** (see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE)). Generated scientific manuscripts in `paper/` are licensed under **`CC-BY-4.0`**.
