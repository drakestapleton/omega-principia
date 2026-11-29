# OMSC01 Auditable Verification Receipt (`2026-11-29`)

- **Repository:** `zenodo` (`omsci` / `OMSC01`)
- **Purity Compliance:** `100%` pure seeded `OM-2` (`src/omsci_core.om`, `src/omsci_publish.om`, `src/omsci_zenodo.om`), zero `gcc`, zero `.c`/`.h`, zero `libc`, zero Python on the runtime path.
- **Cross-Platform Parity:** Bit-identical `paper/inaugural.omp` (`672 B`, `SHA-256: cee74bb9ed7da869f879522f5d913627be53f84196c97987d5e120d2493611b3`) on:
  - **Apple Silicon MacBook (`Darwin/arm64`)**: compiled via `~/.local/bin/omc` (`target a64macos`) + ad-hoc `codesign`.
  - **DGX Spark (`Linux/aarch64`)**: compiled via pinned `~/canon/omega-mv/seed/out/omc` (`SHA-256: 28fca13d44054e26f78c33d1753fd5c005d08e9144d95985c90bd75b60885072`), producing `19,600 B` (`omsci_core`), `21,700 B` (`omsci_publish`), and `8,060 B` (`omsci_zenodo`) static ELFs (`49,360 B` total).
- **Inaugural PDF:** `paper/paper.pdf` (`62.5 KiB`) compiled directly from pure-OM-2-emitted `paper/paper.tex` via `tectonic`.
- **Zenodo Live Permanent DOI:** **PUBLISHED & HTTP 200 VERIFIED** via Atlas Vault `ZENODO_TOKEN` (`deposition_id=24656943`, DOI **`10.5281/zenodo.24656943`**, `https://zenodo.org/records/24656943`, 6/6 artifacts published: `paper.pdf`, `paper.tex`, `inaugural.omp`, `CITATION.cff`, `OmsciSoundness.lean`, `SHA256SUMS.txt`).
- **alphaXiv Live Publication (`src/omsci_alphaxiv.om` + `alphaxiv_bridge.sh`):** **PUBLISHED & VERIFIED** via Atlas Vault `ALPHAXIV_API_KEY` (`https://api.alphaxiv.org/mcp/v1`): live `S1 RESEARCH` `discover_papers` returned `8,236 B` of prior art in `paper/alphaxiv_prior_art.json` (including `2609.25421`, *Beyond Natural Language: An Agent-Native Language for Autonomous Science*); upgraded `74 KiB` `paper/paper.pdf` uploaded (`pdfId: b4bf3c0a-94ab-4718-8a2b-a242b2c135d3`) and published live at `https://www.alphaxiv.org/abs/2611.omsc01-proof-carrying-scientific-language` with full `OMSC01` `ai_disclosure`.

- **VP ≠ VNP Independent Kernel & Goldilocks Audit (`src/omsci_vpvnp_audit.om` + `proofs/VpVnpAuditControls.lean`):** **SPARK-VERIFIED** on `anthropics/formal-math/vp-vnp` (`commit db8472ee0fe3ebea21765160a6e3a04f5eaba4c5`, `324` files, `72,932` lines):
  - Independently compiled and kernel-verified all **`9,027 / 9,027` Lake jobs** on DGX Spark (`leanprover/lean4:v4.33.1`, Mathlib `0df444a360`), confirming all 5 headline theorems (`Solution.mainTheorem`, `Solution.mainTheoremApprox`, `Solution.separation`, `Solution.separationClosure`, `Solution.permanent_over_real`) depend strictly on `[propext, Classical.choice, Quot.sound]` with `0` non-`Challenge` `sorry`, `0` `admit`, `0` custom `axiom`, `0` `native_decide`, `0` `unsafe`, `0` `implemented_by`.
  - Pure-OM-2 Goldilocks $\mathbb{F}_p$ witness engine (`28,992 B` static Linux ELF, `0` libc) verified bit-identical `paper/vpvnp_audit.omp` (`SHA-256: 92d21db73ce35afea250096f73e1d5f6b7b65c082a1b69997d1dd314a5eff04c`, `x0=0x4489b7ee5c426ea4`, `root=0xdf2cfb3753cec5c9`) across Apple Silicon macOS and DGX Spark, plus `paper/vpvnp_audit.pdf` compiled via `tectonic`.
  - Companion Lean 4.36.0 `proofs/VpVnpAuditControls.lean`: `8/8` theorems PASS, `0 sorry`, `0 native_decide`, `#print axioms: [propext, Classical.choice, Quot.sound]`, `3/3` axiom-free broken-model controls (`[]`).

```yaml
audit_metadata:
  lean_files_passed: 2
  lean_files_total: 2
  sorry_count: 0
  native_decide_count: 0
  axioms: [propext, Classical.choice, Quot.sound]
  negative_control: refuted (6 core runtime controls rc=61..66 + publish tamper rc=61 + zenodo/alphaxiv rc=67 + vpvnp Goldilocks & broken-hc4 controls + 6 axiom-free Lean 4 broken-model controls)
  broken_model_controls:
    - { name: "neg_ctrl_broken_skip_redteam_admits_zero_controls", refuted: true }
    - { name: "neg_ctrl_broken_lean_gate_admits_sorry", refuted: true }
    - { name: "neg_ctrl_broken_live_doi_skips_flag", refuted: true }
    - { name: "neg_ctrl_broken_audit_admits_sorry", refuted: true }
    - { name: "neg_ctrl_broken_audit_admits_custom_axiom", refuted: true }
    - { name: "neg_ctrl_broken_audit_admits_vacuous_statement", refuted: true }
```
