# OMSC01 Auditable Verification Receipt (`2026-11-29`)

- **Repository:** `zenodo` (`omsci` / `OMSC01`)
- **Purity Compliance:** `100%` pure seeded `OM-2` (`src/omsci_core.om`, `src/omsci_publish.om`, `src/omsci_zenodo.om`), zero `gcc`, zero `.c`/`.h`, zero `libc`, zero Python on the runtime path.
- **Cross-Platform Parity:** Bit-identical `paper/inaugural.omp` (`672 B`, `SHA-256: cee74bb9ed7da869f879522f5d913627be53f84196c97987d5e120d2493611b3`) on:
  - **Apple Silicon MacBook (`Darwin/arm64`)**: compiled via `~/.local/bin/omc` (`target a64macos`) + ad-hoc `codesign`.
  - **DGX Spark (`Linux/aarch64`)**: compiled via pinned `~/canon/omega-mv/seed/out/omc` (`SHA-256: 28fca13d44054e26f78c33d1753fd5c005d08e9144d95985c90bd75b60885072`), producing `19,600 B` (`omsci_core`), `21,700 B` (`omsci_publish`), and `8,060 B` (`omsci_zenodo`) static ELFs (`49,360 B` total).
- **Inaugural PDF:** `paper/paper.pdf` (`62.5 KiB`) compiled directly from pure-OM-2-emitted `paper/paper.tex` via `tectonic`.
- **Zenodo Production Draft Deposit:** **LIVE VERIFIED** via Atlas Vault `ZENODO_TOKEN` (`deposition_id=24656943`, pre-reserved DOI **`10.5281/zenodo.24656943`**, 6/6 artifacts uploaded: `paper.pdf`, `paper.tex`, `inaugural.omp`, `CITATION.cff`, `OmsciSoundness.lean`, `SHA256SUMS.txt`). Permanent live DOI minting (`--prod --publish`) remains `NOT_RUN` pending explicit operator confirmation.

```yaml
audit_metadata:
  lean_files_passed: 1
  lean_files_total: 1
  sorry_count: 0
  native_decide_count: 0
  axioms: [propext, Classical.choice, Quot.sound]
  negative_control: refuted (6 core runtime controls rc=61..66 + publish tamper rc=61 + zenodo LIVE0 rc=67 + 3 axiom-free Lean 4 broken-model controls)
  broken_model_controls:
    - { name: "neg_ctrl_broken_skip_redteam_admits_zero_controls", refuted: true }
    - { name: "neg_ctrl_broken_lean_gate_admits_sorry", refuted: true }
    - { name: "neg_ctrl_broken_live_doi_skips_flag", refuted: true }
```
