---
description: Standing operational, publication-compliance, deduplication, and numbering rules for all agents working in omega-principia.
---
# Omega Principia — Standing Agent Rules

Every agent (primary agents, subagents, and swarm coordinators) working in this repository MUST enforce the following invariants:

## 1. Fix Zero-Risk Issues Immediately
- Whenever you discover a zero-risk, unambiguous defect or registry drift—such as stale counters, un-synced library entries, zeroed/unverified capsule digests whose valid `.omp` files exist on disk, drifted `SHA256SUMS.txt` hashes, stale `.publication.json` DOI pointers, or clear linter false positives—**fix and verify it immediately** rather than merely listing it as a recommendation or asking permission.
- If a read-only auditor/subagent surfaces zero-risk issues, the coordinator or acting agent must apply and verify those fixes before concluding the task.

## 2. Full Evidence Compliance in Publication Records
- New proofs use Evidentia OMEV02 exclusively. Never generate Lean proofs or publish Lean files. Preserve required historical replay and existing evidence.
- Commit raw logs, `.evp` source, matching `.omev2` bytes and supporting evidence. Verify the independent kernel replay, dependencies, axioms, code correspondence and failing controls. Hold unsupported claims.
- Never propose pruning, dropping, or hiding missing evidence files to make a checksum manifest or audit pass.
- If any publication record is found out of compliance (missing raw logs, missing referenced proof artifacts, or broken evidence links), correct it immediately by locating/committing the missing files into the repository and publication record. Only escalate if the files do not exist in the local environment and must be pulled from another host (e.g., Spark or MacBook), naming the exact file paths to retrieve and seal.

## 3. Deduplicate Immediately
- Whenever duplicate files, duplicate directories, duplicate `.publication.json` records, or duplicate Zenodo DOIs are detected (e.g., stale copies in `papers/` duplicating `paper/`, or duplicate DOI metadata across `paper/oz_*.publication.json` and `paper/monographs/`), resolve and deduplicate them immediately.
- Preserve the canonical/complete artifact, remove or reconcile the duplicate, and re-verify all cross-references and `SHA256SUMS.txt` entries.

## 4. Fill Paper Numbering Gaps With New Publications
- Do not renumber already-published papers (preserving stable DOIs, citations, and HTML anchors), and do not treat numbering gaps as permanently retired.
- When publishing a new paper, check for open numbering gaps in the sequence (e.g., `#27`, `#28`, `#31`, `#32`, `#33`, `#348`, `#350` in `docs/library.json`) and assign new publications to fill those open slots.
