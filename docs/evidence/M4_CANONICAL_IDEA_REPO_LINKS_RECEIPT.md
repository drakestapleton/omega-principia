# M4 Canonical Idea Repo Links & Autosync Auto-Minter Receipt

## What This Unlocks
Every card in the Library of Liberty (`omega-principia/docs/index.html`, `interplane.io/library/`, and `www.aienos.com/library/`) now links directly to its canonical standalone Interplane repository (`https://interplane.io/drakestapleton/<slug>`, button label `Open Idea Repo`) without an intermediate redirect, and future paper/monograph publications automatically mint and sync their per-idea repositories before publishing the next Ideas generation.

## Scope & Verification
- **Generator update (`src/omsci_library_gen.om`)**: Updated all 591 paper card buttons from `https://interplane.io/ideas/<slug>` (`Open Idea Page`) to `https://interplane.io/drakestapleton/<slug>` (`Open Idea Repo`).
- **Build & card assertion**:
  - Command: `OMC=~/omega-mv/seed/out/omc sh sync_library.sh`
  - Result: `OWL_LIBRARY_SYNC: PASS (591 capsules -> docs/index.html, docs/owl-library.css, docs/owl-search.js, docs/library.json)`
  - Result: `OWL_CHAMBER_CARD_ASSERT: PASS (591/591 cards, latest=PAPER #590, lean=82162, nc=5584, nodes=5)`
  - Direct `/drakestapleton/` card links: `591/591`; remaining `Open Idea Page` links: `0` (negative control PASS).
- **Autosync auto-minter (`scripts/sync_library_sites.sh` -> `~/.local/bin/omega-library-autosync`)**:
  - Extended Step `[5/5]` to run `interplane-forge/ideas/mint_idea_repos.sh --no-hub-sync` immediately after `ideas/publish.sh`, syncing any newly minted/updated per-idea repos to `hub:/mnt/omega-sd/interplane-git/` and `hub:/var/lib/interplane-forge/store/projects/` and atomically updating `hub:/var/lib/interplane-forge/store/catalog.tsv` (preserving `hive-not-swarm` and all 12 excluded repos) before flipping `hub:/var/lib/interplane-forge/data/ideas/current`.
  - Syntax check: `bash -n scripts/sync_library_sites.sh` PASS; installed atomically to `~/.local/bin/omega-library-autosync` with zero systemd edits.
