# Omega Archive & Training Trace Vault (`~/omega-archive`)

This directory holds two strictly distinct pure-Omega formats (never conflated):

1. **`OMK01` (`.omk`) — Hierarchical Re-Pair Motif-DAG Training Traces** (packed & verified by `~/workspace/omega-helix/bin/omkc-macos`, `100% OMKC_VERIFY PASS bit_exact=1`):
   - `worktree-omk-traces/` — git commits, unified diffs, and untracked source edits from **67** old Antigravity/OMP/Codex worktrees and cold `omega-*` feature clones.
   - `agent-omk-traces/{claude,codex,grok,omp,antigravity-cli,antigravity}/` — **142,000+** coding-agent session/log traces packed into self-describing 512 KiB `OMK01` shards.
2. **`OMDS01` (`.omds`) — General Compressed, SHA-256 Hash-Chained Dataset/Cold-Repo Archives** (packed & verified by `~/workspace/omega-omds/build/omds-macos`):
   - `workspace-cold/`, `omp-agent/`, `antigravity-cli-conv/`, `antigravity-conv/`, `antigravity-brain/`, `antigravity-cli-brain/`, `omp-wt/`, `gemini-worktrees/`, `workspace-clones/`.

## Verify & Unpack Commands

```sh
OMKC="$HOME/workspace/omega-helix/bin/omkc-macos"
OMDS="$HOME/workspace/omega-omds/build/omds-macos"

# Verify OMK01 (.omk) SHA-256 checksums
(cd ~/omega-archive/worktree-omk-traces && shasum -a 256 -c SHA256SUMS.txt)
(cd ~/omega-archive/agent-omk-traces    && shasum -a 256 -c SHA256SUMS.txt)

# Unpack any OMK01 (.omk) trace shard bit-exact
"$OMKC" unpack ~/omega-archive/agent-omk-traces/claude/claude_00000.omk /tmp/trace.txt

# Verify & unpack OMDS01 (.omds) cold archives
(cd ~/omega-archive && shasum -a 256 -c SHA256SUMS.txt)
"$OMDS" stream ~/omega-archive/workspace-cold/prismpm-uor-gpu.tar.omds | tar -xf - -C ~/workspace
```
