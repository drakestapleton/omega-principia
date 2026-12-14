---
audit_metadata:
  paper_stem: channel_retention
  audit_floor: "2026-11-28"
  checked_on: "2026-12-14"
  status: VERIFIED
  hardware_scope: CPU_ONLY
  lean_file: proofs/ChannelRetention.lean
  lean_verified: true
  lean_public_theorems: 73
  sorry_count: 0
  native_decide_count: 0
  axioms: [propext, Classical.choice, Quot.sound]
  broken_model_controls:
    - {name: neg_ctrl_trade, broken_model: "An equal count guarantees preservation of the protected positions", refuted: true}
    - {name: neg_ctrl_parent_only, broken_model: "A success unique to the parent can be ignored", refuted: true}
    - {name: neg_ctrl_empty, broken_model: "An empty window passes by its scores alone", refuted: true}
    - {name: neg_ctrl_net, broken_model: "Equal totals preclude a lost hit", refuted: true}
    - {name: neg_ctrl_growth, broken_model: "A larger total precludes a lost hit", refuted: true}
    - {name: neg_ctrl_both, broken_model: "The two interventions ending at 114 must have the same loss count", refuted: true}
    - {name: neg_ctrl_keyword, broken_model: "The two keyword contexts give identical digit contrasts", refuted: true}
    - {name: neg_ctrl_cancel, broken_model: "Three selected rounded terms alone recover the measured total", refuted: true}
  omc_target_audit:
    witness: CLEAN
    publisher: CLEAN
  capsule_sha256: 11f8973b2ad22b23607de83cb4e3b9acf38454a2e5c76a76dbb7d2961c52ad57
  omh08_x0: "0xdee781d8866074d7"
  root_digest: "0xff72f177e40bf3bf"
---

# Paired Channel Erasure and Individual Retention

I use the files in this release to check a stated mathematical model and to recount recorded observations. The offline tests need no model server, Zenodo account, Cortex credentials or GPU. They do need the indicated compilers. I keep the reconstruction of physical measurements separate.

## Start with the offline replay

Extract the replication ZIP into a fresh directory and run these commands at its root. For a repository checkout, start at the repository root and omit the first checksum command. Set `OMC` to the absolute path of an installed seeded compiler. I used the compiler fingerprints below. On macOS use `shasum -a 256` in place of `sha256sum`.

```sh
set -eu
d=replication/channel_retention
sha256sum -c FILES.sha256
sha256sum -c "$d/INPUTS.sha256"
sh verify_node.sh --channel-retention
```

The last line is

```text
CHANNEL_REPLAY_PASS tables controls trace translator omp_sha256=11f8973b2ad22b23607de83cb4e3b9acf38454a2e5c76a76dbb7d2961c52ad57
```

The same entry point is available as `sh run_collider.sh --channel-retention`. The dedicated mode reads only the files for this study. It compiles the witness, table reader, auxiliary calculator and S9 publisher, compares every generated file it uses and tests refusal paths. In the ZIP, the reviewed article is `00-channel_retention.pdf` and its source is `01-channel_retention.tex`. In the repository the same two files live under `paper/` without those prefixes.

## How I separated the comparisons

* The channel experiment concerns a single development block. `evidence/hold/channel/check-mac` holds one decision ledger per coordinate and `result-mac/table.2` summarizes them. In layer 3, head 7, each of the 32 value-column erasures was paired with the corresponding output-row erasure. The cache reader checks each edited image identity and compares all 98,304 final hidden values. See `evidence/assembled/channelCheck.om`. These saved results document an observed equality on binary64 inputs. The integer projection and recurrence theorems state their own assumptions.
* For the frozen block expect 113 hits. Coordinates 9 and 21 each reach 114. The first loses one and gains two. The second keeps every old hit and gains one. Of 17 lower-CE edits, only 11, 13, 21, 25 and 30 kept all old hits. The recount additionally checks edits that only changed one wrong answer into another.
* The transfer test keeps two different M13 output corrections fixed after local selection. In `evidence/omega-loom/receipts`, start with `M13_QUEUE_REPLAY.md`. The paths to the full repository in that file refer to Omega Loom revision `5ab461b13932b1a4b104f84e0caf0a0973d691f6`. I included the queue, selection, scalar margins, complete block table, all correctness changes, external checks and proof links. The tables count 38 number theory and 174 physics windows for each route. The two routes share all 54,272 target positions. The 8,192 earlier positions informed selection. Exposure during training is unknown and I left the sealed partition closed.
* Follow `M13_TRANSFER_CHANGES.tsv` and `M13_TRANSFER_BLOCKS.tsv` into `evidence/hold/refine/base-mac`. The verifier checks the prefix of the second representation, then recomputes the summed mean differences using the saved binary64 values. The external veto depends on preserving every frozen or parent hit and strictly reducing recorded CE on every window. I kept both transfers rejected. These are development diagnostics, with no checkpoint promotion.
* Look up the number theory quote at absolute label 1224. The original margin against space was 4,033,288 nanologits. `M13_SCALAR_PAIR.tsv` includes both endpoints and the measured halfway values for that label and the gained labels 3577 and 3875. The theorem uses an assumed favorable deviation of at most 100,000 nanologits. It rules out a shared scalar in that model. The row-removal argument has a different aggregate hypothesis of 512 nanologits, detailed in `evidence/hold/SUPPORT.md`.
* `supplement/hold/support` preserves the fixed-state tests, physical omission ballots and the focus and window decisions. A restoration at one site and acceptance on the window are different tests. All 37 sites returned to their frozen winners in their respective replays. Only five of the corresponding restorations passed both window checks. `supplement/hold/rival` lists 512 uses of strand rows, including the shared strand in both copies.
* The lexical counts, changes of keyword and changes of rival are separate views of the same diagnostic. The 47 new synthetic prefixes and 64 backgrounds per keyword form dependent interventions. See `evidence/hold/SPAN.md`, `SYNTAX.md` and `AXES.md`. The transport control at mask 623 uses the printed decimals of 768 squares. In `turn/read-mac` the extrema use units of 10 to the power minus 18. A closed walk in the input labels does not imply a specific sign or spin of a transported state.
* The code-model supplement compares C5 and B3. In `supplement/astral`, `paired` records 221 teacher-forced prefixes, `b3projection-mac.tsv` includes rival changes and `verdict-mac.AAB` preserves the earlier greedy result on 48 requests. I cite the original result separately in the paper. I do not pool those denominators.

## Boundary of the reproduction

`recount.om` checks 3,081 rows in the specified inputs. The reader rejects an altered status in the changed-position ledger. The independent witness enumerates the paired erasures over the ternary model and the hit-list pairs of length eight. The other recorded diagnostics, including the signed changes against specific rivals, are available for inspection. Repeating the physical runs needs the original CPU15M image, Helix, the pinned strands, the source streams and the corresponding replay fixtures. This archive omits model files, complete private token windows and the private Cortex database. I have kept the receipts and the input identities for that boundary.

## What the witness binds

The following are the five SHA-256 values, in order. Each successive pair of stages incorporates the four 64-bit words of one digest, read in big-endian order. The first file is the actual proof source. The fifth file covers 590 inputs, including the independent transcripts and tables. The chain commits to bytes. It cannot prove the contents of a measurement by hashing it.

```text
cca7dbda91938ebb92778db2471ecc9e5c5133e1d2ec5deed2c0e7c76b06c3bc  proofs/ChannelRetention.lean
3dd7831fa83d9bdf8436aa4bd284315f6993b7b65587216acbf008c2ee732c1c  replication/channel_retention/cert/Ledger.omev
e1217a494ddeec1bd8c90e1ec1bbaf0de0c67f1c3a99fdd1594538dade76ea67  replication/channel_retention/evidence/hold/refine/base-mac
47604ac1eac8bf98313f967cf0caf9552738dfe7bd16519b8f168ac844a71bfe  replication/channel_retention/checks/recount.tsv
e4629e629fa1b1a5bd65858a8b833bb66b78f714dc8c0f26f50ff9be0f77bddf  replication/channel_retention/INPUTS.sha256
```

The capsule is `paper/channel_retention.omp`. The verifier compares it with a fresh output from `src/omsci_channel_retention.om`. The witness with empty input runs the gates. `CAPS` emits the sealed image, `TRCE` emits the ten nodes and `DATA` emits the finite enumeration. For a readback, prepend `VERI` to the binary image. The separate publisher reads `TEX1`, `ZEN1` or `CFF1` followed by the image. On an altered, short or extended capsule both executables return 61. The publisher must produce no output. The tests also change a data row and cut off the input. The recount must refuse those with 76 and 60 respectively.

See `receipts/omega_inspector_channel_retention_checks.md` for the two verbatim strict scans, trace and one-bit tests. I preserved all supplemental source scans under `checks/inspector`. The original shared request comparison exceeded the x86 backend's limit in the router study. I used four ordered byte checks here as well. I verified that the trace, capsule and results stayed identical. I tested all four programs under x86 emulation after that change.

## Lean checks

The main file uses the Lean standard library. I checked 73 named results with the 4.36.0 and 4.33.1 release toolchains. The dependencies are recorded per theorem in `export/436.axioms` and `export/433.axioms`. Each list uses at most propositional extensionality, classical choice and quotient soundness. See the controls in the audit header. I also tested 24 intentionally false statements in a separate input and required Lean to reject each. They are excluded from the accepted module.

```sh
set -eu
d=replication/channel_retention
tmp=$(mktemp -d)
export LEAN_NUM_THREADS=1
lean --version
lean -DwarningAsError=true proofs/ChannelRetention.lean > "$tmp/axioms"
cmp "$tmp/axioms" "$d/export/436.axioms"
cp "$d/invalid.lean.in" "$tmp/Invalid.lean"
rc=0
lean "$tmp/Invalid.lean" > "$tmp/errors" 2>&1 || rc=$?
test "$rc" != 0
test "$(grep -c ': error:' "$tmp/errors")" = 24
```

Use a 4.36.0 environment above. For 4.33.1 compare against `433.axioms`. The original rejected propositions and diagnostics are under `checks`. The table calculations, file parsers and hardware execution remain executable tests.

## Native Evidentia checks

Use the build directories of Omega Evidentia revisions `7a69d1e8a1a80deb6d86009e2df32048809ce78e` and `61ed15d6327b2b7d549f6ea6c8b55175175ea467` as `V1` and `V2`, respectively. The transcripts record the actual binary hashes. The first check covers 37 integer implications without imported axioms. The simplest replay is to verify the supplied binary certificates. The sibling specifications, generated Lean files, source maps and logs preserve the dual checks. Changing the checked inequality caused the dual check to refuse each altered proof with status 81.

```sh
set -eu
d=replication/channel_retention
for f in "$d"/cert/*.omev; do
  "$V1/evidentia_kernel" --verify "$f"
done
```

The second check uses two complete exports of the main proof. `V1` accepted both. The stricter profile of `V2` accepted the 4.33.1 export and refused the 4.36.0 export with status 75. I include the refusal as a limitation of this combination of checker and export. Requiring zero imported axioms on the supported 4.33.1 export returned 73. Clipping either export to 688 bytes returned 74 in `V1`.

```sh
set -eu
d=replication/channel_retention
tmp=$(mktemp -d)
for v in 433 436; do
  gzip -dc "$d/export/ChannelRetention-$v.omev2.gz" > "$tmp/$v.omev2"
  "$V1/evidentia_kernel_v2" --verify-v2 "$tmp/$v.omev2" > "$tmp/$v.log"
  root=$(sed -n 's/^OMEV02_KERNEL_V2_PASS .*slab_merkle_root=\([0-9a-f]*\) .*/\1/p' "$d/export/$v.transcript" | head -1)
  test -n "$root"
  grep -F "slab_merkle_root=$root " "$tmp/$v.log"
  rc=0
  "$V2/evidentia_kernel_v2" --verify-v2 "$tmp/$v.omev2" --require-root "$root" || rc=$?
  if test "$v" = 433; then test "$rc" = 0; else test "$rc" = 75; fi
  head -c 688 "$tmp/$v.omev2" > "$tmp/short"
  rc=0
  "$V1/evidentia_kernel_v2" --verify-v2 "$tmp/short" || rc=$?
  test "$rc" = 74
done
```

For a new export, use `lean4export` at `15f6055e299ad5b89345e533cc2192f4cc00f659` built with the chosen Lean release. Set `EX` to that executable. Keep the request list in its original order and use the same Lean release to make the module. I used one thread.

```sh
set -eu
d="$PWD/replication/channel_retention"
tmp=$(mktemp -d)
export LEAN_NUM_THREADS=1
lean --root=proofs -DwarningAsError=true -o "$tmp/ChannelRetention.olean" proofs/ChannelRetention.lean
cd "$tmp"
export LEAN_PATH="$tmp"
"$EX" ChannelRetention -- $(cat "$d/export/theorems.txt") > export.ndjson
"$V1/evidentia_l4e_ingest" export.ndjson ChannelRetention.omev2
sha256sum export.ndjson ChannelRetention.omev2
```

Compare the two values with the corresponding transcript. The first recurrence proof exhausted a native checker even though Lean accepted it. The isolated groups and earlier proof are in `initial/`. The accepted version uses equality of the two step functions before the fold. The statement is unchanged.

## Platforms and release

| Execution | Seed compiler SHA-256 |
| --- | --- |
| Spark CPU and Omega MCP | `34d611ca0415eab1728d3234911d90e74af17ba9ab0c581d559f48274d7ca6d3` |
| Apple Silicon | `31e72871859828e19493d7395b9c70ff52e6f318bf1a8739863536d1897e2a72` |
| Raspberry Pi 5 | `28fca13d44054e26f78c33d1753fd5c005d08e9144d95985c90bd75b60885072` |

The three physical runs and a separate QEMU x86-64 Linux run on Spark yielded the same capsule. The x86 test set the verification script's target architecture to x86_64 and used the host's registered QEMU interpreter. No native x86 result is claimed. The original measurements are CPU observations. The verification here does not measure GPU performance.

I submitted the custom proof, witness and publisher under `DISC-20261214-007` on the selfplay-ai Discovery Board. The nine official gates ran in supervised dry-run mode to keep a single publisher after PDF inspection. `discovery/fulfill_result.tsv` records that stage. I omitted the local workspace prefix from the typesetting logs. The first submission stopped at gate 8. A TikZ segment had been written with spaced double hyphens. I used the equivalent drawing operation and retained the failed lint result under `discovery/first`. The mathematical certificate stayed the same. The upload, public manifest and download verification are separate post-release records.

I directed this study. OpenAI Codex (GPT-6) assisted with the implementation, measurements, proof development, article and release checks. The preprint is available under CC BY 4.0. See `LICENSE` and `NOTICE` for the software and the individual source notices for attribution.
