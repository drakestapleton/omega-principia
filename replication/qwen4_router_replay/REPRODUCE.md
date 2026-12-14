---
audit_metadata:
  paper_stem: qwen4_router_replay
  audit_floor: "2026-11-28"
  checked_on: "2026-12-14"
  status: VERIFIED
  hardware_scope: CPU_ONLY
  lean_file: proofs/RouterReplay.lean
  lean_verified: true
  lean_public_theorems: 43
  sorry_count: 0
  native_decide_count: 0
  axioms: [propext, Classical.choice, Quot.sound]
  broken_model_controls:
    - {name: neg_ctrl_eight, broken_model: "Eight leaders before the removal always protect a top eight test", refuted: true}
    - {name: neg_ctrl_tied, broken_model: "The ID of a tied competitor is immaterial", refuted: true}
    - {name: neg_ctrl_omit, broken_model: "Dropping a higher competitor leaves the rank unchanged", refuted: true}
    - {name: neg_ctrl_unsigned, broken_model: "Negating a positive contribution can leave its score unchanged", refuted: true}
    - {name: neg_ctrl_union, broken_model: "The two changed counts can be added without subtracting their intersection", refuted: true}
  omc_target_audit:
    witness: CLEAN
    publisher: CLEAN
  capsule_sha256: 488508a33ebbbacf39595f46981d8b997fbec677e0b08243aea7ef9b669bc0ce
  omh08_x0: "0xce4c0c84c052a6bf"
  root_digest: "0x7d34fbcaf5652c26"
---

# When Can a Router Reuse a Single Row Test?

I use the files in this release to check a stated mathematical model and to recount recorded observations. The offline tests need no model server, Zenodo account, Cortex credentials or GPU. They do need the indicated compilers. I keep the reconstruction of physical measurements separate.

## Start with the offline replay

Extract the replication ZIP into a fresh directory and run these commands at its root. For a repository checkout, start at the repository root and omit the first checksum command. Set `OMC` to the absolute path of an installed seeded compiler. I used the compiler fingerprints below. On macOS use `shasum -a 256` in place of `sha256sum`.

```sh
set -eu
d=replication/qwen4_router_replay
sha256sum -c FILES.sha256
sha256sum -c "$d/INPUTS.sha256"
sh verify_node.sh --router-replay
```

The last line is

```text
ROUTER_REPLAY_PASS tables controls trace translator omp_sha256=488508a33ebbbacf39595f46981d8b997fbec677e0b08243aea7ef9b669bc0ce
```

The same entry point is available as `sh run_collider.sh --router-replay`. The dedicated mode reads only the files for this study. It compiles the witness, table reader, auxiliary calculator and S9 publisher, compares every generated file it uses and tests refusal paths. In the ZIP, the reviewed article is `00-qwen4_router_replay.pdf` and its source is `01-qwen4_router_replay.tex`. In the repository the same two files live under `paper/` without those prefixes.

## What I measured

I used Qwen/Qwen4-35B-A3B-FP8. The first-router test takes one token at position zero with empty history. It ends at expert selection. It does not execute experts or measure final answer quality. All address ranges are zero-based and exclude the upper end. A sign location is the high bit of the recorded BF16 byte. A single change is measured against the same starting run.

* In `evidence/q4`, `oldall.sha` is the file manifest for `4d35041fcd017a5608bd83bb65388757919d029c` and `newall.sha` is for `96ea0a8503cae69ab63ba4710bce595e50d2998e`. I verified complete files separately from the header directory `full.tsv`. Headers do not authenticate weight payloads. `revisions/all` lists the three shards requiring a comparison. The earlier 30 whole files matched. Changes were confined to 1,565 multi-token prediction tensors. The file comparisons do not establish that the two full models behave identically.
* `sixtyfour.txt` gives the order for bit masks in `sense/signs`, with bit zero for the first input. A line for a sign can identify changes for many inputs. The two masks track first place and membership of the selected eight. Their intersection is counted only once in the union. Expect 33,554,432 tests, 3,226 first-place changes, 66,584 membership changes, 121 in both and 69,689 in either. The union contains 39,448 distinct addresses. A one-input effect here is conditional on this panel.
* `sense/routes` gives token, rank, expert, byte offsets, bit patterns, the ninth expert and score margin. `sense/stats-mac` supplies the pairwise comparisons. I separated twelve exploratory pairs from twenty new pairs. In one task the query's own spaced variant is the goal. In the other I remove that variant and ask for a hand-chosen opposite. These two-way pairings are dependent. The reported retrieval concerns only the supplied alternatives.
* The separate 512-rank test uses `review-mac/all`. The three addresses were selected on the exploratory material. I excluded the earlier input schedules as specified in `evidence/hold/Q4CHECK.md`. The numbers of forms with either changed decision are 0, 363 and 243. The zero leaves score changes, longer contexts and other input forms unresolved.
* `checks/recount.tsv` is the exact output expected from `recount.om`. The recorded inputs include 114,295 lines read by the counter. The reader reconstructs the masks, ranking outcomes and revision totals. The witness separately checks the strict-leader rule on finite examples at cutoffs one and eight. Lean proves the sufficiency statement for arbitrary competitor lists under the stated ordering assumptions. That statement starts with scores and does not certify floating point summation.
* `evidence/bench` contains the raw paired times. The replay recalculates medians with `qClock`. It does not run a new speed benchmark. I used one warm-up and nine alternating pairs on one Spark CPU core with warm pages. Ratios are medians of the reference divided by medians of the revised workload. The four-input reference reads the input bank four times. The three replay references repeat the fresh calculation. I exclude acquisition and the initial model hash.

## Try the decoder without a checkpoint

The offline fixture uses the archived seeded Omega reader and generator. It builds in a temporary directory. Set `OMC` and choose `a64macos` on Apple Silicon or `a64linux` on the Linux Arm host.

```sh
set -eu
d=replication/qwen4_router_replay
target=a64linux
if test "$(uname -s)" = Darwin; then target=a64macos; fi
make --no-print-directory -C "$d/evidence/omega-mv/tools/weight-intake" -f Offline.mk check TARGET="$target" OMC="$OMC" OUT="$(mktemp -d)"
```

Expect `WEIGHT-INTAKE PASS`. The fixture tests exact replay, changed input, sign intervention, discovery and invalid records. The maintained implementation used for the release is in Omega MV revision `17a2c3f2d19081f730eb5e4018585891bdf8b320`. See the bundled tool README for file arguments. Fresh physical measurements need the corresponding original shards and tokenizer. I include neither checkpoint bytes nor a private Cortex store. The transcript and the synthetic fixture distinguish a saved decision from a fresh forward computation.

## What the witness binds

The following are the five SHA-256 values, in order. Each successive pair of stages incorporates the four 64-bit words of one digest, read in big-endian order. The first file is the actual proof source. The fifth file covers 164 inputs, including the independent transcripts and tables. The chain commits to bytes. It cannot prove the contents of a measurement by hashing it.

```text
07b3724ff427f92633d03854df05272e011df0a5799dafcc8c21c100ecef9d83  proofs/RouterReplay.lean
3230cb67d632d1ba80bbb08db3afdf0d8dd4f574bb699c83e51be94a1b3c5bbe  replication/qwen4_router_replay/cert/Replay.omev
6c5c63b4229fa0d2902a06464b6860a06a9a69d4766e32d0a103117c220b7cba  replication/qwen4_router_replay/evidence/q4/sense/signs
a3f01c84a7ced9fa51ddd2fdc19b596f8543fd2f99d49adb6c9c756575d7b07b  replication/qwen4_router_replay/checks/recount.tsv
a6ffbad571d25988afa604af7960f98f66a50bd0a6837b6740fd792c3649735c  replication/qwen4_router_replay/INPUTS.sha256
```

The capsule is `paper/qwen4_router_replay.omp`. The verifier compares it with a fresh output from `src/omsci_qwen4_router_replay.om`. The witness with empty input runs the gates. `CAPS` emits the sealed image, `TRCE` emits the ten nodes and `DATA` emits the finite enumeration. For a readback, prepend `VERI` to the binary image. The separate publisher reads `TEX1`, `ZEN1` or `CFF1` followed by the image. On an altered, short or extended capsule both executables return 61. The publisher must produce no output. The tests also change a data row and cut off the input. The recount must refuse those with 76 and 60 respectively.

See `receipts/omega_inspector_qwen4_router_replay_checks.md` for the two verbatim strict scans, trace and one-bit tests. I preserved all supplemental source scans under `checks/inspector`. At the initial x86 compile the backend refused an expression comparing four request bytes at once. I replaced it by four ordered checks. I verified that the trace, capsule and results stayed identical. I tested all four programs under x86 emulation after that change.

## Lean checks

The main file uses the Lean standard library. I checked 43 named results with the 4.36.0 and 4.33.1 release toolchains. The dependencies are recorded per theorem in `export/436.axioms` and `export/433.axioms`. Each list uses at most propositional extensionality, classical choice and quotient soundness. See the controls in the audit header. I also tested 16 intentionally false statements in a separate input and required Lean to reject each. They are excluded from the accepted module.

```sh
set -eu
d=replication/qwen4_router_replay
tmp=$(mktemp -d)
export LEAN_NUM_THREADS=1
lean --version
lean -DwarningAsError=true proofs/RouterReplay.lean > "$tmp/axioms"
cmp "$tmp/axioms" "$d/export/436.axioms"
cp "$d/invalid.lean.in" "$tmp/Invalid.lean"
rc=0
lean "$tmp/Invalid.lean" > "$tmp/errors" 2>&1 || rc=$?
test "$rc" != 0
test "$(grep -c ': error:' "$tmp/errors")" = 16
```

Use a 4.36.0 environment above. For 4.33.1 compare against `433.axioms`. The original rejected propositions and diagnostics are under `checks`. The table calculations, file parsers and hardware execution remain executable tests.

## Native Evidentia checks

Use the build directories of Omega Evidentia revisions `7a69d1e8a1a80deb6d86009e2df32048809ce78e` and `61ed15d6327b2b7d549f6ea6c8b55175175ea467` as `V1` and `V2`, respectively. The transcripts record the actual binary hashes. The first check covers 20 integer implications without imported axioms. The simplest replay is to verify the supplied binary certificates. The sibling specifications, generated Lean files, source maps and logs preserve the dual checks. Changing the checked inequality caused the dual check to refuse each altered proof with status 81.

```sh
set -eu
d=replication/qwen4_router_replay
for f in "$d"/cert/*.omev; do
  "$V1/evidentia_kernel" --verify "$f"
done
```

The second check uses two complete exports of the main proof. `V1` accepted both. The stricter profile of `V2` accepted the 4.33.1 export and refused the 4.36.0 export with status 75. I include the refusal as a limitation of this combination of checker and export. Requiring zero imported axioms on the supported 4.33.1 export returned 73. Clipping either export to 688 bytes returned 74 in `V1`.

```sh
set -eu
d=replication/qwen4_router_replay
tmp=$(mktemp -d)
for v in 433 436; do
  gzip -dc "$d/export/RouterReplay-$v.omev2.gz" > "$tmp/$v.omev2"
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
d="$PWD/replication/qwen4_router_replay"
tmp=$(mktemp -d)
export LEAN_NUM_THREADS=1
lean --root=proofs -DwarningAsError=true -o "$tmp/RouterReplay.olean" proofs/RouterReplay.lean
cd "$tmp"
export LEAN_PATH="$tmp"
"$EX" RouterReplay -- $(cat "$d/export/theorems.txt") > export.ndjson
"$V1/evidentia_l4e_ingest" export.ndjson RouterReplay.omev2
sha256sum export.ndjson RouterReplay.omev2
```

Compare the two values with the corresponding transcript. I retained the compiler diagnostics and both export profiles.

## Platforms and release

| Execution | Seed compiler SHA-256 |
| --- | --- |
| Spark CPU and Omega MCP | `34d611ca0415eab1728d3234911d90e74af17ba9ab0c581d559f48274d7ca6d3` |
| Apple Silicon | `31e72871859828e19493d7395b9c70ff52e6f318bf1a8739863536d1897e2a72` |
| Raspberry Pi 5 | `28fca13d44054e26f78c33d1753fd5c005d08e9144d95985c90bd75b60885072` |

The three physical runs and a separate QEMU x86-64 Linux run on Spark yielded the same capsule. The x86 test set the verification script's target architecture to x86_64 and used the host's registered QEMU interpreter. No native x86 result is claimed. The original measurements are CPU observations. The verification here does not measure GPU performance.

I submitted the custom proof, witness and publisher under `DISC-20261214-006` on the selfplay-ai Discovery Board. The nine official gates ran in supervised dry-run mode to keep a single publisher after PDF inspection. `discovery/fulfill_result.tsv` records that stage. I omitted the local workspace prefix from the typesetting logs. I ran the same board ID again after simplifying the four-byte comparison. Both runs bound the same capsule. The upload, public manifest and download verification are separate post-release records.

I directed this study. OpenAI Codex (GPT-6) assisted with the implementation, measurements, proof development, article and release checks. The preprint is available under CC BY 4.0. See `LICENSE` and `NOTICE` for the software and the individual source notices for attribution.
