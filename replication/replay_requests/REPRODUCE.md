---
audit_metadata:
  paper_stem: replay_requests
  audit_floor: "2026-11-28"
  checked_on: "2026-12-14"
  status: VERIFIED
  hardware_scope: CPU_ONLY
  lean_file: proofs/ReplayRequests.lean
  lean_verified: true
  lean_public_theorems: 118
  sorry_count: 0
  native_decide_count: 0
  axioms: [propext, Classical.choice, Quot.sound]
  broken_model_controls:
    - {name: neg_ctrl_order, broken_model: "Three requests in the given order reach the fourth rank", refuted: true}
    - {name: neg_ctrl_free_one, broken_model: "One request suffices in free order", refuted: true}
    - {name: neg_ctrl_set, broken_model: "The word (2,1) can introduce both ranks in order", refuted: true}
    - {name: neg_ctrl_gap, broken_model: "A missing rank leaves threshold zero for (1,3)", refuted: true}
    - {name: neg_ctrl_duplicate, broken_model: "A repeated rank requires no distinctness condition", refuted: true}
    - {name: neg_ctrl_too_early, broken_model: "A request starting at two can advance a prefix of one", refuted: true}
    - {name: neg_ctrl_optional, broken_model: "Keep 195 without 194", refuted: true}
    - {name: neg_ctrl_independent, broken_model: "All eight flags can be chosen independently", refuted: true}
    - {name: neg_ctrl_transitive, broken_model: "Keep 740 and 742 without 739", refuted: true}
    - {name: neg_ctrl_intersection, broken_model: "Intersection always preserves a good prefix", refuted: true}
    - {name: neg_ctrl_insert, broken_model: "An arbitrary insertion always preserves a good prefix", refuted: true}
    - {name: neg_ctrl_delete, broken_model: "An arbitrary deletion always preserves a good prefix", refuted: true}
    - {name: neg_ctrl_shorter, broken_model: "At most 404 requests regenerate the complete ordered trace", refuted: true}
  omc_target_audit:
    witness: CLEAN
    publisher: CLEAN
  capsule_sha256: 31255bd84d40d4ee00b23dcc61911d35f21c7d9220195bb73a3fbcc1780fc163
  omh08_x0: "0x97e56e98ee0ef5f7"
  root_digest: "0x8d036980ba750d84"
---

# Which requests reproduce a proof export?

I asked which requests reproduce a particular declaration sequence and compared the actual proof files. This is the public 29-module example of DISC-20261213-005. A result about an export format gives no new mass-gap theorem.

## Start here

Extract the ZIP to a new directory. Run the commands at its root or in the Principia checkout. The folder `replication/replay_requests` contains this study's inputs. Use `sha256sum` where `shasum` is unavailable. Set `OMC` to an absolute path to the seeded compiler to run offline. Otherwise the verifier can use an installed compiler or retrieve a pinned release from Interplane.

```sh
set -eu
d=replication/replay_requests
if test -f FILES.sha256; then shasum -a 256 -c FILES.sha256; fi
sh verify_node.sh --replay-requests
```

The final line should read

```text
REQUEST_REPLAY_PASS words minima rules exports trace translator omp_sha256=31255bd84d40d4ee00b23dcc61911d35f21c7d9220195bb73a3fbcc1780fc163
```

The verifier first checks the 147 entries in `INPUTS.sha256`. It rebuilds the solver, the rank projection and the publication program, checks the archived exports and syntax controls, regenerates the Lean table and compares the three document outputs. It does not invoke Lean, contact Zenodo or execute a live deposit. The optional re-export steps below require additional tools.

## Run another trace

```sh
sh run_collider.sh --replay-requests
sh run_collider.sh --replay-requests --choices
printf '4\n1 1\n1 2\n1 3\n1 4\n3 1 2 3\n' | sh run_collider.sh --replay-requests -
rc=0
printf '2\n2 2 1\n' | sh run_collider.sh --replay-requests - || rc=$?
test "$rc" = 76
```

With no filename the solver uses the 822 requests in `data/requests.trace.gz`. Supply a plain trace file or a single dash to read standard input. The first line contains the target size. Each subsequent line gives a word length followed by its ranks separated by single spaces. The parser reads decimal integers separated by one space or newline and needs a separator after the last integer. Use one word per line for readability. Omit leading zeros and keep the ranks within each word distinct. The supported limits are 1 to 8,192 target ranks and 1 to 1,024 nonempty requests. Keep each rank in the target range.

The five-request example gives `FREE 2 5 4` and `ORDERED 4 1 2 3 4`. The last case offers only (2,1) and cannot complete. Malformed words return 64. More than 1,024 requests return 70. Exit 76 in default mode means there is no complete subsequence in the given order, even if a reordered plan exists. The default command reports one row per request followed by the target, the exact count of successful ordered subsets, the free-order plan, its lower-bound marks and the in-order plan. Each row gives the request number, word length, left threshold, right endpoint and length of the original good prefix so far. The first mismatch in the summary is a request number.

The `--choices` option tests the block partition and a restricted form of dependencies with disjoint groups and a single parent for each child after reduction. A failed structural test does not imply that the general problem has no solution. This mode checks at most ten interdependent flags.

## What the files show

* `data/order.log` records the two minima and the greedy marks. The final decimal count is also present in `data/choices.log.gz`. Both counts are `75 * 2^409`. One program path accumulates all legal prefix counts. Another counts independent groups and enumerates the linked flags.
* `data/certificate.log` gives each compulsory request and a rank it alone can supply. Kind 0 checks set coverage. Kind 1 checks ordered introduction. Their respective minima are 284 and 405. The last field of each `MINIMUM` line is the first changed position in the projected sequence, 1,607 for the set minimum and zero if none changed.
* `data/blocks.lean.in` is the actual table in `proofs/ReplayRequests.lean`. The formal model stores words and paths in reverse order. A block starts at an owner's left threshold and ends at its right endpoint. Every optional interval stays in one block and misses its final position.
* `data/comparison.log` compares the 822 individual omissions and 256 settings of the eight flags with no independent extras. `data/comparison-full.log` compares the same flags with all the independent extras. After each trial number come status (0 identical, 1 reordered, 2 missing), length, first differing position or zero and two digest equality bits. The low bit checks the raw Lean export and the next bit checks OMEV02. The comparison fails if the order model predicts the wrong sequence or the digests disagree with the observed identity decision.
* The raw files for the two distinct OMEV02 results are compressed under `data`. For a fresh export from Lean, use `replication/replay_requests/EXPORTS.md`. That file includes the much longer optional experiment with each omission and both groups of 256. The recorded projection compares declaration names and kinds. Type checking takes place separately.

### Prompt for an agent

```text
In the Principia checkout or the extracted replication ZIP, run sh verify_node.sh --replay-requests, then sh run_collider.sh --replay-requests --choices. Compare requests 12 and 13 in replication/replay_requests/data/order.log. Explain which rank forces request 12 even though no declaration name belongs only to it. Find the first change in set.trace and compare the two Merkle roots. Check table_characterization in proofs/ReplayRequests.lean and Replay.total in the separate native proof. Explain why 742 requires 739 even when 740 is present. Report any mismatch with its row, digest and command. Keep the check offline and leave the proof store and publication state unchanged.
```

## Lean verification

Use a fresh directory per toolchain, with Lean 4.36.0 or 4.33.1. These are the article proofs. Lean 4.32.0 is needed only to regenerate the upstream Yang example.

```sh
set -eu
d=replication/replay_requests
mkdir -p build
lean --version
lean --root=proofs -DwarningAsError=true -o build/ReplayRequests.olean proofs/ReplayRequests.lean > build/lean.log
test "$(grep -c axioms build/lean.log)" = 118
{ echo 'import ReplayRequests'; cat "$d/invalid.lean.in"; } > build/Invalid.lean
rc=0
LEAN_PATH="$PWD/build" lean -DwarningAsError=true build/Invalid.lean > build/invalid.log 2>&1 || rc=$?
test "$rc" = 1
test "$(grep -c 'error:' build/invalid.log)" = 6
test "$(grep -c 'is false' build/invalid.log)" = 6
```

Every one of the 118 public theorems has a dependency report. Thirteen are counterexamples to incorrect rules. The six separate invalid statements must each fail. The reports include the Lean MCP diagnostics as well as native Lean runs.

The theorem `threshold` handles the reverse scan. `greedy_minimum` and `ordered_minimum` give the optimization results. For the actual 822 intervals, see `table_witness`, `table_minimum`, `table_unique` and `table_characterization`. The quantification over input words assumes the projection. A separate statement, `set_minimum`, uses the exclusive-rank hypothesis checked by the executable. The count factors through `branch_count` and `total_assignments`. This proof does not assert that matching projection entails byte equality.

## Evidentia and Zinga

Set `V1` and `V2` to the absolute build directories of omega-evidentia at `7a69d1e8a1a80deb6d86009e2df32048809ce78e` and `61ed15d6327b2b7d549f6ea6c8b55175175ea467` respectively. Use Linux for this block and put the V1 frontend and integer kernel on PATH.

```sh
set -eu
mkdir -p build
evidentia_frontend emit proofs/ReplayRequests.espec build/bounds.omev build/ReplayBounds.lean
cmp build/bounds.omev proofs/ReplayRequests.omev
cmp build/ReplayBounds.lean replication/replay_requests/ReplayBounds.lean
evidentia_kernel --verify build/bounds.omev
```

The native integer certificate covers 13 local implications without axioms. The canonical frontend emitted it on Linux. The local Apple compiler did not build the Linux frontend. The native Mac kernel did verify the integer file. The two discarded specifications under `controls` document an unused variable and a reserved word in intermediate Lean output. The final file passes with warnings treated as errors.

The following checks cover the two exports of the article. For the older kernel check its printed root explicitly. The 4.36.0 file is verified by the older kernel. The later kernel rejects the imported definition of `Nat.div` with code 75. It accepts the 4.33.1 file when the three standard axioms are allowed and rejects it with code 73 if they are forbidden.

```sh
set -eu
d=replication/replay_requests
mkdir -p build
gzip -dc "$d/ReplayRequests-433.omev2.gz" > build/from433.omev2
root433=140645849a86dee1276d3b321779ab9435c4364a9d0a6767510794af3bacd3bf
root436=d3080737384df911078f787a390087e0474e172a0167d185c07a363e14c87051
"$V1/evidentia_kernel_v2" --verify-v2 proofs/ReplayRequests.omev2 > build/pass436
grep "^OMEV02_KERNEL_V2_PASS .*slab_merkle_root=$root436 " build/pass436
"$V1/evidentia_kernel_v2" --verify-v2 build/from433.omev2 > build/pass433
grep "^OMEV02_KERNEL_V2_PASS .*slab_merkle_root=$root433 " build/pass433
"$V2/evidentia_kernel_v2" --verify-v2 build/from433.omev2 --require-root "$root433" > build/new433
grep "^OMEV02_KERNEL_V2_PASS .*slab_merkle_root=$root433 " build/new433
rc=0
"$V2/evidentia_kernel_v2" --verify-v2 proofs/ReplayRequests.omev2 --require-root "$root436" || rc=$?
test "$rc" = 75
rc=0
"$V2/evidentia_kernel_v2" --verify-v2 build/from433.omev2 --no-axioms --require-root "$root433" || rc=$?
test "$rc" = 73
```

To regenerate a file, use a build of [lean4export](https://github.com/leanprover/lean4export/tree/15f6055e299ad5b89345e533cc2192f4cc00f659) at revision `15f6055e299ad5b89345e533cc2192f4cc00f659` for the Lean toolchain in use. Start a fresh build directory and put both executables on PATH.

```sh
set -eu
d=replication/replay_requests
mkdir -p build
export LEAN_PATH="$PWD/build"
lean --root=proofs -DwarningAsError=true -o build/ReplayRequests.olean proofs/ReplayRequests.lean
lean4export ReplayRequests -- $(cat "$d/theorems.txt") > build/counts.ndjson
"$V1/evidentia_l4e_ingest" build/counts.ndjson build/export.omev2
```

Check `build/export.omev2` against the uncompressed 4.33.1 file or the 4.36.0 file in `proofs` as appropriate. Their SHA-256 values are `ce46df35d67feb6a26392a47a5389a20c77c11ec98b01fdafb9ddb20aaa6499e` and `8271f85a6e5dea0ce093d856ef55e2d5914c6a47471c37f01052ddd3bf2734bc`.

### A separate native proof

Set and export `ZINGA` to the absolute path to `bin/zinga` in bazinga revision `b826fc7bf69a12c3e53ff504594ee650a3872a51`. Set and export `STORE` and `KERNEL` to `$V2/evidentia_store` and `$V2/evidentia_kernel_v2`.

```sh
make -f replication/replay_requests/native/Makefile verify
"$ZINGA" verify-capsule paper/replay_requests.omp 0x97e56e98ee0ef5f7
```

The 43 declarations in `native/ReplayMasks.evp` include 14 theorems. Two equality lemmas and core definitions come from the OM4D02 native supplement, originally based on BazingaProtocolLaw. See the source notice. This proof starts without imports or axioms. It reduces the transitive condition, proves the two closure properties for one link, counts the acceptable combinations of the eight linked flags and proves the formula for any number of additional independent flags. It assumes the five dependencies. The machine-checked 822-row table in Lean and the projection checks establish the link to this dataset.

Both native verifiers require root `a91f832ebff72bee49d344883f480f60a799d410b55641ea963056e459e1baa9`. The test changes a count, a prerequisite and the doubling step. Each altered proof must fail even at its own recomputed root. The same target exercises a wrong root, a changed source manifest and the rejection of an imported file with standard axioms under the strict policy. The two logs in `native` record separate Mac and Spark checks. No store write or network access is required.

## Compiler identities and publication checks

```sh
omega-inspector scan src/omsci_replay_requests.om --strict --json
omega-inspector scan src/omsci_replay_requests_publish.om --strict --json
omega-inspector inspect replication/replay_requests/chain.jsonl --json
omega-inspector verify-capsule paper/replay_requests.omp --json
```

The Apple Silicon compiler's SHA-256 is `31e72871859828e19493d7395b9c70ff52e6f318bf1a8739863536d1897e2a72`. Spark and Pi 5 share the native AArch64 compiler `28fca13d44054e26f78c33d1753fd5c005d08e9144d95985c90bd75b60885072`. I also used the Omega Harness pin `34d611ca0415eab1728d3234911d90e74af17ba9ab0c581d559f48274d7ca6d3` on Spark. The x86-64 run is emulated by QEMU 8.2.2 on Spark. It is the only emulated run among the platform checks.

The capsule commits to the SHA-256 words of the article proof source, the integer proof, the 4.36.0 proof export, the counter report and the input manifest. The manifest includes the compressed 4.33.1 proof file, separate native counting proof and experimental data. Its digest is `a396c0a6a21e037edcb705ac68563089afe040aaf7c40921ac9eef3f3fc3767d`. The OMSC01 capsule has SHA-256 `31255bd84d40d4ee00b23dcc61911d35f21c7d9220195bb73a3fbcc1780fc163`, identifier `0x97e56e98ee0ef5f7` and root `0x8d036980ba750d84`. Inspector and Zinga rejected a one-bit edit at offset 64. The S9 program also refuses a different valid paper's capsule. The discovery dry run passed all nine gates. Its result is in `discovery/fulfill_result.tsv`.

The first layout run stopped at gate 8. The paper linter flagged the TeX dashes in the diagram and the name Yang-Mills. I used `to` for the diagram edges and revised the sentence. `discovery/first` preserves the first outcome and the preflight source. Neither dry run made a deposit. The printed PDF comes from the second Linux render. The independent Apple render gave the same four pages of extracted text. The new witness and both proof exports stayed fixed between these renders.

One of the omission exports initially timed out after 45 seconds. The receipt `replication/replay_requests/controls/timeout711.log` identifies the incomplete output. I discarded the partial file and ran request 711 again with a longer limit. The complete observation appears in the trial data. The case collisions from my first Mac attempt are documented in the paper and the `controls/case` logs. Regenerate the files by request number to keep every digest distinct by position.
