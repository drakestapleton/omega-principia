---
audit_metadata:
  paper_stem: weighted_batch_schedules
  audit_floor: "2026-11-28"
  checked_on: "2026-12-14"
  status: VERIFIED
  hardware_scope: CPU_ONLY
  lean_file: proofs/BatchSchedules.lean
  lean_verified: true
  lean_public_theorems: 84
  sorry_count: 0
  native_decide_count: 0
  axioms: [propext, Classical.choice, Quot.sound]
  broken_model_controls:
    - {name: neg_ctrl_three, broken_model: "Keep only three partial schedules on every interval", refuted: true}
    - {name: neg_ctrl_return, broken_model: "Begin and end a nonsingleton with the same specialist", refuted: true}
    - {name: neg_ctrl_single, broken_model: "Forbid an equal positive start and end even on a singleton", refuted: true}
    - {name: neg_ctrl_load_count, broken_model: "Minimizing the number of loads always minimizes cost", refuted: true}
    - {name: neg_ctrl_pairwise, broken_model: "Treat consecutive nonempty intersections as jointly feasible", refuted: true}
    - {name: neg_ctrl_highest, broken_model: "Keep only a highest scoring row and a fresh start", refuted: true}
    - {name: neg_ctrl_reset, broken_model: "Require a carry at every boundary with a common specialist", refuted: true}
    - {name: neg_ctrl_reprice, broken_model: "Keep the saving fixed when the price of a load changes", refuted: true}
    - {name: neg_ctrl_short, broken_model: "Serve three batches of seventeen with 48 positions", refuted: true}
    - {name: neg_ctrl_length, broken_model: "Accept any word of the correct length", refuted: true}
    - {name: neg_ctrl_no_overlap, broken_model: "Charge seventeen loads three times as a lower bound", refuted: true}
    - {name: neg_ctrl_constant_stride, broken_model: "Start consecutive windows a full batch width apart", refuted: true}
  omc_target_audit:
    witness: CLEAN
    publisher: CLEAN
  capsule_sha256: bda587578259018e3d0e1046e378553726db7509a38f8ea557893f481278b2c4
  omh08_x0: "0x0db7ce2ae81626bc"
  root_digest: "0x95e41aaa1b69d468"
---

# Four schedules suffice for a weighted batch interval

The question is how to keep enough possible orders for one interval of a batch sequence when the surrounding batches can change. I prove that four choices suffice, give an example that needs four, and check a separate coverage obligation in the Omega Immortal planner. This release covers the public scheduling problem in DISC-20261213-008. It measures no device performance.

Use an empty directory for the ZIP. Run the commands from its root or from a full Principia checkout. The evidence directory below is `replication/weighted_batch_schedules`. The first two files in the ZIP are the reviewed PDF and its source. The version on Zenodo includes the same files individually.

## Rebuild the finite check

```sh
set -eu
d=replication/weighted_batch_schedules
if test -f FILES.sha256; then shasum -a 256 -c FILES.sha256; fi
sh verify_node.sh --batch-schedules
```

Use `sha256sum` on a system without `shasum`. Set `OMC` to the absolute path of the native seeded compiler to select it explicitly. The verifier can also use a local installation or fetch the matching compiler from Interplane with the checksum in `TOOLCHAIN_PIN.sha256`. A locally supplied compiler needs no network access. The expected final line is

```text
BATCH_REPLAY_PASS intervals orders weighted_edits serpentine trace translator omp_sha256=bda587578259018e3d0e1046e378553726db7509a38f8ea557893f481278b2c4
```

The verifier checks 37 inputs listed in `INPUTS.sha256` and rebuilds two programs. It compares 21 plans and 21 malformed requests with the fixtures, reruns the finite checks, and verifies the sealed results and the three document projections. The executable reads `PLAN` and the request on standard input. The shell command below supplies that prefix.

## Try a particular batch change

```sh
sh run_collider.sh --batch-schedules '100/110/101/100'
sh run_collider.sh --batch-schedules '100/110/101/100+03=909'
sh run_collider.sh --batch-schedules '1100/1111/0011@24'
sh run_collider.sh --batch-schedules '1100/1111/0011@13'
```

Each slash starts the next batch. Use 2 to 17 rows of the same width from 1 to 12. The leftmost column is specialist 1. In each row, a zero means absence and a digit from 1 to 9 gives the price of loading that specialist. A row must contain a positive price. The general proof allows a price of zero for a present member. This digit format cannot express that case.

Use `+dd=row` to replace one batch. Number batches from 01 with two decimal digits. An optional `@xy` goes before the change. The two symbols encode outside requirements. Use 0 for a free end, 1 to 9 for the first nine labels, and A, B or C for labels 10, 11 or 12. If present, label x must be first in the first batch and label y last in the last batch. An absent label leaves its end free. The optimization counts only savings strictly inside this interval. Missing separators, spaces, empty batches and out-of-range indices produce `BATCH_INVALID` and exit 64.

* The first command makes four loads of total cost 4. Its carries are 1, 0 and 1. A zero carry means a fresh load.
* The second sets the two prices in batch 3 to nine. Keeping that same order now costs 20. The planner instead makes five loads of total cost 13. It keeps specialist 1 only at the middle boundary.
* The final two commands impose different outside requirements. Only the pair of carries 1 and 3 attains the best saving in the third command. Only 2 and 4 do so in the fourth. All four requests from the paper appear in `plans.txt`.

Each triple in `representatives` gives the first tag, last tag and saving for one of the four selections. The tag is zero for a fresh start or a singleton end. The triples can repeat. Use `carried` and `orders` for the chosen schedule. The two rebuild counts refer to a local change if requested and to the initial construction otherwise. Output counts include no duration estimates.

### Prompt for an agent

```text
In the Principia checkout or the extracted batch replication archive, run sh verify_node.sh --batch-schedules. Then run sh run_collider.sh --batch-schedules '100/110/101/100' and repeat with '100/110/101/100+03=909'. Show the specialist order, each carry, loads and total cost before and after the edit. Price the original order under the new prices. Explain why keeping specialist 1 at the middle boundary rules out both other carries. Check weighted_rule in proofs/BatchSchedules.lean. Give the first point of disagreement if the planner, the proof and the two recorded plans diverge. Use native Omega for arithmetic and include the commands, actual outputs and capsule SHA-256. Make no change to a live planner.
```

## Compare the original schedule

See `original/README.md` for the original files from omega-immortal revision `f9a86aa09e94c07d081880ce596b25daeaf9d649`, their license and commands for the unmodified planner. The two Omega functions copied into the witness are `serpentine_fill` and `serpentine_check_cov`. The proof uses the original five Lean definitions for constructing the load word. This part of the model uses labels starting at zero. Its inputs are positive counts S and B of specialists and batches. Every batch requires every specialist. One resident can be retained.

`Serves` requires the segment for each batch to cover all labels. Consecutive segments can share at most the last loaded label. The length of an optimal word is 1 + (S − 1)B. The theorem `window` identifies each window of the alternating construction, `every_batch` checks its coverage and `schedule_optimal` compares the word with every competitor in that model. A word with just the right length can fail. The executable tests all pairs with S and B from 1 through 256. The 15,460 pairs within the 4,096-entry limit required 1,034,735 window checks. On longer words the upstream generator must return zero. The example with 17 labels and three batches rejects a changed second entry as well as a length of 48.

## Replay the formal development

Use Lean 4.36.0 or 4.33.1, in a fresh build directory for each version. The source uses the default Lean `Init` import. Each theorem has a dependency report. `lean-436.log`, `lean-433.log` and `lean-mac.log` preserve the original reports.

```sh
set -eu
d=replication/weighted_batch_schedules
mkdir -p build
lean --version
lean --root=proofs -DwarningAsError=true -o build/BatchSchedules.olean proofs/BatchSchedules.lean > build/lean.log
test "$(grep -c axioms build/lean.log)" = 84
{ echo 'import BatchSchedules'; cat "$d/invalid.lean.in"; } > build/Invalid.lean
rc=0
LEAN_PATH="$PWD/build" lean -DwarningAsError=true build/Invalid.lean > build/invalid.log 2>&1 || rc=$?
test "$rc" = 1
test "$(grep -c 'error:' build/invalid.log)" = 6
test "$(grep -c 'is false' build/invalid.log)" = 6
```

The six false propositions test a return to the first specialist in a two-member batch, a prohibited singleton carry, stale savings, a stale choice under an outside constraint, the length of the 17-specialist schedule and the stride of a three-specialist schedule. Check the failure text to distinguish a false statement from an unresolved identifier. The separate twelve `neg_ctrl_` theorems prove counterexamples. The header lists the models they disprove.

### How the proof applies

1. `order_iff` checks whether prescribed first and last labels are possible for a batch without duplicates. With a single member the two ends can coincide. A larger batch forbids exactly the same positive label at both ends. Each feasible sequence of carries therefore admits independent choices of the orders inside the batches.
2. A partial schedule keeps its first tag, last tag and saving. `Represents t s` requires t to be a subfamily of s and provide a fitting replacement of at least equal saving for every possible request and every fitting member of s. `four` proves the four selections suffice. `tight_bound` proves the lower bound for families of actual partial schedules.
3. `join_rep` replaces one side first. It uses the new tag when replacing the other side. `exact_tree` and `query_anywhere` justify subinterval replacement inside larger trees. Agreement means equality of the best gain. Several optimal schedules can differ. `weighted_rule` covers every natural price at the middle boundary of the example.
4. The native program packs the carries into a word, stores four choices per node and breaks ties by the smaller packed word. It rebuilds the adjacent leaves and the union of their ancestor paths after a change. The formal model establishes the mathematical rule. Tests cover the implementation, including packing, parsing and incremental updates. No machine-code refinement theorem is claimed.

## Finite checks

The three enumerations use four batches of three binary columns, three batches of three columns with digits 0 to 2, and four batches of two columns with digits 0 to 3. Every row except the empty row appears. Cases common to multiple enumerations count in each. `weighted_examples` counts inputs from the two panels with more than two allowed digits.

The independent comparison enumerates the permutations of each nonempty batch by its ends. With at most three members, the ends determine the middle. It enumerates 856,953 full orders over 70,602 inputs. The oracle saves a load wherever two adjacent ends match. For all 775,257 pairs of requests the best saving agrees with the four-choice tree. `retained_entries` counts 282,408 checked slots, including repetitions.

I also tested 67,380 edits against full rebuilds. They include assignments of the old value as well as 152 edits on the wider instances of up to seventeen batches and twelve columns. All four slots agreed on tags, gain and carry word. The cumulative work on those edits was 101,114 leaf visits and 286,415 parent visits. `result.log` contains the exact counters. The full runs use CPU only.

## Replay the integer certificate

Use the kernel and frontend built at omega-evidentia revision `7a69d1e8a1a80deb6d86009e2df32048809ce78e`. Their Linux executable digests are in `evidentia.log`. The frontend emits two artifacts. The native kernel checks the eleven linear implications directly with no axioms. The generated Lean translation is an independent check of those implications. The representative families, interval composition and window proofs are checked in Lean. The Mac kernel has a zero digest field in its own output. The independent digest on the preceding line of `mac-imports.log` identifies that executable.

```sh
set -eu
mkdir -p build
evidentia_frontend emit proofs/BatchSchedules.espec build/bounds.omev build/BatchBounds.lean
cmp build/bounds.omev proofs/BatchSchedules.omev
cmp build/BatchBounds.lean replication/weighted_batch_schedules/BatchBounds.lean
evidentia_kernel --verify build/bounds.omev
```

For the last bound, two outer savings at most 1 and a middle saving of at least 9 give an advantage of at least 7. The test substitutes 8 for 7. The frontend still emitted the altered file. The kernel refused it with 76. A damaged header returned 74. See `evidentia-negative.log` and `bounds-mcp.json`.

## Check the two exported proof closures

Set `V1` to the build directory of the revision above and `V2` to that of `61ed15d6327b2b7d549f6ea6c8b55175175ea467`. The latter checks primitive definitions against its own supported profile. Compare the **reported** Merkle root in every successful run. The older kernel ignores trailing flags, including an attempted zero-axiom restriction. Use the newer kernel for the rejection test.

```sh
set -eu
d=replication/weighted_batch_schedules
mkdir -p build
gzip -dc "$d/BatchSchedules-433.omev2.gz" > build/from433.omev2
root433=1bdec3ad77e37ca5e36f47ae808f77a2407874b89fac597545e2eda3dc9a7e5e
root436=2f2aa4394a465e7e545fb9cb496cbf22e8b09b5259a40d0963a21616b51312e6
"$V1/evidentia_kernel_v2" --verify-v2 proofs/BatchSchedules.omev2 > build/pass436
grep "^OMEV02_KERNEL_V2_PASS .*slab_merkle_root=$root436 " build/pass436
"$V1/evidentia_kernel_v2" --verify-v2 build/from433.omev2 > build/pass433
grep "^OMEV02_KERNEL_V2_PASS .*slab_merkle_root=$root433 " build/pass433
"$V2/evidentia_kernel_v2" --verify-v2 build/from433.omev2 --require-root "$root433" > build/new433
grep "^OMEV02_KERNEL_V2_PASS .*slab_merkle_root=$root433 " build/new433
rc=0
"$V2/evidentia_kernel_v2" --verify-v2 proofs/BatchSchedules.omev2 --require-root "$root436" || rc=$?
test "$rc" = 75
rc=0
"$V2/evidentia_kernel_v2" --verify-v2 build/from433.omev2 --no-axioms --require-root "$root433" || rc=$?
test "$rc" = 73
```

The 4.36.0 closure has 2,511 declarations and fails the newer primitive check for `Nat.div`. The 4.33.1 closure has 2,463 declarations. Both have axiom mask 7. The zero-axiom rejection is intentional. See `omev2-436.log`, `omev2-433.log` and `mac-imports.log`. To regenerate a closure use matching builds of Lean and [lean4export](https://github.com/leanprover/lean4export) at revision `15f6055e299ad5b89345e533cc2192f4cc00f659`. Run the following in a fresh build directory per version. Compare `build/export.omev2` with the corresponding uncompressed file above.

```sh
set -eu
d=replication/weighted_batch_schedules
mkdir -p build
export LEAN_PATH="$PWD/build"
lean --root=proofs -DwarningAsError=true -o build/BatchSchedules.olean proofs/BatchSchedules.lean
lean4export BatchSchedules -- $(cat "$d/theorems.txt") > build/counts.ndjson
"$V1/evidentia_l4e_ingest" build/counts.ndjson build/export.omev2
```

## Inspect the executable evidence

```sh
omega-inspector scan src/omsci_weighted_batch_schedules.om --strict --json
omega-inspector scan src/omsci_weighted_batch_schedules_publish.om --strict --json
omega-inspector inspect replication/weighted_batch_schedules/chain.jsonl --json
omega-inspector verify-capsule paper/weighted_batch_schedules.omp --json
```

The Apple Silicon compiler's SHA-256 is `31e72871859828e19493d7395b9c70ff52e6f318bf1a8739863536d1897e2a72`. Spark and Pi 5 share the native AArch64 compiler `28fca13d44054e26f78c33d1753fd5c005d08e9144d95985c90bd75b60885072`. I also used the Omega Harness pin `34d611ca0415eab1728d3234911d90e74af17ba9ab0c581d559f48274d7ca6d3` on Spark. The x86-64 run is emulated by QEMU 8.2.2 on Spark. It is the only emulated run among the platform checks.

The executable commits to the digests of the Lean source, the integer certificate, the 4.36.0 proof export, the counters and the input manifest. That manifest includes the compressed 4.33.1 export. The capsule SHA-256 is `bda587578259018e3d0e1046e378553726db7509a38f8ea557893f481278b2c4`. Its two 64-bit identifiers are `0x0db7ce2ae81626bc` and `0x95e41aaa1b69d468`. Inspector and Zinga refused the one-bit change at offset 64 with return codes 61 and 74. A preliminary command produced two changed bytes. The earlier `two-byte.log` labels are incorrect. The Inspector receipt and the final x86 comparison show the intended octal change from 243 to 242. The verifier uses the explicit byte escape.

The dry run for DISC-20261213-008 passed all nine gates. Its result is in `discovery/fulfill_result.tsv`. The complete original planner needs its own compiler revision. The harness rejected that file at an unrelated routine. Both reused batch functions compile in the witness under the harness pin. The standalone notes in `original/README.md` preserve the initial upstream invocation issue and give the corrected command.
