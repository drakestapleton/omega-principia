---
audit_metadata:
  paper_stem: sorting_interval_counts
  audit_floor: "2026-11-28"
  checked_on: "2026-12-14"
  status: VERIFIED
  hardware_scope: CPU_ONLY
  lean_file: proofs/IntervalCounts.lean
  lean_verified: true
  lean_public_theorems: 117
  sorry_count: 0
  native_decide_count: 0
  axioms: [propext, Classical.choice, Quot.sound]
  broken_model_controls:
    - {name: neg_ctrl_four, broken_model: "Skip every active prefix of length four", refuted: true}
    - {name: neg_ctrl_order, broken_model: "Accept a permutation without testing order", refuted: true}
    - {name: neg_ctrl_count, broken_model: "Use order alone to certify multiplicities", refuted: true}
    - {name: neg_ctrl_length, broken_model: "Drop the common length hypothesis", refuted: true}
    - {name: neg_ctrl_suffix, broken_model: "Ignore changes to the suffix", refuted: true}
    - {name: neg_ctrl_reverse_arc, broken_model: "Treat a one-way empty-bin arc as a two-way equality", refuted: true}
    - {name: neg_ctrl_redundant, broken_model: "Expect three observations of 0 to protect the single observation of 2", refuted: true}
    - {name: neg_ctrl_erased, broken_model: "Drop one singleton from the two occupied bins in a three-bin alphabet", refuted: true}
    - {name: neg_ctrl_touch, broken_model: "Assume that covering every value suffices to identify the prefix", refuted: true}
    - {name: neg_ctrl_late_bin, broken_model: "Replace a late singleton with further tests of an earlier one", refuted: true}
    - {name: neg_ctrl_distinct, broken_model: "Deduplicate a multiset of queries before counting answer discrepancies", refuted: true}
    - {name: neg_ctrl_size_only, broken_model: "Predict the price of an erasure from the number of occupied bins alone", refuted: true}
  omc_target_audit:
    witness: CLEAN
    publisher: CLEAN
  capsule_sha256: 1236203c32bb8e2602ea7a4c2e540d28a5dde2deb830288614d196f0cdb00b6b
  omh08_x0: "0xd00e795512a5fa75"
  root_digest: "0x80be6fe8c9dd343f"
---

# How many interval counts certify a sorted output?

Use an empty directory for the ZIP. Run the commands from its root or from a full Principia checkout. The evidence directory below is `replication/sorting_interval_counts`. The first two files in the ZIP are the reviewed PDF and its source. The version on Zenodo includes the same files individually.

## Rebuild the finite check

```sh
set -eu
d=replication/sorting_interval_counts
if test -f FILES.sha256; then shasum -a 256 -c FILES.sha256; fi
sh verify_node.sh --sort-intervals
```

Use `sha256sum` on a system without `shasum`. Set `OMC` to the absolute path of the native seeded compiler to select it explicitly. The verifier can also use a local installation or fetch the matching compiler from Interplane with the checksum in `TOOLCHAIN_PIN.sha256`. A locally supplied compiler needs no network access. The expected final line is

```text
INTERVAL_REPLAY_PASS panel length_four plans cuts erasures trace translator omp_sha256=1236203c32bb8e2602ea7a4c2e540d28a5dde2deb830288614d196f0cdb00b6b
```

The 53 checks in `INPUTS.sha256` bind the theorem source, the native certificate, both proof imports, the generated programs, their inputs and the test results. The verifier then builds the witness, publisher and fourteen sorting programs. It compares every program's status and output to `harness/expected.log`, replays twenty plans, rejects ten malformed encodings and checks the capsule and outputs. The file `chain.jsonl` lists ten predecessor links in order.

## Check an interval plan

Write one digit per ordered bin, including zeros. For example, the input values 0, 2 and 4 over five bins give `10101`. The second argument is the number of answers that can go missing. With no second argument it defaults to zero. To test a supplied plan add a third argument made of two characters per interval. Each character is a boundary from 0 through 9, A, B or C. The pair `02` counts values at least 0 and less than 2. Use an empty quoted argument for a plan with no queries. Omitting it constructs an optimal plan.

```sh
sh run_collider.sh --sort-intervals 10101 2
sh run_collider.sh --sort-intervals 301 1
sh run_collider.sh --sort-intervals 301 1 01010123 && exit 1 || test "$?" = 76
sh run_collider.sh --sort-intervals 1010 0 021324 && exit 1 || test "$?" = 76
```

The first command returns eight tests and minimum distance three. Losing answers 0, 4 and 5 would hide a rival with counts `[0,0,1,0,2]`. The second shows that three well-chosen answers protect `[3,0,1]` from one erasure. The third shows how four poorly placed answers fail the same task. Erase answer 3 to hide `[3,1,0]`. The last example has a distance of zero, even with all three answers present.

The result uses zero-based indices. `queries` are half-open pairs. `minimum_tests` gives the optimum for the input and budget, even for a supplied plan. `distance` is the fewest differing query occurrences among all other histograms of the same length. The listed `rival` attains it, with disagreements at the reported indices. A null distance and null rival mean that length alone determines the histogram. Repeated tests are distinct answer occurrences. Length, tail and order checks are reliable and are outside the erasure budget.

* Exit 0 means the plan tolerates the erasures. Exit 76 returns a counterexample. The generator supports 1 to 12 bins, 0 to 9 copies per input bin, 0 to 9 erasures and up to 96 supplied intervals. A rival may have ten copies of a bin. It is printed as a JSON array.
* Invalid encodings return 64. Reject plans with an upper endpoint below the lower endpoint or beyond the alphabet. Empty intervals and the entire alphabet are legal and contribute zero information.
* A usable answer must come from the actual returned prefix. If an adversary changes an answer to a different number, the deletion model does not apply. Distinct intervals stored in one failed device may also be lost together.

### Prompt for an agent

```text
Reproduce sh verify_node.sh --sort-intervals, then run sh run_collider.sh --sort-intervals 301 1 01010123 and expect exit 76. Reconstruct both sorted lists from the two histograms. Recount each of the four intervals on each list. Delete the returned disagreement and check whether any difference remains. Compare against sh run_collider.sh --sort-intervals 301 1. Show why the new three-query plan tolerates every one-answer deletion. Cite the input hash, exact statuses and the Lean declarations repeated_iff, deletion_iff and optimal. Keep the facts about this instance separate from performance on unseen arrays.
```

## Check the upstream example

I used the open development generator from `omega-immortal` revision `584595b08ba489fb919e46258851271094ecf40e`. Only the generator, its license and notice are copied under `harness/original`. The report is limited to checking a returned prefix and identifying an omission in the public length panel. No conclusion about sealed evaluation, training or a language task follows from this example.

I supplied five candidate bodies under `harness`. The file `correct.body` performs adjacent swaps. The file `missing.body` wraps the loop in an active-length check. Both produce the same twelve-case digest at each capacity. The other three bodies damage one property. The suffix violation returns 10 on case 1, the lost value returns 30 on case 2, and the ordering error returns 20 on case 3. For both capacities, the files ending in `extra.om` insert an active array of length four, [1,0,0,0], before finalization and update the printed denominator. The omitted-length program returns 20 on case 13.

To regenerate the original ten harnesses on Linux AArch64, set `IMMORTAL_OMC` to the native compiler with SHA-256 `6ac2b1e7bd9b37f8800a0199960f9cb8170707d9fc58f51f3f00125a2d070173`. The reproduction requires neither the upstream weights nor a GPU.

```sh
set -eu
d=replication/sorting_interval_counts
h="$d/harness"
mkdir -p build
test "$(sha256sum "$IMMORTAL_OMC" | cut -d' ' -f1)" = 6ac2b1e7bd9b37f8800a0199960f9cb8170707d9fc58f51f3f00125a2d070173
"$IMMORTAL_OMC" < "$h/original/om/p1_sort_synth.om" > build/generator
chmod +x build/generator
for body in correct missing suffix loss order; do
  for capacity in 8 32; do
    build/generator gen-harness "$h/$body.body" "$capacity" "build/$body$capacity.om"
    cmp "build/$body$capacity.om" "$h/$body$capacity.om"
  done
done
```

The older harness compiler returned register error 12 on line 954 of the original generator. Both the Immortal pin and the Apple Silicon compiler generated the same ten sources. The fourteen executable units all build under the harness pin. See `harness-mcp.json`, `harness/gen.log`, `harness/mac.log`, `harness/spark.log` and the corresponding four extended programs. The generator remains unchanged.

## Replay the formal development

Use Lean 4.36.0 or 4.33.1, in a fresh build directory for each version. The source uses the default Lean `Init` import. Each theorem has a dependency report. `lean-436.log`, `lean-433.log` and `lean-mac.log` preserve the original reports.

```sh
set -eu
d=replication/sorting_interval_counts
mkdir -p build
lean --version
lean --root=proofs -DwarningAsError=true -o build/IntervalCounts.olean proofs/IntervalCounts.lean > build/lean.log
test "$(grep -c axioms build/lean.log)" = 117
{ echo 'import IntervalCounts'; cat "$d/invalid.lean.in"; } > build/Invalid.lean
rc=0
LEAN_PATH="$PWD/build" lean -DwarningAsError=true build/Invalid.lean > build/invalid.log 2>&1 || rc=$?
test "$rc" = 1
test "$(grep -c 'error:' build/invalid.log)" = 5
test "$(grep -c 'is false' build/invalid.log)" = 5
```

The five rejected propositions claim that the unsorted length-four prefix is ordered, a changed last singleton has the same count, a lost singleton changes zero answers, a five-pin cycle has four occurrences, and three occupied bins generate only two singleton tests. All five failed with explicit false propositions. The twelve named `neg_ctrl_` theorems are true statements giving counterexamples. The header pairs each of those with its rejected model.

| Claim | Declarations in IntervalCounts |
| --- | --- |
| Input multiplicities, untouched tail and order suffice | `checker`, `unique` |
| Length four is invisible to the public panel | `panel_same`, `neg_ctrl_four` |
| Cumulative counts describe actual lists | `draw_ranks`, `draw_sorted`, `table_witness` |
| Exact identification by strong connectivity | `connected_iff`, `sorting_iff` |
| Erasures and small witnesses | `threshold`, `deletion_iff`, `thin` |
| Optimum with all answers | `with_hole`, `without_hole`, `prefix_budget` |
| Repeated singleton queries in a sparse alphabet | `repeated_iff` |
| Minimum for positive erasure budgets | `erasure_bound`, `protect`, `optimal`, `trivial_resistance` |
| Four versus five tests | `one_erasure` |

The mathematical model uses lists of natural numbers and unbounded integer ranks. It covers the two small capacities and the full unsigned 64-bit alphabet in `prefix_budget`. The actual generated programs and the bounded cut enumerator were exercised separately. The proof does not certify the compiler.

## Finite results

For all 510 binary supports on one through eight bins the native replay constructed ten plans per support. It compared 863,600 nonconstant boundary assignments and accepted 250,920 cuts across the 5,100 plans. In 5,010 plans a rival exists. Each of the 74,809 query occurrences lies on a cut with exactly one more disagreement than the requested budget.

For an independent enumeration the planner reads every histogram with one through five bins and entries from 0 to 2. Each of 363 inputs is compared with every distinct same-total histogram, including those with counts greater than two. The five plans are the optimal designs for 0, 1 and 2 erasures, one singleton per input position and all width-two intervals. All 228,375 comparisons of rivals, comprising 1,200,792 answer checks, agree with the cut minima when grouped by input and plan. See `result.log`, `plans.txt` and `plans.log`.

## Replay the integer certificate

Use the kernel and frontend built at omega-evidentia revision `7a69d1e8a1a80deb6d86009e2df32048809ce78e`. Their Linux executable digests are in `evidentia.log`. The frontend emits two artifacts. The native kernel checks the fourteen linear implications directly with no axioms. The generated Lean translation is an independent check of those implications. The graph arguments, rank reconstruction and optimality proofs are checked in Lean. The Mac kernel has a zero digest field in its own output. The independent digest on the preceding line of `mac-imports.log` identifies that executable.

```sh
set -eu
mkdir -p build
evidentia_frontend emit proofs/IntervalCounts.espec build/bounds.omev build/IntervalBounds.lean
cmp build/bounds.omev proofs/IntervalCounts.omev
cmp build/IntervalBounds.lean replication/sorting_interval_counts/IntervalBounds.lean
evidentia_kernel --verify build/bounds.omev
```

The frontend produced a file even for the invalid strengthened last bound. The kernel rejected it with 76. A damaged header failed with 74. See `evidentia-negative.log` and `lean-mcp.json`. At r = 1 and p = 4 the omitted unit matters. The last bound proves p ≥ 2r + 2. The deliberately broken version demands p ≥ 2r + 3.

## Check the two exported proof closures

Set `V1` to the build directory of the revision above and `V2` to that of `61ed15d6327b2b7d549f6ea6c8b55175175ea467`. The latter checks primitive definitions against its own supported profile. Compare the **reported** Merkle root in every successful run. The older kernel ignores trailing flags, including an attempted zero-axiom restriction. Use the newer kernel for the rejection test.

```sh
set -eu
d=replication/sorting_interval_counts
mkdir -p build
gzip -dc "$d/IntervalCounts-433.omev2.gz" > build/from433.omev2
root433=8bc32b819842e3ceb86a52d2e7ed229d2b98ab8a77879ae1243150925e58b4e3
root436=c78f0ec931378155198b22d86601942c69450b48260a3bc9249b70be196736af
"$V1/evidentia_kernel_v2" --verify-v2 proofs/IntervalCounts.omev2 > build/pass436
grep "^OMEV02_KERNEL_V2_PASS .*slab_merkle_root=$root436 " build/pass436
"$V1/evidentia_kernel_v2" --verify-v2 build/from433.omev2 > build/pass433
grep "^OMEV02_KERNEL_V2_PASS .*slab_merkle_root=$root433 " build/pass433
"$V2/evidentia_kernel_v2" --verify-v2 build/from433.omev2 --require-root "$root433" > build/new433
grep "^OMEV02_KERNEL_V2_PASS .*slab_merkle_root=$root433 " build/new433
rc=0
"$V2/evidentia_kernel_v2" --verify-v2 proofs/IntervalCounts.omev2 --require-root "$root436" || rc=$?
test "$rc" = 75
rc=0
"$V2/evidentia_kernel_v2" --verify-v2 build/from433.omev2 --no-axioms --require-root "$root433" || rc=$?
test "$rc" = 73
```

The 4.36.0 closure has 2,821 declarations and fails the newer primitive check for `Nat.div`. The 4.33.1 closure has 2,767 declarations. Both have axiom mask 7. The zero-axiom rejection is intentional. See `omev2-436.log`, `omev2-433.log` and `mac-imports.log`. To regenerate a closure use matching builds of Lean and [lean4export](https://github.com/leanprover/lean4export) at revision `15f6055e299ad5b89345e533cc2192f4cc00f659`. Run the following in a fresh build directory per version. Compare `build/export.omev2` with the corresponding uncompressed file above.

```sh
set -eu
d=replication/sorting_interval_counts
mkdir -p build
export LEAN_PATH="$PWD/build"
lean --root=proofs -DwarningAsError=true -o build/IntervalCounts.olean proofs/IntervalCounts.lean
lean4export IntervalCounts -- $(cat "$d/theorems.txt") > build/counts.ndjson
"$V1/evidentia_l4e_ingest" build/counts.ndjson build/export.omev2
```

## Inspect the executable evidence

```sh
omega-inspector scan src/omsci_sorting_interval_counts.om --strict --json
omega-inspector scan src/omsci_sorting_interval_counts_publish.om --strict --json
omega-inspector inspect replication/sorting_interval_counts/chain.jsonl --json
omega-inspector verify-capsule paper/sorting_interval_counts.omp --json
```

The Apple Silicon compiler's SHA-256 is `31e72871859828e19493d7395b9c70ff52e6f318bf1a8739863536d1897e2a72`. Spark and Pi 5 share the native AArch64 compiler `28fca13d44054e26f78c33d1753fd5c005d08e9144d95985c90bd75b60885072`. I also used the Omega Harness pin `34d611ca0415eab1728d3234911d90e74af17ba9ab0c581d559f48274d7ca6d3` on Spark. The x86-64 run is emulated by QEMU 8.2.2 on Spark. It is the only emulated run among the platform checks. The x86-64 compiler initially ran out of registers. Factoring the cycle and the chord construction into separate functions fixed the build. I reran every platform with that source.

The source and proof hashes are in the manifests. The 64-bit replay identifiers are `0xd00e795512a5fa75` and `0x80be6fe8c9dd343f`. A one-bit change at offset 64 gives code 61 from Inspector and 74 from Zinga. The translator also rejects a well-formed capsule for a different paper.

In `discovery/initial` the first rehearsal stopped at the paper linter on diagram operators and a page range. The final diagrams use named path operations and the reference spells out the page range. The final rehearsal passed all nine gates. Both rehearsals were dry runs for the public sorting question in DISC-20261213-004. The ZIP contains the exact PDF, original sources, evidence and commands needed to reproduce the claim.
