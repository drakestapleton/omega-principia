---
audit_metadata:
  paper_stem: artisan_symbolic_probes
  audit_floor: "2026-11-28"
  checked_on: "2026-12-14"
  status: VERIFIED
  hardware_scope: CPU_ONLY
  lean_file: proofs/ArtisanProbes.lean
  lean_verified: true
  lean_public_theorems: 150
  sorry_count: 0
  native_decide_count: 0
  axioms: [propext, Classical.choice, Quot.sound]
  broken_model_controls:
    - {name: neg_ctrl_small_x, broken_model: "The point (1,2) identifies the winner", refuted: true}
    - {name: neg_ctrl_rounding, broken_model: "The point (1,3) identifies the winner", refuted: true}
    - {name: neg_ctrl_shadow, broken_model: "The point (3,2) activates the second primitive after the first", refuted: true}
    - {name: neg_ctrl_order, broken_model: "Reverse the ordered pair", refuted: true}
    - {name: neg_ctrl_parallel, broken_model: "Add residuals in place of ordered execution", refuted: true}
    - {name: neg_ctrl_too_few, broken_model: "Use row 09 alone for every tree through cost ten", refuted: true}
    - {name: neg_ctrl_idempotent_par, broken_model: "Treat parallel duplication of A as idempotent", refuted: true}
    - {name: neg_ctrl_round_to_zero, broken_model: "Round a negative half toward zero in a primitive", refuted: true}
    - {name: neg_ctrl_two_steps, broken_model: "Accept the reverse program from its cost and nine correct rows", refuted: true}
    - {name: neg_ctrl_cost_is_not_identity, broken_model: "Use minimum cost alone to identify a function", refuted: true}
    - {name: neg_ctrl_three_costs, broken_model: "Use (1,1) to distinguish programs through cost three", refuted: true}
    - {name: neg_ctrl_missing_zeros, broken_model: "Spend only four zeros to support distinct thresholds two and three", refuted: true}
  omc_target_audit:
    witness: CLEAN
    publisher: CLEAN
  capsule_sha256: 3582fe39131df1b723e7eea4d081c4d57f1a0e0496d82a5884159551704e5902
  omh08_x0: "0xa2a70b23b7b79453"
  root_digest: "0x43ca4e2e91992d75"
---

# One test for an Artisan composition and two for minimum cost

Run the commands from the root of the extracted archive or the Principia checkout. The archive puts the article first and its TeX source second. The publication metadata and code have separate licenses. See `LICENSE`, `NOTICE` and the notice in the proof source.

## Rebuild the finite check

```sh
set -eu
d=replication/artisan_symbolic_probes
if test -f FILES.sha256; then shasum -a 256 -c FILES.sha256; fi
sh verify_node.sh --artisan-probes
```

Use `sha256sum` on a system without `shasum`. Set `OMC` to the absolute path of the native seeded compiler to select it explicitly. The verifier can also use a local installation or fetch the matching compiler from Interplane with the checksum in `TOOLCHAIN_PIN.sha256`. A locally supplied compiler needs no network access. The expected final line is

```text
ARTISAN_REPLAY_PASS table grid comparisons profiles trace translator omp_sha256=3582fe39131df1b723e7eea4d081c4d57f1a0e0496d82a5884159551704e5902
```

The verifier first checks the hash of `INPUTS.sha256` and all 32 entries. It builds the original generated A9 program, the new native witness and the publication translator. It compares the public example rows, costs and scores, all 16,641 generated-program outputs, eight comparison cases, a 10-frame trace, the 672-byte capsule and the three publication projections. The negative tests must fail for the specified reasons.

## Test a particular program

```sh
sh run_collider.sh --artisan-probes ABSAS
sh run_collider.sh --artisan-probes ABP BAP
sh run_collider.sh --artisan-probes AAP AAPBS
```

The default right side is `ABS`. Each tree is a nonempty string of up to 127 uppercase characters with no spaces. Write each operation after its operands. `A`, `B` and the identity `I` are leaves. `S` runs the left operand and feeds its output to the right one. `P` runs both on the same input, adds the results and subtracts that input once. The grammar uses mathematical integers. It counts occurrences of A and B, including repetitions.

- `ABSAS` and `ABS` agree on all integer inputs. Appending A costs one operation without changing the function.
- `ABP` and `BAP` agree because parallel composition is commutative.
- `AAP` and `AAPBS` agree at (2,2) but differ at (1,3). Expect exit 76 with outputs (−1,1) and (−2,0). A mismatch here is a successful search for a counterexample.

Exit 0 means equality in the specified grammar. Exit 64 rejects malformed trees. Exit 2 reports an incorrect number of arguments. The comparator computes both minimum costs on (1,0) and (0,1). It reports `tests_used` for the subsequent comparison only. It also reports both values at (2,2) to test membership in the target class. Its largest allowed trees use 64 leaves. In `pairs.txt` the last two cases use the maximum of 64 leaves and exercise both tree shapes. The JSON in `comparisons.log` contains the corresponding answers.

### Prompt for an agent

```text
Run the Artisan comparison from the root of the replication archive or omega-principia. Compare AAP with AAPBS using sh run_collider.sh --artisan-probes AAP AAPBS. Preserve both programs. Explain why both give the same output on (2,2), verify the returned counterexample, then use the two axis values to establish their minimum costs. Point to the named theorems and the observed output. Treat exit 76 as a separating example. Do not generalize the result to other operators or machine overflow.
```

## Inputs and provenance

The source revision is [omega-mv](https://interplane.io/drakestapleton/omega-mv) `2480074f284aee7eca41643579ee37df6f1c0664`. The `upstream` directory contains the files below, byte-compared with that revision. The public search table defines the finite list. The unbounded tree grammar in the paper extends it.

| Original path | Use |
| --- | --- |
| `seed/ng/om4/artisan_discover.om` | Candidate order, primitive formulas and assembly of the generated program |
| `docs/evidence/artisan-a9/public_train_a9.tsv` | Twelve integer input and output pairs |
| `docs/evidence/artisan-a9/A9_DISCOVERY_SUMMARY.tsv` | The recorded costs and scores of all fifteen candidates |
| `docs/evidence/artisan-a9/discovered_symbolic.om` | The generated winner, compiled independently for the grid check |
| `docs/evidence/artisan-a9/discovered_symbolic.espec` and `.omev` | Original discovery bookkeeping checked in `upstream/evidentia.log` |
| `LICENSE` and `NOTICE` | Original source terms |

The original certificate checks seventeen arithmetic statements. The function-level proofs are the additional results in this release. There are no private examples or Mind4D records in the inputs.

## Replay the formal development

Use Lean 4.36.0 or 4.33.1, in a fresh build directory for each version. The source uses the default Lean `Init` import. Each theorem has a dependency report. `lean-436.log`, `lean-433.log` and `lean-mac.log` preserve the original reports.

```sh
set -eu
d=replication/artisan_symbolic_probes
mkdir -p build
lean --version
lean --root=proofs -DwarningAsError=true -o build/ArtisanProbes.olean proofs/ArtisanProbes.lean > build/lean.log
test "$(grep -c axioms build/lean.log)" = 150
{ echo 'import ArtisanProbes'; cat "$d/invalid.lean.in"; } > build/Invalid.lean
rc=0
LEAN_PATH="$PWD/build" lean -DwarningAsError=true build/Invalid.lean > build/invalid.log 2>&1 || rc=$?
test "$rc" = 1
test "$(grep -c 'error:' build/invalid.log)" = 4
test "$(grep -c 'is false' build/invalid.log)" = 3
```

The rejected claims say that (1,2) identifies the target, the two shadowed programs have equal price, reversing the order gives the target on row 09, and a cost-two theorem establishes completeness through cost three. See `invalid-433.log` and `invalid-436.log`. The twelve in-file controls prove negative statements and are included in the total of 150.

| Result | Lean declarations |
| --- | --- |
| Primitive signed floor convention | `shift_a`, `shift_b` |
| Target equality at one point | `left_step`, `classify`, `one_probe_iff`, `public_probe` |
| Public inputs and scores | `public_targets`, `public_scores`, `public_costs`, `public_qualified`, `public_inputs_exact` |
| Profiles, uniqueness and construction | `normal_form`, `profile_iff`, `fits_necessary`, `fits_sufficient`, `realizable_iff` |
| Exact cost and lower bound for cost measurement | `minimum_cost`, `price_two`, `price_one_impossible` |
| Complete tests and lower bound on their number | `upper`, `one_point_limit`, `pair_equal_iff`, `lower`, `no_finite_suite` |
| Comparator test choice and arithmetic windows | `tests_for_price`, `comparison`, `bounded_visit`, `bounded_join`, `bounded_shift` |

The Lean development models functions over the integers. The implementation reads postfix strings and uses signed 64-bit coordinates. The program checks the axis costs and bounds the traversal stack. The arithmetic windows cover the declared domain, including intermediate calls. Parsing, compiler behavior and the generated binaries are tested separately.

## Finite results

The witness prints its measurements in `result.log`. It reproduces all public scores and evaluates all fifteen programs on the integer square from −64 to 64. The original winner reads five batches selected by the row index modulo five, to fit the original input and output buffers. The ordered concatenation has SHA-256 `d535b8c2c5608bf571e17e1e5bed01addc67367a99631546703d98df96d64f58`.

The second test enumerates every postfix word of lengths 1, 3, 5, 7 and 9 over A, B, S and P. It keeps exactly the well-formed trees. The identity appears separately. Removing an identity operand of either operation preserves the other operand. The 7,882 positive-cost trees group into 99 nonidentity functions, and 770 compute the target. Each key stores all sixteen output coordinates on the complete eight-input suite at cost five. Each coordinate is stored in a byte after adding 64 and checking the range. The grouping compares full keys.

For the separate profile count, `count_profiles` starts with one choice for each number of unused zeros. For each positive threshold k it either skips the threshold or spends k zeros and a positive multiplicity. It convolves two independent sides. Overflow checks precede every coefficient update. The two methods agree at costs zero through five. The count at cost twelve uses the series only.

The ten frames use the twenty consecutive 64-bit words of five SHA-256 digests, read in big-endian groups. In order these are `ArtisanProbes.lean`, `ArtisanProbes.omev`, `ArtisanProbes.omev2`, `result.log` and `INPUTS.sha256`. The last digest is `39103726a3a39ac7da7ac8ed833c6e32c6716f4a1f66a2cbbf07ac265d2ccc0d`. Use the full file hashes for identity checks. The capsule alone cannot establish a theorem or detect every possible change to the inputs.


## Replay the integer certificate

Use the kernel and frontend built at omega-evidentia revision `7a69d1e8a1a80deb6d86009e2df32048809ce78e`. Their Linux executable digests are in `evidentia.log`. The frontend emits two artifacts. The native kernel checks the twelve linear implications directly with no axioms. The generated Lean translation is an independent check of those implications. The structural induction on program trees is checked separately in Lean. The Mac kernel has a zero digest field in its own output. The independent digest on the preceding line of `mac-imports.log` identifies that executable.

```sh
set -eu
mkdir -p build
evidentia_frontend emit proofs/ArtisanProbes.espec build/bounds.omev build/ArtisanBounds.lean
cmp build/bounds.omev proofs/ArtisanProbes.omev
cmp build/ArtisanBounds.lean replication/artisan_symbolic_probes/ArtisanBounds.lean
evidentia_kernel --verify build/bounds.omev
```

The frontend can emit an invalid derivation. The kernel rejected a false strengthened bound with exit 76 and a damaged header with exit 74. Both results appear in `evidentia-negative.log`.

## Check the two exported proof closures

Set `V1` to the build directory of the revision above and `V2` to that of `61ed15d6327b2b7d549f6ea6c8b55175175ea467`. The latter checks primitive definitions against its own supported profile. Compare the **reported** Merkle root in every successful run. The older kernel ignores trailing flags, including an attempted zero-axiom restriction. Use the newer kernel for the rejection test.

```sh
set -eu
d=replication/artisan_symbolic_probes
mkdir -p build
gzip -dc "$d/ArtisanProbes-433.omev2.gz" > build/from433.omev2
root433=5384b2024c8ff2f2d59fcd14ad52f9c4e43383a348d4f0d0a1d173e7adf4a70a
root436=ff0f1362fb784ae5504960cae4ac6b5d4a0beadf04fda095a040dfadf4fa1c73
"$V1/evidentia_kernel_v2" --verify-v2 proofs/ArtisanProbes.omev2 > build/pass436
grep "^OMEV02_KERNEL_V2_PASS .*slab_merkle_root=$root436 " build/pass436
"$V1/evidentia_kernel_v2" --verify-v2 build/from433.omev2 > build/pass433
grep "^OMEV02_KERNEL_V2_PASS .*slab_merkle_root=$root433 " build/pass433
"$V2/evidentia_kernel_v2" --verify-v2 build/from433.omev2 --require-root "$root433" > build/new433
grep "^OMEV02_KERNEL_V2_PASS .*slab_merkle_root=$root433 " build/new433
rc=0
"$V2/evidentia_kernel_v2" --verify-v2 proofs/ArtisanProbes.omev2 --require-root "$root436" || rc=$?
test "$rc" = 75
rc=0
"$V2/evidentia_kernel_v2" --verify-v2 build/from433.omev2 --no-axioms --require-root "$root433" || rc=$?
test "$rc" = 73
```

The 4.36.0 closure has 3,011 declarations and fails the newer primitive check for `Nat.div`. The 4.33.1 closure has 2,723 declarations. Both have axiom mask 7. The zero-axiom rejection is intentional. See `omev2-436.log`, `omev2-433.log` and `mac-imports.log`. To regenerate a closure use matching builds of Lean and [lean4export](https://github.com/leanprover/lean4export) at revision `15f6055e299ad5b89345e533cc2192f4cc00f659`. Run the following in a fresh build directory per version. Compare `build/export.omev2` with the corresponding uncompressed file above.

```sh
set -eu
d=replication/artisan_symbolic_probes
mkdir -p build
export LEAN_PATH="$PWD/build"
lean --root=proofs -DwarningAsError=true -o build/ArtisanProbes.olean proofs/ArtisanProbes.lean
lean4export ArtisanProbes -- $(cat "$d/theorems.txt") > build/artisan.ndjson
"$V1/evidentia_l4e_ingest" build/artisan.ndjson build/export.omev2
```

## Inspect the executable evidence

```sh
omega-inspector scan src/omsci_artisan_symbolic_probes.om --strict --json
omega-inspector scan src/omsci_artisan_symbolic_probes_publish.om --strict --json
omega-inspector inspect replication/artisan_symbolic_probes/chain.jsonl --json
omega-inspector verify-capsule paper/artisan_symbolic_probes.omp --json
```

The Apple Silicon replay used the native macOS compiler. The Spark and Raspberry Pi 5 runs used the same Linux AArch64 compiler. `verified-pin.log` gives a second compiler on Spark with SHA-256 `34d611ca0415eab1728d3234911d90e74af17ba9ab0c581d559f48274d7ca6d3`. `verified-qemu.log` gives the Linux x86-64 replay under QEMU 8.2.2 on Spark. Only three physical hosts are counted. `inspector.log` includes an independent Zinga capsule check, a damaged capsule and a valid capsule belonging to a different paper. The host logs record the executables built for each run.

The nine final checks of the A9 result for DISC-20261213-018 are in `discovery/`. The `initial/` subdirectory keeps a failed rehearsal for provenance. It stopped at gate six because the source did not print the theorem dependencies. After adding those commands and shortening comments, I rebuilt the exports with both Lean versions. They were byte-identical to the earlier exports. The hash of the source changed, so I rebuilt the capsule and used the new capsule in all publication checks. The old capsule digest beginning `bdef16c2` belongs only to that failed rehearsal. The empty fifth log records the absence of output for a rejected S9 input. The render log is compressed without changing its contents. The discovery dry run used the core files. A separate publication rehearsal adds this archive, its public evidence and the article files.
