---
audit_metadata:
  paper_stem: omega_immortal_wave1_kernel_omia
  audit_floor: "2026-11-28"
  checked_on: "2026-12-14"
  status: VERIFIED
  hardware_scope: CPU_ONLY
  lean_file: proofs/ReflectionSupport.lean
  lean_verified: true
  lean_public_theorems: 58
  sorry_count: 0
  native_decide_count: 0
  axioms: [propext, Classical.choice, Quot.sound]
  broken_model_controls:
    - {name: neg_ctrl_unreachable_label, broken_model: "Use any verified record even if its label has no preimage", refuted: true}
    - {name: neg_ctrl_unverified, broken_model: "Use a record whose verification bit is false", refuted: true}
    - {name: neg_ctrl_kind, broken_model: "Accept a refusal as a certificate", refuted: true}
    - {name: neg_ctrl_nonconstant, broken_model: "Restrict a free evaluator at an active index to the predicate x = 0", refuted: true}
    - {name: neg_ctrl_fixed_interpretation, broken_model: "An active index suffices under a fixed evaluator", refuted: true}
    - {name: neg_ctrl_drop_direction, broken_model: "Combine two split witnesses without directedness", refuted: true}
    - {name: neg_ctrl_infinite_extension, broken_model: "Pass every numeral and then infer the variable instance", refuted: true}
    - {name: neg_ctrl_open_sum, broken_model: "Adding an unrestricted variable preserves a finite bound", refuted: true}
  omc_target_audit:
    witness: CLEAN
    publisher: CLEAN
  capsule_sha256: ebda5b2e38fe9aeda571982dfb7563b881746546574196ec6670505fe169e4fd
  omh08_x0: "0x9f6fa14a51f7c1d8"
  root_digest: "0xc8f86ad5dc7a06c5"
---

# When one program suffices for a reflected proof

Run the commands from the root of the extracted archive or the Principia checkout. The archive puts the article first and its TeX source second. The publication metadata and code have separate licenses. See `LICENSE`, `NOTICE` and the notice in the proof source.

## Rebuild the finite check

```sh
set -eu
d=replication/omega_immortal_wave1_kernel_omia
if test -f FILES.sha256; then shasum -a 256 -c FILES.sha256; fi
sh verify_node.sh --reflection
```

Use `sha256sum` on a system without `shasum`. Set `OMC` to the absolute path of the native seeded compiler to select it explicitly. The verifier can also use a local installation or fetch the matching compiler from Interplane with the checksum in `TOOLCHAIN_PIN.sha256`. A locally supplied compiler needs no network access. The expected final line is

```text
REFLECTION_REPLAY_PASS registry inclusion programs prefix trace translator omp_sha256=ebda5b2e38fe9aeda571982dfb7563b881746546574196ec6670505fe169e4fd
```

The verifier checks the SHA-256 of `INPUTS.sha256` and every listed input. It builds the witness and the publication translator. It compares the finite output (`DATA`), trace (`TRCE`), sealed capsule (`CAPS`) and all three projections against files in the archive. The projections are the article source, citation file and Zenodo metadata. Regenerating the PDF separately with Tectonic can change its file metadata. The supplied article has SHA-256 `1d0cf84d416f9d52c01c2409709f5c9f11e2b941a01cf368e60f3cd185b0c14b`.

The test uses exact integers. The first model has two program indices, two labels, two predicate indices and two inputs. Each label map is paired with each subset of the four index and label pairs. The test compares reachability with evaluation by all Boolean tables on programs and inputs. It also tests compatibility on the finite predicate tables. For a fixed evaluator the same table serves every use. Among 560 index cases in which the union covers both inputs, 464 have a common program and 96 split the inputs across programs. The length test checks maxima 0 through 255 and the first miss for each maximum. These checks illustrate the models on small inputs. The unbounded statements depend on the proofs.

The `JOIN` and `DROP` tests reject merging witnesses without directedness and counting a record with an unreachable label. Both exit 76. A changed bit at byte offset 64, a missing byte and an extra byte cause exit 61 in the witness verifier and each publication projection. The six additional witness controls appear in `witness.log`. A digest fold identifies the run. Use the full SHA-256 manifest for file identity.

## Check the derivations

Lean 4.36.0 and Lean 4.33.1 both accept the standalone file. Each run prints axioms for all 58 public results and one private helper. Only propositional extensionality, quotient soundness and classical choice occur in the allowed set. The file includes eight proved counterexamples or restrictions. The seven *false* examples are in a separate file so that a failed build of the valid proof cannot count as successful rejection.

```sh
set -eu
d=replication/omega_immortal_wave1_kernel_omia
mkdir -p build
lean --version
lean -DwarningAsError=true proofs/ReflectionSupport.lean
lean -DwarningAsError=true "$d/ReflectionBounds.lean"
cat proofs/ReflectionSupport.lean "$d/invalid.lean.in" > build/Invalid.lean
if lean build/Invalid.lean > build/invalid.log 2>&1; then exit 1; fi
grep 'error:' build/invalid.log
test "$(grep -c 'error:' build/invalid.log)" = 7
```

The original [Wave 1](https://interplane.io/drakestapleton/omega-immortal) file is `proofs/OmKernelLaw.lean` at revision `2b4b26eace4a53a9537d23ef28edeff884ad4f8a`. The archive keeps that file, its license and its notice in `upstream/`. These commands compare the lines I reused. The subsequent axiom checks, closing namespace and work under `Support` are outside this comparison.

```sh
sed -n '33,102p;145,163p;187,193p;201,212p;218,244p;252,311p;315,357p' "$d/upstream/OmKernelLaw.lean" > build/fragment
sed -n '18,255p' proofs/ReflectionSupport.lean | cmp - build/fragment
```

The fragment contains the substitution, reflection and soundness lemmas. The proof list in `theorems.txt` gives the public export roots. See `registry_iff_total`, `exact_atom` and `order_embedding` for the free evaluator. See `finite_uses`, `uniform_iff` and `rigid_order` for a fixed evaluator. The split and length results include `split_derived`, `neg_ctrl_drop_direction`, `same_numerals`, `same_models`, `strict` and `prefix_exact`. The latter uses the given grammar of terms. No bound is asserted for a different grammar.

The earlier system replay in `upstream/wave1.log.gz` is provided for provenance. The execution patch in `upstream/lease.diff` adjusts CPU affinity and scratch paths for that host. The proof above requires neither that environment nor those tests.

## Replay the integer certificate

Use the kernel and frontend built at omega-evidentia revision `7a69d1e8a1a80deb6d86009e2df32048809ce78e`. Their Linux executable digests are in `evidentia.log`. The frontend emits two artifacts. The native kernel checks the eight linear implications directly with no axioms. The generated Lean translation is an independent check of those implications. Neither the integer proof nor the finite test establishes the induction on derivations.

```sh
set -eu
mkdir -p build
evidentia_frontend emit proofs/ReflectionSupport.espec build/bounds.omev build/ReflectionBounds.lean
cmp build/bounds.omev proofs/ReflectionSupport.omev
cmp build/ReflectionBounds.lean replication/omega_immortal_wave1_kernel_omia/ReflectionBounds.lean
evidentia_kernel --verify build/bounds.omev
```

The frontend can emit an invalid derivation. The kernel rejected a false strengthened bound with exit 76 and a damaged header with exit 74. Both results appear in `evidentia-negative.log`.

## Check the two exported proof closures

Set `V1` to the build directory of the revision above and `V2` to that of `61ed15d6327b2b7d549f6ea6c8b55175175ea467`. The latter checks primitive definitions against its own supported profile. Compare the **reported** Merkle root in every successful run. The older kernel ignores trailing flags, including an attempted zero-axiom restriction. Its successful exit under that flag in `omev2-profile.log` offers no evidence for the restriction.

```sh
set -eu
d=replication/omega_immortal_wave1_kernel_omia
mkdir -p build
gzip -dc "$d/ReflectionSupport-433.omev2.gz" > build/from433.omev2
root433=239a9ca405fcba13c5469456762278a7678a4b5cd7b4d146cb0be4140b8504e6
root436=e51d34b0fe1a2da21bc187d31bbced158c1e707989de873b03f212370624922f
"$V1/evidentia_kernel_v2" --verify-v2 proofs/ReflectionSupport.omev2 > build/pass436
grep "^OMEV02_KERNEL_V2_PASS .*slab_merkle_root=$root436 " build/pass436
"$V1/evidentia_kernel_v2" --verify-v2 build/from433.omev2 > build/pass433
grep "^OMEV02_KERNEL_V2_PASS .*slab_merkle_root=$root433 " build/pass433
"$V2/evidentia_kernel_v2" --verify-v2 build/from433.omev2 --require-root "$root433" > build/new433
grep "^OMEV02_KERNEL_V2_PASS .*slab_merkle_root=$root433 " build/new433
rc=0
"$V2/evidentia_kernel_v2" --verify-v2 proofs/ReflectionSupport.omev2 --require-root "$root436" || rc=$?
test "$rc" = 75
rc=0
"$V2/evidentia_kernel_v2" --verify-v2 build/from433.omev2 --no-axioms --require-root "$root433" || rc=$?
test "$rc" = 73
```

The 4.36.0 closure has 1,068 declarations and fails the newer primitive check for `Nat.div`. The 4.33.1 closure has 1,043 declarations. Both have axiom mask 7. The zero-axiom rejection is intentional. See `omev2-controls.log`, `omev2-433.log` and `mac-imports.log`. To regenerate a closure use matching builds of Lean and [lean4export](https://github.com/leanprover/lean4export) at revision `15f6055e299ad5b89345e533cc2192f4cc00f659`. Run the following in a fresh build directory per version. Compare `build/export.omev2` with the corresponding uncompressed file above.

```sh
set -eu
d=replication/omega_immortal_wave1_kernel_omia
mkdir -p build
export LEAN_PATH="$PWD/build"
lean --root=proofs -DwarningAsError=true -o build/ReflectionSupport.olean proofs/ReflectionSupport.lean
lean4export ReflectionSupport -- $(cat "$d/theorems.txt") > build/reflection.ndjson
"$V1/evidentia_l4e_ingest" build/reflection.ndjson build/export.omev2
```

## Inspect the executable evidence

```sh
omega-inspector scan src/omsci_omega_immortal_wave1_kernel_omia.om --strict --json
omega-inspector scan src/omsci_omega_immortal_wave1_kernel_omia_publish.om --strict --json
omega-inspector inspect replication/omega_immortal_wave1_kernel_omia/chain.jsonl --json
omega-inspector verify-capsule paper/omega_immortal_wave1_kernel_omia.omp --json
```

The Apple Silicon replay used the native macOS compiler. The Spark and Raspberry Pi 5 runs used the same Linux AArch64 compiler. `verified-pin.log` gives a second compiler on Spark with SHA-256 `34d611ca0415eab1728d3234911d90e74af17ba9ab0c581d559f48274d7ca6d3`. `verified-qemu.log` gives the Linux x86-64 replay under QEMU 8.2.2 on Spark. Only three physical hosts are counted. `inspector.log` includes an independent Zinga capsule check, a damaged capsule and a valid capsule belonging to a different paper. The host logs record the executables built for each run.

The nine discovery checks are in `discovery/`. The empty fifth log records the absence of output for a rejected S9 input. The render log is compressed without changing its contents. The discovery dry run used the core files. A separate publication rehearsal adds this archive, its public evidence and the article files.
