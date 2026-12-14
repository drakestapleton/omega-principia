# Replay the Lean proofs used by OM4D02

This is a supplementary check of the dependency closures of named Lean theorems from [paper 599](https://zenodo.org/records/25169460). The [native Zinga proof](../zinga/) is separate. It starts with an empty environment. These imported closures retain Lean's standard axioms. Zinga [refused](logs/zinga-lean-refusal.log) the imported OM4D02 proof with code 73 under its zero-axiom policy.

## All original roots with Lean 4.33.1

I built the **unchanged** [OM4D02](../../../proofs/Om4d02Obstructions.lean) and [OM4D01](../../../proofs/Om4d01Mind4dLaw.lean) sources with Lean 4.33.1. I exported the complete named lists using lean4export `15f6055e299ad5b89345e533cc2192f4cc00f659` built under 4.33.1 and ingested both with omega-evidentia `7a69d1e8`. The 61ed15d6 kernel accepts both complete exports on Linux AArch64 and Apple Silicon. This run includes the original CRC vector. It uses no replacement theorem. The [input manifest](4.33.1/inputs.sha256) pins both sources, the requested names, receipts and compressed bytes.

| Source | Original roots | Declarations | Spark | Mac |
| --- | ---: | ---: | --- | --- |
| [OM4D02](4.33.1/logs/Om4d02Obstructions.lean.log) | 23 | 1739 | [replay](4.33.1/logs/Om4d02Obstructions.log) | [replay](4.33.1/logs/Om4d02Obstructions.mac.log) |
| [OM4D01](4.33.1/logs/Om4d01Mind4dLaw.lean.log) | 86 | 2358 | [replay](4.33.1/logs/Om4d01Mind4dLaw.log) | [replay](4.33.1/logs/Om4d01Mind4dLaw.mac.log) |

Use an absolute `KERNEL` path to omega-evidentia `61ed15d6327b2b7d549f6ea6c8b55175175ea467`. Run this from omega-principia.

```sh
make -f replication/om4d02_obstructions/lean-export/4.33.1/Makefile replay
```

The final verdict is `OM4D02_ORIGINAL_IMPORTS_PASS`. Each acceptance must be followed by a rejection with code 73 when the same file is checked with `--no-axioms`. Both have axiom mask `0x7`. For bytewise reconstruction, run the `rebuild` target with the `EXPORT` and `INGEST` paths and Lean 4.33.1 on PATH. Both rebuilt files matched.

The evaluation across versions is informative. The older 7a69d1e8 kernel accepts the 4.33.1 OM4D02 proof and reaches its capacity limit on the [original CRC vector](4.33.1/logs/CrcVector.log) and combined OM4D01 proof. Conversely, the 61ed15d6 kernel accepts these 4.33.1 artifacts, but reports a different dependency digest for primitive 5 (`Nat.div`) on the [4.36.0 CRC vector](logs/CrcVector.log). Each export has its own root. Source identity does not imply identical dependency closures across Lean versions.

## Lean 4.36.0 replay and capacity checks

Use the root of omega-principia. For replay only, set `KERNEL` to the absolute path of `evidentia_kernel_v2` from omega-evidentia `7a69d1e8a1a80deb6d86009e2df32048809ce78e`. The recorded kernel SHA-256 is `2a196347627b25b40bdb601dea01bf1e776d23d677cd8bb3ec8abc5785a09c63` on Linux AArch64.

```sh
make -f replication/om4d02_obstructions/lean-export/Makefile replay
```

This decompresses each successful slab in a fresh temporary directory, checks its SHA-256 against the ingest log, then replays it without Lean on PATH and compares the root in the kernel pass line with the ingest root. Revision `7a69d1e8` accepts trailing arguments without implementing `--require-root` or `--no-axioms`. The explicit comparison is required. Use this profile only for the stated imported closures. To regenerate the slabs, also put Lean 4.36.0 on PATH and set `INGEST` to `evidentia_l4e_ingest` from that same revision and `EXPORT` to `lean4export` from `15f6055e299ad5b89345e533cc2192f4cc00f659` built under that Lean release. Run the same command with the `rebuild` target and then `replay`. Rebuild uses the exact [root lists](roots/), writes each module to a temporary Lean search path, and compares the results byte for byte. The recorded ingest and export SHA-256 values are `9e58ad6af8e537c7f14d868b053ce4c66d74528d5921daf1f741e5301b556735` and `6bdfddc07cfb38f3b475cf829406b3e3101dea9c31bbccb12c874676fc6978f2`.

## Scope and failures

| Source and roots | Theorems requested | Declarations in closure | Axiom mask | Replay |
| --- | ---: | ---: | --- | --- |
| [OM4D02](../../../proofs/Om4d02Obstructions.lean) | 23 | 2046 | 0x7 | [pass](logs/Om4d02Obstructions.log) |
| [OM4D01](../../../proofs/Om4d01Mind4dLaw.lean) causality | 37 | 1680 | 0x5 | [pass](logs/LegacyCausality.log) |
| OM4D01 phase | 35 | 483 | 0x1 | [pass](logs/LegacyPhase.log) |
| OM4D01 binary layout | 5 | 1588 | 0x7 | [pass](logs/LegacySlab.log) |
| OM4D01 checksum lemmas | 8 | 2064 | 0x5 | [pass](logs/CrcLemmas-old.log) |
| [PrefixCRC](PrefixCRC.lean) replacement proof | 1 | 731 | 0x5 | [pass](logs/PrefixCRC.log) |

The closures overlap. A reused declaration counts in each closure. The masks refer to `propext` (1), `Classical.choice` (2) and `Quot.sound` (4). See the Lean axiom logs for [OM4D02](logs/Om4d02Obstructions-lean.log), [OM4D01](logs/Om4d01Mind4dLaw-lean.log) and [PrefixCRC](logs/PrefixCRC-lean.log).

All 86 original OM4D01 roots pass Lean. Replay of the [combined export](logs/Om4d01Mind4dLaw.log) reached a kernel capacity limit (80). The same happened for the [checksum group](logs/LegacyChecksum.log) and the [original single CRC vector](logs/CrcVector-old.log). On the separate 61ed15d6327b kernel the [checksum lemmas](logs/CrcLemmas.log) and [original vector](logs/CrcVector.log) returned 75. This record preserves those outcomes. It makes no claim of identical behavior across kernel versions.

The first five rows cover all 23 OM4D02 proofs and 85 original OM4D01 proofs. The remaining equality for the bytes of `123456789` and the value `0xe3069283` is checked with the same definitions in a new namespace. [PrefixCRC](PrefixCRC.lean) checks one byte per lemma and chains the nine states. This replaces the long reduction in the proof of that equality. For the original one-step proof, see the successful [4.33.1 replay](4.33.1/logs/Om4d01Mind4dLaw.log) above.

The intermediate states came from [a small Omega unit](prefix_crc.om). Assemble it with the published definitions and reader.

```sh
d=replication/om4d02_obstructions/lean-export
mkdir -p build
cat src/omsci_om4d02_defs.om src/omsci_om4d02_reader.om "$d/prefix_crc.om" >build/prefix.om
```

The assembled SHA-256 is `e384c6310fbf596a310d014833e8fccd498ae2325a42f7fc1522830ef65a9589`. Feed nine ASCII bytes without a newline. See the [Apple Silicon](logs/crc-mac.log) and [Linux AArch64](logs/crc-spark.log) runs. A changed last digit returns 76. Eight or ten bytes return 64. Lean [rejects the altered conclusion](logs/crc-invalid.log). The diagnostic for this failed proof is separate from the accepted proof and its axiom audit.

```yaml
audit_metadata:
  subject: replication/om4d02_obstructions/lean-export/PrefixCRC.lean
  lean_version: 4.36.0
  sorry_count: 0
  native_decide_count: 0
  axioms: [propext, Quot.sound]
  negative_control: rejected
  broken_model_controls:
    - { name: incorrect_final_crc, refuted: true }
```
