# Matching five Zenodo releases to the Principia replay

On 14 December 2026 I compared the 609 library cards at `44c4edf48a9d7f8716c8f64263b04bc931931717` with the public records they cite. Five Yang–Mills cards needed a second identifier. Each Zenodo file matches the original capsule in Git. A later change to the evidence readers produced new replay bytes in this repository. The five PDFs, five TeX files and ten Lean files still match byte for byte. These checks establish provenance. They do not resolve any open continuum claim.

| Paper | Version DOI | Zenodo v1.0.0 x0 | Repository replay x0 |
|---|---|---|---|
| 525 | [10.5281/zenodo.24963868](https://zenodo.org/records/24963868) | `0x9db281894fdcc068` | `0x1de792cc2d6fb3d4` |
| 526 | [10.5281/zenodo.24964423](https://zenodo.org/records/24964423) | `0x17061d7ed4a7bea2` | `0xadaf7f7dd837abdb` |
| 533 | [10.5281/zenodo.24964840](https://zenodo.org/records/24964840) | `0xe41efbe8d9aa775e` | `0xc95c00000a7c00b5` |
| 565 | [10.5281/zenodo.24968327](https://zenodo.org/records/24968327) | `0x6b8adf7e21be4a4a` | `0x308750d425cf33cb` |
| 566 | [10.5281/zenodo.24968912](https://zenodo.org/records/24968912) | `0x44c7ce4cae00786d` | `0x9deecc0b1eb99c10` |

Use the DOI and filename to find the release. Check its SHA-256 before comparing its x0 and root. The optional `zenodo_omh08_x0` in [library.json](../../docs/library.json) identifies the archived capsule on these five cards. The existing `omh08_x0` still identifies the local replay. No DOI, paper number, capsule or proof was replaced.

## Evidence

* [File inventory](archives/files.tsv) lists the 51 Zenodo files by record, name, bytes and MD5. The five downloaded SHA-256 manifests in [archives](archives/) cover 46 other files. The corresponding logs show each check. [Source comparison](archives/five-compare.log) lists the 39 files that have direct repository counterparts. The changed files are the five witnesses, five publisher programs and five capsules.
* [Git history](lineage.log) records the version, replay x0, two x0 and root pairs, Zinga check, cross-check refusal, commits and capsule SHA-256 values in release then replay order. The three earlier readers changed at `ee58a211` and the other two at `f2a5931f`.
* [Apple Silicon](versions-mac.log) and [Linux AArch64](versions-spark.log) independently built the ten witnesses. Each `CAPS` command reproduced the corresponding 672 bytes, `VERI` accepted them, and changing the first byte gave exit 61. Zinga `b826fc7b` accepted each actual x0 and rejected each swapped x0 with exit 76.
* [Inspector](inspector.log), the [Mac generator test](capsule-tests.log) and [Linux generator test](registry.log) cover the 1,573,639-byte catalog generator. Both platforms accepted all 609 capsules and refused all 33 corruptions without output. The [MCP checks](mcp.json) include the ten witness builds, short-input controls, the supply audit and a reduced catalog diagnostic. The complete source exceeds the 524,288-byte MCP input limit. I compiled the complete generator directly with the same pinned compiler on Spark. The [Mac](full-mac.log.gz) and [Spark](full-spark.log.gz) full gates exercised this generator and the article batch. The final policy reference checks below ran separately.
* [Card checks](card-local.log) cover both x0 values, exact record selection and the dashboard in Chrome. Paper 525's DOI also appears in two other abstracts. The metadata on the selected card disambiguates it. [HTTP checks](local-links.log) cover the five project pages, version pages, Lean files and capsules. The [first request set](local-links-attempt1.log) encountered a transient HTTP 500 for the Paper 525 Lean file. I compared the successful download with the checked copy.

## Reproduce a release

From the repository root on Linux with the pinned seeded compiler, run the following in a clean checkout. The example uses the exact archived reader and compares its output with the Zenodo file.

```sh
set -eu
d=$(mktemp -d)
n=24963868
p=su3_temporal_plaq_cube_knabe_opnorm
curl -fLsS --retry 3 "https://zenodo.org/records/24963868/files/omsci_su3_temporal_plaq_cube_knabe_opnorm.om?download=1" -o "$d/omsci_$p.om"
curl -fLsS --retry 3 "https://zenodo.org/records/24963868/files/su3_temporal_plaq_cube_knabe_opnorm.omp?download=1" -o "$d/$p.omp"
grep -F -e "  omsci_$p.om" -e "  $p.omp" "replication/release_identities_605/archives/$n.sha256" > "$d/sums"
(cd "$d" && sha256sum -c sums)
"${OMC:-omc}" < "$d/omsci_$p.om" > "$d/reader"
chmod +x "$d/reader"
printf CAPS | "$d/reader" > "$d/rebuilt"
cmp "$d/$p.omp" "$d/rebuilt"
{ printf VERI; cat "$d/rebuilt"; } | "$d/reader"
sh sync_library.sh --test-capsules
sh gate_cortex_supply_math.sh
```

## Stable Mind4D references

[Section 8](../../docs/DIRECTION.md#8-new-releases) holds additions after Paper 601. The 60 graph references point to the original lines again. The direction gate now rejects a displaced policy section. It also reads back the intended one-bit change at byte offset 664. On the host's POSIX shell the previous hexadecimal escape wrote a backslash. The gate now uses a portable octal escape and checks `0xb1` to `0xb0` before accepting the rejection.

The [pinned compiler](direction-omc-pin.log) and [repository compiler](direction-omc-spark-pin.log) passed all 14 supply capsules, four groups of negative controls and the eight-pillar monitor fixture. The [Mac replay](direction-mac.log) rejected a missing dependency. I factored out T1 to fit the pinned compiler's register budget. [SupplyStep.lean](SupplyStep.lean) models the old and new assignments for arbitrary word operations. The proof covers the register update, separate from testing the executable and the SHA-256 implementation. [Changing the order](Rejected.lean.in) loses an old register value and [fails](rejection.log).

The Lean 4 check of `SupplyStep.sameState` recorded `sorry_count: 0`, `native_decide_count: 0` and `axioms: []`. The reversed update order gave one rejected control.

The [Lean 4.33.1 export](SupplyStep.omev2.gz) contains the one theorem and its dependencies. [Spark](step.log) and [Mac](step-mac.log) replayed all 18 declarations with Evidentia `61ed15d6` and zero axioms. Both rejected a wrong root with exit 74. From the root of the checkout use the trusted kernel and compare the printed root as well.

```sh
d=$(mktemp -d)
gzip -dc replication/release_identities_605/SupplyStep.omev2.gz > "$d/step"
root=89546e4f10de5ea5bd8597ceb1ce014b00b87a1b46aa9ef04ddba3da14336b30
evidentia_kernel_v2 --verify-v2 "$d/step" --require-root "$root" --no-axioms
```
