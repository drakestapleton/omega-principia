# Reproducing *Nine Certified Lower Bounds for Binary Constant-Weight Codes $A(n, 4, w)$ ($25 \le n \le 28$, $5{,}808{,}102$ Codewords)* (`andw_nine_cwc_world_records`)

This Zenodo archive is **100% self-contained**: every verification step below runs completely offline from the flat downloaded Zenodo deposit directory (with zero external packages, zero C/C++/CUDA compilers, and zero Mathlib).

> **Licensing:** Manuscript text and PDF (`andw_nine_cwc_world_records.pdf`, `andw_nine_cwc_world_records.tex`, `andw_nine_cwc_world_records.omp`) are licensed under **CC-BY-4.0**. All attached pure seeded `OM-2` (`.om`) and standalone Lean 4.36.0 (`.lean`) source files carry `SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception`.

---

## 1. Verify Checksum Integrity (100% Flat Archive Coverage)

```sh
shasum -a 256 -c SHA256SUMS.txt
```

(On Linux, `sha256sum -c SHA256SUMS.txt` is equivalent.)

---

## 2. Independent Zero-Dependency Python 3 Replay (`5,808,102` Codewords & `69,432,623` Unique $(w-1)$-Shadows)

Unpack all `28` frozen `.pk` component partitions, `manifest.json`, and `verify_independent.py`, then verify all `31` components, all `9` product-partition bounds, and `4/4` adversarial negative controls:

```sh
tar -xzf andw_components_and_replay.tar.gz
python3 verify_independent.py
```

To additionally materialize and $(w-1)$-shadow-verify every single one of the `5,808,102` explicit `n`-bit codewords (`69,432,623` unique shadows, `0` collisions) across all `9` codes:

```sh
python3 verify_independent.py --all-explicit
```

---

## 3. Standalone Pure Seeded `OM-2` Verifier, `672`-Byte `OMSC01` Capsule & Fail-Closed Publisher

Using the pinned pure-Omega compiler `omc` (zero C, zero `gcc`, zero libc):

- **Linux AArch64 (DGX Spark / Raspberry Pi 5):**

```sh
omc < omsci_andw_nine_cwc_world_records.om > /tmp/repro_andw_verifier
chmod +x /tmp/repro_andw_verifier
/tmp/repro_andw_verifier < /dev/null
printf 'CAPS' | /tmp/repro_andw_verifier > /tmp/repro_andw.omp
cmp -s andw_nine_cwc_world_records.omp /tmp/repro_andw.omp && echo "CAPSULE_BIT_EXACT: PASS"
```

- **Apple Silicon macOS (`Darwin/arm64`):**

```sh
{ printf 'target a64macos\n'; cat omsci_andw_nine_cwc_world_records.om; } | omc > /tmp/repro_andw_verifier
chmod +x /tmp/repro_andw_verifier
codesign -s - -f /tmp/repro_andw_verifier
/tmp/repro_andw_verifier < /dev/null
printf 'CAPS' | /tmp/repro_andw_verifier > /tmp/repro_andw.omp
cmp -s andw_nine_cwc_world_records.omp /tmp/repro_andw.omp && echo "CAPSULE_BIT_EXACT: PASS"
```

Verify the sealed `672`-byte capsule via the canonical standalone verifier `omsci_core.om` and verify fail-closed LaTeX emission via `omsci_andw_nine_cwc_world_records_publish.om`:

```sh
# Replace `omc < ...` with `{ printf 'target a64macos\n'; cat ...; } | omc` + `codesign -s - -f` on macOS
omc < omsci_core.om > /tmp/repro_omsci_core
chmod +x /tmp/repro_omsci_core
{ printf 'VERI'; cat andw_nine_cwc_world_records.omp; } | /tmp/repro_omsci_core

omc < omsci_andw_nine_cwc_world_records_publish.om > /tmp/repro_andw_pub
chmod +x /tmp/repro_andw_pub
{ printf 'TEX1'; cat andw_nine_cwc_world_records.omp; } | /tmp/repro_andw_pub > /tmp/repro_andw.tex
cmp -s andw_nine_cwc_world_records.tex /tmp/repro_andw.tex && echo "TEX_BIT_EXACT: PASS"
```

Expected capsule identifiers:
- `SHA-256(andw_nine_cwc_world_records.omp) = 24db2eb47ee16ae80b6cd4c0de066a383f847573b2cbce4d5adc9cd25e70220f`
- `omh08_x0 = 0xef3dfe97a406b645`, `root_digest = 0x10fb7030f7aced56`
- `fnv64 = 0xdfbfcfd61a738b0b`, `total_codewords = 5808102`, `comp_edges = 1055508`, `total_edges = 1185676`

Note: `omsci_andw_nine_cwc_world_records.om` live-verifies all `31` component partitions, all `9` product-partition records, `4/4` runtime negative controls, and `6/6` capsule guards; Lean 4.36.0 metrics are reported honestly as `lean4_pinned_receipt_metadata` and verified independently by the Lean 4.36.0 kernel in Section 4 below.

---

## 4. Official Standalone Lean `4.36.0` Codeword-Level Kernel Verification (Zero Mathlib)

Unpack the `32` `AndwRecords/*.lean` modules beside `AndwWorldRecords.lean`, verify comment-stripped hygiene (`0` `sorry`, `0` `native_decide`, `0` custom `axiom`, `148` public `theorem`s, `0` `private`, `0` `lemma`, exact `976,971` bytes), and rebuild all `33` modules from scratch in topological order:

```sh
tar -xzf AndwRecords_32_modules.tar.gz

python3 - <<'PY'
import glob, re
files = sorted(["AndwWorldRecords.lean"] + glob.glob("AndwRecords/*.lean"))
assert len(files) == 33, len(files)
tot_bytes = sum(len(open(f, "rb").read()) for f in files)
assert tot_bytes == 976971, tot_bytes
for f in files:
    raw = open(f).read()
    # Strip block comments /- ... -/ BEFORE single-line comments -- ...
    stripped = re.sub(r'/-.*?-/', '', raw, flags=re.S)
    stripped = re.sub(r'--[^\n]*', '', stripped)
    for tok in (r'\bsorry\b', r'\badmit\b', r'\bnative_decide\b', r'^\s*axiom\b'):
        assert not re.search(tok, stripped, flags=re.M), f"Forbidden token {tok} in {f}"
print(f"LEAN_HYGIENE_PASS: files={len(files)} bytes={tot_bytes}")
PY

pub=$( (grep -hE '^(theorem|lemma) ' AndwWorldRecords.lean AndwRecords/*.lean || true) | wc -l | tr -d ' ' )
priv=$( (grep -hE '^private (theorem|lemma) ' AndwWorldRecords.lean AndwRecords/*.lean || true) | wc -l | tr -d ' ' )
lem=$( (grep -hE '^lemma ' AndwWorldRecords.lean AndwRecords/*.lean || true) | wc -l | tr -d ' ' )
echo "LEAN_COUNTS: pub=$pub priv=$priv lemma=$lem"
test "$pub" = "148" && test "$priv" = "0" && test "$lem" = "0"

rm -f AndwWorldRecords.olean AndwRecords/*.olean
LEAN_PATH=. lean -o AndwRecords/ProductPartitionCore.olean AndwRecords/ProductPartitionCore.lean
for f in AndwRecords/Comp_*.lean; do
  LEAN_PATH=. lean -o "${f%.lean}.olean" "$f"
done
LEAN_PATH=. lean -o AndwWorldRecords.olean AndwWorldRecords.lean
```

Expected Lean 4.36.0 output: zero warnings, zero errors, and `#print axioms` strictly within `[propext, Classical.choice, Quot.sound]` across all `9` `world_record_A_*` theorems and all `4` `neg_ctrl_*` broken-model negative controls.

---

## 5. Pure-`OM-2` Discovery Engines (`om_phi_sa`)

All `7` standalone pure seeded `OM-2` Exact-Penalty Per-Color Barrier Simulated Annealing discovery solvers are attached directly in this deposit (`omsci_andw_phi_sa_OUR_K7.om`, `omsci_andw_phi_sa_OUR_K4.om`, `omsci_andw_phi_sa_OUR_K5.om`, `omsci_andw_phi_sa_OUR_S4.om`, `omsci_andw_phi_sa_OUR_S3.om`, `omsci_andw_phi_sa_OUR_M1.om`, `omsci_andw_phi_sa_OUR_K1.om`). Each compiles cleanly with `omc` across `a64macos`, `aarch64`, and `x86linux` (zero C, zero `gcc`, zero CUDA) and reproduces its corresponding `OUR_*` component partition.

---

## 6. Upstream Source Mirror

Canonical repository mirrors (not required for offline reproduction):
- Interplane: `https://interplane.io/drakestapleton/omega-principia`
- GitHub: `https://github.com/drakestapleton/omega-principia`
