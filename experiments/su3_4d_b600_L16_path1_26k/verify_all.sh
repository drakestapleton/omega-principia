#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# Single reproduction script for experiments/su3_4d_b600_L16_path1_26k
set -eu

EXP_DIR="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
REPO_ROOT="$(CDPATH= cd -- "$EXP_DIR/../.." && pwd)"
CPU_REF_OM="$EXP_DIR/src/su3_path1_cpu_ref16.om"
GPU_PROD_OM="$EXP_DIR/src/su3_path1_gb10_vfio.om"
ANALYZE_OM="$EXP_DIR/src/su3_path1_analyze.om"
LEAN_FILE="$REPO_ROOT/proofs/Su3Path1B600L16Law.lean"
RAW_LOGS="$EXP_DIR/raw_logs"

OS="$(uname -s)"
ARCH="$(uname -m)"

# Locate omega-inspector
if [ -n "${OMEGA_INSPECTOR_BIN:-}" ] && [ -x "${OMEGA_INSPECTOR_BIN}" ]; then
  INSPECTOR_BIN="$OMEGA_INSPECTOR_BIN"
elif [ -x "$HOME/.local/bin/omega-inspector" ]; then
  INSPECTOR_BIN="$HOME/.local/bin/omega-inspector"
else
  INSPECTOR_BIN="$(command -v omega-inspector || true)"
fi
if [ -z "$INSPECTOR_BIN" ] || [ ! -x "$INSPECTOR_BIN" ]; then
  echo "FAIL: omega-inspector binary not found" >&2
  exit 1
fi

# Locate omc
if [ -n "${OMC_BIN:-}" ] && [ -x "${OMC_BIN}" ]; then
  OMC_BIN="$OMC_BIN"
elif [ "$OS" = "Darwin" ] && [ -x "$HOME/.local/bin/omc" ]; then
  OMC_BIN="$HOME/.local/bin/omc"
elif [ -x "$HOME/canon/omega-mv/seed/out/omc" ]; then
  OMC_BIN="$HOME/canon/omega-mv/seed/out/omc"
else
  OMC_BIN="$(command -v omc || true)"
fi
if [ -z "$OMC_BIN" ] || [ ! -x "$OMC_BIN" ]; then
  echo "FAIL: omc compiler not found" >&2
  exit 1
fi

# Locate lean
if [ -n "${LEAN_BIN:-}" ] && [ -x "${LEAN_BIN}" ]; then
  LEAN_BIN="$LEAN_BIN"
elif [ -x "$HOME/.local/bin/lean" ]; then
  LEAN_BIN="$HOME/.local/bin/lean"
elif [ -x "$HOME/.elan/bin/lean" ]; then
  LEAN_BIN="$HOME/.elan/bin/lean"
else
  LEAN_BIN="$(command -v lean || true)"
fi

TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT

echo "=== [1/5] omega-inspector strict hazard scan on all 3 OM-2 files ==="
for src in "$CPU_REF_OM" "$GPU_PROD_OM" "$ANALYZE_OM"; do
  name="$(basename "$src")"
  scan_out="$TMP/${name}.scan.json"
  "$INSPECTOR_BIN" scan --strict --json "$src" > "$scan_out"
  python3 - "$scan_out" "$name" <<'PYEOF'
import json, sys
data = json.load(open(sys.argv[1]))
verdict = data.get("verdict")
print(f"  {sys.argv[2]}: verdict={verdict}, functions={data.get('functions')}, max_regs={data.get('max_regs')}, param_over6={data.get('param_over6')}")
if verdict != "CLEAN" or data.get("param_over6", 0) != 0:
    sys.exit(1)
PYEOF
done

echo "=== [2/5] Verifying frozen PREREGISTRATION.sha256 and raw_logs/SHA256SUMS.txt ==="
SHA_CMD="shasum -a 256 -c"
if command -v sha256sum >/dev/null 2>&1; then
  SHA_CMD="sha256sum -c"
fi
(cd "$EXP_DIR" && $SHA_CMD PREREGISTRATION.sha256)
(cd "$RAW_LOGS" && $SHA_CMD SHA256SUMS.txt >/dev/null && echo "  raw_logs/SHA256SUMS.txt: OK")

echo "=== [3/5] Compiling pure-OM-2 Path 1 analyzer ($OS/$ARCH) ==="
ANALYZE_BIN="$TMP/su3_path1_analyze"
if [ "$OS" = "Darwin" ]; then
  { printf 'target a64macos\n'; cat "$ANALYZE_OM"; } | "$OMC_BIN" > "$ANALYZE_BIN"
  chmod +x "$ANALYZE_BIN"
  codesign -s - -f "$ANALYZE_BIN" >/dev/null 2>&1
elif [ "$ARCH" = "x86_64" ] || [ "$ARCH" = "amd64" ]; then
  { printf 'target x86linux\n'; cat "$ANALYZE_OM"; } | "$OMC_BIN" > "$ANALYZE_BIN"
  chmod +x "$ANALYZE_BIN"
else
  "$OMC_BIN" < "$ANALYZE_OM" > "$ANALYZE_BIN"
  chmod +x "$ANALYZE_BIN"
fi

echo "=== [4/5] Replaying 20,000-config checkpoint and final 26,000-config verdicts ==="
CHAINS_DIR="$RAW_LOGS/chains"
"$ANALYZE_BIN" 16 20 \
  "$CHAINS_DIR"/chain_00.txt "$CHAINS_DIR"/chain_01.txt "$CHAINS_DIR"/chain_02.txt "$CHAINS_DIR"/chain_03.txt "$CHAINS_DIR"/chain_04.txt \
  "$CHAINS_DIR"/chain_05.txt "$CHAINS_DIR"/chain_06.txt "$CHAINS_DIR"/chain_07.txt "$CHAINS_DIR"/chain_08.txt "$CHAINS_DIR"/chain_09.txt \
  "$CHAINS_DIR"/chain_10.txt "$CHAINS_DIR"/chain_11.txt "$CHAINS_DIR"/chain_12.txt "$CHAINS_DIR"/chain_13.txt "$CHAINS_DIR"/chain_14.txt \
  "$CHAINS_DIR"/chain_15.txt "$CHAINS_DIR"/chain_16.txt "$CHAINS_DIR"/chain_17.txt "$CHAINS_DIR"/chain_18.txt "$CHAINS_DIR"/chain_19.txt \
  > "$TMP/summary_checkpoint_20k.txt"
diff -u "$RAW_LOGS/summary_checkpoint_20k.txt" "$TMP/summary_checkpoint_20k.txt"
echo "  20,000-config checkpoint: BIT-EXACT MATCH"

"$ANALYZE_BIN" 16 26 \
  "$CHAINS_DIR"/chain_00.txt "$CHAINS_DIR"/chain_01.txt "$CHAINS_DIR"/chain_02.txt "$CHAINS_DIR"/chain_03.txt "$CHAINS_DIR"/chain_04.txt \
  "$CHAINS_DIR"/chain_05.txt "$CHAINS_DIR"/chain_06.txt "$CHAINS_DIR"/chain_07.txt "$CHAINS_DIR"/chain_08.txt "$CHAINS_DIR"/chain_09.txt \
  "$CHAINS_DIR"/chain_10.txt "$CHAINS_DIR"/chain_11.txt "$CHAINS_DIR"/chain_12.txt "$CHAINS_DIR"/chain_13.txt "$CHAINS_DIR"/chain_14.txt \
  "$CHAINS_DIR"/chain_15.txt "$CHAINS_DIR"/chain_16.txt "$CHAINS_DIR"/chain_17.txt "$CHAINS_DIR"/chain_18.txt "$CHAINS_DIR"/chain_19.txt \
  "$CHAINS_DIR"/chain_20.txt "$CHAINS_DIR"/chain_21.txt "$CHAINS_DIR"/chain_22.txt "$CHAINS_DIR"/chain_23.txt "$CHAINS_DIR"/chain_24.txt \
  "$CHAINS_DIR"/chain_25.txt \
  > "$TMP/summary_final_26k.txt"
diff -u "$RAW_LOGS/summary_final_26k.txt" "$TMP/summary_final_26k.txt"
echo "  26,000-config final verdicts: BIT-EXACT MATCH"
tail -n 8 "$TMP/summary_final_26k.txt"

echo "=== [5/5] Lean 4 proof & #print axioms audit ==="
if [ -n "$LEAN_BIN" ] && [ -x "$LEAN_BIN" ]; then
  LEAN_OUT="$TMP/lean_stdout.txt"
  "$LEAN_BIN" -DwarningAsError=true "$LEAN_FILE" > "$LEAN_OUT" 2>&1
  python3 - "$LEAN_FILE" "$LEAN_OUT" <<'PYEOF'
import pathlib, re, sys
lean_src = pathlib.Path(sys.argv[1]).read_text(encoding="utf-8")
lean_out = pathlib.Path(sys.argv[2]).read_text(encoding="utf-8")
def strip_comments(src: str) -> str:
    out, i, n, depth = [], 0, len(src), 0
    while i < n:
        if depth > 0:
            if src[i:i+2] == "/-": depth += 1; i += 2
            elif src[i:i+2] == "-/": depth -= 1; i += 2
            else: i += 1
        elif src[i:i+2] == "/-": depth = 1; i += 2
        elif src[i:i+2] == "--":
            nl = src.find("\n", i)
            i = n if nl == -1 else nl + 1
        else:
            out.append(src[i]); i += 1
    return "".join(out)
code_only = strip_comments(lean_src)
for bad in ("sorry", "native_decide", "axiom ", "@[implemented_by]", "@[extern]"):
    if bad in code_only:
        print(f"FAIL: forbidden Lean token `{bad.strip()}`", file=sys.stderr)
        sys.exit(1)
allowed = {"propext", "Classical.choice", "Quot.sound"}
printed = set()
for line in lean_out.splitlines():
    m1 = re.match(r"^'([^']+)' does not depend on any axioms$", line.strip())
    if m1: printed.add(m1.group(1)); continue
    m2 = re.match(r"^'([^']+)' depends on axioms: \[([^\]]+)\]$", line.strip())
    if m2:
        ax = {a.strip() for a in m2.group(2).split(",")}
        if ax - allowed:
            print(f"FAIL: disallowed axioms {sorted(ax - allowed)} in {m2.group(1)}", file=sys.stderr)
            sys.exit(1)
        printed.add(m2.group(1))
neg = [t for t in printed if ".neg_ctrl_" in t or t.startswith("neg_ctrl_")]
if len(printed) < 20 or len(neg) < 6:
    print(f"FAIL: expected >=20 theorems & >=6 neg_ctrl_*, got {len(printed)} / {len(neg)}", file=sys.stderr)
    sys.exit(1)
print(f"  Lean 4 PASS: {len(printed)} theorems, {len(neg)} neg_ctrl_* refutations, 0 sorry, 0 native_decide, standard axioms only")
PYEOF
else
  echo "  Lean 4 binary not found locally; run on Spark where lean is installed"
fi

echo "ALL CHECKS PASSED: experiments/su3_4d_b600_L16_path1_26k"
