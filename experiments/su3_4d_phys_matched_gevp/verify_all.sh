#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# Single reproduction script for experiments/su3_4d_phys_matched_gevp
set -eu

EXP_DIR="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
GEN_OM="$EXP_DIR/src/su3_gb10_vfio_phys.om"
TRAIN_OM="$EXP_DIR/src/su3_phys_gevp_train.om"
EVAL_OM="$EXP_DIR/src/su3_phys_gevp_eval.om"
LEAN_FILE="$EXP_DIR/proofs/Su3PhysMatchedGevpLaw.lean"
ORACLE_PY="$EXP_DIR/verify_su3_phys_gevp.py"
RAW_LOGS="$EXP_DIR/raw_logs"

OS="$(uname -s)"
ARCH="$(uname -m)"

# Locate omega-inspector
if [ -n "${OMEGA_INSPECTOR_BIN:-}" ] && [ -x "${OMEGA_INSPECTOR_BIN}" ]; then
  INSPECTOR_BIN="$OMEGA_INSPECTOR_BIN"
elif [ -x "$HOME/.local/bin/omega-inspector" ]; then
  INSPECTOR_BIN="$HOME/.local/bin/omega-inspector"
elif [ -x "$HOME/workspace/omega-inspector/out/omega-inspector" ]; then
  INSPECTOR_BIN="$HOME/workspace/omega-inspector/out/omega-inspector"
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
if [ -z "$LEAN_BIN" ] || [ ! -x "$LEAN_BIN" ]; then
  echo "FAIL: lean compiler not found" >&2
  exit 1
fi

TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT

echo "=== [1/6] omega-inspector strict hazard scan on all 3 OM-2 files ==="
for src in "$GEN_OM" "$TRAIN_OM" "$EVAL_OM"; do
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

echo "=== [2/6] Compiling pure-OM-2 GEVP trainer & 4-arm evaluator ($OS/$ARCH) ==="
compile_om() {
  src="$1"
  out="$2"
  if [ "$OS" = "Darwin" ]; then
    { printf 'target a64macos\n'; cat "$src"; } | "$OMC_BIN" > "$out"
    chmod +x "$out"
    codesign -s - -f "$out" >/dev/null 2>&1
  elif [ "$ARCH" = "x86_64" ] || [ "$ARCH" = "amd64" ]; then
    { printf 'target x86linux\n'; cat "$src"; } | "$OMC_BIN" > "$out"
    chmod +x "$out"
  else
    "$OMC_BIN" < "$src" > "$out"
    chmod +x "$out"
  fi
}

TRAIN_BIN="$TMP/su3_phys_gevp_train"
EVAL_BIN="$TMP/su3_phys_gevp_eval"
compile_om "$TRAIN_OM" "$TRAIN_BIN"
compile_om "$EVAL_OM" "$EVAL_BIN"

echo "=== [3/6] Verifying SHA256SUMS.txt and freeze_sha256.txt ==="
SHA_CMD="shasum -a 256 -c"
if command -v sha256sum >/dev/null 2>&1; then
  SHA_CMD="sha256sum -c"
fi
(cd "$RAW_LOGS" && $SHA_CMD SHA256SUMS.txt >/dev/null && $SHA_CMD freeze_sha256.txt)

echo "=== [4/6] Replaying Haar control + physically-matched 2-grid discovery & 4-arm transfer ==="
HAAR_DIR="$RAW_LOGS/haar_b0_L12"
G1_DIR="$RAW_LOGS/grid1_b585_L12"
G2_DIR="$RAW_LOGS/grid2_b60754_L18"

"$TRAIN_BIN" 12 2 16 "$HAAR_DIR"/chain_0[0-9].txt "$HAAR_DIR"/chain_1[0-5].txt > "$TMP/haar_train.txt"
diff -u "$RAW_LOGS/haar_b0_L12_train.txt" "$TMP/haar_train.txt"
grep -E 'CN0_EIGS|GEVP_PRIMARY|GEVP_VERDICT' "$TMP/haar_train.txt"

"$TRAIN_BIN" 12 2 10 "$G1_DIR"/chain_0[0-9].txt > "$TMP/g1_train.txt"
diff -u "$RAW_LOGS/grid1_b585_L12_train.txt" "$TMP/g1_train.txt"
"$TRAIN_BIN" 18 3 10 "$G2_DIR"/chain_0[0-9].txt > "$TMP/g2_train.txt"
diff -u "$RAW_LOGS/grid2_b60754_L18_train.txt" "$TMP/g2_train.txt"

MENU1="$(sed -n 's/^BEST_MENU_PROBE=P0\([0-7]\).*/\1/p' "$TMP/g1_train.txt" | head -n 1)"
MENU2="$(sed -n 's/^BEST_MENU_PROBE=P0\([0-7]\).*/\1/p' "$TMP/g2_train.txt" | head -n 1)"

"$EVAL_BIN" 12 2 0 "$MENU1" "$TMP/g1_train.txt" "$TMP/g2_train.txt" 10 "$G1_DIR"/chain_1[0-9].txt > "$TMP/g1_eval.txt"
diff -u "$RAW_LOGS/grid1_b585_L12_eval.txt" "$TMP/g1_eval.txt"
echo "--- Grid 1 (beta=5.85, L=12) holdout summary ---"
tail -n 12 "$TMP/g1_eval.txt"

"$EVAL_BIN" 18 3 0 "$MENU2" "$TMP/g2_train.txt" "$TMP/g1_train.txt" 10 "$G2_DIR"/chain_1[0-9].txt > "$TMP/g2_eval.txt"
diff -u "$RAW_LOGS/grid2_b60754_L18_eval.txt" "$TMP/g2_eval.txt"
echo "--- Grid 2 (beta=6.0754, L=18) holdout summary ---"
tail -n 12 "$TMP/g2_eval.txt"

echo "=== [5/6] Lean 4 proof & #print axioms audit ==="
LEAN_OUT="$TMP/lean_stdout.txt"
"$LEAN_BIN" -DwarningAsError=true "$LEAN_FILE" > "$LEAN_OUT" 2>&1
python3 - "$LEAN_FILE" "$LEAN_OUT" <<'PYEOF'
import pathlib, re, sys

lean_src = pathlib.Path(sys.argv[1]).read_text(encoding="utf-8")
lean_out = pathlib.Path(sys.argv[2]).read_text(encoding="utf-8")

def strip_lean_comments(src: str) -> str:
    out, i, n, depth, in_str = [], 0, len(src), 0, False
    while i < n:
        if depth > 0:
            if src[i:i+2] == "/-": depth += 1; i += 2
            elif src[i:i+2] == "-/": depth -= 1; i += 2
            else: i += 1
        elif in_str:
            if src[i] == "\\": i += 2
            elif src[i] == '"': in_str = False; i += 1
            else: i += 1
        else:
            if src[i:i+2] == "/-": depth = 1; i += 2
            elif src[i:i+2] == "--":
                nl = src.find("\n", i)
                i = n if nl == -1 else nl + 1
            elif src[i] == '"': in_str = True; out.append('"'); i += 1
            else: out.append(src[i]); i += 1
    return "".join(out)

code_only = strip_lean_comments(lean_src)
for bad in ("sorry", "native_decide", "axiom ", "@[implemented_by]", "@[extern]"):
    if bad in code_only:
        print(f"FAIL: forbidden Lean token `{bad.strip()}` found", file=sys.stderr)
        sys.exit(1)

cur_ns, declared = [], []
for raw_line in code_only.splitlines():
    line = raw_line.strip()
    m_ns = re.match(r'^namespace\s+([A-Za-z0-9_.]+)', line)
    if m_ns: cur_ns.extend(m_ns.group(1).split('.')); continue
    m_end = re.match(r'^end\s+([A-Za-z0-9_.]+)', line)
    if m_end:
        parts = m_end.group(1).split('.')
        if cur_ns[-len(parts):] == parts: del cur_ns[-len(parts):]
        continue
    m_thm = re.match(r'^(?:private\s+)?theorem\s+([A-Za-z0-9_.\']+)', line)
    if m_thm:
        name = m_thm.group(1)
        declared.append(".".join(cur_ns + [name]) if cur_ns else name)

allowed = {"propext", "Classical.choice", "Quot.sound"}
printed = set()
for line in lean_out.splitlines():
    m1 = re.match(r"^'([^']+)' does not depend on any axioms$", line.strip())
    if m1: printed.add(m1.group(1)); continue
    m2 = re.match(r"^'([^']+)' depends on axioms: \[([^\]]+)\]$", line.strip())
    if m2:
        ax = {a.strip() for a in m2.group(2).split(",")}
        disallowed = ax - allowed
        if disallowed:
            print(f"FAIL: disallowed axioms {sorted(disallowed)} in {m2.group(1)}", file=sys.stderr)
            sys.exit(1)
        printed.add(m2.group(1))

missing = [t for t in declared if t not in printed]
if missing:
    print(f"FAIL: missing #print axioms for {missing}", file=sys.stderr)
    sys.exit(1)
neg = [t for t in declared if ".neg_ctrl_" in t or t.startswith("neg_ctrl_")]
if len(neg) < 6:
    print(f"FAIL: expected >= 6 neg_ctrl_* theorems, got {len(neg)}", file=sys.stderr)
    sys.exit(1)
print(f"  Lean 4 PASS: {len(declared)} theorems, {len(neg)} neg_ctrl_* refutations, 0 sorry, 0 native_decide, standard axioms only")
PYEOF

echo "=== [6/6] Running independent Python 8x8 GEVP, transfer, continuum & witness oracle ==="
python3 "$ORACLE_PY" --train-bin "$TRAIN_BIN" --eval-bin "$EVAL_BIN" --check-witness

echo "ALL CHECKS PASSED: experiments/su3_4d_phys_matched_gevp"
