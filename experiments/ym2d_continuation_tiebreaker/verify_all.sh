#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# Single end-to-end reproduction and verification script for
# experiments/ym2d_continuation_tiebreaker.
set -eu

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
OS="$(uname -s)"

SEARCH_OM="$SCRIPT_DIR/src/omega_probe_search.om"
CONTROLS_OM="$SCRIPT_DIR/src/omega_benchmark_and_controls.om"
LEAN_FILE="$SCRIPT_DIR/proofs/Ym2dContinuationLaw.lean"
PY_ORACLE="$SCRIPT_DIR/verify_continuum_exact.py"

if [ -n "${OMEGA_INSPECTOR:-}" ]; then
  INSPECTOR="$OMEGA_INSPECTOR"
elif [ -x "$HOME/.local/bin/omega-inspector" ]; then
  INSPECTOR="$HOME/.local/bin/omega-inspector"
else
  INSPECTOR="$(command -v omega-inspector || true)"
fi
if [ -z "$INSPECTOR" ] || [ ! -x "$INSPECTOR" ]; then
  echo "FAIL: omega-inspector not found or not executable" >&2
  exit 1
fi

if [ -n "${OMC:-}" ]; then
  OMC_BIN="$OMC"
elif [ "$OS" = "Darwin" ] && [ -x "$HOME/.local/bin/omc" ]; then
  OMC_BIN="$HOME/.local/bin/omc"
elif [ -x "$HOME/canon/omega-mv/seed/out/omc" ]; then
  OMC_BIN="$HOME/canon/omega-mv/seed/out/omc"
else
  OMC_BIN="$(command -v omc || true)"
fi
if [ -z "$OMC_BIN" ] || [ ! -x "$OMC_BIN" ]; then
  echo "FAIL: omc compiler not found or not executable" >&2
  exit 1
fi

if [ -n "${LEAN:-}" ]; then
  LEAN_BIN="$LEAN"
elif [ -x "$HOME/.local/bin/lean" ]; then
  LEAN_BIN="$HOME/.local/bin/lean"
else
  LEAN_BIN="$(command -v lean || true)"
fi
if [ -z "$LEAN_BIN" ] || [ ! -x "$LEAN_BIN" ]; then
  echo "FAIL: lean binary not found or not executable" >&2
  exit 1
fi

TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT

echo "=== [1/6] omega-inspector strict scan ==="
for src in "$SEARCH_OM" "$CONTROLS_OM"; do
  if [ ! -f "$src" ]; then
    echo "FAIL: missing .om file: $src" >&2
    exit 1
  fi
  scan_json="$("$INSPECTOR" scan --strict --json "$src")"
  printf '%s\n' "$scan_json"
  python3 - "$src" "$scan_json" <<'PYEOF'
import json, sys
src_path, raw = sys.argv[1], sys.argv[2]
data = json.loads(raw)
if data.get("rc") != 0 or data.get("verdict") != "CLEAN":
    print(f"FAIL: omega-inspector --strict failed for {src_path}: rc={data.get('rc')} verdict={data.get('verdict')}", file=sys.stderr)
    sys.exit(1)
PYEOF
done

echo "=== [2/6] Compiling pure-OM-2 binaries via omc ==="
compile_om() {
  src="$1"
  out="$2"
  if [ "$OS" = "Darwin" ]; then
    if head -n 5 "$src" | grep -q '^target '; then
      "$OMC_BIN" < "$src" > "$out"
    else
      { printf 'target a64macos\n'; cat "$src"; } | "$OMC_BIN" > "$out"
    fi
    chmod +x "$out"
    codesign -s - -f "$out" >/dev/null 2>&1
  else
    "$OMC_BIN" < "$src" > "$out"
    chmod +x "$out"
  fi
}

SEARCH_BIN="$TMP/omega_probe_search"
CONTROLS_BIN="$TMP/omega_benchmark_and_controls"
compile_om "$SEARCH_OM" "$SEARCH_BIN"
compile_om "$CONTROLS_OM" "$CONTROLS_BIN"
echo "  Compiled $SEARCH_BIN and $CONTROLS_BIN"

echo "=== [3/6] Running omega_probe_search ==="
"$SEARCH_BIN" > "$TMP/search_stdout.txt"
cat "$TMP/search_stdout.txt"
if ! grep -q '^WITNESS cx=25/32 cy=25/32 r=1/16 class=INSIDE_S_DISJOINT_C' "$TMP/search_stdout.txt"; then
  echo "FAIL: expected WITNESS line not found in omega_probe_search output" >&2
  exit 1
fi

echo "=== [4/6] Running omega_benchmark_and_controls ==="
"$CONTROLS_BIN" > "$TMP/controls_stdout.txt"
cat "$TMP/controls_stdout.txt"

echo "=== [5/6] Lean 4 proof & #print axioms audit ==="
if [ ! -f "$LEAN_FILE" ]; then
  echo "FAIL: missing Lean 4 file: $LEAN_FILE" >&2
  exit 1
fi
"$LEAN_BIN" -DwarningAsError=true "$LEAN_FILE" > "$TMP/lean_stdout.txt"
cat "$TMP/lean_stdout.txt"

python3 - "$LEAN_FILE" "$TMP/lean_stdout.txt" <<'PYEOF'
import re, sys
from pathlib import Path

lean_src = Path(sys.argv[1]).read_text(encoding="utf-8")
lean_out = Path(sys.argv[2]).read_text(encoding="utf-8")

# Strip Lean 4 nested /- ... -/ block comments, -- line comments, and "..." string literals
def strip_comments_and_strings(text: str) -> str:
    out = []
    i = 0
    n = len(text)
    block_depth = 0
    in_str = False
    while i < n:
        if block_depth > 0:
            if text[i:i+2] == "/-":
                block_depth += 1
                i += 2
            elif text[i:i+2] == "-/":
                block_depth -= 1
                i += 2
            else:
                if text[i] == "\n":
                    out.append("\n")
                i += 1
        elif in_str:
            if text[i] == "\\" and i + 1 < n:
                i += 2
            elif text[i] == '"':
                in_str = False
                i += 1
            else:
                i += 1
        else:
            if text[i:i+2] == "/-":
                block_depth = 1
                i += 2
            elif text[i:i+2] == "--":
                while i < n and text[i] != "\n":
                    i += 1
            elif text[i] == '"':
                in_str = True
                i += 1
            else:
                out.append(text[i])
                i += 1
    return "".join(out)

cleaned = strip_comments_and_strings(lean_src)
theorems = re.findall(r"\btheorem\s+([A-Za-z0-9_']+)", cleaned)
if not theorems:
    print("FAIL: zero theorems found in Lean 4 file", file=sys.stderr)
    sys.exit(1)

forbidden = ("sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler")
for tok in forbidden:
    if tok in lean_out:
        print(f"FAIL: forbidden Lean axiom/trust token found in stdout: {tok}", file=sys.stderr)
        sys.exit(1)

allowed_axioms = {"propext", "Classical.choice", "Quot.sound"}
axiom_entries = {}
for line in lean_out.splitlines():
    m_none = re.match(r"^'([^']+)'\s+does not depend on any axioms\s*$", line.strip())
    if m_none:
        axiom_entries[m_none.group(1)] = []
        continue
    m_deps = re.match(r"^'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]\s*$", line.strip())
    if m_deps:
        ax_list = [a.strip() for a in m_deps.group(2).split(",") if a.strip()]
        for ax in ax_list:
            if ax not in allowed_axioms:
                print(f"FAIL: non-standard axiom '{ax}' in {m_deps.group(1)}", file=sys.stderr)
                sys.exit(1)
        axiom_entries[m_deps.group(1)] = ax_list

missing = []
for thm in theorems:
    matched = any(k == thm or k.endswith("." + thm) for k in axiom_entries)
    if not matched:
        missing.append(thm)

if missing:
    print(f"FAIL: missing #print axioms entries for theorems: {missing}", file=sys.stderr)
    sys.exit(1)

print(f"  Lean 4 axiom gate PASS ({len(theorems)} theorems audited, standard axioms only)")
PYEOF

echo "=== [6/6] Running Python exact Fraction & Weyl-quadrature oracle ==="
python3 "$PY_ORACLE" --search-bin "$SEARCH_BIN" --controls-bin "$CONTROLS_BIN"

echo "=== ALL 6 VERIFICATION STAGES PASSED ==="
