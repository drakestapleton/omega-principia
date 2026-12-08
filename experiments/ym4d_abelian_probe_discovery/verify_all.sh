#!/bin/sh
set -eu

EXP_DIR="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
EXACT_OM="$EXP_DIR/src/omega_proca4d_exact_search.om"
BLIND_OM="$EXP_DIR/src/omega_blind_heldout_discovery.om"
LEAN_FILE="$EXP_DIR/proofs/Ym4dAbelianProbeLaw.lean"
ORACLE_PY="$EXP_DIR/verify_continuum_4d.py"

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

# Locate omc compiler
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
  echo "FAIL: omc compiler not found or not executable" >&2
  exit 1
fi

# Locate lean
if [ -n "${LEAN_BIN:-}" ] && [ -x "${LEAN_BIN}" ]; then
  LEAN_BIN="$LEAN_BIN"
elif [ -x "$HOME/.local/bin/lean" ]; then
  LEAN_BIN="$HOME/.local/bin/lean"
else
  LEAN_BIN="$(command -v lean || true)"
fi
if [ -z "$LEAN_BIN" ] || [ ! -x "$LEAN_BIN" ]; then
  echo "FAIL: lean compiler not found" >&2
  exit 1
fi

TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT

echo "=== [1/6] omega-inspector strict hazard scan ==="
for src in "$EXACT_OM" "$BLIND_OM"; do
  name="$(basename "$src")"
  scan_out="$TMP/${name}.scan.json"
  "$INSPECTOR_BIN" scan --strict --json "$src" > "$scan_out"
  python3 - "$scan_out" "$name" <<'PYEOF'
import json, sys
data = json.load(open(sys.argv[1]))
verdict = data.get("verdict")
print(f"  {sys.argv[2]}: verdict={verdict}, functions={data.get('functions')}, max_regs={data.get('max_regs')}, param_over6={data.get('param_over6')}")
if verdict != "CLEAN":
    sys.exit(1)
PYEOF
done

echo "=== [2/6] Compiling pure-OM-2 binaries via omc ($OS/$ARCH) ==="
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

EXACT_BIN="$TMP/omega_proca4d_exact_search"
BLIND_BIN="$TMP/omega_blind_heldout_discovery"
compile_om "$EXACT_OM" "$EXACT_BIN"
compile_om "$BLIND_OM" "$BLIND_BIN"
echo "  Compiled $EXACT_BIN and $BLIND_BIN"

echo "=== [3/6] Running omega_proca4d_exact_search ==="
"$EXACT_BIN" > "$TMP/exact_stdout.txt"
cat "$TMP/exact_stdout.txt"
if ! grep -q '^EXACT_SEARCH_STATUS PASS$' "$TMP/exact_stdout.txt"; then
  echo "FAIL: EXACT_SEARCH_STATUS PASS not found" >&2
  exit 1
fi

echo "=== [4/6] Running omega_blind_heldout_discovery ==="
"$BLIND_BIN" > "$TMP/blind_stdout.txt"
cat "$TMP/blind_stdout.txt"
if ! grep -q '^BLIND_DISCOVERY_STATUS PASS$' "$TMP/blind_stdout.txt"; then
  echo "FAIL: BLIND_DISCOVERY_STATUS PASS not found" >&2
  exit 1
fi

echo "=== [5/6] Lean 4 proof & #print axioms audit ==="
LEAN_OUT="$TMP/lean_stdout.txt"
"$LEAN_BIN" -DwarningAsError=true "$LEAN_FILE" > "$LEAN_OUT" 2>&1
python3 - "$LEAN_FILE" "$LEAN_OUT" <<'PYEOF'
import pathlib, re, sys

lean_src = pathlib.Path(sys.argv[1]).read_text(encoding="utf-8")
lean_out = pathlib.Path(sys.argv[2]).read_text(encoding="utf-8")

def strip_lean_comments(src: str) -> str:
    out = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    while i < n:
        if depth > 0:
            if src[i:i+2] == "/-":
                depth += 1
                i += 2
            elif src[i:i+2] == "-/":
                depth -= 1
                i += 2
            else:
                i += 1
        elif in_str:
            if src[i] == "\\":
                i += 2
            elif src[i] == '"':
                in_str = False
                i += 1
            else:
                i += 1
        else:
            if src[i:i+2] == "/-":
                depth = 1
                i += 2
            elif src[i:i+2] == "--":
                nl = src.find("\n", i)
                i = n if nl == -1 else nl + 1
            elif src[i] == '"':
                in_str = True
                out.append('"')
                i += 1
            else:
                out.append(src[i])
                i += 1
    return "".join(out)

code_only = strip_lean_comments(lean_src)
for bad in ("sorry", "native_decide", "axiom ", "@[implemented_by]", "@[extern]"):
    if bad in code_only:
        print(f"FAIL: forbidden Lean token `{bad.strip()}` found in non-comment code", file=sys.stderr)
        sys.exit(1)

cur_ns = []
declared_theorems = []
for raw_line in code_only.splitlines():
    line = raw_line.strip()
    m_ns = re.match(r'^namespace\s+([A-Za-z0-9_.]+)', line)
    if m_ns:
        cur_ns.extend(m_ns.group(1).split('.'))
        continue
    m_end = re.match(r'^end\s+([A-Za-z0-9_.]+)', line)
    if m_end:
        parts = m_end.group(1).split('.')
        if cur_ns[-len(parts):] == parts:
            del cur_ns[-len(parts):]
        continue
    m_thm = re.match(r'^(?:private\s+)?theorem\s+([A-Za-z0-9_.\']+)', line)
    if m_thm:
        name = m_thm.group(1)
        fq = ".".join(cur_ns + [name]) if cur_ns else name
        declared_theorems.append(fq)

allowed_axioms = {"propext", "Classical.choice", "Quot.sound"}
printed_theorems = set()
for line in lean_out.splitlines():
    m1 = re.match(r"^'([^']+)' does not depend on any axioms$", line.strip())
    if m1:
        printed_theorems.add(m1.group(1))
        continue
    m2 = re.match(r"^'([^']+)' depends on axioms: \[([^\]]+)\]$", line.strip())
    if m2:
        thm = m2.group(1)
        ax = {a.strip() for a in m2.group(2).split(",")}
        disallowed = ax - allowed_axioms
        if disallowed:
            print(f"FAIL: disallowed axioms {sorted(disallowed)} in {thm}", file=sys.stderr)
            sys.exit(1)
        printed_theorems.add(thm)

missing = [t for t in declared_theorems if t not in printed_theorems]
if missing:
    print(f"FAIL: declared theorems missing #print axioms coverage: {missing}", file=sys.stderr)
    sys.exit(1)

neg_ctrls = [t for t in declared_theorems if ".neg_ctrl_" in t or t.startswith("neg_ctrl_")]
if len(neg_ctrls) < 5:
    print(f"FAIL: expected at least 5 neg_ctrl_* theorems, found {len(neg_ctrls)}", file=sys.stderr)
    sys.exit(1)

print(f"  Lean 4 PASS: {len(declared_theorems)} theorems checked, {len(neg_ctrls)} neg_ctrl_* refutations, 0 sorry, 0 native_decide, standard axioms only")
PYEOF

echo "=== [6/6] Running independent Python quadrature & information-barrier oracle ==="
python3 "$ORACLE_PY" --exact-bin "$EXACT_BIN" --blind-bin "$BLIND_BIN"

echo "ALL CHECKS PASSED: experiments/ym4d_abelian_probe_discovery"
