#!/usr/bin/env bash
# Adversarial Lean 4.36.0 Semantic, Hygiene & Axiom Auditor (Spark)
# Usage: audit_lean.sh <path/to/File.lean> [min_neg_ctrls=3]
set -euo pipefail

if [ "$#" -lt 1 ] || [ "$#" -gt 2 ]; then
  echo "Usage: $0 <path/to/File.lean> [min_neg_ctrls=3]" >&2
  exit 2
fi

LEAN_FILE="$1"
MIN_NC="${2:-3}"

if [ ! -f "$LEAN_FILE" ]; then
  echo "FAIL: Lean file not found: $LEAN_FILE" >&2
  exit 2
fi

echo "=== ADVERSARIAL LEAN 4.36.0 AUDIT ==="
echo "File:   $LEAN_FILE"
echo "SHA256: $(shasum -a 256 "$LEAN_FILE" | awk '{print $1}')"
echo "Lines:  $(wc -l < "$LEAN_FILE" | tr -d ' ')"
echo "Min NC: $MIN_NC"
echo ""

# 1. Code-only forbidden token & suspicious-pattern scan
echo "--- [1] Forbidden Token & Vacuity Pattern Scan ---"
FORBIDDEN_RC=0
python3 - "$LEAN_FILE" <<'PY' || FORBIDDEN_RC=1
import re, sys

with open(sys.argv[1], "r", encoding="utf-8") as f:
    src = f.read()

# Strip nested /- ... -/ block comments preserving line numbers
out = []
i, n, depth = 0, len(src), 0
while i < n:
    if i + 1 < n and src[i:i+2] == "/-":
        depth += 1
        out.append("  ")
        i += 2
    elif i + 1 < n and src[i:i+2] == "-/" and depth > 0:
        depth -= 1
        out.append("  ")
        i += 2
    elif depth > 0:
        out.append("\n" if src[i] == "\n" else " ")
        i += 1
    else:
        out.append(src[i])
        i += 1

no_block = "".join(out)
forbidden = re.compile(
    r"\bsorry\b|\badmit\b|native_decide|\bsorryAx\b|ofReduceBool|trustCompiler|\baxiom\b|\bunsafe\b|implemented_by|@\[extern"
)
vacuous = re.compile(
    r"\bFalse\s*(?:→|->)|\b0\s*=\s*0\b|:\s*True\s*:=|\btrivial\b"
)

hits = []
warns = []
for lineno, line in enumerate(no_block.splitlines(), 1):
    code = line.split("--", 1)[0]
    if forbidden.search(code):
        hits.append(f"  L{lineno}: {line.strip()}")
    if vacuous.search(code):
        warns.append(f"  L{lineno}: {line.strip()}")

if warns:
    print("WARN: Potential vacuity patterns (inspect manually!):")
    for w in warns[:20]:
        print(w)

if hits:
    print("FAIL: FORBIDDEN TOKENS FOUND IN CODE:")
    for h in hits:
        print(h)
    sys.exit(1)

print("PASS: 0 forbidden tokens in Lean code (comments stripped).")
PY
echo ""

# 2. Extract declarations, check negative controls, build wrapped axiom-audit Lean file
echo "--- [2] Theorem & Negative-Control Inventory ---"
TMP_WRAP="/tmp/phys1pflop_lean_wrap_$$.lean"
trap 'rm -f "$TMP_WRAP"' EXIT

NC_RC=0
python3 - "$LEAN_FILE" "$TMP_WRAP" "$MIN_NC" <<'PY' || NC_RC=1
import re, sys

src_path, out_path, min_nc = sys.argv[1], sys.argv[2], int(sys.argv[3])
with open(src_path, "r", encoding="utf-8") as f:
    src = f.read()

# Strip nested block comments for declaration scanning
out = []
i, n, depth = 0, len(src), 0
while i < n:
    if i + 1 < n and src[i:i+2] == "/-":
        depth += 1
        out.append("  ")
        i += 2
    elif i + 1 < n and src[i:i+2] == "-/" and depth > 0:
        depth -= 1
        out.append("  ")
        i += 2
    elif depth > 0:
        out.append("\n" if src[i] == "\n" else " ")
        i += 1
    else:
        out.append(src[i])
        i += 1
clean = "".join(out)

ns_stack = []
decls = []
neg_ctrls = []

for lineno, line in enumerate(clean.splitlines(), 1):
    code = line.split("--", 1)[0]
    m_ns = re.match(r"^\s*namespace\s+([A-Za-z0-9_.']+)", code)
    if m_ns:
        for part in m_ns.group(1).split("."):
            ns_stack.append(part)
        continue
    m_end = re.match(r"^\s*end(?:\s+([A-Za-z0-9_.']+))?\s*$", code)
    if m_end:
        if m_end.group(1):
            for _ in m_end.group(1).split("."):
                if ns_stack:
                    ns_stack.pop()
        elif ns_stack:
            ns_stack.pop()
        continue
    m_decl = re.match(r"^\s*(?:private\s+)?(theorem|lemma)\s+([A-Za-z0-9_.']+)", code)
    if m_decl:
        kind, name = m_decl.group(1), m_decl.group(2)
        fq = ".".join(ns_stack + [name]) if ns_stack else name
        is_private = bool(re.match(r"^\s*private\s+", code))
        decls.append((lineno, kind, fq, is_private))
        if "neg_ctrl" in name:
            neg_ctrls.append(fq)

print(f"Total theorem/lemma declarations: {len(decls)}")
print(f"Broken-model negative controls (neg_ctrl*): {len(neg_ctrls)}")
for nc in neg_ctrls:
    print(f"  - {nc}")

with open(out_path, "w", encoding="utf-8") as out_f:
    out_f.write(src)
    out_f.write("\n\n-- === AUDITOR AUTOMATIC AXIOM & TYPE CHECK ===\n")
    for lineno, kind, fq, is_private in decls:
        if is_private:
            continue
        out_f.write(f"#print axioms {fq}\n")

if len(decls) == 0:
    print("FAIL: Zero theorem/lemma declarations found!")
    sys.exit(1)
if len(neg_ctrls) < min_nc:
    print(f"FAIL: Only {len(neg_ctrls)} neg_ctrl* declarations found (minimum {min_nc} required)!")
    sys.exit(1)
PY
echo ""

# 3. Single-pass Spark Lean 4.36.0 compilation (-DwarningAsError=true) & Axiom Check
echo "--- [3] Spark Lean 4.36.0 Single-Pass Compilation (-DwarningAsError=true) & Axiom Check ---"
REMOTE_DIR="/tmp/phys1pflop_lean_audit_$$"
SSH_OPTS="-o ConnectTimeout=8 -o ServerAliveInterval=15 -o ServerAliveCountMax=3"
ssh $SSH_OPTS spark "mkdir -p '$REMOTE_DIR'"
scp -q -o ConnectTimeout=8 "$TMP_WRAP" "spark:$REMOTE_DIR/wrapped.lean"

SPARK_OUT=$(ssh $SSH_OPTS spark "
  ~/.elan/bin/lean --version
  timeout 300 nice -n 10 ~/.elan/bin/lean -j 4 -DwarningAsError=true '$REMOTE_DIR/wrapped.lean' 2>&1
  WRAP_RC=\$?
  echo ORIG_EXIT_CODE=\$WRAP_RC
  echo WRAP_EXIT_CODE=\$WRAP_RC
  rm -rf '$REMOTE_DIR'
")
echo "$SPARK_OUT"

ORIG_RC=$(echo "$SPARK_OUT" | grep '^ORIG_EXIT_CODE=' | tail -n 1 | cut -d= -f2)
WRAP_RC=$(echo "$SPARK_OUT" | grep '^WRAP_EXIT_CODE=' | tail -n 1 | cut -d= -f2)

echo ""
echo "--- [4] Axiom Whitelist Enforcement ---"
AXIOM_RC=0
python3 - "$SPARK_OUT" <<'PY' || AXIOM_RC=1
import re, sys

out = sys.argv[1]
allowed = {"propext", "Classical.choice", "Quot.sound"}
bad = []
checked = 0

for m in re.finditer(r"'([^']+)' does not depend on any axioms", out):
    checked += 1

for m in re.finditer(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", out, re.DOTALL):
    checked += 1
    name = m.group(1)
    axs = [a.strip() for a in m.group(2).split(",") if a.strip()]
    extra = [a for a in axs if a not in allowed]
    if extra:
        bad.append((name, extra))

print(f"Verified #print axioms blocks (multi-line aware): {checked}")
if bad:
    print("FAIL: DISALLOWED AXIOMS DETECTED:")
    for name, extra in bad:
        print(f"  {name}: {extra}")
    sys.exit(1)
if checked == 0:
    print("FAIL: Zero #print axioms outputs verified!")
    sys.exit(1)
print("PASS: All verified theorems depend only on subsets of {propext, Classical.choice, Quot.sound}.")
PY

echo ""
if [ "$FORBIDDEN_RC" -ne 0 ] || [ "$NC_RC" -ne 0 ] || [ "$ORIG_RC" != "0" ] || [ "$WRAP_RC" != "0" ] || [ "$AXIOM_RC" -ne 0 ]; then
  echo "LEAN_AUDIT_VERDICT: FAIL (forbidden=$FORBIDDEN_RC nc=$NC_RC orig_rc=$ORIG_RC wrap_rc=$WRAP_RC axiom=$AXIOM_RC)"
  exit 1
fi

echo "LEAN_AUDIT_VERDICT: PASS (0 sorry, 0 native_decide, 0 warnings, standard axioms only)"
