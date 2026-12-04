#!/usr/bin/env bash
# Adversarial Publication, Sole-Author Voice, Tectonic OVERFULL_HBOX:0 & Receipt-Lint Auditor
# Usage: audit_pub.sh <paper.tex> <paper.zenodo.json> [receipt_or_md_files...]
set -euo pipefail

if [ "$#" -lt 2 ]; then
  echo "Usage: $0 <paper.tex> <paper.zenodo.json> [receipt_or_md_files...]" >&2
  exit 2
fi

TEX_FILE="$1"
ZEN_FILE="$2"
shift 2
EXTRA_RECEIPTS=("$@")

LINTER="${HOME}/workspace/omega-harness/cli/dist/receipt-lint-cli.js"
WORK=$(mktemp -d "${TMPDIR:-/tmp}/phys1pflop_pub_audit.XXXXXX")
trap 'rm -rf "$WORK"' EXIT

FAIL=0

echo "=== ADVERSARIAL PUBLICATION & RECEIPT-LINT AUDIT ==="
echo "TeX:    $TEX_FILE"
echo "Zenodo: $ZEN_FILE"
echo ""

# 1. Sole-author first-person singular voice + ORCID + AI Tooling Disclosure check
echo "--- [1] Sole-Author Voice (I/my/me, zero we/our/us) & Provenance Check ---"
python3 - "$TEX_FILE" "$ZEN_FILE" <<'PY' || FAIL=1
import json, re, sys

tex_path, zen_path = sys.argv[1], sys.argv[2]
tex = open(tex_path, "r", encoding="utf-8").read()
zen_raw = open(zen_path, "r", encoding="utf-8").read()
fail = False

# Check canonical author, ORCID, AI Tooling Disclosure in TeX
for req in ["Stapleton", "0009-0002-6890-7111", "AI Tooling Disclosure"]:
    if req not in tex:
        print(f"FAIL: Missing '{req}' in {tex_path}")
        fail = True

# Strip LaTeX comments and \texttt{...} / URLs before checking plural pronouns
plural_pat = re.compile(r"\b(we|our|ours|us|ourselves|we're|we've|we'll)\b", re.IGNORECASE)
tex_hits = []
for lineno, line in enumerate(tex.splitlines(), 1):
    # Remove unescaped % comments
    clean = re.sub(r"(?<!\\)%.*$", "", line)
    # Remove \texttt{...}, \url{...}, \label{...}, \ref{...}
    clean = re.sub(r"\\(?:texttt|url|label|ref|cite)\{[^}]*\}", " ", clean)
    # Remove LaTeX control sequences like \usepackage
    clean = re.sub(r"\\[A-Za-z]+", " ", clean)
    for m in plural_pat.finditer(clean):
        tex_hits.append(f"  TeX L{lineno}: '{m.group(0)}' in: {line.strip()[:120]}")

if tex_hits:
    print("FAIL: Forbidden plural first-person pronouns in TeX (must be solo-author I/my/me):")
    for h in tex_hits:
        print(h)
    fail = True
else:
    print("PASS: TeX strictly first-person singular (0 we/our/us/ourselves hits).")

# Validate Zenodo JSON metadata
try:
    z = json.loads(zen_raw)
except Exception as e:
    print(f"FAIL: Invalid JSON in {zen_path}: {e}")
    sys.exit(1)

meta = z.get("metadata", {})
creators = meta.get("creators", [])
if len(creators) != 1 or creators[0].get("name") != "Stapleton, M. Drake" or creators[0].get("orcid") != "0009-0002-6890-7111":
    print(f"FAIL: Zenodo creators must be sole author Stapleton, M. Drake (ORCID 0009-0002-6890-7111); got: {creators}")
    fail = True
else:
    print("PASS: Zenodo creator canonical (Stapleton, M. Drake, ORCID 0009-0002-6890-7111).")

if meta.get("publication_type") != "preprint":
    print(f"FAIL: Zenodo publication_type must be 'preprint'; got: {meta.get('publication_type')}")
    fail = True

desc = meta.get("description", "")
title = meta.get("title", "")
for field_name, txt in [("title", title), ("description", desc)]:
    for m in plural_pat.finditer(txt):
        print(f"FAIL: Forbidden plural pronoun '{m.group(0)}' in Zenodo {field_name}!")
        fail = True

if fail:
    sys.exit(1)
print("PASS: Zenodo JSON metadata & voice clean.")
PY
echo ""

# 2. Tectonic PDF build + OVERFULL_HBOX: 0 check
echo "--- [2] Tectonic PDF Build & OVERFULL_HBOX: 0 Check ---"
cp "$TEX_FILE" "$WORK/paper.tex"
TEC_LOG="$WORK/tectonic.log"
if tectonic --outdir "$WORK" "$WORK/paper.tex" >"$TEC_LOG" 2>&1; then
  OHBOX=$(grep -c 'Overfull \\hbox' "$TEC_LOG" || true)
  echo "OVERFULL_HBOX: $OHBOX"
  if [ "$OHBOX" -ne 0 ]; then
    echo "FAIL: Non-zero Overfull \\hbox warnings in tectonic output:"
    grep 'Overfull \\hbox' "$TEC_LOG"
    FAIL=1
  else
    PDF_SZ=$(wc -c < "$WORK/paper.pdf" | tr -d ' ')
    echo "PASS: tectonic built paper.pdf ($PDF_SZ B) with OVERFULL_HBOX: 0"
  fi
else
  echo "FAIL: tectonic failed:"
  cat "$TEC_LOG"
  FAIL=1
fi
echo ""

# 3. omega-receipt-lint check
if [ "${#EXTRA_RECEIPTS[@]}" -gt 0 ]; then
  echo "--- [3] omega-receipt-lint Check ---"
  if node "$LINTER" check "${EXTRA_RECEIPTS[@]}"; then
    echo "PASS: omega-receipt-lint check (0 errors)"
  else
    echo "FAIL: omega-receipt-lint check reported errors!"
    FAIL=1
  fi
  echo ""
fi

if [ "$FAIL" -ne 0 ]; then
  echo "PUB_AUDIT_VERDICT: FAIL"
  exit 1
fi

echo "PUB_AUDIT_VERDICT: PASS"
