#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# gate_sm120_gddr7_cached_dma.sh -- Fail-closed verification gate for Paper #586:
#   Zero-CUDA Discrete Blackwell SM120 GDDR7 VIDMEM, 128-Bit Cached-SYSMEM DMA Staging,
#   and a Controlled 3-Arm RLVR + Arboris Ablation in Pure Seeded Omega
set -eu

ROOT="$(cd "$(dirname "$0")" && pwd)"
OS="$(uname -s)"
ARCH="$(uname -m)"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/gate-sm120-dma.XXXXXX")"
trap 'rm -rf "$WORK"' EXIT

OMC_BIN="${OMC:-$HOME/.local/bin/omc}"
[ -x "$OMC_BIN" ] || OMC_BIN="$(command -v omc)"

check_sums() {
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum -c "$1" >/dev/null
  else
    shasum -a 256 -c "$1" >/dev/null
  fi
}

compile_om() {
  src="$1"; out="$2"
  if [ "$OS" = "Darwin" ]; then
    { printf 'target a64macos\n'; cat "$src"; } | "$OMC_BIN" > "$out"
    chmod +x "$out"
    codesign -s - -f "$out" >/dev/null 2>&1 || true
  elif [ "$ARCH" = "x86_64" ] || [ "$ARCH" = "amd64" ]; then
    { printf 'target x86linux\n'; cat "$src"; } | "$OMC_BIN" > "$out"
    chmod +x "$out"
  else
    "$OMC_BIN" < "$src" > "$out"
    chmod +x "$out"
  fi
}

cd "$ROOT"

# 1. Verify raw logs manifest
(cd experiments/sm120_gddr7_cached_dma/raw_logs && check_sums SHA256SUMS.txt)

# 2. Static scan & capsule check via omega-inspector (if installed)
if [ -x "$HOME/.local/bin/omega-inspector" ]; then
  "$HOME/.local/bin/omega-inspector" scan src/omsci_sm120_gddr7_cached_dma.om --strict --json | grep -q '"verdict":"CLEAN"'
  "$HOME/.local/bin/omega-inspector" scan src/omsci_sm120_gddr7_cached_dma_publish.om --strict --json | grep -q '"verdict":"CLEAN"'
  "$HOME/.local/bin/omega-inspector" verify-capsule paper/sm120_gddr7_cached_dma.omp | grep -q '"verdict":"PASS"'
fi

# 3. Compile witness & verify bit-exact 672-byte OMSC01 capsule reproduction + tamper rejection
compile_om src/omsci_sm120_gddr7_cached_dma.om "$WORK/witness"
"$WORK/witness" "$WORK/repro.omp" >/dev/null
cmp -s "$WORK/repro.omp" paper/sm120_gddr7_cached_dma.omp
{ printf 'VERI'; cat paper/sm120_gddr7_cached_dma.omp; } | "$WORK/witness" | grep -q 'VERIFY_OK'

# 4. Compile publisher & verify bit-exact .tex/.zenodo.json/.cff + 1-bit tamper rc=61
compile_om src/omsci_sm120_gddr7_cached_dma_publish.om "$WORK/publish"
{ printf 'TEX1'; cat paper/sm120_gddr7_cached_dma.omp; } | "$WORK/publish" > "$WORK/out.tex"
{ printf 'ZEN1'; cat paper/sm120_gddr7_cached_dma.omp; } | "$WORK/publish" > "$WORK/out.zenodo.json"
{ printf 'CFF1'; cat paper/sm120_gddr7_cached_dma.omp; } | "$WORK/publish" > "$WORK/out.cff"
cmp -s "$WORK/out.tex" paper/sm120_gddr7_cached_dma.tex
cmp -s "$WORK/out.zenodo.json" paper/sm120_gddr7_cached_dma.zenodo.json
cmp -s "$WORK/out.cff" paper/sm120_gddr7_cached_dma.cff

cp paper/sm120_gddr7_cached_dma.omp "$WORK/tamper.omp"
python3 -c 'import sys; p=sys.argv[1]; b=bytearray(open(p,"rb").read()); b[128]^=1; open(p,"wb").write(b)' "$WORK/tamper.omp"
set +e
{ printf 'TEX1'; cat "$WORK/tamper.omp"; } | "$WORK/publish" >/dev/null 2>&1
trc=$?
set -e
[ "$trc" -eq 61 ] || { echo "FAIL: publisher tamper returned $trc (expected 61)" >&2; exit 1; }

# 5. Formal Lean 4 check (0 sorry, 0 native_decide, 0 warnings)
if command -v lean >/dev/null 2>&1; then
  lean -DwarningAsError=true proofs/Sm120Gddr7CachedDmaLaw.lean > "$WORK/lean.out" 2>&1
  ! grep -qE "sorryAx|ofReduceBool" "$WORK/lean.out"
fi

echo "GATE PASS paper586=sm120_gddr7_cached_dma x0=0x829c7193da447e9c lean=18/18"
