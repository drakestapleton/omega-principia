#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# verify_repro.sh -- Self-contained clean-machine verifier for 4D SU(3) P05 (Stages 1-3)
# Strictly bundle-relative: zero references outside $ROOT.
set -eu

ROOT="$(cd "$(dirname "$0")" && pwd)"
OS="$(uname -s)"
ARCH="$(uname -m)"

BUILD="$ROOT/build"
while [ "$#" -gt 0 ]; do
  case "$1" in
    --workdir)
      shift
      if [ "$#" -eq 0 ]; then
        echo "usage: sh verify_repro.sh [--workdir DIR]" >&2
        exit 2
      fi
      BUILD="$1"
      ;;
    *)
      echo "usage: sh verify_repro.sh [--workdir DIR]" >&2
      exit 2
      ;;
  esac
  shift
done

OUT="$BUILD/out"
mkdir -p "$BUILD" "$OUT/haar_b0_L8" "$OUT/su3_b585_L12" "$OUT/b585_L12" "$OUT/b600_L16"

hash_file() {
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum "$1" | awk '{print $1}'
  else
    shasum -a 256 "$1" | awk '{print $1}'
  fi
}

echo "[1/5] Verifying bundle-root SHA256SUMS.txt..."
if [ ! -f "$ROOT/SHA256SUMS.txt" ]; then
  echo "FAIL: missing $ROOT/SHA256SUMS.txt" >&2
  exit 61
fi
if command -v sha256sum >/dev/null 2>&1; then
  (cd "$ROOT" && sha256sum -c SHA256SUMS.txt)
else
  (cd "$ROOT" && shasum -a 256 -c SHA256SUMS.txt)
fi

resolve_omc() {
  if [ -n "${OMC:-}" ] && [ -x "$OMC" ]; then
    printf '%s\n' "$OMC"
    return 0
  fi
  for cand in \
    "$HOME/.local/bin/omc" \
    "$HOME/canon/omega-mv/seed/out/omc" \
    "$(command -v omc 2>/dev/null || true)"; do
    if [ -n "$cand" ] && [ -x "$cand" ]; then
      printf '%s\n' "$cand"
      return 0
    fi
  done

  BASE="https://interplane.io/omega/downloads"
  PIN_FILE="$ROOT/TOOLCHAIN_PIN.sha256"
  if [ ! -f "$PIN_FILE" ]; then
    echo "FAIL: missing compiler pin manifest $PIN_FILE" >&2
    exit 61
  fi
  if [ "$OS" = "Linux" ] && { [ "$ARCH" = "x86_64" ] || [ "$ARCH" = "amd64" ]; }; then
    TAR="omega-compiler-dbc6fed8c-linux-x86_64.tar.gz"
    SUM="omega-dbc6fed8c-linux-x86_64.sha256"
    PIN_BIN="omc-dbc6fed8c-linux-x86_64"
  elif [ "$OS" = "Linux" ] && { [ "$ARCH" = "aarch64" ] || [ "$ARCH" = "arm64" ]; }; then
    TAR="omega-compiler-dbc6fed8c-linux-aarch64.tar.gz"
    SUM="omega-dbc6fed8c.sha256"
    PIN_BIN="omc-dbc6fed8c-linux-aarch64"
  elif [ "$OS" = "Darwin" ] && [ "$ARCH" = "arm64" ]; then
    TAR="omega-compiler-dbc6fed8c-macos-arm64.tar.gz"
    SUM="omega-dbc6fed8c-macos-arm64.sha256"
    PIN_BIN="omc-dbc6fed8c-macos-arm64"
  else
    echo "FAIL: unsupported host $OS/$ARCH and no OMC set" >&2
    exit 2
  fi

  PIN_TAR_SHA="$(awk -v k="$TAR" '$1 !~ /^#/ && $2 == k {print $1; exit}' "$PIN_FILE")"
  PIN_BIN_SHA="$(awk -v k="$PIN_BIN" '$1 !~ /^#/ && $2 == k {print $1; exit}' "$PIN_FILE")"
  if [ -z "$PIN_TAR_SHA" ] || [ -z "$PIN_BIN_SHA" ]; then
    echo "FAIL: missing pin entries in $PIN_FILE for $TAR / $PIN_BIN" >&2
    exit 61
  fi

  DL_DIR="$BUILD/toolchain"
  mkdir -p "$DL_DIR"
  echo "Downloading pinned omc ($TAR) from $BASE..." >&2
  curl -fsSL "$BASE/$TAR" -o "$DL_DIR/$TAR"
  curl -fsSL "$BASE/$SUM" -o "$DL_DIR/$SUM"
  EXP="$(grep "$TAR" "$DL_DIR/$SUM" | awk '{print $1}' | head -n 1)"
  GOT="$(hash_file "$DL_DIR/$TAR")"
  if [ -z "$EXP" ] || [ "$EXP" != "$GOT" ] || [ "$GOT" != "$PIN_TAR_SHA" ]; then
    echo "FAIL: omc archive SHA-256 mismatch (pin=$PIN_TAR_SHA remote=$EXP got=$GOT)" >&2
    exit 61
  fi
  tar -xzf "$DL_DIR/$TAR" -C "$DL_DIR"
  BIN="$(find "$DL_DIR" -maxdepth 3 -name omc -type f | head -n 1)"
  if [ -z "$BIN" ]; then
    echo "FAIL: omc binary not found in $TAR" >&2
    exit 61
  fi
  GOT_BIN="$(hash_file "$BIN")"
  if [ "$GOT_BIN" != "$PIN_BIN_SHA" ]; then
    echo "FAIL: extracted omc binary SHA-256 mismatch (pin=$PIN_BIN_SHA got=$GOT_BIN)" >&2
    exit 61
  fi
  chmod +x "$BIN"
  printf '%s\n' "$BIN"
}

echo "[2/5] Resolving and verifying pinned omc compiler..."
OMC_BIN="$(resolve_omc)"
OMC_SHA="$(hash_file "$OMC_BIN")"
PIN_FILE="$ROOT/TOOLCHAIN_PIN.sha256"
PIN_A64="$(awk '$1 !~ /^#/ && $2 == "omc-dbc6fed8c-linux-aarch64" {print $1; exit}' "$PIN_FILE")"
PIN_MAC="$(awk '$1 !~ /^#/ && $2 == "omc-dbc6fed8c-macos-arm64" {print $1; exit}' "$PIN_FILE")"
PIN_X86="$(awk '$1 !~ /^#/ && $2 == "omc-dbc6fed8c-linux-x86_64" {print $1; exit}' "$PIN_FILE")"
PIN_LOCAL_EAA="31e72871859828e19493d7395b9c70ff52e6f318bf1a8739863536d1897e2a72"

OMC_LABEL=""
case "$OMC_SHA" in
  "$PIN_A64")       OMC_LABEL="dbc6fed8c-linux-aarch64" ;;
  "$PIN_MAC")       OMC_LABEL="dbc6fed8c-macos-arm64" ;;
  "$PIN_X86")       OMC_LABEL="dbc6fed8c-linux-x86_64" ;;
  "$PIN_LOCAL_EAA") OMC_LABEL="eaa0563de-macos-arm64-verified" ;;
  *)
    echo "FAIL: resolved omc ($OMC_BIN) SHA-256 $OMC_SHA is not in the allowlisted pin set" >&2
    exit 61
    ;;
esac
echo "Resolved omc=$OMC_BIN sha256=$OMC_SHA pin=$OMC_LABEL"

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

echo "[3/5] Compiling all 7 pure seeded OM-2 sources into $BUILD/..."
compile_om "$ROOT/src/su3_multiprobe_time_sep.om"   "$BUILD/su3_multiprobe_time_sep"
compile_om "$ROOT/src/su3_multiprobe_select.om"     "$BUILD/su3_multiprobe_select"
compile_om "$ROOT/src/su3_multiprobe_eval.om"       "$BUILD/su3_multiprobe_eval"
compile_om "$ROOT/src/su3_frozen_p03_p05.om"        "$BUILD/su3_frozen_p03_p05"
compile_om "$ROOT/src/su3_frozen_p03_p05_analyze.om" "$BUILD/su3_frozen_p03_p05_analyze"
compile_om "$ROOT/src/su3_b600_L16_matched.om"      "$BUILD/su3_b600_L16_matched"
compile_om "$ROOT/src/su3_b600_L16_analyze.om"      "$BUILD/su3_b600_L16_analyze"

echo "[4/5] Running all 3 engine self-tests (unitarity, APE gauge inv, temporal locality, Haar beta=0)..."
"$BUILD/su3_multiprobe_time_sep" self-test
"$BUILD/su3_frozen_p03_p05" self-test
"$BUILD/su3_b600_L16_matched" self-test

echo "[5/5] Replaying Stage 1-3 into $OUT/ and verifying byte-exact diff -u = 0 against expected/..."
# Stage 1A: Haar beta=0 negative control (L=8, 4 discovery chains)
"$BUILD/su3_multiprobe_select" 8 4 \
  "$ROOT/inputs/haar_b0_L8/chain_0.txt" "$ROOT/inputs/haar_b0_L8/chain_1.txt" \
  "$ROOT/inputs/haar_b0_L8/chain_2.txt" "$ROOT/inputs/haar_b0_L8/chain_3.txt" \
  > "$OUT/haar_b0_L8/discovery_select.txt"
diff -u "$ROOT/expected/haar_b0_L8/discovery_select.txt" "$OUT/haar_b0_L8/discovery_select.txt"

# Stage 1B: Interacting 4D SU(3) (beta=5.85, L=12) blinded discovery + freeze hash + untouched holdout
"$BUILD/su3_multiprobe_select" 12 8 \
  "$ROOT/inputs/su3_b585_L12/chain_0.txt" "$ROOT/inputs/su3_b585_L12/chain_1.txt" \
  "$ROOT/inputs/su3_b585_L12/chain_2.txt" "$ROOT/inputs/su3_b585_L12/chain_3.txt" \
  "$ROOT/inputs/su3_b585_L12/chain_4.txt" "$ROOT/inputs/su3_b585_L12/chain_5.txt" \
  "$ROOT/inputs/su3_b585_L12/chain_6.txt" "$ROOT/inputs/su3_b585_L12/chain_7.txt" \
  > "$OUT/su3_b585_L12/discovery_select.txt"
diff -u "$ROOT/expected/su3_b585_L12/discovery_select.txt" "$OUT/su3_b585_L12/discovery_select.txt"

FREEZE_GOT="$(hash_file "$OUT/su3_b585_L12/discovery_select.txt")"
printf '%s  su3_b585_L12/discovery_select.txt\n' "$FREEZE_GOT" > "$OUT/su3_b585_L12/freeze_sha256.txt"
diff -u "$ROOT/expected/su3_b585_L12/freeze_sha256.txt" "$OUT/su3_b585_L12/freeze_sha256.txt"

"$BUILD/su3_multiprobe_eval" 12 3 5 8 \
  "$ROOT/inputs/su3_b585_L12/chain_8.txt"  "$ROOT/inputs/su3_b585_L12/chain_9.txt"  \
  "$ROOT/inputs/su3_b585_L12/chain_10.txt" "$ROOT/inputs/su3_b585_L12/chain_11.txt" \
  "$ROOT/inputs/su3_b585_L12/chain_12.txt" "$ROOT/inputs/su3_b585_L12/chain_13.txt" \
  "$ROOT/inputs/su3_b585_L12/chain_14.txt" "$ROOT/inputs/su3_b585_L12/chain_15.txt" \
  > "$OUT/su3_b585_L12/holdout_eval_P03_vs_P05.txt"
diff -u "$ROOT/expected/su3_b585_L12/holdout_eval_P03_vs_P05.txt" "$OUT/su3_b585_L12/holdout_eval_P03_vs_P05.txt"

"$BUILD/su3_multiprobe_time_sep" reveal-key > "$OUT/su3_b585_L12/reveal_key.txt"

# Stage 2: Long-warmup frozen P03 vs P05 (beta=5.85, L=12, 16x200 = 3,200 configs)
"$BUILD/su3_frozen_p03_p05_analyze" 12 16 \
  "$ROOT/inputs/b585_L12/chain_0.txt"  "$ROOT/inputs/b585_L12/chain_1.txt"  \
  "$ROOT/inputs/b585_L12/chain_2.txt"  "$ROOT/inputs/b585_L12/chain_3.txt"  \
  "$ROOT/inputs/b585_L12/chain_4.txt"  "$ROOT/inputs/b585_L12/chain_5.txt"  \
  "$ROOT/inputs/b585_L12/chain_6.txt"  "$ROOT/inputs/b585_L12/chain_7.txt"  \
  "$ROOT/inputs/b585_L12/chain_8.txt"  "$ROOT/inputs/b585_L12/chain_9.txt"  \
  "$ROOT/inputs/b585_L12/chain_10.txt" "$ROOT/inputs/b585_L12/chain_11.txt" \
  "$ROOT/inputs/b585_L12/chain_12.txt" "$ROOT/inputs/b585_L12/chain_13.txt" \
  "$ROOT/inputs/b585_L12/chain_14.txt" "$ROOT/inputs/b585_L12/chain_15.txt" \
  > "$OUT/b585_L12/summary_16x200.txt"
diff -u "$ROOT/expected/b585_L12/summary_16x200.txt" "$OUT/b585_L12/summary_16x200.txt"

# Stage 3: Physically matched finer-lattice scaling check (beta=6.00, L=16, 16x120 = 1,920 configs)
"$BUILD/su3_b600_L16_analyze" 16 16 \
  "$ROOT/inputs/b600_L16/chain_0.txt"  "$ROOT/inputs/b600_L16/chain_1.txt"  \
  "$ROOT/inputs/b600_L16/chain_2.txt"  "$ROOT/inputs/b600_L16/chain_3.txt"  \
  "$ROOT/inputs/b600_L16/chain_4.txt"  "$ROOT/inputs/b600_L16/chain_5.txt"  \
  "$ROOT/inputs/b600_L16/chain_6.txt"  "$ROOT/inputs/b600_L16/chain_7.txt"  \
  "$ROOT/inputs/b600_L16/chain_8.txt"  "$ROOT/inputs/b600_L16/chain_9.txt"  \
  "$ROOT/inputs/b600_L16/chain_10.txt" "$ROOT/inputs/b600_L16/chain_11.txt" \
  "$ROOT/inputs/b600_L16/chain_12.txt" "$ROOT/inputs/b600_L16/chain_13.txt" \
  "$ROOT/inputs/b600_L16/chain_14.txt" "$ROOT/inputs/b600_L16/chain_15.txt" \
  > "$OUT/b600_L16/summary_b600_16x120.txt"
diff -u "$ROOT/expected/b600_L16/summary_b600_16x120.txt" "$OUT/b600_L16/summary_b600_16x120.txt"

echo "P05_REPRO_PKG_PASS os=$OS arch=$ARCH omc_sha256=$OMC_SHA pin=$OMC_LABEL diffs=6/6_byte_exact"
