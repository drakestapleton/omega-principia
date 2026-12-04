#!/usr/bin/env bash
# Adversarial Pure-OM-2, Static Native Binary & 3-Node OMSC01 Capsule Auditor
# Usage:
#   audit_om.sh [--dir <lane_dir>] [--capsule <file.omp> --engine <src.om>] <file1.om> [file2.om ...]
set -euo pipefail

INSPECTOR="${HOME}/.local/bin/omega-inspector"
MAC_OMC="${HOME}/.local/bin/omc"
SPARK_OMC="/home/drakestapleton/canon/omega-mv/seed/out/omc"
HUB_OMC="/usr/local/lib/omega/omc"
SSH_OPTS="-o ConnectTimeout=8 -o ServerAliveInterval=15 -o ServerAliveCountMax=3"

LANE_DIR=""
CAPSULE_FILE=""
ENGINE_FILE=""
OM_FILES=()

while [ $# -gt 0 ]; do
  case "$1" in
    --dir)     LANE_DIR="$2"; shift 2 ;;
    --capsule) CAPSULE_FILE="$2"; shift 2 ;;
    --engine)  ENGINE_FILE="$2"; shift 2 ;;
    *)         OM_FILES+=("$1"); shift ;;
  esac
done

if [ "${#OM_FILES[@]}" -eq 0 ] && [ -n "$LANE_DIR" ]; then
  while IFS= read -r f; do
    OM_FILES+=("$f")
  done < <(find "$LANE_DIR" -maxdepth 4 -type f -name '*.om' | sort)
fi

if [ "${#OM_FILES[@]}" -eq 0 ]; then
  echo "Usage: $0 [--dir <lane_dir>] [--capsule <file.omp> --engine <src.om>] <file.om...>" >&2
  exit 2
fi

FAIL=0
WORK=$(mktemp -d "${TMPDIR:-/tmp}/phys1pflop_om_audit.XXXXXX")
trap 'rm -rf "$WORK"' EXIT

echo "=== ADVERSARIAL PURE-OM-2 & CAPSULE AUDIT ==="

# 1. Directory purity check
if [ -n "$LANE_DIR" ]; then
  echo "--- [1] Pure-OM-2 Directory Purity ($LANE_DIR) ---"
  C_FILES=$(find "$LANE_DIR" -maxdepth 4 -type f \( -name '*.c' -o -name '*.h' -o -name '*.cu' -o -name '*.cpp' -o -name '*.cc' \) | sort || true)
  if [ -n "$C_FILES" ]; then
    echo "FAIL: Prohibited C/C++/CUDA files found:"
    echo "$C_FILES"
    FAIL=1
  else
    echo "PASS: Zero .c/.h/.cu/.cpp/.cc files."
  fi
  PY_FILES=$(find "$LANE_DIR" -maxdepth 4 -type f -name '*.py' | sort || true)
  if [ -n "$PY_FILES" ]; then
    echo "WARN: Python files present (verify ZERO discovery/search/runtime logic):"
    echo "$PY_FILES"
  else
    echo "PASS: Zero .py files."
  fi
  echo ""
fi

# 2. omega-inspector scan --strict --json + MacBook & Spark compilation
echo "--- [2] omega-inspector --strict & Dual-Platform Native Compilation ---"
for f in "${OM_FILES[@]}"; do
  if [ ! -f "$f" ]; then
    echo "FAIL: Missing .om file: $f"
    FAIL=1
    continue
  fi
  SHA=$(shasum -a 256 "$f" | awk '{print $1}')
  echo "File: $f (sha256=$SHA)"
  RC=0
  OUT=$("$INSPECTOR" scan "$f" --strict --json 2>&1) || RC=$?
  echo "  inspector_rc=$RC $OUT"
  python3 - "$f" "$RC" "$OUT" <<'PY' || FAIL=1
import json, sys
path, rc, raw = sys.argv[1], int(sys.argv[2]), sys.argv[3]
data = json.loads(raw)
verdict = data.get("verdict")
reg_over = data.get("reg_over", -1)
hazards = {k: data.get(k, 0) for k in ("zeon_retry_trap", "unbounded_while", "nested_new", "long_ident", "call_cycles")}
if rc != 0 or verdict != "CLEAN" or reg_over != 0 or any(v != 0 for v in hazards.values()):
    print(f"  FAIL: strict scan failed on {path}: rc={rc} verdict={verdict} reg_over={reg_over} hazards={hazards}")
    sys.exit(1)
print(f"  PASS: omega-inspector CLEAN (reg_over=0, 0 hazards)")
PY

  # Compile on MacBook (a64macos)
  BN=$(basename "$f" .om)
  MAC_BIN="$WORK/${BN}_mac"
  if { printf 'target a64macos\n'; cat "$f"; } | "$MAC_OMC" > "$MAC_BIN" 2>"$WORK/${BN}_mac.err"; then
    chmod +x "$MAC_BIN"
    codesign -s - -f "$MAC_BIN" >/dev/null 2>&1
    echo "  PASS MacBook a64macos build: $(file -b "$MAC_BIN") ($(wc -c < "$MAC_BIN" | tr -d ' ') B)"
  else
    echo "  FAIL MacBook a64macos build:"
    cat "$WORK/${BN}_mac.err"
    FAIL=1
  fi

  # Compile on Spark (Linux aarch64 static ELF)
  RDIR="/tmp/phys1pflop_om_$$"
  SPARK_RES=$(ssh $SSH_OPTS spark "mkdir -p '$RDIR'" && scp -q -o ConnectTimeout=8 "$f" "spark:$RDIR/src.om" && ssh $SSH_OPTS spark "
    if $SPARK_OMC < '$RDIR/src.om' > '$RDIR/bin' 2>'$RDIR/err'; then
      chmod +x '$RDIR/bin'
      SZ=\$(wc -c < '$RDIR/bin' | tr -d ' ')
      FT=\$(file -b '$RDIR/bin')
      echo \"OK|\$SZ|\$FT\"
    else
      echo \"ERR|\$(cat '$RDIR/err')\"
    fi
    rm -rf '$RDIR'
  " || echo "ERR|ssh_failed")
  case "$SPARK_RES" in
    OK\|*)
      FT=$(echo "$SPARK_RES" | cut -d'|' -f3-)
      SZ=$(echo "$SPARK_RES" | cut -d'|' -f2)
      echo "  Spark aarch64 build: $FT ($SZ B)"
      if echo "$FT" | grep -qi "statically linked"; then
        echo "  PASS Spark static ELF (zero libc)"
      else
        echo "  FAIL Spark binary is NOT statically linked!"
        FAIL=1
      fi
      ;;
    *)
      echo "  FAIL Spark aarch64 build: $SPARK_RES"
      FAIL=1
      ;;
  esac
done
echo ""

# 3. Optional OMSC01 672-byte capsule verification + 1-bit tamper + 3-node bit-exact parity
if [ -n "$CAPSULE_FILE" ]; then
  echo "--- [3] 672-Byte OMSC01 Capsule & 3-Node Bit-Exact Parity ---"
  if [ ! -f "$CAPSULE_FILE" ]; then
    echo "FAIL: Missing capsule: $CAPSULE_FILE"
    FAIL=1
  else
    SZ=$(wc -c < "$CAPSULE_FILE" | tr -d ' ')
    CAP_SHA=$(shasum -a 256 "$CAPSULE_FILE" | awk '{print $1}')
    echo "Capsule: $CAPSULE_FILE (bytes=$SZ, sha256=$CAP_SHA)"
    if [ "$SZ" -ne 672 ]; then
      echo "FAIL: Capsule size is $SZ (expected 672)"
      FAIL=1
    fi
    VC_RC=0
    VC_OUT=$("$INSPECTOR" verify-capsule "$CAPSULE_FILE" 2>&1) || VC_RC=$?
    echo "  verify-capsule rc=$VC_RC $VC_OUT"
    if [ "$VC_RC" -ne 0 ]; then
      echo "FAIL: omega-inspector verify-capsule failed!"
      FAIL=1
    fi

    # 1-bit tamper negative controls (byte 20 and byte 600)
    for OFF in 20 600; do
      cp "$CAPSULE_FILE" "$WORK/tamper_${OFF}.omp"
      python3 - "$WORK/tamper_${OFF}.omp" "$OFF" <<'PY'
import sys
p, off = sys.argv[1], int(sys.argv[2])
b = bytearray(open(p, "rb").read())
b[off] ^= 1
open(p, "wb").write(b)
PY
      TRC=0
      "$INSPECTOR" verify-capsule "$WORK/tamper_${OFF}.omp" >/dev/null 2>&1 || TRC=$?
      if [ "$TRC" -eq 61 ]; then
        echo "  PASS 1-bit tamper at byte $OFF -> rc=61"
      else
        echo "  FAIL 1-bit tamper at byte $OFF -> rc=$TRC (expected 61)"
        FAIL=1
      fi
    done

    # 3-Node bit-exact regeneration parity (MacBook, Spark, Pi 5 hub)
    if [ -n "$ENGINE_FILE" ] && [ -f "$ENGINE_FILE" ]; then
      echo "  Running 3-node bit-exact regeneration from $ENGINE_FILE..."
      # Node 1: MacBook
      { printf 'target a64macos\n'; cat "$ENGINE_FILE"; } | "$MAC_OMC" > "$WORK/eng_mac"
      chmod +x "$WORK/eng_mac" && codesign -s - -f "$WORK/eng_mac" >/dev/null 2>&1
      printf 'CAPS' | "$WORK/eng_mac" > "$WORK/mac.omp"
      MAC_SHA=$(shasum -a 256 "$WORK/mac.omp" | awk '{print $1}')

      # Node 2: Spark
      RDIR="/tmp/phys1pflop_cap_$$"
      ssh $SSH_OPTS spark "mkdir -p '$RDIR'"
      scp -q -o ConnectTimeout=8 "$ENGINE_FILE" "spark:$RDIR/eng.om"
      SPARK_SHA=$(ssh $SSH_OPTS spark "
        $SPARK_OMC < '$RDIR/eng.om' > '$RDIR/eng' && chmod +x '$RDIR/eng' && printf 'CAPS' | '$RDIR/eng' > '$RDIR/out.omp' && sha256sum '$RDIR/out.omp' | awk '{print \$1}'
        rm -rf '$RDIR'
      " || echo "SPARK_ERR")

      # Node 3: Pi 5 hub
      ssh $SSH_OPTS hub "mkdir -p '$RDIR'"
      scp -q -o ConnectTimeout=8 "$ENGINE_FILE" "hub:$RDIR/eng.om"
      HUB_SHA=$(ssh $SSH_OPTS hub "
        $HUB_OMC < '$RDIR/eng.om' > '$RDIR/eng' && chmod +x '$RDIR/eng' && printf 'CAPS' | '$RDIR/eng' > '$RDIR/out.omp' && sha256sum '$RDIR/out.omp' | awk '{print \$1}'
        rm -rf '$RDIR'
      " || echo "HUB_ERR")

      echo "  disk_sha256:    $CAP_SHA"
      echo "  macbook_sha256: $MAC_SHA"
      echo "  spark_sha256:   $SPARK_SHA"
      echo "  pi5_hub_sha256: $HUB_SHA"
      if [ "$CAP_SHA" = "$MAC_SHA" ] && [ "$CAP_SHA" = "$SPARK_SHA" ] && [ "$CAP_SHA" = "$HUB_SHA" ]; then
        echo "  PASS 3-Node Bit-Exact Parity (MacBook == Spark == Pi 5 hub)"
      else
        echo "  FAIL 3-Node Bit-Exact Parity mismatch!"
        FAIL=1
      fi
    fi
  fi
  echo ""
fi

if [ "$FAIL" -ne 0 ]; then
  echo "OM_AUDIT_VERDICT: FAIL"
  exit 1
fi

echo "OM_AUDIT_VERDICT: PASS"
