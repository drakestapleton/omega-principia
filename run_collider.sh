#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# run_collider.sh -- 1-command cross-platform Pure-OM-2 Open-Problem Collider
# Runs deterministic sharded simulations of:
#   1. YM_LATTICE  (SU(2) 4D lattice plaquette & rigorous mass-gap interval lower bound)
#   2. PNP_WITT    (3-SAT phase-transition DPLL conflict tree + Goldilocks F_p cumulant)
#   3. MRMOE_CLOCK (16B OM4 GB10 bandwidth jitter + negation/scope rotor error)
# Usage:
#   sh run_collider.sh                        # run full 3-problem sweep + all 3 negative controls
#   sh run_collider.sh --shard <p> <s> <n>    # run shard s of n for problem p (1..3)
#   sh run_collider.sh --router-replay       # audit Qwen4 sign masks and ranking decisions
#   sh run_collider.sh --channel-retention   # audit CK03 channel edits and aligned losses
#   sh run_collider.sh --replay-requests [--choices] [trace|-]  # default to the 822-request export
#   sh run_collider.sh --batch-schedules 'rows[@xy][+dd=row]'  # select and edit a weighted schedule
#   sh run_collider.sh --sort-intervals <counts> [erasures [pairs]]  # test a plan or construct one
#   sh run_collider.sh --artisan-probes <postfix> [postfix]  # compare to ABS or the second tree
#   sh run_collider.sh --om4d02 <slab>        # verify a Mind4D v2 graph and emit a JSON report
#   sh run_collider.sh --om4d02-control       # run the built-in counterexamples
#   sh run_collider.sh --attest               # also attest node to https://interplane.io/strands/witness
set -eu

case "${1:-}" in
  --router-replay|--channel-retention) exec sh "$(dirname "$0")/verify_node.sh" "$@" ;;
esac

SHARD_CMD=""
SU2_CMD=""
DO_ATTEST=0
DO_SUBMIT=0
SEED_ID=0
REPLAY=""
REPLAY_INPUT=""
if [ "${1:-}" = "--replay-requests" ]; then
  REPLAY=SOLV
  shift
  if [ "${1:-}" = "--choices" ]; then REPLAY=MASK; shift; fi
  if [ "$#" -gt 1 ] || { [ "$#" = 1 ] && [ "${1#--}" != "$1" ]; }; then
    echo "usage: sh run_collider.sh --replay-requests [--choices] [trace|-]" >&2
    exit 2
  fi
  if [ "$#" = 1 ]; then
    REPLAY_INPUT="$1"
    if [ "$1" != "-" ] && { [ ! -f "$1" ] || [ ! -r "$1" ]; }; then
      echo "unreadable request trace" >&2
      exit 66
    fi
    shift
  fi
fi
BATCHED=0
if [ "${1:-}" = "--batch-schedules" ]; then
  if [ "$#" -ne 2 ]; then
    echo "usage: sh run_collider.sh --batch-schedules 'rows[@xy][+dd=row]'" >&2
    exit 2
  fi
  BATCHED=1
  BATCH_PLAN="$2"
  shift "$#"
fi
SORTING=0
if [ "${1:-}" = "--sort-intervals" ]; then
  if [ "$#" -lt 2 ] || [ "$#" -gt 4 ]; then
    echo "usage: sh run_collider.sh --sort-intervals <counts> [erasures [pairs]]" >&2
    exit 2
  fi
  SORTING=1
  # Preserve empty pair lists. Field separators belong to the wire format.
  case "$2${3-}${4-}" in */*) echo "unexpected / in interval input" >&2; exit 64 ;; esac
  PLAN="$2/${3-0}"
  if [ "$#" = 4 ]; then PLAN="$PLAN/$4"; fi
  shift "$#"
fi
ARTISAN=0
if [ "${1:-}" = "--artisan-probes" ]; then
  if [ "$#" -lt 2 ] || [ "$#" -gt 3 ]; then
    echo "usage: sh run_collider.sh --artisan-probes <postfix> [postfix]  (default ABS)" >&2
    exit 2
  fi
  ARTISAN=1
  ART_LEFT=$2
  ART_RIGHT=${3-ABS}
  shift "$#"
fi
MIND_MODE=""
MIND_INPUT=""
if [ "${1:-}" = "--om4d02" ] || [ "${1:-}" = "--om4d02-control" ]; then
  MIND_MODE="$1"
  if [ "$MIND_MODE" = "--om4d02" ]; then
    if [ "$#" -ne 2 ] || [ ! -f "$2" ]; then
      echo "usage: sh run_collider.sh --om4d02 <slab.om4d2>" >&2
      exit 2
    fi
    MIND_INPUT="$2"
  elif [ "$#" -ne 1 ]; then
    echo "usage: sh run_collider.sh --om4d02-control" >&2
    exit 2
  fi
  shift "$#"
fi
while [ "$#" -gt 0 ]; do
  case "$1" in
    --shard)
      SHARD_CMD="SHARD $2 $3 $4"
      shift 4
      ;;
    --su2)
      SU2_CMD="SHARD $2 $3 $4"
      shift 4
      ;;
    --attest)
      DO_ATTEST=1
      shift
      ;;
    --submit)
      DO_SUBMIT=1
      shift
      ;;
    --seed)
      SEED_ID="$2"
      shift 2
      ;;
    *)
      echo "usage: sh run_collider.sh [--shard <p:1..3> <s> <n>] [--su2 <L:4|6> <beta_m> <sweeps>] [--attest] | --om4d02 <slab> | --om4d02-control | --artisan-probes <postfix> [postfix] | --router-replay | --channel-retention | --replay-requests [--choices] [trace|-] | --batch-schedules <plan> | --sort-intervals <counts> [erasures [pairs]]" >&2
      exit 2
      ;;
  esac
done

ROOT="$(cd "$(dirname "$0")" && pwd)"
OS="$(uname -s)"
ARCH="$(uname -m)"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/omp-collider.XXXXXX")"
trap 'rm -rf "$WORK"' EXIT

hash_file() {
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum "$1" | awk '{print $1}'
  else
    shasum -a 256 "$1" | awk '{print $1}'
  fi
}

find_or_fetch_omc() {
  if [ -n "${OMC:-}" ] && [ -x "$OMC" ]; then
    printf '%s\n' "$OMC"
    return 0
  fi
  for cand in "$HOME/.local/bin/omc" "$HOME/canon/omega-mv/seed/out/omc" "$HOME/omega-mv/seed/out/omc" "/usr/local/bin/omc" "$(command -v omc 2>/dev/null || true)"; do
    if [ -n "$cand" ] && [ -x "$cand" ]; then
      printf '%s\n' "$cand"
      return 0
    fi
  done
  BASE="https://interplane.io/omega/downloads"
  PIN_FILE="$ROOT/TOOLCHAIN_PIN.sha256"
  if [ ! -f "$PIN_FILE" ]; then
    echo "FAIL: missing in-repo compiler pin manifest $PIN_FILE" >&2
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
  curl -fsSL "$BASE/$TAR" -o "$WORK/$TAR"
  curl -fsSL "$BASE/$SUM" -o "$WORK/$SUM"
  EXP="$(grep "$TAR" "$WORK/$SUM" | awk '{print $1}' | head -n 1)"
  GOT="$(hash_file "$WORK/$TAR")"
  if [ -z "$EXP" ] || [ "$EXP" != "$GOT" ] || [ "$GOT" != "$PIN_TAR_SHA" ]; then
    echo "FAIL: omc archive SHA-256 mismatch (pin=$PIN_TAR_SHA remote=$EXP got=$GOT)" >&2
    exit 61
  fi
  tar -xzf "$WORK/$TAR" -C "$WORK"
  BIN="$(find "$WORK" -maxdepth 3 -name omc -type f | head -n 1)"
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
  if [ "$OS" = "Darwin" ]; then
    codesign -s - -f "$BIN" >/dev/null 2>&1 || true
  fi
  printf '%s\n' "$BIN"
}

OMC_BIN="$(find_or_fetch_omc)"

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

if [ -n "$REPLAY" ]; then
  compile_om "$ROOT/src/omsci_replay_requests.om" "$WORK/requests"
  printf %s "$REPLAY" >"$WORK/in"
  case "${REPLAY_INPUT-}" in
    "") gzip -dc "$ROOT/replication/replay_requests/data/requests.trace.gz" >>"$WORK/in" ;;
    -) cat >>"$WORK/in" ;;
    *) cat <"$REPLAY_INPUT" >>"$WORK/in" ;;
  esac
  "$WORK/requests" <"$WORK/in"
  exit 0
fi

if [ "$BATCHED" = 1 ]; then
  compile_om "$ROOT/src/omsci_weighted_batch_schedules.om" "$WORK/batches"
  printf 'PLAN%s' "$BATCH_PLAN" | "$WORK/batches"
  exit 0
fi

if [ "$SORTING" = 1 ]; then
  compile_om "$ROOT/src/omsci_sorting_interval_counts.om" "$WORK/counts"
  printf 'PLAN%s' "$PLAN" | "$WORK/counts"
  exit 0
fi

if [ "$ARTISAN" = 1 ]; then
  compile_om "$ROOT/src/omsci_artisan_symbolic_probes.om" "$WORK/artisan"
  # The native evaluator parses both arguments and reports a separating input on exit 76.
  printf 'PROB%s/%s' "$ART_LEFT" "$ART_RIGHT" | "$WORK/artisan"
  exit 0
fi

if [ -n "$MIND_MODE" ]; then
  cat "$ROOT/src/omsci_om4d02_defs.om" "$ROOT/src/omsci_om4d02_reader.om" \
      "$ROOT/src/omsci_om4d02_collider.om" > "$WORK/om4d02.om"
  compile_om "$WORK/om4d02.om" "$WORK/om4d02"
  if [ "$MIND_MODE" = "--om4d02-control" ]; then
    printf 'CONTROL\n' | "$WORK/om4d02"
  else
    "$WORK/om4d02" "$MIND_INPUT"
  fi
  exit 0
fi

echo "COLLIDER_HOST os=$OS arch=$ARCH"
if [ -n "$SU2_CMD" ]; then
  compile_om "$ROOT/src/omsci_su2_4d.om" "$WORK/omsci_su2_4d"
  printf '%s %s\n' "$SU2_CMD" "$SEED_ID" | "$WORK/omsci_su2_4d" | tee "$WORK/su2_out.txt"
elif [ -n "$SHARD_CMD" ]; then
  compile_om "$ROOT/src/omsci_open_collider.om" "$WORK/omsci_open_collider"
  printf '%s\n' "$SHARD_CMD" | "$WORK/omsci_open_collider"
else
  compile_om "$ROOT/src/omsci_open_collider.om" "$WORK/omsci_open_collider"
  "$WORK/omsci_open_collider" < /dev/null
  compile_om "$ROOT/src/omsci_su2_4d.om" "$WORK/omsci_su2_4d"
  "$WORK/omsci_su2_4d" < /dev/null | tee "$WORK/su2_out.txt"
fi

if [ "$DO_ATTEST" -eq 1 ]; then
  OMC="$OMC_BIN" sh "$ROOT/verify_node.sh" --attest
fi

if [ "$DO_SUBMIT" -eq 1 ] && [ -f "$WORK/su2_out.txt" ]; then
  COLLIDER_URL="${COLLIDER_URL:-https://interplane.io/strands/collider}"
  WITNESS_URL="${WITNESS_URL:-https://interplane.io/strands/witness}"
  compile_om "$ROOT/src/omsci_witness_prove.om" "$WORK/omsci_witness_prove"
  # Build canonical all_capsules.bin from verify_node.sh CAPSULES list
  CAPS_LIST="$(sed -n '/^CAPSULES="/,/^"$/p' "$ROOT/verify_node.sh" | grep '^\$ROOT/' | sed "s|\$ROOT|$ROOT|g")"
  : > "$WORK/all_capsules.bin"
  for c in $CAPS_LIST; do
    cat "$c" >> "$WORK/all_capsules.bin"
  done
  OS_ARCH="${OS}-${ARCH}"
  if [ "${GITHUB_ACTIONS:-}" = "true" ]; then
    NODE_SEED="ci-provider:github-actions:${OS_ARCH}"
  elif [ "${GITLAB_CI:-}" = "true" ]; then
    NODE_SEED="ci-provider:gitlab-ci:${OS_ARCH}"
  elif [ -r /etc/machine-id ]; then
    NODE_SEED="machine:$(tr -d ' \n\r' < /etc/machine-id):${OS_ARCH}"
  elif [ "$OS" = "Darwin" ] && command -v ioreg >/dev/null 2>&1; then
    UUID="$(ioreg -rd1 -c IOPlatformExpertDevice 2>/dev/null | awk -F'"' '/IOPlatformUUID/{print $4; exit}')"
    NODE_SEED="darwin:${UUID:-$(hostname)}:${OS_ARCH}"
  else
    NODE_SEED="host:$(hostname):${OS_ARCH}"
  fi
  NODE_ID="$(printf 'NID1%s' "$NODE_SEED" | "$WORK/omsci_witness_prove")"
  ROW="$(grep '\[SU2_4D\]' "$WORK/su2_out.txt" | tail -n 1)"
  LAT_L="$(printf '%s\n' "$ROW" | sed -n 's/.*L=\([0-9]*\).*/\1/p')"
  BETA_M="$(printf '%s\n' "$ROW" | sed -n 's/.*beta_m=\([0-9]*\).*/\1/p')"
  TRAJ="$(printf '%s\n' "$ROW" | sed -n 's/.*traj=\([0-9]*\).*/\1/p')"
  PLAQ_U="$(printf '%s\n' "$ROW" | sed -n 's/.*plaq_u=\([-0-9]*\).*/\1/p')"
  APE_C0="$(printf '%s\n' "$ROW" | sed -n 's/.*ape_c0=\([-0-9]*\).*/\1/p')"
  APE_C1="$(printf '%s\n' "$ROW" | sed -n 's/.*ape_c1=\([-0-9]*\).*/\1/p')"
  GAP_LO="$(printf '%s\n' "$ROW" | sed -n 's/.*gap_lo_m=\([0-9]*\).*/\1/p')"
  DIGEST="$(printf '%s\n' "$ROW" | sed -n 's/.*digest=0x\([0-9a-f]*\).*/\1/p')"
  CHAL="$(curl -fsSL --max-time 15 "${WITNESS_URL}/challenge")"
  NONCE="$(printf '%s\n' "$CHAL" | awk '{print $2}')"
  OFF="$(printf '%s\n' "$CHAL" | awk '{print $3}')"
  B0=$(( (OFF / 16777216) % 256 ))
  B1=$(( (OFF / 65536) % 256 ))
  B2=$(( (OFF / 256) % 256 ))
  B3=$(( OFF % 256 ))
  O0="$(printf '%03o' "$B0")"
  O1="$(printf '%03o' "$B1")"
  O2="$(printf '%03o' "$B2")"
  O3="$(printf '%03o' "$B3")"
  PROOF="$({ printf 'PRV1%s%s' "$NONCE" "$NODE_ID"; printf "\\${O0}\\${O1}\\${O2}\\${O3}"; cat "$WORK/all_capsules.bin"; } | "$WORK/omsci_witness_prove")"
  RESP="$(curl -fsSL --max-time 15 -X POST \
    -H "Content-Type: application/x-www-form-urlencoded" \
    --data "node_id=${NODE_ID}&os_arch=${OS_ARCH}&lat_l=${LAT_L}&beta_m=${BETA_M}&traj=${TRAJ}&plaq_u=${PLAQ_U}&ape_c0=${APE_C0}&ape_c1=${APE_C1}&gap_lo_m=${GAP_LO}&digest=${DIGEST}&nonce=${NONCE}&proof=${PROOF}" \
    "$COLLIDER_URL")"
  echo "COLLIDER_SHARD_SUBMIT_PASS url=$COLLIDER_URL L=$LAT_L beta_m=$BETA_M digest=0x$DIGEST resp=$RESP"
fi
