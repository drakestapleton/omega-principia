#!/bin/sh
set -eu
: "${OMC:=$HOME/.local/bin/omc}"
export OMC
exec python3 "$(dirname "$0")/adaptive_collider/checks.py" "$@"
