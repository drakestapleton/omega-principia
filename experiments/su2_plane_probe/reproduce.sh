#!/bin/sh
set -eu
cd "$(dirname "$0")"
version=$(lean --version)
case "$version" in
  *"version 4.36.0,"*) ;;
  *) echo "Expected repository toolchain Lean 4.36.0; found $version" >&2; exit 1 ;;
esac
echo "$version"
lean -DwarningAsError=true Checks.lean
echo "PASS Lean geometric, algebraic and continuation checks"
PYTHONOPTIMIZE= PYTHONDONTWRITEBYTECODE=1 python3 verify.py
