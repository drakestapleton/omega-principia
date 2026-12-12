#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# Fetch the exact 37 model and study parts named by this checkout.
set -eu
cd "$(dirname "$0")"
case "${1:-all}" in unpack|all|download) ;; *) echo 'Usage: sh fetch.sh [all|unpack|download]' >&2; exit 2 ;; esac
base=https://zenodo.org/records/25128869/files
dir=omega-coder-25128869
mkdir -p "$dir"
cp ARTIFACTS.sha256 reproduce.sh "$dir/"
cd "$dir"
while read -r sha part; do
  case "$part" in omega-study.tar.zst.[0-9][0-9]|student.ck5.zst.[0-9][0-9]) ;; *) exit 2 ;; esac
  if test -f "$part" && printf '%s  %s\n' "$sha" "$part" | sha256sum -c --quiet -; then continue; fi
  echo "Downloading $part"
  curl -fLsS --retry 6 --connect-timeout 30 "$base/$part?download=1" -o "$part.tmp" </dev/null
  printf '%s  %s\n' "$sha" "$part.tmp" | sha256sum -c -
  mv "$part.tmp" "$part"
done <ARTIFACTS.sha256
sha256sum --strict --quiet -c ARTIFACTS.sha256
if test "${1:-all}" != download; then sh reproduce.sh "${1:-all}"; fi
