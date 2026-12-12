#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
set -eu
export LC_ALL=C
cd "$(dirname "$0")"
case "${1:-all}" in all|unpack) ;; *) echo 'Usage: sh reproduce.sh [all|unpack]' >&2; exit 2 ;; esac
sha256sum --strict -c ARTIFACTS.sha256
mkdir replication
# Read just the named parts in manifest order. No other files in this directory are inputs.
for part in $(awk '/  omega-study[.]tar[.]zst[.][0-9][0-9]$/ {print $2}' ARTIFACTS.sha256); do cat "$part"; done | zstd -dc | tar -xf - -C replication
(cd replication && sha256sum --strict --quiet -c KIT.sha256)
for part in $(awk '/  student[.]ck5[.]zst[.][0-9][0-9]$/ {print $2}' ARTIFACTS.sha256); do cat "$part"; done | zstd -dc >replication/data/student.ck5
cd replication
sha256sum --strict -c expected/ck5.sha
if [ "${1:-all}" = all ]; then sh all.sh; fi
