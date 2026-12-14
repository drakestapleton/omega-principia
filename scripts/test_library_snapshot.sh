#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# Exercise the production readers without starting a site build or a network client.
set -euo pipefail
unset GIT_DIR GIT_WORK_TREE GIT_INDEX_FILE GIT_COMMON_DIR
script="$(dirname "$0")/sync_library_sites.sh"
sandbox="$(mktemp -d "${TMPDIR:-/tmp}/principia-mirror.XXXXXXXX")"
trap 'rm -rf "$sandbox"' EXIT
export HOME="$sandbox"
export GIT_CONFIG_NOSYSTEM=1
export PRINCIPIA_GIT="$HOME/git/omega-principia.git"
export WORK="$HOME/build" DIRTY="$HOME/dirty"
export store="$HOME/interplane-store-owner"
export project="$store/projects/omega-principia"
mkdir -p "$HOME/git" "$HOME/.local/lib/bazinga-git" "$project/records" "$WORK"
sed -n '/^principia_head() {/,/^run_sync_once() {/p' "$script" | sed '$d' >"$HOME/readers"
. "$HOME/readers"
ssh() {
  [ ! -e "$HOME/offline" ] || return 255
  cat "$HOME/hub"
}
git init -b main -q "$HOME/src"
cd "$HOME/src"
git config user.name "Fixture"
git config user.email "fixture@example.invalid"
mkdir docs paper
cat >verify_node.sh <<'LIST'
CAPSULES="
$ROOT/paper/a.omp
$ROOT/paper/b.omp
"
LIST
for value in before after; do
  for file in library.json index.html owl-library.css owl-search.js; do
    printf '%s %s\n' "$value" "$file" >"docs/$file"
  done
  printf '%s-A' "$value" >paper/a.omp
  printf '%s-B' "$value" >paper/b.omp
  git add docs verify_node.sh paper
  git commit -qm "$value"
done
git clone -q --bare . "$PRINCIPIA_GIT"
git clone -q --bare . "$project/repo.git"
old="$(git rev-parse HEAD^)"
new="$(git rev-parse HEAD)"
git --git-dir="$PRINCIPIA_GIT" update-ref refs/heads/main "$old" "$new"
principia_snapshot
git --git-dir="$PRINCIPIA_GIT" update-ref refs/heads/main "$new" "$old"
principia_canon
[ "$PRINCIPIA_HEAD" = "$old" ]
[ "$(cat "$WORK/library.html")" = 'before index.html' ]
[ "$(cat "$WORK/omp_canon.bin")" = 'before-Abefore-B' ]
principia_snapshot
principia_canon
[ "$(cat "$WORK/omp_canon.bin")" = 'after-Aafter-B' ]
for input in library.json owl-library.css owl-search.js; do cmp "$WORK/$input" "docs/$input"; done
echo "PASS immutable library and capsule inputs"
printf 'public fixture\n' >"$project/records/1"
id="$(sha256sum "$project/records/1" | cut -d' ' -f1)"
make_row() { printf 'omega-principia\t%s\tmain\t%s\tpublic\n' "$id" "$1"; }
make_row "$old" >"$HOME/stale"
make_row "$new" >"$HOME/current"
new_hub() { printf '%s\n' "$new"; cat "$1" "$2"; }
new_hub "$HOME/current" "$HOME/current" >"$HOME/good"
cp "$HOME/good" "$HOME/hub"
cp "$HOME/stale" "$project/catalog.row"
cp "$HOME/stale" "$store/catalog.tsv"
cat >"$HOME/.local/lib/bazinga-git/sync-forge-store.sh" <<'HELPER'
#!/usr/bin/env bash
set -eu
[ "$#" = 1 ] && [ "$1" = omega-principia ] || exit 1
echo "$1" >>"$HOME/calls"
if [ -e "$HOME/noop" ]; then exit 0; fi
if [ -e "$HOME/move" ]; then
  git --git-dir="$PRINCIPIA_GIT" update-ref refs/heads/main "$(cat "$HOME/move")"
  exit 0
fi
cp "$HOME/current" "$project/catalog.row"
cp "$HOME/current" "$store/catalog.tsv"
cp "$HOME/good" "$HOME/hub"
HELPER
chmod +x "$HOME/.local/lib/bazinga-git/sync-forge-store.sh"
reconcile_principia_forge
cmp "$HOME/current" "$store/catalog.tsv"
cmp "$HOME/current" "$project/catalog.row"
reconcile_principia_forge
[ "$(wc -l <"$HOME/calls")" -eq 1 ]
new_hub "$HOME/current" "$HOME/stale" >"$HOME/hub"
reconcile_principia_forge
[ "$(wc -l <"$HOME/calls")" -eq 2 ]
cmp "$HOME/hub" "$HOME/good"
echo "PASS local and hub drift with current bare refs, then no redundant refresh"
reject() {
  if reconcile_principia_forge; then echo "Unexpected success in $1" >&2; exit 1; fi
}
touch "$HOME/offline"
reject offline
rm "$HOME/offline"
sed 's/public$/private/' "$HOME/current" >"$store/catalog.tsv"
reject visibility
cp "$HOME/current" "$store/catalog.tsv"
sed 's/public$/private/' "$HOME/good" >"$HOME/hub"
reject hub_visibility
cat "$HOME/good" "$HOME/current" >"$HOME/hub"
reject duplicate_hub
[ "$(wc -l <"$HOME/calls")" -eq 2 ]
new_hub "$HOME/stale" "$HOME/current" >"$HOME/hub"
touch "$HOME/noop"
reject no_repair
[ "$(wc -l <"$HOME/calls")" -eq 3 ]
echo "PASS offline, nonpublic, duplicate and ineffective refresh rejected"
rm "$HOME/noop"
printf '%s\n' "$old" >"$HOME/move"
[ ! -e "$DIRTY" ]
reconcile_principia_forge
[ -f "$DIRTY" ]
[ "$(wc -l <"$HOME/calls")" -eq 4 ]
echo "PASS source changed during refresh queued a new snapshot"
