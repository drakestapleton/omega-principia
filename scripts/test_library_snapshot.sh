#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# Exercise the production readers without starting a site build or a network client.
set -euo pipefail
unset GIT_DIR GIT_WORK_TREE GIT_INDEX_FILE GIT_COMMON_DIR
script="$(cd "$(dirname "$0")" && pwd)/sync_library_sites.sh"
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

# Keep the Principia library count distinct from the author's public set
# when a refresh fails partway through, even if a partial page exists.
mkdir -p "$WORK/interplane.io"/{content,scripts,tests/fixtures/zenodo}
saved="$WORK/interplane.io/content/papers.snapshot"
fixtures="$WORK/interplane.io/tests/fixtures/zenodo"
cat >"$WORK/interplane.io/scripts/fetch-papers.sh" <<'FETCH'
set -eu
[ "$1" = --save ]
mkdir -p "$2"
echo 'new page' >"$2/response-1.json"
cp "$HOME/live" "$3"
[ -e "$HOME/online" ]
FETCH
cat >"$HOME/previous" <<'SAVED'
orcid 0009-0002-6890-7111
fetched 2026-12-12
records 2
record 10.5281/zenodo.1
record 10.5281/zenodo.2
SAVED
cp "$HOME/previous" "$saved"
sed -e 's/12-12/12-13/' -e 's/records 2/records 3/' "$saved" >"$HOME/live"
echo 'record 10.5281/zenodo.3' >>"$HOME/live"
echo 'old page' >"$fixtures/response-2.json"
LIVE_DOIS=1 TOTAL_PAPERS=1 LATEST_PAPER_NUM=1 TOTAL_LEAN=3 TOTAL_CTRLS=1 VERIFIED_NODES=1
check_author_stats() {
  principia_library_stats
  jq -e --arg head "$PRINCIPIA_HEAD" --argjson authors "$1" '
    .orcid_zenodo_papers == $authors and .source_commit == $head and
    .total_library_papers == 1 and .live_zenodo_dois == 1' "$WORK/library-stats.json" >/dev/null
}
principia_author_snapshot
[ "$FETCHED_DATE" = 2026-12-12 ]
check_author_stats 2
cmp "$saved" "$HOME/previous"
[ -f "$fixtures/response-2.json" ] && [ ! -e "$WORK/zenodo-fx" ] || exit 1
echo "PASS saved author total retained without trusting partial live evidence"
ORCID_PAPERS=
if principia_library_stats; then echo 'Empty author count accepted' >&2; exit 1; fi
for bad in 's/records 2/records 0/' 's/records 2/records 1/' 's/zenodo.2/zenodo.1/' '/^fetched /d' 's/7111/7171/' 's/zenodo.2/zenodo.X/'; do
  sed "$bad" "$HOME/previous" >"$saved"
  if principia_author_snapshot; then echo "Unexpected snapshot acceptance $bad" >&2; exit 1; fi
done
[ ! -e "$WORK/zenodo-fx" ]
echo "PASS zero, mismatched, duplicate, undated, wrong author and malformed snapshots refused"
: >"$saved"
if principia_author_snapshot; then echo 'Empty snapshot accepted' >&2; exit 1; fi
echo "PASS missing author data stops statistics publication"
cp "$HOME/previous" "$saved"
touch "$HOME/online"
principia_author_snapshot
check_author_stats 3
[ "$FETCHED_DATE" = 2026-12-13 ]
cmp "$saved" "$HOME/live"
cmp "$fixtures/response-1.json" "$WORK/zenodo-fx/response-1.json"
[ ! -e "$fixtures/response-2.json" ]
echo "PASS live author total, date, snapshot and fixtures advance together"

# Exercise exactly the host projection for the Interplane Library, without the
# publication or network stages. The two sites have different editorial copy.
project_library() {
  python3 - "$WORK/from-principia" "$WORK/to-interplane" 1 1 7 2 3 4 5 2026-12-17 unused <"$WORK/project-library"
}
sed -n '/^python3 - "\$WORK\/library.html" "\$WORK\/interplane.io"/,/^open(lib_p, "w")/p' "$script" | sed '1d' >"$WORK/project-library"
grep -q '^open(lib_p, "w")' "$WORK/project-library"
mkdir -p "$WORK/to-interplane"/{docs,content/library}
: >"$WORK/to-interplane/docs/CLAIMS.md"
: >"$WORK/to-interplane/content/index.html"
page="$WORK/to-interplane/content/library/index.html"
cat >"$page" <<'PAGE'
title: Interplane catalog
description: Open the published records.
---
<p class="owl-kicker">Research &amp; sources</p>
PAGE
cp "$page" "$WORK/original"
{
  echo '<div class="owl-lib" id="owl-library">'
  echo '<p class="owl-kicker">Source catalog</p>'
  echo '<strong>0 / 1</strong><span>Live Zenodo DOIs</span>'
  for topic in {1..8}; do echo "<section class=\"owl-chamber owl-topic\">$topic</section>"; done
  echo '<article class="owl-card">Sample entry</article></div><footer class="owl-foot">'
} >"$WORK/from-principia"
project_library
head -n 3 "$WORK/original" >"$WORK/front"
head -n 3 "$page" | cmp - "$WORK/front"
grep -Fxq '<p class="owl-kicker">Research &amp; sources</p>' "$page"
grep -Fq '<strong>1 / 1</strong><span>Live Zenodo DOIs (through Paper #7)</span>' "$page"
grep -Fq 'Sample entry' "$page"
cp "$page" "$WORK/first"
project_library
cmp "$WORK/first" "$page"
echo "PASS Interplane copy stays local across two paper refreshes"
reject_library() {
  cp "$page" "$WORK/before"
  if project_library 2>"$WORK/expected-error"; then echo "Damaged Library accepted: $1" >&2; exit 1; fi
  grep -q 'Interplane Library' "$WORK/expected-error"
  cmp "$page" "$WORK/before"
}
for bad in '/^title:/d' 's/^title:.*/title:   /' '/^description:/d' '/^---$/d' '/owl-kicker/d' '/owl-kicker/p' 's/Research .*sources/  /'; do
  sed "$bad" "$WORK/original" >"$page"
  reject_library "site $bad"
done
cp "$WORK/original" "$page"
cp "$WORK/from-principia" "$WORK/catalog"
for bad in '/owl-kicker/d' '/owl-kicker/p' 's/Source catalog/  /'; do
  sed "$bad" "$WORK/catalog" >"$WORK/from-principia"
  reject_library "catalog $bad"
done
echo "PASS damaged metadata and missing, empty or duplicate headings stop the Library write"
