#!/bin/sh
set -eu
root=$(CDPATH='' cd -- "$(dirname "$0")/../.." && pwd)
dest=${1:?build directory required}
mkdir -p "$dest"
dest=$(cd "$dest" && pwd)
cd "$root"
omc=${OMC:-$HOME/.local/bin/omc}
case $(uname -sm) in
  'Darwin arm64') target=a64macos; expected=68a590c37dfb1ec37a183f0032e02db1570db299266f574f65556edfc70feb9c ;;
  'Linux aarch64') target=; expected=34d611ca0415eab1728d3234911d90e74af17ba9ab0c581d559f48274d7ca6d3 ;;
  *) echo "unsupported host" >&2; exit 2 ;;
esac
if command -v sha256sum >/dev/null; then
    actual=$(sha256sum "$omc" | cut -d' ' -f1)
else
    actual=$(shasum -a 256 "$omc" | cut -d' ' -f1)
fi
[ "$actual" = "$expected" ] || { echo "unregistered compiler $actual" >&2; exit 2; }
build() {
    name=$1
    shift
    { if [ -n "$target" ]; then echo "target $target"; fi
      echo om2
      cat "$@"
    } > "$dest/$name.om"
    "$omc" < "$dest/$name.om" > "$dest/$name.tmp"
    chmod +x "$dest/$name.tmp"
    if [ -n "$target" ]; then codesign -s - -i "adaptive.$name" -f "$dest/$name.tmp" 2>/dev/null; fi
    mv "$dest/$name.tmp" "$dest/$name"
}
wire=src/omsci_adaptive_wire.om
rules=experiments/adaptive_collider/rules
for body in "$rules"/*.om; do
    name=$(basename "$body" .om)
    build "$name" "$wire" src/omsci_poset_features.om "$body" src/omsci_adaptive_main.om
done
for name in oracle reference; do
    build "$name" "$wire" "src/omsci_poset_$name.om" src/omsci_adaptive_main.om
done
build controller scripts/adaptive_collider/controller_mode.om src/omsci_adaptive_collider.om
build score src/omsci_adaptive_score.om src/omsci_adaptive_collider.om
for name in extensions balance; do
    build "$name" "$wire" src/omsci_poset_features.om "scripts/adaptive_collider/$name.om" scripts/adaptive_collider/observable_main.om
done
