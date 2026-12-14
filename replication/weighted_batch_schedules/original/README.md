# Original Wave 3 planner

The public [omega-immortal](https://interplane.io/drakestapleton/omega-immortal) revision `f9a86aa09e94c07d081880ce596b25daeaf9d649` supplied `om/tensor_geom.om`, `proofs/TensorGeomLaw.lean`, LICENSE and NOTICE. The sources here are unchanged. I use only Layer B. The Lean definitions from `rangeFrom` through `serpentineSchedule` and the Omega functions `serpentine_fill` and `serpentine_check_cov` were copied verbatim into the main proof and the new witness. The old proof may be run separately with Lean 4.36.0.

The full upstream program uses the compiler from its own PIN, SHA-256 `6ac2b1e7bd9b37f8800a0199960f9cb8170707d9fc58f51f3f00125a2d070173`. The harness compiler diagnosed a register limit at line 611 in a different routine of that full program. See [the diagnostic](mcp.json). The actual scheduling code compiled at both pins inside the witness. The [Apple Silicon](mac.log) and [Linux](linux.log) checks ran the complete original program. Their outputs after the four identifying hashes agree.

Run the following in this directory, in a POSIX shell such as `sh`. Set OMC to the project compiler on Linux, or the seeded Mac compiler on Apple Silicon.

```sh
set -eu
if test "$(uname -s)" = Darwin; then
  { printf 'target a64macos\n'; cat om/tensor_geom.om; } | "$OMC" > planner
  chmod +x planner
  codesign -s - -f planner
else
  "$OMC" < om/tensor_geom.om > planner
  chmod +x planner
fi
./planner plan-schedule 8 2 17 17 8 3
./planner plan-schedule 8 2 17 1 8 3
./planner plan-schedule 8 2 17 5 1 1
./planner plan-schedule 8 2 17 2 256 1
./planner plan-schedule 8 2 17 16 256 1
./planner plan-schedule 8 2 17 256 16 1
for args in "0 1 1" "5 0 3" "5 8 0" "257 5 1" "256 17 1";do set -- $args; test "$#" = 3; c=0; ./planner plan-schedule 8 2 17 "$@" || c=$?; echo "$* rc=$c";case "$*" in "257 5 1"|"256 17 1") test "$c" = 44;;*) test "$c" = 43;;esac;done
./planner plan-schedule 8 2 17 "0 1 1"
```

In an initial [zsh invocation](invocation-zsh.log) I passed three input fields as one string. The parser took the digits of `"0 1 1"` together and used defaults for missing arguments. The corrected checks above enforce three separate arguments and then reproduce the single-argument case explicitly. It is evidence about the original parser. The new planner rejects spaces. Inputs beyond the allocated buffers are outside the proof of the implementation. A printed length with `all_batches_covered=0` is a rejected run.
