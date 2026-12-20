# E11 replay

This is a host CPU experiment. The observations are archived. Fresh lattice generation, GPU qualification, OM-3 and OM-4 publication contracts and the five-node publication pipeline are NOT_RUN. E11 has no publication capsule.

## Commands

From the repository root the original SU(2) shard is a routing check only. The three focused historical gates use separate studies. Logs are shard.txt, link.txt, windows.txt and windings.txt under logs. Each returned 0. The aggregate yang-series gate is NOT_RUN because verify_node.sh lines 893 and 894 regenerate theorem declarations in the archived SU3VolumeRows format, outside the native OMEV02 workflow. No historical proof was edited.

```sh
timeout 35 sh run_collider.sh --shard 1 0 1
timeout 35 sh gate.sh --ym-link
timeout 35 sh gate.sh --ym-windows
timeout 35 sh gate.sh --ym-windings
cd experiments/ym_cross_scale_e11
shasum -a 256 -c SHA256SUMS.txt
out=$(mktemp -d)
timeout 10 omega-inspector scan cross_scale.om --strict --json
```

On Apple Silicon use the Mac compiler, target and ad hoc signature. Run with stdin closed. The archived E8 arithmetic was also rebuilt and matched its prior Mac output.

```sh
{ printf 'target a64macos\n'; cat cross_scale.om; } | timeout 10 ~/.local/bin/omc > "$out/unit"
chmod +x "$out/unit"
codesign -fs - "$out/unit"
{ printf 'target a64macos\n'; cat ../ym_wave_20261217/e8_hankel_mm_spectral_exclusion/*cert.om; } | timeout 10 ~/.local/bin/omc > "$out/e8"
chmod +x "$out/e8"
codesign -fs - "$out/e8"
timeout 10 "$out/e8" </dev/null > "$out/e8.txt"
cmp "$out/e8.txt" logs/e8.txt
```

On AArch64 Linux instead compile with the pinned compiler.

```sh
timeout 10 ~/.local/bin/omc < cross_scale.om > "$out/unit"
chmod +x "$out/unit"
```

Run on either CPU. X tests a model putting 0.025 in the near-zero band at the same fast mass as the short-window candidate. Its error upper estimate exceeds the allowed radius. The analytic cap independently rules out this weight. Z is malformed. Expected statuses are 0, 79 and 78 respectively.

```sh
timeout 15 "$out/unit" </dev/null > "$out/host.txt"
cmp "$out/host.txt" logs/host.txt
printf X | timeout 10 "$out/unit"
printf Z | timeout 10 "$out/unit"
```

The proof starts from empty. The encoder is not the verifier. Recreate the bytes and compare the entire theorem goal list and kernel root.

```sh
timeout 12 evidentia_store author CrossScale.evp "$out/proof"
cmp "$out/proof" CrossScale.omev2
timeout 12 evidentia_store goals "$out/proof" > "$out/goals"
cmp "$out/goals" CrossScale.goals.txt
timeout 20 evidentia_kernel_v2 --verify-v2 "$out/proof" --no-axioms --require-root 91f338c52d05778e48598b8f6c3983fc939da5431206223354f86e42470b86bc
```

Repeat the next two commands with c set to circular, gram and zero. The encoder accepted the three broken controls. Kernel rejection statuses were 75, 76 and 76. Damage to the first byte of a private copy returned 74.

```sh
c=circular
timeout 12 evidentia_store author "controls/$c.evp" "$out/$c" CrossScale.omev2
timeout 12 evidentia_kernel_v2 --verify-v2 "$out/$c" --no-axioms
cp CrossScale.omev2 "$out/corrupt"
printf '\000' | dd of="$out/corrupt" bs=1 count=1 conv=notrunc
timeout 12 evidentia_kernel_v2 --verify-v2 "$out/corrupt" --no-axioms
```

## Correspondence

The natural numbers, equality and arithmetic are from omega-evidentia 5dffb6c66a777f6517713e9b56a49b86452cabbc, specs/native/induction.evp and arithmetic.evp. The cancellation and contradiction definitions come from the E8 proof. All dependencies are embedded. The kernel checked 40 declarations from empty with no axioms on each CPU. Mac and Linux independently encoded identical bytes. See CrossScale.goals.txt, logs/kernel.txt and logs/linux.txt.

* E11.gram checks the polynomial identity behind the two-atom Gram determinant ab(x-y)^2, with terms moved across equality. Here x and y denote transfer values. The natural-number polynomial identity has the same expansion over reals.
* E11.regroup and E11.positive supply the arithmetic for E11.rejectExcess. For positive integer margin D, integer cap c and any natural t, no nonnegative slack can make D(c+1+t)+slack = Dc. In dual, margin is a lower endpoint in nano units, budget an upper endpoint in squared nano units, and cap the upward-rounded quotient. The theorem applies to the integer comparison after clearing denominators.
* The formal result does not prove the analytic tangent inequality, the real integral, monotonicity, the continuum claim, correspondence of the executable to the formulas, or any measured row. Those steps are separate from the checked algebra. Tool hashes identify the installed binaries. No rebuild of the verifier from a compiler pin is claimed.

## Numerical review

The only variable runtime input is the control byte. Observations and scales are literal transcriptions. The closed intervals for normalized readings use integer division rounded down and one extra nano above it. The maximum error uses both opposite endpoints. Every reported fit is rechecked against every active observation. No limit is inferred from a failed scan.

The atom routine evaluates exp(-y) with 0 <= y <= 1/2 using the alternating degree-14 Taylor polynomial. The omitted term is bounded by (1/2)^15 / 15!, below one nano. Horner subtraction swaps lower and upper product endpoints. Subtract one nano from the polynomial lower bound before four or six outward squarings. The periodic denominator is strictly positive. The slow band uses endpoint monotonicity. All products fit unsigned 64-bit words for the given fixed inputs. In particular the Horner divisor is at most 14 times 1e9, normalized kernel sums before division are at most 2 times 1e18, and the coefficients in dual use the intermediate division before multiplying by 1e9. Changing inputs requires renewed range checks.

The short search scans fast masses 3.7 to 5.8 at spacing 0.0001 and refines locally by 0.000001. The extended two-atom scan runs from 3.8 to 4.7 by 0.0002. The three-component scan runs from 3.98 to 4.5 by 0.0005, with 0 to 200 parts per thousand of the remainder at mass 2. The reported weights maximize the retained candidates only. The short-window upper bounds are independent of search completeness.

The slot probe matched Linux MCP and direct compilation with executable SHA-256 06a8f76e35104a8d93183554d68cc82154987a3c627708b78542812693cedc24 and status 0. The malformed probe failed compilation with code 9. E11 MCP compilation and execution matched the harness PIN, direct Linux binary and both host outputs. See logs/toolchain.txt for identities.
