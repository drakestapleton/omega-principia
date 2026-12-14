# Add the zero contributions with SM121 Tensor Cores

The first test asks how much of [the arithmetic reconstruction](../WAVES.md) survives when its last sum is a matrix operation. The second asks what happens when we reverse the signs of selected groups of zeros. The same Omega program produces all 128 estimates per integer.

**The ordinary sum kept every decision.** It made 167 mistakes across 4,095 integers. The best of 127 altered patterns made 1,031. Its reversals were all in the upper half of the frequencies. Each change was specified by a row of one fixed matrix. The arithmetic labels were available from the earlier experiment. This is a replication and a sensitivity test on that range.

The offline replay carries `verdict=NOT_RUN` for hardware. It interprets the exact kernel bytes on both hosts. A separate hardware result requires a live device receipt.

## From frequencies to a matrix

[tcZeta.om](tcZeta.om) reads the earlier [locally generated heights](../evidence/waves/search.tsv), in order. It forms the endpoint differences of each conjugate pair and applies the average over the last 8,192 cutoffs by direct weights. The host uses seeded Omega and binary64 for that work. The first 8,192 pairs receive full weight. At index $j$ from 8,193 through 16,384 the weight is $(16385-j)/8192$.

Group the contributions in order into 128 blocks of 128 pairs. Include the smooth background once in block zero. Round the blocks to integer millionths of a natural log unit. The output at row $m$ for a column $b$ is

$$
y_m=\sum_{k=0}^{127}(-1)^{\operatorname{popcount}(m\mathbin{\&}k)} b_k.
$$

The exponent counts the one-bits common to the two indices. Row zero adds all the blocks. Each other row reverses 64 signs, always keeping block zero. Row 64 reverses the contribution from the upper 8,192 pairs. The index 64 is also the first minimizer among altered rows by absolute error on each interval.

[The jump table](evidence/jumps.tsv) gives the integer, row-zero estimate, earlier double-precision estimate, absolute difference, prime base or zero, and the exact arithmetic target rounded to billionths. All continuous values use billionths, including the row-zero estimates which are multiples of 1,000.

| Range | Original false alarms | Original misses | Row 64 false alarms | Row 64 misses |
| --- | ---: | ---: | ---: | ---: |
| 2 through 2,048 | 0 | 0 | 191 | 0 |
| 2,049 through 4,096 | 167 | 0 | 838 | 2 |
| Combined | 167 | 0 | 1,029 | 2 |

[All scores](evidence/scores.tsv) use the fields range, row, true positives, false positives, false negatives, true negatives, sum of absolute errors, maximum absolute error, its first location, maximum drift from the earlier estimate, and its first location. Range 0 is the first interval, 1 is the extension and 2 combines them. The last two fields apply only to row zero. The threshold is strictly greater than 346,573,590 billionths. No alternative tied or beat row zero on either total mistakes or absolute error in any range. Reshaping the sum and rounding changed the reference by at most 15,179 billionths, at 3,729. The program rejects a difference over 64,001 billionths or any change of decision at row zero.

## The instruction stream

[tcEmit.om](tcEmit.om) writes a fixed 1,792-byte SM121 kernel. Its SHA-256 is `4ccc9d00c9b7773fcdd146fbce8de2536d15f2ea684d6d480677925ac6593068`. See [the decoded instructions](evidence/instructions.txt). All eight multiply-accumulates per warp are `HMMA.16816.F32.BF16`. The integer instructions calculate addresses. The host emits the machine words directly in Omega.

A batch contains 144 columns. Each input lies between −16,777,215 and +16,777,215. Omega splits its absolute value into three base-256 digits and applies its sign to each. Digits and the signs in the first matrix fit BF16 exactly. Each partial dot product has magnitude at most $128\cdot255=32640$, within the range of exact FP32 integers. The planes recombine with weights 1, 256 and 65,536. The checker requires the FP32 representation of every signed sum to agree bit for bit with the integer butterfly.

Each block uses one 32-lane warp to produce a tile of 16 rows by eight columns, advancing 16 terms at a time for eight steps. A batch has 432 blocks, 143,360 packed input bytes and a 221,184-byte return. The 29 batches cover 4,095 integers. All 81 spare columns in the last one must come back zero. The code checks for overlapping and missing result slots.

- [matrix.om](matrix.om) contains the shared packing, exact code validator and result check. [dry.om](dry.om) adds a bounded interpreter for the single fixed kernel. [launch.om](launch.om) instead adds the Linux worker client. The two assembled programs are distinct. Only the latter can access a live queue.
- [tcPacket.om](tcPacket.om) reproduces the v6 validation and launch descriptor rules using synthetic addresses and ordinary private memory.
- [The basis fixture](examples/basis.tsv) contains [eight seven-bit examples](../examples/seven.tsv), eight rows from the [short test](../evidence/waves/short-errors.tsv) and 128 unit vectors. Rows 9 through 12 give bit 4 of the disagreement masks at integers 1 through 512 in four successive chunks. Rows 13 through 16 give bit 5 in the same order. The mask at 1 is zero by convention. The unit vectors exercise every column of the matrix.
- Instruction and protocol references include `omega-drv dc3da5d1` (`src/omdrv_emit_sm121.om`), the Omega Gram verifier at `omega-principia 1c989c84` (`experiments/frontier_8h_quantum/om/quantum_gb10_hmma_gram.om`), `omega-gpu-vfio f67b5209` (`src/vfio_compute_v6.om`) and the [documented matrix fragment layout](https://docs.nvidia.com/cuda/parallel-thread-execution/index.html#warp-level-matrix-fragment-mma-16816-float).

## Replay without hardware

Build the [parent programs](../README.md#run-it) first. Run the following inside this directory.

```sh
# Apple Silicon
make mac
make check

# Linux ARM64
make linux OMC=/path/to/seed/out/omc
make check-linux LIMIT="timeout 60"
```

The Makefile contains no live submission target. The Linux check verifies that the client rejects an unarmed invocation before opening shared memory. The [Apple build](evidence/AppleBuild.txt) and [Linux build](evidence/LinuxBuild.txt) record the two compilers and every assembled unit. Both use the [parent toolchain](../EVIDENCE.md). [Strict inspection](evidence/Inspector.txt) covers all five units. [Apple replay](evidence/AppleReplay.txt) and [Linux replay](evidence/LinuxReplay.txt) contain the input, frame, raw response and result hashes for all 30 test batches. The dry evaluation checks the fragment mapping against the decoded offsets. The reference transform and inverse use the independent parent program. The altered-instruction test discards the final accumulator. Other controls damage operand bounds, framing, a response byte, a height, a row number, a sum and the last padding slot.

### Independent checks

[TensorCheck.lean](proofs/TensorCheck.lean) proves signed decomposition, bounded sums, recombination, a left inverse for every output position, a conditional rounding bound and threshold stability at the measured reference margin. With the [absolute Lean path from the parent](../EVIDENCE.md#independent-proof-replay), run `make proof`. [Nine axiom reports](evidence/TensorCheck.txt) · [Replay](evidence/ProofReplay.txt) · [False statements](proofs/BrokenTensor.lean) · [Rejections](evidence/BrokenTensor.txt).

The [native proof](proofs/Digit.evp) verifies the additive identity for three natural components at any base. Apply it separately to positive and negative parts. Use the [parent Evidentia installation](../EVIDENCE.md#native-certificate-replay) and run `make certify EV="$EV" EV_BIN="$EV_BIN"`. The [42-declaration certificate](proofs/Digit.omev2) has no axioms. Its root is `745bbaaa959d395bf4b68ffd1e95e059885cc2528b649af6723e9269653c0f9b`. [Apple](evidence/AppleCertificate.txt) and [Linux](evidence/LinuxCertificate.txt) also rejected the [dropped-high-digit claim](proofs/Lost.evp) with exit 76. These proofs concern mathematical models. The compiler, floating-point endpoint evaluation and hardware are checked by execution where indicated.

Drake Stapleton requested direct SM121 use. OpenAI Codex wrote the experiment, checks and report using the existing Omega code cited above.

<details>
<summary>Verification of the local mathematics</summary>

```text
sorry_count=0
native_decide_count=0
axioms=[propext, Classical.choice, Quot.sound]
negative control rejected (BrokenTensor.lean, exit 1)
```

[Proof logs and scope](../EVIDENCE.md)
</details>
