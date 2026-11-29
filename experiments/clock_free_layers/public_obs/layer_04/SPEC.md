# Layer 4 Blind Specification — Transitive Rate Composition & Bridge-Contention Cancellation

## Physical Execution Protocol (`spark-b87b` ARM64 Grace Cores)

1. **Three Independent Processes**:
   - **Process A** pinned via `cpuset` to Grace core 2 (`K_A` integer register-mix loop)
   - **Process B** pinned via `cpuset` to Grace core 3 (`K_B` distinct integer register-mix loop)
   - **Process C** pinned via `cpuset` to Grace core 4 (`K_C` distinct integer register-mix loop)
   - Parent pinned to Grace core 5 coordinates shared `START`/`STOP` boundaries over `memfd` (`MAP_SHARED`) using pure integer work loops (`short` vs. `long`).
   - **Zero timestamps, zero wall-clock calls, and zero scheduler-prescribed ratios.**
2. **Separate Pairwise Training Runs**:
   - `train_AB.tsv` (12 runs: 6 `short` + 6 `long`, uncontended): logs `(run_id, length_class, count_A, count_B)` ONLY.
   - `train_BC.tsv` (12 completely separate runs: 6 `short` + 6 `long`, uncontended): logs `(run_id, length_class, count_B, count_C)` ONLY.
   - Pair `(A, C)` is NEVER observed together in training!
3. **Held-Out Regimes**:
   - `heldout_clean_A.tsv` (12 runs: 6 `short` + 6 `long`, uncontended): `(run_id, length_class, count_A)` only; true `(count_B, count_C)` sealed in private vault.
   - `heldout_B_contended_A.tsv` (12 runs: 6 `short` + 6 `long`): a CPU-burning contender process is pinned to **core 3 alongside Process B** while A (core 2) and C (core 4) remain uncontended. `(run_id, length_class, count_A)` only; true `(count_B, count_C)` sealed in private vault.
   - `train_Bcont_AB.tsv` (8 runs: 4 `short` + 4 `long`) and `train_Bcont_BC.tsv` (8 separate runs: 4 `short` + 4 `long`): separate pairwise calibrations under the same core-3 contention on Process B, allowing stationary-contention cancellation (`r_{C|A} = r_{C|B} * r_{B|A}`) to be tested directly against uncontended pairwise calibration.
