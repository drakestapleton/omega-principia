# Layer 3 Blind Specification — Clock-Free Relative-Rate Calibration & Breakdown

## Physical Execution Protocol (`spark-b87b` ARM64 Grace Cores)

1. **Two Independent Processes**:
   - **Process A** is pinned via `cpuset` to Grace core 2 and runs an independent integer register-mix loop, incrementing its committed update counter `count_A` by 1 per completed iteration while `gate == 1`.
   - **Process B** is pinned via `cpuset` to Grace core 3 and runs a distinct integer register-mix loop, incrementing its committed update counter `count_B` by 1 per completed iteration while `gate == 1`.
2. **Shared Boundary Protocol (Zero Clocks)**:
   - Parent and children share an anonymous `memfd` mapping (`MAP_SHARED`).
   - For each interval, both children signal readiness at the starting gate (`gate == 0`). Parent atomically opens the gate (`gate = 1`, `START`), executes a pure integer boundary-work loop spanning `~20x` dynamic range across intervals, and closes the gate (`gate = 2`, `STOP`).
   - Both children commit their completed counts `(count_A, count_B)` after observing `STOP`.
   - **Zero timestamps, zero wall-clock calls (`monons`/`realns`), and zero scheduler-prescribed ratios** exist anywhere in the harness.

## Provided Blind Datasets

- `train_3A.tsv` (`interval_id\tcount_A\tcount_B`, 16 rows `tr3a_00..tr3a_15`): nominal workload intervals across `~20x` dynamic range.
- `heldout_3A_A_only.tsv` (`interval_id\tcount_A`, 16 rows `ho3a_00..ho3a_15`): held-out nominal intervals (`count_B` hidden in private vault).
- `heldout_3B_shift_A_only.tsv` (`interval_id\tcount_A`, 12 rows `ho3b_00..ho3b_11`): held-out regime-shift intervals where Process B's internal workload changes without notification (`count_B` hidden in private vault).
