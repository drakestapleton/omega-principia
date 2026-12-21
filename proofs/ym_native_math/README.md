# Native Zero-Axiom Evidentia OMEV02 Yang-Mills Proofs

All proofs in this directory are authored directly in native Evidentia OMEV02 (`.evp`) from an **empty environment** with **zero axioms** (`axiom_mask=0`, `declared_axioms=NONE`) and **zero Lean**.

## Modules (Chained via `BASE`: `01 -> 02 -> 03 -> 04`)

| Module | Source | Decls (cumul.) | Standalone Decls | `slab_merkle_root` | Key Universal Theorems |
|---|---|---:|---:|---|---|
| 01 Algebra Core | `01_algebra_core.evp` | 120 | 120 | `77d813594cd747ebcb44cddf8993717d46e28a9d333fefa583edfd58477b810b` | `Nat`, `Eq`, `Bool`, `False`, `And`, `Or`, `Ex`; `Count.comm/assoc/timesComm/addTimes/timesAdd/timesAssoc/plusLeftCancel/plusRightCancel`; `Le/Lt` order & trichotomy (`Le.total`, `Le.antisym`, `Lt.irrefl`, `Lt.mulPosMonoLeft/Right`, `Le/Lt.mulCancelRight`); cross-multiplied `Rat.le/lt` (`leRefl`, `leTrans`, `ltLeTrans`, `gtOneOfLt`); Euclidean `DivMod.shift/exists/qLeOfLe/unique`. |
| 02 E20 Block-Crossing | `02_e20_block_crossing.evp` | 153 | 153 | `004e47774b95c046ee9e3d2630dfeb95fa1ed06987d4332d9337fb8781dfee58` | `E20.block1dBounds`, `E20.block1dInTwoSet`, `E20.block1dNoThreeDistinct`, `E20.block1dUnconditional` (all `M >= 2`, all `x`); `E20.rect4dLinfLeOne` (4D `L_inf <= 1`); `E20.rect4dCountIn124` (`nu in {1,2,4}`); `E20.rect4dB3Zero` (`nu != 3`, i.e., `b3 = 0` for all `M >= 2`, all coords); `E20.torusBlock1dStepLeOne` (periodic `L = M*K`, `M >= 2, K >= 2`); `E20.m1SharpCounterexample` (`M = 1` gives 3 distinct 1D blocks, `L_inf = 2`, 6 distinct rect blocks). |
| 03 E20 UV Action-Reversal | `03_e20_uv_action_reversal.evp` | 167 | 134 | `e03b4d4da888d02031d4fbe2241cb2049cbb25c194de58f7cfb390bc0879b320` | `UV.hessianOnlyImproves`, `UV.jointStrictReversal`, `UV.jointStrictReversalBoth`, `UV.linearSlopeReversal`, `UV.linearSlopeReversalBoth`, `UV.rationalSlopeReversal` (cross-multiplied over `Q`), `UV.completeOrderReversal` (arbitrary action ladder), `UV.subJointDecomp` (`subJoint = subSos + |c1|*(rf*r + rc*r^2)`), `UV.lhsJointStrictlyBelowSos`, `UV.closureMonotone`, `UV.noReversalWhenGainDominates` (sharp converse when `P <= G`). |
| 04 E18 Separation & Rank | `04_e18_separation_and_rank.evp` | 192 | 145 | `cc84b6c36f7e962c0354e3b40e1f831a4b6234ddb8e401f2971255549842fda7` | `E18.scoreBudgetExact` (`4/3 + 1/24 = 11/8`), `E18.trialCoeffLowerAllI` (all `i >= 2`: `2*i^2/(i^2+1) >= 8/5`), `E18.curvatureCancelFactor` (all `g0, j > 0`: cancellation to `1/16`), `E18.newTestRatioExact` (`128/115`), `E18.newTestLowerBoundAll` (universal monotonicity `I > 1`), `E18.newTestGainAllD` (`13/(115*d) > 0`), `E18.oldCostDerivation` (`56/53`), `E18.oldDoubledFailsAllSmallE` (all `56*en < 3*ed`), `E18.separationOrdering` (`1 < 56/53 < 128/115`), `E18.harmonicExactParams`, `E18.rankNullityLowerBound`, `E18.fourTargetsTwoFieldsNullityGe2`, `E18.projectionCapNoImprovement`, `AbGroup.cancel3`, `E18.kernelCramerOrthogonal` (`C^T u = 0` over any commutative ring), `E18.kernel2DLinIndep` (`dim ker(C^T) >= 2` over any integral domain with `det(C[0..1]) != 0`), `E18.kernel2DNonVacuousF2` (`F_2` consistency witness). |
| **Unified Library** | `ym_native_math.omev2` | **192 (142 thms)** | **192** | **`94fe793e0f81c232f5623ae5c542e50e994c12f56b2fb03880bf35715a8a467f`** | `payload_sha256=73890c1973f321853d8a18153e9e8319f8f90c9928832a9f5384b26d0a2777a5`, `sha256=e3211ee10e7f992253e565748930797627ca849cf9b31256aef473ed771319e6` (`1,326,892 B`). |

## Negative Controls (`neg/`, all rejected identically on Mac ARM64 & Spark AArch64)

1. `neg/neg1_block_m1_b3_zero.evp` (missing `M >= 2` hypothesis at `M = 1`): `kernel_rc=76`
2. `neg/neg2_block_m1_linf_one.evp` (false `Close1 0 2` at `M = 1`): `kernel_rc=76`
3. `neg/neg3_uv_reversal_no_dominance.evp` (missing `G < P` dominance hypothesis): `kernel_rc=76`
4. `neg/neg4_e18_separation_inverted.evp` (inverted `56/53 < 1`): `kernel_rc=76`
5. `neg/neg5_e18_kernel_zero_dim.evp` (2 fields on 4 probes claiming nullity 0): `kernel_rc=76`
6. `neg/neg6_circular_reprove.evp` (circular self-reprove of `E20.block1dNoThreeDistinct`): `kernel_rc=75`
7. 1-byte slab tamper on `ym_native_math.omev2`: `kernel_rc=74`

## Reproduce

```sh
rm -f 01_algebra_core.omev2 s2.omev2 s3.omev2 ym_native_math.omev2
evidentia_store author 01_algebra_core.evp 01_algebra_core.omev2
evidentia_store author 02_e20_block_crossing.evp s2.omev2 01_algebra_core.omev2
evidentia_store author 03_e20_uv_action_reversal.evp s3.omev2 s2.omev2
evidentia_store author 04_e18_separation_and_rank.evp ym_native_math.omev2 s3.omev2
env PATH=/usr/bin:/bin evidentia_kernel_v2 --verify-v2 ym_native_math.omev2 --no-axioms
```
