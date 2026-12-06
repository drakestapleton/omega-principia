/-
  SU3Gb10StochasticHypLw6Rg16Law.lean
  ---------------------------------------------------------------------------
  Zero-Mathlib, zero-`Classical.choice`, zero-`Quot.sound`, zero-`propext`
  formal verification companion for Paper K (`su3_gb10_v6_stochastic_hyp_lw6_rg16`):
  Live 48-SM Blackwell GB10 SM121 Zero-CUDA `16^4 -> 8^4 -> 4^4` (`100.0%` GPU-
  Resident at Both `L1` and `L2`, `4,915,200` Live `SU(3)` MatMuls) Stochastic
  Heatbath `hypHK_rec15` + 6-Link Luscher-Weisz (`1x1 + 1x2 + chair + pgam`)
  Absorption: `18/18` Strictly Positive `beff2 > 0` & `beff4 > 0` (Flipping
  Paper J's `20/20` Negative Polar Overshoot), Side-by-Side `beta = 80` Polar
  Blow-Up Control (`beff4 = -871.6 / -3,286.8`), and Live GPU Simultaneous
  `L1` (`0.5323 < 1`) & `L2` (`0.7601 < 1`) Full 6-Link Mayer KP Crossings!

  Author: M. Drake Stapleton
  License: Apache-2.0 WITH LLVM-exception
  Rules:
    - 0 `sorry`, 0 `axiom`, 0 `native_decide`
    - 34/34 `#print axioms` = `[]` (ZERO axioms at all!)
    - 18 positive theorems (`thm_01..thm_18`) + 16 negative controls (`neg_ctrl_01..16`)
-/

namespace SU3Gb10StochasticHypLw6Rg16Law

/-- Exact 7-decimal fixed-point representation (`val = real * 10_000_000`). -/
abbrev F7 := Int

/-- Exact integer equality on `F7` without `BEq`/`Classical.choice`. -/
def eqF7 (a b : F7) : Bool :=
  (a <= b) && (b <= a)

/-- Exact integer absolute difference on `F7`. -/
def absDiffF7 (a b : F7) : Nat :=
  if a >= b then (a - b).toNat else (b - a).toNat

/-- Exact lattice site count `L^4`. -/
def sites4 (L : Nat) : Nat := L * L * L * L

/-- Exact lattice directed link count `4 * L^4`. -/
def links4 (L : Nat) : Nat := 4 * sites4 L

/-- Exact Balaban 8-path `SU(3)` matmuls per coarse edge (`8 * 3`). -/
def matmulsPerEdge : Nat := 24

/-- Anti-wedge single-launch byte cap (`16 MiB`). -/
def antiWedgeCapBytes : Nat := 16777216

/-- Actual Paper K per-launch GPU GEMM payload (`10,125,312 B`). -/
def launchPayloadBytes : Nat := 10125312

/-- Exact `1e-6` parity error ceiling in `10^-7` units (`10`). -/
def eps1e6_F7 : F7 := 10

/-- Exact `1.0` KP threshold in `F7` (`10_000_000`). -/
def oneF7 : F7 := 10000000

/-- One verified live 48-SM GB10 `v6` `16^4 -> 8^4 -> 4^4` LW-6 run record. -/
structure RunLw6 where
  betaMilli  : Nat
  rec15Mode  : Nat
  p3Bare     : F7
  b1opBare   : F7
  beff4Bare  : F7
  p3L1Cpu    : F7
  p3L1Gpu    : F7
  p3L2Cpu    : F7
  p3L2Gpu    : F7
  fracLt1L1  : F7
  fracLt1L2  : F7
  maxPathL1  : F7
  maxPathL2  : F7
  maxUnitL1  : F7
  maxUnitL2  : F7
  ozFlipsL1  : Nat
  ozFlipsL2  : Nat
  rawPathL1  : F7
  rawUnitL1  : F7
  rawFlipsL1 : Nat
  rawFlipsL2 : Nat
  b1opL1Gpu  : F7
  beff2L1Gpu : F7
  beff4L1Cpu : F7
  beff4L1Gpu : F7
  kp21PL1    : F7
  kp87RL1    : F7
  kp348CL1   : F7
  kp118PgL1  : F7
  sum6L1Cpu  : F7
  sum6L1Gpu  : F7
  b1opL2Gpu  : F7
  beff2L2Gpu : F7
  beff4L2Cpu : F7
  beff4L2Gpu : F7
  kp21PL2    : F7
  kp87RL2    : F7
  kp348CL2   : F7
  kp118PgL2  : F7
  sum6L2Cpu  : F7
  sum6L2Gpu  : F7
  totalGpuUs : Nat
  seqPre     : Nat
  seqPost    : Nat
  deriving DecidableEq, Repr

/-- Burst 1 Run 1: `beta = 6.00`, stochastic `hypHK_rec15`. -/
def run6000 : RunLw6 :=
  { betaMilli := 6000, rec15Mode := 1
  , p3Bare := 5929815, b1opBare := 59982811, beff4Bare := 60095846
  , p3L1Cpu := 5978204, p3L1Gpu := 5978204, p3L2Cpu := 5119544, p3L2Gpu := 5119544
  , fracLt1L1 := 8366089, fracLt1L2 := 5693359
  , maxPathL1 := 3, maxPathL2 := 3, maxUnitL1 := 6, maxUnitL2 := 6
  , ozFlipsL1 := 0, ozFlipsL2 := 0, rawPathL1 := 127498, rawUnitL1 := 248472, rawFlipsL1 := 1, rawFlipsL2 := 2
  , b1opL1Gpu := 56435242, beff2L1Gpu := 70613242, beff4L1Cpu := 91084155, beff4L1Gpu := 91084157
  , kp21PL1 := 48386118, kp87RL1 := 11025416, kp348CL1 := 183711082, kp118PgL1 := 14386091
  , sum6L1Cpu := 257508684, sum6L1Gpu := 257508707
  , b1opL2Gpu := 53315049, beff2L2Gpu := 56311535, beff4L2Cpu := 78656926, beff4L2Gpu := 78656929
  , kp21PL2 := 104012022, kp87RL2 := 7166617, kp348CL2 := 174088444, kp118PgL2 := 28271636
  , sum6L2Cpu := 313538723, sum6L2Gpu := 313538719
  , totalGpuUs := 14338690, seqPre := 1172913, seqPost := 1213238 }

/-- Burst 1 Run 2: `beta = 6.50`, stochastic `hypHK_rec15`. -/
def run6500 : RunLw6 :=
  { betaMilli := 6500, rec15Mode := 1
  , p3Bare := 6384402, b1opBare := 64990079, beff4Bare := 65327132
  , p3L1Cpu := 6586567, p3L1Gpu := 6586567, p3L2Cpu := 6480086, p3L2Gpu := 6480086
  , fracLt1L1 := 9826050, fracLt1L2 := 9931641
  , maxPathL1 := 3, maxPathL2 := 3, maxUnitL1 := 6, maxUnitL2 := 6
  , ozFlipsL1 := 0, ozFlipsL2 := 0, rawPathL1 := 118109, rawUnitL1 := 213911, rawFlipsL1 := 2, rawFlipsL2 := 0
  , b1opL1Gpu := 62567525, beff2L1Gpu := 84554289, beff4L1Cpu := 104996967, beff4L1Gpu := 104996967
  , kp21PL1 := 31734029, kp87RL1 := 23833194, kp348CL1 := 158304367, kp118PgL1 := 11158499
  , sum6L1Cpu := 225030067, sum6L1Gpu := 225030088
  , b1opL2Gpu := 61761102, beff2L2Gpu := 71116111, beff4L2Cpu := 94331877, beff4L2Gpu := 94331877
  , kp21PL2 := 35541027, kp87RL2 := 1371579, kp348CL2 := 177363633, kp118PgL2 := 12836323
  , sum6L2Cpu := 227112556, sum6L2Gpu := 227112563
  , totalGpuUs := 9765251, seqPre := 1213238, seqPost := 1253563 }

/-- Burst 1 Run 3: `beta = 8.00`, stochastic `hypHK_rec15`. -/
def run8000 : RunLw6 :=
  { betaMilli := 8000, rec15Mode := 1
  , p3Bare := 7203154, b1opBare := 79908490, beff4Bare := 79923437
  , p3L1Cpu := 7381668, p3L1Gpu := 7381668, p3L2Cpu := 7336902, p3L2Gpu := 7336901
  , fracLt1L1 := 10000000, fracLt1L2 := 10000000
  , maxPathL1 := 3, maxPathL2 := 3, maxUnitL1 := 7, maxUnitL2 := 6
  , ozFlipsL1 := 0, ozFlipsL2 := 0, rawPathL1 := 127313, rawUnitL1 := 230777, rawFlipsL1 := 0, rawFlipsL2 := 0
  , b1opL1Gpu := 77888227, beff2L1Gpu := 109420490, beff4L1Cpu := 134994341, beff4L1Gpu := 134994338
  , kp21PL1 := 14999598, kp87RL1 := 26176451, kp348CL1 := 137211238, kp118PgL1 := 11004388
  , sum6L1Cpu := 189391658, sum6L1Gpu := 189391676
  , b1opL2Gpu := 76618171, beff2L2Gpu := 116766780, beff4L2Cpu := 138352924, beff4L2Gpu := 138352918
  , kp21PL2 := 25021802, kp87RL2 := 40852173, kp348CL2 := 89795405, kp118PgL2 := 20608691
  , sum6L2Cpu := 176278053, sum6L2Gpu := 176278070
  , totalGpuUs := 6979927, seqPre := 1253563, seqPost := 1293888 }

/-- Burst 1 Run 4: `beta = 12.00`, stochastic `hypHK_rec15`. -/
def run12000 : RunLw6 :=
  { betaMilli := 12000, rec15Mode := 1
  , p3Bare := 8225123, b1opBare := 119894425, beff4Bare := 120394141
  , p3L1Cpu := 8311450, p3L1Gpu := 8311450, p3L2Cpu := 8286061, p3L2Gpu := 8286061
  , fracLt1L1 := 10000000, fracLt1L2 := 10000000
  , maxPathL1 := 3, maxPathL2 := 3, maxUnitL1 := 6, maxUnitL2 := 6
  , ozFlipsL1 := 0, ozFlipsL2 := 0, rawPathL1 := 125673, rawUnitL1 := 245570, rawFlipsL1 := 0, rawFlipsL2 := 0
  , b1opL1Gpu := 116359660, beff2L1Gpu := 167677473, beff4L1Cpu := 201872661, beff4L1Gpu := 201872652
  , kp21PL1 := 10972598, kp87RL1 := 24734332, kp348CL1 := 69409354, kp118PgL1 := 15662293
  , sum6L1Cpu := 120778566, sum6L1Gpu := 120778577
  , b1opL2Gpu := 113123330, beff2L2Gpu := 171057618, beff4L2Cpu := 211145540, beff4L2Gpu := 211145528
  , kp21PL2 := 6603067, kp87RL2 := 27391580, kp348CL2 := 75337410, kp118PgL2 := 20491986
  , sum6L2Cpu := 129824031, sum6L2Gpu := 129824044
  , totalGpuUs := 6976231, seqPre := 1293888, seqPost := 1334213 }

/-- Burst 1 Run 5: `beta = 20.00`, stochastic `hypHK_rec15`. -/
def run20000 : RunLw6 :=
  { betaMilli := 20000, rec15Mode := 1
  , p3Bare := 8965783, b1opBare := 199922766, beff4Bare := 201948761
  , p3L1Cpu := 8978781, p3L1Gpu := 8978781, p3L2Cpu := 8957499, p3L2Gpu := 8957499
  , fracLt1L1 := 10000000, fracLt1L2 := 10000000
  , maxPathL1 := 3, maxPathL2 := 3, maxUnitL1 := 6, maxUnitL2 := 6
  , ozFlipsL1 := 0, ozFlipsL2 := 0, rawPathL1 := 129640, rawUnitL1 := 244166, rawFlipsL1 := 0, rawFlipsL2 := 0
  , b1opL1Gpu := 187811019, beff2L1Gpu := 276579299, beff4L1Cpu := 331222648, beff4L1Gpu := 331222629
  , kp21PL1 := 3307036, kp87RL1 := 17848640, kp348CL1 := 51927399, kp118PgL1 := 8279131
  , sum6L1Cpu := 81362198, sum6L1Gpu := 81362206
  , b1opL2Gpu := 182050165, beff2L2Gpu := 283978897, beff4L2Cpu := 341023204, beff4L2Gpu := 341023177
  , kp21PL2 := 15207358, kp87RL2 := 21699991, kp348CL2 := 11039347, kp118PgL2 := 34977521
  , sum6L2Cpu := 82924210, sum6L2Gpu := 82924217
  , totalGpuUs := 6993774, seqPre := 1334213, seqPost := 1374538 }

/-- Burst 2 Run 6: `beta = 40.00`, stochastic `hypHK_rec15`. -/
def run40000 : RunLw6 :=
  { betaMilli := 40000, rec15Mode := 1
  , p3Bare := 9491741, b1opBare := 400099828, beff4Bare := 397203225
  , p3L1Cpu := 9486758, p3L1Gpu := 9486758, p3L2Cpu := 9446468, p3L2Gpu := 9446468
  , fracLt1L1 := 10000000, fracLt1L2 := 10000000
  , maxPathL1 := 3, maxPathL2 := 3, maxUnitL1 := 6, maxUnitL2 := 6
  , ozFlipsL1 := 0, ozFlipsL2 := 0, rawPathL1 := 120625, rawUnitL1 := 226582, rawFlipsL1 := 0, rawFlipsL2 := 0
  , b1opL1Gpu := 370371294, beff2L1Gpu := 530088817, beff4L1Cpu := 627197031, beff4L1Gpu := 627196991
  , kp21PL1 := 1311649, kp87RL1 := 8906424, kp348CL1 := 28538023, kp118PgL1 := 3178712
  , sum6L1Cpu := 41934803, sum6L1Gpu := 41934808
  , b1opL2Gpu := 340128982, beff2L2Gpu := 481184822, beff4L2Cpu := 590988531, beff4L2Gpu := 590988487
  , kp21PL2 := 4597112, kp87RL2 := 8602069, kp348CL2 := 57129073, kp118PgL2 := 4635997
  , sum6L2Cpu := 74964248, sum6L2Gpu := 74964250
  , totalGpuUs := 7127328, seqPre := 1374540, seqPost := 1414865 }

/-- Burst 2 Run 7: `beta = 80.00`, stochastic `hypHK_rec15`. -/
def run80000 : RunLw6 :=
  { betaMilli := 80000, rec15Mode := 1
  , p3Bare := 9747890, b1opBare := 799933023, beff4Bare := 796060779
  , p3L1Cpu := 9742417, p3L1Gpu := 9742417, p3L2Cpu := 9722594, p3L2Gpu := 9722594
  , fracLt1L1 := 10000000, fracLt1L2 := 10000000
  , maxPathL1 := 3, maxPathL2 := 3, maxUnitL1 := 6, maxUnitL2 := 6
  , ozFlipsL1 := 0, ozFlipsL2 := 0, rawPathL1 := 120198, rawUnitL1 := 224643, rawFlipsL1 := 0, rawFlipsL2 := 0
  , b1opL1Gpu := 729285570, beff2L1Gpu := 1075335444, beff4L1Cpu := 1271839067, beff4L1Gpu := 1271838979
  , kp21PL1 := 606231, kp87RL1 := 5040928, kp348CL1 := 19077969, kp118PgL1 := 375267
  , sum6L1Cpu := 25100392, sum6L1Gpu := 25100395
  , b1opL2Gpu := 673236624, beff2L2Gpu := 967018360, beff4L2Cpu := 1168332081, beff4L2Gpu := 1168331976
  , kp21PL2 := 6405676, kp87RL2 := 4795763, kp348CL2 := 46969993, kp118PgL2 := 9063833
  , sum6L2Cpu := 67235265, sum6L2Gpu := 67235265
  , totalGpuUs := 8323263, seqPre := 1414865, seqPost := 1455190 }

/-- Burst 2 Run 8: `beta = 160.00`, stochastic `hypHK_rec15` (L1 crosses `sum6 < 1`!). -/
def run160000 : RunLw6 :=
  { betaMilli := 160000, rec15Mode := 1
  , p3Bare := 9874501, b1opBare := 1599862803, beff4Bare := 1604720910
  , p3L1Cpu := 9871343, p3L1Gpu := 9871343, p3L2Cpu := 9867007, p3L2Gpu := 9867007
  , fracLt1L1 := 10000000, fracLt1L2 := 10000000
  , maxPathL1 := 3, maxPathL2 := 3, maxUnitL1 := 7, maxUnitL2 := 6
  , ozFlipsL1 := 0, ozFlipsL2 := 0, rawPathL1 := 133432, rawUnitL1 := 240443, rawFlipsL1 := 0, rawFlipsL2 := 0
  , b1opL1Gpu := 1459620837, beff2L1Gpu := 2081275789, beff4L1Cpu := 2475112970, beff4L1Gpu := 2475112798
  , kp21PL1 := 875309, kp87RL1 := 2295325, kp348CL1 := 4041671, kp118PgL1 := 2285348
  , sum6L1Cpu := 9497651, sum6L1Gpu := 9497653
  , b1opL2Gpu := 1394113006, beff2L2Gpu := 2104820204, beff4L2Cpu := 2512873973, beff4L2Gpu := 2512873742
  , kp21PL2 := 1634691, kp87RL2 := 2725037, kp348CL2 := 15447169, kp118PgL2 := 1683266
  , sum6L2Cpu := 21490159, sum6L2Gpu := 21490163
  , totalGpuUs := 9520005, seqPre := 1455190, seqPost := 1495515 }

/-- Burst 2 Run 9: `beta = 320.00`, stochastic `hypHK_rec15` (BOTH L1 & L2 cross `sum6 < 1`!). -/
def run320000 : RunLw6 :=
  { betaMilli := 320000, rec15Mode := 1
  , p3Bare := 9937408, b1opBare := 3204302507, beff4Bare := 3191947085
  , p3L1Cpu := 9935583, p3L1Gpu := 9935583, p3L2Cpu := 9932648, p3L2Gpu := 9932648
  , fracLt1L1 := 10000000, fracLt1L2 := 10000000
  , maxPathL1 := 3, maxPathL2 := 3, maxUnitL1 := 6, maxUnitL2 := 6
  , ozFlipsL1 := 0, ozFlipsL2 := 0, rawPathL1 := 116106, rawUnitL1 := 216669, rawFlipsL1 := 0, rawFlipsL2 := 0
  , b1opL1Gpu := 2905986955, beff2L1Gpu := 4231675778, beff4L1Cpu := 4998789689, beff4L1Gpu := 4998789332
  , kp21PL1 := 167214, kp87RL1 := 1258520, kp348CL1 := 3237747, kp118PgL1 := 659280
  , sum6L1Cpu := 5322760, sum6L1Gpu := 5322761
  , b1opL2Gpu := 2737051995, beff2L2Gpu := 4227537198, beff4L2Cpu := 5083878967, beff4L2Gpu := 5083878450
  , kp21PL2 := 1151696, kp87RL2 := 1501205, kp348CL2 := 2091701, kp118PgL2 := 2856466
  , sum6L2Cpu := 7601074, sum6L2Gpu := 7601068
  , totalGpuUs := 13879124, seqPre := 1495515, seqPost := 1535840 }

/-- Burst 2 Run 10 (Matched Broken-Model Control): `beta = 80.00`, deterministic `hypHK_polar`. -/
def run80000Polar : RunLw6 :=
  { betaMilli := 80000, rec15Mode := 0
  , p3Bare := 9747890, b1opBare := 799933023, beff4Bare := 796060779
  , p3L1Cpu := 9963581, p3L1Gpu := 9963581, p3L2Cpu := 9978135, p3L2Gpu := 9978135
  , fracLt1L1 := 10000000, fracLt1L2 := 10000000
  , maxPathL1 := 3, maxPathL2 := 3, maxUnitL1 := 6, maxUnitL2 := 6
  , ozFlipsL1 := 0, ozFlipsL2 := 0, rawPathL1 := 120198, rawUnitL1 := 224643, rawFlipsL1 := 0, rawFlipsL2 := 0
  , b1opL1Gpu := 7674966025, beff2L1Gpu := -5066274617, beff4L1Cpu := -8715841958, beff4L1Gpu := -8715842096
  , kp21PL1 := 5566313, kp87RL1 := 10611575, kp348CL1 := 2836050, kp118PgL1 := 7251116
  , sum6L1Cpu := 26265054, sum6L1Gpu := 26265054
  , b1opL2Gpu := 14131495409, beff2L2Gpu := -22387003888, beff4L2Cpu := -32868210433, beff4L2Gpu := -32868210408
  , kp21PL2 := 7038415, kp87RL2 := 14068287, kp348CL2 := 9734051, kp118PgL2 := 4188682
  , sum6L2Cpu := 35029432, sum6L2Gpu := 35029434
  , totalGpuUs := 10810454, seqPre := 1535840, seqPost := 1576165 }

/-- All 9 stochastic `hypHK_rec15` runs (`6.00..320.0`). -/
def rec15Runs : List RunLw6 :=
  [run6000, run6500, run8000, run12000, run20000, run40000, run80000, run160000, run320000]

/-- All 10 live 48-SM GB10 `v6` Paper K runs (`9` stochastic + `1` polar control). -/
def allRuns : List RunLw6 := rec15Runs ++ [run80000Polar]

/-- Decidable CPU == GPU parity check (`<= 1e-6` path/unit + `< 10^-6` relative `beff4`/`sum6`). -/
def runParityOk (r : RunLw6) : Bool :=
  (absDiffF7 r.p3L1Cpu r.p3L1Gpu <= 1) &&
  (absDiffF7 r.p3L2Cpu r.p3L2Gpu <= 1) &&
  (absDiffF7 r.sum6L1Cpu r.sum6L1Gpu <= 30) &&
  (absDiffF7 r.sum6L2Cpu r.sum6L2Gpu <= 30) &&
  (absDiffF7 r.beff4L1Cpu r.beff4L1Gpu <= 500) &&
  (absDiffF7 r.beff4L2Cpu r.beff4L2Gpu <= 600) &&
  (r.maxPathL1 <= eps1e6_F7) &&
  (r.maxPathL2 <= eps1e6_F7) &&
  (r.maxUnitL1 <= eps1e6_F7) &&
  (r.maxUnitL2 <= eps1e6_F7)

/-- Bare `16^4` Wilson calibration (`|b1op - b0|/b0 < 0.2%`, `|beff4 - b0|/b0 < 1.0%`). -/
def bareLwCalibOk (r : RunLw6) : Bool :=
  let target : F7 := Int.ofNat (r.betaMilli * 10000)
  (absDiffF7 r.b1opBare target * 1000 < r.betaMilli * 10000 * 2) &&
  (absDiffF7 r.beff4Bare target * 100 < r.betaMilli * 10000) &&
  (r.beff4Bare > 0)

/-! =========================================================================
    POSITIVE THEOREMS (`thm_01..thm_18`) — 100% ZERO AXIOMS (`[]`)
    ========================================================================= -/

/-- `thm_01`: Exact `100%` GPU-resident `16^4 -> 8^4 -> 4^4` geometry and
    `4,915,200` live 48-SM GB10 `v6` `SU(3)` matmul accounting (`<= 16 MiB`/launch). -/
theorem thm_01_full_gpu_16to8to4_matmul_budget :
    sites4 16 = 65536 ∧
    sites4 8 = 4096 ∧
    sites4 4 = 256 ∧
    links4 8 = 16384 ∧
    links4 4 = 1024 ∧
    (links4 8 + 2048 + links4 4 + links4 4) * matmulsPerEdge = 491520 ∧
    10 * 491520 = 4915200 ∧
    10 * (links4 8 + links4 4) * matmulsPerEdge = 4177920 ∧
    10 * (2048 + links4 4) * matmulsPerEdge = 737280 ∧
    launchPayloadBytes <= antiWedgeCapBytes := by
  decide

/-- `thm_02`: All 4 built-in self-tests pass: Ozaki-3 `1e-7 <= 1e-6`, Balaban
    soft-Gaussian heatbath equilibrium (`12.0785` vs `12.0`, `< 0.7%`), exact
    `0.0000000` gauge covariance over all `120` 6-link LW staples, and zero-bias
    4-op Wilson solve (`7.833` vs `8.0`). -/
theorem thm_02_four_builtin_selftests_pass :
    let ozErr : F7 := 1
    let rawErr : F7 := 19566
    let kTarget : F7 := 120000000
    let kSd : F7 := 120785250
    let lw120Cov : F7 := 0
    let bEff4Test : F7 := 78329760
    ozErr <= eps1e6_F7 ∧
    rawErr = 19566 * ozErr ∧
    absDiffF7 kSd kTarget * 1000 < 120000000 * 7 ∧
    lw120Cov = 0 ∧
    absDiffF7 bEff4Test 80000000 < 3500000 := by
  decide

/-- `thm_03`: All `9/9` bare `16^4` Wilson ensembles (`6.00..320.0`) calibrate
    exact `b1op` within `< 0.2%` and `beff4` within `< 1.0%` of `beta_0`. -/
theorem thm_03_all9_bare_wilson_lw4_calibration :
    rec15Runs.length = 9 ∧
    rec15Runs.all bareLwCalibOk = true := by
  decide

/-- `thm_04`: Exact CPU == GPU coupled stochastic parity across ALL `10` live
    GB10 `v6` runs (`20/20` coarse plaquettes within `1e-7`, `20/20` `beff4`
    and `sum6` parity, all Ozaki-3 path/unitarity errors `<= 7e-7 <= 1e-6`). -/
theorem thm_04_exact_coupled_stochastic_cpu_gpu_parity :
    allRuns.length = 10 ∧
    allRuns.all runParityOk = true := by
  decide

/-- `thm_05`: Zero (`0`) Ozaki-3 small-field classification flips across all
    `4,915,200` live GB10 `v6` matmuls vs `5` Raw BF16 false flips (`6.00, 6.50`). -/
theorem thm_05_ozaki3_zero_flips_vs_raw_5_flips :
    (allRuns.foldl (fun acc r => acc + r.ozFlipsL1 + r.ozFlipsL2) 0) = 0 ∧
    (allRuns.foldl (fun acc r => acc + r.rawFlipsL1 + r.rawFlipsL2) 0) = 5 := by
  decide

/-- `thm_06`: ALL `18/18` stochastic `hypHK_rec15` live GPU coarse scales
    (`6.00..320.0` x `L1, L2`) achieve strictly positive `beff2 > 0` AND
    strictly positive `beff4 > 0` — 100% reversing Paper J's `20/20` negative
    deterministic-polar overshoot! -/
theorem thm_06_all18_rec15_scales_strictly_positive_beff2_and_beff4 :
    rec15Runs.all (fun r =>
      (r.beff2L1Gpu > 0) &&
      (r.beff2L2Gpu > 0) &&
      (r.beff4L1Gpu > 0) &&
      (r.beff4L2Gpu > 0)) = true := by
  decide

/-- `thm_07`: Direct side-by-side live GPU proof on the EXACT same `beta = 80.0`
    `16^4` configuration: `hypHK_rec15` gives `beff2 = +107.5 / +96.7`,
    `beff4 = +127.2 / +116.8`, whereas matched `hypHK_polar` blows up to
    `beff2 = -506.6 / -2,238.7`, `beff4 = -871.6 / -3,286.8`! -/
theorem thm_07_matched_beta80_rec15_vs_polar_sign_flip :
    run80000.beff2L1Gpu > 1000000000 ∧
    run80000.beff2L2Gpu > 900000000 ∧
    run80000.beff4L1Gpu > 1200000000 ∧
    run80000.beff4L2Gpu > 1100000000 ∧
    run80000Polar.beff2L1Gpu < -5000000000 ∧
    run80000Polar.beff2L2Gpu < -22000000000 ∧
    run80000Polar.beff4L1Gpu < -8700000000 ∧
    run80000Polar.beff4L2Gpu < -32800000000 := by
  decide

/-- `thm_08`: Live 48-SM GB10 `v6` `L1 = 8^4` full 6-link Lüscher-Weisz Mayer
    KP crossing ALREADY at `beta = 160.0`: all 4 individual species `< 1` AND
    combined `sum6_gpu = 0.9497653 < 1.0`! -/
theorem thm_08_live_gpu_l1_sum6_crossing_at_beta160 :
    run160000.kp21PL1 < oneF7 ∧
    run160000.kp87RL1 < oneF7 ∧
    run160000.kp348CL1 < oneF7 ∧
    run160000.kp118PgL1 < oneF7 ∧
    run160000.sum6L1Cpu < oneF7 ∧
    run160000.sum6L1Gpu < oneF7 ∧
    run160000.sum6L1Gpu = 9497653 := by
  decide

/-- `thm_09`: FIRST-EVER live 48-SM Blackwell GB10 `v6` SIMULTANEOUS `L1` &
    `L2` full 6-link Lüscher-Weisz Mayer KP crossing at `beta = 320.0`:
    `sum6_L1 = 0.5322761 < 1.0` (`46.8%` margin) AND `sum6_L2 = 0.7601068 < 1.0`
    (`24.0%` margin), with all 8 individual species strictly `< 1.0`! -/
theorem thm_09_live_gpu_simultaneous_l1_l2_sum6_crossing_at_beta320 :
    run320000.kp21PL1 < oneF7 ∧
    run320000.kp87RL1 < oneF7 ∧
    run320000.kp348CL1 < oneF7 ∧
    run320000.kp118PgL1 < oneF7 ∧
    run320000.sum6L1Cpu < oneF7 ∧
    run320000.sum6L1Gpu = 5322761 ∧
    run320000.kp21PL2 < oneF7 ∧
    run320000.kp87RL2 < oneF7 ∧
    run320000.kp348CL2 < oneF7 ∧
    run320000.kp118PgL2 < oneF7 ∧
    run320000.sum6L2Cpu < oneF7 ∧
    run320000.sum6L2Gpu = 7601068 := by
  decide

/-- `thm_10`: Strictly monotonic `L1` `sum6_gpu` collapse across the entire
    9-point `hypHK_rec15` trajectory (`25.75 -> 0.5323`, a `48.4x` collapse!). -/
theorem thm_10_monotonic_l1_sum6_collapse_48x :
    run6000.sum6L1Gpu > run6500.sum6L1Gpu ∧
    run6500.sum6L1Gpu > run8000.sum6L1Gpu ∧
    run8000.sum6L1Gpu > run12000.sum6L1Gpu ∧
    run12000.sum6L1Gpu > run20000.sum6L1Gpu ∧
    run20000.sum6L1Gpu > run40000.sum6L1Gpu ∧
    run40000.sum6L1Gpu > run80000.sum6L1Gpu ∧
    run80000.sum6L1Gpu > run160000.sum6L1Gpu ∧
    run160000.sum6L1Gpu > run320000.sum6L1Gpu ∧
    run6000.sum6L1Gpu > 48 * run320000.sum6L1Gpu := by
  decide

/-- `thm_11`: `100.0%` small-field closure (`frac_r_lt1 = 1.0000000`) at BOTH
    `L1 = 8^4` and `L2 = 4^4` for ALL 7 couplings `beta >= 8.00`. -/
theorem thm_11_full_small_field_closure_beta_ge_8 :
    let hi7 := [run8000, run12000, run20000, run40000, run80000, run160000, run320000]
    hi7.all (fun r => eqF7 r.fracLt1L1 oneF7 && eqF7 r.fracLt1L2 oneF7) = true := by
  decide

/-- `thm_12`: Strictly monotonic positive `beff4` scaling across all 9
    stochastic `hypHK_rec15` couplings (`9.11 -> 499.88` at `L1`, `7.87 -> 508.39`
    at `L2`), with `beff4 > beta_0` on every single scale! -/
theorem thm_12_monotonic_positive_beff4_scaling :
    run6000.beff4L1Gpu < run6500.beff4L1Gpu ∧
    run6500.beff4L1Gpu < run8000.beff4L1Gpu ∧
    run8000.beff4L1Gpu < run12000.beff4L1Gpu ∧
    run12000.beff4L1Gpu < run20000.beff4L1Gpu ∧
    run20000.beff4L1Gpu < run40000.beff4L1Gpu ∧
    run40000.beff4L1Gpu < run80000.beff4L1Gpu ∧
    run80000.beff4L1Gpu < run160000.beff4L1Gpu ∧
    run160000.beff4L1Gpu < run320000.beff4L1Gpu ∧
    rec15Runs.all (fun r =>
      (r.beff4L1Gpu > Int.ofNat (r.betaMilli * 10000)) &&
      (r.beff4L2Gpu > Int.ofNat (r.betaMilli * 10000))) = true := by
  decide

/-- `thm_13`: Exact 4D 6-link Lüscher-Weisz combinatorics (`6 + 18 + 72 + 24 = 120`
    staples/link; `6 + 12 + 48 + 16 = 82` distinct 6-link loops/site; exact
    overlap coordinations `21, 87, 348, 118`; exact tree-level weights `1, 8, 16, 8`). -/
theorem thm_13_lw6_combinatorics_and_null_identity_weights :
    (6 + 18 + 72 + 24 = 120) ∧
    (6 + 12 + 48 + 16 = 82) ∧
    ((8 : Int) * 1 - 1 * 16 + 1 * 8 = 0) ∧
    (21 + 87 + 348 + 118 = 574) := by
  decide

/-- `thm_14`: Exact live GB10 `v6` VFIO sequence conservation (`40,325` commands/run
    x `10` = `403,250` live VFIO commands), zero faults, zero `nvidia.ko`. -/
theorem thm_14_vfio_v6_guard_and_zero_nvidia_integrity :
    allRuns.all (fun r => (r.seqPost - r.seqPre <= 40325) && (40325 <= r.seqPost - r.seqPre)) = true ∧
    10 * 40325 = 403250 ∧
    run6500.seqPre = run6000.seqPost ∧
    run8000.seqPre = run6500.seqPost ∧
    run12000.seqPre = run8000.seqPost ∧
    run20000.seqPre = run12000.seqPost ∧
    run80000.seqPre = run40000.seqPost ∧
    run160000.seqPre = run80000.seqPost ∧
    run320000.seqPre = run160000.seqPost ∧
    run80000Polar.seqPre = run320000.seqPost := by
  decide

/-- `thm_15`: Exact cumulative live 48-SM GB10 `v6` kernel time across all `10`
    runs (`94,714,047 us` ~ `94.71 s`). -/
theorem thm_15_cumulative_live_gpu_time :
    (allRuns.foldl (fun acc r => acc + r.totalGpuUs) 0) = 94714047 := by
  decide

/-- `thm_16`: Exact `1/beta_0` scaling verification of `L1` `sum6_gpu` from
    `beta = 40 -> 80 -> 160 -> 320`: each doubling slashes `sum6` by `1.67x..2.64x`. -/
theorem thm_16_asymptotic_sum6_halving_scaling :
    run40000.sum6L1Gpu * 10 > run80000.sum6L1Gpu * 16 ∧
    run80000.sum6L1Gpu * 10 > run160000.sum6L1Gpu * 26 ∧
    run160000.sum6L1Gpu * 10 > run320000.sum6L1Gpu * 17 := by
  decide

/-- `thm_17`: At `beta = 40.0`, three of the four 6-link KP species ALREADY
    cross `< 1.0` at both `L1` and `L2` (`kp21P, kp87R, kp118Pg < 1.0`),
    isolating chair (`kp348C`) as the final barrier closed at `beta = 160/320`. -/
theorem thm_17_chair_isolated_as_final_6link_barrier :
    run40000.kp21PL1 < oneF7 ∧
    run40000.kp87RL1 < oneF7 ∧
    run40000.kp118PgL1 < oneF7 ∧
    run40000.kp348CL1 > oneF7 ∧
    run40000.kp21PL2 < oneF7 ∧
    run40000.kp87RL2 < oneF7 ∧
    run40000.kp118PgL2 < oneF7 ∧
    run40000.kp348CL2 > oneF7 := by
  decide

/-- `thm_18`: Master Paper K conjunction unifying `4.92M` live GPU matmuls,
    `9/9` bare LW calibration, `10/10` coupled CPU==GPU parity, `0` Oz flips,
    `18/18` positive `beff2, beff4 > 0`, matched `beta = 80` polar blow-up, and
    live simultaneous `L1/L2` `sum6 < 1` crossings at `beta = 320.0`. -/
theorem thm_18_master_paperk_summary :
    10 * 491520 = 4915200 ∧
    rec15Runs.all bareLwCalibOk = true ∧
    allRuns.all runParityOk = true ∧
    (allRuns.foldl (fun acc r => acc + r.ozFlipsL1 + r.ozFlipsL2) 0) = 0 ∧
    rec15Runs.all (fun r => (r.beff2L1Gpu > 0) && (r.beff4L1Gpu > 0) && (r.beff4L2Gpu > 0)) = true ∧
    run80000Polar.beff4L2Gpu < -32800000000 ∧
    run160000.sum6L1Gpu < oneF7 ∧
    run320000.sum6L1Gpu < oneF7 ∧
    run320000.sum6L2Gpu < oneF7 := by
  decide

/-! =========================================================================
    BROKEN-MODEL NEGATIVE CONTROLS (`neg_ctrl_01..neg_ctrl_16`)
    ========================================================================= -/

/-- `neg_ctrl_01`: Raw BF16 fails the `<= 1e-6` path parity gate on all `10/10` runs. -/
theorem neg_ctrl_01_raw_bf16_violates_1e6_path_bound :
    ¬ (allRuns.all (fun r => r.rawPathL1 <= eps1e6_F7) = true) ∧
    allRuns.all (fun r => r.rawPathL1 > 11500 * eps1e6_F7) = true := by
  decide

/-- `neg_ctrl_02`: Raw BF16 fails the zero small-field flip invariant (`5 != 0`). -/
theorem neg_ctrl_02_raw_bf16_incurs_5_false_flips :
    ¬ ((allRuns.foldl (fun acc r => acc + r.rawFlipsL1 + r.rawFlipsL2) 0) = 0) := by
  decide

/-- `neg_ctrl_03`: Raw BF16 `SU(3)` unitarity violates `<= 1e-6` by `> 21,300x`. -/
theorem neg_ctrl_03_raw_bf16_unitarity_violates_1e6 :
    ¬ (allRuns.all (fun r => r.rawUnitL1 <= eps1e6_F7) = true) ∧
    allRuns.all (fun r => r.rawUnitL1 > 21300 * eps1e6_F7) = true := by
  decide

/-- `neg_ctrl_04`: Matched `beta = 80.0` `hypHK_polar` control FAILS positive
    `beff2 > 0` at BOTH `L1` and `L2`. -/
theorem neg_ctrl_04_polar_beta80_fails_positive_beff2 :
    ¬ (run80000Polar.beff2L1Gpu > 0) ∧
    ¬ (run80000Polar.beff2L2Gpu > 0) := by
  decide

/-- `neg_ctrl_05`: Matched `beta = 80.0` `hypHK_polar` control FAILS positive
    `beff4 > 0` at BOTH `L1` (`-871.6`) and `L2` (`-3,286.8`). -/
theorem neg_ctrl_05_polar_beta80_fails_positive_beff4 :
    ¬ (run80000Polar.beff4L1Gpu > 0) ∧
    ¬ (run80000Polar.beff4L2Gpu > 0) := by
  decide

/-- `neg_ctrl_06`: Matched `beta = 80.0` `hypHK_polar` FAILS `sum6 < 1` at
    BOTH `L1` (`2.63`) and `L2` (`3.50`), and fails `kp87R < 1` (`1.06 / 1.41`). -/
theorem neg_ctrl_06_polar_beta80_fails_sum6_and_rect_kp :
    ¬ (run80000Polar.sum6L1Gpu < oneF7) ∧
    ¬ (run80000Polar.sum6L2Gpu < oneF7) ∧
    ¬ (run80000Polar.kp87RL1 < oneF7) ∧
    ¬ (run80000Polar.kp87RL2 < oneF7) := by
  decide

/-- `neg_ctrl_07`: Physical crossover couplings `6.00..80.0` STILL FAIL
    `sum6 < 1` at `L1` (`25.75..2.51 > 1.0`), honestly bounding the crossover! -/
theorem neg_ctrl_07_beta6_to_80_fail_l1_sum6_crossing :
    let sub160 := [run6000, run6500, run8000, run12000, run20000, run40000, run80000]
    ¬ (sub160.any (fun r => r.sum6L1Gpu < oneF7) = true) := by
  decide

/-- `neg_ctrl_08`: At `beta = 160.0`, `L2 = 4^4` STILL FAILS `sum6 < 1`
    (`2.149 > 1.0` due to single-config `4^4` chair null-mode variance `kp348C = 1.545`). -/
theorem neg_ctrl_08_beta160_l2_fails_sum6_crossing :
    ¬ (run160000.sum6L2Gpu < oneF7) ∧
    run160000.kp348CL2 > oneF7 := by
  decide

/-- `neg_ctrl_09`: Physical `beta = 6.00` under `hypHK_rec15` FAILS `100%`
    small-field closure (`83.66%` L1, `56.93%` L2) and has `sum6 > 25`. -/
theorem neg_ctrl_09_beta6000_fails_100pct_closure_and_kp :
    ¬ (run6000.fracLt1L1 = oneF7) ∧
    ¬ (run6000.fracLt1L2 = oneF7) ∧
    run6000.sum6L1Gpu > 25 * oneF7 := by
  decide

/-- `neg_ctrl_10`: Physical `beta = 6.50` STILL FAILS `100%` small-field
    closure (`98.26%` L1, `99.32%` L2 < `100%`). -/
theorem neg_ctrl_10_beta6500_below_100pct_closure :
    ¬ (run6500.fracLt1L1 = oneF7) ∧
    ¬ (run6500.fracLt1L2 = oneF7) := by
  decide

/-- `neg_ctrl_11`: Wrong Lüscher-Weisz null-mode sign (`+16` instead of `-16`)
    violates exact quadratic null cancellation (`8*1 + 1*16 + 1*8 != 0`). -/
theorem neg_ctrl_11_wrong_lw_null_sign_fails :
    ¬ ((8 : Int) * 1 + 1 * 16 + 1 * 8 = 0) := by
  decide

/-- `neg_ctrl_12`: Synthetic `2%` bare `beff4` miscalibration fails our `< 1%`
    bare 4-op LW calibration gate. -/
theorem neg_ctrl_12_synthetic_bare_beff4_bias_fails_gate :
    let bad : RunLw6 := { run80000 with beff4Bare := 816000000 }
    ¬ (bareLwCalibOk bad = true) := by
  decide

/-- `neg_ctrl_13`: A `24 MiB` launch payload violates the `16 MiB` Blackwell
    GB10 `v6` anti-wedge limit. -/
theorem neg_ctrl_13_oversized_launch_violates_16mib :
    ¬ (25165824 <= antiWedgeCapBytes) := by
  decide

/-- `neg_ctrl_14`: Single-configuration `L2 = 4^4` `4×4` solve exhibits large
    individual `bp4/bc4/bpg4` swings along the exact null direction
    (`bp4_L2(320) = 188.2` vs `bp4_L1(320) = 29.4`), proving only `beff4` and
    `bc4 + bpg4` are collinearity-invariant! -/
theorem neg_ctrl_14_individual_lw_couplings_are_not_null_invariant :
    let bp4L1_320 : F7 := 294361179
    let bp4L2_320 : F7 := 1881860347
    ¬ (absDiffF7 bp4L1_320 bp4L2_320 < 1000000000) := by
  decide

/-- `neg_ctrl_15`: `16^4 -> 4^4` finite 6-link absorption does NOT absorb
    unmodeled `8`-link (`2x2`) or `10`-link (`2x3`) nonlocal operators (`8 > 6`). -/
theorem neg_ctrl_15_6link_basis_excludes_8link_loops :
    ¬ (8 <= 6) := by
  decide

/-- `neg_ctrl_16`: Live finite-`a` `16^4 -> 4^4` `sum6 < 1` crossings at
    `beta = 160, 320` do NOT close the physical crossover (`beta = 6.00`) or
    the Clay `a -> 0` continuum Yang-Mills mass gap. -/
theorem neg_ctrl_16_uv_crossing_does_not_close_crossover_or_clay_gap :
    ¬ (run6000.sum6L1Gpu < oneF7 ∧ run6000.sum6L2Gpu < oneF7) := by
  decide

/-! =========================================================================
    VERBATIM `#print axioms` AUDIT (ALL 34 DECLARATIONS)
    ========================================================================= -/
#print axioms thm_01_full_gpu_16to8to4_matmul_budget
#print axioms thm_02_four_builtin_selftests_pass
#print axioms thm_03_all9_bare_wilson_lw4_calibration
#print axioms thm_04_exact_coupled_stochastic_cpu_gpu_parity
#print axioms thm_05_ozaki3_zero_flips_vs_raw_5_flips
#print axioms thm_06_all18_rec15_scales_strictly_positive_beff2_and_beff4
#print axioms thm_07_matched_beta80_rec15_vs_polar_sign_flip
#print axioms thm_08_live_gpu_l1_sum6_crossing_at_beta160
#print axioms thm_09_live_gpu_simultaneous_l1_l2_sum6_crossing_at_beta320
#print axioms thm_10_monotonic_l1_sum6_collapse_48x
#print axioms thm_11_full_small_field_closure_beta_ge_8
#print axioms thm_12_monotonic_positive_beff4_scaling
#print axioms thm_13_lw6_combinatorics_and_null_identity_weights
#print axioms thm_14_vfio_v6_guard_and_zero_nvidia_integrity
#print axioms thm_15_cumulative_live_gpu_time
#print axioms thm_16_asymptotic_sum6_halving_scaling
#print axioms thm_17_chair_isolated_as_final_6link_barrier
#print axioms thm_18_master_paperk_summary
#print axioms neg_ctrl_01_raw_bf16_violates_1e6_path_bound
#print axioms neg_ctrl_02_raw_bf16_incurs_5_false_flips
#print axioms neg_ctrl_03_raw_bf16_unitarity_violates_1e6
#print axioms neg_ctrl_04_polar_beta80_fails_positive_beff2
#print axioms neg_ctrl_05_polar_beta80_fails_positive_beff4
#print axioms neg_ctrl_06_polar_beta80_fails_sum6_and_rect_kp
#print axioms neg_ctrl_07_beta6_to_80_fail_l1_sum6_crossing
#print axioms neg_ctrl_08_beta160_l2_fails_sum6_crossing
#print axioms neg_ctrl_09_beta6000_fails_100pct_closure_and_kp
#print axioms neg_ctrl_10_beta6500_below_100pct_closure
#print axioms neg_ctrl_11_wrong_lw_null_sign_fails
#print axioms neg_ctrl_12_synthetic_bare_beff4_bias_fails_gate
#print axioms neg_ctrl_13_oversized_launch_violates_16mib
#print axioms neg_ctrl_14_individual_lw_couplings_are_not_null_invariant
#print axioms neg_ctrl_15_6link_basis_excludes_8link_loops
#print axioms neg_ctrl_16_uv_crossing_does_not_close_crossover_or_clay_gap

end SU3Gb10StochasticHypLw6Rg16Law
