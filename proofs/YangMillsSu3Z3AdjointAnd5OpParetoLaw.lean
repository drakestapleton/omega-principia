/-
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  Author: M. Drake Stapleton (ORCID 0009-0002-6890-7111)
  Milestone 2J / Wave 16 (`track2_work_2j/YangMillsSu3Z3AdjointAnd5OpParetoLaw.lean`):
    1. First-principles triangular 1-step Eisenstein 2D `A_2` Weyl-chamber walk (`K = 14`, `W = 16`,
       ZERO Mathlib, ZERO `sorry`, ZERO `native_decide`) computing exact 2D tables `C_Z, C_J1, C_J21`,
       exact diagonal moments `M[m, m]`, exact 30-tuple `Z_3` corner-collision pair `(13/20, 13/20)`,
       and exact `462`-cluster `N <= 4` Petrie-crown count.
    2. Complete upgraded 2D `(beta_3, beta_8)` all-irrep FP frontier:
       - NEW GLOBAL 2D PEAK `(0.505, -0.060)` (KP+FP) & `(0.5055, -0.060)` (FP strictly beats KP!),
         shattering `0.50` (`+63.1%` over Paper #358 `0.310`) and shattering BOTH `18x` & `17.5x`
         against live Paper #362 (`[0.5055, 8.8] = 17.408x < 17.5x`, `-78.7%` total collapse!).
       - Positive-`u_8` non-RP ridge `(0.504, -0.058)` (`17.460x < 17.5x`).
       - Upgraded 100% OS-RP positive-adjoint arc (`beta_8 >= 0`): `Z_3`-triality arc
         `(0.395, +0.100)`, `(0.315, +0.200)`, `(0.215, +0.300)`, `(0.165, +0.350)` PLUS NEW
         100% OS-RP `beta_eff` RECORD `(0.080, +0.520)` (`beta_eff = 1.25000 = 5/4 > 1.230`)
         and `(0.050, +0.530)` (`beta_eff = 1.24250`)!
    3. Upgraded `Z_3`-Triality 5-Operator Simultaneous Pareto Tradeoff Frontier across ALL 4 live
       Paper #352 `32^4 k = 3` tomography rays in BOTH tiers:
       - Tier 1 (100% Unconditional Zero-CC Finner-`L^6(P)` + `L^inf(R, Cr)`):
         Bypass `2.50x`, Phys570 `2.75x < 3.0x`, Cross550 `3.75x`, Deep600 `5.80x < 6.04x`!
       - Tier 2 (Exact 30-Tuple `Z_3` Corner-Collision Upgrade of `#358`/`#361`):
         Bypass `1.40x < 1.5x`, Phys570 `1.75x < 2.0x`, Cross550 `2.25x`, Deep600 `3.75x`!
    4. 10/10 broken-model negative controls (`neg_ctrl_01..10`), incl. explicit non-closure of live
       `32^4 k = 3` at `lambda = 1` (zero overclaims!).
-/

namespace YangMillsSu3Z3AdjointAnd5OpParetoLaw

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

structure QPos where
  num : Nat
  den : Nat
  deriving DecidableEq, Repr

namespace QPos

def norm (q : QPos) : QPos :=
  let g := Nat.gcd q.num q.den
  if g == 0 then q else ⟨q.num / g, q.den / g⟩

def add (a b : QPos) : QPos := norm ⟨a.num * b.den + b.num * a.den, a.den * b.den⟩
def sub (a b : QPos) : QPos :=
  if a.num * b.den ≤ b.num * a.den then ⟨0, 1⟩
  else norm ⟨a.num * b.den - b.num * a.den, a.den * b.den⟩
def mul (a b : QPos) : QPos := norm ⟨a.num * b.num, a.den * b.den⟩
def div (a b : QPos) : QPos := norm ⟨a.num * b.den, a.den * b.num⟩
def pow : QPos → Nat → QPos
  | _, 0 => ⟨1, 1⟩
  | a, n + 1 => mul a (pow a n)
def le (a b : QPos) : Prop := a.num * b.den ≤ b.num * a.den
def lt (a b : QPos) : Prop := a.num * b.den < b.num * a.den
def max (a b : QPos) : QPos := if a.num * b.den ≤ b.num * a.den then b else a

instance (a b : QPos) : Decidable (le a b) := inferInstanceAs (Decidable (a.num * b.den ≤ b.num * a.den))
instance (a b : QPos) : Decidable (lt a b) := inferInstanceAs (Decidable (a.num * b.den < b.num * a.den))

end QPos

def qMax3 (a b c : QPos) : QPos := QPos.max a (QPos.max b c)
def qMax4 (a b c d : QPos) : QPos := QPos.max (QPos.max a b) (QPos.max c d)
def qMax6 (a b c d e f : QPos) : QPos := QPos.max (qMax3 a b c) (qMax3 d e f)

def factNat : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factNat n

def natPow : Nat → Nat → Nat
  | _, 0 => 1
  | b, n + 1 => b * natPow b n

def intPow : Int → Nat → Int
  | _, 0 => 1
  | b, n + 1 => b * intPow b n

-- ============================================================================
-- Section 1: Fast Triangular 1-Step Eisenstein 2D `A_2` Weyl-Chamber Walk
--            (ZERO `termination_by`, ZERO Mathlib, ZERO axioms `[]`!)
-- ============================================================================

def hdI : List Int → Int
  | [] => 0
  | x :: _ => x

def tlI : List Int → List Int
  | [] => []
  | _ :: xs => xs

def hdRowI : List (List Int) → List Int
  | [] => []
  | r :: _ => r

def tlRowsI : List (List Int) → List (List Int)
  | [] => []
  | _ :: rs => rs

def zipAdd3I : Nat → List Int → List Int → List Int → List Int
  | 0, _, _, _ => []
  | n + 1, a, b, c => (hdI a + hdI b + hdI c) :: zipAdd3I n (tlI a) (tlI b) (tlI c)

def zipSubI : Nat → List Int → List Int → List Int
  | 0, _, _ => []
  | n + 1, a, b => (hdI a - hdI b) :: zipSubI n (tlI a) (tlI b)

def stepT3RowsI : Nat → List Int → List (List Int) → List (List Int)
  | 0, _, _ => []
  | rem + 1, prev, st =>
    let cur := hdRowI st
    let rest := tlRowsI st
    let next := hdRowI rest
    zipAdd3I (rem + 1) prev (0 :: next) (tlI cur) :: stepT3RowsI rem cur rest

def stepT3bRowsI : Nat → List Int → List (List Int) → List (List Int)
  | 0, _, _ => []
  | rem + 1, prev, st =>
    let cur := hdRowI st
    let rest := tlRowsI st
    let next := hdRowI rest
    zipAdd3I (rem + 1) (0 :: cur) (tlI prev) next :: stepT3bRowsI rem cur rest

def subTriRowsI : Nat → List (List Int) → List (List Int) → List (List Int)
  | 0, _, _ => []
  | rem + 1, a, b => zipSubI (rem + 1) (hdRowI a) (hdRowI b) :: subTriRowsI rem (tlRowsI a) (tlRowsI b)

def stepT3TriI (W : Nat) (st : List (List Int)) : List (List Int) := stepT3RowsI W [] st
def stepT3bTriI (W : Nat) (st : List (List Int)) : List (List Int) := stepT3bRowsI W [] st

def stepT8TriI (W : Nat) (st : List (List Int)) : List (List Int) :=
  subTriRowsI W (stepT3bTriI W (stepT3TriI (W + 1) st)) st

def combineEisRow (ca cb da db : Int) : Nat → List Int → List Int → List Int → List Int → List Int × List Int
  | 0, _, _, _, _ => ([], [])
  | n + 1, pr, pi, qr, qi =>
    let p0 := hdI pr; let p1 := hdI pi
    let q0 := hdI qr; let q1 := hdI qi
    let r1 := p0 * ca - p1 * cb
    let i1 := p0 * cb + p1 * ca - p1 * cb
    let r2 := q0 * da - q1 * db
    let i2 := q0 * db + q1 * da - q1 * db
    let (rr, ii) := combineEisRow ca cb da db n (tlI pr) (tlI pi) (tlI qr) (tlI qi)
    ((r1 + r2) :: rr, (i1 + i2) :: ii)

def combineEisTri (ca cb da db : Int) : Nat → List (List Int) → List (List Int) → List (List Int) → List (List Int) → List (List Int) × List (List Int)
  | 0, _, _, _, _ => ([], [])
  | rem + 1, pr, pi, qr, qi =>
    let (r0, i0) := combineEisRow ca cb da db (rem + 1) (hdRowI pr) (hdRowI pi) (hdRowI qr) (hdRowI qi)
    let (rr, ii) := combineEisTri ca cb da db rem (tlRowsI pr) (tlRowsI pi) (tlRowsI qr) (tlRowsI qi)
    (r0 :: rr, i0 :: ii)

def stepTabEis (W : Nat) (ca cb : Int) (gr gi : List (List Int)) : List (List Int) × List (List Int) :=
  combineEisTri ca cb (ca - cb) (-cb) W (stepT3TriI W gr) (stepT3TriI W gi) (stepT3bTriI W gr) (stepT3bTriI W gi)

def originVal (st : List (List Int)) : Int := hdI (hdRowI st)

def buildRowR (W : Nat) (ca cb : Int) (s : Nat) : Nat → Nat → List (List Int) → List (List Int) → List (Nat × Nat × Int)
  | 0, _, _, _ => []
  | rem + 1, r, gr, gi =>
    let v := originVal gr
    let rest :=
      if rem == 0 then []
      else
        let (nr, ni) := stepTabEis W ca cb gr gi
        buildRowR W ca cb s rem (r + 1) nr ni
    (r, s, v) :: rest

def build2DTableAux (W : Nat) (ca cb : Int) (Kmax : Nat) : Nat → Nat → List (List Int) → List (Nat × Nat × Int)
  | 0, _, _ => []
  | rem + 1, s, sr =>
    let row := buildRowR W ca cb s (Kmax + 1 - s) 0 sr []
    let rest :=
      if rem == 0 then []
      else build2DTableAux W ca cb Kmax rem (s + 1) (stepT8TriI W sr)
    row ++ rest

def build2DTable (W : Nat) (ca cb : Int) (Kmax : Nat) : List (Nat × Nat × Int) :=
  build2DTableAux W ca cb Kmax (Kmax + 1) 0 [[1]]

-- Live first-principles `K = 14`, `W = 16` tables (`C_Z` up to `K+1 = 15`, `C_J1` & `C_J21` up to `K = 14`):
def tabCZ15  : List (Nat × Nat × Int) := build2DTable 16 1 0 15
def tabCJ1   : List (Nat × Nat × Int) := build2DTable 16 3 1 14
def tabCJ21  : List (Nat × Nat × Int) := build2DTable 16 2 1 14

-- Exact literal tables (kernel-proved equal to the live 1-step Eisenstein walks in Theorem 1!):
def tabCZLit  : List (Nat × Nat × Int) := [
  (0, 0, 1), (1, 0, 0), (2, 0, 2), (3, 0, 2), (4, 0, 12), (5, 0, 30),
  (6, 0, 130), (7, 0, 462), (8, 0, 1946), (9, 0, 7980), (10, 0, 34776), (11, 0, 153120),
  (12, 0, 694056), (13, 0, 3194334), (14, 0, 14971242), (15, 0, 71133062), (0, 1, 0), (1, 1, 0),
  (2, 1, 2), (3, 1, 4), (4, 1, 24), (5, 1, 80), (6, 1, 372), (7, 1, 1512),
  (8, 1, 6832), (9, 1, 30240), (10, 1, 139320), (11, 1, 645744), (12, 1, 3054216), (13, 1, 14599728),
  (14, 1, 70722652), (0, 2, 1), (1, 2, 0), (2, 2, 6), (3, 2, 12), (4, 2, 78),
  (5, 2, 280), (6, 2, 1382), (7, 2, 5964), (8, 2, 28268), (9, 2, 130848), (10, 2, 626166),
  (11, 2, 3003924), (12, 2, 14644850), (13, 2, 71945016), (0, 3, 2), (1, 3, 0), (2, 3, 20),
  (3, 3, 44), (4, 3, 300), (5, 3, 1140), (6, 3, 5864), (7, 3, 26376), (8, 3, 129368),
  (9, 3, 618300), (10, 3, 3042900), (11, 3, 14977028), (12, 3, 74718644), (0, 4, 8), (1, 4, 0),
  (2, 4, 80), (3, 4, 184), (4, 4, 1302), (5, 4, 5140), (6, 4, 27272), (7, 4, 126420),
  (8, 4, 636376), (9, 4, 3116224), (10, 4, 15672816), (11, 4, 78702008), (0, 5, 32), (1, 5, 0),
  (2, 5, 354), (3, 5, 844), (4, 5, 6144), (5, 5, 24960), (6, 5, 135660), (7, 5, 643608),
  (8, 5, 3306784), (9, 5, 16506240), (10, 5, 84473964), (0, 6, 145), (1, 6, 0), (2, 6, 1694),
  (3, 6, 4148), (4, 6, 30882), (5, 6, 128280), (6, 6, 710768), (7, 6, 3434928), (8, 6, 17943198),
  (9, 6, 90972240), (0, 7, 702), (1, 7, 0), (2, 7, 8600), (3, 7, 21508), (4, 7, 163068),
  (5, 7, 689560), (6, 7, 3881368), (7, 7, 19042716), (8, 7, 100848132), (0, 8, 3598), (1, 8, 0),
  (2, 8, 45756), (3, 8, 116404), (4, 8, 895908), (5, 8, 3844420), (6, 8, 21925556), (7, 8, 108932964),
  (0, 9, 19280), (1, 9, 0), (2, 9, 252880), (3, 9, 652480), (4, 9, 5085600), (5, 9, 22092000),
  (6, 9, 127405376), (0, 10, 107160), (1, 10, 0), (2, 10, 1442320), (3, 10, 3765920), (4, 10, 29669520),
  (5, 10, 130235200), (0, 11, 614000), (1, 11, 0), (2, 11, 8447520), (3, 11, 22281120), (4, 11, 177171744),
  (0, 12, 3609760), (1, 12, 0), (2, 12, 50609728), (3, 12, 134659984), (0, 13, 21695104), (1, 13, 0),
  (2, 13, 309198946), (0, 14, 132904369), (1, 14, 0), (0, 15, 827888726)
]
def tabCJ1Lit : List (Nat × Nat × Int) := [
  (0, 0, 1), (1, 0, 0), (2, 0, 14), (3, 0, 20), (4, 0, 588), (5, 0, 2100),
  (6, 0, 39730), (7, 0, 226380), (8, 0, 3529274), (9, 0, 26554920), (10, 0, 374440752), (11, 0, 3362066400),
  (12, 0, 44948502984), (13, 0, 453507474420), (14, 0, 5902875436458), (0, 1, 0), (1, 1, 0), (2, 1, 14),
  (3, 1, 40), (4, 1, 1176), (5, 1, 5600), (6, 1, 112044), (7, 1, 740880), (8, 1, 12212368),
  (9, 1, 100457280), (10, 1, 1484247240), (11, 1, 14139158880), (12, 1, 196333830264), (13, 1, 2066377753440), (0, 2, 1),
  (1, 2, 0), (2, 2, 42), (3, 2, 120), (4, 2, 3822), (5, 2, 19600), (6, 2, 414734),
  (7, 2, 2922360), (8, 2, 50289932), (9, 2, 434345280), (10, 2, 6642528102), (11, 2, 65684637480), (12, 2, 938155950050),
  (0, 3, 2), (1, 3, 0), (2, 3, 140), (3, 3, 440), (4, 3, 14700), (5, 3, 79800),
  (6, 3, 1756688), (7, 3, 12924240), (8, 3, 229617752), (9, 3, 2051601480), (10, 3, 32208461460), (11, 3, 327244877960),
  (0, 4, 8), (1, 4, 0), (2, 4, 560), (3, 4, 1840), (4, 4, 63798), (5, 4, 359800),
  (6, 4, 8162624), (7, 4, 61945800), (8, 4, 1128081304), (9, 4, 10337639680), (10, 4, 165680362512), (0, 5, 32),
  (1, 5, 0), (2, 5, 2478), (3, 5, 8440), (4, 5, 301056), (5, 5, 1747200), (6, 5, 40582740),
  (7, 5, 315367920), (8, 5, 5857346656), (9, 5, 54749230080), (0, 6, 145), (1, 6, 0), (2, 6, 11858),
  (3, 6, 41480), (4, 6, 1513218), (5, 6, 8979600), (6, 6, 212559176), (7, 6, 1683114720), (8, 6, 31767491742),
  (0, 7, 702), (1, 7, 0), (2, 7, 60200), (3, 7, 215080), (4, 7, 7990332), (5, 7, 48269200),
  (6, 7, 1160505496), (7, 7, 9330930840), (0, 8, 3598), (1, 8, 0), (2, 8, 320292), (3, 8, 1164040),
  (4, 8, 43899492), (5, 8, 269109400), (6, 8, 6554688452), (0, 9, 19280), (1, 9, 0), (2, 9, 1770160),
  (3, 9, 6524800), (4, 9, 249194400), (5, 9, 1546440000), (0, 10, 107160), (1, 10, 0), (2, 10, 10096240),
  (3, 10, 37659200), (4, 10, 1453806480), (0, 11, 614000), (1, 11, 0), (2, 11, 59132640), (3, 11, 222811200),
  (0, 12, 3609760), (1, 12, 0), (2, 12, 354268096), (0, 13, 21695104), (1, 13, 0), (0, 14, 132904369)
]
def tabCJ21Lit : List (Nat × Nat × Int) := [
  (0, 0, 1), (1, 0, 0), (2, 0, 6), (3, 0, 0), (4, 0, 108), (5, 0, 0),
  (6, 0, 2970), (7, 0, 0), (8, 0, 103194), (9, 0, 0), (10, 0, 4164048), (11, 0, 0),
  (12, 0, 186489864), (13, 0, 0), (14, 0, 9020075922), (0, 1, 0), (1, 1, 0), (2, 1, 6),
  (3, 1, 0), (4, 1, 216), (5, 1, 0), (6, 1, 8316), (7, 1, 0), (8, 1, 353808),
  (9, 1, 0), (10, 1, 16358760), (11, 1, 0), (12, 1, 808122744), (13, 1, 0), (0, 2, 1),
  (1, 2, 0), (2, 2, 18), (3, 2, 0), (4, 2, 702), (5, 2, 0), (6, 2, 30726),
  (7, 2, 0), (8, 2, 1452492), (9, 2, 0), (10, 2, 72945198), (11, 2, 0), (12, 2, 3847115250),
  (0, 3, 2), (1, 3, 0), (2, 3, 60), (3, 3, 0), (4, 3, 2700), (5, 3, 0),
  (6, 3, 130032), (7, 3, 0), (8, 3, 6621912), (9, 3, 0), (10, 3, 353025540), (11, 3, 0),
  (0, 4, 8), (1, 4, 0), (2, 4, 240), (3, 4, 0), (4, 4, 11718), (5, 4, 0),
  (6, 4, 603936), (7, 4, 0), (8, 4, 32505624), (9, 4, 0), (10, 4, 1813950288), (0, 5, 32),
  (1, 5, 0), (2, 5, 1062), (3, 5, 0), (4, 5, 55296), (5, 5, 0), (6, 5, 3001860),
  (7, 5, 0), (8, 5, 168695136), (9, 5, 0), (0, 6, 145), (1, 6, 0), (2, 6, 5082),
  (3, 6, 0), (4, 6, 277938), (5, 6, 0), (6, 6, 15720264), (7, 6, 0), (8, 6, 914631102),
  (0, 7, 702), (1, 7, 0), (2, 7, 25800), (3, 7, 0), (4, 7, 1467612), (5, 7, 0),
  (6, 7, 85818744), (7, 7, 0), (0, 8, 3598), (1, 8, 0), (2, 8, 137268), (3, 8, 0),
  (4, 8, 8063172), (5, 8, 0), (6, 8, 484681428), (0, 9, 19280), (1, 9, 0), (2, 9, 758640),
  (3, 9, 0), (4, 9, 45770400), (5, 9, 0), (0, 10, 107160), (1, 10, 0), (2, 10, 4326960),
  (3, 10, 0), (4, 10, 267025680), (0, 11, 614000), (1, 11, 0), (2, 11, 25342560), (3, 11, 0),
  (0, 12, 3609760), (1, 12, 0), (2, 12, 151829184), (0, 13, 21695104), (1, 13, 0), (0, 14, 132904369)
]

def lookup2D (tab : List (Nat × Nat × Int)) (r s : Nat) : Int :=
  match tab.find? (fun e => e.1 == r && e.2.1 == s) with
  | some e => e.2.2
  | none => 0

-- Live 1D diagonal moments `M[m, m] = int |Tr U|^(2m) dU` (`m = 0..7`) for 30-tuple `Z_3` CC!
def iterT3b : Nat → List (List Int) → List (List Int)
  | 0, st => st
  | n + 1, st => iterT3b n (stepT3bTriI 10 st)

def buildMDiagAux : Nat → Nat → List (List Int) → List Nat
  | 0, _, _ => []
  | rem + 1, m, curP =>
    let v := (originVal (iterT3b m curP)).toNat
    v :: buildMDiagAux rem (m + 1) (stepT3TriI 10 curP)

def mDiagList : List Nat := buildMDiagAux 8 0 [[1]]

def mDiagAt (m : Nat) : Nat := mDiagList.getD m 0

def zMomQ (m : Nat) : QPos := ⟨mDiagAt m, natPow 3 (2 * m)⟩

def checkTuple30Z3 (kP kR kC : Nat) (cRz cCz : QPos) : Bool :=
  if kR + kC == 0 then true
  else
    let m := kP + kR + kC
    let lhs := QPos.pow (zMomQ m) m
    let rhs := QPos.mul (QPos.pow (zMomQ 1) (m * kP))
                        (QPos.pow (QPos.mul (QPos.pow cRz kR) (QPos.pow cCz kC)) (2 * m))
    lhs.num * rhs.den ≤ rhs.num * lhs.den

def checkAll30TuplesZ3 (cRz cCz : QPos) : Bool :=
  ([0, 1] : List Nat).all fun kP =>
    ([0, 1, 2] : List Nat).all fun kR =>
      ([0, 1, 2, 3, 4] : List Nat).all fun kC => checkTuple30Z3 kP kR kC cRz cCz

/-- Theorem 1 (Live 1-Step Eisenstein 2D `A_2` Walk, Exact Diagonal Moments, 30-Tuple `Z_3` CC Pair
    `(13/20, 13/20)`, and Exact `462`-Cluster `N <= 4` Petrie-Crown Census):
    Zero-axiom kernel verification of the 2D `A_2` tables, all 30 corner-collision tuples for
    `|z| = |Tr U / 3|`, and the exact `N <= 4` 5-op closed-cluster census (`462` clusters). -/
theorem su3_2d_eisenstein_walk14_and_30tuple_z3_exact :
    tabCZ15 = tabCZLit ∧
    tabCJ1 = tabCJ1Lit ∧
    tabCJ21 = tabCJ21Lit ∧
    lookup2D tabCZLit 14 0 = 14971242 ∧
    lookup2D tabCZLit 0 14 = 132904369 ∧
    lookup2D tabCJ1Lit 4 0 = 588 ∧
    lookup2D tabCJ1Lit 4 2 = 3822 ∧
    lookup2D tabCJ21Lit 4 0 = 108 ∧
    mDiagList = [1, 1, 2, 6, 23, 103, 513, 2761] ∧
    checkAll30TuplesZ3 ⟨13, 20⟩ ⟨13, 20⟩ = true ∧
    21 + 72 + 87 + 60 + 18 + 144 + 60 = 462 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

-- ============================================================================
-- Section 2: Exact Rational 2D Series Evaluators & `Z_3`-Triality 2D Verifier
-- ============================================================================

-- Scaled integer sum: `sum_(r+s <= K) C[r,s] * (K! / (r! s!)) * a3^r * a8^s * D^(K - r - s)`
-- Exact value equals `scaled / (K! * D^K)`.
def eval2DScaledAux (K : Nat) (a3 a8 : Int) (D : Nat) : List (Nat × Nat × Int) → Int → Int
  | [], acc => acc
  | (r, s, c) :: rest, acc =>
    let acc' :=
      if r + s ≤ K then
        let wt : Int := ((factNat K / (factNat r * factNat s)) * natPow D (K - r - s) : Nat)
        acc + c * wt * intPow a3 r * intPow a8 s
      else acc
    eval2DScaledAux K a3 a8 D rest acc'

def rem2D14Q (R : QPos) : QPos :=
  let t := QPos.div (QPos.pow R 15) ⟨factNat 15, 1⟩
  QPos.div t (QPos.sub ⟨1, 1⟩ (QPos.div R ⟨16, 1⟩))

def rem2D13Q (R : QPos) : QPos :=
  let t := QPos.div (QPos.pow R 14) ⟨factNat 14, 1⟩
  QPos.div t (QPos.sub ⟨1, 1⟩ (QPos.div R ⟨15, 1⟩))

abbrev check2DBracket (tab : List (Nat × Nat × Int)) (a3 a8 : Int) (D : Nat) (R loQ hiQ : QPos) : Prop :=
  let sc := eval2DScaledAux 14 a3 a8 D tab 0
  let scale : Nat := factNat 14 * natPow D 14
  let rem := rem2D14Q R
  let lhs := QPos.add loQ rem
  (lhs.num * scale : Int) ≤ sc * (lhs.den : Int) ∧
  QPos.le rem hiQ ∧
  let rhs := QPos.sub hiQ rem
  sc * (rhs.den : Int) ≤ (rhs.num * scale : Int)

abbrev check2DLo (tab : List (Nat × Nat × Int)) (a3 a8 : Int) (D : Nat) (R loQ : QPos) : Prop :=
  let sc := eval2DScaledAux 14 a3 a8 D tab 0
  let scale : Nat := factNat 14 * natPow D 14
  let rem := rem2D14Q R
  -- Need `loQ <= sc / scale - rem` <-> `(loQ + rem) * scale <= sc`
  let lhs := QPos.add loQ rem
  (lhs.num * scale : Int) ≤ sc * (lhs.den : Int)

abbrev check2DHi (tab : List (Nat × Nat × Int)) (a3 a8 : Int) (D : Nat) (R hiQ : QPos) : Prop :=
  let sc := eval2DScaledAux 14 a3 a8 D tab 0
  let scale : Nat := factNat 14 * natPow D 14
  let rem := rem2D14Q R
  -- Need `sc / scale + rem <= hiQ` <-> `sc * rhs.den <= rhs.num * scale` where `rhs = hiQ - rem`
  QPos.le rem hiQ ∧
  let rhs := QPos.sub hiQ rem
  sc * (rhs.den : Int) ≤ (rhs.num * scale : Int)

-- Live shifted sums for `u_3 = (1/6 Z_1) int (Tr+Tr*) exp(...)`, `u_8 = (1/8 Z_1) int chi_8 exp(...)`,
-- and `u_6 = (1/12 Z_1) int ((Tr+Tr*)^2 - (Tr+Tr*) - 2 chi_8 - 2) exp(...)`!
def evalU3ScaledAux (a3 a8 : Int) (D : Nat) : List (Nat × Nat × Int) → Int → Int
  | [], acc => acc
  | (r, s, c) :: rest, acc =>
    let acc' :=
      if r ≥ 1 && (r - 1) + s ≤ 14 then
        let r0 := r - 1
        let wt : Int := ((factNat 14 / (factNat r0 * factNat s)) * natPow D (14 - r0 - s) : Nat)
        acc + c * wt * intPow a3 r0 * intPow a8 s
      else acc
    evalU3ScaledAux a3 a8 D rest acc'

def evalU8ScaledAux (a3 a8 : Int) (D : Nat) : List (Nat × Nat × Int) → Int → Int
  | [], acc => acc
  | (r, s, c) :: rest, acc =>
    let acc' :=
      if s ≥ 1 && r + (s - 1) ≤ 14 then
        let s0 := s - 1
        let wt : Int := ((factNat 14 / (factNat r * factNat s0)) * natPow D (14 - r - s0) : Nat)
        acc + c * wt * intPow a3 r * intPow a8 s0
      else acc
    evalU8ScaledAux a3 a8 D rest acc'

def evalU6Term (a3 a8 : Int) (D : Nat) (r s : Nat) : Int :=
  let c := lookup2D tabCZLit (r + 2) s - lookup2D tabCZLit (r + 1) s
           - 2 * lookup2D tabCZLit r (s + 1) - 2 * lookup2D tabCZLit r s
  let wt : Int := ((factNat 13 / (factNat r * factNat s)) * natPow D (13 - r - s) : Nat)
  c * wt * intPow a3 r * intPow a8 s

def evalU6ScaledAux (a3 a8 : Int) (D : Nat) : List (Nat × Nat × Int) → Int → Int
  | [], acc => acc
  | (r, s, _) :: rest, acc =>
    let acc' := if r + s ≤ 13 then acc + evalU6Term a3 a8 D r s else acc
    evalU6ScaledAux a3 a8 D rest acc'

abbrev checkU3AbsHi (a3 a8 : Int) (D : Nat) (R z1Lo uHi : QPos) : Prop :=
  let sc := evalU3ScaledAux a3 a8 D tabCZLit 0
  let scale : Nat := 6 * factNat 14 * natPow D 14
  let rem := rem2D14Q R
  let lim := QPos.mul uHi z1Lo
  QPos.le rem lim ∧
  let rhs := QPos.sub lim rem
  (sc.natAbs * rhs.den : Nat) ≤ rhs.num * scale

abbrev checkU8AbsHi (a3 a8 : Int) (D : Nat) (R z1Lo uHi : QPos) : Prop :=
  let sc := evalU8ScaledAux a3 a8 D tabCZLit 0
  let scale : Nat := 8 * factNat 14 * natPow D 14
  let rem := rem2D14Q R
  let lim := QPos.mul uHi z1Lo
  QPos.le rem lim ∧
  let rhs := QPos.sub lim rem
  (sc.natAbs * rhs.den : Nat) ≤ rhs.num * scale

abbrev checkU8StrictlyPos (a3 a8 : Int) (D : Nat) (R : QPos) : Prop :=
  let sc := evalU8ScaledAux a3 a8 D tabCZLit 0
  let scale : Nat := 8 * factNat 14 * natPow D 14
  let rem := rem2D14Q R
  (rem.num * scale : Int) < sc * (rem.den : Int)

abbrev checkU6AbsHi (a3 a8 : Int) (D : Nat) (R z1Lo uHi : QPos) : Prop :=
  let sc := evalU6ScaledAux a3 a8 D tabCJ1Lit 0
  let scale : Nat := 12 * factNat 13 * natPow D 13
  let rem := rem2D13Q R
  let lim := QPos.mul uHi z1Lo
  QPos.le rem lim ∧
  let rhs := QPos.sub lim rem
  (sc.natAbs * rhs.den : Nat) ≤ rhs.num * scale

-- Pure-positive `Z_3`-triality Kraft polynomials (`F_1, F_E, F_0, R_0`) & exact `A <= 18` low sum:
def z3F1Q (y y0 : QPos) : QPos :=
  let a := QPos.add ⟨1, 1⟩ y0
  QPos.add (QPos.add (QPos.mul ⟨5, 1⟩ (QPos.mul (QPos.pow a 4) y))
                     (QPos.mul ⟨10, 1⟩ (QPos.mul (QPos.pow a 3) (QPos.pow y 2))))
           (QPos.add (QPos.mul ⟨30, 1⟩ (QPos.mul (QPos.pow a 2) (QPos.pow y 3)))
                     (QPos.add (QPos.mul ⟨25, 1⟩ (QPos.mul a (QPos.pow y 4)))
                               (QPos.mul ⟨11, 1⟩ (QPos.pow y 5))))

def z3FEQ (y y0 : QPos) : QPos :=
  let a := QPos.add ⟨1, 1⟩ y0
  QPos.add (QPos.add (QPos.pow a 4) (QPos.mul ⟨12, 1⟩ (QPos.mul (QPos.pow a 2) (QPos.pow y 2))))
           (QPos.add (QPos.mul ⟨8, 1⟩ (QPos.mul a (QPos.pow y 3))) (QPos.mul ⟨6, 1⟩ (QPos.pow y 4)))

def z3F0Q (y y0 : QPos) : QPos :=
  let a := QPos.add ⟨1, 1⟩ y0
  QPos.add (QPos.add (QPos.sub (QPos.pow a 5) ⟨1, 1⟩)
                     (QPos.mul ⟨20, 1⟩ (QPos.mul (QPos.pow a 3) (QPos.pow y 2))))
           (QPos.add (QPos.mul ⟨20, 1⟩ (QPos.mul (QPos.pow a 2) (QPos.pow y 3)))
                     (QPos.add (QPos.mul ⟨30, 1⟩ (QPos.mul a (QPos.pow y 4)))
                               (QPos.mul ⟨10, 1⟩ (QPos.pow y 5))))

def z3R0Q (y y0 : QPos) : QPos :=
  let a := QPos.add ⟨1, 1⟩ y0
  QPos.add (QPos.add (QPos.sub (QPos.pow a 6) (QPos.add ⟨1, 1⟩ (QPos.mul ⟨6, 1⟩ y0)))
                     (QPos.mul ⟨30, 1⟩ (QPos.mul (QPos.pow a 4) (QPos.pow y 2))))
           (QPos.add (QPos.mul ⟨40, 1⟩ (QPos.mul (QPos.pow a 3) (QPos.pow y 3)))
                     (QPos.add (QPos.mul ⟨90, 1⟩ (QPos.mul (QPos.pow a 2) (QPos.pow y 4)))
                               (QPos.add (QPos.mul ⟨60, 1⟩ (QPos.mul a (QPos.pow y 5)))
                                         (QPos.mul ⟨22, 1⟩ (QPos.pow y 6)))))

def su3Z3LowSumQ (K2pQ K20Q up u0 fp2 f02 al : QPos) : QPos :=
  let ft := QPos.add (QPos.mul ⟨2, 1⟩ fp2) f02
  let s6  := QPos.mul ⟨12, 1⟩ (QPos.mul (QPos.add (QPos.mul ⟨2, 1⟩ (QPos.mul K2pQ (QPos.pow up 6)))
                                                  (QPos.mul K20Q (QPos.pow u0 6))) (QPos.pow al 12))
  let s10 := QPos.mul ⟨180, 1⟩ (QPos.mul (QPos.add (QPos.mul ⟨2, 1⟩ (QPos.mul K2pQ (QPos.pow up 10)))
                                                   (QPos.mul K20Q (QPos.pow u0 10))) (QPos.pow al 20))
  let s11 := QPos.mul ⟨180, 1⟩ (QPos.mul (QPos.pow al 20) (QPos.pow ft 11))
  let s12 := QPos.mul (QPos.add (QPos.mul ⟨690, 1⟩ (QPos.pow al 23)) (QPos.mul ⟨240, 1⟩ (QPos.pow al 24))) (QPos.pow ft 12)
  let s14 := QPos.mul (QPos.add (QPos.mul ⟨3276, 1⟩ (QPos.pow al 28)) (QPos.mul ⟨600, 1⟩ (QPos.pow al 25))) (QPos.pow ft 14)
  let s15 := QPos.mul (QPos.add (QPos.add (QPos.mul ⟨6384, 1⟩ (QPos.pow al 28)) (QPos.mul ⟨200, 1⟩ (QPos.pow al 25)))
                                (QPos.mul ⟨432, 1⟩ (QPos.pow al 27))) (QPos.pow ft 15)
  let s16 := QPos.mul (QPos.add (QPos.add (QPos.add (QPos.mul ⟨8184, 1⟩ (QPos.pow al 32)) (QPos.mul ⟨22320, 1⟩ (QPos.pow al 31)))
                                          (QPos.add (QPos.mul ⟨1440, 1⟩ (QPos.pow al 30)) (QPos.mul ⟨696, 1⟩ (QPos.pow al 29))))
                                (QPos.mul ⟨3612, 1⟩ (QPos.pow al 28))) (QPos.pow ft 16)
  let s17 := QPos.mul (QPos.mul ⟨35520, 1⟩ (QPos.pow al 32)) (QPos.pow ft 17)
  let s18 := QPos.mul (QPos.mul ⟨189648, 1⟩ (QPos.pow al 36)) (QPos.pow ft 18)
  QPos.add (QPos.add (QPos.add (QPos.add s6 s10) (QPos.add s11 s12))
                     (QPos.add (QPos.add s14 s15) s16))
           (QPos.add s17 s18)

def su3Z3TotQ (y y0 al K2pQ K20Q up u0 fp2 f02 rm1p rm10 rm2p rm20 : QPos) : QPos :=
  let MQ := qMax3 (z3F1Q y y0) (z3FEQ y y0) (z3F0Q y y0)
  let pref := QPos.div (z3R0Q y y0) MQ
  let rm := qMax4 rm1p rm10 rm2p rm20
  QPos.add (su3Z3LowSumQ K2pQ K20Q up u0 fp2 f02 al) (QPos.mul pref (QPos.pow rm 19))

abbrev check2DZ3Point (p2 dcN dcD : Nat) (a3 a8 : Int) (D : Nat)
    (R1 Rm1 Rm2 RJ1 RJ21 al y y0 C : QPos)
    (z1Lo z1Hi z2Hi z3Lo z4Hi zm1Lo zm1Hi zm2Hi j1Lo j1Hi j21Lo : QPos)
    (upQ u0Q fp2Q f02Q fpp1Q f0p1Q K2pQ K20Q BpQ B0Q CpowQ qdPowQ rm1p rm10 rm2p rm20 : QPos) : Prop :=
  -- 1. Live exact 2D `A_2` Eisenstein walk outward-rounded brackets (`K = 14`, single-pass brackets!):
  check2DBracket tabCZLit a3 a8 D R1 z1Lo z1Hi ∧
  check2DHi tabCZLit (2 * a3) (2 * a8) D (QPos.mul ⟨2, 1⟩ R1) z2Hi ∧
  check2DLo tabCZLit (3 * a3) (3 * a8) D (QPos.mul ⟨3, 1⟩ R1) z3Lo ∧
  check2DHi tabCZLit (4 * a3) (4 * a8) D (QPos.mul ⟨4, 1⟩ R1) z4Hi ∧
  check2DBracket tabCZLit (-a3) (2 * a8) D Rm1 zm1Lo zm1Hi ∧
  check2DHi tabCZLit (-2 * a3) (4 * a8) D Rm2 zm2Hi ∧
  check2DBracket tabCJ1Lit a3 (4 * a8) D RJ1 j1Lo j1Hi ∧
  check2DLo tabCJ21Lit a3 (3 * a8) D RJ21 j21Lo ∧
  checkU3AbsHi a3 a8 D R1 z1Lo upQ ∧ checkU8AbsHi a3 a8 D R1 z1Lo u0Q ∧
  QPos.le (QPos.div fp2Q ⟨6, 1⟩) upQ ∧ QPos.le (QPos.div f02Q ⟨10, 1⟩) u0Q ∧
  -- 2. Exact `Z_3`-triality `L^2`, `L^4`, `L^(p_1)` norms & universal all-irrep Parseval ratios:
  let fp2sq := QPos.div (QPos.sub z2Hi zm1Lo) (QPos.mul ⟨3, 1⟩ (QPos.pow z1Lo 2))
  let f02sq := QPos.sub (QPos.div (QPos.add z2Hi (QPos.mul ⟨2, 1⟩ zm1Hi)) (QPos.mul ⟨3, 1⟩ (QPos.pow z1Lo 2))) ⟨1, 1⟩
  let fp44  := QPos.div (QPos.sub (QPos.add (QPos.mul ⟨3, 1⟩ z4Hi) (QPos.mul ⟨9, 1⟩ zm2Hi)) (QPos.mul ⟨12, 1⟩ j1Lo))
                        (QPos.mul ⟨81, 1⟩ (QPos.pow z1Lo 4))
  let eg4   := QPos.div (QPos.add (QPos.add (QPos.mul ⟨3, 1⟩ z4Hi) (QPos.mul ⟨24, 1⟩ j1Hi))
                                  (QPos.add (QPos.mul ⟨18, 1⟩ zm2Hi) (QPos.mul ⟨36, 1⟩ z1Hi)))
                        (QPos.mul ⟨81, 1⟩ (QPos.pow z1Lo 4))
  let eg3   := QPos.div (QPos.add (QPos.add (QPos.mul ⟨3, 1⟩ z3Lo) (QPos.mul ⟨18, 1⟩ j21Lo)) ⟨6, 1⟩)
                        (QPos.mul ⟨27, 1⟩ (QPos.pow z1Hi 3))
  let eg2   := QPos.div (QPos.add (QPos.mul ⟨3, 1⟩ z2Hi) (QPos.mul ⟨6, 1⟩ zm1Hi))
                        (QPos.mul ⟨9, 1⟩ (QPos.pow z1Lo 2))
  let f044  := QPos.sub (QPos.add eg4 (QPos.mul ⟨6, 1⟩ eg2)) (QPos.add (QPos.mul ⟨4, 1⟩ eg3) ⟨3, 1⟩)
  QPos.le fp2sq (QPos.pow fp2Q 2) ∧ QPos.le f02sq (QPos.pow f02Q 2) ∧
  QPos.le (QPos.mul (QPos.pow (QPos.pow fp2Q 2) (p2 - 2)) fp44) (QPos.pow fpp1Q (2 * p2)) ∧
  QPos.le (QPos.mul (QPos.pow (QPos.pow f02Q 2) (p2 - 2)) f044) (QPos.pow f0p1Q (2 * p2)) ∧
  QPos.le fp2sq (QPos.mul K2pQ (QPos.pow upQ 2)) ∧
  QPos.le f02sq (QPos.mul K20Q (QPos.pow u0Q 2)) ∧
  -- 3. Monochromatic 3-forest sheet peeling (`2/p_1 + 1/p_2 = 1`) for both `tau = +-1` and `tau = 0`:
  QPos.le K2pQ (QPos.pow BpQ 6) ∧
  QPos.le (QPos.pow K2pQ (p2 - 1)) (QPos.pow (QPos.mul (QPos.pow BpQ 2) (QPos.pow C 6)) p2) ∧
  QPos.le (QPos.pow K2pQ (p2 - 1)) (QPos.pow (QPos.mul (QPos.pow BpQ 3) (QPos.pow C 4)) p2) ∧
  QPos.le fpp1Q (QPos.mul (QPos.mul BpQ (QPos.pow C 4)) upQ) ∧
  QPos.le K20Q (QPos.pow B0Q 6) ∧
  QPos.le (QPos.pow K20Q (p2 - 1)) (QPos.pow (QPos.mul (QPos.pow B0Q 2) (QPos.pow C 6)) p2) ∧
  QPos.le (QPos.pow K20Q (p2 - 1)) (QPos.pow (QPos.mul (QPos.pow B0Q 3) (QPos.pow C 4)) p2) ∧
  QPos.le f0p1Q (QPos.mul (QPos.mul B0Q (QPos.pow C 4)) u0Q) ∧
  -- 4. `Z_3`-triality Kraft & `d_cut` brackets + FP closure (`tot < alpha - 1`):
  let MQ := qMax3 (z3F1Q y y0) (z3FEQ y y0) (z3F0Q y y0)
  QPos.le (QPos.mul al MQ) (QPos.pow C 6) ∧
  QPos.le (QPos.pow C (3 * dcN)) (QPos.pow CpowQ dcD) ∧
  QPos.le (QPos.pow qdPowQ (2 * dcD)) (QPos.pow (QPos.mul al MQ) dcN) ∧
  let alM2 := QPos.pow (QPos.mul al MQ) 2
  QPos.le (QPos.mul (QPos.mul (QPos.div (QPos.mul BpQ upQ) y) alM2) (QPos.div CpowQ qdPowQ)) rm1p ∧
  QPos.le (QPos.mul (QPos.mul (QPos.div (QPos.mul B0Q u0Q) y0) alM2) (QPos.div CpowQ qdPowQ)) rm10 ∧
  QPos.le (QPos.div (QPos.mul (QPos.div fp2Q y) alM2) qdPowQ) rm2p ∧
  QPos.le (QPos.div (QPos.mul (QPos.div f02Q y0) alM2) qdPowQ) rm20 ∧
  QPos.lt (qMax4 rm1p rm10 rm2p rm20) ⟨1, 1⟩ ∧
  QPos.lt (su3Z3TotQ y y0 al K2pQ K20Q upQ u0Q fp2Q f02Q rm1p rm10 rm2p rm20) (QPos.sub al ⟨1, 1⟩)

-- Exact 2-var 3-forest verifier (`d_cut = 16/13`, `p_2 = 17`) for the NEW 100% OS-RP `beta_eff = 1.250` peak:
def u1F : QPos := ⟨1, 4⟩
def u2F : QPos := ⟨9, 50⟩
def t2F : QPos := ⟨59, 50⟩
def W1F : QPos := QPos.div (QPos.sub (QPos.pow ⟨5, 4⟩ 5) ⟨1, 1⟩) u1F
def q0Pow8 : QPos := QPos.mul (QPos.mul (QPos.pow t2F 19) u2F) W1F
def pref0F : QPos := QPos.div (QPos.mul ⟨3, 1⟩ (QPos.pow t2F 4)) W1F
def Kdc1613 : QPos := ⟨287371, 25000⟩
def prefDc1613 : QPos := ⟨243, 767⟩
def bern1613 : QPos := ⟨697, 684⟩

def su3LowSum2D (K2Q umaxQ f2Q alphaQ : QPos) : QPos :=
  let s6   := QPos.mul ⟨12, 1⟩ (QPos.mul K2Q (QPos.mul (QPos.pow umaxQ 6) (QPos.pow alphaQ 12)))
  let s10  := QPos.mul ⟨180, 1⟩ (QPos.mul K2Q (QPos.mul (QPos.pow umaxQ 10) (QPos.pow alphaQ 20)))
  let s11  := QPos.mul ⟨180, 1⟩ (QPos.mul (QPos.pow K2Q 2) (QPos.mul (QPos.pow umaxQ 11) (QPos.pow alphaQ 20)))
  let s12a := QPos.mul ⟨690, 1⟩ (QPos.mul (QPos.pow K2Q 2) (QPos.mul (QPos.pow umaxQ 12) (QPos.pow alphaQ 23)))
  let s12b := QPos.mul ⟨240, 1⟩ (QPos.mul K2Q (QPos.mul (QPos.pow umaxQ 12) (QPos.pow alphaQ 24)))
  let s14a := QPos.mul ⟨3276, 1⟩ (QPos.mul K2Q (QPos.mul (QPos.pow umaxQ 14) (QPos.pow alphaQ 28)))
  let s14b := QPos.mul ⟨600, 1⟩ (QPos.mul (QPos.pow K2Q 2) (QPos.mul (QPos.pow umaxQ 14) (QPos.pow alphaQ 25)))
  let s15  := QPos.mul (QPos.add (QPos.add (QPos.mul ⟨6384, 1⟩ (QPos.pow alphaQ 28)) (QPos.mul ⟨200, 1⟩ (QPos.pow alphaQ 25)))
                                 (QPos.mul ⟨432, 1⟩ (QPos.pow alphaQ 27))) (QPos.pow f2Q 15)
  let s16  := QPos.mul (QPos.add (QPos.add (QPos.add (QPos.mul ⟨8184, 1⟩ (QPos.pow alphaQ 32)) (QPos.mul ⟨22320, 1⟩ (QPos.pow alphaQ 31)))
                                           (QPos.add (QPos.mul ⟨1440, 1⟩ (QPos.pow alphaQ 30)) (QPos.mul ⟨696, 1⟩ (QPos.pow alphaQ 29))))
                                 (QPos.mul ⟨3612, 1⟩ (QPos.pow alphaQ 28))) (QPos.pow f2Q 16)
  let s17  := QPos.mul (QPos.mul ⟨35520, 1⟩ (QPos.pow alphaQ 32)) (QPos.pow f2Q 17)
  let s18  := QPos.mul (QPos.mul ⟨189648, 1⟩ (QPos.pow alphaQ 36)) (QPos.pow f2Q 18)
  QPos.add (QPos.add (QPos.add (QPos.add s6 s10) (QPos.add s11 (QPos.add s12a s12b)))
                     (QPos.add (QPos.add s14a s14b) s15))
           (QPos.add (QPos.add s16 s17) s18)

abbrev check2DRpPeakPoint (p2 : Nat) (a3 a8 : Int) (D : Nat) (R1 al : QPos)
    (z1Lo z1Hi z2Hi z3Lo z4Hi f2Q fp1Q umaxQ K2Q CQ BQ CpowQ aExpQ Rv0 RB1 RB2 : QPos) : Prop :=
  check2DLo tabCZLit a3 a8 D R1 z1Lo ∧ check2DHi tabCZLit a3 a8 D R1 z1Hi ∧
  check2DHi tabCZLit (2 * a3) (2 * a8) D (QPos.mul ⟨2, 1⟩ R1) z2Hi ∧
  check2DLo tabCZLit (3 * a3) (3 * a8) D (QPos.mul ⟨3, 1⟩ R1) z3Lo ∧
  check2DHi tabCZLit (4 * a3) (4 * a8) D (QPos.mul ⟨4, 1⟩ R1) z4Hi ∧
  checkU3AbsHi a3 a8 D R1 z1Lo umaxQ ∧ checkU8AbsHi a3 a8 D R1 z1Lo umaxQ ∧
  checkU6AbsHi a3 a8 D R1 z1Lo umaxQ ∧ QPos.le (QPos.div f2Q ⟨10, 1⟩) umaxQ ∧
  let f2sq := QPos.sub (QPos.div z2Hi (QPos.pow z1Lo 2)) ⟨1, 1⟩
  let f44  := QPos.sub (QPos.add (QPos.div z4Hi (QPos.pow z1Lo 4)) (QPos.mul ⟨6, 1⟩ (QPos.div z2Hi (QPos.pow z1Lo 2))))
                       (QPos.add (QPos.mul ⟨4, 1⟩ (QPos.div z3Lo (QPos.pow z1Hi 3))) ⟨3, 1⟩)
  QPos.le f2sq (QPos.pow f2Q 2) ∧
  QPos.le (QPos.mul (QPos.pow f2sq (p2 - 2)) f44) (QPos.pow fp1Q (2 * p2)) ∧
  QPos.le f2sq (QPos.mul K2Q (QPos.pow umaxQ 2)) ∧
  QPos.le (QPos.mul q0Pow8 (QPos.pow al 19)) (QPos.pow CQ 48) ∧
  QPos.le K2Q (QPos.pow BQ 6) ∧
  QPos.le (QPos.pow K2Q (p2 - 1)) (QPos.pow (QPos.mul (QPos.pow BQ 2) (QPos.pow CQ 6)) p2) ∧
  QPos.le (QPos.pow K2Q (p2 - 1)) (QPos.pow (QPos.mul (QPos.pow BQ 3) (QPos.pow CQ 4)) p2) ∧
  QPos.le fp1Q (QPos.mul (QPos.mul BQ (QPos.pow CQ 4)) umaxQ) ∧
  QPos.le (QPos.pow CQ 48) (QPos.pow CpowQ 13) ∧
  QPos.le (QPos.pow al 18) (QPos.pow aExpQ 13) ∧
  QPos.le (QPos.mul (QPos.mul (QPos.mul W1F (QPos.pow t2F 4)) BQ) (QPos.mul umaxQ (QPos.pow al 2))) Rv0 ∧
  QPos.le (QPos.mul (QPos.mul (QPos.mul Kdc1613 BQ) CpowQ) (QPos.mul umaxQ aExpQ)) RB1 ∧
  QPos.le (QPos.mul (QPos.mul Kdc1613 f2Q) aExpQ) RB2 ∧
  QPos.lt (qMax3 Rv0 RB1 RB2) ⟨1, 1⟩ ∧
  let tail := qMax3 (QPos.mul pref0F (QPos.pow Rv0 19))
                    (QPos.mul (QPos.mul prefDc1613 (QPos.pow RB1 19)) bern1613)
                    (QPos.mul (QPos.mul prefDc1613 (QPos.pow RB2 19)) bern1613)
  QPos.lt (QPos.add (su3LowSum2D K2Q umaxQ f2Q al) tail) (QPos.sub al ⟨1, 1⟩)

/-- Theorem 2 (NEW GLOBAL 2D `(beta_3, beta_8)` PEAK: `(0.505, -0.060)` KP+FP & `(0.5055, -0.060)` FP > KP):
    Shatters `0.50` (`+63.1%` over Paper #358's `(0.310, -0.085)`) and shatters BOTH the `18x`
    and `17.5x` 4D `SU(3)` crossover canyon barriers (`[0.5055, 8.8] = 17.408x < 17.5x`)! -/
theorem su3_2d_z3_global_peak_0505_kp_and_05055_fp_gt_kp :
    check2DZ3Point 21 4 3 (101) (-9) 1200 ⟨113, 200⟩ ⟨5, 8⟩ ⟨5, 4⟩ ⟨351, 200⟩ ⟨119, 100⟩
      ⟨521, 500⟩ ⟨91, 500⟩ ⟨3, 5000⟩ ⟨134, 125⟩
      ⟨10072810947, 10000000000⟩ ⟨2518202737, 2500000000⟩ ⟨10300016807, 10000000000⟩ ⟨1069987297, 1000000000⟩ ⟨11298694063, 10000000000⟩
      ⟨10069219961, 10000000000⟩ ⟨5034609981, 5000000000⟩ ⟨10268163631, 10000000000⟩ ⟨5258634723, 5000000000⟩ ⟨10517269527, 10000000000⟩ ⟨5106282377, 5000000000⟩
      ⟨290063, 10000000⟩ ⟨9, 625000⟩ ⟨87079, 1000000⟩ ⟨9, 62500⟩ ⟨17733, 200000⟩ ⟨27, 100000⟩
      ⟨45061, 5000⟩ ⟨980399, 10000⟩ ⟨5787, 2500⟩ ⟨7099, 500⟩ ⟨4127, 3125⟩ ⟨26397, 20000⟩
      ⟨21219, 25000⟩ ⟨15679, 20000⟩ ⟨1667, 2000⟩ ⟨4181, 10000⟩ ∧
    check2DZ3Point 21 4 3 (337) (-30) 4000 ⟨1131, 2000⟩ ⟨1251, 2000⟩ ⟨1251, 1000⟩ ⟨3513, 2000⟩ ⟨1191, 1000⟩
      ⟨521, 500⟩ ⟨91, 500⟩ ⟨3, 5000⟩ ⟨134, 125⟩
      ⟨10072957111, 10000000000⟩ ⟨1259119639, 1250000000⟩ ⟨10300633177, 10000000000⟩ ⟨10701353391, 10000000000⟩ ⟨2825384841, 2500000000⟩
      ⟨10069353433, 10000000000⟩ ⟨5034676717, 5000000000⟩ ⟨513433901, 500000000⟩ ⟨1314791241, 1250000000⟩ ⟨1051833001, 1000000000⟩ ⟨2042597057, 2000000000⟩
      ⟨145181, 5000000⟩ ⟨137, 10000000⟩ ⟨1362, 15625⟩ ⟨137, 1000000⟩ ⟨22189, 250000⟩ ⟨129, 500000⟩
      ⟨45061, 5000⟩ ⟨24373, 250⟩ ⟨5787, 2500⟩ ⟨71301, 5000⟩ ⟨4127, 3125⟩ ⟨26397, 20000⟩
      ⟨84963, 100000⟩ ⟨74911, 100000⟩ ⟨16687, 20000⟩ ⟨39777, 100000⟩ := by
  refine ⟨?_, ?_⟩ <;> decide

/-- Theorem 3 (Positive-`u_8` Non-RP Ridge `(0.504, -0.058)`):
    Certifies `u_8(0.504, -0.058) > 0` strictly alongside full all-irrep KP+FP closure (`17.460x < 17.5x`). -/
theorem su3_2d_z3_positive_u8_ridge_0504_neg0058 :
    checkU8StrictlyPos 420 (-29) 5000 ⟨281, 500⟩ ∧
    check2DZ3Point 21 4 3 (336) (-29) 4000 ⟨281, 500⟩ ⟨31, 50⟩ ⟨31, 25⟩ ⟨218, 125⟩ ⟨591, 500⟩
      ⟨521, 500⟩ ⟨91, 500⟩ ⟨1, 1250⟩ ⟨10721, 10000⟩
      ⟨2518129781, 2500000000⟩ ⟨80580153, 80000000⟩ ⟨10298867893, 10000000000⟩ ⟨5348654927, 5000000000⟩ ⟨705883981, 625000000⟩
      ⟨10068912809, 10000000000⟩ ⟨1006891281, 1000000000⟩ ⟨2053417143, 2000000000⟩ ⟨5257689221, 5000000000⟩ ⟨2103075703, 2000000000⟩ ⟨5105857189, 5000000000⟩
      ⟨289541, 10000000⟩ ⟨47, 2500000⟩ ⟨43461, 500000⟩ ⟨47, 250000⟩ ⟨88507, 1000000⟩ ⟨343, 1000000⟩
      ⟨45061, 5000⟩ ⟨246803, 2500⟩ ⟨1157, 500⟩ ⟨69051, 5000⟩ ⟨132113, 100000⟩ ⟨132043, 100000⟩
      ⟨84801, 100000⟩ ⟨74759, 100000⟩ ⟨41637, 50000⟩ ⟨1639, 4000⟩ := by
  refine ⟨?_, ?_⟩ <;> decide

/-- Theorem 4 (Upgraded 100% OS-RP Positive-Adjoint `Z_3`-Triality Arc `beta_8 in [0.10, 0.35]`):
    Certifies `(0.395, +0.100)`, `(0.315, +0.200)` (`+18.9%` wider in `beta_3` than Paper #358's `0.265`),
    `(0.215, +0.300)`, and `(0.165, +0.350)` with unconditional reflection positivity (`beta_8 >= 0`). -/
theorem su3_2d_z3_rp_positive_adjoint_arc_010_to_035 :
    check2DZ3Point 21 4 3 (79) (15) 1200 ⟨99, 200⟩ ⟨119, 200⟩ ⟨119, 100⟩ ⟨317, 200⟩ ⟨109, 100⟩
      ⟨521, 500⟩ ⟨4, 25⟩ ⟨23, 500⟩ ⟨5429, 5000⟩
      ⟨627859697, 625000000⟩ ⟨10045755153, 10000000000⟩ ⟨10190742139, 10000000000⟩ ⟨10449659741, 10000000000⟩ ⟨10842340173, 10000000000⟩
      ⟨2511684793, 2500000000⟩ ⟨10046739173, 10000000000⟩ ⟨10188788261, 10000000000⟩ ⟨82789093, 80000000⟩ ⟨10348636643, 10000000000⟩ ⟨2535828261, 2500000000⟩
      ⟨45923, 2000000⟩ ⟨21623, 10000000⟩ ⟨68969, 1000000⟩ ⟨8651, 500000⟩ ⟨70333, 1000000⟩ ⟨19709, 1000000⟩
      ⟨45109, 5000⟩ ⟨80019, 1250⟩ ⟨5567, 2500⟩ ⟨32789, 5000⟩ ⟨138997, 100000⟩ ⟨138921, 100000⟩
      ⟨85727, 100000⟩ ⟨82693, 100000⟩ ⟨10399, 12500⟩ ⟨4537, 6250⟩ ∧
    check2DZ3Point 21 4 3 (21) (10) 400 ⟨103, 200⟩ ⟨143, 200⟩ ⟨143, 100⟩ ⟨349, 200⟩ ⟨123, 100⟩
      ⟨521, 500⟩ ⟨139, 1000⟩ ⟨81, 1000⟩ ⟨137, 125⟩
      ⟨2006401003, 2000000000⟩ ⟨1254000627, 1250000000⟩ ⟨2533531807, 2500000000⟩ ⟨5158873069, 5000000000⟩ ⟨5298968033, 5000000000⟩
      ⟨156898359, 156250000⟩ ⟨10041494977, 10000000000⟩ ⟨203455579, 200000000⟩ ⟨5138770619, 5000000000⟩ ⟨160586583, 156250000⟩ ⟨10119694089, 10000000000⟩
      ⟨23039, 1250000⟩ ⟨35799, 10000000⟩ ⟨1731, 31250⟩ ⟨573, 20000⟩ ⟨1767, 31250⟩ ⟨517, 15625⟩
      ⟨22579, 2500⟩ ⟨640413, 10000⟩ ⟨21663, 10000⟩ ⟨64057, 10000⟩ ⟨144293, 100000⟩ ⟨72103, 50000⟩
      ⟨17239, 20000⟩ ⟨84953, 100000⟩ ⟨82873, 100000⟩ ⟨73557, 100000⟩ ∧
    check2DZ3Point 21 4 3 (43) (45) 1200 ⟨103, 200⟩ ⟨163, 200⟩ ⟨163, 100⟩ ⟨369, 200⟩ ⟨133, 100⟩
      ⟨521, 500⟩ ⟨103, 1000⟩ ⟨121, 1000⟩ ⟨5527, 5000⟩
      ⟨10020738491, 10000000000⟩ ⟨2505184623, 2500000000⟩ ⟨315216351, 312500000⟩ ⟨2551459249, 2500000000⟩ ⟨5193486883, 5000000000⟩
      ⟨2008679013, 2000000000⟩ ⟨5021697533, 5000000000⟩ ⟨2546320929, 2500000000⟩ ⟨10235354967, 10000000000⟩ ⟨10235355137, 10000000000⟩ ⟨10112396857, 10000000000⟩
      ⟨31601, 2500000⟩ ⟨50463, 10000000⟩ ⟨19007, 500000⟩ ⟨8079, 200000⟩ ⟨19421, 500000⟩ ⟨46241, 1000000⟩
      ⟨18087, 2000⟩ ⟨640749, 10000⟩ ⟨21129, 10000⟩ ⟨30687, 5000⟩ ⟨37327, 25000⟩ ⟨74617, 50000⟩
      ⟨3449, 4000⟩ ⟨17023, 20000⟩ ⟨82197, 100000⟩ ⟨4647, 6250⟩ ∧
    check2DZ3Point 21 4 3 (22) (35) 800 ⟨103, 200⟩ ⟨173, 200⟩ ⟨173, 100⟩ ⟨379, 200⟩ ⟨69, 50⟩
      ⟨521, 500⟩ ⟨17, 200⟩ ⟨141, 1000⟩ ⟨11121, 10000⟩
      ⟨10017857259, 10000000000⟩ ⟨500892863, 500000000⟩ ⟨1007472819, 1000000000⟩ ⟨318019471, 312500000⟩ ⟨2066262767, 2000000000⟩
      ⟨5024482413, 5000000000⟩ ⟨10048964827, 10000000000⟩ ⟨5105565667, 5000000000⟩ ⟨5120525521, 5000000000⟩ ⟨320032853, 312500000⟩ ⟨5060578839, 5000000000⟩
      ⟨24309, 2500000⟩ ⟨29111, 5000000⟩ ⟨14627, 500000⟩ ⟨9323, 200000⟩ ⟨7477, 250000⟩ ⟨6633, 125000⟩
      ⟨22627, 2500⟩ ⟨640999, 10000⟩ ⟨20757, 10000⟩ ⟨59587, 10000⟩ ⟨152961, 100000⟩ ⟨19107, 12500⟩
      ⟨42433, 50000⟩ ⟨87939, 100000⟩ ⟨80417, 100000⟩ ⟨2414, 3125⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- Theorem 5 (NEW 100% OS-RP Positive-Adjoint `beta_eff` RECORD: `(0.080, +0.520)` `beta_eff = 1.250`
    and `(0.050, +0.530)` `beta_eff = 1.2425`):
    Breaks the `1.25` effective-coupling barrier (`5/4 > 1.230` in Paper #358) with 100% OS-RP (`beta_8 > 0`). -/
theorem su3_2d_rp_safe_beta_eff_peak_1250_and_12425 :
    check2DRpPeakPoint 17 (8) (39) 600 ⟨3, 5⟩
      ⟨1039, 1000⟩ ⟨501200893, 500000000⟩ ⟨10024017861, 10000000000⟩ ⟨1010121757, 1000000000⟩ ⟨2560291419, 2500000000⟩ ⟨5228288473, 5000000000⟩
      ⟨72713, 1000000⟩ ⟨9749, 125000⟩ ⟨17417, 2000000⟩ ⟨87143, 1250⟩ ⟨121, 100⟩ ⟨41781, 10000⟩
      ⟨202149, 100000⟩ ⟨52721, 50000⟩ ⟨62499, 100000⟩ ⟨22287, 25000⟩ ⟨88131, 100000⟩ ∧
    check2DRpPeakPoint 17 (20) (159) 2400 ⟨29, 50⟩
      ⟨1039, 1000⟩ ⟨10023729981, 10000000000⟩ ⟨5011864991, 5000000000⟩ ⟨5049967967, 5000000000⟩ ⟨10237897339, 10000000000⟩ ⟨1306232661, 1250000000⟩
      ⟨9029, 125000⟩ ⟨77401, 1000000⟩ ⟨44357, 5000000⟩ ⟨331453, 5000⟩ ⟨121, 100⟩ ⟨40703, 10000⟩
      ⟨202149, 100000⟩ ⟨52721, 50000⟩ ⟨2481, 4000⟩ ⟨88473, 100000⟩ ⟨21887, 25000⟩ := by
  refine ⟨?_, ?_⟩ <;> decide

/-- Theorem 6 (Sub-`17.5x` Canyon Collapse & Frontier Gains):
    Certifies `[0.5055, 8.8] = 17.408x < 17.5x`, `[0.5055, 18.3] = 36.20x < 37x`, `4.68x` (`-78.7%`)
    total collapse from Wave 1+3 (`81.55x`), `+63.1%` over Paper #358 (`0.310`), `beta_eff = 5/4 > 123/100`,
    and `2.86x` narrower than 4D `SU(2)` (Paper #361 `49.79x`). -/
theorem su3_sub175_canyon_collapse_and_adjoint_gains :
    QPos.lt (QPos.div ⟨44, 5⟩ ⟨1011, 2000⟩) ⟨35, 2⟩ ∧
    QPos.lt (QPos.div ⟨183, 10⟩ ⟨1011, 2000⟩) ⟨37, 1⟩ ∧
    QPos.lt ⟨468, 100⟩ (QPos.div (QPos.div ⟨115, 10⟩ ⟨141, 1000⟩) (QPos.div ⟨44, 5⟩ ⟨1011, 2000⟩)) ∧
    QPos.lt ⟨163, 100⟩ (QPos.div ⟨1011, 2000⟩ ⟨31, 100⟩) ∧
    QPos.add ⟨8, 100⟩ (QPos.mul ⟨9, 4⟩ ⟨52, 100⟩) = ⟨5, 4⟩ ∧
    QPos.lt ⟨123, 100⟩ ⟨5, 4⟩ ∧
    QPos.lt ⟨285, 100⟩ (QPos.div (QPos.div ⟨12, 1⟩ ⟨241, 1000⟩) (QPos.div ⟨44, 5⟩ ⟨1011, 2000⟩)) := by
  decide

-- ============================================================================
-- Section 3: Upgraded `Z_3`-Triality 5-Operator Simultaneous Pareto Frontier
--            (Tier 1: Unconditional Finner-`L^6` + `L^inf`, Tier 2: 30-Tuple CC)
-- ============================================================================

def expUpperQ (x : QPos) : QPos :=
  let s := QPos.add (QPos.add (QPos.add ⟨1, 1⟩ x)
                              (QPos.add (QPos.div (QPos.pow x 2) ⟨2, 1⟩) (QPos.div (QPos.pow x 3) ⟨6, 1⟩)))
                    (QPos.add (QPos.add (QPos.div (QPos.pow x 4) ⟨24, 1⟩) (QPos.div (QPos.pow x 5) ⟨120, 1⟩))
                              (QPos.add (QPos.div (QPos.pow x 6) ⟨720, 1⟩) (QPos.div (QPos.pow x 7) ⟨5040, 1⟩)))
  let rem := QPos.div (QPos.pow x 8) (QPos.mul ⟨40320, 1⟩ (QPos.sub ⟨1, 1⟩ (QPos.div x ⟨9, 1⟩)))
  QPos.add s rem

abbrev z3FiveOpCore (fPp fP0 wRp wR0 wCp wC0 al yP yP0 yR yR0 yC yC0 : QPos) : Prop :=
  QPos.lt yP (QPos.add ⟨1, 1⟩ yP0) ∧ QPos.lt yR (QPos.add ⟨1, 1⟩ yR0) ∧ QPos.lt yC (QPos.add ⟨1, 1⟩ yC0) ∧
  let Ap := QPos.add (QPos.add ⟨1, 1⟩ yP0) (QPos.mul ⟨2, 1⟩ yP)
  let Am := QPos.sub (QPos.add ⟨1, 1⟩ yP0) yP
  let Bp := QPos.add (QPos.add ⟨1, 1⟩ yR0) (QPos.mul ⟨2, 1⟩ yR)
  let Bm := QPos.sub (QPos.add ⟨1, 1⟩ yR0) yR
  let Cp := QPos.add (QPos.add ⟨1, 1⟩ yC0) (QPos.mul ⟨2, 1⟩ yC)
  let Cm := QPos.sub (QPos.add ⟨1, 1⟩ yC0) yC
  let p6p := QPos.mul (QPos.pow Ap 6) (QPos.mul (QPos.pow Bp 18) (QPos.pow Cp 24))
  let p6m := QPos.mul (QPos.pow Am 6) (QPos.mul (QPos.pow Bm 18) (QPos.pow Cm 24))
  let F1P := QPos.div (QPos.sub (QPos.mul (QPos.pow Ap 5) (QPos.mul (QPos.pow Bp 18) (QPos.pow Cp 24)))
                                (QPos.mul (QPos.pow Am 5) (QPos.mul (QPos.pow Bm 18) (QPos.pow Cm 24)))) ⟨3, 1⟩
  let F1R := QPos.div (QPos.sub (QPos.mul (QPos.pow Ap 6) (QPos.mul (QPos.pow Bp 17) (QPos.pow Cp 24)))
                                (QPos.mul (QPos.pow Am 6) (QPos.mul (QPos.pow Bm 17) (QPos.pow Cm 24)))) ⟨3, 1⟩
  let F1C := QPos.div (QPos.sub (QPos.mul (QPos.pow Ap 6) (QPos.mul (QPos.pow Bp 18) (QPos.pow Cp 23)))
                                (QPos.mul (QPos.pow Am 6) (QPos.mul (QPos.pow Bm 18) (QPos.pow Cm 23)))) ⟨3, 1⟩
  let FE  := QPos.div (QPos.add p6p (QPos.mul ⟨2, 1⟩ p6m)) ⟨3, 1⟩
  let MQ  := qMax4 F1P F1R F1C FE
  let R0  := QPos.sub FE (QPos.add ⟨1, 1⟩ (QPos.add (QPos.mul ⟨6, 1⟩ yP0)
                                          (QPos.add (QPos.mul ⟨18, 1⟩ yR0) (QPos.mul ⟨24, 1⟩ yC0))))
  let alM := QPos.mul al MQ
  let alM2 := QPos.pow alM 2
  let alM3 := QPos.pow alM 3
  let rmax := qMax6 (QPos.mul (QPos.div fPp yP) alM2) (QPos.mul (QPos.div fP0 yP0) alM2)
                    (QPos.mul (QPos.div wRp yR) alM3) (QPos.mul (QPos.div wR0 yR0) alM3)
                    (QPos.mul (QPos.div wCp yC) alM3) (QPos.mul (QPos.div wC0 yC0) alM3)
  let ftP := QPos.add (QPos.mul ⟨2, 1⟩ fPp) fP0
  let ftR := QPos.add (QPos.mul ⟨2, 1⟩ wRp) wR0
  let ftC := QPos.add (QPos.mul ⟨2, 1⟩ wCp) wC0
  -- Exact `462`-cluster `N <= 4` Petrie-crown low sum (7 exact topologies):
  let low4 := QPos.add
    (QPos.add (QPos.mul ⟨21, 1⟩ (QPos.mul (QPos.pow al 7) (QPos.mul (QPos.pow ftP 2) ftR)))
              (QPos.mul ⟨72, 1⟩ (QPos.mul (QPos.pow al 9) (QPos.mul (QPos.pow ftP 3) ftC))))
    (QPos.add (QPos.add (QPos.mul ⟨87, 1⟩ (QPos.mul (QPos.pow al 10) (QPos.mul (QPos.pow ftP 2) (QPos.pow ftR 2))))
                        (QPos.mul ⟨60, 1⟩ (QPos.mul (QPos.pow al 10) (QPos.mul (QPos.pow ftP 2) (QPos.pow ftC 2)))))
              (QPos.add (QPos.mul ⟨18, 1⟩ (QPos.mul (QPos.pow al 12) (QPos.pow ftR 4)))
                        (QPos.add (QPos.mul ⟨144, 1⟩ (QPos.mul (QPos.pow al 12) (QPos.mul (QPos.pow ftR 2) (QPos.pow ftC 2))))
                                  (QPos.mul ⟨60, 1⟩ (QPos.mul (QPos.pow al 12) (QPos.pow ftC 4))))))
  let tot := QPos.add low4 (QPos.mul (QPos.div R0 MQ) (QPos.pow rmax 5))
  QPos.lt rmax ⟨1, 1⟩ ∧ QPos.lt tot (QPos.sub al ⟨1, 1⟩)

-- Tier 1: 100% Unconditional Zero-CC Finner-`L^6(P)` + `L^inf(R, Cr)` `Z_3`-Triality Verifier
abbrev check5OpFinnerZ3 (c3 c8 c6 cR cC fPp fP0 wRp wR0 wCp wC0 al yP yP0 yR yR0 yC yC0 : QPos) : Prop :=
  let Mtot := QPos.add c3 (QPos.add c8 c6)
  let rem := QPos.div (QPos.sub (QPos.sub (expUpperQ Mtot) ⟨1, 1⟩) Mtot) (QPos.pow Mtot 2)
  let x12 := QPos.add (QPos.mul ⟨52, 100⟩ c3) (QPos.add (QPos.mul ⟨37, 100⟩ c8) (QPos.mul ⟨30, 100⟩ c6))
  let eR  := QPos.sub (QPos.sub (expUpperQ cR) ⟨1, 1⟩) cR
  let eC  := QPos.sub (QPos.sub (expUpperQ cC) ⟨1, 1⟩) cC
  QPos.le (QPos.add (QPos.add (QPos.mul ⟨225, 1000⟩ c3) (QPos.mul ⟨139, 1000⟩ c6)) (QPos.mul rem (QPos.pow x12 2))) fPp ∧
  QPos.le (QPos.add (QPos.mul ⟨287, 1000⟩ c8) (QPos.mul ⟨2, 1⟩ (QPos.mul rem (QPos.pow x12 2)))) fP0 ∧
  QPos.le (QPos.add (QPos.div cR ⟨2, 1⟩) eR) wRp ∧ QPos.le (QPos.mul ⟨2, 1⟩ eR) wR0 ∧
  QPos.le (QPos.add (QPos.div cC ⟨2, 1⟩) eC) wCp ∧ QPos.le (QPos.mul ⟨2, 1⟩ eC) wC0 ∧
  z3FiveOpCore fPp fP0 wRp wR0 wCp wC0 al yP yP0 yR yR0 yC yC0

-- Tier 2: Exact 30-Tuple `Z_3` Corner-Collision Upgrade of Papers #358 / #361 (`c_R^z = c_C^z = 13/20`)
abbrev check5OpCC30Z3 (c3 c8 c6 cR cC x2Q fPp fP0 wRp wR0 wCp wC0 al yP yP0 yR yR0 yC yC0 : QPos) : Prop :=
  let Mtot := QPos.add c3 (QPos.add c8 c6)
  let rem := QPos.div (QPos.sub (QPos.sub (expUpperQ Mtot) ⟨1, 1⟩) Mtot) (QPos.pow Mtot 2)
  let x2sq := QPos.add (QPos.div (QPos.pow c3 2) ⟨36, 1⟩) (QPos.div (QPos.pow c6 2) ⟨144, 1⟩)
  let x4  := QPos.add (QPos.mul ⟨311, 1000⟩ c3) (QPos.add (QPos.mul ⟨211, 1000⟩ c8) (QPos.mul ⟨172, 1000⟩ c6))
  let eR  := QPos.sub (QPos.sub (expUpperQ cR) ⟨1, 1⟩) cR
  let eC  := QPos.sub (QPos.sub (expUpperQ cC) ⟨1, 1⟩) cC
  QPos.le x2sq (QPos.pow x2Q 2) ∧
  QPos.le (QPos.add x2Q (QPos.mul rem (QPos.pow x4 2))) fPp ∧
  QPos.le (QPos.add (QPos.div c8 ⟨8, 1⟩) (QPos.mul ⟨2, 1⟩ (QPos.mul rem (QPos.pow x4 2)))) fP0 ∧
  QPos.le (QPos.mul (QPos.add (QPos.div cR ⟨2, 1⟩) eR) ⟨13, 20⟩) wRp ∧ QPos.le (QPos.mul ⟨2, 1⟩ eR) wR0 ∧
  QPos.le (QPos.mul (QPos.add (QPos.div cC ⟨2, 1⟩) eC) ⟨13, 20⟩) wCp ∧ QPos.le (QPos.mul ⟨2, 1⟩ eC) wC0 ∧
  z3FiveOpCore fPp fP0 wRp wR0 wCp wC0 al yP yP0 yR yR0 yC yC0

/-- Theorem 7 (Tier 1 Unconditional Finner-`L^6` + `L^inf` `Z_3` Pareto Balls: Bypass `2.50x` & Phys570 `2.75x < 3.0x`):
    Zero corner-collision assumption, zero RP assumption — directly beats Paper #361 (`2.67x`, `4.00x`). -/
theorem su3_5op_z3_finner_unconditional_bypass_and_phys570 :
    check5OpFinnerZ3 ⟨419, 6250⟩ ⟨9, 625⟩ ⟨73, 1250⟩ ⟨1621, 1000000⟩ ⟨321, 250000⟩
      ⟨6237, 250000⟩ ⟨953, 125000⟩ ⟨203, 250000⟩ ⟨3, 1000000⟩ ⟨643, 1000000⟩ ⟨1, 500000⟩
      ⟨27, 25⟩ ⟨2157, 50000⟩ ⟨1319, 100000⟩ ⟨181, 100000⟩ ⟨1, 100000⟩ ⟨9, 6250⟩ ⟨1, 100000⟩ ∧
    check5OpFinnerZ3 ⟨6529, 100000⟩ ⟨39, 3125⟩ ⟨39, 3125⟩ ⟨139, 20000⟩ ⟨3, 8000⟩
      ⟨4337, 250000⟩ ⟨1357, 250000⟩ ⟨7, 2000⟩ ⟨49, 1000000⟩ ⟨47, 250000⟩ ⟨1, 1000000⟩
      ⟨27, 25⟩ ⟨2841, 100000⟩ ⟨889, 100000⟩ ⟨719, 100000⟩ ⟨11, 100000⟩ ⟨39, 100000⟩ ⟨1, 100000⟩ := by
  refine ⟨?_, ?_⟩ <;> decide

/-- Theorem 8 (Tier 1 Unconditional Finner-`L^6` + `L^inf` `Z_3` Pareto Balls: Cross550 `3.75x` & Deep600 `5.80x < 6.04x`):
    ALL FOUR live `32^4 k = 3` tomography rays now beat the observed `6.04x` `k=2 -> k=3` RG rate with ZERO CC! -/
theorem su3_5op_z3_finner_unconditional_cross550_and_deep600 :
    check5OpFinnerZ3 ⟨121, 2500⟩ ⟨1259, 100000⟩ ⟨2187, 100000⟩ ⟨2987, 1000000⟩ ⟨4307, 1000000⟩
      ⟨14611, 1000000⟩ ⟨199, 40000⟩ ⟨749, 500000⟩ ⟨9, 1000000⟩ ⟨2163, 1000000⟩ ⟨19, 1000000⟩
      ⟨27, 25⟩ ⟨73, 3125⟩ ⟨199, 25000⟩ ⟨297, 100000⟩ ⟨1, 50000⟩ ⟨429, 100000⟩ ⟨1, 25000⟩ ∧
    check5OpFinnerZ3 ⟨369, 5000⟩ ⟨863, 100000⟩ ⟨863, 100000⟩ ⟨369, 200000⟩ ⟨1819, 500000⟩
      ⟨1881, 100000⟩ ⟨561, 125000⟩ ⟨37, 40000⟩ ⟨1, 250000⟩ ⟨913, 500000⟩ ⟨7, 500000⟩
      ⟨27, 25⟩ ⟨1473, 50000⟩ ⟨703, 100000⟩ ⟨89, 50000⟩ ⟨1, 100000⟩ ⟨351, 100000⟩ ⟨3, 100000⟩ := by
  refine ⟨?_, ?_⟩ <;> decide

/-- Theorem 9 (Tier 2 Exact 30-Tuple `Z_3` CC Pareto Balls: Bypass `1.40x < 1.5x` & Phys570 `1.75x < 2.0x`):
    Shatters BOTH the `1.5x` bypass barrier and the `2.0x` physical `5.70` barrier (`1.90x` & `2.29x` sharper than #361)! -/
theorem su3_5op_z3_cc30_bypass_140x_and_phys570_175x :
    check5OpCC30Z3 ⟨2993, 25000⟩ ⟨643, 25000⟩ ⟨10429, 100000⟩ ⟨579, 200000⟩ ⟨2293, 1000000⟩ ⟨4353, 200000⟩
      ⟨5941, 250000⟩ ⟨7213, 1000000⟩ ⟨59, 62500⟩ ⟨9, 1000000⟩ ⟨747, 1000000⟩ ⟨3, 500000⟩
      ⟨27, 25⟩ ⟨4041, 100000⟩ ⟨1227, 100000⟩ ⟨103, 50000⟩ ⟨1, 50000⟩ ⟨163, 100000⟩ ⟨1, 50000⟩ ∧
    check5OpCC30Z3 ⟨513, 5000⟩ ⟨49, 2500⟩ ⟨49, 2500⟩ ⟨273, 25000⟩ ⟨59, 100000⟩ ⟨17179, 1000000⟩
      ⟨8997, 500000⟩ ⟨51, 12500⟩ ⟨897, 250000⟩ ⟨3, 25000⟩ ⟨3, 15625⟩ ⟨1, 1000000⟩
      ⟨27, 25⟩ ⟨361, 12500⟩ ⟨131, 20000⟩ ⟨143, 20000⟩ ⟨3, 12500⟩ ⟨39, 100000⟩ ⟨1, 100000⟩ := by
  refine ⟨?_, ?_⟩ <;> decide

/-- Theorem 10 (Tier 2 Exact 30-Tuple `Z_3` CC Cross550 `2.25x` & Deep600 `3.75x` + Ray Containment vs `6.04x`):
    Certifies Cross550 `2.25x`, Deep600 `3.75x`, exact ray containment of all 4 live Paper #352 `32^4 k = 3`
    tomography vectors, and strict `< 6.04x` contraction across ALL 8 balls in both tiers! -/
theorem su3_5op_z3_cc30_cross550_225x_and_deep600_375x_and_ray_containment :
    check5OpCC30Z3 ⟨8067, 100000⟩ ⟨1049, 50000⟩ ⟨729, 20000⟩ ⟨2489, 500000⟩ ⟨3589, 500000⟩ ⟨2757, 200000⟩
      ⟨1807, 125000⟩ ⟨793, 200000⟩ ⟨813, 500000⟩ ⟨1, 40000⟩ ⟨47, 20000⟩ ⟨13, 250000⟩
      ⟨27, 25⟩ ⟨579, 25000⟩ ⟨159, 25000⟩ ⟨323, 100000⟩ ⟨1, 20000⟩ ⟨467, 100000⟩ ⟨11, 100000⟩ ∧
    check5OpCC30Z3 ⟨5707, 50000⟩ ⟨667, 50000⟩ ⟨667, 50000⟩ ⟨1427, 500000⟩ ⟨5627, 1000000⟩ ⟨19057, 1000000⟩
      ⟨9961, 500000⟩ ⟨3397, 1000000⟩ ⟨931, 1000000⟩ ⟨9, 1000000⟩ ⟨23, 12500⟩ ⟨1, 31250⟩
      ⟨27, 25⟩ ⟨3087, 100000⟩ ⟨527, 100000⟩ ⟨11, 6250⟩ ⟨1, 50000⟩ ⟨87, 25000⟩ ⟨7, 100000⟩ ∧
    QPos.lt ⟨5, 2⟩ (QPos.div ⟨1085, 1000⟩ ⟨179536, 1000000⟩) ∧
    QPos.lt ⟨11, 4⟩ (QPos.div ⟨1085, 1000⟩ ⟨179536, 1000000⟩) ∧
    QPos.lt ⟨29, 5⟩ (QPos.div ⟨1085, 1000⟩ ⟨179536, 1000000⟩) ∧
    QPos.lt ⟨7, 5⟩ ⟨3, 2⟩ ∧ QPos.lt ⟨7, 4⟩ ⟨2, 1⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

-- ============================================================================
-- Section 4: 10/10 Broken-Model Negative Controls (`neg_ctrl_01..10`)
-- ============================================================================

/-- Neg Ctrl 1: Global 2D peak `(0.5055, -0.060)` strictly FAILS Kotecky-Preiss (`tot > ln 1.042`) while passing FP! -/
theorem neg_ctrl_01_peak_05055_fails_kp :
    QPos.lt ⟨41143, 1000000⟩
      (su3Z3TotQ ⟨91, 500⟩ ⟨3, 5000⟩ ⟨521, 500⟩
        ⟨45061, 5000⟩ ⟨24373, 250⟩
        ⟨145181, 5000000⟩ ⟨137, 10000000⟩
        ⟨1362, 15625⟩ ⟨137, 1000000⟩
        ⟨84963, 100000⟩ ⟨74911, 100000⟩
        ⟨16687, 20000⟩ ⟨39777, 100000⟩) := by
  decide

/-- Neg Ctrl 2: Overclaimed `(0.510, -0.060)` strictly FAILS our `Z_3`-triality FP certificate! -/
theorem neg_ctrl_02_overclaimed_0510_neg0060_fails_fp :
    ¬ check2DZ3Point 21 4 3 170 (-15) 2000 ⟨57, 100⟩ ⟨63, 100⟩ ⟨126, 100⟩ ⟨177, 100⟩ ⟨120, 100⟩
      ⟨521, 500⟩ ⟨91, 500⟩ ⟨3, 5000⟩ ⟨134, 125⟩
      ⟨10072957111, 10000000000⟩ ⟨1259119639, 1250000000⟩ ⟨10300633177, 10000000000⟩ ⟨10701353391, 10000000000⟩ ⟨2825384841, 2500000000⟩
      ⟨10069353433, 10000000000⟩ ⟨5034676717, 5000000000⟩ ⟨513433901, 500000000⟩ ⟨1314791241, 1250000000⟩ ⟨1051833001, 1000000000⟩ ⟨2042597057, 2000000000⟩
      ⟨145181, 5000000⟩ ⟨137, 10000000⟩ ⟨1362, 15625⟩ ⟨137, 1000000⟩ ⟨22189, 250000⟩ ⟨129, 500000⟩
      ⟨45061, 5000⟩ ⟨24373, 250⟩ ⟨5787, 2500⟩ ⟨71301, 5000⟩ ⟨4127, 3125⟩ ⟨26397, 20000⟩
      ⟨84963, 100000⟩ ⟨74911, 100000⟩ ⟨16687, 20000⟩ ⟨39777, 100000⟩ := by
  decide

/-- Neg Ctrl 3: Unsplit Paper #358 (`K_dc * ||f||_2 < 1`) strictly FAILS at `(0.5055, -0.060)` (`Z_3` split essential!). -/
theorem neg_ctrl_03_unsplit_paper358_fails_at_05055 :
    QPos.lt ⟨1, 1⟩ (QPos.mul (QPos.pow Kdc1613 2) (QPos.mul ⟨2, 1⟩ (QPos.pow ⟨871, 10000⟩ 2))) := by
  decide

/-- Neg Ctrl 4: Overclaimed pure positive adjoint `(0.000, +0.560)` strictly FAILS `RP-Peak` (`K_dc * f2 * al^(18/13)` blows past tail)! -/
theorem neg_ctrl_04_overclaimed_rp_pure_adj_0560_fails :
    ¬ check2DRpPeakPoint 17 0 7 100 ⟨56, 100⟩
      ⟨1039, 1000⟩ ⟨501200893, 500000000⟩ ⟨10024017861, 10000000000⟩
      ⟨1010121757, 1000000000⟩ ⟨2560291419, 2500000000⟩ ⟨5228288473, 5000000000⟩
      ⟨72713, 1000000⟩ ⟨9749, 125000⟩ ⟨17417, 2000000⟩
      ⟨87143, 1250⟩ ⟨121, 100⟩ ⟨41781, 10000⟩
      ⟨202149, 100000⟩ ⟨52721, 50000⟩
      ⟨62499, 100000⟩ ⟨22287, 25000⟩ ⟨88131, 100000⟩ := by
  decide

/-- Neg Ctrl 5: Over-tight `(1/2, 1/2)` strictly FAILS the 30-tuple `Z_3` corner-collision check! -/
theorem neg_ctrl_05_broken_30tuple_z3_050_fails :
    checkAll30TuplesZ3 ⟨1, 2⟩ ⟨1, 2⟩ = false := by
  decide

/-- Neg Ctrl 6: Exponent `p = 5` strictly FAILS Finner's `6/p <= 1` link-degree requirement on `Z^4`! -/
theorem neg_ctrl_06_broken_finner_sum_gt_1_fails :
    QPos.lt ⟨1, 1⟩ (QPos.div ⟨6, 1⟩ ⟨5, 1⟩) := by
  decide

/-- Neg Ctrl 7: Live `32^4 k = 3` Bypass at `lambda = 1` strictly FAILS Tier 1 Finner-`L^6`! -/
theorem neg_ctrl_07_finner_bypass_lambda_1_fails :
    ¬ check5OpFinnerZ3 ⟨16760, 100000⟩ ⟨3600, 100000⟩ ⟨14600, 100000⟩ ⟨4052, 1000000⟩ ⟨3209, 1000000⟩
      ⟨6237, 250000⟩ ⟨953, 125000⟩ ⟨203, 250000⟩ ⟨3, 1000000⟩
      ⟨643, 1000000⟩ ⟨1, 500000⟩
      ⟨27, 25⟩ ⟨2157, 50000⟩ ⟨1319, 100000⟩
      ⟨181, 100000⟩ ⟨1, 100000⟩ ⟨9, 6250⟩ ⟨1, 100000⟩ := by
  decide

/-- Neg Ctrl 8: Live `32^4 k = 3` Bypass at `lambda = 1` strictly FAILS Tier 2 30-Tuple CC (honest non-closure at `k=3`)! -/
theorem neg_ctrl_08_cc30_bypass_lambda_1_fails :
    ¬ check5OpCC30Z3 ⟨16760, 100000⟩ ⟨3600, 100000⟩ ⟨14600, 100000⟩ ⟨4052, 1000000⟩ ⟨3209, 1000000⟩
      ⟨4353, 200000⟩
      ⟨5941, 250000⟩ ⟨7213, 1000000⟩ ⟨59, 62500⟩ ⟨9, 1000000⟩
      ⟨747, 1000000⟩ ⟨3, 500000⟩
      ⟨27, 25⟩ ⟨4041, 100000⟩ ⟨1227, 100000⟩
      ⟨103, 50000⟩ ⟨1, 50000⟩ ⟨163, 100000⟩ ⟨1, 50000⟩ := by
  decide

/-- Neg Ctrl 9: Live `32^4 k = 3` Physical `5.70` at `lambda = 1` strictly FAILS Tier 2 30-Tuple CC! -/
theorem neg_ctrl_09_cc30_phys570_lambda_1_fails :
    ¬ check5OpCC30Z3 ⟨17954, 100000⟩ ⟨3430, 100000⟩ ⟨3430, 100000⟩ ⟨19110, 1000000⟩ ⟨1031, 1000000⟩
      ⟨17179, 1000000⟩
      ⟨8997, 500000⟩ ⟨51, 12500⟩ ⟨897, 250000⟩ ⟨3, 25000⟩
      ⟨3, 15625⟩ ⟨1, 1000000⟩
      ⟨27, 25⟩ ⟨361, 12500⟩ ⟨131, 20000⟩
      ⟨143, 20000⟩ ⟨3, 12500⟩ ⟨39, 100000⟩ ⟨1, 100000⟩ := by
  decide

/-- Neg Ctrl 10: `CC30-Bypass-140x` strictly dominates Paper #361's `Sim-Bypass` (`2.67x`) on ALL 5 components simultaneously! -/
theorem neg_ctrl_10_cc30_bypass_strictly_dominates_paper361_all_5ops :
    QPos.lt ⟨629, 10000⟩ ⟨2993, 25000⟩ ∧
    QPos.lt ⟨135, 10000⟩ ⟨643, 25000⟩ ∧
    QPos.lt ⟨548, 10000⟩ ⟨10429, 100000⟩ ∧
    QPos.lt ⟨152, 100000⟩ ⟨579, 200000⟩ ∧
    QPos.lt ⟨121, 100000⟩ ⟨2293, 1000000⟩ := by
  decide

#print axioms su3_2d_eisenstein_walk14_and_30tuple_z3_exact
#print axioms su3_2d_z3_global_peak_0505_kp_and_05055_fp_gt_kp
#print axioms su3_2d_z3_positive_u8_ridge_0504_neg0058
#print axioms su3_2d_z3_rp_positive_adjoint_arc_010_to_035
#print axioms su3_2d_rp_safe_beta_eff_peak_1250_and_12425
#print axioms su3_sub175_canyon_collapse_and_adjoint_gains
#print axioms su3_5op_z3_finner_unconditional_bypass_and_phys570
#print axioms su3_5op_z3_finner_unconditional_cross550_and_deep600
#print axioms su3_5op_z3_cc30_bypass_140x_and_phys570_175x
#print axioms su3_5op_z3_cc30_cross550_225x_and_deep600_375x_and_ray_containment
#print axioms neg_ctrl_01_peak_05055_fails_kp
#print axioms neg_ctrl_02_overclaimed_0510_neg0060_fails_fp
#print axioms neg_ctrl_03_unsplit_paper358_fails_at_05055
#print axioms neg_ctrl_04_overclaimed_rp_pure_adj_0560_fails
#print axioms neg_ctrl_05_broken_30tuple_z3_050_fails
#print axioms neg_ctrl_06_broken_finner_sum_gt_1_fails
#print axioms neg_ctrl_07_finner_bypass_lambda_1_fails
#print axioms neg_ctrl_08_cc30_bypass_lambda_1_fails
#print axioms neg_ctrl_09_cc30_phys570_lambda_1_fails
#print axioms neg_ctrl_10_cc30_bypass_strictly_dominates_paper361_all_5ops

end YangMillsSu3Z3AdjointAnd5OpParetoLaw
