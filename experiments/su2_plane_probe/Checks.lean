import Std

/- Core-only, over any linearly ordered field (in particular the reals).
   Analytic inputs are listed in README.md. No new Lean axioms. -/
open Lean.Grind
open Std

namespace PlaneProbe
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

-- The square comparison also transfers the strict Archimedean pi bound
-- from squared quantities to actual half-side lengths.
theorem lt_from_squares (x y : K) (hy : 0 ≤ y) (hs : x^2 < y^2) : x < y := by
  apply Classical.byContradiction
  intro h
  have := OrderedRing.mul_nonneg (a := x-y) (b := x+y) (by grind) (by grind)
  grind

theorem disk_offset (dx y r : K) (hr : 0 ≤ r) (hd : dx^2+y^2 ≤ r^2) :
    -r ≤ dx ∧ dx ≤ r := by
  have sy := OrderedRing.sq_nonneg (a := y)
  constructor
  · apply Classical.byContradiction
    intro h
    have := OrderedRing.mul_pos (a := -dx-r) (b := -dx+r) (by grind) (by grind)
    grind
  · apply Classical.byContradiction
    intro h
    have := OrderedRing.mul_pos (a := dx-r) (b := dx+r) (by grind) (by grind)
    grind

-- In units of 1/D, the center is (c,0). The disk gives |dx| ≤ r and
-- dx²+y² ≤ r². Strict polynomial margins imply containment/separation.
theorem disk_certificate (c r D dx y h : K)
    (hc : 0 < c) (hb : dx ≤ r) (hl : -r ≤ dx)
    (hd : dx^2 + y^2 ≤ r^2)
    (ho : (c+r)^2 < D^2) (hs : h < c-r) :
    (c+dx)^2 + y^2 < D^2 ∧ h < c+dx := by
  have hh := OrderedRing.mul_nonneg (a := c) (b := r-dx) (by grind) (by grind)
  constructor <;> grind

-- For the selected and benchmark probes D is respectively 64 and 50.
-- h = D*sqrt(pi)/2. 7*pi < 22 supplies the final square-side comparison.
theorem numeric_margins :
    (60+3)^2 < 64^2 ∧ 22*64^2 < 28*(60-3)^2 ∧
    (47+1)^2 < 50^2 ∧ 22*50^2 < 28*(47-1)^2 ∧
    8 < 16-1 ∧ 22*8^2 < 28*(16-1)^2 := by decide

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem variance_factor (u : K) :
    1 + 3*u^4 - 4*u^3 = (1-u)^2 * (1+2*u+3*u^2) := by grind

theorem variance_positive (u : K) (hp : 0 < u) (hu : u < 1) :
    0 < 1 + 3*u^4 - 4*u^3 := by
  rw [variance_factor]
  have hs := OrderedRing.mul_pos (a := 1-u) (b := 1-u) (by grind) (by grind)
  have hsq := OrderedRing.sq_nonneg (a := u)
  exact OrderedRing.mul_pos (by grind) (by grind)

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem covariance_reduction (k m s : K) :
    k*s - (k*m)*m = k*(s-m^2) := by grind

omit [LawfulOrderLT K] in
theorem nested_strict (k v : K) (hk : 0 < k) (hv : 0 < v) :
    0 < k*v := OrderedRing.mul_pos hk hv

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem independent_zero (m n : K) : m*n-m*n = 0 := by grind

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem translated_offset (x o d : K) : (x+d)-(o+d) = x-o := by grind

-- Both arc descriptions are evaluated in turns before applying (cos,sin).
omit [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem full_eq_split [DecidableLE K] (t half : K) :
    (if t ≤ half then t else half+(t-half)) = t := by split <;> grind

theorem every_probe {H P Y : Type} (O : H → P → Y) {f g : H} (h : f=g) :
    ∀ p, O f p = O g p := by intro p; rw [h]

theorem witness_refutes_merge {H P Y : Type} (O : H → P → Y) (f g : H)
    (p : P) (h : O f p ≠ O g p) : ¬ (∀ c, O f c = O g c) :=
  fun tied => h (tied p)
end PlaneProbe
