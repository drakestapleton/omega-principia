import Std

/- Independent executable audit of the saved Omega rows. Natural numbers in this
   program are arbitrary precision. This is a data check, separate from the
   theorems in Characters, Planck and Participation. Run from the package root. -/
namespace Audit

def ensure (good : Bool) (reason : String) : IO Unit := do
  if !good then throw (IO.userError reason)

def rows (path : String) : IO (Array (Array Int)) := do
  let raw ← IO.FS.lines path
  raw.mapM fun s => (s.splitOn "\t").toArray.mapM fun field =>
    match field.toInt? with
    | some v => pure v
    | none => throw (IO.userError s!"bad field in {path}")

def least (n : Nat) : Nat := Id.run do
  for d in [2:6200] do
    if d*d > n then break
    if n%d == 0 then return d
  return n

def primePower (n : Nat) : Nat × Nat := Id.run do
  let p := least n
  let mut power := 1
  for e in [1:27] do
    power := power * p
    if power == n then return (p,e)
    if power > n then break
  return (0,0)

def squares (d : Nat) : Array Bool := Id.run do
  let mut ar := Array.replicate d false
  for j in [1:d/2+1] do ar := ar.set! (j*j%d) true
  return ar

def scale : Nat := 10^18
-- 21 exact rational powers before rounding. Tail after z^41 is below 10^-18.
def logPart (u v : Nat) : Nat := Id.run do
  let mut val := 0
  for i in [0:21] do
    let j := 2*i+1
    val := val + (2*scale*u^j) / (j*v^j)
  return val

def tinyLog (p : Nat) : Nat × Nat :=
  let j := p.log2
  let a := 2^j
  let lo := j * logPart 1 3 + logPart (p-a) (p+a)
  (lo, lo + (j+1)*22)

def weightTape : IO Unit := do
  let ds := ((List.range 54).map (fun t => 9239+18480*t) |>.filter
      (fun d => least d == d)).take 7
  let tables := ds.map squares
  let f ← rows "evidence/factors.tsv"
  let w ← rows "evidence/weights.tsv"
  let r ← rows "evidence/differences.tsv"
  let y ← rows "examples/weighted.tsv"
  let z ← rows "evidence/weighted-modes.tsv"
  let a ← rows "examples/seven.tsv"
  ensure (ds.length == 7 && f.size == w.size+1 && r.size == 7 && y.size == 6 &&
    z.size == 6 && f[0]! == (ds.map Int.ofNat).toArray) "factor header"
  let mut hist := Array.replicate 4 (Array.replicate 128 (0 : Int))
  let mut k := 0
  let x := 1+2048*18480
  for j in [1:2049] do
    let n := 1+j*18480
    let (p,e) := primePower n
    if e == 0 then continue
    ensure (k < w.size) "absent prime power"
    let mask : Nat := (tables.zipIdx.map fun (ar,i) => if ar[n%ar.size]! then 0 else 2^i).sum
    let row := w[k]!
    ensure (row.size == 8 && row.extract 0 4 == #[↑n, ↑p, ↑e, ↑mask] &&
      f[k+1]! == #[↑n, ↑e, ↑mask] && row.all (· ≥ 0)) s!"factor {n}"
    let (l,u) := tinyLog p
    ensure (row[4]!.toNat * 10^9 ≤ l && u ≤ row[5]!.toNat * 10^9) s!"log {n}"
    let den := (10^6)*n*x
    ensure (row[6]!.toNat * den ≤ l*(x-n) && u*(x-n) ≤ row[7]!.toNat * den)
      s!"weight {n}"
    for q in [0:4] do
      let v := if q == 0 then (if e == 1 then 1 else 0) else if q == 1 then 1 else row[q+4]!
      let h := hist[q]!
      hist := hist.set! q (h.set! mask (h[mask]! + v))
    k := k+1
  ensure (k == w.size) "extra prime powers"
  for i in [0:2] do
    ensure ((a[i]!).extract 2 130 == hist[i]! && (y[i]!).extract 2 130 == hist[i+2]!)
      "histogram"
  for i in [0:7] do
    let m := 2^i
    ensure (r[i]![0]! == (ds[i]! : Nat)) "modulus"
    for q in [0:2] do
      let mut total := (0 : Int)
      for b in [0:128] do
        if b &&& m != 0 then total := total + 2*hist[q+2]![b]!
      ensure (total == r[i]![q+1]! && total == z[q]![2]! - z[q]![2+m]!)
        s!"direction {i} endpoint {q}"
  ensure (z[2]![2]! - z[2]![3]! < z[4]![2]! - z[4]![3]! &&
    z[3]![2]! - z[3]![3]! < z[4]![2]! - z[4]![3]!) "weighted separation"
  IO.println s!"PASS {k} prime powers, trial division, half-square tables, rational log and weight enclosures, 7 projections"

def heatTape : IO Unit := do
  let h ← rows "evidence/heat.tsv"
  ensure (h.size == 7) "heat rows"
  for (row,i) in h.zipIdx do
    let cap := 2 * 4^i
    let mut count := 0
    let mut lo := 0
    let mut hi := 0
    let mut p := scale
    let mut q := scale
    for n in [1:cap+1] do
      let d := n^4
      lo := lo + scale / d
      hi := hi + (scale+d-1)/d
      if n ≥ 2 && least n == n then
        count := count + 1
        p := (p*d) / (d-1)
        q := (q*d+d-2) / (d-1)
    let den := 3*cap^3
    let tail := (scale+den-1)/den
    ensure (row == (#[cap,count,6*lo,6*(hi+tail),6*p,6*(q+tail)] : Array Nat).map Int.ofNat)
      s!"heat bound at {cap}"
    ensure (max lo p ≤ min hi q + tail) s!"miss at {cap}"
  IO.println "PASS 7 direct and prime-product enclosures, including 8192"

abbrev Entry := Int × Int
abbrev Matrix := Array (Array Entry)

def squareMatrix (f : Nat → Nat → Entry) : Matrix :=
  ((List.range 3).map fun i => ((List.range 3).map (f i)).toArray).toArray

def mul (a b : Matrix) := squareMatrix fun i j =>
  (List.range 3).foldl (fun (s : Entry) k =>
    let (u,v) := a[i]![k]!
    let (x,y) := b[k]![j]!
    (s.1+u*x-v*y, s.2+u*y+v*x)) (0,0)

def adj (a : Matrix) := squareMatrix fun i j => (a[j]![i]!.1,-a[j]![i]!.2)
def eye := squareMatrix fun i j => if i == j then (1,0) else (0,0)
def diag := squareMatrix fun i j =>
  if i != j then (0,0) else if i == 2 then (-1,0) else (0,1)
def cyc := squareMatrix fun i j => if i == (j+1)%3 then (1,0) else (0,0)
def tr (a : Matrix) : Entry :=
  (List.range 3).foldl (fun p j => (p.1+a[j]![j]!.1,p.2+a[j]![j]!.2)) (0,0)

def words : IO Unit := do
  let data ← rows "examples/seven.tsv"
  ensure (data.size == 8 && mul diag (adj diag) == eye && mul cyc (adj cyc) == eye &&
    mul cyc diag != mul diag cyc) "generators"
  for kind in [0:2] do
    for mask in [0:128] do
      let mut mat := eye
      for t in [0:7] do
        let a := if kind == 1 && t%2 == 1 then cyc else diag
        mat := mul (if mask.testBit t then adj a else a) mat
      let a := 4 + 2*kind
      ensure (tr mat == (data[a]![mask+2]!,data[a+1]![mask+2]!)) s!"trace {kind} {mask}"
      ensure (tr mat == tr (mul (mul cyc mat) (adj cyc))) s!"basis {kind} {mask}"
  IO.println "PASS 256 dense Gaussian-integer trace products and cyclic changes of basis"

def thresholds : IO Unit := do
  let w ← rows "examples/weights.tsv"
  let c ← rows "evidence/count.tsv"
  ensure (w.size == c.size) "count header"
  for (r,i) in w.zipIdx do
    let v := (r.toList.drop 2)
    let s := v.sum
    let t := (v.map (· ^ 2)).sum
    let u := (v.map (· ^ 3)).sum
    let k : Int := (v.filter (· > 0)).length
    ensure (c[i]! == #[r[0]!, r[1]!, k, s, t, u, s*s, t, s*s-t]) s!"count {i}"
  let gaps ← rows "examples/gaps.tsv"
  let bands ← rows "evidence/bands.tsv"
  ensure (bands.size == 16*gaps.size) "band rows"
  for (r,i) in gaps.zipIdx do
    for m in [1:17] do
      let p : Int := 2^m
      let v := (r.toList.drop 2).map fun x =>
        if x == 0 then 2 else if x.natAbs ≤ m*693147180 then (if x > 0 then 0 else 1)
        else if x.natAbs ≥ m*693147181 then (if x > 0 then 4 else 5) else 3
      let hist := ((List.range 6).map (fun t => Int.ofNat (v.count t))).toArray
      ensure (bands[16*i+m-1]! == #[r[0]!,r[1]!,↑m,(1+p)^2,1+p^2] ++ hist) "band"
  IO.println "PASS moment ratios and all pair thresholds"

end Audit

def main : IO Unit := do
  Audit.weightTape
  Audit.heatTape
  Audit.words
  Audit.thresholds
