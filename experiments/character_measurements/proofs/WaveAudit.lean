import Std

/- Independent executable checks of saved rows. This verifier uses the Lean
   library and the host's floating-point functions. Numerical agreement here
   is a regression test, separate from the proofs in Waves.lean. -/
namespace CheckWaves

abbrev Row := Array Int
abbrev Rows := Array Row

def ensure (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw <| IO.userError msg

def readRows (name : String) : IO Rows := do
  let lines ← IO.FS.lines s!"evidence/waves/{name}.tsv"
  lines.mapM fun line => (line.splitOn "\t").toArray.mapM fun field =>
    match field.toInt? with
    | some v => pure v
    | none => throw (IO.userError s!"{name} has a non-integer field")

/-- Mark multiples by a sieve, then generate powers by multiplication. -/
def answers : IO Rows := do
  let a ← readRows "labels"
  ensure (a.size == 4095) "label row count"
  let mut seen := Array.replicate 4097 false
  let mut weight : Array Nat := Array.replicate 4097 0
  for p in [2:4097] do
    unless seen[p]! do
      for m in [1:4096/p+1] do seen := seen.set! (m*p) true
      let mut x := p
      for _ in [0:13] do
        if x > 4096 then break
        weight := weight.set! x p
        x := x * p
  for n in [2:4097] do
    let p := weight[n]!
    let y := if p == 0 then 0 else (p.toFloat.log * 1.0e9).round.toInt64.toInt
    ensure (a[n-2]! == #[↑n, ↑p, y]) s!"sieve label at {n}"
  IO.println "PASS 4095 integers checked by sieve, repeated powers and independent log"
  return a

def answer (v : Int) : Bool := 2*v > 693147181

def ranges : Array (Nat × Nat) :=
  #[(2,32), (33,128), (129,512), (2,512), (513,1024), (2,1024),
    (1025,2048), (2,2048), (2049,4096), (2,4096)]

def checkScores (name : String) (label : Rows) (size : Nat) : IO Rows := do
  let pred ← readRows name
  let errors ← readRows (name ++ "-errors")
  let scores ← readRows (name ++ "-scores")
  let groups := if size == 511 then 4 else 10
  ensure (pred.size == size && errors.size == size && scores.size == groups*6) name
  let mut bad := #[]
  for i in [0:size] do
    let x := pred[i]!
    let a := label[i]!
    ensure (x.size == 7 && x[0]! == a[0]!) s!"{name} sequence {i}"
    let mut mask : Nat := 0
    for j in [0:6] do
      if answer x[j+1]! != (a[1]! != 0) then mask := mask + 2^j
    ensure (errors[i]! == #[x[0]!,↑mask]) s!"{name} error mask {i}"
    if mask.testBit 4 then bad := bad.push (a.push x[5]!)
  if size > 511 then
    ensure ((← readRows (name ++ "-misses")) == bad) s!"{name} misses"
  for g in [0:groups] do
    let (lo,hi) := ranges[g]!
    for j in [0:6] do
      let mut counts : Row := #[0,0,0,0]
      let mut total := 0
      let mut maxD := 0
      let mut maxN := lo
      let mut near := 10^16
      let mut nearN := lo
      for n in [lo:hi+1] do
        let y := label[n-2]![2]!
        let p := pred[n-2]![j+1]!
        let idx := (if answer p then 0 else 2) + (if y == 0 then 1 else 0)
        counts := counts.modify idx (· + 1)
        let d := (p-y).natAbs
        total := total + d
        if d > maxD then
          maxD := d
          maxN := n
        let nd := (2*p-693147181).natAbs
        if nd < near then
          near := nd
          nearN := n
      let detail : Row := #[↑total,↑maxD,↑maxN,↑(total / (hi+1-lo)),↑near,↑nearN]
      ensure (scores[g*6+j]! == #[↑g,↑j] ++ counts ++ detail) s!"{name} score {g}/{j}"
  IO.println s!"PASS {name} masks for {size} integers and all {groups*6} score rows"
  return pred

structure Tone where
  t : Float
  phi : Float
  amp : Float
  deriving Inhabited

def tone (t : Float) : Tone :=
  ⟨t, (2*t).atan, 2 / (0.25+t*t).sqrt⟩

def frequencies : IO (Array Tone × Array Tone) := do
  let a ← readRows "search"
  let b ← readRows "prefix"
  ensure (a.size == 16628 && b.size == 512) "height row counts"
  let mut last := 10000000000
  let mut orig := #[]
  let mut other := #[]
  for (r,i) in a.zipIdx do
    ensure (r.size == 2 && r[0]! > last && r[0]! < 15360000000000 &&
      r[1]! ≥ 0 && r[1]! ≤ 100000) s!"frequency {i+1}"
    last := r[0]!
    if i < b.size then ensure (b[i]! == #[↑(i+1),last]) s!"direct scan {i+1}"
    if i < 16384 then
      let t := (Float.ofInt last) / 1.0e9
      orig := orig.push (tone t)
      other := other.push (tone (t+1))
  IO.println "PASS height order, recorded residual caps and 512 direct comparisons"
  return (orig,other)

/-- Use polar form with one phase offset, and weight each term directly.
    Omega instead uses both sine and cosine and averages the partial sums. -/
@[inline] def step (a b la lb : Float) (w : Tone) : Float :=
  w.amp * (a * (w.t * la - w.phi).cos - b * (w.t * lb - w.phi).cos)

def err (n : Nat) (v : Float) (target : Int) : IO Nat := do
  ensure v.isFinite s!"non-finite estimate at {n}"
  let w := (v * 1.0e9).round.toInt64.toInt
  ensure ((w-target).natAbs ≤ 2 && answer w == answer target) s!"wave at {n}, {w} vs {target}"
  return (w-target).natAbs

def verify (short sharp taper : Rows) : IO Unit := do
  let (orig,other) ← frequencies
  let mut high := 0
  let mut count := 0
  for n in [2:4097] do
    let a := n.toFloat - 0.5
    let b := n.toFloat + 0.5
    let ra := a.sqrt
    let rb := b.sqrt
    let la := a.log
    let lb := b.log
    let mut s := 1 - 0.5 * ((1-1/(b*b))/(1-1/(a*a))).log
    let mut shifted := s
    let mut w := s
    let mut move := s
    if n ≤ 512 then
      high := max high (← err n s short[n-2]![1]!)
      count := count + 1
    let mut m := 512
    let mut j := 1
    for i in [0:16384] do
      let v := step ra rb la lb orig[i]!
      let z := step ra rb la lb other[i]!
      s := s + v
      shifted := shifted + z
      let k := i + 1
      if n ≤ 512 then
        if k == 8 || k == 32 || k == 128 || k == 512 then
          let col := if k == 8 then 2 else if k == 32 then 3 else if k == 128 then 4 else 5
          high := max high (← err n s short[n-2]![col]!)
          count := count + 1
        if k == 512 then
          high := max high (← err n shifted short[n-2]![6]!)
          count := count + 1
      if k == 512 then
        w := s
        move := shifted
      if k > m then
        let coef := (2*m-i).toFloat / m.toFloat
        w := w + coef * v
        move := move + coef * z
        if k == 2*m then
          high := max high (← err n s sharp[n-2]![j]!)
          high := max high (← err n w taper[n-2]![j]!)
          count := count + 2
          if j == 5 then
            high := max high (← err n shifted sharp[n-2]![6]!)
            high := max high (← err n move taper[n-2]![6]!)
            count := count + 2
          w := s
          move := shifted
          j := j+1
          m := k
  ensure (count == 511*6+4095*12) "numeric coverage"
  IO.println s!"PASS {count} polar estimates, all decisions identical, peak rounded difference {high} in 10^-9 units"

end CheckWaves

open CheckWaves in
def main : IO Unit := do
  let labels ← answers
  let small ← checkScores "short" labels 511
  let full ← checkScores "sharp" labels 4095
  let avg ← checkScores "taper" labels 4095
  ensure (avg[4092-2]![5]! == 2157196550 && avg[4096-2]![5]! == 793891209 &&
    labels[4092-2]![1]! == 0 && labels[4096-2]![1]! == 2)
    "threshold witnesses"
  IO.println "PASS saved operands and labels for PrimeWaves.cut_impossible"
  verify small full avg
