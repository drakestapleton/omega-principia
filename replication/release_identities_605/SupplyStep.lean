-- The extracted T1 and register rotation in src/omsci_cortex_supply_audit.om.
-- Word operations are parameters, so the equality also holds for uint32 wrap.
namespace SupplyStep

variable {W : Type}

structure Registers (W : Type) where
  a : W
  b : W
  c : W
  d : W
  e : W
  f : W
  g : W
  h : W

variable (plus : W → W → W) (s1 s0 : W → W)
  (choose majority : W → W → W → W)

def original (r : Registers W) (k w : W) : Registers W :=
  let oldE := r.e
  let oldF := r.f
  let oldG := r.g
  let t1 := plus (plus r.h (s1 oldE)) (choose oldE oldF oldG)
  let t1 := plus (plus t1 k) w
  let t2 := plus (s0 r.a) (majority r.a r.b r.c)
  ⟨plus t1 t2, r.a, r.b, r.c, plus r.d t1, oldE, oldF, oldG⟩

def firstTerm (r : Registers W) (k w : W) : W :=
  let t := plus (plus r.h (s1 r.e)) (choose r.e r.f r.g)
  plus (plus t k) w

def splitStep (r : Registers W) (k w : W) : Registers W :=
  let x := firstTerm plus s1 choose r k w
  let y := plus (s0 r.a) (majority r.a r.b r.c)
  let r := { r with h := r.g }
  let r := { r with g := r.f }
  let r := { r with f := r.e }
  let r := { r with e := plus r.d x }
  let r := { r with d := r.c }
  let r := { r with c := r.b }
  let r := { r with b := r.a }
  { r with a := plus x y }

theorem sameState (r : Registers W) (k w : W) :
    splitStep plus s1 s0 choose majority r k w =
    original plus s1 s0 choose majority r k w := by
  rfl

#print axioms sameState
end SupplyStep
