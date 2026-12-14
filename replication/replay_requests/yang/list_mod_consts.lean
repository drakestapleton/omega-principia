import Lean
open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let modName := Syntax.decodeNameLit ("`" ++ args.head!) |>.get!
  let targets : Array Name := (args.tail!).toArray.map (fun s => Syntax.decodeNameLit ("`" ++ s) |>.get!)
  let env ← importModules #[{ module := modName }] {}
  let mut targetIdxs : Array Nat := #[]
  for i in [:env.header.moduleNames.size] do
    if targets.contains env.header.moduleNames[i]! then
      targetIdxs := targetIdxs.push i
  for i in targetIdxs do
    let md := env.header.moduleData[i]!
    for c in md.constNames do
      if !c.isInternal then
        IO.println c
