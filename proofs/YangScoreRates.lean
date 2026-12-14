-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SU3ScoreSearch

/-!
# Emit the Lean rates in the format of su3_score_collider.om
-/

open YangMills.Score

def main : IO Unit := do
  IO.println 5453
  let mut total := 0
  let mut weighted := 0
  for i in [:5453] do
    let v := microRate i
    IO.println v
    total := total+v
    weighted := weighted+(i+1)*v
  IO.println total
  IO.println weighted
