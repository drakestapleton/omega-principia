-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import YangContraction

/-!
# Emit the Lean rates in the format of su3_shift_collider.om
-/

open YangMills.FaceShift

def main : IO Unit := do
  IO.println 2144
  let mut total := 0
  let mut weighted := 0
  for i in [:2144] do
    let v := microRate i
    IO.println v
    total := total+v
    weighted := weighted+(i+1)*v
  IO.println total
  IO.println weighted
