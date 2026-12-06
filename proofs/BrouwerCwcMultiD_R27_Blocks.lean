/-
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
-/
import BrouwerCwcMultiD_C27_Data
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace BrouwerCwcMultiD
def BrouwerCwcMultiD_R27_B0 : List Nat := (words27R.drop 0).take 144
def BrouwerCwcMultiD_R27_B1 : List Nat := (words27R.drop 144).take 144
def BrouwerCwcMultiD_R27_B2 : List Nat := (words27R.drop 288).take 144
def BrouwerCwcMultiD_R27_B3 : List Nat := (words27R.drop 432).take 144
def BrouwerCwcMultiD_R27_B4 : List Nat := (words27R.drop 576).take 144
def BrouwerCwcMultiD_R27_B5 : List Nat := (words27R.drop 720).take 144
def BrouwerCwcMultiD_R27_B6 : List Nat := (words27R.drop 864).take 144
def BrouwerCwcMultiD_R27_B7 : List Nat := (words27R.drop 1008).take 139
theorem BrouwerCwcMultiD_R27_eq_blocks : words27R = BrouwerCwcMultiD_R27_B0 ++ BrouwerCwcMultiD_R27_B1 ++ BrouwerCwcMultiD_R27_B2 ++ BrouwerCwcMultiD_R27_B3 ++ BrouwerCwcMultiD_R27_B4 ++ BrouwerCwcMultiD_R27_B5 ++ BrouwerCwcMultiD_R27_B6 ++ BrouwerCwcMultiD_R27_B7 := rfl
end BrouwerCwcMultiD
