-- Negative control. On an odd point a mode and its complement have opposite signs.
import Characters
open Measurement Finset
example : χ (∅ : Finset (Fin 1)) {0} = χ (univ : Finset (Fin 1)) {0} := by
  decide
