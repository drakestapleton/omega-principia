-- Deliberately broken. Dropping the high byte changes a valid operand.
example : (65536 : Int) % 256 + 256 * ((65536 / 256) % 256) = 65536 := by
  decide

-- Deliberately broken. With no margin, even one billionth can cross the threshold.
example : (346573590 : Int) < 346573590 ↔ (346573590 : Int) < 346573591 := by
  decide
