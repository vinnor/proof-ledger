import Mathlib.Init

namespace Erdos556.EvenLarge

/-- In the marked-pair count, both factors on the left have positive
lower bounds, while the right side grows with the exterior order. -/
theorem marked_contradiction (d b E : Rat) (hd : 33 ≤ d) (hb : b < 5 * d)
    (he : d * (d - 6) ≤ E) (hu : E * (E - 3 * b) ≤ 2 * d * (d - 1) * b) : False := by
  have dp : 0 < d := by grind
  have u : d * (d - 21) ≤ E - 3 * b := by grind
  have v : 0 ≤ d * (d - 21) := Rat.mul_nonneg (by grind) (by grind)
  have hL := Rat.mul_le_mul_of_nonneg_right he v
  have hM := Rat.mul_le_mul_of_nonneg_left u (show 0 ≤ E by grind)
  have hR := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hb)
    (show 0 ≤ 2 * d * (d - 1) from Rat.mul_nonneg (by grind) (by grind))
  have gap : 10 * (d - 1) < (d - 6) * (d - 21) := by
    have sq : 0 ≤ (d - 33) * (d - 33) := Rat.mul_nonneg (by grind) (by grind)
    grind
  have final := Rat.mul_lt_mul_of_pos_left gap (Rat.mul_pos dp dp)
  grind

end Erdos556.EvenLarge
