import Mathlib.Init

namespace Erdos556.EvenLarge

def P (n l : Rat) : Rat :=
  (15 - 6 * n) * l^2 + (8 * n^2 - 70 * n + 53) * l - 48 * n^2 + 12 * n + 18

theorem eight (n : Rat) (hn : 50 ≤ n) :
    0 < P n 8 + 6 * (2 * n + 1) * ((4 * n - 3 - 1) / 6 - 2 * 8 + 1) := by
  unfold P
  have h : 0 ≤ (n - 50) * (n - 50) := Rat.mul_nonneg (by grind) (by grind)
  grind

/-- The secant slope from 10 is smallest at the upper endpoint. -/
theorem lower (n l : Rat) (hn : 50 ≤ n) (hl : 10 ≤ l) (hu : l ≤ n - 2) :
    0 < P n l := by
  have atTen : 0 < P n 10 := by
    unfold P
    have h : 0 ≤ (n - 50) * (n - 50) := Rat.mul_nonneg (by grind) (by grind)
    grind
  have slope : 0 ≤ (15 - 6 * n) * (l + 10) + (8 * n^2 - 70 * n + 53) := by
    have h : 0 ≤ (n - 50) * (n - 50) := Rat.mul_nonneg (by grind) (by grind)
    have j :=
      Rat.mul_nonneg (show 0 ≤ 6 * n - 15 by grind) (show 0 ≤ n - 2 - l by grind)
    grind
  have rise := Rat.mul_nonneg (show 0 ≤ l - 10 by grind) slope
  unfold P at *
  grind

end Erdos556.EvenLarge
