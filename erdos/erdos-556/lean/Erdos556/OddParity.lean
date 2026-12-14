import Erdos556.Foundation

namespace Erdos556.Core

/-- Alternation is required only for steps contained in the prefix. -/
theorem alternating_values (s : Nat → Bool) {n : Nat}
    (step : ∀ i, i + 1 < n → s i ≠ s (i + 1)) :
    ∀ i, i < n → s i = if i % 2 = 0 then s 0 else !s 0 := by
  intro i hi
  induction i with
  | zero => rfl
  | succ j ih =>
    rw [Bool.eq_not_of_ne (Ne.symm (step j hi)), ih (by omega)]
    by_cases hj : j % 2 = 0
    · rw [if_pos hj, if_neg (by omega)]
    · rw [if_neg hj, if_pos (by omega), Bool.not_not]

end Erdos556.Core
