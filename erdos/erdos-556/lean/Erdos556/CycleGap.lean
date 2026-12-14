import Mathlib.Data.Nat.Basic

namespace Erdos556

/-- Search by steps of two, preserving the residue of the left endpoint. -/
theorem two_step_gap (P : ℕ → Prop) {n a : ℕ} (lt : a < n)
    (par : a % 2 = n % 2) (ha : P a) (hn : ¬P n) :
    ∃ l, a ≤ l ∧ l + 2 ≤ n ∧ l % 2 = a % 2 ∧ P l ∧ ¬P (l + 2) := by
  by_contra no
  have walk (k : ℕ) (limit : a + 2 * k ≤ n) : P (a + 2 * k) := by
    induction k with
    | zero => simpa using ha
    | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      by_contra stop
      exact no ⟨a + 2 * k, by omega, by omega, by omega, ih (by omega), stop⟩
  have last : a + 2 * ((n - a) / 2) = n := by omega
  have h := walk ((n - a) / 2) (by omega)
  rw [last] at h
  exact hn h

end Erdos556
