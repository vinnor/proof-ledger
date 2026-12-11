import Mathlib.Data.Set.Card
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Rat.Init
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Pi
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

/-- A double occurrence word (DOW) over `Σ = ℤ⁺` (represented by positive natural numbers):
every symbol occurring in `w` is positive and occurs exactly twice in `w`. -/
def IsDOW (w : List ℕ) : Prop :=
  (∀ s ∈ w, 0 < s) ∧ (∀ s ∈ w, w.count s = 2)

/-- A leximin DOW of size `n` over `{1, ..., n}`:
`w` is a DOW whose distinct symbols are exactly `{1, ..., n}` and whose first occurrences
of `1, 2, ..., n` appear in strictly increasing order from left to right. -/
def IsLeximinDOW (n : ℕ) (w : List ℕ) : Prop :=
  IsDOW w ∧
  (∀ s, s ∈ w ↔ 1 ≤ s ∧ s ≤ n) ∧
  (∀ a b, 1 ≤ a → a < b → b ≤ n → w.idxOf a < w.idxOf b)

/-- A single pattern reduction deletes two disjoint contiguous copies of a nonempty word `α`,
with the second copy equal either to `α` (repeat pattern) or to `α.reverse` (return pattern). -/
def Reduces (w w' : List ℕ) : Prop :=
  ∃ u α v z : List ℕ, α ≠ [] ∧
    (w = u ++ α ++ v ++ α ++ z ∨ w = u ++ α ++ v ++ α.reverse ++ z) ∧
    w' = u ++ v ++ z

/-- `ReducesIn t w w'` holds when `w` reduces to `w'` in `t` reduction steps. -/
inductive ReducesIn : ℕ → List ℕ → List ℕ → Prop
  | zero (w : List ℕ) : ReducesIn 0 w w
  | succ {t : ℕ} {w w₁ w₂ : List ℕ} :
      Reduces w w₁ → ReducesIn t w₁ w₂ → ReducesIn (t + 1) w w₂

/-- The pattern recurrence index `PI(w)`: the minimum length `t ≥ 0` of a reduction sequence
from `w` to the empty word `[]`. -/
noncomputable def PI (w : List ℕ) : ℕ :=
  sInf {t : ℕ | ReducesIn t w []}

private lemma pi_eq_of_reducesIn {w : List ℕ} {t : ℕ}
    (ht : ReducesIn t w []) (hmin : ∀ k < t, ¬ ReducesIn k w []) : PI w = t := by
  unfold PI
  apply le_antisymm
  · exact Nat.sInf_le ht
  · exact le_csInf ⟨t, ht⟩ (fun k hk => by
      by_contra hlt
      exact hmin k (Nat.lt_of_not_ge hlt) hk)

private lemma not_reducesIn_zero_of_ne_nil {w : List ℕ} (hw : w ≠ []) : ¬ ReducesIn 0 w [] := by
  intro h
  cases h
  exact hw rfl

private lemma reducesIn_one_iff {w : List ℕ} : ReducesIn 1 w [] ↔ Reduces w [] := by
  constructor
  · intro h
    cases h with
    | succ h1 h2 =>
      cases h2
      exact h1
  · intro h
    exact ReducesIn.succ h (ReducesIn.zero [])

private lemma not_reduces_nil_of_ne {w : List ℕ}
    (h : ∀ α : List ℕ, α ≠ [] → w ≠ α ++ α ∧ w ≠ α ++ α.reverse) : ¬ Reduces w [] := by
  rintro ⟨u, α, v, z, hα, hw, hnil⟩
  have hlen : 0 = u.length + (v.length + z.length) := by
    simpa [List.length_append, Nat.add_assoc] using congrArg List.length hnil
  have hu : u = [] := List.eq_nil_of_length_eq_zero (by omega)
  have hv : v = [] := List.eq_nil_of_length_eq_zero (by omega)
  have hz : z = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst hu; subst hv; subst hz
  simp only [List.nil_append, List.append_nil] at hw
  rcases hw with rfl | rfl
  · exact (h α hα).1 rfl
  · exact (h α hα).2 rfl

/-- Concrete check from `source.json`:
`w = 12234341` reduces by repeat pattern `34` to `1221`, then by return pattern `12` to `[]`,
so `PI(12234341) = 2`. -/
theorem check_reduction_example :
    IsLeximinDOW 4 [1, 2, 2, 3, 4, 3, 4, 1] ∧ PI [1, 2, 2, 3, 4, 3, 4, 1] = 2 := by
  refine ⟨?_, ?_⟩
  · refine ⟨⟨by decide, by decide⟩, ?_, ?_⟩
    · intro s
      constructor
      · intro hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        omega
      · rintro ⟨h1, h2⟩
        interval_cases s <;> decide
    · intro a b ha hab hb
      have ha' : a ≤ 4 := by omega
      interval_cases a <;> interval_cases b <;> decide
  · apply pi_eq_of_reducesIn
    · refine ReducesIn.succ (w₁ := [1, 2, 2, 1]) ?_ (ReducesIn.succ (w₁ := []) ?_ (ReducesIn.zero []))
      · exact ⟨[1, 2, 2], [3, 4], [], [1], by decide, Or.inl rfl, rfl⟩
      · exact ⟨[], [1, 2], [], [], by decide, Or.inr rfl, rfl⟩
    · intro k hk
      interval_cases k
      · exact not_reducesIn_zero_of_ne_nil (by decide)
      · rw [reducesIn_one_iff]
        apply not_reduces_nil_of_ne
        intro α hα
        constructor <;> intro heq
        · have hlen : α.length = 4 := by
            have := congrArg List.length heq
            simp at this
            omega
          have htake : α = [1, 2, 2, 3] := by
            have := congrArg (List.take 4) heq
            simp [hlen] at this
            exact this.symm
          subst htake
          simp at heq
        · have hlen : α.length = 4 := by
            have := congrArg List.length heq
            simp at this
            omega
          have htake : α = [1, 2, 2, 3] := by
            have := congrArg (List.take 4) heq
            simp [hlen] at this
            exact this.symm
          subst htake
          simp at heq

/-- Concrete check from `source.json`: `123123` is a leximin DOW of size 3 with `PI = 1`. -/
theorem check_n3_pi1_repeat :
    IsLeximinDOW 3 [1, 2, 3, 1, 2, 3] ∧ PI [1, 2, 3, 1, 2, 3] = 1 := by
  refine ⟨?_, ?_⟩
  · refine ⟨⟨by decide, by decide⟩, ?_, ?_⟩
    · intro s
      constructor
      · intro hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        omega
      · rintro ⟨h1, h2⟩
        interval_cases s <;> decide
    · intro a b ha hab hb
      have ha' : a ≤ 3 := by omega
      interval_cases a <;> interval_cases b <;> decide
  · apply pi_eq_of_reducesIn
    · exact ReducesIn.succ ⟨[], [1, 2, 3], [], [], by decide, Or.inl rfl, rfl⟩ (ReducesIn.zero [])
    · intro k hk
      interval_cases k
      exact not_reducesIn_zero_of_ne_nil (by decide)

/-- Concrete check from `source.json`: `123321` is a leximin DOW of size 3 with `PI = 1`. -/
theorem check_n3_pi1_return :
    IsLeximinDOW 3 [1, 2, 3, 3, 2, 1] ∧ PI [1, 2, 3, 3, 2, 1] = 1 := by
  refine ⟨?_, ?_⟩
  · refine ⟨⟨by decide, by decide⟩, ?_, ?_⟩
    · intro s
      constructor
      · intro hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        omega
      · rintro ⟨h1, h2⟩
        interval_cases s <;> decide
    · intro a b ha hab hb
      have ha' : a ≤ 3 := by omega
      interval_cases a <;> interval_cases b <;> decide
  · apply pi_eq_of_reducesIn
    · exact ReducesIn.succ ⟨[], [1, 2, 3], [], [], by decide, Or.inr rfl, rfl⟩ (ReducesIn.zero [])
    · intro k hk
      interval_cases k
      exact not_reducesIn_zero_of_ne_nil (by decide)

#check (show Prop from
  ∀ n : ℕ, 3 ≤ n →
    (({w : List ℕ | IsLeximinDOW n w ∧ PI w = 2}.ncard : ℚ) =
      (7 : ℚ) / 3 * (n : ℚ) ^ 3 - 6 * (n : ℚ) ^ 2 - (7 : ℚ) / 3 * (n : ℚ) + 10))
