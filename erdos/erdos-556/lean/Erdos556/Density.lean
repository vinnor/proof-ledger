import Erdos556.CoreMax

namespace Erdos556.Core

def whole (m : Nat) : Mask m := fun _ => true

variable {m : Nat}

private theorem count_whole (c : Coloring m) (r : Color) :
    e c r (whole m) = (edges c r).length :=
  List.countP_eq_length.mpr (fun _ _ => rfl)

/-- Forgetting the colours leaves precisely the increasing pairs. -/
private theorem partition (c : Coloring m) (L : List (Fin m × Fin m)) :
    let count := fun r : Color =>
      L.countP fun p => decide (p.1 < p.2 ∧ c.color p.1 p.2 = r)
    count 0 + count 1 + count 2 = L.countP (fun p => decide (p.1 < p.2)) := by
  dsimp only
  induction L with
  | nil => rfl
  | cons p l ih =>
    simp only [List.countP_cons, decide_eq_true_eq]
    have point :
        (if p.1 < p.2 ∧ c.color p.1 p.2 = 0 then 1 else 0 : Nat) +
        (if p.1 < p.2 ∧ c.color p.1 p.2 = 1 then 1 else 0) +
        (if p.1 < p.2 ∧ c.color p.1 p.2 = 2 then 1 else 0) =
        (if p.1 < p.2 then 1 else 0) := by
      have colors : ∀ r : Fin 3, r = 0 ∨ r = 1 ∨ r = 2 := by decide
      rcases colors (c.color p.1 p.2) with hr | hr | hr <;> simp [hr]
    omega

private theorem colour_total (c : Coloring 33) :
    e c 0 (whole 33) + e c 1 (whole 33) + e c 2 (whole 33) = 528 := by
  simp only [count_whole, edges, ← List.countP_eq_length_filter]
  rw [partition]
  decide +kernel

/-- A densest-colour lower bound and a minimum-size bipartite maximizer
for that same colour. Its potential need not match that of the whole graph. -/
theorem nine (c : Coloring 33) :
    ∃ r B, 176 ≤ e c r (whole 33) ∧ 44 ≤ phi c r 4 (whole 33) ∧
      Optimal c r 4 (Bip c r) B ∧ (0 < size B → 4 * size B < e c r B) := by
  have dense : ∃ r, 176 ≤ e c r (whole 33) := by
    have total := colour_total c
    by_cases h0 : 176 ≤ e c 0 (whole 33)
    · exact ⟨0, h0⟩
    by_cases h1 : 176 ≤ e c 1 (whole 33)
    · exact ⟨1, h1⟩
    exact ⟨2, by omega⟩
  obtain ⟨r, hr⟩ := dense
  obtain ⟨B, opt, pos⟩ := bip_core c r 4
  refine ⟨r, B, hr, ?_, opt, pos⟩
  have sz : size (whole 33) = 33 :=
    (List.countP_eq_length.mpr (fun _ _ => rfl)).trans List.length_finRange
  unfold phi
  rw [sz]
  omega

end Erdos556.Core
