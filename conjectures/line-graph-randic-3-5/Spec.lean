import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false

open scoped BigOperators

namespace LineGraphRandic

/-- The line graph `L(F)` of a simple graph `F`: its vertices are the edges of `F`,
and two distinct edges are adjacent iff they share a common endpoint in `F`. -/
def lineGraph {V : Type*} (F : SimpleGraph V) : SimpleGraph F.edgeSet where
  Adj e₁ e₂ := e₁ ≠ e₂ ∧ ∃ v : V, v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V)
  symm := ⟨fun _ _ h => ⟨h.1.symm, let ⟨v, hv₁, hv₂⟩ := h.2; ⟨v, hv₂, hv₁⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance instDecidableRelLineGraphAdj {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) : DecidableRel (lineGraph F).Adj := by
  intro e₁ e₂
  unfold lineGraph
  dsimp only
  infer_instance

/-- The Randić index of a finite simple graph `X`:
`R(X) = ∑_{uv ∈ E(X)} 1 / √(d_X(u) * d_X(v))`. -/
noncomputable def randicIndex {W : Type*} [Fintype W] [DecidableEq W]
    (X : SimpleGraph W) [DecidableRel X.Adj] : ℝ :=
  ∑ e ∈ X.edgeFinset,
    Sym2.lift
      ⟨fun u v => (1 : ℝ) / Real.sqrt ((X.degree u : ℝ) * (X.degree v : ℝ)),
       fun u v => by ring_nf⟩ e

/-- The path graph `P_3` on 3 vertices (`0 - 1 - 2`), having 2 edges. -/
def P3 : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact absurd h (by decide)⟩

instance : DecidableRel P3.Adj := fun u v => by
  unfold P3
  dsimp only
  infer_instance

theorem check_P3 :
    P3.Connected ∧ P3.edgeFinset.card = 2 ∧ randicIndex (lineGraph P3) = 1 := by
  have hconn : P3.Connected := by
    refine ⟨fun u v => ?_⟩
    fin_cases u <;> fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (by simp [P3])
    · exact (SimpleGraph.Adj.reachable (by simp [P3] : P3.Adj 0 1)).trans
        (SimpleGraph.Adj.reachable (by simp [P3] : P3.Adj 1 2))
    · exact SimpleGraph.Adj.reachable (by simp [P3])
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (by simp [P3])
    · exact (SimpleGraph.Adj.reachable (by simp [P3] : P3.Adj 2 1)).trans
        (SimpleGraph.Adj.reachable (by simp [P3] : P3.Adj 1 0))
    · exact SimpleGraph.Adj.reachable (by simp [P3])
    · exact SimpleGraph.Reachable.refl _
  have hcard : P3.edgeFinset.card = 2 := by decide
  have hR : randicIndex (lineGraph P3) = 1 := by
    unfold randicIndex
    let e1 : P3.edgeSet := ⟨s(0, 1), by simp [P3]⟩
    let e2 : P3.edgeSet := ⟨s(1, 2), by simp [P3]⟩
    have hE : (lineGraph P3).edgeFinset = {s(e1, e2)} := by decide
    rw [hE, Finset.sum_singleton]
    have hd1 : (lineGraph P3).degree e1 = 1 := by decide
    have hd2 : (lineGraph P3).degree e2 = 1 := by decide
    simp [hd1, hd2]
  exact ⟨hconn, hcard, hR⟩

end LineGraphRandic

#check (show Prop from
  ¬ (∀ (V : Type) [Fintype V] [DecidableEq V] (F : SimpleGraph V) [DecidableRel F.Adj],
      F.Connected → 2 ≤ F.edgeFinset.card →
      (F.edgeFinset.card : ℝ) / 4 < LineGraphRandic.randicIndex (LineGraphRandic.lineGraph F)))
