import Erdos556.SevenPair
import Erdos556.SevenBook
import Erdos556.SevenBipFinish
import Erdos556.SevenExtremalTerminal

/-! The three-colour C₇ theorem, using the density and peeling
alternative, both minimum-degree-six book exclusions, the separate
order-twelve extremal calculation, and the two-shore budget. -/
namespace Erdos556.SevenAlt
open Finset SimpleGraph

/-- Every C₇-free graph of order at most 25 and minimum degree at
least six is bipartite. -/
theorem six_split {α : Type} [Fintype α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (small : Fintype.card α ≤ 25) (deg : SixMin G) (seven : ¬ Ring G 7) : Split G := by
  have no : ¬ Nonempty (Quad G) := fun ⟨q⟩ => seven (Quad.seven_of_quad small deg q)
  have cap := fun u v => no_three_book small deg seven no (a:=u) (b:=v)
  apply dense_split small _ seven deg
  intro tri
  exact no_two_book small deg seven no cap (Zone.diamond_of_triangle small deg seven tri)

#print axioms six_split

private theorem allEdges {α : Type} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    [DecidableRel G.Adj] : Levels.edges G univ = #G.edgeFinset := by
  have eq : (∑ x, Six.d G univ x) = ∑ x, G.degree x := by
    apply sum_congr rfl
    intro x _
    rw [← card_neighborFinset_eq_degree]
    unfold Six.d Six.N
    congr 1
    ext y
    simp
  rw [Levels.hand, sum_degrees_eq_twice_card_edges] at eq
  omega

private theorem twelve_split {α : Type} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (size : Fintype.card α = 12) (dense : 35 ≤ #G.edgeFinset)
    (seven : ¬ Ring G 7) : Split G := by
  have avoid : ¬Levels.Occurs G univ 7 := by
    rintro ⟨f,fi,_,e⟩
    exact seven ⟨f,fi,e⟩
  obtain ⟨side,h⟩ := SevenExtremal.terminal G (S:=univ) (by rw [card_univ,size]) (by rw [allEdges]; exact dense) avoid
  exact ⟨side,fun x y => h x (mem_univ _) y (mem_univ _)⟩


/-- Every three-edge-colouring of K₂₅ has a monochromatic simple
seven-cycle, with the original `next` indexing and no condition on chords. -/
theorem ramsey_seven : RamseyCycle 7 25 := by
  intro c
  by_contra avoid
  obtain ⟨r,U,d,b,m,n,t,seven,cases⟩ := Peel.residual c avoid
  apply Peel.not_bip avoid d b m n t
  rcases cases with bip | ⟨_,size,high⟩ | ⟨_,_,deg,_⟩
  · exact bip
  · exact twelve_split (Peel.coreGraph c r U) ((Fintype.card_coe U).trans size) high seven
  have small : Fintype.card ↥U ≤ 25 := by
    rw [Fintype.card_coe]
    exact (card_le_univ U).trans (by simp)
  exact six_split small deg seven

#print axioms ramsey_seven
end Erdos556.SevenAlt
