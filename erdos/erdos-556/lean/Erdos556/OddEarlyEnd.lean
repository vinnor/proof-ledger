import Erdos556.OddEarlyBound
import Erdos556.OddEarlyRound
import Erdos556.OddEarlyPaths

/-! Exact odd Ramsey bounds at 17 and 19. -/
namespace Erdos556.OddEarly

open Finset Levels

theorem conclude89 {k : Nat} (lo : 8 ≤ k) (hi : k ≤ 9) :
    RamseyCycle (2*k+1) (8*k+1) := by
  intro c
  by_contra avoid
  apply OddEarlyRound.ofEmpty lo hi rfl avoid
  · intro g B s st b
    exact ⟨s,supply89 lo hi rfl avoid st b⟩
  intro g emp
  let G := c.colourGraph g
  have no : ¬Occurs G univ (2*k+1) := by
    rintro ⟨f,fi,_,fe⟩
    exact avoid ⟨f,g,fun _ _ h => fi h,fun i => (fe i).2⟩
  have bip : BipCap G k 0 univ := fun B _ h => emp B h
  have card : #(univ : Finset (Vertex (8*k+1))) = 8*k+1 := by simp [Vertex]
  have price := final89 G lo hi univ card.le no bip
  rw [card] at price
  change edges G univ ≤ _
  split <;> split at price <;> omega

end Erdos556.OddEarly

namespace Erdos556

theorem ramsey_seventeen : RamseyCycle 17 65 :=
  OddEarly.conclude89 (k:=8) (by decide) (by decide)

theorem ramsey_nineteen : RamseyCycle 19 73 :=
  OddEarly.conclude89 (k:=9) (by decide) (by decide)

#print axioms Erdos556.ramsey_seventeen
#print axioms Erdos556.ramsey_nineteen

end Erdos556
