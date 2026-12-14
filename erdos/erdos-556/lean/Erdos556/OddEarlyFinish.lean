import Erdos556.OddEarlyGridTable
import Erdos556.OddMidTruncate

/-! Exact odd Ramsey bounds at 13 and 15. -/
namespace Erdos556.OddEarly

open Finset Levels

theorem conclude67 {k : Nat} (lo : 6 ≤ k) (hi : k ≤ 7) :
    RamseyCycle (2*k+1) (8*k+1) := by
  intro c
  by_contra avoid
  apply OddMidTruncate.ofEmpty lo hi rfl avoid
  intro g emp
  let G := c.colourGraph g
  have no : ¬Occurs G univ (2*k+1) := by
    rintro ⟨f,fi,_,fe⟩
    exact avoid ⟨f,g,fun _ _ h => fi h,fun i => (fe i).2⟩
  have bip : SmallCap G k univ := fun B _ h => emp B h
  have card : #(univ : Finset (Vertex (8*k+1))) = 8*k+1 := by simp [Vertex]
  have price := final67 G lo hi univ card.le no bip
  rw [card] at price
  change edges G univ ≤ _
  split <;> split at price <;> omega

end Erdos556.OddEarly

namespace Erdos556

theorem ramsey_thirteen : RamseyCycle 13 49 :=
  OddEarly.conclude67 (k:=6) (by decide) (by decide)

theorem ramsey_fifteen : RamseyCycle 15 57 :=
  OddEarly.conclude67 (k:=7) (by decide) (by decide)

#print axioms Erdos556.ramsey_thirteen
#print axioms Erdos556.ramsey_fifteen

end Erdos556
