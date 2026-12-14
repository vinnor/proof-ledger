import Erdos556.StitchFull
import Erdos556.C5Replay

namespace Erdos556

/-- Every three-edge-colouring of the complete graph on 4n−3 vertices
contains a monochromatic simple n-cycle, for every n at least four. -/
theorem erdos_556 : Statement :=
  assemble_with_five FiveFinish.ramsey_five

/-- Integer formulation; take the host size in the integers before conversion. -/
theorem erdos_556_int (z : Int) (hz : 4 ≤ z) :
    RamseyCycle z.toNat (4*z-3).toNat :=
  statement_iff_int.mp erdos_556 z hz

/-- A witness at every integer length. The edge test includes the closing
edge, since the successor is taken modulo the length. -/
theorem erdos_556_witness (z : Int) (hz : 4 ≤ z) (c : Coloring (4*z-3).toNat) :
    ∃ (f : Fin z.toNat → Fin (4*z-3).toNat) (k : Fin 3),
      Function.Injective f ∧ ∀ i,
        c.color (f i) (f ⟨(i.val + 1) % z.toNat, Nat.mod_lt _ (by omega)⟩) = k := by
  rcases erdos_556_int z hz c with ⟨f, k, hf, cycle⟩
  exact ⟨f, k, fun {_ _} h => hf _ _ h, cycle⟩

#check @erdos_556
#check @erdos_556_int
#check @erdos_556_witness
#print axioms Erdos556.erdos_556
#print axioms Erdos556.erdos_556_int
#print axioms Erdos556.erdos_556_witness

end Erdos556
