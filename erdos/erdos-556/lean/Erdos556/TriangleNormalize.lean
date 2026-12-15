import Erdos556.Spec
import Mathlib.Logic.Equiv.Defs

namespace Erdos556.Triangle

/-- Relabel inputs by the vertex permutation and outputs by the colour one. -/
def relabel {m : Nat} (c : Coloring m) (p : Equiv.Perm (Fin m))
    (q : Equiv.Perm Color) : Coloring m where
  color i j := q (c.color (p i) (p j))
  symm i j := congrArg q (c.symm (p i) (p j))

theorem relabel_cycle_iff {m n : Nat} (c : Coloring m)
    (p : Equiv.Perm (Fin m)) (q : Equiv.Perm Color) :
    HasMonoCycle (relabel c p q) n ↔ HasMonoCycle c n := by
  constructor
  · rintro ⟨f,k,inj,edges⟩
    refine ⟨fun i => p (f i), q.symm k, fun i j h => inj i j (p.injective h), ?_⟩
    intro i
    apply q.injective
    exact (edges i).trans (q.apply_symm_apply k).symm
  · rintro ⟨f,k,inj,edges⟩
    refine ⟨fun i => p.symm (f i), q k, fun i j h => inj i j (p.symm.injective h), ?_⟩
    intro i
    change q (c.color (p (p.symm (f i))) (p (p.symm (f (next i))))) = q k
    rw [p.apply_symm_apply, p.apply_symm_apply, edges i]

end Erdos556.Triangle
