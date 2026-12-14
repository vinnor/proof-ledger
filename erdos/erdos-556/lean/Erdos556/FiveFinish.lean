import Erdos556.FiveSide

namespace Erdos556.FiveFinish

open FiveDisjoint

private theorem lift {m : Nat} (c : Coloring m) (r : Color) (f : I → Vertex m)
    (inj : ∀ x y, f x = f y → x = y)
    (avoid : ∀ x y, x ≠ y → legalPair x y → c.color (f x) (f y) ≠ r)
    (a b u v w : I) (ok : valid a b u v w)
    (bu : Five.bit r (c.color (f a) (f b)) = Five.bit r (c.color (f b) (f u)))
    (uv : Five.bit r (c.color (f a) (f b)) = Five.bit r (c.color (f u) (f v)))
    (vw : Five.bit r (c.color (f a) (f b)) = Five.bit r (c.color (f v) (f w)))
    (wa : Five.bit r (c.color (f a) (f b)) = Five.bit r (c.color (f w) (f a))) :
    HasMonoCycle c 5 := by
  obtain ⟨nd,p,q,s,t,z⟩ := ok
  have sep := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp nd)
  let g : Fin 5 → I := [a,b,u,v,w].get
  have gi : ∀ i j, g i = g j → i = j := by
    intro i j h
    rcases Nat.lt_trichotomy i.val j.val with lt | eq | gt
    · exact False.elim (sep _ _ i.isLt j.isLt lt h)
    · exact Fin.ext eq
    · exact False.elim (sep _ _ j.isLt i.isLt gt h.symm)
  have na := avoid a b (sep 0 1 (by simp) (by simp) (by decide)) p
  have nb := avoid b u (sep 1 2 (by simp) (by simp) (by decide)) q
  have nu := avoid u v (sep 2 3 (by simp) (by simp) (by decide)) s
  have nv := avoid v w (sep 3 4 (by simp) (by simp) (by decide)) t
  have nw := avoid w a (Ne.symm (sep 0 4 (by simp) (by simp) (by decide))) z
  refine ⟨fun i => f (g i), c.color (f a) (f b), fun i j h => gi i j (inj _ _ h), ?_⟩
  intro i
  have cases5 : ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
  rcases cases5 i with rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact (Five.bit_inj r _ _ na nb bu).symm
  · exact (Five.bit_inj r _ _ na nu uv).symm
  · exact (Five.bit_inj r _ _ na nv vw).symm
  · exact (Five.bit_inj r _ _ na nw wa).symm

/-- No hypothesis is required on any of the nine boundary edges. -/
theorem ring {m : Nat} (c : Coloring m) (r : Color) (f : I → Vertex m)
    (inj : ∀ x y, f x = f y → x = y)
    (avoid : ∀ x y, x ≠ y → legalPair x y → c.color (f x) (f y) ≠ r) :
    HasMonoCycle c 5 := by
  let e : Edge := fun i j => Five.bit r (c.color (f i) (f j))
  have sym : ∀ i j, e i j = e j i :=
    fun i j => congrArg (Five.bit r) (c.symm (f i) (f j))
  obtain ⟨a,b,u,v,w,ok,bu,uv,vw,wa⟩ := boolCycle e sym
  exact lift c r f inj avoid a b u v w ok bu uv vw wa

end Erdos556.FiveFinish
