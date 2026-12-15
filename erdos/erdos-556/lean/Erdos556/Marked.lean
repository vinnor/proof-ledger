import Erdos556.GraphBridge

namespace Erdos556.Eight
open SimpleGraph Finset
variable {V : Type} {G : SimpleGraph V}

theorem cycle_eight {v a b c d e f g : V}
    (nd : [v,a,b,c,d,e,f,g].Nodup)
    (va : G.Adj v a) (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d)
    (de : G.Adj d e) (ef : G.Adj e f) (fg : G.Adj f g) (gv : G.Adj g v) :
    cycleGraph 8 ⊑ G := by
  let w : Fin 8 → V := [v,a,b,c,d,e,f,g].get
  have step : ∀ i : Fin 8, G.Adj (w i) (w (next i)) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨va, ab, bc, cd, de, ef, fg, gv, fun i => Fin.elim0 i⟩
  refine ⟨⟨⟨w,?_⟩,fun {_ _} eq => nd.get_inj_iff.mp eq⟩⟩
  intro i j ij
  rcases (cycleGraph_adj_iff_next (by decide : 2 ≤ 8) i j).mp ij with rfl | rfl
  · exact (step j).symm
  · exact step i

variable [DecidableEq V] [DecidableRel G.Adj]

def common (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) (a b : V) :=
  B.filter (fun z => G.Adj a z ∧ G.Adj b z)

theorem pick {B : Finset V} {a b : V} (mark : 3 ≤ (common G B a b).card) (u w : V) :
    ∃ z ∈ B, G.Adj a z ∧ G.Adj b z ∧ z ≠ u ∧ z ≠ w := by
  have sm := card_insert_le u ({w} : Finset V)
  rw [card_singleton] at sm
  obtain ⟨z,hz,ne⟩ := exists_mem_notMem_of_card_lt_card
    (show ({u,w} : Finset V).card < (common G B a b).card by omega)
  obtain ⟨hz,az,bz⟩ := mem_filter.mp hz
  simp at ne
  exact ⟨z,hz,az,bz,ne⟩

/-- The marked relation on the neighbours of v is P₄-free. We need only
that A is contained in the neighbourhood, not that it exhausts it. -/
theorem marked_no_path {v : V} {A B : Finset V}
    (free : ¬ cycleGraph 8 ⊑ G) (star : ∀ a ∈ A, G.Adj v a)
    (sep : Disjoint A B) (out : v ∉ B)
    {a b c d : V} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (nd : [a,b,c,d].Nodup)
    (ab : 3 ≤ (common G B a b).card)
    (bc : 3 ≤ (common G B b c).card)
    (cd : 3 ≤ (common G B c d).card) : False := by
  obtain ⟨x,hx,ax,bx,_,_⟩ := pick ab v v
  obtain ⟨y,hy,by',cy,yx,_⟩ := pick bc x x
  obtain ⟨z,hz,cz,dz,zx,zy⟩ := pick cd x y
  have av := (star a ha).ne
  have bv := (star b hb).ne
  have cv := (star c hc).ne
  have dv := (star d hd).ne
  have aB := disjoint_left.mp sep ha
  have bB := disjoint_left.mp sep hb
  have cB := disjoint_left.mp sep hc
  have dB := disjoint_left.mp sep hd
  apply free
  apply cycle_eight _ (star a ha) ax bx.symm by' cy.symm cz dz.symm (star d hd).symm
  simp at nd ⊢
  grind (splits := 64)

#print axioms Erdos556.Eight.marked_no_path
end Erdos556.Eight
