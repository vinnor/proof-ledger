import Erdos556.OddLong

/-! Absence of odd cycles gives a two-colouring of any induced finite
vertex set. Insert a vertex by flipping the components meeting one side
of its neighbourhood; a conflict would close a simple odd cycle. -/
namespace Erdos556.OddBip
open Finset SimpleGraph Levels OddBlock OddLong
variable {V : Type} (G : SimpleGraph V) {S : Finset V} {x y z : V} {f : V → Nat}

/-- A path to an old neighbour of colour one. -/
def Flip (S : Finset V) (x : V) (f : V → Nat) (z : V) :=
  ∃ (L : List V) (w : V), L.head? = some z ∧ L.getLast? = some w ∧
    L.Nodup ∧ L.IsChain G.Adj ∧ (∀ u ∈ L, u ∈ S) ∧ G.Adj x w ∧ f w%2 = 1

theorem spread (hz : Flip G S x f z) (ys : y ∈ S) (zy : G.Adj z y) : Flip G S x f y := by
  obtain ⟨L,w,hd,tl,nd,ch,mem,xw,fw⟩ := hz
  by_cases ym : y ∈ L
  · obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp ym
    rw [List.getLast?_append_of_ne_nil _ (by simp)] at tl
    exact ⟨y :: b,w,rfl,tl,nd.of_append_right,ch.right_of_append,
      fun u hu => mem _ (List.mem_append_right a hu),xw,fw⟩
  refine ⟨y::L,w,rfl,?_,List.nodup_cons.mpr ⟨ym,nd⟩,?_,?_,xw,fw⟩
  · obtain ⟨a,rfl⟩ := List.head?_eq_some_iff.mp hd
    rwa [List.getLast?_cons_cons]
  · obtain ⟨a,rfl⟩ := List.head?_eq_some_iff.mp hd
    exact List.IsChain.cons_cons zy.symm ch
  · intro u hu
    rcases List.mem_cons.mp hu with rfl|h
    · exact ys
    · exact mem _ h

theorem close {P : List V} (nd : P.Nodup) (chain : P.IsChain G.Adj)
    (mem : ∀ u ∈ P, u ∈ S) (head : P.head? = some x) (last : P.getLast? = some y)
    (xy : G.Adj x y) : Occurs G S P.length := by
  have nz : P ≠ [] := by intro e;simp [e] at head
  let w := fun i : Nat => P[i]?.getD x
  have atP (i : Nat) (hi : i < P.length) : w i = P[i] := by
    simp [w,List.getElem?_eq_getElem hi]
  refine occurs_nat G (w:=w) ?_ ?_ ?_ ?_
  · intro i hi;rw [atP _ hi];exact mem _ (List.getElem_mem _)
  · intro i j hi hj e;rw [atP _ hi,atP _ hj] at e;exact nd.getElem_inj_iff.mp e
  · intro i hi;rw [atP _ (by omega),atP _ hi];exact chain.getElem i hi
  · have pos : 0 < P.length := List.length_pos_of_ne_nil nz
    rw [List.head?_eq_some_head nz,List.head_eq_getElem] at head
    rw [List.getLast?_eq_getLast_of_ne_nil nz,List.getLast_eq_getElem] at last
    rw [atP _ (by omega),atP _ pos,Option.some.inj head,Option.some.inj last]
    exact xy.symm

theorem agree [DecidableEq V] (h : ¬OddIn G (insert x S)) (nx : x ∉ S)
    (proper : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → f u%2 ≠ f v%2)
    (ys : y ∈ S) (xy : G.Adj x y) : Flip G S x f y ↔ f y%2=1 := by
  constructor
  · rintro ⟨L,w,hd,tl,nd,ch,mem,xw,fw⟩
    have p : L.IsChain (cutGraph G f).Adj := by
      rw [List.isChain_iff_getElem]
      intro i hi
      have e := ch.getElem i hi
      exact ⟨e,proper _ (mem _ (List.getElem_mem _)) _ (mem _ (List.getElem_mem _)) e⟩
    have alt := chainMod G hd tl p
    by_contra bad
    have nz : L ≠ [] := by intro e;simp [e] at hd
    have pos := List.length_pos_of_ne_nil nz
    have nd' := List.nodup_cons.mpr (show x ∉ L ∧ L.Nodup from ⟨fun hx => nx (mem _ hx),nd⟩)
    have ch' : (x :: L).IsChain G.Adj := by
      obtain ⟨r,rfl⟩ := List.head?_eq_some_iff.mp hd
      exact List.IsChain.cons_cons xy ch
    have tl' : (x :: L).getLast? = some w := by
      obtain ⟨r,rfl⟩ := List.head?_eq_some_iff.mp hd
      rwa [List.getLast?_cons_cons]
    have mem' : ∀ u ∈ x :: L, u ∈ insert x S := by
      intro u hu
      exact mem_insert.mpr ((List.mem_cons.mp hu).imp_right (mem _))
    have cyc := close G nd' ch' mem' rfl tl' xw
    rw [List.length_cons] at cyc
    exact h ⟨_,by omega,by omega,cyc⟩
  · intro fy
    exact ⟨[y],y,rfl,rfl,by simp,by simp,by simp [ys],xy,fy⟩

theorem colour (h : ¬OddIn G S) :
    ∃ f : V → Nat, ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → f u%2 ≠ f v%2 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp⟩
  | @insert x S nx ih =>
    have sub : ¬OddIn G S := by
      rintro ⟨l,hl,par,v,vi,vs,va⟩
      exact h ⟨l,hl,par,v,vi,fun i => mem_insert_of_mem (vs i),va⟩
    obtain ⟨f,p⟩ := ih sub
    let g := fun y => if y=x then 1 else if Flip G S x f y then f y+1 else f y
    have old (y) (hy : y ∈ S) :
        g y = if Flip G S x f y then f y+1 else f y := by
      simp [g,show y ≠ x from fun e => nx (e ▸ hy)]
    have new (y) (hy : y ∈ S) (xy : G.Adj x y) : g x%2 ≠ g y%2 := by
      rw [show g x=1 by simp [g],old _ hy,agree G h nx p hy xy]
      split <;> omega
    refine ⟨g,?_⟩
    intro u hu v hv e
    rcases mem_insert.mp hu with rfl|us
    · exact new v ((mem_insert.mp hv).resolve_left e.ne.symm) e
    rcases mem_insert.mp hv with rfl|vs
    · exact (new u us e.symm).symm
    have iff : Flip G S x f u ↔ Flip G S x f v :=
      ⟨fun m => spread G m vs e,fun m => spread G m us e.symm⟩
    have ne := p u us v vs e
    rw [old u us,old v vs,iff]
    split <;> omega

theorem bipOfNoOdd (h : ¬OddIn G S) :
    ∃ side : V → Bool, ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → side x ≠ side y := by
  obtain ⟨f,hf⟩ := colour G h
  refine ⟨fun z => decide (f z%2=1),?_⟩
  intro x hx y hy xy e
  have ne := hf x hx y hy xy
  simp only [decide_eq_decide] at e
  omega

end Erdos556.OddBip
#print axioms Erdos556.OddBip.bipOfNoOdd
