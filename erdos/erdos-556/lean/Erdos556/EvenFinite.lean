import Erdos556.NearComplete

/-! From the local geometric lemmas to the actual C10 and C12 targets.
No prior Ramsey inequality is used as an edge bound. -/
namespace Erdos556.Levels
open Finset SimpleGraph Six
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def Occurs (S : Finset V) (n : Nat) : Prop :=
  ∃ f : Fin n → V, Function.Injective f ∧ (∀ i, f i ∈ S) ∧ ∀ i, G.Adj (f i) (f (next i))

def Family (n M E : Nat) : Prop :=
  ∃ S : Finset V, #S = M ∧ edges G S = E ∧ ¬ Occurs G S n

def Upper (n : Nat) (p : Nat → Nat) : Prop :=
  ∀ S : Finset V, #S ≤ 45 → ¬ Occurs G S n → edges G S ≤ p #S

theorem six_upper : Upper G 6 p6 := by
  intro S hs h
  refine six_bound G ?_ hs
  intro a ha b hb c hc e he f hf g hg hn ab bc ce ef fg ga
  let L := [a,b,c,e,f,g]
  let q : Fin 6 → V := fun i => L.get ⟨i.val,by exact i.isLt⟩
  refine h ⟨q,?_,?_,?_⟩
  · intro x y eq
    exact Fin.ext (congrArg Fin.val (List.nodup_iff_injective_get.mp hn eq))
  · intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
    · exact he
    · exact hf
    · exact hg
  · intro i
    fin_cases i
    · exact ab
    · exact bc
    · exact ce
    · exact ef
    · exact fg
    · exact ga

/-- Only ring geometry and weighted paths remain to justify these
conditions. The proof below supplies the induction and all subset bounds. -/
def Geometry (l : Nat) : Prop :=
  ∀ S C : Finset V, #S ≤ 45 → C ⊆ S → #C = l → 2 ≤ #(S \ C) →
    Occurs G C l → ¬ Occurs G S (l+2) →
    let a := d G C
    let U := S \ C
    (pairs l - (l-4) < edges G C → Shape G U a) ∧
      (edges G C ≤ pairs l - (l-4) →
        (∀ x ∈ U, ∀ y ∈ U, x ≠ y → a x + a y ≤ l+1) ∧ Budget G U a l)

theorem reduce_graph {l : Nat} {p q : Nat → Nat} (hl : 6 ≤ l)
    (even : l % 2 = 0) (prev : Upper G l q) (geo : Geometry G l) :
    Reduction l p q (Family G (l+2)) := by
  constructor
  · rintro _ _ ⟨S,rfl,rfl,_⟩
    exact bound_edges G S
  intro m E hm hm' hF ih
  obtain ⟨S,hS,rfl,hfree⟩ := hF
  have size := le_trans hS.le hm'
  by_cases hL : Occurs G S l
  · obtain ⟨f,inj,mem,adj⟩ := hL
    let C := univ.image f
    have sub : C ⊆ S := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact mem i
    have hC : #C = l := by simp [C,card_image_of_injective _ inj]
    have cycle : Occurs G C l := ⟨f,inj,fun i => mem_image_of_mem _ (mem_univ i),adj⟩
    let U := S \ C
    have hu : #U = m := by rw [show U = S \ C from rfl,card_sdiff_of_subset sub,hC,hS];omega
    have hu' : 2 ≤ #U := by omega
    have hgeo := geo S C size sub hC hu' cycle hfree
    let a := d G C
    have hc : ∀ x ∈ U, a x ≤ l := fun x _ =>
      (card_le_card (show N G C x ⊆ C from filter_subset ..)).trans hC.le
    have hih : ∀ T ⊆ U, edges G T ≤ p #T := by
      intro T ht
      refine ih _ _ (le_trans (card_le_card ht) hu.le) ⟨T,rfl,rfl,?_⟩
      rintro ⟨v,vi,vm,va⟩
      exact hfree ⟨v,vi,fun i => (mem_sdiff.mp (ht (vm i))).1,va⟩
    have eq : edges G S = edges G U + edges G C + ∑ x ∈ U, a x := by
      have e := split_edges G sub
      have r : (∑ x ∈ C, d G U x) = ∑ x ∈ U, a x := by
        simpa only [a,d,sum_const_nat,Nat.mul_one] using sum_cross_weighted G C U (fun _ => 1)
      rw [e,r]
    have ec := bound_edges G C
    rw [hC] at ec
    by_cases lo : edges G C ≤ pairs l - (l-4)
    · obtain ⟨pair,budget⟩ := hgeo.2 lo
      obtain ⟨b,c,t,low,profile⟩ := realize G hl even hc pair budget hih
      rw [hu] at profile
      exact Or.inr (Or.inr (Or.inr ⟨_,_,_,_,b,c,t,low,profile,by omega⟩))
    · unfold a at eq
      rcases near_delete G hih (hgeo.1 (by omega)) hc with h | ⟨u,um,h⟩
      · rw [hu] at h
        exact Or.inr (Or.inl (by omega))
      · rw [hu] at h um
        exact Or.inr (Or.inr (Or.inl ⟨u,um,by omega⟩))
  · exact Or.inl (by rw [← hS]; exact prev S size hL)

theorem upper8 (g6 : Geometry G 6) : Upper G 8 p8 := by
  intro S hs h
  exact family8 (reduce_graph G (by decide) (by decide) (six_upper G) g6)
    _ _ hs ⟨S,rfl,rfl,h⟩

theorem upper10 (g6 : Geometry G 6) (g8 : Geometry G 8) : Upper G 10 p10 := by
  intro S hs h
  exact family10 (reduce_graph G (by decide) (by decide) (upper8 G g6) g8)
    _ _ hs ⟨S,rfl,rfl,h⟩

theorem upper12 (g6 : Geometry G 6) (g8 : Geometry G 8) (g10 : Geometry G 10) :
    Upper G 12 p12 := by
  intro S hs h
  exact family12 (reduce_graph G (by decide) (by decide) (upper10 G g6 g8) g10)
    _ _ hs ⟨S,rfl,rfl,h⟩

theorem ramsey_of_upper {n m : Nat} {p : Nat → Nat}
    (hm : m ≤ 45) (hp : 3*p m < m.choose 2)
    (upper : ∀ (c : Coloring m) (k : Color), Upper (c.colourGraph k) n p) : RamseyCycle n m := by
  intro c
  obtain ⟨k,hk⟩ := exists_colour_above c hp
  let g := c.colourGraph k
  by_contra no
  have f : ¬Occurs g univ n := by
    rintro ⟨v,inj,_,adj⟩
    exact no ⟨v,k,fun _ _ e => inj e,fun i => (adj i).2⟩
  have card : #(univ : Finset (Vertex m)) = m := by simp
  have h := upper c k univ (le_trans card.le hm) f
  have eq (v : Vertex m) : d g univ v = g.degree v := by
    simp [d,N,SimpleGraph.degree,SimpleGraph.neighborFinset_eq_filter]
  have hs := hand g univ
  simp only [eq,SimpleGraph.sum_degrees_eq_twice_card_edges] at hs
  change edges g univ ≤ _ at h
  change p m < g.edgeFinset.card at hk
  rw [card] at h
  omega

theorem ten_of_geometry
    (geo : ∀ (c : Coloring 37) (k : Color), Geometry (c.colourGraph k) 6 ∧
       Geometry (c.colourGraph k) 8) : RamseyCycle 10 37 :=
  ramsey_of_upper (p:=p10) (by decide) (by decide) fun c k =>
    upper10 _ (geo c k).1 (geo c k).2

theorem twelve_of_geometry
    (geo : ∀ (c : Coloring 45) (k : Color), Geometry (c.colourGraph k) 6 ∧
       Geometry (c.colourGraph k) 8 ∧ Geometry (c.colourGraph k) 10) : RamseyCycle 12 45 :=
  ramsey_of_upper (p:=p12) (by decide) (by decide) fun c k =>
    upper12 _ (geo c k).1 (geo c k).2.1 (geo c k).2.2

end Erdos556.Levels
#print axioms Erdos556.Levels.six_upper
#print axioms Erdos556.Levels.reduce_graph
#print axioms Erdos556.Levels.ten_of_geometry
#print axioms Erdos556.Levels.twelve_of_geometry
