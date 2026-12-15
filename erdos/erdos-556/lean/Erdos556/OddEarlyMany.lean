import Erdos556.OddSmallRange

/-! Early long-path seeds in a strict bipartite core.  This is the
terminal-block argument of OddSmallLow with the density parameter
chosen dynamically rather than fixed at six. -/
namespace Erdos556.OddEarly
open OddSmall.Low (Bip)
section Leaf
open Finset SimpleGraph Six Levels OddGeneral Repair.TwoColour OddBlock OddLower
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S T A B : Finset V} {x y z : V} {s : V → Bool} {k : ℕ}

omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem rev {L : List V} (h : Route G S x y L) :
    Route G S y x L.reverse := by
  refine ⟨by simpa using h.stop,by simpa using h.head,
    fun _ hx => h.inside _ (List.mem_reverse.mp hx),by simpa using h.nd,?_⟩
  exact List.isChain_reverse.mpr (h.chain.imp fun _ _ e => e.symm)

omit [DecidableRel G.Adj] in
private theorem ends {n : ℕ} {w : ℕ → V} (sub : ({x,y} : Finset V) ⊆ S)
    (p : OddEar.Ear G S {x,y} n w) :
    ∃ L : List V, Route G S x y L ∧ L.length = n+2 := by
  let f := fun i : Fin (n+2) => w i.val
  let L := List.ofFn f
  have size : L.length = n+2 := by simp [L]
  have rt : Route G S (w 0) (w (n+1)) L := by
    constructor
    · simp [L,f]
    · rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)]
      simp only [L,List.getElem_ofFn,List.length_ofFn,f,show n+2-1=n+1 by omega]
    · intro a ha
      obtain ⟨i,_,rfl⟩ := List.mem_ofFn.mp ha
      change w i.val ∈ S
      by_cases a : i.val = 0
      · rw [a]; exact sub p.start
      by_cases b : i.val = n+1
      · rw [b]; exact sub p.stop
      exact (mem_sdiff.mp (p.internal _ (by omega) (by omega))).1
    · apply List.nodup_iff_injective_get.mpr
      intro i j eq
      simp only [L,List.get_ofFn,f,Fin.val_cast] at eq
      exact Fin.ext (p.inj _ _ (by omega) (by omega) eq)
    · apply List.isChain_iff_getElem.mpr
      intro i hi
      simpa only [L,List.getElem_ofFn,f] using p.edge i (by omega)
  have h := p.start
  have t := p.stop
  have ne : w 0 ≠ w (n+1) := fun e => by have := p.inj _ _ (by omega) le_rfl e;omega
  simp only [mem_insert,mem_singleton] at h t
  rcases h with h|h <;> rcases t with t|t <;> rw [h,t] at rt ne
  · exact absurd rfl ne
  · exact ⟨L,rt,size⟩
  · exact ⟨_,rev rt,by simpa using size⟩
  · exact absurd rfl ne

/-- A terminal block has enough internal density to supply a long path
even if its articulation vertex has very small degree in the block. -/
theorem inPiece (hk : 5 ≤ k) (st : strict G k S)
    (pc : Piece G S T z) (nc : NoCut G T)
    (xt : x ∈ T) (yt : y ∈ T) (ne : x ≠ y) :
    ∃ L : List V, Route G T x y L ∧ k+2 ≤ L.length := by
  let D : Finset V := {x,y}
  have sub : D ⊆ T := by
    intro a ha
    simp only [D,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl <;> assumption
  have size : #D = 2 := by simp [D,ne]
  have lo := card_le_card sub
  have e := transfer G st pc ∅ (empty_subset _) (by simp;omega)
  simp only [card_empty,Nat.mul_zero,Nat.mul_one] at e
  have lost := EvenCore.peel G sub
  have cost : (∑ x ∈ D, d G T x) ≤ #T * #D := cross_bound G D T
  rw [size] at cost
  have ord := size_floor G (transfer G st pc) (by omega)
  have dense : (k-2)*(#(T \ D)-1) < edges G (T \ D) := by
    rw [card_sdiff_of_subset sub,size,show #T-2-1 = #T-3 by omega]
    have h := Nat.mul_le_mul_left k (show 3 ≤ #T by omega)
    have hkT := Nat.mul_le_mul_right #T hk
    rw [Nat.sub_mul, Nat.mul_sub]
    omega
  obtain ⟨n,le,w,p⟩ := earOfDensity nc sub (by omega) (Subset.refl _)
    (by omega : 0 < k-2) (by omega : k ≤ k-2+2) dense
  obtain ⟨L,rt,len⟩ := ends sub p
  exact ⟨L,rt,by omega⟩

omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem noOdd (b : Bip G S s) (sub : T ⊆ S) : ¬ OddIn G T :=
  OddSmall.Low.Bip.noOdd (s:=s) (fun _ ha _ hc e => b _ (sub ha) _ (sub hc) e)

private theorem closed_big (st : strict G k S) (b : Bip G S s) (sub : A ⊆ S)
    (nz : A.Nonempty) (closed : ∀ a ∈ A, ∀ y ∈ S, G.Adj a y → y ∈ A) :
    4*k < #A := by
  have c := card_sdiff_add_card_eq_card sub
  have pos := card_pos.mpr nz
  have small : S \ A ⊂ S := Finset.ssubset_iff_subset_ne.mpr
    ⟨sdiff_subset,fun h => by rw [h] at c;omega⟩
  have zero : ∑ x ∈ A, d G (S \ A) x = 0 := by
    refine sum_eq_zero (fun x hx => card_eq_zero.mpr (eq_empty_of_forall_notMem ?_))
    intro y hy
    obtain ⟨p,e⟩ := mem_filter.mp hy
    obtain ⟨v,w⟩ := mem_sdiff.mp p
    exact w (closed x hx y v e)
  have l := st _ small
  rw [split_edges G sub,zero,←c,Nat.mul_add] at l
  have e := Nat.mul_lt_mul_of_pos_left (show k*#A < edges G A by omega) (by decide : 0 < 4)
  rw [←Nat.mul_assoc] at e
  exact Nat.lt_of_mul_lt_mul_right (e.trans_le (mantel G (noOdd b sub)))

private theorem reach (st : strict G k S) (b : Bip G S s) (size : #S ≤ 8*k)
    (pc : Piece G S T z) (ys : y ∈ S) (out : y ∉ T) :
    ∃ L, Route G (S \ T.erase z) z y L := by
  classical
  let Q := S \ T.erase z
  let U := restricted G Q
  have zq : z ∈ Q := mem_sdiff.mpr ⟨pc.1 pc.2.1,by simp⟩
  have yq : y ∈ Q := mem_sdiff.mpr ⟨ys,fun h => out (mem_of_mem_erase h)⟩
  suffices h : U.Reachable z y by
    obtain ⟨L,d,i,e,f,l⟩ := connectedPath (R:=G) zq h
    exact ⟨L,f,l,i,d,e⟩
  by_contra no
  let A := Q.filter fun x => U.Reachable x y
  have ya : y ∈ A := mem_filter.mpr ⟨yq,Reachable.rfl⟩
  have za : z ∉ A := fun hz => no (mem_filter.mp hz).2
  have asub : A ⊆ S := (filter_subset ..).trans sdiff_subset
  have closed (x) (hx : x ∈ A) (v) (hv : v ∈ S) (e : G.Adj x v) : v ∈ A := by
    obtain ⟨xq,xy⟩ := mem_filter.mp hx
    have vq : v ∈ Q := by
      refine mem_sdiff.mpr ⟨hv,fun h => ?_⟩
      obtain ⟨ne,m⟩ := mem_erase.mp h
      have xt := pc.2.2 _ m ne _ (asub hx) e.symm
      have xz : x ≠ z := fun eq => za (eq ▸ hx)
      exact (mem_sdiff.mp xq).2 (mem_erase.mpr ⟨xz,xt⟩)
    have adj : U.Adj v x := ⟨e.symm,vq,xq⟩
    exact mem_filter.mpr ⟨vq,adj.reachable.trans xy⟩
  have a := closed_big st b asub ⟨_,ya⟩ closed
  have r := closed_big (A:=S \ A) st b sdiff_subset
    ⟨z,mem_sdiff.mpr ⟨pc.1 pc.2.1,za⟩⟩ (by
      intro u hu v hv e
      have h := mem_sdiff.mp hu
      exact mem_sdiff.mpr ⟨hv,fun va => h.2 (closed v va u h.1 e.symm)⟩)
  have := card_sdiff_add_card_eq_card asub
  omega

private theorem fromLeaf (hk : 5 ≤ k) (st : strict G k S) (b : Bip G S s)
    (size : #S ≤ 8*k) (pc : Piece G S T z) (nc : NoCut G T)
    (xt : x ∈ T) (xz : x ≠ z) (ys : y ∈ S) (ne : x ≠ y) :
    ∃ Q : List V, PathOn G S x y Q ∧ k+2 ≤ Q.length := by
  by_cases yt : y ∈ T
  · obtain ⟨L,u,h⟩ := inPiece hk st pc nc xt yt ne
    exact ⟨L,⟨u.nd,fun a ha => pc.1 (u.inside a ha),u.chain,u.head,u.stop⟩,h⟩
  obtain ⟨L,u,h⟩ := inPiece hk st pc nc xt pc.2.1 xz
  obtain ⟨R,r⟩ := reach st b size pc ys yt
  let A := (T.erase z).erase x
  have asub : A ⊆ S := (erase_subset ..).trans ((erase_subset ..).trans pc.1)
  have e : insert x (insert z A) = T := by
    ext a
    simp only [A,mem_insert,mem_erase]
    have hx : a = x → a ∈ T := fun eq => eq.symm ▸ xt
    have hz : a = z → a ∈ T := fun eq => eq.symm ▸ pc.2.1
    tauto
  have eq : S.erase x \ A = S \ T.erase z := by
    ext a
    simp only [A,mem_sdiff,mem_erase]
    have hx : a = x → a ∈ T ∧ a ≠ z := by rintro rfl;exact ⟨xt,xz⟩
    tauto
  obtain ⟨Q,q,l⟩ := routeJoin (x:=x) (y:=y) (z:=z) (L:=L) (R:=R) asub
    (pc.1 xt) (pc.1 pc.2.1) (by rw [e];exact u) (by rw [eq];exact r)
  exact ⟨Q,⟨q.nd,q.inside,q.chain,q.head,q.stop⟩,h.trans l⟩

omit [DecidableRel G.Adj] in
private theorem leaf (pc : Piece G S T z) (non : 2 ≤ #T) :
    ∃ U w, Piece G S U w ∧ NoCut G U ∧ 2 ≤ #U ∧ U.erase w ⊆ T.erase z := by
  induction T using Finset.strongInductionOn generalizing z with
  | _ T ih =>
    by_cases nc : NoCut G T
    · exact ⟨_,_,pc,nc,non,Subset.rfl⟩
    unfold NoCut at nc
    push Not at nc
    obtain ⟨w,wt,A,B,na,nb,dis,cover,no⟩ := nc
    have lift (I J : Finset V) (ni : I.Nonempty) (nj : J.Nonempty) (d : Disjoint I J)
        (e : I ∪ J = T.erase w) (block : ∀ i ∈ I, ∀ j ∈ J, ¬ G.Adj i j) (zi : z ∉ I) :
        ∃ U w, Piece G S U w ∧ NoCut G U ∧ 2 ≤ #U ∧ U.erase w ⊆ T.erase z := by
      have it : I ⊆ T.erase w := by rw [←e]; exact subset_union_left
      have wi : w ∉ I := fun h => (mem_erase.mp (it h)).1 rfl
      have inn := card_pos.mpr ni
      have jnn := card_pos.mpr nj
      have eq := congrArg Finset.card e
      rw [card_union_of_disjoint d,card_erase_of_mem wt] at eq
      have sz := card_insert_of_notMem wi
      have sub : insert w I ⊂ T := by
        refine Finset.ssubset_iff_subset_ne.mpr
          ⟨insert_subset wt (it.trans (erase_subset ..)),fun h => ?_⟩
        rw [h] at sz;omega
      have u := subpiece G pc wt e block (.inl zi)
      obtain ⟨U,v,h,n,r,t⟩ := ih _ sub u (by omega)
      refine ⟨U,v,h,n,r,fun a ha => ?_⟩
      have ht := mem_erase.mp (t ha)
      have ia := (mem_insert.mp ht.2).resolve_left ht.1
      exact mem_erase.mpr ⟨fun hz => zi (hz ▸ ia),(mem_erase.mp (it ia)).2⟩
    by_cases q : z ∈ A
    · exact lift B A nb na dis.symm ((union_comm B A).trans cover)
        (fun b hb a ha e => no a ha b hb e.symm) (disjoint_left.mp dis q)
    exact lift A B na nb dis cover no q

def Good (G : SimpleGraph V) (S : Finset V) (k : ℕ) (x : V) : Prop :=
  ∀ y ∈ S, x ≠ y → ∃ Q : List V, PathOn G S x y Q ∧ (if 8 ≤ k then 8 else 4) ≤ Q.length

theorem many (hk : 5 ≤ k) (up : k ≤ 9) (st : strict G k S) (b : Bip G S s)
    (size : #S ≤ 8*k) :
    (∀ x ∈ S, Good G S k x) ∨
    (8*k ≤ #S+1 ∧ ∃ W ⊆ S, #(S \ W) ≤ 2 ∧ ∀ x ∈ W, Good G S k x) := by
  have start : (if 8 ≤ k then 8 else 4) ≤ k+2 := by
    rcases show 8 ≤ k ∨ k ≤ 7 by omega with high|low
    · rw [if_pos high]
      rcases show k=8 ∨ k=9 by omega with rfl|rfl <;> decide
    rw [if_neg (by omega)]
    omega
  by_cases nc : NoCut G S
  · left
    intro x hx y hy ne
    have pc : Piece G S S x := ⟨Subset.rfl,hx,fun _ _ _ _ h _ => h⟩
    obtain ⟨L,l,h⟩ := inPiece hk st pc nc hx hy ne
    exact ⟨L,⟨l.nd,l.inside,l.chain,l.head,l.stop⟩,start.trans h⟩
  right
  unfold NoCut at nc
  push Not at nc
  obtain ⟨z,hz,A,B,na,nb,dis,cover,no⟩ := nc
  have shrink (I J : Finset V) (ni : I.Nonempty) (e : I ∪ J = S.erase z)
      (block : ∀ i ∈ I, ∀ j ∈ J, ¬ G.Adj i j) :
      4*k ≤ #I+1 ∧ ∃ W ⊆ I, 4*k ≤ #W+1 ∧ ∀ x ∈ W, Good G S k x := by
    have t : Piece G S S z := ⟨Subset.rfl,hz,fun _ _ _ _ h _ => h⟩
    have pc := subpiece G t hz e block (Or.inr rfl)
    have iz : z ∉ I := by intro h;have := mem_union_left J h;rw [e] at this;simp at this
    have l := card_insert_of_notMem iz
    have non := card_pos.mpr ni
    obtain ⟨U,w,u,nc,big,sub⟩ := leaf pc (by omega)
    have le := large_or_odd G st u big (noOdd b u.1)
    rw [erase_insert iz] at sub
    have a := card_le_card sub
    rw [card_erase_of_mem u.2.1] at a
    refine ⟨by omega,U.erase w,sub,by rw [card_erase_of_mem u.2.1];omega,?_⟩
    intro x hx y hy ne
    obtain ⟨xw,xu⟩ := mem_erase.mp hx
    obtain ⟨Q,q,l⟩ := fromLeaf hk st b size u nc xu xw hy ne
    exact ⟨Q,q,start.trans l⟩
  obtain ⟨a,L,la,ll,lg⟩ := shrink A B na cover no
  obtain ⟨d,R,rb,rr,rg⟩ := shrink B A nb ((union_comm B A).trans cover)
    (fun i hi j hj e => no j hj i hi e.symm)
  have eq := congrArg Finset.card cover
  rw [card_union_of_disjoint dis,card_erase_of_mem hz] at eq
  have bound : L ∪ R ⊆ S :=
    (union_subset_union la rb).trans (by rw [cover]; exact erase_subset ..)
  refine ⟨by omega,L ∪ R,bound,?_,fun x hx => ?_⟩
  · rw [card_sdiff_of_subset bound,card_union_of_disjoint (dis.mono la rb)]
    omega
  exact (mem_union.mp hx).elim (lg x) (rg x)

#print axioms Erdos556.OddEarly.inPiece
#print axioms Erdos556.OddEarly.many

end Leaf
end Erdos556.OddEarly
