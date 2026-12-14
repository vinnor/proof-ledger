import Erdos556.NineContact

/-! Unavailable positive neighbours of an exterior vertex. A pair of
distinct representatives at labels two positions apart would extend
the prescribed path by two. All indices are zero-based. -/
namespace Erdos556.Nine.Detour

open Core Repair

variable {c : Coloring 33} {g : Color} {B L R : Mask 33}
  {P : List (Vertex 33)} {x y z t w : Vertex 33} {b : Bool}

def shore (S : Group) (L : Mask 33) (b : Bool) := S.filter (fun i => L i = b)
def active (c : Coloring 33) (g : Color) (B L : Mask 33) (P : List (Vertex 33)) (b : Bool) :=
  shore (positive c g P (exterior B P)) L b

def need (q : Nat) (b : Bool) := if b then Price.r q else Price.y q

namespace Seed

private theorem insertList (s : Seed c g B L R P x y)
    {i j : Fin P.length} (lt : i.val < j.val)
    {Q : List (Vertex 33)} (nd : Q.Nodup) (sub : ∀ u ∈ Q, u ∈ exterior B P)
    (len : Q.length + i.val = j.val + 1)
    (hd : Q.head? = some z) (tl : Q.getLast? = some w)
    (inside : Q.IsChain (fun a d => c.color a d = g))
    (a : i ∈ labels c g P z) (d : j ∈ labels c g P w) : False := by
  let A := P.take (i.val+1)
  let D := P.drop j.val
  have ma : A ⊆ P := fun _ t => List.mem_of_mem_take t
  have md : D ⊆ P := fun _ t => List.mem_of_mem_drop t
  have sep : ∀ v ∈ Q, v ∉ P := by
    intro v m n
    exact (Finset.mem_sdiff.mp (sub _ m)).2 (List.mem_toFinset.mpr n)
  have dis : A.Disjoint D := by
    intro v u r
    obtain ⟨k,hk,e⟩ := List.mem_iff_getElem.mp u
    obtain ⟨l,hl,f⟩ := List.mem_iff_getElem.mp r
    unfold A at hk e
    unfold D at hl f
    rw [List.getElem_take] at e
    rw [List.getElem_drop] at f
    have t := (List.getElem_inj s.nd).mp (e.trans f.symm)
    rw [List.length_take] at hk
    omega
  have na : A.Nodup := s.nd.sublist (List.take_sublist _ _)
  have nd' : D.Nodup := s.nd.sublist (List.drop_sublist _ _)
  have la : A.getLast? = some (P.get i) := by simp [A,List.getLast?_take]
  have fd : D.head? = some (P.get j) := by simp [D,List.head?_drop]
  have first : c.color (P.get i) z = g := (c.symmetric _ _).trans (Finset.mem_filter.mp a).2
  have last : c.color w (P.get j) = g := (Finset.mem_filter.mp d).2
  have join : (A ++ Q).IsChain (fun i j => c.color i j = g) :=
    List.isChain_append.mpr ⟨s.chain.take _,inside,by simpa [la,hd] using first⟩
  apply s.blocked
  refine ⟨(A ++ Q) ++ D,?_,?_,?_,?_,?_,?_⟩
  · apply (na.append nd (fun _ a m => sep _ m (ma a))).append nd'
    intro v h k
    rcases List.mem_append.mp h with t|t
    · exact dis t k
    · exact sep _ t (md k)
  · intro v h
    rcases List.mem_append.mp h with t|t
    · rcases List.mem_append.mp t with m|m
      · exact s.sub (ma m)
      · exact List.mem_toFinset.mp (Finset.mem_sdiff.mp (sub _ m)).1
    · exact s.sub (md t)
  · simp only [A,D,List.length_append,List.length_take,List.length_drop]
    omega
  · simp [List.head?_append,A,List.head?_take,s.head]
  · simp [List.getLast?_append,D,List.getLast?_drop,s.last,show ¬P.length ≤ j.val by omega]
  · exact List.isChain_append.mpr ⟨join,s.chain.drop _,
      by simpa [List.getLast?_append,tl,fd] using last⟩

private theorem noOne (s : Seed c g B L R P x y)
    {i j : Fin P.length} (mz : z ∈ exterior B P) (mw : w ∈ exterior B P)
    (ne : z ≠ w) (e : c.color z w = g)
    (a : i ∈ labels c g P z) (d : j ∈ labels c g P w) :
    i.val+1 ≠ j.val := by
  intro eq
  exact s.insertList (by omega : i.val < j.val) (Q := [z,w]) (by simp [ne])
    (by simp [mz,mw]) (by simp; omega) rfl rfl (by simp [e]) a d

private theorem sameTwo (s : Seed c g B L R P x y)
    {i j : Fin P.length} (mz : z ∈ exterior B P) (mt : t ∈ exterior B P)
    (mw : w ∈ exterior B P) (tz : t ≠ z) (wz : w ≠ z) (u : c.color z t = g)
    (v : c.color z w = g) (a : i ∈ labels c g P t) (d : j ∈ labels c g P w)
    (gap : i.val+2 = j.val ∨ j.val+2 = i.val) : t = w := by
  by_contra ne
  have u' := (c.symmetric _ _).trans u
  have v' := (c.symmetric _ _).trans v
  rcases gap with e|e
  · exact s.insertList (by omega : i.val < j.val) (Q := [t,z,w])
      (by simp [tz,ne,wz.symm]) (by simp [mt,mz,mw]) (by simp; omega)
      rfl rfl (by simp [u',v]) a d
  · exact s.insertList (by omega : j.val < i.val) (Q := [w,z,t])
      (by simp [wz,Ne.symm ne,tz.symm]) (by simp [mt,mz,mw]) (by simp; omega)
      rfl rfl (by simp [v',u]) d a

theorem atLabel (s : Seed c g B L R P x y) (i : Fin P.length) :
    L (P.get i) = true ↔ i.val%2 = 0 := by
  obtain ⟨i,hi⟩ := i
  change L P[i] = true ↔ i%2 = 0
  induction i with
  | zero =>
    have hd := s.head
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem hi] at hd
    rw [Option.some.inj hd,s.first]
    simp
  | succ i ih =>
    have e := s.acrossCore (s.sub (List.getElem_mem (by omega : i < P.length)))
      (s.sub (List.getElem_mem hi))
      (fun eq => Nat.ne_of_lt (Nat.lt_succ_self i) ((List.getElem_inj s.nd).mp eq))
      (List.isChain_iff_getElem.mp s.chain i hi)
    specialize ih (by omega)
    revert e ih
    cases L P[i] <;> cases L P[i+1] <;> simp <;> omega


theorem shoreBound (s : Seed c g B L R P x y) (b : Bool) :
    (shore P.toFinset L b).card ≤ if b then Price.H P.length else Price.h P.length := by
  rw [←Finset.card_range (if b then Price.H P.length else Price.h P.length)]
  let i := fun z => P.idxOf z
  have data : ∀ z ∈ shore P.toFinset L b,
      i z < P.length ∧ P[i z]? = some z ∧ (b = true ↔ i z % 2 = 0) := by
    intro z mz
    obtain ⟨m,e⟩ := Finset.mem_filter.mp mz
    have lt := List.idxOf_lt_length_of_mem (List.mem_toFinset.mp m)
    have t := List.getElem_idxOf lt
    have p := s.atLabel ⟨i z,lt⟩
    change L P[P.idxOf z] = true ↔ i z%2 = 0 at p
    rw [t,e] at p
    exact ⟨lt,by unfold i; rw [List.getElem?_eq_getElem lt,t],p⟩
  apply Finset.card_le_card_of_injOn (fun z => i z/2)
  · intro z m
    obtain ⟨l,_,e⟩ := data _ m
    apply Finset.mem_range.mpr
    change i z/2 < _
    unfold Price.H Price.h
    split
    · omega
    · rename_i h
      have odd := e.not.mp h
      omega
  · intro z m w n eq
    obtain ⟨_,ez,hz⟩ := data _ m
    obtain ⟨_,ew,hw⟩ := data _ n
    change i z/2 = i w/2 at eq
    have same : i z = i w := by
      by_cases t : b = true
      · have a := hz.mp t; have d := hw.mp t; omega
      · have a := hz.not.mp t; have d := hw.not.mp t; omega
    rw [same,ew] at ez
    exact (Option.some.inj ez).symm

theorem labelFloor (s : Seed c g B L R P x y)
    (i : Fin P.length) (side : L (P.get i) = !b) :
    need P.length b ≤ ((active c g B L P b).filter (fun t => i ∈ labels c g P t)).card := by
  let h := P.get i
  let e := fun z => L h ≠ L z ∧ c.color h z = g
  have bd := s.degreeSplit (s.sub (P.get_mem i))
  simp only [arc,Finset.sum_boole,Nat.cast_id] at bd
  have sub : P.toFinset.filter e ⊆ shore P.toFinset L b := by
    intro z m
    obtain ⟨p,t,_⟩ := Finset.mem_filter.mp m
    refine Finset.mem_filter.mpr ⟨p,?_⟩
    change L (P.get i) ≠ L z at t
    rw [side] at t
    revert t
    cases b <;> cases L z <;> simp
  have out : (exterior B P).filter e ⊆
      (active c g B L P b).filter (fun t => i ∈ labels c g P t) := by
    intro z m
    obtain ⟨p,t,w⟩ := Finset.mem_filter.mp m
    have l : i ∈ labels c g P z := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(c.symmetric _ _).trans w⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨p,Finset.card_pos.mpr ⟨i,l⟩⟩,?_⟩,l⟩
    change L (P.get i) ≠ L z at t
    rw [side] at t
    revert t
    cases b <;> cases L z <;> simp
  have a := (Finset.card_le_card sub).trans (s.shoreBound b)
  have d := Finset.card_le_card out
  change 5 ≤ ((exterior B P).filter e).card + (P.toFinset.filter e).card at bd
  apply le_trans _ d
  unfold need Price.r Price.y
  split_ifs at * <;> omega

theorem activeFloor (s : Seed c g B L R P x y) (b : Bool) :
    need P.length b ≤ (active c g B L P b).card := by
  have lo := s.low
  let i : Fin P.length := ⟨if b then 1 else 0,by split <;> omega⟩
  have t := s.atLabel i
  have side : L (P.get i) = !b := by
    revert t
    cases h : L (P.get i) <;> cases e : b <;> simp [i,e]
  exact (s.labelFloor i side).trans (Finset.card_filter_le _ _)

private theorem activeLabel (s : Seed c g B L R P x y)
    (mz : z ∈ exterior B P) (lz : L z = b)
    {i : Fin P.length} (a : i ∈ labels c g P z) : L (P.get i) = !b := by
  obtain ⟨m,o⟩ := Finset.mem_sdiff.mp mz
  have ne : z ≠ P.get i := fun e => o (List.mem_toFinset.mpr (e.symm ▸ P.get_mem i))
  have h := s.acrossCore (List.mem_toFinset.mp m) (s.sub (P.get_mem i)) ne
    (Finset.mem_filter.mp a).2
  exact (Bool.eq_not_of_ne (Ne.symm h)).trans (by rw [lz])


private def seen (c : Coloring 33) (g : Color) (B L : Mask 33)
    (P : List (Vertex 33)) (z : Vertex 33) (b : Bool) :=
  (active c g B L P b).filter (fun t => c.color z t = g)

private theorem supply (s : Seed c g B L R P x y)
    (over : (active c g B L P b).card < (seen c g B L P z b).card + need P.length b)
    (i : Fin P.length) (l : L (P.get i) = !b) :
    ∃ t ∈ seen c g B L P z b, i ∈ labels c g P t := by
  let A := active c g B L P b
  let V := seen c g B L P z b
  let X := A.filter (fun t => i ∈ labels c g P t)
  have le : V ⊆ A := Finset.filter_subset _ _
  have eq := Finset.card_sdiff_add_card_eq_card le
  by_contra! bad
  have sub : X ⊆ A \ V := by
    intro t m
    obtain ⟨a,k⟩ := Finset.mem_filter.mp m
    exact Finset.mem_sdiff.mpr ⟨a,fun e => bad t e k⟩
  have f := (s.labelFloor _ l).trans (Finset.card_le_card sub)
  change A.card < V.card + need P.length b at over
  omega

private theorem witness (m : t ∈ seen c g B L P z b) (lz : L z = !b) :
    t ∈ exterior B P ∧ L t = b ∧ c.color z t = g ∧ t ≠ z ∧ 0 < count c g P t := by
  obtain ⟨u,e⟩ := Finset.mem_filter.mp m
  obtain ⟨v,k⟩ := Finset.mem_filter.mp u
  obtain ⟨p,n⟩ := Finset.mem_filter.mp v
  refine ⟨p,k,e,?_,n⟩
  rintro rfl
  rw [k] at lz
  cases b <;> simp at lz

private theorem blockPositive (s : Seed c g B L R P x y)
    (mz : z ∈ exterior B P) (lz : L z = !b)
    (over : (active c g B L P b).card < (seen c g B L P z b).card + need P.length b)
    (pos : 0 < count c g P z) : False := by
  obtain ⟨i,t⟩ := Finset.card_pos.mp pos
  have p := s.activeLabel mz lz t
  rw [Bool.not_not] at p
  have low := s.low
  let j : Fin P.length := ⟨if i.val+1 < P.length then i.val+1 else i.val-1,
    by split <;> omega⟩
  have step : i.val+1 = j.val ∨ j.val+1 = i.val := by unfold j; split <;> simp; omega
  have l : L (P.get j) = !b := by
    have a := s.atLabel i
    have d := s.atLabel j
    rw [p] at a
    revert a d
    cases b <;> cases L (P.get j) <;> simp <;> omega
  obtain ⟨w,m,h⟩ := s.supply over j l
  obtain ⟨mw,_,e,ne,_⟩ := witness m lz
  rcases step with k|k
  · exact s.noOne mz mw ne.symm e t h k
  · exact s.noOne mw mz ne ((c.symmetric _ _).trans e) h t k

private theorem unique (s : Seed c g B L R P x y)
    (mz : z ∈ exterior B P) (lz : L z = !b)
    (over : (active c g B L P b).card < (seen c g B L P z b).card + need P.length b) :
    (seen c g B L P z b).card ≤ 1 := by
  have lo := s.low
  have hi := s.high
  let i : Fin P.length := ⟨if b then 1 else 0,by split <;> omega⟩
  let j : Fin P.length := ⟨i.val+2,by unfold i; split <;> simp <;> omega⟩
  have il : L (P.get i) = !b := by
    have t := s.atLabel i
    revert t
    cases L (P.get i) <;> cases e : b <;> simp [i,e]
  have jl : L (P.get j) = !b := by
    have t := s.atLabel j
    revert t
    cases L (P.get j) <;> cases e : b <;> simp [j,i,e]
  obtain ⟨a,ma,aa⟩ := s.supply over i il
  obtain ⟨d,md,dd⟩ := s.supply over j jl
  obtain ⟨oa,_,ea,na,_⟩ := witness ma lz
  obtain ⟨od,_,ed,nd,_⟩ := witness md lz
  have ad := s.sameTwo mz oa od na nd ea ed aa dd (.inl rfl)
  have eq : ∀ t ∈ seen c g B L P z b, t = d := by
    intro t m
    obtain ⟨o,k,e,n,pos⟩ := witness m lz
    obtain ⟨u,mm⟩ := Finset.card_pos.mp pos
    have p := s.activeLabel o k mm
    have ru := s.atLabel u
    rw [p] at ru
    have pat : u.val = i.val ∨ u.val = j.val ∨ u.val = j.val+2 := by
      unfold j i
      revert ru
      cases b <;> simp <;> omega
    rcases pat with r|r|r
    · exact s.sameTwo mz o od n nd e ed mm dd (.inl (by rw [r]))
    · rw [←ad]
      exact s.sameTwo mz o oa n na e ea mm aa (.inr (by rw [r]))
    · exact s.sameTwo mz o od n nd e ed mm dd (.inr r.symm)
  exact Finset.card_le_one.mpr (fun _ m _ n => (eq _ m).trans (eq _ n).symm)


theorem unavailable (s : Seed c g B L R P x y)
    (mz : z ∈ exterior B P) (lz : L z = !b) :
    let X := (active c g B L P b).card
    let k := need P.length b
    let hits := ∑ w ∈ active c g B L P b, arc c g L z w
    hits ≤ X - min k (X-1) ∧ (0 < count c g P z → hits ≤ X-k) := by
  intro X k hits
  have le : hits ≤ (seen c g B L P z b).card := by
    unfold hits
    simp only [arc,Finset.sum_boole,Nat.cast_id]
    apply Finset.card_le_card
    intro w m
    obtain ⟨u,_,t⟩ := Finset.mem_filter.mp m
    exact Finset.mem_filter.mpr ⟨u,t⟩
  by_cases over : X < (seen c g B L P z b).card + k
  · have unique := s.unique mz lz over
    have low : 1 ≤ X := by
      have f := s.activeFloor b
      have high := s.high
      unfold need Price.r Price.y Price.h Price.H at f
      unfold X
      split at f <;> omega
    exact ⟨by omega,fun pos => False.elim (s.blockPositive mz lz over pos)⟩
  · omega

end Seed

def cold (c : Coloring 33) (g : Color) (B L : Mask 33) (P : List (Vertex 33)) (b : Bool) :=
  shore ((exterior B P).filter (fun z => ¬0 < count c g P z)) L b

namespace Seed

theorem between (s : Seed c g B L R P x y) (b : Bool) :
    let F := active c g B L P
    links c g L (F (!b)) (F b) ≤ (F (!b)).card * ((F b).card - need P.length b) := by
  intro F
  unfold links
  rw [←smul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro z m
  obtain ⟨a,l⟩ := Finset.mem_filter.mp m
  obtain ⟨mz,p⟩ := Finset.mem_filter.mp a
  exact (s.unavailable mz l).2 p

theorem fringe (s : Seed c g B L R P x y) (b : Bool) :
    let X := active c g B L P b
    let Z := cold c g B L P (!b)
    links c g L Z X ≤ Z.card * (X.card - min (need P.length b) (X.card-1)) := by
  intro X Z
  unfold links
  rw [←smul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro z m
  obtain ⟨a,l⟩ := Finset.mem_filter.mp m
  exact (s.unavailable (Finset.mem_filter.mp a).1 l).1

end Seed

#print axioms Erdos556.Nine.Detour.Seed.unavailable
#print axioms Erdos556.Nine.Detour.Seed.between
#print axioms Erdos556.Nine.Detour.Seed.fringe


def restrict (S : Group) : Mask 33 := fun i => decide (i ∈ S)

theorem vertsRestrict (S : Group) : (verts (restrict S)).toFinset = S := by
  ext i; simp [restrict]

theorem sizeRestrict (S : Group) : size (restrict S) = S.card := by
  rw [←verts_length,←List.toFinset_card_of_nodup (distinctVerts _),vertsRestrict]

theorem splitShore (S : Group) (L : Mask 33) :
    Disjoint (shore S L true) (shore S L false) ∧ shore S L true ∪ shore S L false = S := by
  constructor
  · simp [Finset.disjoint_left,shore]; aesop
  · ext i
    cases v : L i <;> simp [shore,v]

theorem linksAdd (c : Coloring 33) (g : Color) (L : Mask 33) {U V : Group}
    (ap : Disjoint U V) (W : Group) :
    links c g L (U ∪ V) W = links c g L U W + links c g L V W :=
  Finset.sum_union ap

theorem linksSplit (c : Coloring 33) (g : Color) (L : Mask 33) {U V : Group}
    (ap : Disjoint U V) :
    links c g L (U ∪ V) (U ∪ V) =
    links c g L U U + links c g L V V + 2*links c g L U V := by
  rw [linksAdd _ _ _ ap,linksSym _ _ _ U (U ∪ V),linksSym _ _ _ V (U ∪ V),
    linksAdd _ _ _ ap,linksAdd _ _ _ ap,linksSym _ _ _ V U]
  omega

theorem acrossSum (c : Coloring 33) (g : Color) (L : Mask 33) (U : Group) :
    links c g L U U = 2*links c g L (shore U L true) (shore U L false) := by
  have no (b : Bool) : links c g L (shore U L b) (shore U L b) = 0 := by
    apply Finset.sum_eq_zero
    intro z m
    apply Finset.sum_eq_zero
    intro w n
    simp [arc,(Finset.mem_filter.mp m).2,(Finset.mem_filter.mp n).2]
  obtain ⟨ap,e⟩ := splitShore U L
  have k := linksSplit c g L ap
  rwa [e,no,no,Nat.zero_add] at k

theorem linkCap (c : Coloring 33) (g : Color) (L : Mask 33) (U V : Group) :
    links c g L U V ≤ U.card * V.card := by
  rw [←smul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro i _
  simp only [arc,Finset.sum_boole,Nat.cast_id]
  exact Finset.card_filter_le _ _

namespace Seed

theorem cutLinks (s : Seed c g B L R P x y)
    {U V : Group} (ap : Disjoint U V) (us : U ⊆ (verts B).toFinset)
    (vs : V ⊆ (verts B).toFinset) :
    cut c g (restrict U) (restrict V) = links c g L U V := by
  have apart : Apart (restrict U) (restrict V) := by
    intro i m
    exact decide_eq_false (Finset.disjoint_left.mp ap (of_decide_eq_true m))
  rw [cutSum _ _ apart,←List.sum_toFinset _ (distinctVerts _),vertsRestrict]
  apply Finset.sum_congr rfl
  intro i hi
  unfold contacts
  rw [List.countP_eq_length_filter,←List.toFinset_card_of_nodup ((distinctVerts _).filter _),
    List.toFinset_filter,vertsRestrict]
  simp only [arc,Finset.sum_boole,Nat.cast_id,decide_eq_true_eq]
  congr 1
  ext j
  simp only [Finset.mem_filter]
  exact ⟨fun m => ⟨m.1,s.acrossCore (List.mem_toFinset.mp (us hi))
    (List.mem_toFinset.mp (vs m.1)) (fun e => Finset.disjoint_left.mp ap hi (e.symm ▸ m.1)) m.2,m.2⟩,
    fun m => ⟨m.1,m.2.2⟩⟩

theorem induced (s : Seed c g B L R P x y) {U : Group} (sub : U ⊆ (verts B).toFinset) :
    e c g (restrict U) = links c g L (shore U L true) (shore U L false) := by
  have free (b : Bool) : Free c g (verts (restrict (shore U L b))) := by
    intro i m j n ne link
    simp [restrict,shore] at m n
    exact s.acrossCore (List.mem_toFinset.mp (sub m.1)) (List.mem_toFinset.mp (sub n.1))
      ne link (m.2.trans n.2.symm)
  obtain ⟨ap,un⟩ := splitShore U L
  have apart : Apart (restrict (shore U L true)) (restrict (shore U L false)) :=
    fun _ m => decide_eq_false (Finset.disjoint_left.mp ap (of_decide_eq_true m))
  have eq : join (restrict (shore U L true)) (restrict (shore U L false)) = restrict U := by
    funext i
    cases p : L i <;> simp [join,restrict,shore,p]
  have k := e_join c g apart
  rw [eq,freeEdges (free true),freeEdges (free false),Nat.zero_add] at k
  exact k.trans (s.cutLinks ap ((Finset.filter_subset _ _).trans sub)
    ((Finset.filter_subset _ _).trans sub))

end Seed

namespace Seed

private theorem coreEdges (s : Seed c g B L R P x y) :
    let U := exterior B P
    let A := ∑ i ∈ U, count c g P i
    P.length + U.card = size B ∧ Price.T P.length ≤ A ∧
    4*U.card + Price.T P.length ≤ A + links c g L (shore U L true) (shore U L false) := by
  intro U A
  let W := P.toFinset
  have sub : W ⊆ (verts B).toFinset :=
    fun _ m => List.mem_toFinset.mpr (s.sub (List.mem_toFinset.mp m))
  have us : U ⊆ (verts B).toFinset := Finset.sdiff_subset
  have ap : Disjoint U W := Finset.sdiff_disjoint
  have sep : Apart (restrict U) (restrict W) := fun _ m =>
    decide_eq_false (Finset.disjoint_left.mp ap (of_decide_eq_true m))
  have eq : join (restrict U) (restrict W) = B := by
    funext i
    cases h : B i <;> by_cases m : i ∈ P
    · exact False.elim (Bool.false_ne_true (h.symm.trans (mem_verts.mp (s.sub m))))
    all_goals simp [join,restrict,U,W,exterior,h,m]
  have len : size (restrict W) = P.length := (sizeRestrict _).trans
    (List.toFinset_card_of_nodup s.nd)
  have sizeEq := size_join sep
  rw [eq,len,sizeRestrict] at sizeEq
  have cap : e c g (restrict W) ≤ Price.h P.length * Price.H P.length := by
    rw [s.induced sub,linksSym]
    exact (linkCap _ _ _ _ _).trans (Nat.mul_le_mul (s.shoreBound false) (s.shoreBound true))
  have cutEq : cut c g (restrict U) (restrict W) = A := by
    rw [s.cutLinks ap us sub]
    apply Finset.sum_congr rfl
    intro i m
    rw [pathCount c g i s.nd]
    simp only [arc,Finset.sum_boole,Nat.cast_id]
    congr 1
    ext j
    simp only [Finset.mem_filter]
    exact ⟨fun p => ⟨p.1,p.2.2⟩,
      fun p => ⟨p.1,s.acrossCore (List.mem_toFinset.mp (us m)) (List.mem_toFinset.mp (sub p.1))
        (fun t => Finset.disjoint_left.mp ap m (t.symm ▸ p.1)) p.2,p.2⟩⟩
  have lo := s.low
  have high := s.high
  have opt := s.core.opt
  rw [←eq] at opt
  have deleted := bip_deletion opt sep (by omega)
  rw [len,cutEq] at deleted
  have total := e_join c g sep
  rw [eq,s.induced us,cutEq] at total
  have gain := s.core.strict (by omega)
  have small : Price.h P.length * Price.H P.length ≤ 4*P.length := by
    apply le_trans (Nat.mul_le_mul_right _ (show Price.h P.length ≤ 4 by unfold Price.h; omega))
    exact Nat.mul_le_mul_left _ (by unfold Price.H; omega)
  unfold Price.T
  omega

private theorem activeCap (s : Seed c g B L R P x y) :
    (∑ i ∈ exterior B P, count c g P i) ≤
    Price.h P.length*(active c g B L P true).card +
    Price.H P.length*(active c g B L P false).card := by
  let U := exterior B P
  let V := positive c g P U
  have eq : (∑ i ∈ V, count c g P i) = ∑ i ∈ U, count c g P i := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro z m n
    exact Nat.eq_zero_of_not_pos (fun t => n (Finset.mem_filter.mpr ⟨m,t⟩))
  obtain ⟨ap,u⟩ := splitShore V L
  rw [←eq,←u,Finset.sum_union ap]
  have bd (b : Bool) : (∑ i ∈ shore V L b, count c g P i) ≤
      (if b then Price.h P.length else Price.H P.length)*(shore V L b).card := by
    rw [Nat.mul_comm,←smul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro i m
    obtain ⟨t,k⟩ := Finset.mem_filter.mp m
    have v := s.countBound (Finset.mem_filter.mp t).1
    rw [threshold,k] at v
    exact v
  exact Nat.add_le_add (bd true) (bd false)

end Seed


private theorem partition (c : Coloring 33) (g : Color) (B L : Mask 33)
    (P : List (Vertex 33)) (b : Bool) :
    Disjoint (active c g B L P b) (cold c g B L P b) ∧
    active c g B L P b ∪ cold c g B L P b = shore (exterior B P) L b := by
  constructor
  · apply Finset.disjoint_left.mpr
    intro i m n
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp n).1).2
      (Finset.mem_filter.mp (Finset.mem_filter.mp m).1).2
  · ext i
    by_cases h : 0 < count c g P i <;> simp [cold,active,positive,shore,h] <;> grind

namespace Seed

/-- No prescribed path on four, five or six vertices can be
unextendible in the indicated range of strict bipartite core orders. -/
theorem extendsTwo (s : Seed c g B L R P x y)
    (lo : 17 ≤ size B) (hi : size B ≤ 26) : False := by
  let U := exterior B P
  let V := positive c g P U
  let X := active c g B L P true
  let Y := active c g B L P false
  let D := cold c g B L P true
  let F := cold c g B L P false
  let Z := links c g L D F + links c g L D Y + links c g L F X
  let E := links c g L X Y
  let A := ∑ i ∈ U, count c g P i
  obtain ⟨dx,l⟩ : Disjoint X D ∧ X ∪ D = shore U L true := partition _ _ _ _ _ _
  obtain ⟨fy,r⟩ : Disjoint Y F ∧ Y ∪ F = shore U L false := partition _ _ _ _ _ _
  have parts : U.card = X.card + D.card + Y.card + F.card := by
    obtain ⟨ap,eq⟩ := splitShore U L
    have len := Finset.card_union_of_disjoint ap
    rw [eq,←l,←r,Finset.card_union_of_disjoint dx,Finset.card_union_of_disjoint fy] at len
    omega
  have ed : links c g L (shore U L true) (shore U L false) = E + Z := by
    rw [←l,←r,linksAdd _ _ _ dx,linksSym _ _ _ X (Y ∪ F),linksSym _ _ _ D (Y ∪ F),
      linksAdd _ _ _ fy,linksAdd _ _ _ fy,linksSym _ _ _ Y X,linksSym _ _ _ Y D,
      linksSym _ _ _ F D]
    unfold E Z
    omega
  obtain ⟨len,floor,total⟩ := s.coreEdges
  change P.length + U.card = size B at len
  change 4*U.card + Price.T P.length ≤ A + links c g L (shore U L true) (shore U L false) at total
  rw [ed,←Nat.add_assoc] at total
  apply Price.impossible (A := A) s.low s.high (by omega) (by omega) parts
    (s.activeFloor true) (s.activeFloor false) floor s.activeCap total
  · apply le_min
    · exact s.between false
    · rw [show E = links c g L Y X from linksSym _ _ _ _ _]
      exact s.between true
  · have d : links c g L D Y ≤ D.card*(Y.card-Price.my P.length Y.card) := s.fringe false
    have f : links c g L F X ≤ (X.card-Price.mx P.length X.card)*F.card := by
      rw [Nat.mul_comm]
      exact s.fringe true
    exact Nat.add_le_add (Nat.add_le_add (linkCap _ _ _ _ _) d) f
  · have w : 6*A + links c g L V V ≤ 2*((Price.H P.length-1)*U.card) + 6*V.card :=
      s.totalContact
    have de : links c g L V V = 2*E := acrossSum c g L V
    have pv : V.card = X.card + Y.card := by
      obtain ⟨ap,eq⟩ := splitShore V L
      exact (congrArg Finset.card eq.symm).trans (Finset.card_union_of_disjoint ap)
    rw [de,pv] at w
    omega

end Seed

/-- Path extension for both parity cases. No restriction on the
orientation of the terminal shore is needed. -/
theorem extendPath (s : Setup c g B L R) (lo : 17 ≤ size B) (hi : size B ≤ 26)
    (first : x ∈ verts L) {q : Nat} (low : 4 ≤ q) (high : q ≤ 6)
    (p : PathOn c g B x y q) : PathOn c g B x y (q+2) := by
  obtain ⟨P,nd,sub,rfl,hd,tl,ch⟩ := p
  by_contra no
  exact Seed.extendsTwo ⟨s,mem_verts.mp first,nd,sub,hd,tl,ch,low,high,no⟩ lo hi

#print axioms Erdos556.Nine.Detour.Seed.extendsTwo
#print axioms Erdos556.Nine.Detour.extendPath

end Erdos556.Nine.Detour
