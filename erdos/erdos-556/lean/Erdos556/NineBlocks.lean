import Erdos556.NineSeed
import Erdos556.OddPaths

/-! Supplement H. Peeling estimates for small pendant pieces. A C9-free
induced graph has a vertex of degree at most half its order, provided
its order is at least nine. The elementary bound obtained by iteration
is sufficient; no exact extremal theorem for small orders is needed. -/
namespace Erdos556.Nine.Blocks

open Core Repair Detour OddPaths

variable {c : Coloring 33} {g : Color} {S T : Group} {x : Vertex 33}

/-- If all degrees were greater than half, deleting one vertex would
leave a Hamilton circle; two neighbours at offset seven close C9. -/
theorem lowDegree (avoid : ¬ HasMonoCycle c 9) (g : Color) (big : 9 ≤ S.card) :
    ∃ x ∈ S, 2*Six.d (c.colourGraph g) S x ≤ S.card := by
  let G := c.colourGraph g
  by_contra! high
  change ∀ x ∈ S, S.card < 2*Six.d G S x at high
  obtain ⟨x,m⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  let D := S.erase x
  have len : D.card+1 = S.card := Finset.card_erase_add_one m
  have low : 2 ≤ D.card := by omega
  have hd : ∀ z ∈ D, D.card ≤ 2*Six.d G D z := by
    intro z mz
    have h := high z (Finset.mem_of_mem_erase mz)
    have k : Six.d G S z ≤ Six.d G D z + 1 := drop_degree G z x
    omega
  have dx : Six.d G D x = Six.d G S x := own_drop G x
  have many : D.card < Six.d G D x + Six.d G D x := by have := high _ m; omega
  have : NeZero D.card := ⟨by omega⟩
  obtain ⟨v,vi,vm,va⟩ := circular G low hd
  obtain ⟨i,u,w⟩ := hit G rfl vi vm many 7
  let r := fun j => v (i + Fin.ofNat D.card j)
  let p := fun j : Fin 9 => if j.val = 0 then x else r (j.val-1)
  have out (j : Nat) : r j ≠ x := (Finset.mem_erase.mp (vm _)).1
  apply avoid
  refine ⟨p,g,?_,?_⟩
  · intro j k eq
    apply Fin.ext
    unfold p at eq
    split_ifs at eq
    · omega
    · exact False.elim (out _ eq.symm)
    · exact False.elim (out _ eq)
    have h := congrArg Fin.val (add_left_cancel (vi eq))
    change (j.val-1)%D.card = (k.val-1)%D.card at h
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at h
    omega
  · intro j
    by_cases l : j.val = 0
    · have zero : j = 0 := Fin.ext l
      subst j
      rw [show next (0 : Fin 9) = 1 by decide]
      simpa [p,r] using u.2
    by_cases t : j.val = 8
    · have end' : j = 8 := Fin.ext t
      subst j
      rw [show next (8 : Fin 9) = 0 by decide]
      exact (c.symmetric _ _).trans w.2
    have eq := next_val_of_lt (i := j) (by omega)
    have a := va (i + Fin.ofNat D.card (j.val-1))
    rw [next_eq_add_one low,add_assoc,← EvenCore.ofSucc low,Nat.sub_add_cancel (by omega)] at a
    simp only [p,l,if_false,eq,Nat.add_one_ne_zero,Nat.add_sub_cancel]
    exact a.2


theorem joined (S T : Group) : join (restrict S) (restrict T) = restrict (S ∪ T) := by
  funext i
  by_cases a : i ∈ S <;> simp [join,restrict,a]

theorem apart (sep : Disjoint S T) : Apart (restrict S) (restrict T) := fun _ h =>
  decide_eq_false (Finset.disjoint_left.mp sep (of_decide_eq_true h))

theorem oneMask (x : Vertex 33) : restrict {x} = one x := by
  funext i
  simp [restrict,one]

theorem insertEdges (c : Coloring 33) (g : Color) (out : x ∉ S) :
    e c g (restrict (insert x S)) = e c g (restrict S) + Six.d (c.colourGraph g) S x := by
  have zero : e c g (one x) = 0 := by
    apply freeEdges
    rw [verts_one]
    intro i m j n ne
    exact False.elim (ne ((List.mem_singleton.mp m).trans (List.mem_singleton.mp n).symm))
  have eq : S ∪ {x} = insert x S := by ext z; simp
  have un := joined S {x}
  rw [oneMask,eq] at un
  have nx : restrict S x = false := decide_eq_false out
  rw [←un,e_join _ _ (addOne nx),zero,Nat.add_zero,cutOne _ _ nx]
  congr 1
  rw [contacts,List.countP_eq_length_filter,←List.toFinset_card_of_nodup
    ((distinctVerts _).filter _),List.toFinset_filter,vertsRestrict]
  unfold Six.d Six.N
  congr 1
  ext j
  simp only [Finset.mem_filter,decide_eq_true_eq]
  exact ⟨fun m => ⟨m.1,fun t => out (t.symm ▸ m.1),m.2⟩,fun m => ⟨m.1,m.2.2⟩⟩

theorem smallCap (avoid : ¬ HasMonoCycle c 9) (g : Color) (S : Group) :
    4 * e c g (restrict S) ≤ S.card * S.card + 48 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases big : 9 ≤ S.card
    · obtain ⟨x,hx,d⟩ := lowDegree avoid g big
      have cap := ih _ (Finset.erase_ssubset hx)
      have eq := Finset.card_erase_add_one hx
      have k := insertEdges c g (Finset.notMem_erase x S)
      rw [Finset.insert_erase hx,own_drop] at k
      have maxsize : S.card ≤ 33 := by simpa using Finset.card_le_univ S
      have ar : ∀ n : Fin 33, (n.val*n.val+48)/4 + (n.val+1)/2 ≤
          ((n.val+1)*(n.val+1)+48)/4 := by decide +kernel
      have f := ar ⟨(S.erase x).card,by omega⟩
      rw [←eq] at d ⊢
      simp only at f
      omega
    · have cap := completeCap c g (restrict S)
      rw [sizeRestrict] at cap
      have low : ∀ n : Fin 9, n.val*n.val ≤ 2*n.val+48 := by decide +kernel
      have t : S.card*S.card ≤ 2*S.card+48 := low ⟨S.card,by omega⟩
      omega

#print axioms Erdos556.Nine.Blocks.lowDegree
#print axioms Erdos556.Nine.Blocks.smallCap


/-- Extra profit allowed on a pendant set of r vertices. The anchor
is not included in r. -/
def excess (r : Nat) : Nat :=
  if r ≤ 7 then 0 else ((r+1)*(r+1)+48)/4 - 4*r

private theorem tables :
    (∀ m n : Fin 17, m.val+n.val ≤ 16 →
      excess m + excess n ≤ excess (m.val+n.val)) ∧
    (∀ n : Fin 17, 4*n.val ≤ ((n.val+1)*(n.val+1)+48)/4) ∧
    (∀ n : Fin 8, (n.val+1)*(n.val+1) ≤ 8*n.val+(n.val+1)) ∧
    (∀ s : Fin 24, 17 ≤ s.val →
      (s.val*s.val)/4 + 4*(33-s.val) + excess (33-s.val) ≤ 174) := by
  decide +kernel

theorem combine {m n : Nat} (le : m+n ≤ 16) :
    excess m + excess n ≤ excess (m+n) :=
  tables.1 ⟨m,by omega⟩ ⟨n,by omega⟩ le

theorem wholeLimit {s : Nat} (l : 17 ≤ s) (r : s ≤ 23) :
    s*s/4 + 4*(33-s) + excess (33-s) ≤ 174 :=
  tables.2.2.2 ⟨s,by omega⟩ l

theorem pendant (avoid : ¬ HasMonoCycle c 9) (g : Color) (out : x ∉ T)
    (limit : T.card ≤ 16) : e c g (restrict (insert x T)) ≤ 4*T.card + excess T.card := by
  by_cases low : T.card ≤ 7
  · have k := completeCap c g (restrict (insert x T))
    rw [sizeRestrict,Finset.card_insert_of_notMem out] at k
    have m : (T.card+1)*(T.card+1) ≤ 8*T.card+(T.card+1) := tables.2.2.1 ⟨T.card,by omega⟩
    omega
  · have k := smallCap avoid g (insert x T)
    rw [Finset.card_insert_of_notMem out] at k
    unfold excess
    rw [if_neg low]
    omega

#print axioms Erdos556.Nine.Blocks.pendant


/-- Relative 2-connectivity: a cut may split the original core Y,
but may not isolate a nonempty piece avoiding Y. -/
def Anchored (c : Coloring 33) (g : Color) (Y S : Group) :=
  ∀ z ∈ S, ∀ A D : Group, A.Nonempty → Disjoint A Y → Disjoint A D →
    A ∪ D = S.erase z → ∃ a ∈ A, ∃ d ∈ D, (c.colourGraph g).Adj a d

private theorem split {A D : Group} (out : x ∉ A ∪ D) (sep : Disjoint A D)
    (no : ∀ a ∈ A, ∀ d ∈ D, ¬(c.colourGraph g).Adj a d) :
    e c g (restrict (insert x (A ∪ D))) =
      e c g (restrict (insert x A)) + e c g (restrict (insert x D)) := by
  have xa : x ∉ A := fun t => out (Finset.mem_union_left _ t)
  have xd : x ∉ D := fun t => out (Finset.mem_union_right _ t)
  have zero : cut c g (restrict A) (restrict D) = 0 := by
    rw [cutProduct _ _ (apart sep)]
    apply List.countP_eq_zero.mpr
    rintro ⟨i,j⟩ m e
    obtain ⟨a,d⟩ := List.mem_product.mp m
    simp only [mem_verts,restrict,decide_eq_true_eq] at a d
    exact no i a j d ⟨fun k => Finset.disjoint_left.mp sep a (k.symm ▸ d),of_decide_eq_true e⟩
  have sum : Six.d (c.colourGraph g) (A ∪ D) x =
      Six.d (c.colourGraph g) A x + Six.d (c.colourGraph g) D x := by
    unfold Six.d Six.N
    rw [Finset.filter_union,Finset.card_union_of_disjoint
      (sep.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  rw [insertEdges _ _ out,insertEdges _ _ xa,insertEdges _ _ xd,←joined,
    e_join _ _ (apart sep),zero,sum]
  omega

/-- Strip one pendant side at a time. Only the final anchored
superset has to be proved bipartite, not any intermediate union. -/
theorem peel {B L R : Mask 33} (s : Setup c g B L R)
    (avoid : ¬HasMonoCycle c 9) (lo : 17 ≤ size B)
    (anchor : ∀ U, (verts B).toFinset ⊆ U →
      Anchored c g (verts B).toFinset U → Bip c g (restrict U))
    (sub : (verts B).toFinset ⊆ S) :
    e c g (restrict S) ≤ e c g B + 4*(S.card-size B) + excess (S.card-size B) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have big := Finset.card_le_card sub
    rw [List.toFinset_card_of_nodup (distinctVerts B),verts_length] at big
    by_cases h : Anchored c g (verts B).toFinset S
    · have t := s.opt.best _ (anchor S sub h)
      unfold phi at t
      rw [sizeRestrict] at t
      omega
    unfold Anchored at h
    push Not at h
    obtain ⟨z,mz,A,D,non,away,sep,un,no⟩ := h
    have out : z ∉ A ∪ D := by rw [un]; simp
    have eq : insert z (A ∪ D) = S := by rw [un,Finset.insert_erase mz]
    have xa : z ∉ A := fun t => out (Finset.mem_union_left _ t)
    have xd : z ∉ D := fun t => out (Finset.mem_union_right _ t)
    have y : (verts B).toFinset ⊆ insert z D := by
      intro i m
      by_cases e : i = z
      · exact Finset.mem_insert.mpr (.inl e)
      have u : i ∈ A ∪ D := un.symm ▸ Finset.mem_erase.mpr ⟨e,sub m⟩
      exact Finset.mem_insert.mpr (.inr ((Finset.mem_union.mp u).resolve_left
        (fun t => Finset.disjoint_left.mp away t m)))
    have ds : insert z D ⊆ S :=
      Finset.insert_subset mz ((Finset.subset_union_right.trans un.subset).trans
        (Finset.erase_subset _ _))
    have len : A.card + (insert z D).card = S.card := by
      have k := Finset.card_union_of_disjoint sep
      rw [un] at k
      rw [Finset.card_insert_of_notMem xd]
      have := Finset.card_erase_add_one mz
      omega
    have pos := Finset.card_pos.mpr non
    have ind := ih _ (Finset.ssubset_iff_subset_ne.mpr
      ⟨ds,fun e => by rw [e] at len; omega⟩) y
    have small := Finset.card_le_card y
    rw [List.toFinset_card_of_nodup (distinctVerts B),verts_length] at small
    have maxsize : S.card ≤ 33 := by simpa using Finset.card_le_univ S
    have price := pendant avoid g xa (by omega)
    have add := combine (m := A.card) (n := (insert z D).card - size B) (by omega)
    rw [show A.card + ((insert z D).card - size B) = S.card-size B by omega] at add
    have split' := split out sep no
    rw [eq] at split'
    omega

theorem contradiction {B L R : Mask 33} (s : Setup c g B L R)
    (avoid : ¬HasMonoCycle c 9) (lo : 17 ≤ size B) (hi : size B ≤ 23)
    (anchor : ∀ U, (verts B).toFinset ⊆ U →
      Anchored c g (verts B).toFinset U → Bip c g (restrict U)) : False := by
  have t := peel s avoid lo anchor (Finset.subset_univ _)
  have eq : restrict Finset.univ = whole 33 := by funext x; simp [restrict,whole]
  rw [eq,Finset.card_univ,Fintype.card_fin] at t
  have cap := s.bound.trans (Ear.balanced s)
  have high := s.dense
  have bound := wholeLimit lo hi
  omega

#print axioms Erdos556.Nine.Blocks.peel
#print axioms Erdos556.Nine.Blocks.contradiction

end Erdos556.Nine.Blocks
