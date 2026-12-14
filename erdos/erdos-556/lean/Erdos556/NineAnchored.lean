import Erdos556.NineBlocks
import Erdos556.OddLong

/-! Relative ear growth for Supplement H. Add a virtual clique on the
core only for finding an ear. Every nonempty ear found by linkage
then consists entirely of original graph edges. -/
namespace Erdos556.Nine.Blocks

open Core Detour OddLinkage OddLong Finset

variable {c : Coloring 33} {g : Color} {B L R : Mask 33}
  {S T Y : Group} {x y : Vertex 33}

private def tie (G : SimpleGraph (Vertex 33)) (Y : Group) : SimpleGraph (Vertex 33) where
  Adj i j := G.Adj i j ∨ (i ∈ Y ∧ j ∈ Y ∧ i ≠ j)
  symm := ⟨fun _ _ h => h.imp (fun t => t.symm) (fun t => ⟨t.2.1,t.1,t.2.2.symm⟩)⟩
  loopless := ⟨fun _ h => h.elim (fun t => t.ne rfl) (fun t => t.2.2 rfl)⟩

private theorem tied (h : Anchored c g Y S) :
    OddBlock.NoCut (tie (c.colourGraph g) Y) S := by
  intro z hz A D a d sep un
  by_cases u : Disjoint A Y
  · obtain ⟨i,m,j,n,e⟩ := h _ hz _ _ a u sep un
    exact ⟨i,m,j,n,.inl e⟩
  by_cases v : Disjoint D Y
  · obtain ⟨j,n,i,m,e⟩ := h _ hz _ _ d v sep.symm ((union_comm D A).trans un)
    exact ⟨i,m,j,n,.inl e.symm⟩
  obtain ⟨i,m,o⟩ := not_disjoint_iff.mp u
  obtain ⟨j,n,p⟩ := not_disjoint_iff.mp v
  exact ⟨i,m,j,n,.inr ⟨o,p,fun t => disjoint_left.mp sep m (t.symm ▸ n)⟩⟩

private theorem original {G : SimpleGraph (Vertex 33)} {W : List (Vertex 33)}
    (ne : W ≠ []) (avoid : ∀ z ∈ W, z ∉ Y)
    (chain : (x::(W++[y])).IsChain (tie G Y).Adj) :
    (x::(W++[y])).IsChain G.Adj := by
  induction W generalizing x with
  | nil => contradiction
  | cons z W ih =>
    obtain ⟨a,t⟩ := List.isChain_cons_cons.mp chain
    have out := avoid z (by simp)
    refine List.isChain_cons_cons.mpr ⟨a.resolve_right (fun k => out k.2.1),?_⟩
    by_cases empty : W = []
    · subst W
      have k : (tie G Y).Adj z y := (List.isChain_cons_cons.mp t).1
      exact List.IsChain.cons_cons (k.resolve_right (fun e => out e.1)) (by simp)
    exact ih empty (fun u m => avoid u (List.mem_cons_of_mem _ m)) t

private theorem parity {W : List (Vertex 33)}
    (no : ¬ ∃ n v, Ear.Wrong c g B (whole 33) L n v)
    (hd : W.head? = some x) (tl : W.getLast? = some y)
    (mx : B x = true) (my : B y = true) (ne : x ≠ y)
    (nd : W.Nodup) (chain : W.IsChain (c.colourGraph g).Adj)
    (only : ∀ z ∈ W, B z = true → z = x ∨ z = y) :
    L x = L y ↔ (W.length-1)%2 = 0 := by
  have non : W ≠ [] := by intro e; simp [e] at hd
  have len := List.length_pos_iff.mpr non
  rw [List.head?_eq_getElem?,List.getElem?_eq_getElem len,Option.some.injEq] at hd
  rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega),Option.some.injEq] at tl
  let n := W.length-1
  let v := fun i : Nat => if h : i < W.length then W[i] else x
  have at' (i : Nat) (hi : i < W.length) : v i = W[i] := dif_pos hi
  have first : v 0 = x := (at' 0 len).trans hd
  have last : v n = y := (at' n (by unfold n; omega)).trans tl
  have pos : 0 < n := Nat.pos_of_ne_zero (fun e => ne
    (first.symm.trans ((congrArg v e.symm).trans last)))
  have inj : ∀ i j, i ≤ n → j ≤ n → v i = v j → i = j := by
    intro i j hi hj e
    rw [at' i (by unfold n at hi; omega),at' j (by unfold n at hj; omega)] at e
    exact (List.getElem_inj nd).mp e
  by_contra bad
  apply no
  refine ⟨n,v,pos,by rw [first,mx],by rw [last,my],?_,?_,inj,?_⟩
  · rw [first,last]
    unfold n
    by_cases h : L x = L y <;> simp [h] at bad ⊢ <;> omega
  · intro i lo hi
    refine ⟨Bool.eq_false_iff.mpr ?_,rfl⟩
    intro m
    have mem : v i ∈ W := by rw [at' i (by unfold n at hi; omega)]; exact List.getElem_mem _
    rcases only _ mem m with l|r
    · have := inj i 0 hi.le (by omega) (l.trans first.symm)
      omega
    · have := inj i n hi.le le_rfl (r.trans last.symm)
      omega
  · intro i hi
    have k : i+1 < W.length := by unfold n at hi; omega
    rw [at' _ (by omega),at' _ k]
    exact (List.isChain_iff_getElem.mp chain i k).2


private theorem properEar {f : Vertex 33 → Nat} {W : List (Vertex 33)}
    (no : ¬ ∃ n v, Ear.Wrong c g B (whole 33) L n v)
    (yt : (verts B).toFinset ⊆ T)
    (good : Good (cutGraph (c.colourGraph g) f) T (verts B).toFinset)
    (col : ∀ i ∈ (verts B).toFinset, f i % 2 = if L i then 1 else 0)
    (xt : x ∈ T) (yt' : y ∈ T) (ne : x ≠ y)
    (ear : OddLinkage.Ear (c.colourGraph g) T S x y W) :
    (f x+W.length+1)%2 = f y%2 := by
  let G := c.colourGraph g
  obtain ⟨a,b,ea,eb,ds⟩ := good x xt y yt' ne
  have ha : a ≠ [] := by intro e; have := ea.head; simp [e] at this
  have hb : b ≠ [] := by intro e; have := eb.head; simp [e] at this
  let u := a.getLast ha
  let v := b.getLast hb
  have al : a.getLast? = some u := List.getLast?_eq_getLast_of_ne_nil ha
  have bl : b.getLast? = some v := List.getLast?_eq_getLast_of_ne_nil hb
  have mu := ea.stop _ al
  have mv := eb.stop _ bl
  have uv : u ≠ v := fun e => List.disjoint_left.mp ds (List.mem_of_mem_getLast? al)
    (e.symm ▸ List.mem_of_mem_getLast? bl)
  have chain : (a.reverse ++ (W ++ b)).IsChain G.Adj := by
    have ac : a.reverse.IsChain G.Adj :=
      List.isChain_reverse.mpr (ea.chain.imp fun _ _ e => e.1.symm)
    have bc : b.IsChain G.Adj := eb.chain.imp fun _ _ e => e.1
    have h : ([x] ++ (W ++ [y])).IsChain G.Adj := ear.chain
    obtain ⟨_,d,e⟩ := List.isChain_append.mp h
    obtain ⟨r,_,s⟩ := List.isChain_append.mp d
    apply ac.append (r.append bc (by rw [eb.head];exact s))
    rw [List.getLast?_reverse,ea.head,List.head?_append,eb.head]
    simpa only [List.getLast?_singleton,List.head?_append,List.head?_cons] using e
  have aw : a.reverse.Disjoint W := List.disjoint_left.mpr fun z hz hl =>
    (mem_sdiff.mp (ear.outside z hl)).2 (ea.inside _ (List.mem_reverse.mp hz))
  have wb : W.Disjoint b := List.disjoint_left.mpr fun z hl hz =>
    (mem_sdiff.mp (ear.outside z hl)).2 (eb.inside _ hz)
  have ab : a.reverse.Disjoint b := List.disjoint_left.mpr fun _ hm =>
    List.disjoint_left.mp ds (List.mem_reverse.mp hm)
  have nd := (List.nodup_reverse.mpr ea.nd).append (ear.nd.append eb.nd wb)
    (List.disjoint_append_right.mpr ⟨aw,ab⟩)
  have only : ∀ z ∈ a.reverse ++ (W ++ b), B z = true → z = u ∨ z = v := by
    intro z m h
    have core : z ∈ (verts B).toFinset := List.mem_toFinset.mpr (mem_verts.mpr h)
    simp only [List.mem_append,List.mem_reverse] at m
    rcases m with p|p|p
    · exact .inl (Option.some.inj ((ea.interior _ p core).symm.trans al))
    · exact False.elim ((mem_sdiff.mp (ear.outside _ p)).2 (yt core))
    · exact .inr (Option.some.inj ((eb.interior _ p core).symm.trans bl))
  have first : (a.reverse ++ (W ++ b)).head? = some u := by
    rw [List.head?_append,List.head?_reverse,al];rfl
  have last : (a.reverse ++ (W ++ b)).getLast? = some v := by
    rw [List.getLast?_append,List.getLast?_append,bl];rfl
  have k := parity no first last (mem_verts.mp (List.mem_toFinset.mp mu))
    (mem_verts.mp (List.mem_toFinset.mp mv)) uv nd chain only
  rw [List.length_append,List.length_append,List.length_reverse] at k
  have ca := chainMod G ea.head al ea.chain
  have cb := chainMod G eb.head bl eb.chain
  have ci := col _ mu
  have cj := col _ mv
  have sa := List.length_pos_iff.mpr ha
  have sb := List.length_pos_iff.mpr hb
  revert k ci cj
  cases L u <;> cases L v <;> simp <;> omega


/-- Every anchored superset of a core with no wrong ear has a
bipartition extending the original one. -/
theorem bip (no : ¬ ∃ n v, Ear.Wrong c g B (whole 33) L n v)
    (size : 2 ≤ size B) (sub : (verts B).toFinset ⊆ S)
    (h : Anchored c g (verts B).toFinset S) : Bip c g (restrict S) := by
  classical
  let G := c.colourGraph g
  let Y := (verts B).toFinset
  let P := fun T => Y ⊆ T ∧ ∃ f : Vertex 33 → Nat,
    Good (cutGraph G f) T Y ∧ ∀ i ∈ Y, f i%2 = if L i then 1 else 0
  have py : P Y := by
    refine ⟨Subset.refl _,fun i => if L i then 1 else 0,fun u hu v hv uv =>
      ⟨[u],[v],root _ hu,root _ hv,by simp [uv.symm]⟩,?_⟩
    intro i _
    cases h : L i <;> simp [h]
  obtain ⟨T,hT,best⟩ := exists_max_image (S.powerset.filter P) card
    ⟨Y,mem_filter.mpr ⟨mem_powerset.mpr sub,py⟩⟩
  obtain ⟨ts,yt,f,good,col⟩ := mem_filter.mp hT
  have t := mem_powerset.mp ts
  by_cases e : T = S
  · subst T
    refine ⟨fun i => decide (f i%2 = 1),?_⟩
    intro x y ne mx my ed bad
    have adj : G.Adj x y := ⟨ne,ed⟩
    have ear : OddLinkage.Ear G S S x y [] := ⟨by simp,by simp [adj],by simp⟩
    have eq := properEar no yt good col (of_decide_eq_true mx) (of_decide_eq_true my) ne ear
    simp only [List.length_nil] at eq
    have same : f x%2 = 1 ↔ f y%2 = 1 := by simpa using congrArg (· = true) bad
    omega
  have big : 2 ≤ Y.card := by
    unfold Y
    rw [List.toFinset_card_of_nodup (distinctVerts _),verts_length]
    exact size
  obtain ⟨u,ut,v,vt,uv,W,np,k⟩ := OddLinkage.cross _ (tied h) t
    (big.trans (card_le_card yt)) e
  have out (r) (hr : r ∈ T) : r ∉ W :=
    fun m => (mem_sdiff.mp (k.outside _ m)).2 hr
  have chain : (u::(W ++ [v])).IsChain G.Adj :=
    original np (fun _ m z => out _ (yt z) m) k.chain
  have ear : OddLinkage.Ear G T S u v W := ⟨k.nd,chain,k.outside⟩
  have par := properEar no yt good col ut vt uv ear
  obtain ⟨f',eq,ch⟩ := paint G k.nd (out _ ut) (out _ vt) chain par
  have same : ∀ r ∈ T, f' r = f r := fun _ hr => eq _ (out _ hr)
  let U := T ∪ W.toFinset
  have us : U ⊆ S := union_subset t (fun _ h' =>
    (mem_sdiff.mp (k.outside _ (List.mem_toFinset.mp h'))).1)
  have tu : T ⊆ U := subset_union_left
  have ear' : OddLinkage.Ear (cutGraph G f') T U u v W := ⟨k.nd,ch,fun z hz =>
    mem_sdiff.mpr ⟨mem_union_right _ (List.mem_toFinset.mpr hz),
      (mem_sdiff.mp (k.outside _ hz)).2⟩⟩
  have gu := OddLinkage.extend _ (goodCopy G good same) tu yt ut vt uv ear' (fun _ hm =>
    (mem_union.mp hm).imp_right List.mem_toFinset.mp)
  have gc : ∀ i ∈ Y, f' i%2 = if L i then 1 else 0 := fun i m => by rw [same _ (yt m),col _ m]
  have equal := eq_of_subset_of_card_le tu (best U (mem_filter.mpr
    ⟨mem_powerset.mpr us,yt.trans tu,f',gu,gc⟩))
  obtain ⟨a,b,he⟩ := List.exists_cons_of_ne_nil np
  have aw : a ∈ W := by rw [he];simp
  have au : a ∈ U := mem_union_right _ (List.mem_toFinset.mpr aw)
  exact False.elim (out a (equal.symm ▸ au) aw)

/-- End-to-end exclusion of every nonempty bipartite optimum of
order at most 26 in Supplement H. -/
theorem mediumImpossible (s : Setup c g B L R) (avoid : ¬HasMonoCycle c 9)
    (lo : 17 ≤ size B) (hi : size B ≤ 26) : False := by
  obtain ⟨cap,no⟩ := Detour.medium s avoid lo hi
  exact contradiction s avoid lo cap (fun _ => bip no (by omega))

theorem residual (s : Setup c g B L R) (avoid : ¬HasMonoCycle c 9) :
    size B = 0 ∨ 27 ≤ size B := by
  rcases s.range with e|⟨l,_⟩
  · exact .inl e
  exact .inr (Nat.lt_of_not_ge (fun h => mediumImpossible s avoid l h))

#print axioms Erdos556.Nine.Blocks.bip
#print axioms Erdos556.Nine.Blocks.mediumImpossible
#print axioms Erdos556.Nine.Blocks.residual

end Erdos556.Nine.Blocks
