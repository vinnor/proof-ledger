import Erdos556.OddSmall

/-! Short-seed cutoffs.
This extension adapts the earlier short-seed cutoff calculation and
retains its original range. The relaxed minimum-parameter
premises below now permit z=9, including an additional finite chord count.
The public seed12 theorem is preserved. The new gap9 theorem supports
the k=10,11 recurrence with both ordinary and raised strict prices.

The parameter z is two less than
the minimum admissible seed length. Besides spacing every two chords
of equal span, we exploit the stronger cap two at spans 2 and 4. -/
namespace Erdos556.OddTeenSeed
open Finset SimpleGraph Six Levels EvenCore OddGeneral OddLong OddBlock OddLinkage
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S C H Y T : Finset V} {k n l t z : ℕ}

private def Long (z : ℕ) (S : Finset V) := ∃ l : ℕ, z+2 ≤ l ∧ l%2=1 ∧ Occurs G S l

section Arcs
omit [DecidableEq V] [DecidableRel G.Adj]
variable [NeZero n] {v : Fin n → V} {P : List V} {x y : V} {i j : Fin n}

private theorem forwardShort {h : Nat}
    (wide : 4 ≤ n) (vi : Function.Injective v) (vs : ∀ i, v i ∈ S)
    (vadj : ∀ i, G.Adj (v i) (v (next i)))
    (big : 2 ≤ h) (small : h < n) (arrive : i + Fin.ofNat n h = j)
    (head : P.head? = some (v j)) (last : P.getLast? = some (v i))
    (nd : P.Nodup) (chain : P.IsChain G.Adj) (inside : ∀ z ∈ P, z ∈ S)
    (only : ∀ t, v t ∈ P → t = i ∨ t = j) :
    Occurs G S (P.length+h-1) := by
  have nz : P ≠ [] := by intro e; simp [e] at head
  have pos : 0 < P.length := List.length_pos_of_ne_nil nz
  let w := fun r : Nat => if e : r < P.length then P[r] else v (i + Fin.ofNat n (r+1-P.length))
  have atP (r) (hr : r < P.length) : w r = P[r] := dif_pos hr
  have wh : w 0 = v j := by
    obtain ⟨a,rfl⟩ := List.head?_eq_some_iff.mp head
    rfl
  have arc (r) (hr : P.length ≤ r+1) : w r = v (i + Fin.ofNat n (r+1-P.length)) := by
    by_cases e : r < P.length
    · rw [atP _ e,show r+1-P.length=0 by omega,Fin.ofNat_zero,add_zero]
      rw [List.getLast?_eq_getLast_of_ne_nil nz,List.getLast_eq_getElem] at last
      simpa [show r = P.length-1 by omega] using Option.some.inj last
    exact dif_neg e
  have distinct {a b} (ha : a < n) (hb : b < n)
      (e : i + Fin.ofNat n a = i + Fin.ofNat n b) : a = b := by
    have f := congrArg Fin.val (add_left_cancel e)
    simpa [Fin.val_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using f
  have away (r s : Nat) (hr : r < P.length) (hs : P.length ≤ s)
      (end' : s < P.length+h-1) (eq : w r = w s) : False := by
    rw [atP _ hr,arc _ (by omega)] at eq
    rcases only (i + Fin.ofNat n (s+1-P.length)) (eq ▸ List.getElem_mem hr) with e|e
    · have f := distinct (a:=s+1-P.length) (b:=0) (by omega) (by omega) (by simpa using e)
      omega
    · have f := distinct (by omega) small (e.trans arrive.symm);omega
  have step (r) (hr : P.length ≤ r+1) :
      G.Adj (w r) (v (i+Fin.ofNat n (r+2-P.length))) := by
    have f := vadj (i + Fin.ofNat n (r+1-P.length))
    rw [next_eq_add_one (by omega),add_assoc,← EvenCore.ofSucc (by omega),
      show r+1-P.length+1=r+2-P.length by omega] at f
    rwa [arc _ hr]
  refine occurs_nat G (w:=w) ?_ ?_ ?_ ?_
  · intro r _
    by_cases hr : r < P.length
    · rw [atP _ hr];exact inside _ (List.getElem_mem _)
    rw [arc _ (by omega)];exact vs _
  · intro r s hr hs e
    by_cases a : r < P.length
    · by_cases b : s < P.length
      · rw [atP _ a,atP _ b] at e
        exact nd.getElem_inj_iff.mp e
      exact False.elim (away r s a (by omega) hs e)
    by_cases b : s < P.length
    · exact False.elim (away s r b (by omega) hr e.symm)
    rw [arc r (by omega),arc s (by omega)] at e
    have := distinct (by omega) (by omega) (vi e)
    omega
  · intro r _
    by_cases e : r+1 < P.length
    · rw [atP _ (by omega),atP _ e]
      exact chain.getElem _ e
    rw [arc (r+1) (by omega)]
    exact step r (by omega)
  · have f := step (P.length+h-1-1) (by omega)
    rw [show P.length+h-1-1+2-P.length=h by omega,arrive] at f
    rwa [wh]

private theorem parityShort (hz : 9 ≤ z) (wide : 2*z+2 ≤ n) (even : n%2=0)
    (vi : Function.Injective v) (vs : ∀ i, v i ∈ S)
    (vadj : ∀ i, G.Adj (v i) (v (next i))) (miss : ¬ Long G z S)
    (head : P.head? = some (v j)) (last : P.getLast? = some (v i))
    (nd : P.Nodup) (chain : P.IsChain G.Adj) (inside : ∀ z ∈ P, z ∈ S)
    (only : ∀ t, v t ∈ P → t = i ∨ t = j) (ne : i ≠ j) :
    (j.val+P.length)%2 = (i.val+1)%2 := by
  have pos : 2 ≤ P.length := by
    obtain ⟨a,rfl⟩ := List.head?_eq_some_iff.mp head
    cases a with
    | nil => exact False.elim (ne (vi (Option.some.inj last).symm))
    | cons => simp
  have ineq : i.val ≠ j.val := fun e => ne (Fin.ext e)
  let h := if i.val < j.val then j.val-i.val else j.val+n-i.val
  have ar : 0 < h ∧ h < n ∧ (i.val+h=j.val ∨ i.val+h=j.val+n) := by unfold h;split <;> omega
  by_contra wrong
  by_cases he : z+1 ≤ h
  · exact miss ⟨_,by omega,by omega,forwardShort G (by omega) vi vs vadj (by omega : 2 ≤ h) ar.2.1
      (move ar.2.1 ar.2.2) head last nd chain inside only⟩
  have rev := forwardShort G (by omega) vi vs vadj (by omega : 2 ≤ n-h) (by omega)
    (move (i:=j) (j:=i) (by omega : n-h < n) (by omega))
    (by rw [List.head?_reverse,last] : P.reverse.head? = some (v i))
    (by rw [List.getLast?_reverse,head]) (List.nodup_reverse.mpr nd)
    (List.isChain_reverse.mpr (chain.imp fun _ _ e => e.symm))
    (fun _ hm => inside _ (List.mem_reverse.mp hm))
    (fun t ht => (only t (List.mem_reverse.mp ht)).symm)
  rw [List.length_reverse] at rev
  exact miss ⟨_,by omega,by omega,rev⟩
end Arcs


section Colouring
omit [DecidableRel G.Adj]
variable {f g : V → Nat} {x y : V} {L : List V}

private theorem earShort [NeZero n] {v : Fin n → V}
    (hz : 9 ≤ z) (wide : 2*z+2 ≤ n) (even : n%2=0)
    (vi : Function.Injective v) (vs : ∀ i, v i ∈ S)
    (vadj : ∀ i, G.Adj (v i) (v (next i))) (miss : ¬ Long G z S)
    (ts : T ⊆ S) (yt : univ.image v ⊆ T)
    (good : Good (cutGraph G f) T (univ.image v)) (col : ∀ i, f (v i)%2=i.val%2)
    (xt : x ∈ T) (yt' : y ∈ T) (ne : x ≠ y) (ear : Ear G T S x y L) :
    (f x+L.length+1)%2=f y%2 := by
  obtain ⟨a,b,ea,eb,ds⟩ := good x xt y yt' ne
  have ha : a ≠ [] := by intro e;have := ea.head;simp [e] at this
  have hb : b ≠ [] := by intro e;have := eb.head;simp [e] at this
  obtain ⟨j,_,ja⟩ := mem_image.mp (ea.stop _ (List.getLast?_eq_getLast_of_ne_nil ha))
  obtain ⟨i,_,ib⟩ := mem_image.mp (eb.stop _ (List.getLast?_eq_getLast_of_ne_nil hb))
  have al : a.getLast? = some (v j) := by rw [ja,List.getLast?_eq_getLast_of_ne_nil ha]
  have bl : b.getLast? = some (v i) := by rw [ib,List.getLast?_eq_getLast_of_ne_nil hb]
  have ij : i ≠ j := by
    intro e
    exact List.disjoint_left.mp ds (List.mem_of_mem_getLast? al)
      (List.mem_of_mem_getLast? (e ▸ bl))
  have chain : (a.reverse ++ (L ++ b)).IsChain G.Adj := by
    have ac : a.reverse.IsChain G.Adj :=
      List.isChain_reverse.mpr (ea.chain.imp fun _ _ e => e.1.symm)
    have bc : b.IsChain G.Adj := eb.chain.imp fun _ _ e => e.1
    have c : ([x] ++ (L ++ [y])).IsChain G.Adj := ear.chain
    obtain ⟨_,d,e⟩ := List.isChain_append.mp c
    obtain ⟨r,_,s⟩ := List.isChain_append.mp d
    apply ac.append (r.append bc (by rw [eb.head];exact s))
    rw [List.getLast?_reverse,ea.head,List.head?_append,eb.head]
    simpa only [List.getLast?_singleton,List.head?_append,List.head?_cons] using e
  have away : a.reverse.Disjoint L := List.disjoint_left.mpr fun z hz hl =>
    (mem_sdiff.mp (ear.outside z hl)).2 (ea.inside _ (List.mem_reverse.mp hz))
  have away' : L.Disjoint b := List.disjoint_left.mpr fun z hl hz =>
    (mem_sdiff.mp (ear.outside z hl)).2 (eb.inside _ hz)
  have dis : a.reverse.Disjoint b := List.disjoint_left.mpr fun _ hm =>
    List.disjoint_left.mp ds (List.mem_reverse.mp hm)
  have nd := (List.nodup_reverse.mpr ea.nd).append (ear.nd.append eb.nd away')
    (List.disjoint_append_right.mpr ⟨away,dis⟩)
  have inside : ∀ z ∈ a.reverse ++ (L ++ b), z ∈ S := by
    intro z hz
    simp only [List.mem_append,List.mem_reverse] at hz
    rcases hz with h|h|h
    · exact ts (ea.inside _ h)
    · exact (mem_sdiff.mp (ear.outside _ h)).1
    · exact ts (eb.inside _ h)
  have only : ∀ t, v t ∈ a.reverse ++ (L ++ b) → t=i ∨ t=j := by
    intro t ht
    have m : v t ∈ univ.image v := mem_image_of_mem _ (mem_univ t)
    simp only [List.mem_append,List.mem_reverse] at ht
    rcases ht with h|h|h
    · exact Or.inr (vi (Option.some.inj ((ea.interior _ h m).symm.trans al)))
    · exact False.elim ((mem_sdiff.mp (ear.outside _ h)).2 (yt m))
    · exact Or.inl (vi (Option.some.inj ((eb.interior _ h m).symm.trans bl)))
  have par := parityShort G hz wide even vi vs vadj miss
    (by rw [List.head?_append,List.head?_reverse,al];rfl :
      (a.reverse ++ (L ++ b)).head?=some (v j))
    (by rw [List.getLast?_append,List.getLast?_append,bl];rfl)
    nd chain inside only ij
  rw [List.length_append,List.length_append,List.length_reverse] at par
  have ca := chainMod G ea.head al ea.chain
  have cb := chainMod G eb.head bl eb.chain
  have ci := col i
  have cj := col j
  omega

private theorem forceShort [NeZero n] (hz : 9 ≤ z) (wide : 2*z+2 ≤ n) (even : n%2=0)
    (ring : Occurs G S n) (odd : OddIn G S) (nc : NoCut G S) : Long G z S := by
  classical
  by_contra miss
  obtain ⟨v,vi,vs,vadj⟩ := ring
  let Y := univ.image v
  have size : 2 ≤ #Y := by
    unfold Y;rw [card_image_of_injective _ vi,card_univ,Fintype.card_fin];omega
  have sub : Y ⊆ S := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact vs _
  let P := fun T => Y ⊆ T ∧ ∃ f : V → Nat,
    Good (cutGraph G f) T Y ∧ ∀ i, f (v i)%2=i.val%2
  let c := fun x => if e : ∃ i, v i=x then e.choose.val else 0
  have py : P Y := by
    refine ⟨Subset.refl _,c,fun u hu w hw uw =>
      ⟨[u],[w],root _ hu,root _ hw,by simp [uw.symm]⟩,?_⟩
    intro i
    have e : ∃ j, v j=v i := ⟨i,rfl⟩
    simp only [c,dif_pos e,vi e.choose_spec]
  obtain ⟨T,hT,best⟩ := exists_max_image (S.powerset.filter P) card
    ⟨Y,mem_filter.mpr ⟨mem_powerset.mpr sub,py⟩⟩
  obtain ⟨ts,yt,f,good,col⟩ := mem_filter.mp hT
  have t := mem_powerset.mp ts
  by_cases e : T = S
  · subst T
    apply notCut G (f:=f) odd
    intro x hx y hy xy
    have ear : Ear G S S x y [] := ⟨by simp,by simp [xy],by simp⟩
    have par := earShort G hz wide even vi vs vadj miss (Subset.refl _) yt good col hx hy xy.ne ear
    simp only [List.length_nil] at par;omega
  obtain ⟨u,ut,w,wt,uw,L,np,h⟩ := cross G nc t (size.trans (card_le_card yt)) e
  have par := earShort G hz wide even vi vs vadj miss t yt good col ut wt uw h
  have out (r) (hr : r ∈ T) : r ∉ L :=
    fun m => (mem_sdiff.mp (h.outside _ m)).2 hr
  obtain ⟨g,eq,chain⟩ := paint G h.nd (out _ ut) (out _ wt) h.chain par
  have same : ∀ r ∈ T, g r = f r := fun _ hr => eq _ (out _ hr)
  let U := T ∪ L.toFinset
  have us : U ⊆ S := union_subset t (fun _ h' =>
    (mem_sdiff.mp (h.outside _ (List.mem_toFinset.mp h'))).1)
  have tu : T ⊆ U := subset_union_left
  have ear : Ear (cutGraph G g) T U u w L := ⟨h.nd,chain,fun z hz =>
    mem_sdiff.mpr ⟨mem_union_right _ (List.mem_toFinset.mpr hz),
      (mem_sdiff.mp (h.outside _ hz)).2⟩⟩
  have gu := extend _ (goodCopy G good same) tu yt ut wt uw ear (fun _ hm =>
    (mem_union.mp hm).imp_right List.mem_toFinset.mp)
  have gc : ∀ i, g (v i)%2=i.val%2 := fun i => by
    rw [same _ (yt (mem_image_of_mem _ (mem_univ i))),col]
  have equal := eq_of_subset_of_card_le tu (best U (mem_filter.mpr
    ⟨mem_powerset.mpr us,yt.trans tu,g,gu,gc⟩))
  obtain ⟨a,b,he⟩ := List.exists_cons_of_ne_nil np
  have al : a ∈ L := by rw [he];simp
  have au : a ∈ U := mem_union_right _ (List.mem_toFinset.mpr al)
  exact out a (equal.symm ▸ au) al
end Colouring

private theorem terminalShort (hz : 9 ≤ z) (size : 2 ≤ #S) (low : #(S.filter fun x => d G S x ≤ z) ≤ 1) :
    ∃ n : Nat, ∃ p : Nat → V, 0 < n ∧
      (∀ i, i < n → p i ∈ S) ∧
      (∀ i j, i < n → j < n → p i = p j → i = j) ∧
      (∀ i, i+1 < n → G.Adj (p i) (p (i+1))) ∧
      z+1 ≤ #((range n).filter fun i => G.Adj (p 0) (p i)) := by
  classical
  let ok := fun L : List V => L.Nodup ∧ L.IsChain G.Adj ∧ ∀ x ∈ L, x ∈ S
  have bound (L : List V) (h : ok L) : L.length ≤ #S := by
    rw [← List.toFinset_card_of_nodup h.1]
    exact card_le_card fun x hx => h.2.2 _ (List.mem_toFinset.mp hx)
  obtain ⟨x,xs,xh⟩ := exists_mem_notMem_of_card_lt_card (show
    #(S.filter fun x => d G S x ≤ z) < #S by omega)
  have dx : z < d G S x := lt_of_not_ge fun e => xh (mem_filter.mpr ⟨xs,e⟩)
  obtain ⟨y,h⟩ := card_pos.mp (show 0 < #(N G S x) by change 0 < d G S x;omega)
  obtain ⟨ys,xy⟩ := mem_filter.mp h
  have small : ok [x,y] := ⟨by simp [xy.ne],by simp [xy],by simp [xs,ys]⟩
  let P := fun j : Nat => ∃ L, ok L ∧ L.length = j
  obtain ⟨m,hm,hmx⟩ := exists_max_image ((range (#S+1)).filter P) id
    ⟨2,mem_filter.mpr ⟨mem_range.mpr (by omega),[x,y],small,rfl⟩⟩
  have best (L : List V) (h : ok L) : L.length ≤ m :=
    hmx _ (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (bound L h)),L,h,rfl⟩)
  have m2 : 2 ≤ m := best _ small
  obtain ⟨L,ol,len⟩ := (mem_filter.mp hm).2
  have nz : L ≠ [] := by intro e;rw [e] at len;simp at len;omega
  obtain ⟨a,r,good,eq,deg⟩ : ∃ a r, ok (a::r) ∧ (a::r).length=m ∧ z+1 ≤ d G S a := by
    by_cases hd : z+1 ≤ d G S (L.head nz)
    · exact ⟨_,L.tail,by rwa [List.cons_head_tail],by rwa [List.cons_head_tail],hd⟩
    have endhigh : z+1 ≤ d G S (L.getLast nz) := by
      by_contra he
      have e := card_le_one.mp low _ (mem_filter.mpr ⟨ol.2.2 _ (List.head_mem nz),
        (by omega : d G S (L.head nz) ≤ z)⟩) _ (mem_filter.mpr
          ⟨ol.2.2 _ (List.getLast_mem nz),by omega⟩)
      rw [List.head_eq_getElem,List.getLast_eq_getElem] at e
      have := ol.1.getElem_inj_iff.mp e
      omega
    have or : ok L.reverse :=
      ⟨List.nodup_reverse.mpr ol.1,List.isChain_reverse.mpr (ol.2.1.imp fun _ _ e => e.symm),
        fun _ h => ol.2.2 _ (List.mem_reverse.mp h)⟩
    obtain ⟨t,et⟩ := List.head?_eq_some_iff.mp (show L.reverse.head? = some (L.getLast nz) by
      rw [List.head?_reverse,List.getLast?_eq_getLast_of_ne_nil nz])
    exact ⟨_,t,et ▸ or,by rw [← et,List.length_reverse,len],endhigh⟩
  let p := fun i : Nat => (a::r)[i]?.getD a
  have atI (i : Nat) (hi : i < m) : p i = (a::r)[i]'(by omega) := by
    simp [p,List.getElem?_eq_getElem (show i < (a::r).length by omega)]
  have z : p 0 = a := rfl
  refine ⟨m,p,by omega,?_,?_,?_,?_⟩
  · intro i hi; rw [atI i hi]; exact good.2.2 _ (List.getElem_mem _)
  · intro i j hi hj e; rw [atI i hi,atI j hj] at e; exact good.1.getElem_inj_iff.mp e
  · intro i hi; rw [atI i (by omega),atI _ hi]; exact good.2.1.getElem _ (by omega)
  · have sub : N G S a ⊆ ((range m).filter fun i => G.Adj (p 0) (p i)).image p := by
      intro b hb
      obtain ⟨bs,ab⟩ := mem_filter.mp hb
      have bm : b ∈ a :: r := by
        by_contra no
        have hh := best (b::a::r) ⟨List.nodup_cons.mpr ⟨no,good.1⟩,
          List.IsChain.cons_cons ab.symm good.2.1,by
            intro t ht
            rcases List.mem_cons.mp ht with rfl|ht
            · exact bs
            · exact good.2.2 _ ht⟩
        rw [List.length_cons,eq] at hh;omega
      obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp bm
      have im : i < m := by omega
      have ep : p i = b := (atI i im).trans e
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr im,by rwa [ep,z]⟩,ep⟩
    exact deg.trans ((card_le_card sub).trans card_image_le)


private theorem longShort (hz : 9 ≤ z) (zo : z%2=1) (hk : z ≤ k) (low : #(S.filter fun x => d G S x ≤ k) ≤ 1)
    (odd : OddIn G S) (nc : NoCut G S) : Long G z S := by
  have size := odd_size G odd
  have b : #(S.filter fun x => d G S x ≤ z) ≤ 1 :=
    le_trans (card_le_card fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,
      (mem_filter.mp hx).2.trans hk⟩) low
  by_contra miss
  obtain ⟨n,p,_,mem,inj,step,many⟩ := terminalShort G hz (by omega) b
  let I := (range n).filter fun i => G.Adj (p 0) (p i)
  have d1 : 1 < n := by
    have e : #I ≤ n := (card_filter_le ..).trans (card_range n).le
    change z+1 ≤ #I at many
    omega
  have pos (i) (hi : i ∈ I) : 0 < i := by
    by_contra! h
    have adj := (mem_filter.mp hi).2
    exact adj.ne (congrArg p (by omega : 0=i))
  have bound (i) (hi : i ∈ I) : (i%2=0 → i ≤ z-1) ∧ (i%2=1 → i ≤ 2*z-1) := by
    by_cases h : i ≤ 1
    · omega
    obtain ⟨r,a⟩ := mem_filter.mp hi
    have cyc := chord G mem inj step le_rfl (by omega : 1 < i) (mem_range.mp r) (step 0 d1) a
    constructor
    · intro e
      by_contra hh
      exact miss ⟨_,by omega,by omega,cyc⟩
    intro e
    by_contra hh
    have : NeZero (i-1+2) := ⟨by omega⟩
    exact miss (forceShort G hz (by omega) (by omega) cyc odd nc)
  let f := fun i : ℕ => if i%2 = 0 then i+z else i
  have sep (i j : ℕ) (hi : i ∈ I) (hj : j ∈ I) (diff : i+z=j) : False := by
    have cyc := chord G mem inj step (pos i hi) (by omega : i < j)
      (mem_range.mp (mem_filter.mp hj).1) (mem_filter.mp hi).2 (mem_filter.mp hj).2
    exact miss ⟨_,by omega,by omega,cyc⟩
  have distinct : Set.InjOn f I := by
    intro i hi j hj eq
    unfold f at eq
    split_ifs at eq
    · omega
    · exact False.elim (sep i j hi hj eq)
    · exact False.elim (sep j i hj hi eq.symm)
    · exact eq
  let g := fun i => f i / 2
  have info (i : ℕ) (hi : i ∈ I) : f i % 2 = 1 ∧ f i < 2*z := by
    have := bound i hi
    unfold f
    split <;> omega
  have injg : Set.InjOn g I := by
    intro i hi j hj eq
    unfold g at eq
    have := info i hi
    have := info j hj
    apply distinct hi hj
    omega
  have sub : I.image g ⊆ range z := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    apply mem_range.mpr
    have := info i hi
    unfold g
    omega
  have val := card_le_card sub
  rw [card_range,card_image_of_injOn injg] at val
  exact (show z+1 ≤ #I from many).not_gt (by omega)

private theorem pick {P : Finset ℕ} {a : ℕ} (le : a+1 ≤ #P) :
    ∃ i ∈ P, ∃ Q ⊆ P, a ≤ #Q ∧ ∀ j ∈ Q, i < j := by
  have ne := card_pos.mp (show 0 < #P by omega)
  let i := P.min' ne
  have hi : i ∈ P := min'_mem P ne
  refine ⟨i,hi,P.erase i,erase_subset ..,by rw [card_erase_of_mem hi];omega,?_⟩
  intro j hj
  obtain ⟨x,y⟩ := mem_erase.mp hj
  exact lt_of_le_of_ne (min'_le P j y) (Ne.symm x)


private theorem five {P : Finset ℕ} (hz : 9 ≤ z) (zu : z ≤ 13) (hl : 2*z+5 ≤ l)
    (odd : l%2=1) (zo : z%2=1) (sub : P ⊆ range l)
    (gap : ∀ i ∈ P, ∀ j ∈ P, i < j →
      (2 ≤ j-i → l-z < 2*(j-i)) ∧ (2 ≤ l-(j-i) → l-z < 2*(l-(j-i)))) :
    #P ≤ 4 := by
  by_contra! big
  obtain ⟨a,ha,A,ap,na,ua⟩ := pick (a:=4) big
  obtain ⟨b,hb,B,ba,nb,ub⟩ := pick (a:=3) na
  obtain ⟨c,hc,C,cb,nc,uc⟩ := pick (a:=2) nb
  obtain ⟨d,hd,D,dc,nd,ud⟩ := pick (a:=1) nc
  obtain ⟨e,he⟩ := card_pos.mp nd
  have ab := ua _ hb
  have bc := ub _ hc
  have cd := uc _ hd
  have de := ud _ he
  have bp := ap hb
  have cp := ap (ba hc)
  have dp := ap (ba (cb hd))
  have ep := ap (ba (cb (dc he)))
  have el := mem_range.mp (sub ep)
  have s1 := (gap _ ha _ cp (by omega)).1 (by omega)
  have s2 := (gap _ bp _ dp (by omega)).1 (by omega)
  have s3 := (gap _ cp _ ep (by omega)).1 (by omega)
  have s4 := (gap _ ha _ dp (by omega)).2 (by omega)
  have s5 := (gap _ bp _ ep (by omega)).2 (by omega)
  have g1 := (gap _ ha _ bp ab).1
  have g2 := (gap _ bp _ cp bc).1
  have g3 := (gap _ cp _ dp cd).1
  have g4 := (gap _ dp _ ep de).1
  have g5 := (gap _ ha _ ep (by omega)).2
  omega


private theorem two {P : Finset ℕ} (hl : 5 ≤ l) (sub : P ⊆ range l)
    (gap : ∀ i ∈ P, ∀ j ∈ P, i < j →
      (2 ≤ j-i → l < 2*(j-i)) ∧ (2 ≤ l-(j-i) → l < 2*(l-(j-i)))) :
    #P ≤ 2 := by
  by_contra! big
  obtain ⟨a,ha,A,ap,na,ua⟩ := pick (a:=2) big
  obtain ⟨b,hb,B,ba,nb,ub⟩ := pick (a:=1) na
  obtain ⟨c,hc⟩ := card_pos.mp nb
  have ab := ua _ hb
  have bc := ub _ hc
  have bp := ap hb
  have cp := ap (ba hc)
  have cl := mem_range.mp (sub cp)
  have s := gap _ ha _ bp ab
  have t := gap _ bp _ cp bc
  have u := gap _ ha _ cp (by omega)
  omega

section Chord
variable [NeZero l] {f : Fin l → V}

omit [NeZero l] [DecidableEq V] [DecidableRel G.Adj] in
private theorem splice {p : ℕ → V} {d j : ℕ}
    (mem : ∀ i, p i ∈ S) (inj : ∀ i h, i < l → h < l → p i = p h → i = h)
    (edge : ∀ i, G.Adj (p i) (p (i+1))) (wrap : p l = p 0)
    (hz : 9 ≤ z) (hl : 2*z+5 ≤ l) (odd : l%2=1)
    (hd : 2 ≤ d) (du : d < z) (hj : 2 ≤ j) (ju : 2*j ≤ l-z ∨ (d ≤ 4 ∧ 2*j ≤ l))
    (x : G.Adj (p 0) (p d)) (y : G.Adj (p j) (p (j+d)))
    (minimal : ∀ q, z+2 ≤ q → q < l → q%2=1 → ¬Occurs G S q) : False := by
  let a := min j d
  let b := max j d
  let m := l-2*a+2
  let r := b-a+1
  have geom : 2 ≤ a ∧ 1 ≤ r ∧ r+1 < m ∧ m < l ∧ z+2 ≤ m ∧ m%2=1 ∧
      j+d = r+1+2*a-2 ∧ ((j ≤ d ∧ a=j ∧ b=d) ∨ (d < j ∧ a=d ∧ b=j)) := by
    unfold m r a b;omega
  let u := fun i : ℕ => if i = 0 then 0 else if i ≤ r then
    (if j ≤ d then d+1-i else i+d-1) else i+2*a-2
  have bounds (i : ℕ) (hi : i < m) :
      (i = 0 ∧ u i = 0) ∨
      (1 ≤ i ∧ i ≤ r ∧ a ≤ u i ∧ u i ≤ b ∧
        ((j ≤ d ∧ u i = d+1-i) ∨ (d < j ∧ u i = i+d-1))) ∨
      (r < i ∧ j+d ≤ u i ∧ u i = i+2*a-2 ∧ u i < l) := by
    unfold r m at *
    unfold u r
    split_ifs <;> omega
  apply minimal m (by omega) (by omega) (by omega)
  refine occurs_nat G (w:=fun i => p (u i)) (fun _ _ => mem _) ?_ ?_ ?_
  · intro i h hi hh eq
    have one := bounds i hi
    have two := bounds h hh
    have := inj _ _ (by omega) (by omega) eq
    omega
  · intro i hi
    have cur := bounds i (by omega)
    have suc := bounds (i+1) hi
    by_cases z : i = 0
    · rw [show u i=0 by omega, show u (i+1)=d by omega]
      exact x
    by_cases e : i = r
    · rw [show u i=j by unfold r at e;omega,show u (i+1)=j+d by omega]
      exact y
    rcases show u (i+1)=u i+1 ∨ u i=u (i+1)+1 by omega with h|h
    · rw [h];exact edge _
    rw [h];exact (edge _).symm
  · have endpos := bounds (m-1) (by omega)
    have t : u (m-1) = l-1 := by unfold m at endpos ⊢;omega
    rw [t,show u 0=0 by simp [u]]
    simpa [show l-1+1=l by omega,wrap] using edge (l-1)

omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem shift {a : Fin l} (hl : 5 ≤ l) (fi : Function.Injective f)
    (fe : ∀ i, G.Adj (f i) (f (next i))) :
    let p := fun i => f (a + Fin.ofNat l i)
    (∀ i h, i < l → h < l → p i = p h → i = h) ∧
    (∀ i, G.Adj (p i) (p (i+1))) ∧ p l = p 0 := by
  refine ⟨?_,?_,by simp⟩
  · intro i h hi hh eq
    have u := congrArg Fin.val (add_left_cancel (fi eq))
    change i%l=h%l at u
    simpa [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hh] using u
  · intro i
    dsimp only
    rw [ofSucc (by omega : 2 ≤ l),← add_assoc,← next_eq_add_one (by omega : 2 ≤ l)]
    exact fe _

omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem wrap (a : Fin l) {i : ℕ} (h : i ≤ l) :
    a + Fin.ofNat l i + Fin.ofNat l (l-i) = a := by
  rw [add_assoc,← ofAdd,Nat.add_sub_of_le h]
  simp

omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem sparse (hz : 9 ≤ z) (zu : z ≤ 13) (zo : z%2=1) (hl : 2*z+5 ≤ l) (lo : l%2 = 1) (r : ℕ) (strong : Prop) [Decidable strong]
    (P : Fin l → Prop) [DecidablePred P]
    (conflict : ∀ a, P a → ∀ j, 2 ≤ j → 2*j ≤ (if strong then l else l-z) → P (a + Fin.ofNat l (r*j)) → False) :
    #((range l).filter fun i => P (Fin.ofNat l (r*i))) ≤ (if strong then 2 else 4) := by
  have pack (P : Finset ℕ) (sub : P ⊆ range l)
      (gap : ∀ i ∈ P, ∀ j ∈ P, i < j →
        (2 ≤ j-i → (if strong then l else l-z) < 2*(j-i)) ∧
        (2 ≤ l-(j-i) → (if strong then l else l-z) < 2*(l-(j-i)))) :
      #P ≤ (if strong then 2 else 4) := by
    by_cases h : strong
    · simp only [if_pos h] at gap ⊢
      exact two (by omega) sub gap
    simp only [if_neg h] at gap ⊢
    exact five hz zu hl lo zo sub gap
  apply pack _ (filter_subset ..)
  intro i hi j hj lt
  obtain ⟨ri,pi⟩ := mem_filter.mp hi
  obtain ⟨rj,pj⟩ := mem_filter.mp hj
  have jl := mem_range.mp rj
  have add : Fin.ofNat l (r*i) + Fin.ofNat l (r*(j-i)) = Fin.ofNat l (r*j) := by
    rw [←ofAdd,← Nat.mul_add,Nat.add_sub_of_le lt.le]
  constructor
  · intro h
    by_contra! bad
    exact conflict _ pi _ h bad (add.symm ▸ pj)
  · intro h
    by_contra! bad
    apply conflict _ pj _ h bad
    rw [←add,add_assoc,←ofAdd,← Nat.mul_add,Nat.add_sub_of_le (by omega : j-i ≤ l)]
    have zero : Fin.ofNat l (r*l) = 0 := by
      apply Fin.ext
      simp
    rwa [zero,add_zero]

omit [DecidableEq V] in
private theorem starts (hz : 9 ≤ z) (zu : z ≤ 13) (zo : z%2=1) (hl : 2*z+5 ≤ l) (lo : l%2=1)
    (fi : Function.Injective f) (fm : ∀ i, f i ∈ S)
    (fe : ∀ i, G.Adj (f i) (f (next i)))
    (minimal : ∀ q, z+2 ≤ q → q < l → q%2=1 → ¬Occurs G S q)
    {d : ℕ} (hd : 2 ≤ d) (du : d < z) :
    #((range l).filter fun i =>
      G.Adj (f (Fin.ofNat l i)) (f (Fin.ofNat l i + Fin.ofNat l d))) ≤ (if d ≤ 4 then 2 else 4) := by
  let P := fun a : Fin l => G.Adj (f a) (f (a+Fin.ofNat l d))
  suffices #((range l).filter fun i => P (Fin.ofNat l (1*i))) ≤ (if d ≤ 4 then 2 else 4) by simpa [P] using this
  apply sparse hz zu zo hl lo 1 (d ≤ 4) P
  intro a ha j hj ju h
  obtain ⟨inj,edge,w⟩ := shift G (a:=a) (by omega) fi fe
  apply splice G (fun i => fm (a + Fin.ofNat l i)) inj edge w hz hl lo hd du hj (by split at ju <;> omega) _ _ minimal
  · simpa [P] using ha
  · simpa only [P,one_mul,ofAdd,add_assoc] using h

omit [DecidableRel G.Adj] in
private theorem externalConflict (hz : 9 ≤ z) (hl : 2*z+5 ≤ l) (lo : l%2=1)
    (fi : Function.Injective f) (fm : ∀ i, f i ∈ C) (sub : C ⊆ S)
    (fe : ∀ i, G.Adj (f i) (f (next i)))
    (minimal : ∀ q, z+2 ≤ q → q < l → q%2=1 → ¬Occurs G S q)
    {x : V} (hx : x ∈ S \ C)
    (a : Fin l) (xa : G.Adj x (f a)) (j : ℕ) (hj : 2 ≤ j) (ju : 2*j ≤ l-z)
    (xb : G.Adj x (f (a + Fin.ofNat l (2*j)))) : False := by
  let b := a + Fin.ofNat l (2*j)
  let p := fun i => f (b + Fin.ofNat l i)
  let m := l-2*j
  let v := fun i => if i = m+1 then x else p i
  obtain ⟨inj,edge,_⟩ := shift G (a:=b) (by omega) fi fe
  have ne (i : ℕ) : x ≠ p i := fun e => (mem_sdiff.mp hx).2 (e.symm ▸ fm _)
  have ge : z ≤ m ∧ m+2 < l ∧ (m+2)%2=1 := by unfold m;omega
  apply minimal (m+2) (by omega) (by omega) (by omega)
  refine occurs_nat G (w:=v) ?_ ?_ ?_ ?_
  · intro i hi
    unfold v
    split
    · exact (mem_sdiff.mp hx).1
    · exact sub (fm _)
  · intro i j hi hj eq
    unfold v at eq
    split_ifs at eq
    · omega
    · exact False.elim (ne _ eq)
    · exact False.elim (ne _ eq.symm)
    · exact inj i j (by omega) (by omega) eq
  · intro i hi
    by_cases last : i = m
    · subst i
      simpa [v,p,b,m,wrap a (by omega : 2*j ≤ l)] using
        (show G.Adj (p m) x by unfold p b m;rw [wrap a (by omega)]; exact xa.symm)
    simpa [v,p,last,show i ≠ m+1 by omega] using edge i
  · simpa [v,p,b] using xb

private theorem exterior (hz : 9 ≤ z) (zu : z ≤ 13) (zo : z%2=1) (hl : 2*z+5 ≤ l) (lo : l%2=1)
    (fi : Function.Injective f) (fm : ∀ i, f i ∈ C) (sub : C ⊆ S) (hC : #C=l)
    (fe : ∀ i, G.Adj (f i) (f (next i)))
    (minimal : ∀ q, z+2 ≤ q → q < l → q%2=1 → ¬Occurs G S q)
    {x : V} (hx : x ∈ S \ C) : d G C x ≤ 4 := by
  let g := fun i => f (Fin.ofNat l (2*i))
  have distinct : Set.InjOn g (range l) := by
    intro i hi j hj eq
    have u : 2*i ≡ 2*j [MOD l] := congrArg Fin.val (fi eq)
    have cp : l.Coprime 2 := Nat.coprime_two_right.mpr ⟨l/2,by omega⟩
    exact (Nat.ModEq.cancel_left_of_coprime cp u).eq_of_lt_of_lt (mem_range.mp hi) (mem_range.mp hj)
  have eq : C = (range l).image g := by
    symm
    apply eq_of_subset_of_card_le
    · intro y hy;obtain ⟨i,_,rfl⟩ := mem_image.mp hy;exact fm _
    rw [card_image_of_injOn distinct,card_range,hC]
  unfold d N
  rw [eq,filter_image,card_image_of_injOn (distinct.mono (filter_subset _ _))]
  apply sparse hz zu zo hl lo 2 False (fun a => G.Adj x (f a))
  simp only [if_neg (not_false)]
  exact externalConflict G hz hl lo fi fm sub fe minimal hx

private theorem internal (hz : 9 ≤ z) (zu : z ≤ 13) (zo : z%2=1) (hl : 2*z+5 ≤ l) (lo : l%2=1)
    (fi : Function.Injective f) (fm : ∀ i, f i ∈ S)
    (fe : ∀ i, G.Adj (f i) (f (next i)))
    (minimal : ∀ q, z+2 ≤ q → q < l → q%2=1 → ¬Occurs G S q) :
    edges G (univ.image f) ≤ l+(2*z-6) := by
  let C := univ.image f
  let A := fun d => (range l).filter fun i =>
    G.Adj (f (Fin.ofNat l i)) (f (Fin.ofNat l i + Fin.ofNat l d))
  let F := fun d => (A d).image fun i =>
    (f (Fin.ofNat l i),f (Fin.ofNat l i + Fin.ofNat l d))
  let D := (range (z/2)).biUnion fun i => F (2*(i+1))
  let E := F (l-1) ∪ D
  have sz : #E ≤ l+(2*z-6) := by
    have lim : #D ≤ 2*z-6 := by
      refine card_biUnion_le.trans ?_
      have bd : (∑ i ∈ range (z/2), #(F (2*(i+1)))) ≤
          ∑ i ∈ range (z/2), (if 2*(i+1) ≤ 4 then 2 else 4 : ℕ) :=
        sum_le_sum fun i hi => card_image_le.trans
          (starts G hz zu zo hl lo fi fm fe minimal (by omega) (by have := mem_range.mp hi;omega))
      apply bd.trans
      rcases show z=9 ∨ z=11 ∨ z=13 by omega with rfl|rfl|rfl <;> decide +kernel
    have b : #(F (l-1)) ≤ l := card_image_le.trans ((card_filter_le ..).trans (card_range _).le)
    exact (card_union_le ..).trans (Nat.add_le_add b lim)
  have directed (a : Fin l) (d : ℕ) (du : d < l) (even : d%2=0)
      (edge : G.Adj (f a) (f (a + Fin.ofNat l d))) :
      (f a, f (a + Fin.ofNat l d)) ∈ E := by
    have val : Fin.ofNat l a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
    have self : (f a, f (a + Fin.ofNat l d)) ∈ F d := mem_image.mpr
      ⟨a.val,mem_filter.mpr ⟨mem_range.mpr a.isLt,by rwa [val]⟩,by rw [val]⟩
    by_cases h : d = l-1
    · subst d;exact mem_union_left _ self
    have pos : d ≠ 0 := by intro e;subst d;simp at edge
    have small : d < z := by
      by_contra! bad
      obtain ⟨inj,flow,_⟩ := shift G (a:=a) (by omega) fi fe
      apply minimal (d+1) (by omega) (by omega) (by omega)
      refine occurs_nat G (w:=fun i => f (a+Fin.ofNat l i)) (fun _ _ => fm _)
        (fun i j hi hj => inj i j (by omega) (by omega)) (fun i _ => flow i) ?_
      simpa using edge.symm
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨d/2-1,mem_range.mpr (by omega),by rwa [show 2*(d/2-1+1)=d by omega]⟩)
  let P := (C ×ˢ C).filter fun q => G.Adj q.1 q.2
  have cover : P ⊆ E ∪ E.image Prod.swap := by
    rintro ⟨x,y⟩ h
    obtain ⟨xy,e⟩ := mem_filter.mp h
    obtain ⟨xx,yy⟩ := mem_product.mp xy
    obtain ⟨a,_,rfl⟩ := mem_image.mp xx
    obtain ⟨b,_,rfl⟩ := mem_image.mp yy
    change G.Adj (f a) (f b) at e
    let d := (b-a).val
    have du : d < l := (b-a).isLt
    have v : a + Fin.ofNat l d = b := by
      rw [show Fin.ofNat l d = b-a from Fin.ext (Nat.mod_eq_of_lt du)]
      exact add_sub_cancel _ _
    have pos : d ≠ 0 := by
      intro h
      rw [h] at v
      simp at v
      exact e.ne (congrArg f v)
    by_cases even : d%2=0
    · exact mem_union_left _ (by simpa only [v] using directed a d du even (by rwa [v]))
    have w : b + Fin.ofNat l (l-d) = a := by rw [←v];exact wrap a du.le
    exact mem_union_right _ (mem_image.mpr
      ⟨(f b,f a),by simpa only [w] using directed b (l-d) (by omega) (by omega) (by rw [w];exact e.symm),rfl⟩)
  have eq : #P = 2*edges G C := by
    unfold P
    rw [card_filter,sum_product,←hand]
    simp only [d,N,card_filter]
  have card := ((card_le_card cover).trans (card_union_le ..)).trans
    (Nat.add_le_add sz (card_image_le.trans sz))
  change edges G C ≤ l+(2*z-6)
  omega
end Chord

theorem seed12 (hk : 12 ≤ k) (up : k ≤ 15) (sz : #S ≤ 8*k+1) (ht : t ≤ 1) (attached : t=1 → #S ≤ 4*k+2)
    (block : blockStrict G k t S)
    (low : #(S.filter fun x => d G S x ≤ k) ≤ 1)
    (odd : OddIn G S) (nc : NoCut G S)
    (avoid : ¬ Occurs G S (2*k+1)) :
    ∃ l, (if k ≤ 13 then 13 else 15) ≤ l ∧ l+2 ≤ 2*k+1 ∧ l%2 = 1 ∧ Occurs G S l ∧ ¬ Occurs G S (l+2) := by
  classical
  let z := if k ≤ 13 then 11 else 13
  have hz : 9 ≤ z := by unfold z;split <;> omega
  have zu : z ≤ 13 := by unfold z;split <;> omega
  have zo : z%2=1 := by unfold z;split <;> omega
  have zk : z < k := by unfold z;split <;> omega
  have long := longShort G hz zo (by omega) low odd nc
  let P := fun j => z+2 ≤ j ∧ j%2 = 1 ∧ Occurs G S j
  let l := Nat.find (show ∃ j, P j from long)
  have p : P l := Nat.find_spec long
  obtain ⟨large,lo,cycle⟩ := p
  have lt : l < 2*k+1 := by
    by_contra! ge
    have ne : l ≠ 2*k+1 := by intro e; rw [e] at cycle; contradiction
    have hl : 2*z+5 ≤ l := by omega
    have minimal (j : ℕ) (hj : z+2 ≤ j) (small : j < l) (o : j%2 = 1) (cy : Occurs G S j) :
        False := (Nat.find_min long small) ⟨hj,o,cy⟩
    let _ : NeZero l := ⟨by omega⟩
    obtain ⟨f,fi,fm,fe⟩ := cycle
    let C := univ.image f
    have sub : C ⊆ S := by
      intro x hx;obtain ⟨i,_,rfl⟩ := mem_image.mp hx;exact fm _
    have hC : #C = l := by simp [C,card_image_of_injective _ fi]
    have inn (i : Fin l) : f i ∈ C := mem_image_of_mem _ (mem_univ _)
    have e : edges G C ≤ l+(2*z-6) := internal G hz zu zo hl lo fi fm fe minimal
    have a : OddGeneral.contacts G C (S \ C) ≤ (#S-l)*4 := by
      unfold OddGeneral.contacts
      calc
        _ ≤ ∑ _ ∈ S \ C, 4 := sum_le_sum fun _ hx =>
          exterior G hz zu zo hl lo fi inn sub hC fe minimal hx
        _ = _ := by rw [sum_const,card_sdiff_of_subset sub,hC,smul_eq_mul]
    have h := (demands G block sub (by omega)).1
    rw [hC] at h
    have ex := Nat.mul_le_mul_left k ht
    have diff := card_le_card sub
    have extra : t=0 ∨ t=1 ∧ #S ≤ 4*k+2 := by
      by_cases p : t=1
      · exact Or.inr ⟨p,attached p⟩
      exact Or.inl (by omega)
    unfold z at *
    rcases show k=12 ∨ k=13 ∨ k=14 ∨ k=15 by omega with rfl|rfl|rfl|rfl <;>
      (split_ifs at e <;> omega)
  obtain ⟨j,a,b,c,d,e⟩ := two_step_gap (Occurs G S) lt (by omega) cycle avoid
  refine ⟨j,?_,b,by omega,d,e⟩
  unfold z at *
  split_ifs at large ⊢ <;> omega

theorem gap9 {a : ℕ} (hk : 10 ≤ k) (up : k ≤ 11) (cap : #S ≤ 8*k+1)
    (ak : k ≤ a) (room : 4*#S+12 ≤ (a+3)*(2*k+3))
    (st : strict G a S) (odd : OddIn G S) (avoid : ¬Occurs G S (2*k+1)) :
    ∃ l, ∃ C ⊆ S, 11 ≤ l ∧ l%2=1 ∧ l+1 ≤ 2*k ∧ #C=l ∧
      Occurs G C l ∧ ¬Occurs G S (l+2) := by
  classical
  let P := fun l => 11 ≤ l ∧ l%2=1 ∧ Occurs G S l
  have long : ∃ l, P l := by
    by_cases yes : Occurs G S (2*a+1)
    · exact ⟨_,by omega,by omega,yes⟩
    obtain ⟨T,t,ts,_,_,_,_,_,low,ot,nc⟩ :=
      OddBlock.extract G (by omega) (by omega) st odd yes
    obtain ⟨j,hj,o,f,fi,fm,fe⟩ := longShort G le_rfl (by decide) (by omega) low ot nc
    exact ⟨j,hj,o,f,fi,fun i => ts (fm i),fe⟩
  let l := Nat.find long
  have p : P l := Nat.find_spec long
  obtain ⟨large,lo,cycle⟩ := p
  have lt : l < 2*k+1 := by
    by_contra! ge
    have ne : l ≠ 2*k+1 := by intro e; rw [e] at cycle; contradiction
    have hl : 2*9+5 ≤ l := by omega
    have minimal (j : ℕ) (hj : 11 ≤ j) (small : j < l) (o : j%2 = 1) (cy : Occurs G S j) :
        False := (Nat.find_min long small) ⟨hj,o,cy⟩
    let _ : NeZero l := ⟨by omega⟩
    obtain ⟨f,fi,fm,fe⟩ := cycle
    let C := univ.image f
    have sub : C ⊆ S := by
      intro x hx;obtain ⟨i,_,rfl⟩ := mem_image.mp hx;exact fm _
    have hC : #C = l := by simp [C,card_image_of_injective _ fi]
    have inn (i : Fin l) : f i ∈ C := mem_image_of_mem _ (mem_univ _)
    have e : edges G C ≤ l+12 := internal G le_rfl (by decide) (by decide) hl lo fi fm fe minimal
    have d : OddGeneral.contacts G C (S \ C) ≤ (#S-l)*4 := by
      unfold OddGeneral.contacts
      calc
        _ ≤ ∑ _ ∈ S \ C, 4 := sum_le_sum fun _ hx =>
          exterior G le_rfl (by decide) (by decide) hl lo fi inn sub hC fe minimal hx
        _ = _ := by rw [sum_const,card_sdiff_of_subset sub,hC,smul_eq_mul]
    have h := (demands G (strict_block G st) sub (by omega)).1
    rw [hC,mul_zero] at h
    have cost := room.trans (Nat.mul_le_mul_left (a+3) (show 2*k+3 ≤ l by omega))
    rw [Nat.add_mul] at cost
    have le := card_le_card sub
    omega
  obtain ⟨j,u,v,o,⟨f,fi,fm,fe⟩,e⟩ := two_step_gap (Occurs G S) lt (by omega) cycle avoid
  let C := univ.image f
  have sub : C ⊆ S := by
    intro x hx;obtain ⟨i,_,rfl⟩ := mem_image.mp hx;exact fm _
  exact ⟨j,C,sub,by omega,by omega,by omega,by simp [C,card_image_of_injective _ fi],
    ⟨f,fi,fun i => mem_image_of_mem _ (mem_univ i),fe⟩,e⟩

#print axioms Erdos556.OddTeenSeed.seed12
#print axioms Erdos556.OddTeenSeed.gap9
end Erdos556.OddTeenSeed
