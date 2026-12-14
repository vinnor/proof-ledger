import Erdos556.OddLinkage

/-! An elementary source of a long odd cycle. Start at a high-degree
terminal of a longest path. Two terminal chords either immediately
give a long odd cycle or force a circle with at least 32 vertices. -/
namespace Erdos556.OddLong
open Finset SimpleGraph Six Levels OddBlock OddLinkage

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S Y T : Finset V} {k n : Nat}

def LongOdd (S : Finset V) := ∃ l : Nat, 17 ≤ l ∧ l % 2 = 1 ∧ Occurs G S l

theorem terminal (size : 2 ≤ #S) (low : #(S.filter fun x => d G S x ≤ 20) ≤ 1) :
    ∃ n : Nat, ∃ p : Nat → V, 0 < n ∧
      (∀ i, i < n → p i ∈ S) ∧
      (∀ i j, i < n → j < n → p i = p j → i = j) ∧
      (∀ i, i+1 < n → G.Adj (p i) (p (i+1))) ∧
      21 ≤ #((range n).filter fun i => G.Adj (p 0) (p i)) := by
  classical
  let ok := fun L : List V => L.Nodup ∧ L.IsChain G.Adj ∧ ∀ x ∈ L, x ∈ S
  have bound (L : List V) (h : ok L) : L.length ≤ #S := by
    rw [← List.toFinset_card_of_nodup h.1]
    exact card_le_card fun x hx => h.2.2 _ (List.mem_toFinset.mp hx)
  obtain ⟨x,xs,xh⟩ := exists_mem_notMem_of_card_lt_card (show
    #(S.filter fun x => d G S x ≤ 20) < #S by omega)
  have dx : 20 < d G S x := lt_of_not_ge fun e => xh (mem_filter.mpr ⟨xs,e⟩)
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
  obtain ⟨a,r,good,eq,deg⟩ : ∃ a r, ok (a::r) ∧ (a::r).length=m ∧ 21 ≤ d G S a := by
    by_cases hd : 21 ≤ d G S (L.head nz)
    · exact ⟨_,L.tail,by rwa [List.cons_head_tail],by rwa [List.cons_head_tail],hd⟩
    have endhigh : 21 ≤ d G S (L.getLast nz) := by
      by_contra he
      have e := card_le_one.mp low _ (mem_filter.mpr ⟨ol.2.2 _ (List.head_mem nz),
        (by omega : d G S (L.head nz) ≤ 20)⟩) _ (mem_filter.mpr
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

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem chord {p : Nat → V} {i j : Nat}
    (mem : ∀ t, t < n → p t ∈ S)
    (inj : ∀ r s, r < n → s < n → p r = p s → r = s)
    (step : ∀ t, t+1 < n → G.Adj (p t) (p (t+1)))
    (hi : 1 ≤ i) (ij : i < j) (hj : j < n) (a : G.Adj (p 0) (p i))
    (b : G.Adj (p 0) (p j)) : Occurs G S (j-i+2) := by
  let w := fun r : Nat => if r = 0 then p 0 else p (i+r-1)
  refine occurs_nat G (w:=w) ?_ ?_ ?_ ?_
  · intro t ht;unfold w;split <;> exact mem _ (by omega)
  · intro r s hr hs h
    unfold w at h;split_ifs at h <;> have := inj _ _ (by omega) (by omega) h <;> omega
  · intro t ht
    by_cases h : t = 0
    · subst t;simpa [w] using a
    rw [show w t = p (i+t-1) by simp [w,h],
      show w (t+1) = p (i+t-1+1) by simp [w,show i+t-1+1=i+t by omega]]
    exact step _ (by omega)
  · simpa [w,Nat.add_sub_of_le ij.le] using b.symm

theorem big_even (size : 2 ≤ #S) (low : #(S.filter fun x => d G S x ≤ 20) ≤ 1)
    (miss : ¬ LongOdd G S) : ∃ l, 32 ≤ l ∧ l%2 = 0 ∧ Occurs G S l := by
  obtain ⟨n,p,_,mem,inj,step,many⟩ := terminal G size low
  let I := (range n).filter fun i => G.Adj (p 0) (p i)
  have d1 : 1 < n := by
    have e : #I ≤ n := (card_filter_le ..).trans (card_range n).le
    change 21 ≤ #I at many; omega
  have one := step 0 d1
  have cap (i) (h : i ∈ I) (even : i%2=0) : i ≤ 14 := by
    obtain ⟨r,a⟩ := mem_filter.mp h
    by_contra hh
    exact miss ⟨_,by omega,by omega,chord G mem inj step le_rfl (by omega : 1 < i)
      (mem_range.mp r) one a⟩
  obtain ⟨t,ht,ts⟩ := exists_mem_notMem_of_card_lt_card
    (show #(range 19) < #I by rw [card_range];exact lt_of_lt_of_le (by decide : 19 < 21) many)
  have t19 : 19 ≤ t := by rw [mem_range] at ts;omega
  have to' : t%2 = 1 := by have := cap t ht;omega
  let J := (range 31).filter fun i => i%2=1 ∨ 6 ≤ i ∧ i ≤ 14
  have cardJ : #J = 20 := by decide +kernel
  obtain ⟨j,hj,jn⟩ := exists_mem_notMem_of_card_lt_card
    (show #J < #I from cardJ.trans_lt many)
  have oj : j%2=1 := by
    by_contra h
    have b := cap j hj (by omega)
    have sm : j < 6 := by
      by_contra ge
      exact jn (mem_filter.mpr ⟨mem_range.mpr (by omega),Or.inr ⟨by omega,b⟩⟩)
    obtain ⟨_,adj⟩ := mem_filter.mp hj
    have pos : 1 ≤ j := by
      by_contra hh
      rw [show j = 0 by omega] at adj
      exact adj.ne rfl
    have cyc := chord G mem inj step pos (by omega : j < t) (mem_range.mp (mem_filter.mp ht).1)
      adj (mem_filter.mp ht).2
    exact miss ⟨_,by omega,by omega,cyc⟩
  have large : 31 ≤ j := by
    by_contra h
    exact jn (mem_filter.mpr ⟨mem_range.mpr (by omega),Or.inl oj⟩)
  have cyc := chord G mem inj step (by decide : 1 ≤ 1) (by omega : 1 < j)
    (mem_range.mp (mem_filter.mp hj).1) one (mem_filter.mp hj).2
  exact ⟨_,by omega,by omega,cyc⟩

section Arcs
omit [DecidableEq V] [DecidableRel G.Adj]
variable [NeZero n] {v : Fin n → V} {P : List V} {x y : V} {i j : Fin n}

theorem forward {h : Nat}
    (wide : 32 ≤ n) (vi : Function.Injective v) (vs : ∀ i, v i ∈ S)
    (vadj : ∀ i, G.Adj (v i) (v (next i)))
    (big : 16 ≤ h) (small : h < n) (arrive : i + Fin.ofNat n h = j)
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

theorem move {h : Nat} (le : h < n) (e : i.val+h=j.val ∨ i.val+h=j.val+n) :
    i + Fin.ofNat n h = j := by
  apply Fin.ext
  rw [Fin.val_add,Fin.val_ofNat,Nat.mod_eq_of_lt le]
  rcases e with e|e <;> simp [e,Nat.mod_eq_of_lt j.isLt]

theorem parity (wide : 32 ≤ n) (even : n%2=0)
    (vi : Function.Injective v) (vs : ∀ i, v i ∈ S)
    (vadj : ∀ i, G.Adj (v i) (v (next i))) (miss : ¬ LongOdd G S)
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
  by_cases he : 16 ≤ h
  · exact miss ⟨_,by omega,by omega,forward G wide vi vs vadj he ar.2.1
      (move ar.2.1 ar.2.2) head last nd chain inside only⟩
  have rev := forward G wide vi vs vadj (by omega : 16 ≤ n-h) (by omega)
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

/-- Retain just the edges respecting a binary colouring. -/
def cutGraph (f : V → Nat) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ f x % 2 ≠ f y % 2
  symm := ⟨fun _ _ e => ⟨e.1.symm,e.2.symm⟩⟩
  loopless := ⟨fun _ e => e.2 rfl⟩

omit [DecidableEq V] in
theorem chainMod (a : L.head? = some x) (b : L.getLast? = some y)
    (p : L.IsChain (cutGraph G f).Adj) : (f x + L.length)%2 = (f y + 1)%2 := by
  obtain ⟨l,rfl⟩ := List.head?_eq_some_iff.mp a
  induction l generalizing x with
  | nil =>
    have h : x=y := Option.some.inj b
    rw [h];rfl
  | cons z l ih =>
    obtain ⟨⟨_,ne⟩,rest⟩ := List.isChain_cons_cons.mp p
    have h := ih (x:=z) rfl (by rwa [List.getLast?_cons_cons] at b) rest
    rw [List.length_cons];omega

omit [DecidableEq V] in
theorem exitCopy (e : Exit (cutGraph G f) T Y x L) (eq : ∀ z ∈ T, g z = f z) :
    Exit (cutGraph G g) T Y x L := by
  refine ⟨e.head,e.nd,?_,e.inside,e.stop,e.interior⟩
  rw [List.isChain_iff_getElem]
  intro i hi
  obtain ⟨a,h⟩ := e.chain.getElem i hi
  refine ⟨a,?_⟩
  rwa [eq _ (e.inside _ (List.getElem_mem _)),eq _ (e.inside _ (List.getElem_mem _))]

omit [DecidableEq V] in
theorem goodCopy (good : Good (cutGraph G f) T Y) (eq : ∀ z ∈ T, g z = f z) :
    Good (cutGraph G g) T Y := by
  intro u hu v hv hne
  obtain ⟨a,b,ea,eb,d⟩ := good u hu v hv hne
  exact ⟨a,b,exitCopy G ea eq,exitCopy G eb eq,d⟩

theorem paint (nd : L.Nodup) (outx : x ∉ L) (outy : y ∉ L)
    (ch : (x::(L++[y])).IsChain G.Adj)
    (eq : (f x+L.length+1)%2=f y%2) :
    ∃ g, (∀ z ∉ L, g z = f z) ∧ (x::(L++[y])).IsChain (cutGraph G g).Adj := by
  induction L generalizing x f with
  | nil =>
    refine ⟨f,fun _ _ => rfl,List.IsChain.cons_cons ⟨(List.isChain_cons_cons.mp ch).1,?_⟩
      (by simp)⟩
    simp only [List.length_nil] at eq;omega
  | cons a b ih =>
    obtain ⟨an,bn⟩ := List.nodup_cons.mp nd
    simp only [List.mem_cons,not_or] at outx outy
    obtain ⟨xa,tail⟩ := List.isChain_cons_cons.mp ch
    let c := fun z => if z=a then f x+1 else f z
    have ca : c a = f x+1 := by simp [c]
    have cy : c y = f y := by simp [c,outy.1]
    have alt : (c a+b.length+1)%2=c y%2 := by
      rw [ca,cy]; rw [List.length_cons] at eq;omega
    obtain ⟨g,gc,ch'⟩ := ih bn an outy.2 tail alt
    refine ⟨g,?_,List.IsChain.cons_cons ⟨xa,?_⟩ ch'⟩
    · intro z hz
      simp only [List.mem_cons,not_or] at hz
      rw [gc _ hz.2];simp [c,hz.1]
    · rw [gc _ outx.2,gc _ an,ca,show c x=f x by simp [c,outx.1]]
      omega

theorem earMod [NeZero n] {v : Fin n → V}
    (wide : 32 ≤ n) (even : n%2=0)
    (vi : Function.Injective v) (vs : ∀ i, v i ∈ S)
    (vadj : ∀ i, G.Adj (v i) (v (next i))) (miss : ¬ LongOdd G S)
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
  have par := parity G wide even vi vs vadj miss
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

omit [DecidableEq V] in
theorem notCut (odd : OddIn G S)
    (proper : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → f x%2 ≠ f y%2) : False := by
  obtain ⟨l,hl,par,v,_,vs,adj⟩ := odd
  let a : Fin l := ⟨0,by omega⟩
  have alt (i : Fin l) := proper _ (vs i) _ (vs (next i)) (adj i)
  have val (i : Nat) (hi : i < l) : f (v ⟨i,hi⟩)%2=(f (v a)+i)%2 := by
    induction i with
    | zero => rfl
    | succ r ih =>
      have q : r < l := by omega
      have t := alt ⟨r,q⟩
      rw [show next (⟨r,q⟩ : Fin l)=⟨r+1,hi⟩ from Fin.ext (next_val_of_lt hi)] at t
      have := ih q
      omega
  have last := val (l-1) (by omega)
  have h := alt ⟨l-1,by omega⟩
  rw [show next (⟨l-1,by omega⟩ : Fin l)=a from Fin.ext (next_val_of_last
    (by change l-1+1=l;omega))] at h
  omega

/-- Every ear attached to a sufficiently long even ring must alternate,
otherwise one of its two completions is already a long odd cycle. Extend
this invariant along ears with two disjoint exits back to the ring. -/
theorem force [NeZero n] (wide : 32 ≤ n) (even : n%2=0)
    (ring : Occurs G S n) (odd : OddIn G S) (nc : NoCut G S) : LongOdd G S := by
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
    have par := earMod G wide even vi vs vadj miss (Subset.refl _) yt good col hx hy xy.ne ear
    simp only [List.length_nil] at par;omega
  obtain ⟨u,ut,w,wt,uw,L,np,h⟩ := cross G nc t (size.trans (card_le_card yt)) e
  have par := earMod G wide even vi vs vadj miss t yt good col ut wt uw h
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

theorem long (hk : 20 ≤ k) (low : #(S.filter fun x => d G S x ≤ k) ≤ 1)
    (odd : OddIn G S) (nc : NoCut G S) :
    ∃ l : Nat, 17 ≤ l ∧ l % 2 = 1 ∧ Occurs G S l := by
  have size := odd_size G odd
  have b : #(S.filter fun x => d G S x ≤ 20) ≤ 1 :=
    le_trans (card_le_card fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,
      (mem_filter.mp hx).2.trans hk⟩) low
  by_contra miss
  obtain ⟨n,hn,even,ring⟩ := big_even G (by omega) b miss
  have : NeZero n := ⟨by omega⟩
  exact miss (force G hn even ring odd nc)

end Erdos556.OddLong
#print axioms Erdos556.OddLong.long
