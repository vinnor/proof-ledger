import Erdos556.OddTolerance

/-! Small odd seeds via two exact packing arguments. On a terminal path
an even position is charged to the odd position fifteen steps later.
On a shortest sufficiently long odd cycle, each two consecutive gaps
are long enough that six contacts cannot fit. -/
namespace Erdos556.OddSmall
open Finset SimpleGraph Six Levels EvenCore OddGeneral OddLong OddBlock
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S C H : Finset V} {k n l t : ℕ}

private theorem terminal15 (size : 2 ≤ #S) (low : #(S.filter fun x => d G S x ≤ 15) ≤ 1) :
    ∃ n : Nat, ∃ p : Nat → V, 0 < n ∧
      (∀ i, i < n → p i ∈ S) ∧
      (∀ i j, i < n → j < n → p i = p j → i = j) ∧
      (∀ i, i+1 < n → G.Adj (p i) (p (i+1))) ∧
      16 ≤ #((range n).filter fun i => G.Adj (p 0) (p i)) := by
  classical
  let ok := fun L : List V => L.Nodup ∧ L.IsChain G.Adj ∧ ∀ x ∈ L, x ∈ S
  have bound (L : List V) (h : ok L) : L.length ≤ #S := by
    rw [← List.toFinset_card_of_nodup h.1]
    exact card_le_card fun x hx => h.2.2 _ (List.mem_toFinset.mp hx)
  obtain ⟨x,xs,xh⟩ := exists_mem_notMem_of_card_lt_card (show
    #(S.filter fun x => d G S x ≤ 15) < #S by omega)
  have dx : 15 < d G S x := lt_of_not_ge fun e => xh (mem_filter.mpr ⟨xs,e⟩)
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
  obtain ⟨a,r,good,eq,deg⟩ : ∃ a r, ok (a::r) ∧ (a::r).length=m ∧ 16 ≤ d G S a := by
    by_cases hd : 16 ≤ d G S (L.head nz)
    · exact ⟨_,L.tail,by rwa [List.cons_head_tail],by rwa [List.cons_head_tail],hd⟩
    have endhigh : 16 ≤ d G S (L.getLast nz) := by
      by_contra he
      have e := card_le_one.mp low _ (mem_filter.mpr ⟨ol.2.2 _ (List.head_mem nz),
        (by omega : d G S (L.head nz) ≤ 15)⟩) _ (mem_filter.mpr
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


theorem long15 (hk : 15 ≤ k) (low : #(S.filter fun x => d G S x ≤ k) ≤ 1)
    (odd : OddIn G S) (nc : NoCut G S) : LongOdd G S := by
  have size := odd_size G odd
  have b : #(S.filter fun x => d G S x ≤ 15) ≤ 1 :=
    le_trans (card_le_card fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,
      (mem_filter.mp hx).2.trans hk⟩) low
  by_contra miss
  obtain ⟨n,p,_,mem,inj,step,many⟩ := terminal15 G (by omega) b
  let I := (range n).filter fun i => G.Adj (p 0) (p i)
  have d1 : 1 < n := by
    have e : #I ≤ n := (card_filter_le ..).trans (card_range n).le
    change 16 ≤ #I at many
    omega
  have pos (i) (hi : i ∈ I) : 0 < i := by
    by_contra! h
    have adj := (mem_filter.mp hi).2
    exact adj.ne (congrArg p (by omega : 0=i))
  have bound (i) (hi : i ∈ I) : (i%2=0 → i ≤ 14) ∧ (i%2=1 → i ≤ 29) := by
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
    exact miss (force G (by omega) (by omega) cyc odd nc)
  let f := fun i : ℕ => if i%2 = 0 then i+15 else i
  have sep (i j : ℕ) (hi : i ∈ I) (hj : j ∈ I) (diff : i+15=j) : False := by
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
  let J := (range 30).filter fun i => i%2 = 1
  have small : #J = 15 := by decide +kernel
  have sub : I.image f ⊆ J := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have := bound i hi
    simp only [J,mem_filter,mem_range,f]
    split <;> omega
  have val := card_le_card sub
  rw [small,card_image_of_injOn distinct] at val
  exact (show 16 ≤ #I from many).not_gt (by omega)

private theorem pick {P : Finset ℕ} {a : ℕ} (le : a+1 ≤ #P) :
    ∃ i ∈ P, ∃ Q ⊆ P, a ≤ #Q ∧ ∀ j ∈ Q, i < j := by
  have ne := card_pos.mp (show 0 < #P by omega)
  let i := P.min' ne
  have hi : i ∈ P := min'_mem P ne
  refine ⟨i,hi,P.erase i,erase_subset ..,by rw [card_erase_of_mem hi];omega,?_⟩
  intro j hj
  obtain ⟨x,y⟩ := mem_erase.mp hj
  exact lt_of_le_of_ne (min'_le P j y) (Ne.symm x)

private theorem six {P : Finset ℕ} (hl : 35 ≤ l) (odd : l%2=1) (sub : P ⊆ range l)
    (gap : ∀ i ∈ P, ∀ j ∈ P, i < j →
      (2 ≤ j-i → l-15 < 2*(j-i)) ∧ (2 ≤ l-(j-i) → l-15 < 2*(l-(j-i)))) :
    #P ≤ 5 := by
  by_contra! big
  obtain ⟨a,ha,A,ap,na,ua⟩ := pick (a:=5) big
  obtain ⟨b,hb,B,ba,nb,ub⟩ := pick (a:=4) na
  obtain ⟨c,hc,C,cb,nc,uc⟩ := pick (a:=3) nb
  obtain ⟨d,hd,D,dc,nd,ud⟩ := pick (a:=2) nc
  obtain ⟨e,he,E,ed,ne,ue⟩ := pick (a:=1) nd
  obtain ⟨f,hf⟩ := card_pos.mp ne
  have ab := ua _ hb
  have bc := ub _ hc
  have cd := uc _ hd
  have de := ud _ he
  have ef := ue _ hf
  have bp := ap hb
  have cp := ap (ba hc)
  have dp := ap (ba (cb hd))
  have ep := ap (ba (cb (dc he)))
  have fp := ap (ba (cb (dc (ed hf))))
  have fl := mem_range.mp (sub fp)
  have step (i j h : ℕ) (hi : i ∈ P) (hj : j ∈ P) (hh : h ∈ P)
      (a : i < j) (b : j < h) : l-11 ≤ 2*(h-i) := by
    have t := (gap _ hi _ hj a).1
    have u := (gap _ hj _ hh b).1
    have v := (gap _ hi _ hh (by omega)).1 (by omega)
    omega
  have left := step a b c ha bp cp ab bc
  have mid := step c d e cp dp ep cd de
  have right : l-11 ≤ 2*(l-(e-a)) := by
    have t := (gap _ ep _ fp ef).1
    have u := (gap _ ha _ fp (by omega)).2
    have v := (gap _ ha _ ep (by omega)).2 (by omega)
    omega
  omega

section Chord
variable [NeZero l] {f : Fin l → V}

omit [NeZero l] [DecidableEq V] [DecidableRel G.Adj] in
private theorem splice {p : ℕ → V} {d j : ℕ}
    (mem : ∀ i, p i ∈ S) (inj : ∀ i h, i < l → h < l → p i = p h → i = h)
    (edge : ∀ i, G.Adj (p i) (p (i+1))) (wrap : p l = p 0)
    (hl : 35 ≤ l) (odd : l%2=1)
    (hd : 2 ≤ d) (du : d ≤ 14) (hj : 2 ≤ j) (ju : 2*j ≤ l-15)
    (x : G.Adj (p 0) (p d)) (y : G.Adj (p j) (p (j+d)))
    (minimal : ∀ q, 17 ≤ q → q < l → q%2=1 → ¬Occurs G S q) : False := by
  let a := min j d
  let b := max j d
  let m := l-2*a+2
  let r := b-a+1
  have geom : 2 ≤ a ∧ 1 ≤ r ∧ r+1 < m ∧ m < l ∧ 17 ≤ m ∧ m%2=1 ∧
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
private theorem shift {a : Fin l} (hl : 35 ≤ l) (fi : Function.Injective f)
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
private theorem sparse (hl : 35 ≤ l) (lo : l%2 = 1) (r : ℕ)
    (P : Fin l → Prop) [DecidablePred P]
    (conflict : ∀ a, P a → ∀ j, 2 ≤ j → 2*j ≤ l-15 → P (a + Fin.ofNat l (r*j)) → False) :
    #((range l).filter fun i => P (Fin.ofNat l (r*i))) ≤ 5 := by
  apply six hl lo (filter_subset ..)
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
private theorem starts (hl : 35 ≤ l) (lo : l%2=1)
    (fi : Function.Injective f) (fm : ∀ i, f i ∈ S)
    (fe : ∀ i, G.Adj (f i) (f (next i)))
    (minimal : ∀ q, 17 ≤ q → q < l → q%2=1 → ¬Occurs G S q)
    {d : ℕ} (hd : 2 ≤ d) (du : d ≤ 14) :
    #((range l).filter fun i =>
      G.Adj (f (Fin.ofNat l i)) (f (Fin.ofNat l i + Fin.ofNat l d))) ≤ 5 := by
  let P := fun a : Fin l => G.Adj (f a) (f (a+Fin.ofNat l d))
  suffices #((range l).filter fun i => P (Fin.ofNat l (1*i))) ≤ 5 by simpa [P] using this
  apply sparse hl lo 1 P
  intro a ha j hj ju h
  obtain ⟨inj,edge,w⟩ := shift G (a:=a) hl fi fe
  apply splice G (fun i => fm (a + Fin.ofNat l i)) inj edge w hl lo hd du hj ju _ _ minimal
  · simpa [P] using ha
  · simpa only [P,one_mul,ofAdd,add_assoc] using h

omit [DecidableRel G.Adj] in
private theorem externalConflict (hl : 35 ≤ l) (lo : l%2=1)
    (fi : Function.Injective f) (fm : ∀ i, f i ∈ C) (sub : C ⊆ S)
    (fe : ∀ i, G.Adj (f i) (f (next i)))
    (minimal : ∀ q, 17 ≤ q → q < l → q%2=1 → ¬Occurs G S q)
    {x : V} (hx : x ∈ S \ C)
    (a : Fin l) (xa : G.Adj x (f a)) (j : ℕ) (hj : 2 ≤ j) (ju : 2*j ≤ l-15)
    (xb : G.Adj x (f (a + Fin.ofNat l (2*j)))) : False := by
  let b := a + Fin.ofNat l (2*j)
  let p := fun i => f (b + Fin.ofNat l i)
  let m := l-2*j
  let v := fun i => if i = m+1 then x else p i
  obtain ⟨inj,edge,_⟩ := shift G (a:=b) hl fi fe
  have ne (i : ℕ) : x ≠ p i := fun e => (mem_sdiff.mp hx).2 (e.symm ▸ fm _)
  have ge : 15 ≤ m ∧ m+2 < l ∧ (m+2)%2=1 := by unfold m;omega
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

private theorem exterior (hl : 35 ≤ l) (lo : l%2=1)
    (fi : Function.Injective f) (fm : ∀ i, f i ∈ C) (sub : C ⊆ S) (hC : #C=l)
    (fe : ∀ i, G.Adj (f i) (f (next i)))
    (minimal : ∀ q, 17 ≤ q → q < l → q%2=1 → ¬Occurs G S q)
    {x : V} (hx : x ∈ S \ C) : d G C x ≤ 5 := by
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
  exact sparse hl lo 2 (fun a => G.Adj x (f a))
    (externalConflict G hl lo fi fm sub fe minimal hx)

private theorem internal (hl : 35 ≤ l) (lo : l%2=1)
    (fi : Function.Injective f) (fm : ∀ i, f i ∈ S)
    (fe : ∀ i, G.Adj (f i) (f (next i)))
    (minimal : ∀ q, 17 ≤ q → q < l → q%2=1 → ¬Occurs G S q) :
    edges G (univ.image f) ≤ l+35 := by
  let C := univ.image f
  let A := fun d => (range l).filter fun i =>
    G.Adj (f (Fin.ofNat l i)) (f (Fin.ofNat l i + Fin.ofNat l d))
  let F := fun d => (A d).image fun i =>
    (f (Fin.ofNat l i),f (Fin.ofNat l i + Fin.ofNat l d))
  let D := (range 7).biUnion fun i => F (2*(i+1))
  let E := F (l-1) ∪ D
  have sz : #E ≤ l+35 := by
    have lim : #D ≤ 35 := by
      refine card_biUnion_le.trans ?_
      have bd : (∑ i ∈ range 7, #(F (2*(i+1)))) ≤ ∑ _ ∈ range 7, (5 : ℕ) :=
        sum_le_sum fun i hi => card_image_le.trans
          (starts G hl lo fi fm fe minimal (by omega) (by have := mem_range.mp hi;omega))
      simpa using bd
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
    have small : d ≤ 14 := by
      by_contra! bad
      obtain ⟨inj,flow,_⟩ := shift G (a:=a) hl fi fe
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
  change edges G C ≤ l+35
  omega
end Chord

theorem seed16 (hk : 16 ≤ k) (sz : #S ≤ 8*k+1) (ht : t ≤ 1)
    (block : blockStrict G k t S)
    (low : #(S.filter fun x => d G S x ≤ k) ≤ 1)
    (odd : OddIn G S) (nc : NoCut G S)
    (avoid : ¬ Occurs G S (2*k+1)) :
    ∃ l, 17 ≤ l ∧ l+2 ≤ 2*k+1 ∧ l%2 = 1 ∧ Occurs G S l ∧ ¬ Occurs G S (l+2) := by
  classical
  have long := long15 G (by omega) low odd nc
  let P := fun j => 17 ≤ j ∧ j%2 = 1 ∧ Occurs G S j
  let l := Nat.find (show ∃ j, P j from long)
  have p : P l := Nat.find_spec long
  obtain ⟨large,lo,cycle⟩ := p
  have lt : l < 2*k+1 := by
    by_contra! ge
    have ne : l ≠ 2*k+1 := by intro e; rw [e] at cycle; contradiction
    have hl : 35 ≤ l := by omega
    have minimal (j : ℕ) (hj : 17 ≤ j) (small : j < l) (o : j%2 = 1) (cy : Occurs G S j) :
        False := (Nat.find_min long small) ⟨hj,o,cy⟩
    let _ : NeZero l := ⟨by omega⟩
    obtain ⟨f,fi,fm,fe⟩ := cycle
    let C := univ.image f
    have sub : C ⊆ S := by
      intro x hx;obtain ⟨i,_,rfl⟩ := mem_image.mp hx;exact fm _
    have hC : #C = l := by simp [C,card_image_of_injective _ fi]
    have inn (i : Fin l) : f i ∈ C := mem_image_of_mem _ (mem_univ _)
    have e : edges G C ≤ l+35 := internal G hl lo fi fm fe minimal
    have a : OddGeneral.contacts G C (S \ C) ≤ (#S-l)*5 := by
      unfold OddGeneral.contacts
      calc
        _ ≤ ∑ _ ∈ S \ C, 5 := sum_le_sum fun _ hx =>
          exterior G hl lo fi inn sub hC fe minimal hx
        _ = _ := by rw [sum_const,card_sdiff_of_subset sub,hC,smul_eq_mul]
    have h := (demands G block sub (by omega)).1
    rw [hC] at h
    have ex := Nat.mul_le_mul_left k ht
    have prod := Nat.mul_le_mul_right (l-35) hk
    have back := congrArg (fun x => k*x) (Nat.sub_add_cancel hl)
    rw [Nat.mul_add] at back
    have diff := card_le_card sub
    omega
  obtain ⟨j,a,b,c,d,e⟩ := two_step_gap (Occurs G S) lt (by omega) cycle avoid
  exact ⟨j,by omega,b,by omega,d,e⟩

#print axioms Erdos556.OddSmall.long15
#print axioms Erdos556.OddSmall.seed16
end Erdos556.OddSmall
