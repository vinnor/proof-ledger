import Erdos556.OddTolerance

/-! Path and density improvements for the intermediate odd orders.
A two-terminal path argument uses the exact minimum degree, rather
than an average degree bound with an extra factor two. -/
namespace Erdos556.OddLower
open Finset SimpleGraph Six Levels OddGeneral OddFinite OddEar
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S D Q C : Finset V} {v : ℕ → V} {p k r l t : ℕ} {x y : V}

/-- Every nonempty set of internal vertices has two distinct neighbours
outside that set. No edge between terminals is required. -/
def Safe (G : SimpleGraph V) (Q : Finset V) (x y : V) :=
  ∀ A ⊆ Q, x ∉ A → y ∉ A → A.Nonempty → ∀ z : V,
    ∃ a ∈ A, ∃ b ∈ Q, b ∉ A ∧ b ≠ z ∧ G.Adj a b

structure Route (G : SimpleGraph V) (Q : Finset V) (x y : V) (L : List V) : Prop where
  head : L.head? = some x
  stop : L.getLast? = some y
  inside : ∀ a ∈ L, a ∈ Q
  nd : L.Nodup
  chain : L.IsChain G.Adj

omit [DecidableRel G.Adj] in
theorem bypassSet (safe : Safe G Q x y) (qy : y ∈ Q) (ne : x ≠ y)
    {A : Finset V} (ay : y ∉ A) {z : V}
    (zq : z ∈ Q) (zx : z ≠ x)
    (closed : ∀ a ∈ A, ∀ b ∈ Q, G.Adj a b → b = x ∨ b = z ∨ b ∈ A) :
    ∃ L : List V, Route G (Q.erase x \ A) z y L := by
  classical
  let T := Q.erase x \ A
  let R := T.filter fun a => ∃ L : List V, Route G T a y L
  have rt : R ⊆ T := filter_subset ..
  have yt : y ∈ T := mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne.symm,qy⟩,ay⟩
  have yr : y ∈ R := mem_filter.mpr ⟨yt,[y],by constructor <;> simp [yt]⟩
  suffices z ∈ R from (mem_filter.mp this).2
  by_contra zr
  let B := Q.erase x \ R
  have bs : B ⊆ Q := sdiff_subset.trans (erase_subset ..)
  have zb : z ∈ B := mem_sdiff.mpr ⟨mem_erase.mpr ⟨zx,zq⟩,zr⟩
  have xb : x ∉ B := by simp [B]
  have yb : y ∉ B := by simp [B,yr]
  obtain ⟨a,ab,b,bq,nb,nx,e⟩ := safe B bs xb yb ⟨z,zb⟩ x
  have br : b ∈ R := by simpa [B,bq,nx] using nb
  have at' : a ∈ T := by
    refine mem_sdiff.mpr ⟨(mem_sdiff.mp ab).1,fun ha => ?_⟩
    rcases closed a ha b bq e with bx|bz|ba
    · exact nx bx
    · exact zr (bz ▸ br)
    · exact (mem_sdiff.mp (rt br)).2 ba
  obtain ⟨L,h⟩ := (mem_filter.mp br).2
  have ar : a ∉ R := (mem_sdiff.mp ab).2
  have fresh : a ∉ L := by
    intro ha
    obtain ⟨l,r,eq⟩ := List.append_of_mem ha
    subst L
    apply ar
    apply mem_filter.mpr
    refine ⟨at',a::r,rfl,?_,fun u hu => h.inside _ (List.mem_append_right _ hu),
      (List.nodup_append.mp h.nd).2.1,?_⟩
    · simpa using h.stop
    · exact h.chain.suffix (List.suffix_append ..)
  apply ar
  apply mem_filter.mpr
  refine ⟨at',a::L,rfl,?_,?_,List.nodup_cons.mpr ⟨fresh,h.nd⟩,
    List.isChain_cons.mpr ⟨?_,h.chain⟩⟩
  · have nh : L ≠ [] := by intro q; have := h.head; simp [q] at this
    cases L with
    | nil => contradiction
    | cons b L => exact h.stop
  · intro w hw
    rcases List.mem_cons.mp hw with rfl|u
    · exact at'
    exact h.inside w u
  · rw [h.head]
    simpa using e

omit [DecidableRel G.Adj] in
theorem routeJoin {z : V} {A : Finset V} (sub : A ⊆ Q) (xq : x ∈ Q)
    (zq : z ∈ Q) {L R : List V}
    (l : Route G (insert x (insert z A)) x z L)
    (h : Route G (Q.erase x \ A) z y R) :
    ∃ T : List V, Route G Q x y T ∧ L.length ≤ T.length := by
  rcases List.eq_nil_or_concat L with l0 | ⟨B,b,lb⟩
  · have := l.head; simp [l0] at this
  rw [List.concat_eq_append] at lb
  subst L
  have bz : b = z := by simpa using l.stop
  subst b
  cases R with
  | nil => have := h.head; contradiction
  | cons b R =>
    have bz : b = z := by simpa using h.head
    subst b
    refine ⟨B ++ [z] ++ R,⟨?_,?_,?_,?_,?_⟩,by simp⟩
    · rw [List.head?_append_of_ne_nil _ (by simp)]
      exact l.head
    · rw [List.append_assoc,List.getLast?_append_of_ne_nil _ (by simp)]
      exact h.stop
    · intro w hw
      rcases List.mem_append.mp hw with hl|hr
      · have := l.inside _ hl
        simp only [mem_insert] at this
        rcases this with rfl|rfl|ma
        · exact xq
        · exact zq
        exact sub ma
      exact mem_of_mem_erase (mem_sdiff.mp (h.inside _ (List.mem_cons_of_mem _ hr))).1
    · refine List.nodup_append.mpr ⟨l.nd,(List.nodup_cons.mp h.nd).2,?_⟩
      intro a ha b hb e
      subst b
      obtain ⟨u,v⟩ := mem_sdiff.mp (h.inside _ (List.mem_cons_of_mem _ hb))
      have aa := l.inside _ ha
      simp only [mem_insert] at aa
      rcases aa with rfl|rfl|ma
      · exact (mem_erase.mp u).1 rfl
      · exact (List.nodup_cons.mp h.nd).1 hb
      exact v ma
    · exact l.chain.append_overlap (l₂:=[z]) h.chain (by simp)

/-- Elementary two-terminal minimum-degree theorem. When deleting the
first terminal exposes a cut, recurse on the whole exposed side, and
continue from the cut vertex along any disjoint suffix. -/
theorem prescribed (safe : Safe G Q x y) (xq : x ∈ Q) (yq : y ∈ Q) (ne : x ≠ y)
    (internal : ∃ a ∈ Q, a ≠ x ∧ a ≠ y)
    (δ : ∀ a ∈ Q, a ≠ x → a ≠ y → r ≤ d G Q a) :
    ∃ L : List V, Route G Q x y L ∧ r+1 ≤ L.length := by
  induction Q using Finset.strongInductionOn generalizing x y r with
  | _ Q ih =>
    let I := (Q.erase x).erase y
    have sub : I ⊆ Q := (erase_subset ..).trans (erase_subset ..)
    have xi : x ∉ I := by simp [I]
    have yi : y ∉ I := by simp [I]
    obtain ⟨a,aq,ax,ay⟩ := internal
    have ni : I.Nonempty := ⟨a,by simp [I,aq,ax,ay]⟩
    obtain ⟨u,ui,b,bq,bi,by',ub⟩ := safe I sub xi yi ni y
    have eq : b = x := by by_contra nb; exact bi (by simp [I,bq,nb,by'])
    subst b
    obtain ⟨uy,ut⟩ := mem_erase.mp ui
    obtain ⟨ux,uq⟩ := mem_erase.mp ut
    have yt := mem_erase.mpr ⟨ne.symm,yq⟩
    by_cases rest : ∃ a ∈ Q.erase x, a ≠ u ∧ a ≠ y
    · by_cases ok : Safe G (Q.erase x) u y
      · have deg (a : V) (ha : a ∈ Q.erase x) (_ : a ≠ u) (ay : a ≠ y) :
            r-1 ≤ d G (Q.erase x) a := by
          have p := δ a (mem_of_mem_erase ha) (mem_erase.mp ha).1 ay
          rw [split_d G (erase_subset x Q)] at p
          have small := card_le_card (filter_subset (G.Adj a) (Q \ Q.erase x))
          conv_rhs at small => simp [sdiff_erase xq]
          change d G (Q \ Q.erase x) a ≤ 1 at small
          omega
        obtain ⟨L,l,m⟩ := ih _ (erase_ssubset xq) ok ut yt uy rest deg
        have fresh : x ∉ L := fun h => (mem_erase.mp (l.inside _ h)).1 rfl
        refine ⟨x::L,⟨rfl,?_,?_,List.nodup_cons.mpr ⟨fresh,l.nd⟩,
          List.isChain_cons.mpr ⟨by rw [l.head];simpa using ub.symm,l.chain⟩⟩,by simp;omega⟩
        · cases L with
          | nil => have := l.head; contradiction
          | cons _ _ => exact l.stop
        · intro v hv
          rcases List.mem_cons.mp hv with rfl|h
          · exact xq
          exact mem_of_mem_erase (l.inside _ h)
      unfold Safe at ok
      push Not at ok
      obtain ⟨A,as',au,ay,hA,w,block⟩ := ok
      have aq : A ⊆ Q := as'.trans (erase_subset ..)
      have ax : x ∉ A := fun h => (mem_erase.mp (as' h)).1 rfl
      obtain ⟨b,hb,z,zq,za,zx,bz⟩ := safe A aq ax ay hA x
      have zw : z = w := by
        by_contra nw
        exact block b hb z (mem_erase.mpr ⟨zx,zq⟩) za nw bz
      subst w
      have closed (a : V) (ha : a ∈ A) (b : V) (hb : b ∈ Q) (e : G.Adj a b) :
          b = x ∨ b = z ∨ b ∈ A := by
        by_contra! h
        exact block a ha b (mem_erase.mpr ⟨h.1,hb⟩) h.2.2 h.2.1 e
      let T := insert x (insert z A)
      have ts : T ⊆ Q := insert_subset xq (insert_subset zq aq)
      have proper : T ⊂ Q := by
        refine ⟨ts,fun h => ?_⟩
        have a := h uq
        have b := h yq
        simp only [T,mem_insert,ux,ne.symm,au,ay,false_or,or_false] at a b
        exact uy (a.trans b.symm)
      have saf : Safe G T x z := by
        intro B bt bx bz non w
        have ba : B ⊆ A := by
          intro a ha
          have p := bt ha
          simp only [T,mem_insert] at p
          exact (p.resolve_left (by rintro rfl;contradiction)).resolve_left (by rintro rfl;contradiction)
        obtain ⟨u,hu,v,hv,vb,vw,e⟩ := safe B (ba.trans aq) bx (fun by' => ay (ba by')) non w
        exact ⟨u,hu,v,by simpa only [T,mem_insert] using closed u (ba hu) v hv e,vb,vw,e⟩
      have deg (a : V) (ha : a ∈ T) (na : a ≠ x) (nz : a ≠ z) : r ≤ d G T a := by
        have aa : a ∈ A := by simpa [T,na,nz] using ha
        apply (δ a (ts ha) na (by rintro rfl;contradiction)).trans
        apply card_le_card
        intro b hb
        obtain ⟨bq,e⟩ := mem_filter.mp hb
        exact mem_filter.mpr ⟨by simpa only [T,mem_insert] using closed a aa b bq e,e⟩
      have ib : b ≠ x ∧ b ≠ z := ⟨by rintro rfl;contradiction,by rintro rfl;contradiction⟩
      obtain ⟨L,l,m⟩ := ih T proper saf (by simp [T]) (by simp [T]) zx.symm
        ⟨b,by simp [T,hb],ib⟩ deg
      obtain ⟨R,f⟩ := bypassSet safe yq ne ay zq zx closed
      obtain ⟨P,p,q⟩ := routeJoin aq xq zq l f
      exact ⟨P,p,m.trans q⟩
    have cover (v : V) (vq : v ∈ Q) (vx : v ≠ x) (vy : v ≠ y) : v = u := by
      by_contra hu
      exact rest ⟨v,mem_erase.mpr ⟨vx,vq⟩,hu,vy⟩
    obtain ⟨v,hv,w,wq,wi,wx,e⟩ := safe I sub xi yi ni x
    have vu := cover v (sub hv) (mem_erase.mp (mem_erase.mp hv).2).1 (mem_erase.mp hv).1
    have wy : w = y := by by_contra nw; exact wi (by simp [I,wq,nw,wx])
    subst v w
    have h : r ≤ 2 := by
      have sm : N G Q u ⊆ {x,y} := by
        intro b hb
        obtain ⟨bq,e⟩ := mem_filter.mp hb
        simp only [mem_insert,mem_singleton]
        by_contra! m
        exact e.ne (cover _ bq m.1 m.2).symm
      exact (δ u uq ux uy).trans ((card_le_card sm).trans (by simp [ne]))
    exact ⟨[x,u,y],⟨rfl,rfl,by simp [xq,uq,yq],by simp [ne,ux.symm,uy],
      by simp [ub.symm,e]⟩,by simp;omega⟩

/-- A minimal violation supplies both the two-neighbour and the
degree hypotheses, with no preassigned terminal pair. -/
theorem extractDense {q : ℕ} (pos : 0 < q) (dense : q*(#S-1) < edges G S) :
    ∃ Q ⊆ S, 3 ≤ #Q ∧ (∀ x ∈ Q, q < d G Q x) ∧
      ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → Safe G Q x y := by
  let F := S.powerset.filter fun Q => q*(#Q-1) < edges G Q
  have fn : F.Nonempty := ⟨S,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,dense⟩⟩
  obtain ⟨Q,h,m⟩ := exists_min_image F card fn
  obtain ⟨sub,good⟩ := mem_filter.mp h
  have qs := mem_powerset.mp sub
  have small (A : Finset V) (a : A ⊂ Q) : edges G A ≤ q*(#A-1) := by
    by_contra! e
    have l := m A (mem_filter.mpr ⟨mem_powerset.mpr (a.1.trans qs),e⟩)
    exact (card_lt_card a).not_ge l
  have size : 3 ≤ #Q := by
    have b := bound_edges G Q
    unfold pairs at b
    by_contra! bad
    rcases show #Q = 0 ∨ #Q = 1 ∨ #Q = 2 by omega with n|n|n <;> simp [n] at b good <;> omega
  refine ⟨Q,qs,size,?_,?_⟩
  · intro x hx
    have sm := small _ (erase_ssubset hx)
    have de := EvenCore.peel G (singleton_subset_iff.mpr hx)
    rw [sdiff_singleton_eq_erase,sum_singleton] at de
    have ec := card_erase_add_one hx
    rw [show #Q-1 = #(Q.erase x)-1+1 by omega,Nat.mul_add,mul_one] at good
    omega
  intro x hx y hy ne A aq ax ay na z
  by_contra! block
  have rest : 2 ≤ #(Q \ A) := by
    have su : ({x,y} : Finset V) ⊆ Q \ A := insert_subset (mem_sdiff.mpr ⟨hx,ax⟩)
      (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hy,ay⟩))
    simpa [ne] using card_le_card su
  have le := card_sdiff_add_card_eq_card aq
  have nz := card_pos.mpr na
  have sq : Q \ A ⊂ Q := ⟨sdiff_subset,fun t => by have := card_le_card t;omega⟩
  have sm := small _ sq
  have p : q * #A < edges G A + ∑ a ∈ A, d G (Q \ A) a := by
    rw [show #Q-1 = #(Q \ A)-1 + #A by omega,Nat.mul_add,split_edges G aq] at good
    omega
  have zb : z ∈ Q \ A := by
    by_contra h
    have zero (a : V) (ha : a ∈ A) : d G (Q \ A) a = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro b hb
      obtain ⟨bu,e⟩ := mem_filter.mp hb
      exact block a ha b (mem_sdiff.mp bu).1 (mem_sdiff.mp bu).2
        (by rintro rfl;contradiction) e
    rw [sum_eq_zero zero,add_zero] at p
    have s := small A ⟨aq,fun t => ax (t hx)⟩
    have l := Nat.mul_le_mul_left q (Nat.sub_le #A 1)
    omega
  obtain ⟨zq,za⟩ := mem_sdiff.mp zb
  have iz := card_insert_of_notMem za
  have sub' : insert z A ⊆ Q := insert_subset zq aq
  have s := small (insert z A) ⟨sub',fun t => by have := card_le_card t;omega⟩
  have ia : A ⊆ insert z A := subset_insert ..
  rw [split_edges G ia,iz,Nat.add_sub_cancel] at s
  have pay : ∑ a ∈ A, d G (Q \ A) a ≤ ∑ a ∈ A, d G (insert z A \ A) a := by
    apply sum_le_sum
    intro a ha
    apply card_le_card
    intro b hb
    obtain ⟨bu,e⟩ := mem_filter.mp hb
    have bz : b = z := by
      by_contra ne
      exact block a ha b (mem_sdiff.mp bu).1 (mem_sdiff.mp bu).2 ne e
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨by simp [bz],(mem_sdiff.mp bu).2⟩,e⟩
  omega

omit [DecidableRel G.Adj] in
private theorem ofList {L : List V} (nd : L.Nodup) (ch : L.IsChain G.Adj)
    (inside : ∀ x ∈ L, x ∈ S) (start : ∀ x ∈ L.head?, x ∈ D)
    (stop : ∀ x ∈ L.getLast?, x ∈ D)
    (only : ∀ x ∈ L, x ∈ D → L.head? = some x ∨ L.getLast? = some x)
    (len : r+2 ≤ L.length) : ∃ p, r ≤ p ∧ ∃ v, Ear G S D p v := by
  have ne : L ≠ [] := by intro e; rw [e] at len; simp at len
  let v := fun i : ℕ => L[i]?.getD (L.head ne)
  let p := L.length-2
  have size : L.length = p+2 := by unfold p; omega
  have get (i : ℕ) (hi : i < L.length) : v i = L[i] := by simp [v,List.getElem?_eq_getElem hi]
  have fst : L.head? = some (v 0) := by
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega),get]
  have lst : L.getLast? = some (v (p+1)) := by
    rw [List.getLast?_eq_getElem?,show L.length-1=p+1 by omega,
      List.getElem?_eq_getElem (by omega),get]
  have inj (i j : ℕ) (hi : i ≤ p+1) (hj : j ≤ p+1) (eq : v i = v j) : i = j := by
    rw [get _ (by omega),get _ (by omega)] at eq
    exact nd.getElem_inj_iff.mp eq
  refine ⟨p,by omega,v,start _ fst,stop _ lst,?_,inj,?_⟩
  · intro i lo hi
    have mem : v i ∈ L := by rw [get _ (by omega)]; exact List.getElem_mem _
    apply mem_sdiff.mpr
    refine ⟨inside _ mem,fun d => ?_⟩
    rcases only _ mem d with a|b
    · have := inj _ _ (by omega) (by omega) (Option.some.inj (fst.symm.trans a))
      omega
    have := inj _ _ (by omega) (by omega) (Option.some.inj (lst.symm.trans b))
    omega
  · intro i hi
    rw [get _ (by omega),get _ (by omega)]
    exact ch.getElem _ (by omega)

omit [DecidableRel G.Adj] in
private theorem combine {Q : Finset V} (qs : Q ⊆ S \ D)
    {x y : V} {a b L : List V} (xq : x ∈ Q) (yq : y ∈ Q)
    (u : OddLinkage.Exit G S D x (x::a)) (v : OddLinkage.Exit G S D y (y::b))
    (na : ∀ z ∈ a, z ∉ Q) (nb : ∀ z ∈ b, z ∉ Q)
    (sep : a.Disjoint b)
    (nd : L.Nodup) (chain : L.IsChain G.Adj)
    (inside : ∀ z ∈ L, z ∈ Q) (len : r ≤ L.length)
    (hL : L.head? = some x) (tL : L.getLast? = some y) :
    ∃ p, r ≤ p ∧ ∃ w, Ear G S D p w := by
  have nea : a ≠ [] := by
    intro h
    subst a
    exact (mem_sdiff.mp (qs xq)).2 (u.stop x (by simp))
  have neb : b ≠ [] := by
    intro h
    subst b
    exact (mem_sdiff.mp (qs yq)).2 (v.stop y (by simp))
  have ua : (x::a).getLast? = a.getLast? := by cases a <;> simp_all
  have vb : (y::b).getLast? = b.getLast? := by cases b <;> simp_all
  let P := a.reverse ++ L ++ b
  have start : P.head? = (x::a).getLast? := by
    unfold P
    rw [List.append_assoc,List.head?_append_of_ne_nil a.reverse (by simpa using nea),List.head?_reverse,ua]
  have stop : P.getLast? = (y::b).getLast? := by
    unfold P
    rw [List.getLast?_append_of_ne_nil _ neb,vb]
  have first : (a.reverse ++ L).Nodup := by
    refine List.nodup_append.mpr
      ⟨List.nodup_reverse.mpr (List.nodup_cons.mp u.nd).2,nd,?_⟩
    intro s hs t ht eq
    exact na s (List.mem_reverse.mp hs) (eq.symm ▸ inside t ht)
  have path : (a.reverse ++ L).IsChain G.Adj := by
    apply (List.isChain_reverse.mpr
      ((List.isChain_cons.mp u.chain).2.imp (fun _ _ e => e.symm))).append chain
    rw [List.getLast?_reverse,hL]
    intro s hs t ht
    have eq : x = t := Option.some.inj ht
    rw [← eq]
    exact ((List.isChain_cons.mp u.chain).1 _ hs).symm
  apply ofList (L:=P) _ _ _ (by rw [start];exact u.stop) (by rw [stop];exact v.stop)
  · intro z hz dz
    rw [start,stop]
    simp only [P,List.mem_append,List.mem_reverse] at hz
    rcases hz with (a1|l)|b1
    · exact .inl (u.interior _ (List.mem_cons_of_mem _ a1) dz)
    · exact False.elim ((mem_sdiff.mp (qs (inside _ l))).2 dz)
    exact .inr (v.interior _ (List.mem_cons_of_mem _ b1) dz)
  · have ap := List.length_pos_iff.mpr nea
    have bp := List.length_pos_iff.mpr neb
    simp only [P,List.length_append,List.length_reverse];omega
  · refine List.nodup_append.mpr ⟨first,(List.nodup_cons.mp v.nd).2,?_⟩
    intro s hs t ht eq
    subst t
    rcases List.mem_append.mp hs with a1|l
    · exact List.disjoint_left.mp sep (List.mem_reverse.mp a1) ht
    exact nb s ht (inside _ l)
  · apply path.append (List.isChain_cons.mp v.chain).2
    have ne : L ≠ [] := by intro e; simp [e] at hL
    rw [List.getLast?_append_of_ne_nil _ ne,tL]
    intro s hs t ht
    have eq : y = s := Option.some.inj hs
    rw [← eq]
    exact (List.isChain_cons.mp v.chain).1 t ht
  · intro z hz
    simp only [P,List.mem_append,List.mem_reverse] at hz
    rcases hz with (a1|l)|b1
    · exact u.inside _ (List.mem_cons_of_mem _ a1)
    · exact (mem_sdiff.mp (qs (inside _ l))).1
    exact v.inside _ (List.mem_cons_of_mem _ b1)

omit [DecidableRel G.Adj] in
private theorem outerLink (nc : OddBlock.NoCut G S) (sd : D ⊆ S) (size : 2 ≤ #D)
    (qs : Q ⊆ S \ D) (big : 3 ≤ #Q)
    (paths : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y →
      ∃ P : List V, Route G Q x y P ∧ r ≤ P.length) :
    ∃ p, r ≤ p ∧ ∃ w, Ear G S D p w := by
  obtain ⟨i,ih⟩ := card_pos.mp (show 0 < #Q by omega)
  obtain ⟨j,jh⟩ := card_pos.mp (show 0 < #(Q.erase i) by rw [card_erase_of_mem ih];omega)
  obtain ⟨ne,jq⟩ := mem_erase.mp jh
  obtain ⟨a,b,u,v,dis⟩ := OddLinkage.two G nc sd size i j
    (mem_sdiff.mp (qs ih)).1 (mem_sdiff.mp (qs jq)).1 ne.symm
  obtain ⟨x,hx,L,ex,lq,la⟩ := trim u ih
  obtain ⟨y,hy,R,ey,rq,rb⟩ := trim v jq
  have sep : L.Disjoint R := List.disjoint_left.mpr fun z zl zr =>
    List.disjoint_left.mp dis (la (List.mem_cons_of_mem _ zl)) (rb (List.mem_cons_of_mem _ zr))
  have xy := List.disjoint_iff_ne.mp dis x (la (by simp)) y (rb (by simp))
  obtain ⟨P,hp,len⟩ := paths x hx y hy xy
  exact combine qs hx hy ex ey lq rq sep hp.nd hp.chain hp.inside len hp.head hp.stop

/-- A high-density subgraph outside the core gives one eligible ear.
This only needs minimum degree inside a minimal dense subgraph. -/
theorem earOfDensity (nc : OddBlock.NoCut G S) (sd : D ⊆ S) (size : 2 ≤ #D)
    {L : Finset V} (sub : L ⊆ S \ D) {q : ℕ} (pos : 0 < q) (rq : r ≤ q+2)
    (dense : q*(#L-1) < edges G L) :
    ∃ p, r ≤ p ∧ ∃ w, Ear G S D p w := by
  obtain ⟨Q,ql,big,δ,safe⟩ := extractDense pos dense
  apply outerLink nc sd size (ql.trans sub) big
  intro x hx y hy ne
  have hm : 0 < #((Q.erase x).erase y) := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,hy⟩),card_erase_of_mem hx]
    omega
  obtain ⟨a,ha⟩ := card_pos.mp hm
  obtain ⟨ay,t⟩ := mem_erase.mp ha
  obtain ⟨ax,aq⟩ := mem_erase.mp t
  obtain ⟨P,hp,n⟩ := prescribed (safe x hx y hy ne) hx hy ne ⟨a,aq,ax,ay⟩
    (r:=q+1) (fun a h _ _ => δ _ h)
  exact ⟨P,hp,by omega⟩

#print axioms Erdos556.OddLower.earOfDensity

def capTest (k l : ℕ) : Prop :=
  let d := min l (2*k-21)
  let m := 8*k+1-l
  (k+1)*(pairs d + peelCost l) + l*m + k*m + k*(l-(k+1)) <
    (k+1)*(k*l+1+peelCost d) + k*k

instance (k l : ℕ) : Decidable (capTest k l) := by unfold capTest; infer_instance

set_option maxHeartbeats 3000000 in
theorem test : ∀ i : Fin 23, ∀ j : Fin 44,
    17+2*j.val < 2*(30+i.val) → capTest (30+i.val) (17+2*j.val) := by
  decide +kernel

theorem price_mono {d n : ℕ} (le : d ≤ n) (big : 4 ≤ n) :
    pairs d + peelCost n ≤ pairs n + peelCost d := by
  induction n, big using Nat.le_induction with
  | base =>
    rcases show d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 by omega with rfl|rfl|rfl|rfl|rfl <;> decide
  | succ n hn ih =>
    by_cases eq : d = n+1
    · rw [eq]
    have p := ih (by omega)
    have step : pairs (n+1) = pairs n + n := by
      unfold pairs
      rw [Nat.add_sub_cancel,Nat.mul_sub,mul_one,Nat.add_mul,one_mul]
      have := Nat.mul_le_mul_left n (show 1 ≤ n by omega)
      rw [mul_one] at this
      omega
    rw [peelCost,step]; omega

def deficit (k r : ℕ) := k*(2*k+1-r)+1 - pairs (2*k+1-r)
def target (r : ℕ) := max 1 (r-2)

def numTest (k r : ℕ) : Prop :=
  let q := target r
  let w := k-q-1
  13*q + k < deficit k r ∧
  13*14+6*k+4*w < 14*w+2*deficit k r ∧
  13*(6*k+21)+6*k+4*w < (6*k+21)*w + 2*deficit k r

instance (k r : ℕ) : Decidable (numTest k r) := by unfold numTest; infer_instance

set_option maxHeartbeats 1500000 in
theorem test2 : ∀ i : Fin 23, ∀ j : Fin 20, numTest (30+i.val) (2+j.val) := by
  decide +kernel

theorem margin {m a : ℕ} (hk : 30 ≤ k) (up : k ≤ 52) (lo : 2 ≤ r) (hi : r ≤ 21)
    (ma : 14 ≤ m) (mb : m ≤ 6*k+21) (half : m ≤ 2*a+4) :
    13*m+6*k+2*a+2*(target r*a) < 2*(k*a)+2*deficit k r := by
  let w := k-target r-1
  have wz : w+target r+1 = k := by unfold w target; omega
  have h := test2 ⟨k-30,by omega⟩ ⟨r-2,by omega⟩
  simp only [show 30+(k-30)=k by omega,show 2+(r-2)=r by omega,numTest] at h
  obtain ⟨_,p,g⟩ := h
  change 13*14+6*k+4*w < 14*w+2*deficit k r at p
  change 13*(6*k+21)+6*k+4*w < (6*k+21)*w + 2*deficit k r at g
  have mid : 13*m+6*k+4*w < m*w+2*deficit k r := by
    by_cases bh : 13 ≤ w
    · have y := Nat.mul_le_mul_left (m-14) bh
      rw [Nat.sub_mul,Nat.sub_mul] at y
      have u := Nat.mul_le_mul_right w ma
      omega
    · have y := Nat.mul_le_mul_left (6*k+21-m) (show w ≤ 13 by omega)
      rw [Nat.sub_mul,Nat.sub_mul] at y
      have u := Nat.mul_le_mul_right w mb
      omega
  have x := Nat.mul_le_mul_right w half
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_comm a w] at x
  have z := congrArg (fun u => u*a) wz
  simp only [Nat.add_mul,one_mul] at z
  omega

/-- Exact singleton allowance, retaining the saving of k² compared
with charging every exterior vertex at the price k. -/
private theorem singleton {z a m : ℕ} (hm : 2*k ≤ m) (ha : z+a ≤ m) :
    a * min k z + k*k ≤ k*m := by
  have ha' : a + min k z ≤ m := by omega
  have h := Nat.mul_le_mul_left (min k z) ha'
  have h' := Nat.mul_le_mul_right (m-(k+min k z)) (show min k z ≤ k by omega)
  have h1 := congrArg (fun t => min k z * t)
    (Nat.sub_add_cancel (show k+min k z ≤ m by omega))
  have h2 := congrArg (fun t => k * t)
    (Nat.sub_add_cancel (show k+min k z ≤ m by omega))
  simp only [Nat.mul_add] at h h1 h2
  rw [Nat.mul_comm a]
  rw [Nat.mul_comm k (min k z)] at h2
  omega


theorem lowCost (hk : 30 ≤ k) (up : k ≤ 52) (ht : t ≤ 1)
    (cap : #S + k*t ≤ 8*k+1)
    (h : blockStrict G k t S) (hl : 17 ≤ l) (odd : l%2 = 1)
    (hu : l+1 ≤ 2*k) (hC : #C = l)
    (sub : C ⊆ S) (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2)) :
    ∃ D ⊆ C, ∃ r, #D+r = 2*k+1 ∧ 2 ≤ r ∧ r ≤ 21 ∧
      (∀ x ∈ D, #D+2 ≤ 2 * d G D x) ∧
      k * #(S \ C) + deficit k r ≤ OddGeneral.contacts G C (S \ C) + edges G (S \ C) + k := by
  let U := S \ C
  have card : #U+l = #S := by rw [← hC]; exact card_sdiff_add_card_eq_card sub
  obtain ⟨D,dc,δ,jj,aa⟩ := panDemands G h sub (by omega)
  have dl := (card_le_card dc).trans hC.le
  rw [hC] at jj aa
  have demand := Nat.mul_le_mul_left (k+1) jj
  have a := retainedSupport G (by omega) hC sub cycle avoid k
  have c := exceptionCost G (by omega) hC sub cycle avoid (by omega : l ≤ 2*k+1)
    (b:=l) (fun x _ => (card_le_card (filter_subset ..)).trans hC.le)
  have exc := Nat.mul_le_mul_left k c
  have counts_le : counts G C U 0 + counts G C U 1 ≤ #U := by
    unfold counts
    rw [← card_union_of_disjoint]
    · exact card_le_card (union_subset (filter_subset ..) (filter_subset ..))
    · rw [Finset.disjoint_left]
      intro x p q
      have v := (mem_filter.mp p).2
      have w := (mem_filter.mp q).2
      omega
  let m := 8*k+1-l
  have w := Nat.mul_le_mul_left k ht
  rw [mul_one] at w
  have um : #U + k*t ≤ m := by unfold m; omega
  have pay := Nat.mul_le_mul_left l um
  rw [Nat.mul_add] at pay
  have att := Nat.mul_le_mul_right (k*t) (show k+1 ≤ k+l by omega)
  rw [Nat.add_mul k l] at att
  have jm := singleton (k:=k) (show 2*k ≤ m-k*t by unfold m;omega)
    (counts_le.trans (by omega))
  rw [Nat.mul_sub] at jm
  have lower : 2*k ≤ #D+20 := by
    by_contra! bad
    let u := min l (2*k-21)
    have price := Nat.mul_le_mul_left (k+1)
      (price_mono (d:=#D) (n:=u) (by unfold u;omega) (by unfold u;omega))
    have t0 := test ⟨k-30,by omega⟩ ⟨(l-17)/2,by omega⟩
    simp only [show 30+(k-30)=k by omega,show 17+2*((l-17)/2)=l by omega] at t0
    have t1 := t0 (by omega)
    change (k+1)*(pairs u + peelCost l) + l*m + k*m + k*(l-(k+1)) <
      (k+1)*(k*l+1+peelCost u) + k*k at t1
    have owed := Nat.mul_le_mul_left k (show k*t ≤ m by omega)
    simp only [Nat.mul_add] at price demand t1
    unfold U at *
    omega
  let r := 2*k+1-#D
  have dr : #D+r = 2*k+1 := by unfold r;omega
  have fee : peelCost l ≤ peelCost #D + k * (l-#D) := by
    suffices ∀ i : ℕ, #D ≤ i → i ≤ l → peelCost i ≤ peelCost #D + k*(i-#D)
      from this l dl le_rfl
    intro i le
    induction i, le using Nat.le_induction with
    | base => simp
    | succ i hi ih =>
      intro small
      have := ih (by omega)
      rw [peelCost,show i+1-#D = i-#D+1 by omega,Nat.mul_add,mul_one]
      omega
  rw [← card,Nat.mul_add] at aa
  have kd := Nat.mul_le_mul_left k dl
  rw [Nat.mul_sub] at fee
  refine ⟨D,dc,r,dr,by omega,by omega,δ,?_⟩
  unfold deficit
  rw [show 2*k+1-r = #D by omega]
  have le := bound_edges G D
  have cost : pairs #D ≤ k * #D := by
    unfold pairs
    have b := Nat.mul_le_mul_left #D (show #D-1 ≤ 2*k by omega)
    rw [Nat.mul_left_comm,Nat.mul_comm #D k] at b
    omega
  unfold U at *
  omega

/-- Charge low ordinary contacts at scale (k+5)/3. A uniform charge 11/2 suffices up to k=52. -/
private theorem lowPay {a b r : ℕ} (hk : 30 ≤ k) (hu : l+1 ≤ 2*k)
    (small : a ≤ (l+2)/3) (ret : 2 ≤ a → b = r) :
    (k+5)*a ≤ (k+5)*(1 + if a+b ≤ k then k else 0) + 3*(a*(r+1)) := by
  by_cases weak : a+b ≤ k
  · rw [if_pos weak]
    have := Nat.mul_le_mul_left (k+5) (show a ≤ 1+k by omega)
    omega
  rw [if_neg weak,add_zero,mul_one]
  by_cases light : a ≤ 1
  · have := Nat.mul_le_mul_left (k+5) light
    omega
  have le := Nat.mul_le_mul_right a (show k+5 ≤ 3*(r+1) by have := ret (by omega); omega)
  rw [Nat.mul_assoc, Nat.mul_comm (r+1)] at le
  omega

theorem lows30 (hk : 30 ≤ k) (up : k ≤ 52) (hl : 17 ≤ l) (hu : l+1 ≤ 2*k) (hC : #C = l)
    (sub : C ⊆ S) (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    (weak : #(S.filter fun x => d G S x ≤ k) ≤ 1)
    {L : Finset V} (ls : L ⊆ S \ C) (low : ∀ x ∈ L, d G C x ≤ (l+2)/3) :
    2 * OddGeneral.contacts G C L ≤ 2*(#L + k) + 11*#(S \ C) := by
  let U := S \ C
  let R := retained G (d G C)
  have law (x : V) (hx : x ∈ L) :
      (k+5)*d G C x ≤ (k+5)*(1 + if d G S x ≤ k then k else 0) +
        3*(d G C x*(d R U x + 1)) := by
    rw [split_d G sub x]
    apply lowPay hk hu (low x hx)
    intro h
    change #(U.filter (G.Adj x)) = #(U.filter (R.Adj x))
    congr 1
    ext y
    rw [mem_filter,mem_filter]
    change _ ↔ (y ∈ U ∧ G.Adj x y ∧ 2 ≤ d G C x + d G C y)
    exact ⟨fun t => ⟨t.1,t.2,by omega⟩, fun t => ⟨t.1,t.2.1⟩⟩
  have a := sum_le_sum law
  simp only [sum_add_distrib,← mul_sum,← sum_filter,sum_const, smul_eq_mul,mul_one] at a
  have wt : #(L.filter fun x => d G S x ≤ k) ≤ 1 :=
    (card_le_card (filter_subset_filter _ (ls.trans sdiff_subset))).trans weak
  have wx := Nat.mul_le_mul_right k wt
  have raw : (∑ x ∈ L, d G C x * (d R U x + 1)) ≤ l * #U :=
    (sum_le_sum_of_subset_of_nonneg ls (fun _ _ _ => Nat.zero_le _)).trans
      (chargeAll G (by omega) hC sub cycle avoid)
  have factor : 6*l ≤ (k+5)*11 := by
    omega
  have fac := Nat.mul_le_mul_right #U factor
  rw [Nat.mul_assoc,Nat.mul_assoc] at fac
  have cash := Nat.mul_le_mul_left (k+5)
    (Nat.add_le_add_left (show #(L.filter fun x => d G S x ≤ k) * k ≤ k by omega) #L)
  apply Nat.le_of_mul_le_mul_left (c:=k+5) _ (by omega)
  rw [Nat.mul_add, Nat.mul_left_comm (k+5) 2, Nat.mul_left_comm (k+5) 2]
  unfold OddGeneral.contacts
  change 2 * ((k+5) * ∑ x ∈ L, d G C x) ≤
    2 * ((k+5)*(#L+k)) + (k+5)*(11*#U)
  omega

theorem exterior30 (hk : 30 ≤ k) (up : k ≤ 52) (lo : 2 ≤ r) (hi : r ≤ 21)
    (size : 2*k+2 ≤ #S) (cap : #S ≤ 8*k+1)
    (weak : #(S.filter fun x => d G S x ≤ k) ≤ 1)
    (hl : 17 ≤ l) (odd : l%2 = 1) (hu : l+1 ≤ 2*k) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    (dl : 2*k+1 ≤ l+r)
    (h : k * #(S \ C) + deficit k r ≤ OddGeneral.contacts G C (S \ C) + edges G (S \ C) + k) :
    ∃ L ⊆ S \ C, target r * (#L-1) < edges G L := by
  let U := S \ C
  let H := U.filter fun x => (l+2)/3 < d G C x
  let L := U \ H
  have hs : H ⊆ U := filter_subset ..
  have ls : L ⊆ U := sdiff_subset
  have card : #U+l = #S := by rw [← hC]; exact card_sdiff_add_card_eq_card sub
  have parts : #L + #H = #U := card_sdiff_add_card_eq_card hs
  by_cases small : #U ≤ 13
  · have test := test2 ⟨k-30,by omega⟩ ⟨r-2,by omega⟩
    simp only [show 30+(k-30)=k by omega,show 2+(r-2)=r by omega,numTest] at test
    have pay := test.1
    have le : OddGeneral.contacts G C U ≤ k * #U := by
      refine sumPair G (by omega) ?_
      intro x hx y hy ne
      exact (pair_cap G (by omega) hC sub cycle avoid x hx y hy ne).trans hu
    have q := Nat.mul_le_mul_left (target r) (show #U-1 ≤ 13 by omega)
    refine ⟨U,Subset.rfl,?_⟩
    unfold U at *
    omega
  obtain ⟨a,b,c⟩ := highs53 G hl odd hu hC sub cycle avoid weak hs
    (fun x hx => (mem_filter.mp hx).2)
  have d := lows30 hk up hl hu hC sub cycle avoid weak ls (by
    intro x hx
    obtain ⟨p,o⟩ := mem_sdiff.mp hx
    exact Nat.le_of_not_gt (fun e => o (mem_filter.mpr ⟨p,e⟩)))
  change 2 * #H ≤ #U+4 at a
  have num := margin (m:=#U) (a:=#L) hk up lo hi (by omega) (by omega) (by omega)
  have e : OddGeneral.contacts G C L + OddGeneral.contacts G C H =
      OddGeneral.contacts G C U := sum_sdiff hs
  have eq := congrArg (fun u => k*u) parts
  rw [Nat.mul_add] at eq
  refine ⟨L,ls,?_⟩
  have q := Nat.mul_le_mul_left (target r) (Nat.sub_le #L 1)
  change edges G U ≤ edges G L + #U at c
  unfold U at *
  omega

omit [DecidableRel G.Adj] in
theorem prefix30 (e : Least G S D r p v) (hp : 59 ≤ p) (hr : r ≤ 21)
    {i : ℕ} (lo : 21 ≤ i) (hi : i ≤ 40) {x : V} (hx : x ∈ D) (a : G.Adj (v i) x) :
    x = v 0 := by
  by_contra eq
  let w := fun t : ℕ => if t = i+1 then x else v t
  apply e.least i (by omega) (by omega) w
  refine ⟨by simpa [w] using e.start, by simpa [w] using hx,?_,?_,?_⟩
  · intro t a b
    simpa [w,show t ≠ i+1 by omega] using e.internal t a (by omega)
  · have no (t : ℕ) (ht : t ≤ i) : x ≠ v t := by
      by_cases h : t = 0
      · simpa [h] using eq
      exact fun q => (mem_sdiff.mp (e.internal _ (by omega) (by omega))).2 (q ▸ hx)
    intro a b ha hb h
    unfold w at h
    split_ifs at h
    · omega
    · exact False.elim (no b (by omega) h)
    · exact False.elim (no a (by omega) h.symm)
    exact e.inj _ _ (by omega) (by omega) h
  · intro t ht
    by_cases h : t = i
    · simpa [w,h] using a
    simpa [w,h,show t ≠ i+1 by omega] using e.edge t (by omega)

omit [DecidableRel G.Adj] in
theorem suffix30 (e : Least G S D r p v) (hp : 59 ≤ p) (hr : r ≤ 21)
    {i : ℕ} (lo : 20 ≤ i) (hi : i ≤ 39) {x : V} (hx : x ∈ D) (a : G.Adj (v i) x) :
    x = v (p+1) := by
  by_contra eq
  let w := fun t : ℕ => if t = 0 then x else v (i+t-1)
  apply e.least (p+1-i) (by omega) (by omega) w
  refine ⟨by simpa [w] using hx,?_,?_,?_,?_⟩
  · rw [show w (p+1-i+1) = v (p+1) by unfold w; split; omega; congr 1; omega]
    exact e.stop
  · intro j a b
    unfold w
    rw [if_neg (by omega)]
    exact e.internal _ (by omega) (by omega)
  · have no (t : ℕ) (ht : 1 ≤ t) (le : t ≤ p+1-i+1) : x ≠ v (i+t-1) := by
      by_cases h : i+t-1 = p+1
      · simpa [h] using eq
      exact fun q => (mem_sdiff.mp (e.internal _ (by omega) (by omega))).2 (q ▸ hx)
    intro j t hj ht h
    unfold w at h
    split_ifs at h
    · omega
    · exact False.elim (no t (by omega) ht h)
    · exact False.elim (no j (by omega) hj h.symm)
    · have := e.inj _ _ (by omega) (by omega) h; omega
  · intro j hj
    by_cases h : j = 0
    · simpa [w,h] using a.symm
    unfold w
    rw [if_neg h,if_neg (by omega),show i+(j+1)-1 = i+j-1+1 by omega]
    exact e.edge _ (by omega)

omit [DecidableRel G.Adj] in
theorem width30 (e : Least G S D r p v) (hp : 59 ≤ p) (hr : r ≤ 21)
    {i j : ℕ} (lo : 20 ≤ i) (hi : j ≤ 40) (gap : i+3 ≤ j)
    {x : V} (hx : x ∈ S) (a : G.Adj x (v i)) (b : G.Adj x (v j)) :
    x ∉ D → False := by
  intro out
  have fresh (t : ℕ) (ht : t ≤ p+1) : x ≠ v t := by
    rintro rfl
    have n : t ≠ 0 := by intro e0; rw [e0] at out; exact out e.start
    have m : t ≠ p+1 := by intro e1; rw [e1] at out; exact out e.stop
    by_cases near : i+2 ≤ t
    · exact e.bypass (i:=i) (j:=t) (b:=0) (by omega) (by omega) near
        (by decide) (by omega) (v 0) (fun _ => a.symm) (by simp)
    · exact e.bypass (i:=t) (j:=j) (b:=0) (by omega) (by omega) (by omega)
        (by decide) (by omega) (v 0) (fun _ => b) (by simp)
  exact e.bypass (i:=i) (j:=j) (b:=1) (by omega) (by omega) (by omega)
    (by decide) (by omega) x (by simp) (fun _ => ⟨mem_sdiff.mpr ⟨hx,out⟩,fresh,a.symm,b⟩)

theorem short30 (e : Least G S D r p v) (hk : 30 ≤ k) (hr : r ≤ 21)
    (sd : D ⊆ S) (count : #D+r = 2*k+1)
    (size : #S ≤ 8*k+1) (weak : #(S.filter fun x => d G S x ≤ k) ≤ 1) :
    p ≤ 2*k-2 := by
  by_contra! bad
  have hp : 59 ≤ p := by omega
  let I := Finset.Icc 20 40
  let T := I.image v
  have tiv : Set.InjOn v I := by
    intro i hi j hj eq
    obtain ⟨_,a⟩ := mem_Icc.mp hi
    obtain ⟨_,b⟩ := mem_Icc.mp hj
    exact e.inj _ _ (by omega) (by omega) eq
  have c : #T = 21 := by
    unfold T
    rw [card_image_of_injOn tiv]
    decide
  have sub : T ⊆ S := by
    intro x hx
    obtain ⟨i,h,rfl⟩ := mem_image.mp hx
    obtain ⟨a,b⟩ := mem_Icc.mp h
    exact (mem_sdiff.mp (e.internal i (by omega) (by omega))).1
  let P := (S \ D) ∪ {v 0,v (p+1)}
  have cost : #P ≤ 6*k+23 := by
    have cc := card_sdiff_add_card_eq_card sd
    have a := card_union_le (S \ D) ({v 0,v (p+1)} : Finset V)
    have b : #({v 0,v (p+1)} : Finset V) ≤ 2 := by
      by_cases eq : v 0 = v (p+1) <;> simp [eq]
    unfold P;omega
  have upper (x : V) (hx : x ∈ S) : d G T x ≤ (if x ∈ P then 3 else 0) := by
    let J := I.filter fun i => G.Adj x (v i)
    have eq : d G T x = #J := by
      unfold d N T
      rw [filter_image, card_image_of_injOn (tiv.mono (filter_subset ..))]
    rw [eq]
    by_cases xd : x ∈ D
    · have ends (i : ℕ) (hi : i ∈ J) :
          x ∈ P ∧ (i = 20 ∨ i = 40) := by
        obtain ⟨m,h⟩ := mem_filter.mp hi
        obtain ⟨lo,up⟩ := mem_Icc.mp m
        by_cases a : i ≤ 39
        · have xv := suffix30 e hp hr lo a xd h.symm
          refine ⟨mem_union_right _ (by simp [xv]),Or.inl ?_⟩
          by_contra n
          have y := prefix30 e hp hr (by omega) up xd h.symm
          have := e.inj _ _ le_rfl (by omega) (xv.symm.trans y)
          omega
        have y := prefix30 e hp hr (by omega) up xd h.symm
        exact ⟨mem_union_right _ (by simp [y]),Or.inr (by omega)⟩
      by_cases ne : J.Nonempty
      · obtain ⟨i,hi⟩ := ne
        rw [if_pos (ends _ hi).1]
        have sub : J ⊆ {20,40} := by
          intro j hj
          simpa only [mem_insert,mem_singleton] using (ends _ hj).2
        exact (card_le_card sub).trans (by decide)
      simp [not_nonempty_iff_eq_empty.mp ne]
    rw [if_pos (show x ∈ P from mem_union_left _ (mem_sdiff.mpr ⟨hx,xd⟩))]
    by_cases ne : J.Nonempty
    · obtain ⟨i,hi,m⟩ := exists_min_image J id ne
      obtain ⟨ui,a⟩ := mem_filter.mp hi
      have wi := (mem_Icc.mp ui).1
      have span : J ⊆ {i,i+1,i+2} := by
        intro j hj
        have le : i ≤ j := m j hj
        obtain ⟨uj,b⟩ := mem_filter.mp hj
        have wj := (mem_Icc.mp uj).2
        have n : ¬ i+3 ≤ j := fun g => width30 e hp hr wi wj g hx a b xd
        simp only [mem_insert,mem_singleton]
        omega
      exact (card_le_card span).trans (by simp)
    · simp [not_nonempty_iff_eq_empty.mp ne]
  have upper' := sum_le_sum upper
  rw [← sum_filter,sum_const,smul_eq_mul] at upper'
  have bound : #(S.filter fun x => x ∈ P) ≤ #P :=
    card_le_card (fun _ h => (mem_filter.mp h).2)
  have eq : (∑ x ∈ T, d G S x) = ∑ x ∈ S, d G T x := by
    simpa only [d,sum_const_nat,Nat.mul_one] using sum_cross_weighted G T S (fun _ => 1)
  let R := T.filter fun x => k < d G S x
  have sizeR : 20 ≤ #R := by
    have le := (card_le_card (filter_subset_filter (fun x => d G S x ≤ k) sub)).trans weak
    have split := card_filter_add_card_filter_not (s:=T) (fun x => d G S x ≤ k)
    simp only [not_le] at split
    unfold R
    omega
  have lower : #R*(k+1) ≤ ∑ x ∈ T, d G S x := by
    calc
      _ = ∑ _ ∈ R, (k+1) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ R, d G S x := sum_le_sum (fun x hx => show k+1 ≤ d G S x from (mem_filter.mp hx).2)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => Nat.zero_le _)
  have := Nat.mul_le_mul_right (k+1) sizeR
  omega

theorem force30 (hk : 30 ≤ k) (up : k ≤ 52) {t : ℕ} (ht : t ≤ 1)
    (size : 2*k+2 ≤ #S) (cap : #S + k*t ≤ 8*k+1)
    (h : blockStrict G k t S) (weak : #(S.filter fun x => d G S x ≤ k) ≤ 1)
    (nc : OddBlock.NoCut G S)
    (long : ∃ j, 17 ≤ j ∧ j%2 = 1 ∧ Occurs G S j) :
    Occurs G S (2*k+1) := by
  by_contra avoid
  obtain ⟨l,hl,hi,odd,c,missing⟩ := seed17 G (by omega) (by omega) ht h long avoid
  obtain ⟨f,fi,fm,fe⟩ := c
  let C := univ.image f
  have sub : C ⊆ S := by
    intro x hx; obtain ⟨i,_,rfl⟩ := mem_image.mp hx; exact fm _
  have hC : #C = l := by simp [C,card_image_of_injective _ fi]
  have cycle : Occurs G C l := ⟨f,fi,fun i => mem_image_of_mem _ (mem_univ i),fe⟩
  have hu : l+1 ≤ 2*k := by omega
  obtain ⟨D,dc,r,count,lo,hi,δ,credit⟩ := lowCost hk up ht cap h hl odd hu hC sub cycle missing
  have sd := dc.trans sub
  have dr := (card_le_card dc).trans hC.le
  obtain ⟨L,ls,pay⟩ := exterior30 hk up lo hi size (by omega) weak hl odd hu hC sub cycle
    missing (by omega) credit
  have out : L ⊆ S \ D := by
    intro x hx
    obtain ⟨a,b⟩ := mem_sdiff.mp (ls hx)
    exact mem_sdiff.mpr ⟨a,fun d => b (dc d)⟩
  obtain ⟨p,v,e⟩ := minimize (earOfDensity nc sd (by omega) out (r:=r)
    (by unfold target;omega) (by unfold target;omega) pay)
  have ep := e.eligible
  have short := short30 e hk hi sd count (by omega) weak
  have len : 2*k+1-p+p = 2*k+1 := by omega
  apply avoid
  rw [← len]
  exact close e.toEar sd (by omega) δ (by omega) (by omega)

/-- No strict optimum, or indeed any strict induced subset of the
allowed order, contains an odd cycle in a target-avoiding graph. -/
theorem strictNoOdd30 {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {H : Finset V} {k : ℕ} (hk : 30 ≤ k) (upper : k ≤ 52) (size : #H ≤ 8*k+1)
    (st : strict G k H) (avoid : ¬ Occurs G H (2*k+1)) : ¬ OddBlock.OddIn G H := by
  intro odd
  obtain ⟨S,t,sub,large,up,attached,ht,h,w,o,nc⟩ :=
    OddBlock.extract G size (by omega) st odd avoid
  have cap : #S + k*t ≤ 8*k+1 := by
    rcases show t = 0 ∨ t = 1 by omega with e|e
    · simpa [e]
    · have := attached e
      rw [e,mul_one]; omega
  have seed := OddLong.long G (by omega) w o nc
  obtain ⟨f,fi,fm,fe⟩ := force30 hk upper ht large cap h w nc seed
  exact avoid ⟨f,fi,fun i => sub (fm i),fe⟩

/-- Exact three-colour odd bound through the intermediate range. -/
theorem ramsey_odd30 (n : ℕ) (hn : 61 ≤ n) (odd : n%2 = 1) :
    RamseyCycle n (4*n-3) := by
  by_cases high : 107 ≤ n
  · exact OddAggregate.ramsey_odd53 n high odd
  intro c
  let k := n/2
  have hk : 30 ≤ k := by unfold k;omega
  have up : k ≤ 52 := by unfold k;omega
  have eq : 4*n-3 = 8*k+1 := by unfold k;omega
  by_contra no
  have avoid : ¬ HasMonoCycle c (2*k+1) := by
    rw [show 2*k+1 = n by unfold k;omega]
    exact no
  have noOdd (j : Color) (H : Finset (Vertex (4*n-3)))
      (st : strict (c.colourGraph j) k H) : ¬ OddBlock.OddIn (c.colourGraph j) H := by
    have lim : #H ≤ 4*n-3 := (card_le_univ _).trans (by simp)
    apply strictNoOdd30 _ hk up (by omega) st
    rintro ⟨f,fi,_,fe⟩
    exact avoid ⟨f,j,fun _ _ e => fi e,fun i => (fe i).2⟩
  obtain ⟨T⟩ := OddAggregate.packOfNoOdd c (by omega) eq avoid noOdd
  exact T.impossible16 (by omega) eq avoid

#print axioms Erdos556.OddLower.lowCost
#print axioms Erdos556.OddLower.exterior30
#print axioms Erdos556.OddLower.strictNoOdd30
#print axioms Erdos556.OddLower.ramsey_odd30
end Erdos556.OddLower
