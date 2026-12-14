import Erdos556.SevenAlt

/-! The book of exactly two triangles in minimum degree six.
We work in the exterior of a designated diamond; no exhaustive
search or auxiliary extremal bound is required. -/

namespace Erdos556.SevenAlt
open Finset SimpleGraph

variable {α : Type} {G : SimpleGraph α}

private theorem forbid (seven : ¬Ring G 7) {a b c d e g h : α}
    (nd : [a,b,c,d,e,g,h].Nodup)
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (de : G.Adj d e)
    (eg : G.Adj e g) (gh : G.Adj g h) (ha : G.Adj h a) : False := by
  apply seven
  let f : Fin 7 → α := [a,b,c,d,e,g,h].get
  refine ⟨f,List.nodup_iff_injective_get.mp nd,?_⟩
  simp only [Fin.forall_fin_succ]
  exact ⟨ab,bc,cd,de,eg,gh,ha,fun i => Fin.elim0 i⟩

variable [Fintype α] [DecidableRel G.Adj]

structure PairFrame (G : SimpleGraph α) [DecidableRel G.Adj] where
  a : α
  b : α
  c : α
  d : α
  ab : G.Adj a b
  ac : G.Adj a c
  ad : G.Adj a d
  bc : G.Adj b c
  bd : G.Adj b d
  cd : c ≠ d
  open_edge : ¬G.Adj c d
  small : Fintype.card α ≤ 25
  deg : SixMin G
  seven : ¬Ring G 7
  cap : ∀ u v, G.Adj u v → #(univ.filter fun z => G.Adj u z ∧ G.Adj v z) ≤ 2

namespace PairFrame
variable (P : PairFrame G)

private def swap : PairFrame G :=
  ⟨P.b,P.a,P.c,P.d,P.ab.symm,P.bc,P.bd,P.ac,P.ad,P.cd,P.open_edge,P.small,P.deg,P.seven,P.cap⟩

private def flip : PairFrame G :=
  ⟨P.a,P.b,P.d,P.c,P.ab,P.ad,P.ac,P.bd,P.bc,P.cd.symm,fun h => P.open_edge h.symm,
    P.small,P.deg,P.seven,P.cap⟩

private def Outside (x : α) := x ≠ P.a ∧ x ≠ P.b ∧ x ≠ P.c ∧ x ≠ P.d
variable [DecidableEq α]
private instance : DecidablePred P.Outside := fun x => by unfold Outside; infer_instance
private def H := univ.filter P.Outside
private def N (x : α) := P.H.filter (G.Adj x)

private theorem outside {x : α} : x ∈ P.H ↔ P.Outside x := by simp [H]
private theorem mem {x y : α} : y ∈ P.N x ↔ y ∈ P.H ∧ G.Adj x y := mem_filter

omit [DecidableEq α] in
private theorem original : [P.a,P.b,P.c,P.d].Nodup := by
  simp [P.ab.ne,P.ac.ne,P.ad.ne,P.bc.ne,P.bd.ne,P.cd]

private theorem swapH : P.swap.H = P.H := by ext x; rw [P.swap.outside,P.outside]; unfold Outside; simp only [swap]; tauto
private theorem flipH : P.flip.H = P.H := by ext x; rw [P.flip.outside,P.outside]; unfold Outside; simp only [flip]; tauto
private theorem swapN (x) : P.swap.N x = P.N x := by simp only [N,P.swapH]
private theorem flipN (x) : P.flip.N x = P.N x := by simp only [N,P.flipH]

private theorem reach2 {x y z} (mx : x ∈ P.H) (my : y ∈ P.H) (mz : z ∈ P.H)
    (ax : G.Adj P.a x) (cy : G.Adj P.c y) (xy : x ≠ y)
    (xz : G.Adj x z) (yz : G.Adj y z) : False := by
  apply forbid P.seven _ ax xz yz.symm cy.symm P.bc.symm P.bd P.ad.symm
  have := P.original
  have := xz.ne
  have := yz.ne
  simp only [P.outside,Outside,List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at *
  grind

private theorem tips2 {x y z} (mx : x ∈ P.H) (my : y ∈ P.H) (mz : z ∈ P.H)
    (cx : G.Adj P.c x) (dy : G.Adj P.d y) (xy : x ≠ y)
    (xz : G.Adj x z) (yz : G.Adj y z) : False := by
  apply forbid P.seven _ cx xz yz.symm dy.symm P.bd.symm P.ab.symm P.ac
  have := P.original
  have := xz.ne
  have := yz.ne
  simp only [P.outside,Outside,List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at *
  grind

private theorem reach3 {x y z w} (mx : x ∈ P.H) (my : y ∈ P.H)
    (mz : z ∈ P.H) (mw : w ∈ P.H)
    (ax : G.Adj P.a x) (cy : G.Adj P.c y) (nd : [x,z,w,y].Nodup)
    (xz : G.Adj x z) (zw : G.Adj z w) (yw : G.Adj y w) : False := by
  apply forbid P.seven _ ax xz zw yw.symm cy.symm P.bc.symm P.ab.symm
  have := P.original
  simp only [P.outside,Outside,List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at *
  grind

private theorem centers3 {x y z w} (mx : x ∈ P.H) (my : y ∈ P.H)
    (mz : z ∈ P.H) (mw : w ∈ P.H)
    (ax : G.Adj P.a x) (by' : G.Adj P.b y) (nd : [x,z,w,y].Nodup)
    (xz : G.Adj x z) (zw : G.Adj z w) (yw : G.Adj y w) : False := by
  apply forbid P.seven _ ax xz zw yw.symm by'.symm P.bc P.ac.symm
  have := P.original
  simp only [P.outside,Outside,List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at *
  grind

private theorem centers4 {x y z w t} (mx : x ∈ P.H) (my : y ∈ P.H)
    (mz : z ∈ P.H) (mw : w ∈ P.H) (mt : t ∈ P.H)
    (ax : G.Adj P.a x) (by' : G.Adj P.b y) (nd : [x,z,t,w,y].Nodup)
    (xz : G.Adj x z) (zt : G.Adj z t) (wt : G.Adj w t) (yw : G.Adj y w) : False := by
  apply forbid P.seven _ ax xz zt wt.symm yw.symm by'.symm P.ab.symm
  have := P.original
  simp only [P.outside,Outside,List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at *
  grind

private def Axis (x : α) := G.Adj P.a x ∨ G.Adj P.b x
private def Tip (x : α) := G.Adj P.c x ∨ G.Adj P.d x
private def Free (x : α) := ¬P.Axis x ∧ ¬P.Tip x

private theorem cross2 {x y z} (mx : x ∈ P.H) (my : y ∈ P.H) (mz : z ∈ P.H)
    (ax : P.Axis x) (cy : P.Tip y) (xy : x ≠ y)
    (xz : G.Adj x z) (yz : G.Adj y z) : False := by
  rcases ax with a|a <;> rcases cy with b|b
  · exact P.reach2 mx my mz a b xy xz yz
  · exact P.flip.reach2 (P.flipH.symm ▸ mx) (P.flipH.symm ▸ my) (P.flipH.symm ▸ mz) a b xy xz yz
  · exact P.swap.reach2 (P.swapH.symm ▸ mx) (P.swapH.symm ▸ my) (P.swapH.symm ▸ mz) a b xy xz yz
  have h : P.swap.flip.H = P.H := P.swap.flipH.trans P.swapH
  exact P.swap.flip.reach2 (h.symm ▸ mx) (h.symm ▸ my) (h.symm ▸ mz) a b xy xz yz

private theorem cross3 {x y z w} (mx : x ∈ P.H) (my : y ∈ P.H)
    (mz : z ∈ P.H) (mw : w ∈ P.H)
    (ax : P.Axis x) (cy : P.Tip y) (nd : [x,z,w,y].Nodup)
    (xz : G.Adj x z) (zw : G.Adj z w) (yw : G.Adj y w) : False := by
  rcases ax with a|a <;> rcases cy with b|b
  · exact P.reach3 mx my mz mw a b nd xz zw yw
  · exact P.flip.reach3 (P.flipH.symm ▸ mx) (P.flipH.symm ▸ my) (P.flipH.symm ▸ mz)
      (P.flipH.symm ▸ mw) a b nd xz zw yw
  · exact P.swap.reach3 (P.swapH.symm ▸ mx) (P.swapH.symm ▸ my) (P.swapH.symm ▸ mz)
      (P.swapH.symm ▸ mw) a b nd xz zw yw
  have h : P.swap.flip.H = P.H := P.swap.flipH.trans P.swapH
  exact P.swap.flip.reach3 (h.symm ▸ mx) (h.symm ▸ my) (h.symm ▸ mz)
    (h.symm ▸ mw) a b nd xz zw yw

private theorem size : #P.H ≤ 21 := by
  have eq : P.H = univ \ [P.a,P.b,P.c,P.d].toFinset := by
    ext
    simp [P.outside,Outside]
  rw [eq,card_sdiff_of_subset (subset_univ _),List.toFinset_card_of_nodup P.original,card_univ]
  have := P.small
  simp
  omega

private theorem bound (x : α) (L : List α) (cover :
    ∀ y, G.Adj x y → y ∉ P.H → y ∈ L) : 6 ≤ #(P.N x) + L.length := by
  have sub : univ.filter (G.Adj x) ⊆ P.N x ∪ L.toFinset := by
    intro y hy
    have xy := (mem_filter.mp hy).2
    by_cases h : y ∈ P.H
    · exact mem_union_left _ (P.mem.mpr ⟨h,xy⟩)
    exact mem_union_right _ (List.mem_toFinset.mpr (cover y xy h))
  exact (P.deg x).trans ((card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (List.toFinset_card_le L) _)))

private theorem threeA : 3 ≤ #(P.N P.a) := by
  have h := P.bound P.a [P.b,P.c,P.d] (by
    intro y e n
    have := e.ne
    simp [P.outside,Outside] at n ⊢
    grind)
  simp only [List.length_cons,List.length_nil] at h
  omega

private theorem fourC : 4 ≤ #(P.N P.c) := by
  have h := P.bound P.c [P.a,P.b] (by
    intro y e n
    have := e.ne
    have : y ≠ P.d := fun r => P.open_edge (r ▸ e)
    simp [P.outside,Outside] at n ⊢
    grind)
  simp only [List.length_cons,List.length_nil] at h
  omega

private theorem apart {x} (m : x ∈ P.H) (ax : G.Adj P.a x) (bx : G.Adj P.b x) : False := by
  have two := P.cap _ _ P.ab
  obtain ⟨_,_,xc,xd⟩ := P.outside.mp m
  exact not_lt.mpr two (two_lt_card.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,ax,bx⟩,
    P.c,mem_filter.mpr ⟨mem_univ _,P.ac,P.bc⟩,P.d,mem_filter.mpr ⟨mem_univ _,P.ad,P.bd⟩,
    xc,xd,P.cd⟩)

private theorem centralSize : 6 ≤ #(P.N P.a ∪ P.N P.b) := by
  have sep : Disjoint (P.N P.a) (P.N P.b) := Finset.disjoint_left.mpr
    (fun _ h k => P.apart (P.mem.mp h).1 (P.mem.mp h).2 (P.mem.mp k).2)
  have hb := P.swap.threeA
  rw [P.swapN] at hb
  rw [card_union_of_disjoint sep]
  exact Nat.add_le_add P.threeA hb

private theorem threeN {x} (m : x ∈ P.H) : 3 ≤ #(P.N x) := by
  have h : ∃ u, ∀ y, G.Adj x y → y ∉ P.H → y ∈ [u,P.c,P.d] := by
    by_cases a : G.Adj P.a x
    · refine ⟨P.a,?_⟩
      intro y e n
      have f : y ≠ P.b := fun eq => P.apart m a (eq ▸ e.symm)
      simp [P.outside,Outside] at n ⊢
      grind
    refine ⟨P.b,?_⟩
    intro y e n
    have f : y ≠ P.a := fun eq => a (eq ▸ e.symm)
    simp [P.outside,Outside] at n ⊢
    grind
  obtain ⟨u,h⟩ := h
  have := P.bound x _ h
  simp only [List.length_cons,List.length_nil] at this
  omega

private theorem fiveA {x} (m : x ∈ P.H) (a : G.Adj P.a x) (free : ¬P.Tip x) :
    5 ≤ #(P.N x) := by
  have h := P.bound x [P.a] (by
    intro y e n
    have f : y ≠ P.b := fun eq => P.apart m a (eq ▸ e.symm)
    have g : y ≠ P.c := fun eq => free (.inl (eq ▸ e.symm))
    have j : y ≠ P.d := fun eq => free (.inr (eq ▸ e.symm))
    simp [P.outside,Outside] at n ⊢
    grind)
  simp only [List.length_cons,List.length_nil] at h
  omega

private theorem fiveTip {x} (a : ¬P.Axis x) (d : ¬G.Adj P.d x) : 5 ≤ #(P.N x) := by
  have h := P.bound x [P.c] (by
    intro y e n
    have f : y ≠ P.a := fun eq => a (.inl (eq ▸ e.symm))
    have g : y ≠ P.b := fun eq => a (.inr (eq ▸ e.symm))
    have j : y ≠ P.d := fun eq => d (eq ▸ e.symm)
    simp [P.outside,Outside] at n ⊢
    grind)
  simp only [List.length_cons,List.length_nil] at h
  omega

private theorem fourTip {x} (a : ¬P.Axis x) : 4 ≤ #(P.N x) := by
  have h := P.bound x [P.c,P.d] (by
    intro y e n
    have f : y ≠ P.a := fun eq => a (.inl (eq ▸ e.symm))
    have g : y ≠ P.b := fun eq => a (.inr (eq ▸ e.symm))
    simp [P.outside,Outside] at n ⊢
    grind)
  simp only [List.length_cons,List.length_nil] at h
  omega

private theorem capacity {S : Finset α}
    (F : α → Finset α) (inc : ∀ x ∈ S, F x ⊆ P.H)
    (sep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Disjoint (F x) (F y))
    (R : Finset α) (sub : R ⊆ P.H) (far : ∀ x ∈ S, Disjoint (F x) R) :
    (∑ x ∈ S, #(F x)) + #R ≤ 21 := by
  have pw : (↑S : Set α).PairwiseDisjoint F := fun _ a _ b e => sep _ a _ b e
  have disj : Disjoint (S.biUnion F) R := by
    apply Finset.disjoint_left.mpr
    intro z m n
    obtain ⟨x,hx,a⟩ := mem_biUnion.mp m
    exact Finset.disjoint_left.mp (far x hx) a n
  have h := (card_le_card (union_subset (biUnion_subset.mpr inc) sub)).trans P.size
  rw [card_union_of_disjoint disj,card_biUnion pw] at h
  exact h

private instance : DecidablePred P.Axis := fun x => by unfold Axis; infer_instance
private instance : DecidablePred P.Tip := fun x => by unfold Tip; infer_instance

private def pure (u : α) := (P.N u).filter fun x => ¬P.Axis x
private def halo := P.H.filter fun z =>
  ∃ y ∈ P.H, ¬P.Axis y ∧ P.Tip y ∧ G.Adj y z

private theorem flipPure (u) : P.flip.pure u = P.pure u := by
  unfold pure
  rw [P.flipN]
  rfl

private theorem flipHalo : P.flip.halo = P.halo := by
  ext x
  simp only [halo,mem_filter,P.flipH]
  simp only [Tip,Axis,flip]
  simp only [or_comm (a:=G.Adj P.d _)]

private theorem pure_mem {x u} :
    x ∈ P.pure u ↔ (x ∈ P.H ∧ G.Adj u x) ∧ ¬P.Axis x := by simp [pure,P.mem]

private theorem mixed : #(P.N P.a ∩ P.N P.c) ≤ 1 := by
  by_contra! big
  obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp big
  simp only [mem_inter,P.mem,P.outside,Outside] at hx hy
  exact not_lt.mpr (P.cap _ _ P.ac) (two_lt_card.mpr
    ⟨x,mem_filter.mpr ⟨mem_univ _,hx.1.2,hx.2.2⟩,
    y,mem_filter.mpr ⟨mem_univ _,hy.1.2,hy.2.2⟩,
    P.b,mem_filter.mpr ⟨mem_univ _,P.ab,P.bc.symm⟩,xy,hx.1.1.2.1,hy.1.1.2.1⟩)

private theorem pure_cost : 4 ≤ #(P.pure P.c) + #(P.N P.a ∩ P.N P.c) +
    #(P.N P.b ∩ P.N P.c) := by
  have sub : P.N P.c ⊆ P.pure P.c ∪ (P.N P.a ∩ P.N P.c) ∪ (P.N P.b ∩ P.N P.c) := by
    intro x hx
    by_cases h : P.Axis x
    · rcases h with a|b
      · exact mem_union_left _ (mem_union_right _
          (mem_inter.mpr ⟨P.mem.mpr ⟨(P.mem.mp hx).1,a⟩,hx⟩))
      exact mem_union_right _ (mem_inter.mpr ⟨P.mem.mpr ⟨(P.mem.mp hx).1,b⟩,hx⟩)
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx,h⟩))
  exact P.fourC.trans ((card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _)))

private theorem mixed' : #(P.N P.b ∩ P.N P.c) ≤ 1 := by
  have h := P.swap.mixed
  rw [P.swapN,P.swapN] at h
  exact h

private theorem twoPure : 2 ≤ #(P.pure P.c) := by
  have := P.mixed
  have := P.mixed'
  have := P.pure_cost
  omega

private theorem haloInc {x} (h : x ∈ P.H) (n : ¬P.Axis x) (t : P.Tip x) :
    P.N x ⊆ P.halo := by
  intro z m
  obtain ⟨o,xz⟩ := P.mem.mp m
  exact mem_filter.mpr ⟨o,x,h,n,t,xz⟩

private theorem haloDisj {x y} (cx : x ∈ P.pure P.c) (dy : y ∈ P.pure P.d)
    (ne : x ≠ y) : Disjoint (P.N x) (P.N y) := by
  obtain ⟨⟨mx,a⟩,_⟩ := P.pure_mem.mp cx
  obtain ⟨⟨my,b⟩,_⟩ := P.pure_mem.mp dy
  apply Finset.disjoint_left.mpr
  intro z hz h
  exact P.tips2 mx my (P.mem.mp hz).1 a b ne (P.mem.mp hz).2 (P.mem.mp h).2

private theorem threeD (sub : P.pure P.c ⊆ P.pure P.d) : 3 ≤ #(P.pure P.d) := by
  by_contra! small
  have cs := (card_le_card sub).trans small.le
  have a : 0 < #(P.N P.a ∩ P.N P.c) := by
    have := P.mixed'
    have := P.pure_cost
    have := card_le_card sub
    omega
  have b : 0 < #(P.N P.b ∩ P.N P.d) := by
    have m := P.flip.mixed
    have p := P.flip.pure_cost
    simp only [P.flipN,P.flipPure,show P.flip.a = P.a from rfl,
      show P.flip.b = P.b from rfl,show P.flip.c = P.d from rfl] at m p
    omega
  obtain ⟨x,hx⟩ := card_pos.mp a
  obtain ⟨y,hy⟩ := card_pos.mp b
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < #(P.pure P.c) by have := P.twoPure;omega)
  obtain ⟨⟨mz,cz⟩,nz⟩ := P.pure_mem.mp hz
  have dz := (P.pure_mem.mp (sub hz)).1.2
  simp only [mem_inter,P.mem] at hx hy
  have mx := hx.1.1
  have my := hy.1.1
  have xy : x ≠ y := fun e => P.apart mx hx.1.2 (e.symm ▸ hy.1.2)
  have xz : x ≠ z := fun e => nz (.inl (e ▸ hx.1.2))
  have yz : y ≠ z := fun e => nz (.inr (e ▸ hy.1.2))
  apply forbid P.seven _ hx.1.2 hx.2.2.symm cz dz.symm hy.2.2 hy.1.2.symm P.ab.symm
  have := P.original
  simp only [P.outside,Outside] at mx my mz
  simp
  grind

private theorem overlap (sub : P.pure P.c ⊆ P.pure P.d) : 10 ≤ #P.halo := by
  obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp P.twoPure
  obtain ⟨z,hz,nz⟩ := exists_mem_notMem_of_card_lt_card
    ((show #({x,y} : Finset α) ≤ 2 from card_le_two).trans_lt (P.threeD sub))
  simp at nz
  have d := P.haloDisj hy hz (Ne.symm nz.2)
  have d' : Disjoint (P.N x) (P.N y ∪ P.N z) :=
    Finset.disjoint_union_right.mpr ⟨P.haloDisj hx (sub hy) xy,P.haloDisj hx hz (Ne.symm nz.1)⟩
  obtain ⟨⟨a,b⟩,ax⟩ := P.pure_mem.mp hx
  obtain ⟨⟨c,d1⟩,ay⟩ := P.pure_mem.mp hy
  obtain ⟨⟨e,f⟩,az⟩ := P.pure_mem.mp hz
  have size := card_le_card (union_subset (P.haloInc a ax (.inl b))
    (union_subset (P.haloInc c ay (.inl d1)) (P.haloInc e az (.inr f))))
  rw [card_union_of_disjoint d',card_union_of_disjoint d] at size
  have := P.fourTip ax
  have := P.fourTip ay
  have := P.fourTip az
  omega

private theorem tenHalo : 10 ≤ #P.halo := by
  by_cases cd : P.pure P.c ⊆ P.pure P.d
  · exact P.overlap cd
  by_cases dc : P.pure P.d ⊆ P.pure P.c
  · rw [← P.flipHalo]
    apply P.flip.overlap
    rw [P.flipPure,P.flipPure]
    exact dc
  obtain ⟨x,hx,nx⟩ := not_subset.mp cd
  obtain ⟨y,hy,ny⟩ := not_subset.mp dc
  have ne : x ≠ y := fun e => nx (e.symm ▸ hy)
  have d := P.haloDisj hx hy ne
  obtain ⟨⟨mx,cx⟩,ax⟩ := P.pure_mem.mp hx
  obtain ⟨⟨my,dy⟩,ay⟩ := P.pure_mem.mp hy
  have size := card_le_card (union_subset (P.haloInc mx ax (.inl cx))
    (P.haloInc my ay (.inr dy)))
  rw [card_union_of_disjoint d] at size
  have l := P.fiveTip ax (fun e => nx (P.pure_mem.mpr ⟨⟨mx,e⟩,ax⟩))
  have u := P.flip.fiveTip (x:=y) ay (fun e => ny (P.pure_mem.mpr ⟨⟨my,e⟩,ay⟩))
  rw [P.flipN] at u
  omega

private def side (x : α) := (P.N x).filter (G.Adj P.b)

private def child (x y : α) := (P.N y).erase x

private theorem childCost {x y} (h : 5 ≤ #(P.N y)) : 4 ≤ #(P.child x y) := by
  unfold child
  by_cases m : x ∈ P.N y
  · rw [card_erase_of_mem m]; omega
  rw [erase_eq_of_notMem m]; omega

private theorem childSub (x y) : P.child x y ⊆ P.H :=
  (erase_subset _ _).trans (filter_subset _ _)

omit [Fintype α] [DecidableRel G.Adj] [DecidableEq α] in
private theorem another {S : Finset α} (size : 3 ≤ #S) (y : α) :
    ∃ z ∈ S, z ≠ y := by
  obtain ⟨z,hz,nz⟩ := exists_mem_notMem_of_card_lt_card
    (show #({y} : Finset α) < #S by rw [card_singleton]; omega)
  exact ⟨z,hz,fun e => nz (mem_singleton.mpr e)⟩

/-- If a center-marked vertex has no free neighbor, and has any
tip-marked neighbor, its entire exterior neighborhood is marked only
with the very same tip. -/
private theorem allTips {x y} (mx : x ∈ P.H)
    (tight : ∀ z ∈ P.N x, P.Axis z ∨ P.Tip z) (my : y ∈ P.N x) (cy : G.Adj P.c y)
    (z) (mz : z ∈ P.N x) : ¬P.Axis z ∧ G.Adj P.c z ∧ ¬G.Adj P.d z := by
  have other (w) (mw : w ∈ P.N x) (ne : w ≠ y) :
      ¬P.Axis w ∧ G.Adj P.c w ∧ ¬G.Adj P.d w := by
    obtain ⟨oh,xy⟩ := P.mem.mp my
    obtain ⟨wh,xw⟩ := P.mem.mp mw
    have h : ¬P.Axis w := fun a => P.cross2 wh oh mx a (.inl cy) ne xw.symm xy.symm
    have d : ¬G.Adj P.d w := fun b => P.tips2 oh wh mx cy b ne.symm xy.symm xw.symm
    exact ⟨h,((tight w mw).resolve_left h).resolve_right d,d⟩
  by_cases ne : z = y
  · subst z
    obtain ⟨w,mw,n⟩ := another (P.threeN mx) y
    have cw := (other w mw n).2.1
    obtain ⟨wh,xw⟩ := P.mem.mp mw
    obtain ⟨yh,xy⟩ := P.mem.mp my
    refine ⟨fun a => P.cross2 yh wh mx a (.inl cw) n.symm xy.symm xw.symm,cy,?_⟩
    exact fun d => P.tips2 wh yh mx cw d n xw.symm xy.symm
  exact other z mz ne

private theorem tipCost {x} (mx : x ∈ P.H) (ax : G.Adj P.a x)
    (tip : ∀ y ∈ P.N x, ¬P.Axis y ∧ G.Adj P.c y ∧ ¬G.Adj P.d y) : False := by
  have clean : ¬G.Adj P.c x := by
    intro cx
    have sub : P.N x ⊆ univ.filter fun z => G.Adj P.c z ∧ G.Adj x z := by
      intro z hz
      exact mem_filter.mpr ⟨mem_univ _,(tip z hz).2.1,(P.mem.mp hz).2⟩
    have h := (P.threeN mx).trans ((card_le_card sub).trans (P.cap _ _ cx))
    omega
  have size : 4 ≤ #(P.N x) := by
    have h := P.bound x [P.a,P.d] (by
      intro y e n
      have f : y ≠ P.b := fun eq => P.apart mx ax (eq ▸ e.symm)
      have g : y ≠ P.c := fun eq => clean (eq ▸ e.symm)
      simp [P.outside,Outside] at n ⊢
      grind)
    simp only [List.length_cons,List.length_nil] at h
    omega
  have sideCost (y) (my : y ∈ P.N x) : 4 ≤ #(P.child x y) :=
    P.childCost (P.fiveTip (tip y my).1 (tip y my).2.2)
  have disj (y) (my : y ∈ P.N x) (z) (mz : z ∈ P.N x) (e : y ≠ z) :
      Disjoint (P.child x y) (P.child x z) := by
    apply Finset.disjoint_left.mpr
    intro w mw nw
    obtain ⟨wx,mw⟩ := mem_erase.mp mw
    obtain ⟨wh,yw⟩ := P.mem.mp mw
    have zw := (P.mem.mp (mem_erase.mp nw).2).2
    obtain ⟨yh,xy⟩ := P.mem.mp my
    obtain ⟨zh,xz⟩ := P.mem.mp mz
    apply P.reach3 mx zh yh wh ax (tip z mz).2.1 _ xy yw zw
    have := xy.ne
    have := xz.ne
    have := yw.ne
    have := zw.ne
    simp
    grind
  have far (y) (my : y ∈ P.N x) : Disjoint (P.child x y) (P.N P.a ∪ P.N P.b) := by
    apply Finset.disjoint_left.mpr
    intro w mw nw
    obtain ⟨wx,mw⟩ := mem_erase.mp mw
    obtain ⟨wh,yw⟩ := P.mem.mp mw
    have a : P.Axis w := (mem_union.mp nw).imp
      (fun h => (P.mem.mp h).2) (fun h => (P.mem.mp h).2)
    obtain ⟨z,mz,zy⟩ := another (P.threeN mx) y
    obtain ⟨yh,xy⟩ := P.mem.mp my
    obtain ⟨zh,xz⟩ := P.mem.mp mz
    have wz : w ≠ z := fun eq => (tip z mz).1 (eq ▸ a)
    apply P.cross3 wh zh yh mx a (.inl (tip z mz).2.1) _ yw.symm xy.symm xz.symm
    have := yw.ne
    have := xy.ne
    have := xz.ne
    simp
    grind
  have hi := P.capacity (P.child x) (fun y _ => P.childSub x y) disj (P.N P.a ∪ P.N P.b)
    (union_subset (filter_subset _ _) (filter_subset _ _)) far
  have lo := sum_le_sum sideCost
  rw [sum_const,Nat.nsmul_eq_mul] at lo
  have := P.centralSize
  omega

private theorem sideAll {x} (m : x ∈ P.N P.a)
    (tight : ∀ z ∈ P.N x, P.Axis z ∨ P.Tip z) :
    ∀ z ∈ P.N x, P.Axis z ∧ ¬P.Tip z := by
  obtain ⟨mx,ax⟩ := P.mem.mp m
  intro y my
  have nt : ¬P.Tip y := by
    rintro (cy|dy)
    · exact P.tipCost mx ax (P.allTips mx tight my cy)
    have mx' : x ∈ P.flip.H := P.flipH.symm ▸ mx
    have ty : y ∈ P.flip.N x := by rw [P.flipN]; exact my
    have t (z) (mz : z ∈ P.flip.N x) : P.flip.Axis z ∨ P.flip.Tip z := by
      rw [P.flipN] at mz
      rcases tight z mz with a|b
      · exact .inl a
      exact .inr (Or.symm b)
    exact P.flip.tipCost mx' ax (P.flip.allTips mx' t ty dy)
  exact ⟨(tight _ my).resolve_right nt,nt⟩

private theorem side_mem {x y} : y ∈ P.side x ↔ (y ∈ P.H ∧ G.Adj x y) ∧ G.Adj P.b y := by
  simp [side,P.mem]

private theorem side_big {x} (m : x ∈ P.N P.a) (axis : ∀ y ∈ P.N x, P.Axis y) :
    3 ≤ #(P.side x) := by
  obtain ⟨mx,ax⟩ := P.mem.mp m
  let C := univ.filter (fun z => G.Adj P.a z ∧ G.Adj x z)
  have sub : univ.filter (G.Adj x) ⊆ insert P.a (C ∪ P.side x) := by
    intro y my
    have e := (mem_filter.mp my).2
    by_cases eq : y = P.a
    · exact mem_insert.mpr (.inl eq)
    by_cases a : G.Adj P.a y
    · exact mem_insert.mpr (.inr (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,a,e⟩)))
    have o : y ∈ P.H := P.outside.mpr ⟨eq,fun h => P.apart mx ax (h ▸ e.symm),
      fun h => a (h.symm ▸ P.ac),fun h => a (h.symm ▸ P.ad)⟩
    exact mem_insert.mpr (.inr (mem_union_right _ (P.side_mem.mpr
      ⟨⟨o,e⟩,(axis _ (P.mem.mpr ⟨o,e⟩)).resolve_left a⟩)))
  have hi := (P.deg x).trans ((card_le_card sub).trans (card_insert_le _ _))
  have lo := card_union_le C (P.side x)
  have co : #C ≤ 2 := P.cap _ _ ax
  omega

private theorem side_apart {x y} (m : y ∈ P.side x) : y ∉ P.N P.a := by
  obtain ⟨⟨my,_⟩,by'⟩ := P.side_mem.mp m
  exact fun h => P.apart my (P.mem.mp h).2 by'

private theorem sideDisjoint {x} : Disjoint (P.N P.a) (P.side x) :=
  Finset.disjoint_left.mpr fun _ h m => P.side_apart m h

private theorem childSeparate {x y z} (mx : x ∈ P.N P.a) (my : y ∈ P.side x)
    (mz : z ∈ P.side x) (yz : y ≠ z) : Disjoint (P.child x y) (P.child x z) := by
  apply Finset.disjoint_left.mpr
  intro w mw nw
  obtain ⟨wx,mw⟩ := mem_erase.mp mw
  obtain ⟨wh,yw⟩ := P.mem.mp mw
  have zw := (P.mem.mp (mem_erase.mp nw).2).2
  obtain ⟨xh,ax⟩ := P.mem.mp mx
  obtain ⟨⟨yh,xy⟩,_⟩ := P.side_mem.mp my
  obtain ⟨⟨zh,xz⟩,bz⟩ := P.side_mem.mp mz
  apply P.centers3 xh zh yh wh ax bz _ xy yw zw
  have := xy.ne
  have := xz.ne
  have := yw.ne
  have := zw.ne
  simp
  grind

private theorem childNoA {x y w} (mx : x ∈ P.N P.a)
    (size : 3 ≤ #(P.side x)) (my : y ∈ P.side x) (mw : w ∈ P.child x y) :
    w ∉ P.N P.a := by
  intro aw
  obtain ⟨z,mz,zy⟩ := another size y
  obtain ⟨wx,mw⟩ := mem_erase.mp mw
  obtain ⟨wh,yw⟩ := P.mem.mp mw
  have wz : w ≠ z := fun e => P.side_apart mz (e ▸ aw)
  obtain ⟨⟨yh,xy⟩,_⟩ := P.side_mem.mp my
  obtain ⟨⟨zh,xz⟩,bz⟩ := P.side_mem.mp mz
  apply P.centers3 wh zh yh (P.mem.mp mx).1 (P.mem.mp aw).2 bz _ yw.symm xy.symm xz.symm
  have := xy.ne
  have := xz.ne
  have := yw.ne
  simp
  grind

private theorem sideSep {x u} (mx : x ∈ P.N P.a)
    (size : 3 ≤ #(P.side x)) (mu : u ∈ P.N P.a) (xu : x ≠ u) :
    Disjoint (P.side x) (P.side u) := by
  apply Finset.disjoint_left.mpr
  intro y my ny
  obtain ⟨⟨uh,uy⟩,_⟩ := P.side_mem.mp ny
  exact P.childNoA mx size my (mem_erase.mpr ⟨xu.symm,P.mem.mpr ⟨(P.mem.mp mu).1,uy.symm⟩⟩) mu

private theorem childNoSide {x y u} (mx : x ∈ P.N P.a)
    (size : 3 ≤ #(P.side x)) (my : y ∈ P.side x)
    (mu : u ∈ P.N P.a) (xu : x ≠ u) : Disjoint (P.child x y) (P.side u) := by
  apply Finset.disjoint_left.mpr
  intro w mw nw
  obtain ⟨z,mz,zy⟩ := another size y
  obtain ⟨wx,mw⟩ := mem_erase.mp mw
  have yw := (P.mem.mp mw).2
  have wz : w ≠ z := fun e => Finset.disjoint_left.mp (P.sideSep mx size mu xu)
    (e.symm ▸ mz) nw
  have uy : u ≠ y := fun e => P.side_apart my (e ▸ mu)
  have uz : u ≠ z := fun e => P.side_apart mz (e ▸ mu)
  obtain ⟨⟨yh,xy⟩,_⟩ := P.side_mem.mp my
  obtain ⟨⟨zh,xz⟩,bz⟩ := P.side_mem.mp mz
  obtain ⟨⟨wh,uw⟩,_⟩ := P.side_mem.mp nw
  apply P.centers4 (P.mem.mp mu).1 zh wh (P.mem.mp mx).1 yh (P.mem.mp mu).2
    bz _ uw yw.symm xy xz.symm
  have := xy.ne
  have := xz.ne
  have := yw.ne
  have := uw.ne
  simp
  grind

private theorem pureDisj :
    Disjoint (P.pure P.c) (P.N P.a) ∧ ∀ x, Disjoint (P.pure P.c) (P.side x) := by
  refine ⟨Finset.disjoint_left.mpr ?_,fun x => Finset.disjoint_left.mpr ?_⟩
  · intro y m n
    exact (P.pure_mem.mp m).2 (.inl (P.mem.mp n).2)
  intro y m n
  exact (P.pure_mem.mp m).2 (.inr (P.side_mem.mp n).2)

private theorem childNoPure {x y} (mx : x ∈ P.N P.a)
    (my : y ∈ P.side x) : Disjoint (P.child x y) (P.pure P.c) := by
  apply Finset.disjoint_left.mpr
  intro w hw mw
  obtain ⟨wx,hw⟩ := mem_erase.mp hw
  obtain ⟨⟨wh,cw⟩,_⟩ := P.pure_mem.mp mw
  obtain ⟨xh,ax⟩ := P.mem.mp mx
  obtain ⟨⟨yh,xy⟩,_⟩ := P.side_mem.mp my
  exact P.reach2 xh wh yh ax cw wx.symm xy (P.mem.mp hw).2.symm

private theorem active :
    ∃ x ∈ P.N P.a, ∃ z ∈ P.N x, P.Free z := by
  by_contra no
  have strict (x) (mx : x ∈ P.N P.a) (z) (mz : z ∈ P.N x) :
      P.Axis z ∧ ¬P.Tip z := by
    apply P.sideAll mx _ z mz
    intro y my
    by_cases a : P.Axis y
    · exact .inl a
    exact .inr (by_contra fun nt => no ⟨x,mx,y,my,a,nt⟩)
  have size (x) (mx : x ∈ P.N P.a) : 3 ≤ #(P.side x) :=
    P.side_big mx (fun z mz => (strict x mx z mz).1)
  obtain ⟨x,mx,u,mu,v,mv,xu,xv,uv⟩ := two_lt_card.mp P.threeA
  let R := P.pure P.c ∪ (P.N P.a ∪ (P.side u ∪ P.side v))
  have sub : R ⊆ P.H := by
    have s (x) : P.side x ⊆ P.H := (filter_subset _ _).trans (filter_subset _ _)
    exact union_subset ((filter_subset _ _).trans (filter_subset _ _))
      (union_subset (filter_subset _ _) (union_subset (s u) (s v)))
  have rl : 11 ≤ #R := by
    have a : Disjoint (P.pure P.c) (P.N P.a ∪ (P.side u ∪ P.side v)) :=
      Finset.disjoint_union_right.mpr ⟨P.pureDisj.1,
        Finset.disjoint_union_right.mpr ⟨P.pureDisj.2 _,P.pureDisj.2 _⟩⟩
    have b : Disjoint (P.N P.a) (P.side u ∪ P.side v) :=
      Finset.disjoint_union_right.mpr ⟨P.sideDisjoint,P.sideDisjoint⟩
    unfold R
    rw [card_union_of_disjoint a,card_union_of_disjoint b,
      card_union_of_disjoint (P.sideSep mu (size u mu) mv uv)]
    exact Nat.add_le_add P.twoPure
      (Nat.add_le_add P.threeA (Nat.add_le_add (size u mu) (size v mv)))
  have sx := size x mx
  have far (y) (my : y ∈ P.side x) : Disjoint (P.child x y) R :=
    Finset.disjoint_union_right.mpr ⟨P.childNoPure mx my,Finset.disjoint_union_right.mpr
      ⟨Finset.disjoint_left.mpr (fun _ h => P.childNoA mx sx my h),
        Finset.disjoint_union_right.mpr ⟨P.childNoSide mx sx my mu xu,P.childNoSide mx sx my mv xv⟩⟩⟩
  have cost (y) (my : y ∈ P.side x) : 4 ≤ #(P.child x y) := by
    obtain ⟨⟨yh,xy⟩,by'⟩ := P.side_mem.mp my
    have h := P.swap.fiveA (P.swapH.symm ▸ yh) by' (strict x mx y (P.mem.mpr ⟨yh,xy⟩)).2
    rw [P.swapN] at h
    exact P.childCost h
  have hi := P.capacity (P.child x) (fun y _ => P.childSub x y)
    (fun _ my _ mz ne => P.childSeparate mx my mz ne) R sub far
  have lo := sum_le_sum cost
  rw [sum_const,Nat.nsmul_eq_mul] at lo
  omega

/-- Keep an active blank vertex and its exterior neighbours other
than the representative that selected it. -/
private def sector (x z : α) := insert z (P.child x z)

private theorem sectorCost {x z} (mx : x ∈ P.H) (m : z ∈ P.N x) (f : P.Free z) :
    P.sector x z ⊆ P.H ∧ 6 ≤ #(P.sector x z) := by
  obtain ⟨mz,xz⟩ := P.mem.mp m
  have h := P.bound z [] (by
    intro y e n
    have a : y ≠ P.a := fun eq => f.1 (.inl (eq ▸ e.symm))
    have b : y ≠ P.b := fun eq => f.1 (.inr (eq ▸ e.symm))
    have c : y ≠ P.c := fun eq => f.2 (.inl (eq ▸ e.symm))
    have d : y ≠ P.d := fun eq => f.2 (.inr (eq ▸ e.symm))
    exact (n (P.outside.mpr ⟨a,b,c,d⟩)).elim)
  have n : z ∉ P.child x z := fun hz => (P.mem.mp (mem_erase.mp hz).2).2.ne rfl
  refine ⟨insert_subset_iff.mpr ⟨mz,P.childSub x z⟩,?_⟩
  unfold sector
  rw [card_insert_of_notMem n,child,card_erase_of_mem (P.mem.mpr ⟨mx,xz.symm⟩)]
  simp only [List.length_nil] at h
  omega

private theorem sectorSep {x y z w} (mx : x ∈ P.N P.a) (my : y ∈ P.N P.b)
    (mz : z ∈ P.N x) (mw : w ∈ P.N y) (fz : P.Free z) (fw : P.Free w) (zw : z ≠ w) :
    Disjoint (P.sector x z) (P.sector y w) := by
  obtain ⟨xh,ax⟩ := P.mem.mp mx
  obtain ⟨yh,by'⟩ := P.mem.mp my
  obtain ⟨zh,xz⟩ := P.mem.mp mz
  obtain ⟨wh,yw⟩ := P.mem.mp mw
  have xy : x ≠ y := fun e => P.apart xh ax (e.symm ▸ by')
  have xw : x ≠ w := fun e => fw.1 (.inl (e ▸ ax))
  have yz : y ≠ z := fun e => fz.1 (.inr (e ▸ by'))
  have bad (e : G.Adj z w) := P.centers3 xh yh zh wh ax by'
    (by have := xz.ne;have := yw.ne; simp; grind) xz e yw
  apply Finset.disjoint_left.mpr
  intro t mt nt
  rcases mem_insert.mp mt with rfl|m
  · rcases mem_insert.mp nt with e|n
    · exact zw e
    exact bad (P.mem.mp (mem_erase.mp n).2).2.symm
  obtain ⟨tx,h⟩ := mem_erase.mp m
  obtain ⟨th,zt⟩ := P.mem.mp h
  rcases mem_insert.mp nt with rfl|n
  · exact bad zt
  obtain ⟨ty,k⟩ := mem_erase.mp n
  have wt := (P.mem.mp k).2
  apply P.centers4 xh yh zh wh th ax by' _ xz zt wt yw
  have := zt.ne
  have := wt.ne
  have := xz.ne
  have := yw.ne
  simp
  grind

private theorem clearHalo {x z} (mx : x ∈ P.H) (a : P.Axis x) (mz : z ∈ P.N x)
    (fz : P.Free z) : Disjoint (P.sector x z) P.halo := by
  apply Finset.disjoint_left.mpr
  intro t mt ht
  obtain ⟨th,y,my,n,cy,yt⟩ := mem_filter.mp ht
  obtain ⟨zh,xz⟩ := P.mem.mp mz
  have xy : x ≠ y := fun e => n (e ▸ a)
  rcases mem_insert.mp mt with rfl|m
  · exact P.cross2 mx my zh a cy xy xz yt
  obtain ⟨tx,h⟩ := mem_erase.mp m
  have zt := (P.mem.mp h).2
  have yz : y ≠ z := fun e => fz.2 (e ▸ cy)
  apply P.cross3 mx my zh th a cy _ xz zt yt
  have := xz.ne
  have := zt.ne
  have := yt.ne
  simp
  grind

private theorem coincide {x y z w} (mx : x ∈ P.N P.a) (my : y ∈ P.N P.b)
    (mz : z ∈ P.N x) (mw : w ∈ P.N y) (fz : P.Free z) (fw : P.Free w) : z = w := by
  by_contra ne
  have ds := P.sectorSep mx my mz mw fz fw ne
  obtain ⟨sx,cx⟩ := P.sectorCost (P.mem.mp mx).1 mz fz
  obtain ⟨sy,cy⟩ := P.sectorCost (P.mem.mp my).1 mw fw
  have tx := P.clearHalo (P.mem.mp mx).1 (.inl (P.mem.mp mx).2) mz fz
  have ty := P.clearHalo (P.mem.mp my).1 (.inr (P.mem.mp my).2) mw fw
  have d := Finset.disjoint_union_left.mpr ⟨tx,ty⟩
  have hh : P.halo ⊆ P.H := filter_subset _ _
  have g := (card_le_card (union_subset (union_subset sx sy) hh)).trans P.size
  rw [card_union_of_disjoint d,card_union_of_disjoint ds] at g
  have := P.tenHalo
  omega

/-- If both centers can reach the same free vertex and no other
one, every other exterior neighbor of the selected representative
must meet the opposite center. -/
private theorem shared {x y z} (mx : x ∈ P.N P.a) (my : y ∈ P.N P.b)
    (mz : z ∈ P.N x) (nz : z ∈ P.N y) (fz : P.Free z) :
    4 ≤ #(P.side x) := by
  obtain ⟨xh,ax⟩ := P.mem.mp mx
  obtain ⟨yh,by'⟩ := P.mem.mp my
  obtain ⟨zh,xz⟩ := P.mem.mp mz
  have yz := (P.mem.mp nz).2
  have xy : x ≠ y := fun e => P.apart xh ax (e.symm ▸ by')
  have nt : ¬P.Tip x := fun t => P.cross2 yh xh zh (.inr by') t xy.symm yz xz
  have big := P.fiveA xh ax nt
  have sub : (P.N x).erase z ⊆ P.side x := by
    intro t ht
    obtain ⟨tz,k⟩ := mem_erase.mp ht
    obtain ⟨th,xt⟩ := P.mem.mp k
    apply P.side_mem.mpr
    refine ⟨⟨th,xt⟩,?_⟩
    by_cases ty : t = y
    · exact ty.symm ▸ by'
    have nd : [t,x,z,y].Nodup := by
      have := xt.ne
      have := xz.ne
      have := yz.ne
      simp; grind
    have n : ¬G.Adj P.a t :=
      fun e => P.centers3 th yh xh zh e by' nd xt.symm xz yz
    have nc : ¬P.Tip t := by
      intro c
      apply P.cross3 yh th zh xh (.inr by') c _ yz xz.symm xt.symm
      simp at nd ⊢
      grind
    by_contra b
    have free : P.Free t := ⟨fun e => e.elim n b,nc⟩
    exact tz (P.coincide (P.mem.mpr ⟨xh,ax⟩) (P.mem.mpr ⟨yh,by'⟩) k nz free fz)
  have h := card_le_card sub
  rw [card_erase_of_mem mz] at h
  omega

include P in
private theorem solve : False := by
  obtain ⟨x,mx,z,mz,fz⟩ := P.active
  obtain ⟨y,my,w,mw,fw⟩ := P.swap.active
  rw [P.swapN] at my mw
  have wfree : P.Free w := ⟨fun h => fw.1 (Or.symm h),fw.2⟩
  have zw := P.coincide mx my mz mw fz wfree
  subst w
  have large := P.shared mx my mz mw fz
  have r := P.swap.shared (x:=y) (y:=x) (z:=z) (by rw [P.swapN]; exact my)
    (by rw [P.swapN]; exact mx) (by rw [P.swapN]; exact mw) (by rw [P.swapN]; exact mz) fw
  have subset : P.swap.side y ⊆ P.N P.a := by
    intro a ha
    obtain ⟨⟨ah,_⟩,aa⟩ := P.swap.side_mem.mp ha
    exact P.mem.mpr ⟨P.swapH ▸ ah,aa⟩
  have count := r.trans (card_le_card subset)
  have sx : 3 ≤ #(P.side x) := by omega
  have cost (t) (mt : t ∈ P.side x) : 4 ≤ #(P.child x t) := by
    obtain ⟨u,mu,ut⟩ := another sx t
    obtain ⟨⟨th,xt⟩,bt⟩ := P.side_mem.mp mt
    obtain ⟨⟨uh,xu⟩,bu⟩ := P.side_mem.mp mu
    have h : ¬P.Tip t := fun a => P.cross2 uh th (P.mem.mp mx).1 (.inr bu) a ut xu.symm xt.symm
    have k := P.swap.fiveA (P.swapH.symm ▸ th) bt h
    rw [P.swapN] at k
    exact P.childCost k
  let R := P.pure P.c ∪ P.N P.a
  have sub : R ⊆ P.H :=
    union_subset ((filter_subset _ _).trans (filter_subset _ _)) (filter_subset _ _)
  have size : 6 ≤ #R := by
    unfold R
    rw [card_union_of_disjoint P.pureDisj.1]
    exact Nat.add_le_add P.twoPure count
  have far (t) (mt : t ∈ P.side x) : Disjoint (P.child x t) R :=
    Finset.disjoint_union_right.mpr ⟨P.childNoPure mx mt,
      Finset.disjoint_left.mpr (fun _ a => P.childNoA mx sx mt a)⟩
  have hi := P.capacity (P.child x) (fun t _ => P.childSub x t)
    (fun _ a _ b ne => P.childSeparate mx a b ne) R sub far
  have lo := sum_le_sum cost
  rw [sum_const,Nat.nsmul_eq_mul] at lo
  omega

end PairFrame

/-- A book of size two cannot occur either; this isolates the
minimum-six obstruction completely from the order-twelve reduction. -/
theorem no_two_book (small : Fintype.card α ≤ 25) (deg : SixMin G)
    (seven : ¬ Ring G 7) (no : ¬Nonempty (Quad G))
    (cap : ∀ u v, G.Adj u v → #(univ.filter fun z => G.Adj u z ∧ G.Adj v z) ≤ 2) :
    ¬ Diamond G := by
  classical
  rintro ⟨a,b,c,d,ab,ac,bc,ad,bd,cd⟩
  have open_edge : ¬G.Adj c d := by
    intro edge
    let f : Fin 4 → α := [a,b,c,d].get
    apply no
    refine ⟨⟨f,?_⟩⟩
    intro i j ne
    fin_cases i <;> fin_cases j
    all_goals first
      | exact (ne rfl).elim
      | exact ab
      | exact ac
      | exact ad
      | exact bc
      | exact bd
      | exact edge
      | exact ab.symm
      | exact ac.symm
      | exact ad.symm
      | exact bc.symm
      | exact bd.symm
      | exact edge.symm
  let P : PairFrame G := ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,open_edge,small,deg,seven,cap⟩
  exact P.solve

#print axioms no_two_book
end Erdos556.SevenAlt
