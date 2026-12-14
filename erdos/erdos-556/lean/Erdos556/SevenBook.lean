import Erdos556.SevenAlt

namespace Erdos556.SevenAlt
open Finset SimpleGraph
variable {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]

/-- An edge with three selected common neighbours, in a K4-free graph. -/
structure Book (G : SimpleGraph α) where
  a : α
  b : α
  tip : Finset α
  n : #tip = 3
  ab : G.Adj a b
  la : ∀ i ∈ tip, G.Adj a i
  lb : ∀ i ∈ tip, G.Adj b i
  no : ¬ Nonempty (Quad G)
  seven : ¬ Ring G 7

namespace Book
variable (P : Book G) {i j x y z : α}
def hub := ({P.a,P.b} : Finset α)
def H := univ \ (P.tip ∪ P.hub)
def tips (x : α) := P.tip.filter (G.Adj x)
def hubs (x : α) := P.hub.filter (G.Adj x)
def nbr (x : α) := P.H.filter (G.Adj x)
def closed (x : α) := insert x (P.nbr x)
def paid (x : α) := if 2 ≤ #(P.tips x) then P.closed x else P.nbr x
def mixed (x : α) : Prop := 1 ≤ #(P.tips x) ∧ 2 ≤ #(P.tips x) + #(P.hubs x)
def pure (i x : α) : Prop := x ∈ P.H ∧ G.Adj x i ∧ #(P.tips x) + #(P.hubs x) ≤ 1

omit [Fintype α] [DecidableEq α] [DecidableRel G.Adj] in
private theorem cycle {a b c d e f g : α}
    (no : ¬Ring G 7) (nd : [a,b,c,d,e,f,g].Nodup)
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (de : G.Adj d e)
    (ef : G.Adj e f) (fg : G.Adj f g) (ga : G.Adj g a) : False := by
  apply no
  let p : Fin 7 → α := [a,b,c,d,e,f,g].get
  refine ⟨p,List.nodup_iff_injective_get.mp nd,?_⟩
  simp only [Fin.forall_fin_succ]
  exact ⟨ab,bc,cd,de,ef,fg,ga,fun i => Fin.elim0 i⟩

omit [Fintype α] [DecidableEq α] [DecidableRel G.Adj] in
theorem anti (hi : i ∈ P.tip) (aj : G.Adj P.a j) (bj : G.Adj P.b j) : ¬ G.Adj i j := by
  intro ij
  apply P.no
  refine ⟨⟨[P.a,P.b,i,j].get,?_⟩⟩
  intro s t ne
  fin_cases s <;> fin_cases t <;> first
    | exact (ne rfl).elim
    | exact P.ab
    | exact P.ab.symm
    | exact P.la _ hi
    | exact P.lb _ hi
    | exact (P.la _ hi).symm
    | exact (P.lb _ hi).symm
    | exact aj
    | exact bj
    | exact aj.symm
    | exact bj.symm
    | exact ij
    | exact ij.symm

omit [Fintype α] [DecidableRel G.Adj] in
theorem sep : Disjoint P.tip P.hub := by
  apply Finset.disjoint_left.mpr
  intro i hi hm
  have := (P.la _ hi).ne
  have := (P.lb _ hi).ne
  simp [hub] at hm;grind

omit [DecidableRel G.Adj] in
theorem budget (small : Fintype.card α ≤ 25) : #P.H ≤ 20 := by
  unfold H
  rw [card_sdiff_of_subset (subset_univ _),card_union_of_disjoint P.sep,P.n,card_univ,
    show #P.hub = 2 by simp [hub,P.ab.ne]]
  omega

omit [DecidableRel G.Adj] in
theorem apart (hx : x ∈ P.H) : x ∉ P.tip ∧ x ≠ P.a ∧ x ≠ P.b := by
  simp [H,hub] at hx;exact ⟨hx.2.2,hx.1,hx.2.1⟩

theorem deg (d : SixMin G) (x : α) : 6 ≤ #(P.nbr x) + (#(P.tips x) + #(P.hubs x)) := by
  have sub : univ.filter (G.Adj x) ⊆ P.nbr x ∪ (P.tips x ∪ P.hubs x) := by
    intro y hy
    obtain ⟨_,xy⟩ := mem_filter.mp hy
    simp [nbr,tips,hubs,H,xy];tauto
  exact (d x).trans ((card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add_left (card_union_le ..) _)))

theorem tip_degree (d : SixMin G) (hi : i ∈ P.tip) : 4 ≤ #(P.nbr i) := by
  have n : P.tips i = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨tj,ij⟩ := mem_filter.mp hj
    exact P.anti hi (P.la _ tj) (P.lb _ tj) ij
  have h := P.deg d i
  have l : #(P.hubs i) ≤ 2 := (card_filter_le _ _).trans (by simp [hub,P.ab.ne])
  rw [n,card_empty] at h
  omega

omit [Fintype α] in
theorem one_hub (hit : 1 ≤ #(P.tips x)) : #(P.hubs x) ≤ 1 := by
  obtain ⟨i,hi⟩ := card_pos.mp hit
  obtain ⟨it,xi⟩ := mem_filter.mp hi
  have h := mt (fun hh : G.Adj x P.a ∧ G.Adj x P.b =>
    P.anti it hh.1.symm hh.2.symm xi.symm) (id : ¬False)
  apply card_le_one.mpr
  intro u hu v hv
  simp [hubs,hub] at hu hv
  grind

omit [Fintype α] [DecidableEq α] in
theorem tips_le (x : α) : #(P.tips x) ≤ 3 := (card_filter_le ..).trans P.n.le

theorem paid_size (x : α) :
    #(P.paid x) = #(P.nbr x) + if 2 ≤ #(P.tips x) then 1 else 0 := by
  unfold paid
  split
  · rw [closed,card_insert_of_notMem (by simp [nbr])]
  · simp

end Book
end Erdos556.SevenAlt
namespace Erdos556.SevenAlt.Book
open Finset
variable {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
variable (P : Book G) {i j x y z : α}

omit [DecidableRel G.Adj] in
theorem diff_edge (hx : x ∈ P.H) (hy : y ∈ P.H)
    (hi : i ∈ P.tip) (hj : j ∈ P.tip) (ij : i ≠ j)
    (xi : G.Adj x i) (yj : G.Adj y j) : ¬G.Adj x y := by
  intro xy
  obtain ⟨v,hv,out⟩ := exists_mem_notMem_of_card_lt_card
    (show #({i,j} : Finset α) < #P.tip by simp [ij,P.n])
  simp at out
  have := P.apart hx
  have := P.apart hy
  have := P.ab.ne
  have := (P.la _ hi).ne
  have := (P.lb _ hi).ne
  have := (P.la _ hj).ne
  have := (P.lb _ hj).ne
  have := (P.la _ hv).ne
  have := (P.lb _ hv).ne
  have := xy.ne
  apply cycle P.seven _ xi (P.la _ hi).symm (P.la _ hv) (P.lb _ hv).symm
    (P.lb _ hj) yj.symm xy.symm
  simp;grind (splits := 60)

theorem diff_open (hx : x ∈ P.H) (hy : y ∈ P.H) (xy : x ≠ y)
    (hi : i ∈ P.tip) (hj : j ∈ P.tip ∪ P.hub) (ij : i ≠ j)
    (xi : G.Adj x i) (yj : G.Adj y j) : Disjoint (P.nbr x) (P.nbr y) := by
  apply disjoint_left.mpr
  intro z hz h
  obtain ⟨hz,xz⟩ := mem_filter.mp hz
  have yz := (mem_filter.mp h).2
  have := P.apart hx
  have := P.apart hy
  have := P.apart hz
  have := P.ab.ne
  have := (P.la _ hi).ne
  have := (P.lb _ hi).ne
  have := xz.ne
  have := yz.ne
  rcases mem_union.mp hj with tj|cj
  · have := (P.la _ tj).ne
    have := (P.lb _ tj).ne
    apply cycle P.seven _ xi (P.la _ hi).symm P.ab (P.lb _ tj) yj.symm yz xz.symm
    simp;grind (splits := 60)
  obtain ⟨v,hv,out⟩ := exists_mem_notMem_of_card_lt_card
    (show #({i} : Finset α) < #P.tip by simp [P.n])
  simp at out
  have := (P.la _ hv).ne
  have := (P.lb _ hv).ne
  simp [hub] at cj
  rcases cj with rfl|rfl
  · apply cycle P.seven _ xi (P.lb _ hi).symm (P.lb _ hv) (P.la _ hv).symm yj.symm yz xz.symm
    simp;grind (splits := 60)
  · apply cycle P.seven _ xi (P.la _ hi).symm (P.la _ hv) (P.lb _ hv).symm yj.symm yz xz.symm
    simp;grind (splits := 60)

theorem diff_closed (hx : x ∈ P.H) (hy : y ∈ P.H) (xy : x ≠ y)
    (hi : i ∈ P.tip) (hj : j ∈ P.tip) (ij : i ≠ j)
    (xi : G.Adj x i) (yj : G.Adj y j) : Disjoint (P.closed x) (P.closed y) := by
  have e := P.diff_edge hx hy hi hj ij xi yj
  have h := P.diff_open hx hy xy hi (mem_union_left _ hj) ij xi yj
  apply disjoint_left.mpr
  intro z hz zy
  rcases mem_insert.mp hz with rfl|nz <;> rcases mem_insert.mp zy with rfl|ny
  · exact xy rfl
  · exact e (mem_filter.mp ny).2.symm
  · exact e (mem_filter.mp nz).2
  · exact disjoint_left.mp h nz ny

theorem triple (hx : x ∈ P.H) (hy : y ∈ P.H) (tx : #(P.tips x) = 3)
    (ty : #(P.tips y) = 3) : x = y := by
  by_contra xy
  have ex := eq_of_subset_of_card_le (show P.tips x ⊆ P.tip from filter_subset ..)
    (by rw [P.n,tx])
  have ey := eq_of_subset_of_card_le (show P.tips y ⊆ P.tip from filter_subset ..)
    (by rw [P.n,ty])
  obtain ⟨a,ha,b,hb,d,hd,ab,ad,bd⟩ := two_lt_card.mp (show 2 < #P.tip by rw [P.n];decide)
  have ax := (mem_filter.mp (show a ∈ P.tips x by rw [ex];exact ha)).2
  have bx := (mem_filter.mp (show b ∈ P.tips x by rw [ex];exact hb)).2
  have by' := (mem_filter.mp (show b ∈ P.tips y by rw [ey];exact hb)).2
  have dy := (mem_filter.mp (show d ∈ P.tips y by rw [ey];exact hd)).2
  have := P.apart hx
  have := P.apart hy
  have := P.ab.ne
  have := (P.la _ ha).ne
  have := (P.lb _ ha).ne
  have := (P.la _ hb).ne
  have := (P.lb _ hb).ne
  have := (P.la _ hd).ne
  have := (P.lb _ hd).ne
  apply cycle P.seven _ (P.la _ ha) ax.symm bx by'.symm dy (P.lb _ hd).symm P.ab.symm
  simp;grind (splits := 60)

end Erdos556.SevenAlt.Book
namespace Erdos556.SevenAlt.Book
open Finset
variable {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
variable (P : Book G) {i j x y z : α} {S : Finset α}

theorem ball_sub (hx : x ∈ P.H) : P.closed x ⊆ P.H :=
  insert_subset hx (filter_subset ..)

theorem paid_sub (x : α) : P.paid x ⊆ P.closed x := by
  unfold paid
  split
  · exact Subset.refl _
  · exact subset_insert ..

theorem packed_sub (sub : S ⊆ P.H) : S.biUnion P.paid ⊆ P.H := by
  intro z hz
  obtain ⟨x,hx,m⟩ := mem_biUnion.mp hz
  exact P.ball_sub (sub hx) (P.paid_sub x m)

theorem large_tip (hx : x ∈ P.H) (hy : y ∈ P.H) (xy : x ≠ y)
    (sx : 2 ≤ #(P.tips x)) (sy : 1 ≤ #(P.tips y)) :
    Disjoint (P.closed x) (P.closed y) := by
  obtain ⟨j,hj⟩ := card_pos.mp sy
  obtain ⟨i,hi,out⟩ := exists_mem_notMem_of_card_lt_card
    (show #({j} : Finset α) < #(P.tips x) by rw [card_singleton];exact sx)
  obtain ⟨it,xi⟩ := mem_filter.mp hi
  obtain ⟨jt,yj⟩ := mem_filter.mp hj
  exact P.diff_closed hx hy xy it jt (by simpa using out) xi yj

theorem mixed_disj (hx : x ∈ P.H) (hy : y ∈ P.H) (xy : x ≠ y)
    (mx : P.mixed x) (my : P.mixed y) : Disjoint (P.paid x) (P.paid y) := by
  by_cases a : 2 ≤ #(P.tips x)
  · exact (P.large_tip hx hy xy a my.1).mono (P.paid_sub _) (P.paid_sub _)
  by_cases b : 2 ≤ #(P.tips y)
  · exact (P.large_tip hy hx xy.symm b mx.1).symm.mono (P.paid_sub _) (P.paid_sub _)
  obtain ⟨i,hi⟩ := card_pos.mp mx.1
  have h := my.2
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < #(P.hubs y) by omega)
  obtain ⟨it,xi⟩ := mem_filter.mp hi
  obtain ⟨jh,yj⟩ := mem_filter.mp hj
  unfold paid
  rw [if_neg a,if_neg b]
  exact P.diff_open hx hy xy it (mem_union_right _ jh)
    (fun e => disjoint_left.mp P.sep it (e.symm ▸ jh)) xi yj

theorem mix_bound (d : SixMin G) (sub : S ⊆ P.H) (all : ∀ x ∈ S, P.mixed x) :
    4 * #S ≤ #(S.biUnion P.paid) + 1 ∧ (∑ x ∈ S, #(P.tips x)) ≤ 2 * #S + 1 := by
  have cap : #(S.filter (fun x => #(P.tips x) = 3)) ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    exact P.triple (sub (mem_filter.mp hx).1) (sub (mem_filter.mp hy).1)
      (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have l (x : α) (hx : x ∈ S) : 4 ≤ #(P.paid x) + if #(P.tips x) = 3 then 1 else 0 := by
    rw [P.paid_size]
    have := P.deg d x
    have := P.one_hub (all x hx).1
    have := P.tips_le x
    split_ifs <;> omega
  have r (x : α) (_ : x ∈ S) : #(P.tips x) ≤ 2 + if #(P.tips x) = 3 then 1 else 0 := by
    have := P.tips_le x
    split <;> omega
  have a := sum_le_sum l
  have b := sum_le_sum r
  rw [sum_add_distrib,← card_filter,sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at a b
  rw [card_biUnion]
  · omega
  · intro x hx y hy xy
    exact P.mixed_disj (sub hx) (sub hy) xy (all _ hx) (all _ hy)

theorem exists_pure (d : SixMin G) (small : Fintype.card α ≤ 25) :
    ∃ i ∈ P.tip, ∃ x, P.pure i x := by
  by_contra! no
  let S := P.H.filter fun x => 1 ≤ #(P.tips x)
  have sub : S ⊆ P.H := filter_subset ..
  have mix (x : α) (hx : x ∈ S) : P.mixed x := by
    obtain ⟨hx,m⟩ := mem_filter.mp hx
    obtain ⟨i,hi⟩ := card_pos.mp m
    obtain ⟨it,xi⟩ := mem_filter.mp hi
    exact ⟨m,lt_of_not_ge (fun cap => no _ it _ ⟨hx,xi,cap⟩)⟩
  obtain ⟨a,b⟩ := P.mix_bound d sub mix
  have cap := (card_le_card (P.packed_sub sub)).trans (P.budget small)
  have each (i : α) (hi : i ∈ P.tip) : 4 ≤ #(S.filter (G.Adj i)) := by
    apply (P.tip_degree d hi).trans
    apply card_le_card
    intro x hx
    obtain ⟨hx,ix⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hx,card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,ix.symm⟩⟩⟩,ix⟩
  have eq : (∑ i ∈ P.tip, #(S.filter (G.Adj i))) = ∑ x ∈ S, #(P.tips x) := by
    simp only [tips,card_filter]
    rw [sum_comm]
    exact sum_congr rfl (fun x _ => sum_congr rfl fun i _ => by simp only [G.adj_comm i x])
  have h := sum_le_sum each
  rw [sum_const,Nat.nsmul_eq_mul,P.n,eq] at h
  omega

end Erdos556.SevenAlt.Book
namespace Erdos556.SevenAlt.Book
open Finset
variable {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
variable (P : Book G) {i j x y z : α}

theorem pure_size (d : SixMin G) (p : P.pure i x) : 6 ≤ #(P.closed x) := by
  have := P.deg d x
  have := p.2.2
  unfold closed
  rw [card_insert_of_notMem (by simp [nbr])]
  omega

theorem pure_diff (hi : i ∈ P.tip) (hj : j ∈ P.tip) (ij : i ≠ j)
    (p : P.pure i x) (yj : G.Adj y j) : x ≠ y := by
  rintro rfl
  have n : 1 < #(P.tips x) := one_lt_card.mpr
    ⟨i,mem_filter.mpr ⟨hi,p.2.1⟩,j,mem_filter.mpr ⟨hj,yj⟩,ij⟩
  have := p.2.2
  omega

theorem all_pure (d : SixMin G) (small : Fintype.card α ≤ 25) (hi : i ∈ P.tip) :
    ∃ x, P.pure i x := by
  by_contra no
  obtain ⟨j,hj,y,py⟩ := P.exists_pure d small
  have ji : j ≠ i := fun e => no ⟨y,e ▸ py⟩
  let S := P.nbr i
  have sub : S ⊆ P.H := filter_subset ..
  have num : 4 ≤ #S := P.tip_degree d hi
  have mix (x : α) (hx : x ∈ S) : P.mixed x := by
    obtain ⟨hx,ix⟩ := mem_filter.mp hx
    exact ⟨card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,ix.symm⟩⟩,
      lt_of_not_ge (fun cap => no ⟨x,hx,ix.symm,cap⟩)⟩
  have sep : Disjoint (P.closed y) (S.biUnion P.paid) := by
    apply disjoint_left.mpr
    intro z zy zs
    obtain ⟨x,hx,zx⟩ := mem_biUnion.mp zs
    have xi := (mem_filter.mp hx).2.symm
    have ne := P.pure_diff hj hi ji py xi
    exact disjoint_left.mp (P.diff_closed py.1 (sub hx) ne hj hi ji py.2.1 xi)
      zy (P.paid_sub _ zx)
  have h := (card_le_card (union_subset (P.ball_sub py.1) (P.packed_sub sub))).trans
    (P.budget small)
  rw [card_union_of_disjoint sep] at h
  have := (P.mix_bound d sub mix).1
  have := P.pure_size d py
  omega

include P in
theorem impossible (d : SixMin G) (small : Fintype.card α ≤ 25) : False := by
  have : Nonempty α := ⟨P.a⟩
  choose! f hf using (fun (i : α) (hi : i ∈ P.tip) => P.all_pure d small hi)
  let B := fun i => P.closed (f i)
  let U := P.tip.biUnion B
  have sub : U ⊆ P.H := by
    intro z hz
    obtain ⟨i,hi,hz⟩ := mem_biUnion.mp hz
    exact P.ball_sub (hf i hi).1 hz
  have sep (i : α) (hi : i ∈ P.tip) (j : α) (hj : j ∈ P.tip) (ij : i ≠ j) :
      Disjoint (B i) (B j) :=
    P.diff_closed (hf i hi).1 (hf j hj).1 (P.pure_diff hi hj ij (hf i hi) (hf j hj).2.1)
      hi hj ij (hf i hi).2.1 (hf j hj).2.1
  have lower : 18 ≤ #U := by
    have each (i : α) (hi : i ∈ P.tip) : 6 ≤ #(B i) := P.pure_size d (hf i hi)
    have h := sum_le_sum each
    rw [sum_const,Nat.nsmul_eq_mul,P.n] at h
    unfold U
    rw [card_biUnion (fun i hi j hj ij => sep i hi j hj ij)]
    exact h
  have ax : 0 < #(P.nbr P.a) := by
    have := P.deg d P.a
    have := P.tips_le P.a
    have h : #(P.hubs P.a) ≤ 2 := (card_filter_le _ _).trans (by simp [hub,P.ab.ne])
    omega
  obtain ⟨x,hx⟩ := card_pos.mp ax
  obtain ⟨hx,xa⟩ := mem_filter.mp hx
  have ne (i : α) (hi : i ∈ P.tip) : f i ≠ x := by
    intro e
    have p := (hf i hi).2.2
    rw [e] at p
    have hit : 0 < #(P.tips x) := card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,e ▸ (hf i hi).2.1⟩⟩
    have ctr : 0 < #(P.hubs x) := card_pos.mpr ⟨P.a,mem_filter.mpr ⟨by simp [hub],xa.symm⟩⟩
    omega
  have dx := P.deg d x
  by_cases many : 2 ≤ #(P.tips x)
  · have dis : Disjoint (P.closed x) U := by
      apply disjoint_left.mpr
      intro z zx zu
      obtain ⟨i,hi,zi⟩ := mem_biUnion.mp zu
      have hit : 1 ≤ #(P.tips (f i)) :=
        card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,(hf i hi).2.1⟩⟩
      exact disjoint_left.mp (P.large_tip hx (hf i hi).1 (ne _ hi).symm many hit) zx zi
    have cap := (card_le_card (union_subset (P.ball_sub hx) sub)).trans (P.budget small)
    rw [card_union_of_disjoint dis,closed,card_insert_of_notMem (by simp [nbr])] at cap
    have := P.tips_le x
    have := P.one_hub (x:=x) (by omega)
    omega
  have thin : 4 ≤ #(P.nbr x) := by
    by_cases pos : 1 ≤ #(P.tips x)
    · have := P.one_hub pos;omega
    have h : #(P.hubs x) ≤ 2 := (card_filter_le _ _).trans (by simp [hub,P.ab.ne])
    omega
  have rep (z : α) (hz : z ∈ P.nbr x ∩ U) : ∃ i ∈ P.tip, z = f i := by
    obtain ⟨zx,zu⟩ := mem_inter.mp hz
    obtain ⟨i,hi,zi⟩ := mem_biUnion.mp zu
    refine ⟨i,hi,(mem_insert.mp zi).resolve_right ?_⟩
    exact fun h => disjoint_left.mp (P.diff_open (hf i hi).1 hx (ne _ hi) hi
      (mem_union_right _ (show P.a ∈ P.hub by simp [hub])) (P.la _ hi).ne.symm
      (hf i hi).2.1 xa.symm) h zx
  have overlap : #(P.nbr x ∩ U) ≤ 1 := by
    apply card_le_one.mpr
    intro z hz w hw
    obtain ⟨i,hi,zi⟩ := rep _ hz
    obtain ⟨j,hj,wj⟩ := rep _ hw
    by_cases eq : i = j
    · subst j;exact zi.trans wj.symm
    subst z w
    have ix := (mem_filter.mp (mem_inter.mp hz).1).2.symm
    have jx := (mem_filter.mp (mem_inter.mp hw).1).2.symm
    exact False.elim (disjoint_left.mp (sep _ hi _ hj eq)
      (mem_insert_of_mem (mem_filter.mpr ⟨hx,ix⟩)) (mem_insert_of_mem (mem_filter.mpr ⟨hx,jx⟩)))
  have cap := (card_le_card (union_subset (show P.nbr x ⊆ P.H from filter_subset ..)
    sub)).trans (P.budget small)
  have := card_union_add_card_inter (P.nbr x) U
  omega

end Erdos556.SevenAlt.Book

namespace Erdos556.SevenAlt
open Finset
variable {α : Type} [Fintype α] {G : SimpleGraph α} [DecidableRel G.Adj]

theorem no_three_book (small : Fintype.card α ≤ 25) (deg : SixMin G)
    (seven : ¬Ring G 7) (no : ¬Nonempty (Quad G))
    {a b : α} (ab : G.Adj a b) :
    #(univ.filter (fun x => G.Adj a x ∧ G.Adj b x)) ≤ 2 := by
  classical
  by_contra! bad
  obtain ⟨T,sub,sz⟩ := exists_subset_card_eq (show 3 ≤
    #(univ.filter (fun x => G.Adj a x ∧ G.Adj b x)) by omega)
  let P : Book G := ⟨a,b,T,sz,ab,fun _ h => (mem_filter.mp (sub h)).2.1,
    fun _ h => (mem_filter.mp (sub h)).2.2,no,seven⟩
  exact P.impossible deg small

#print axioms Erdos556.SevenAlt.no_three_book
end Erdos556.SevenAlt
