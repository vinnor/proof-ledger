import Erdos556.NineAvailable

/-! Supplement H. Elementary seeds for prescribed paths. No long-path
theorem is used. For opposite ends we test two-step neighbourhoods;
for same-side ends we price missing edges row by row. -/
namespace Erdos556.Nine.Detour

open Core Repair

variable {c : Coloring 33} {g : Color} {B L R : Mask 33}
  {U V X Y : Group} {a d i j : Vertex 33}

namespace Start

def allV (L : Mask 33) : Group := (verts L).toFinset
def N (c : Coloring 33) (g : Color) (U : Group) (i : Vertex 33) :=
  U.filter (fun j => c.color i j = g)
def edges (c : Coloring 33) (g : Color) (U V : Group) :=
  ∑ i ∈ U, (N c g V i).card

@[simp] theorem allSize (L : Mask 33) : (allV L).card = size L := by
  rw [allV,List.toFinset_card_of_nodup (distinctVerts _),verts_length]

theorem swap (c : Coloring 33) (g : Color) (U V : Group) :
    edges c g U V = edges c g V U := by
  have sum (U V : Group) :
      edges c g U V = ∑ i ∈ U, ∑ j ∈ V, if c.color i j = g then 1 else 0 := by
    simp only [edges,N,Finset.sum_boole,Nat.cast_id]
  rw [sum,sum,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [c.symmetric]

theorem upper (c : Coloring 33) (g : Color) (U V : Group) :
    edges c g U V ≤ U.card * V.card := by
  rw [←smul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ (fun _ _ => Finset.card_filter_le _ _)

theorem split (c : Coloring 33) (g : Color) (dis : Disjoint U V) (X : Group) :
    edges c g (U ∪ V) X = edges c g U X + edges c g V X := Finset.sum_union dis

theorem splitRight (c : Coloring 33) (g : Color) (U : Group) (dis : Disjoint X Y) :
    edges c g U (X ∪ Y) = edges c g U X + edges c g U Y := by
  rw [swap,split _ _ dis,swap _ _ X,swap _ _ Y]

theorem takeOut (c : Coloring 33) (g : Color) (V : Group) (m : i ∈ U) :
    edges c g U V = (N c g V i).card + edges c g (U.erase i) V :=
  (Finset.add_sum_erase _ _ m).symm

theorem total (s : Setup c g B L R) :
    e c g B = edges c g (allV L) (allV R) := by
  rw [s.el,cutSum _ _ s.ap,←List.sum_toFinset _ (distinctVerts _)]
  apply Finset.sum_congr rfl
  intro i _
  rw [contacts,List.countP_eq_length_filter,←List.toFinset_card_of_nodup
    ((distinctVerts _).filter _),List.toFinset_filter]
  simp only [N,allV,decide_eq_true_eq]

theorem inB (s : Setup c g B L R) (m : i ∈ allV L) : i ∈ verts B := by
  rw [←s.union]
  simp [join,mem_verts.mp (List.mem_toFinset.mp m)]

theorem apart (s : Setup c g B L R) (m : i ∈ allV L) (n : j ∈ allV R) :
    i ≠ j := by
  rintro rfl
  exact Bool.false_ne_true ((s.ap _ (mem_verts.mp (List.mem_toFinset.mp m))).symm.trans
    (mem_verts.mp (List.mem_toFinset.mp n)))

theorem deg (s : Setup c g B L R) (m : i ∈ allV L) : 5 ≤ (N c g (allV R) i).card := by
  have d := s.degree _ (inB s m)
  rw [contacts,List.countP_eq_length_filter,←List.toFinset_card_of_nodup
    ((distinctVerts _).filter _)] at d
  apply le_trans d
  apply Finset.card_le_card
  intro j t
  obtain ⟨u,w⟩ := List.mem_filter.mp (List.mem_toFinset.mp t)
  have v := mem_verts.mp u
  simp only [dropOne,Bool.and_eq_true,decide_eq_true_eq] at v
  have h := v.1
  rw [←s.union] at h
  simp only [join,Bool.or_eq_true] at h
  have r := h.resolve_left (fun l => s.fl _ (List.mem_toFinset.mp m) _ (mem_verts.mpr l)
    (Ne.symm v.2) (of_decide_eq_true w))
  exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_verts.mpr r),of_decide_eq_true w⟩

theorem loseOne (c : Coloring 33) (g : Color) (U : Group) (i j : Vertex 33) :
    (N c g U i).card ≤ (N c g (U.erase j) i).card + 1 := by
  have sub : N c g U i ⊆ insert j (N c g (U.erase j) i) := by
    intro x m
    obtain ⟨t,e⟩ := Finset.mem_filter.mp m
    by_cases h : x = j
    · exact Finset.mem_insert.mpr (.inl h)
    · exact Finset.mem_insert.mpr (.inr (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h,t⟩,e⟩))
  exact (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)


def rest (L : Mask 33) (a d : Vertex 33) := ((allV L).erase a).erase d

theorem remDegree (s : Setup c g B L R) (a d : Vertex 33)
    (m : j ∈ allV R) : 3 ≤ (N c g (rest L a d) j).card := by
  have bd := deg (Ear.flipSetup s) m
  have l := loseOne c g (allV L) j a
  have r := loseOne c g ((allV L).erase a) j d
  unfold rest
  omega

theorem remSize (ha : a ∈ allV L) (hd : d ∈ allV L) (ne : a ≠ d) :
    (rest L a d).card + 2 = size L := by
  have e := Finset.card_erase_add_one ha
  have f := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨ne.symm,hd⟩)
  change (rest L a d).card + 1 = ((allV L).erase a).card at f
  rw [allSize] at e
  omega

private theorem bridge (s : Setup c g B L R) (ha : a ∈ allV L) (hd : d ∈ allV L)
    (ne : a ≠ d) (no : ¬PathOn c g B a d 5)
    {z t w : Vertex 33} (mz : z ∈ rest L a d)
    (u : t ∈ N c g (allV R) a) (v : w ∈ N c g (allV R) d)
    (zt : c.color z t = g) (zw : c.color z w = g) : t = w := by
  obtain ⟨zd,h⟩ := Finset.mem_erase.mp mz
  obtain ⟨za,ml⟩ := Finset.mem_erase.mp h
  obtain ⟨mt,at'⟩ := Finset.mem_filter.mp u
  obtain ⟨mw,dw⟩ := Finset.mem_filter.mp v
  by_contra bad
  refine no ⟨[a,t,z,w,d],?_,?_,rfl,rfl,rfl,?_⟩
  · simp [apart s ha mt,Ne.symm za,apart s ha mw,ne,(apart s ml mt).symm,bad,
      (apart s hd mt).symm,apart s ml mw,zd,(apart s hd mw).symm]
  · simp [List.cons_subset,inB s ha,inB s hd,inB s ml,inB (Ear.flipSetup s) mt,
      inB (Ear.flipSetup s) mw]
  · simp [at',(c.symmetric _ _).trans zt,zw,(c.symmetric _ _).trans dw]

private theorem largeUnion (s : Setup c g B L R) (ha : a ∈ allV L) (hd : d ∈ allV L)
    (ne : a ≠ d) (no : ¬PathOn c g B a d 5)
    (small : size L ≤ 16) :
    6 ≤ (N c g (allV R) a ∪ N c g (allV R) d).card := by
  let A := N c g (allV R) a
  let D := N c g (allV R) d
  let T := rest L a d
  by_contra! bad
  have aa : 5 ≤ A.card := deg s ha
  have dd : 5 ≤ D.card := deg s hd
  change (A ∪ D).card < 6 at bad
  have eq : A = D :=
    (Finset.eq_of_subset_of_card_le (Finset.subset_union_left (s₂ := D)) (by omega)).trans
      (Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)).symm
  have low : A.card*3 ≤ edges c g A T := by
    rw [←smul_eq_mul,←Finset.sum_const]
    exact Finset.sum_le_sum (fun _ m => remDegree s _ _ (Finset.mem_filter.mp m).1)
  have upper : edges c g T A ≤ T.card := by
    rw [←Nat.mul_one T.card,←smul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro z m
    apply Finset.card_le_one.mpr
    intro t ht w hw
    obtain ⟨u,p⟩ := Finset.mem_filter.mp ht
    obtain ⟨v,q⟩ := Finset.mem_filter.mp hw
    exact bridge s ha hd ne no m u (show w ∈ D by rw [←eq]; exact v) p q
  rw [swap] at low
  have len : T.card+2 = size L := remSize ha hd ne
  omega

private theorem missing (s : Setup c g B L R) (ha : a ∈ allV L) (hd : d ∈ allV L)
    (ne : a ≠ d) (no : ¬PathOn c g B a d 5)
    {z : Vertex 33} (mz : z ∈ rest L a d) :
    let A := N c g (allV R) a
    let D := N c g (allV R) d
    let Z := N c g (allV R) z
    Z.card + (if size L ≤ 16 then 5 else 4) ≤ size R ∧
    (¬Disjoint Z A → Z.card + D.card ≤ size R + 1) ∧
    (¬Disjoint Z D → Z.card + A.card ≤ size R + 1) := by
  intro A D Z
  have sum : ∀ V, V ⊆ allV R → V.card + Z.card ≤ size R + (Z ∩ V).card := by
    intro V sub
    have e := Finset.card_union_add_card_inter Z V
    have k : (Z ∪ V).card ≤ size R :=
      (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) sub)).trans
        (allSize R).le
    omega
  have ar : A ⊆ allV R := Finset.filter_subset _ _
  have dr : D ⊆ allV R := Finset.filter_subset _ _
  have aa : 5 ≤ A.card := deg s ha
  have dd : 5 ≤ D.card := deg s hd
  have eq : ∀ i ∈ Z ∩ A, ∀ j ∈ Z ∩ D, i = j := by
    intro i m j n
    obtain ⟨p,u⟩ := Finset.mem_inter.mp m
    obtain ⟨q,v⟩ := Finset.mem_inter.mp n
    exact bridge s ha hd ne no mz u v (Finset.mem_filter.mp p).2 (Finset.mem_filter.mp q).2
  have first : ¬Disjoint Z A → Z.card + D.card ≤ size R + 1 := by
    intro hit
    obtain ⟨i,m,u⟩ := Finset.not_disjoint_iff.mp hit
    have e := eq i (Finset.mem_inter.mpr ⟨m,u⟩)
    have k := (Finset.card_le_one (s := Z ∩ D)).mpr
      (fun _ p _ q => (e _ p).symm.trans (e _ q))
    have := sum D dr
    omega
  have last : ¬Disjoint Z D → Z.card + A.card ≤ size R + 1 := by
    intro hit
    obtain ⟨j,m,v⟩ := Finset.not_disjoint_iff.mp hit
    have e := fun i u => eq i u j (Finset.mem_inter.mpr ⟨m,v⟩)
    have k := (Finset.card_le_one (s := Z ∩ A)).mpr
      (fun _ p _ q => (e _ p).trans (e _ q).symm)
    have := sum A ar
    omega
  refine ⟨?_,first,last⟩
  by_cases l : Disjoint Z A
  · have e := sum A ar
    rw [Finset.disjoint_iff_inter_eq_empty.mp l,Finset.card_empty] at e
    split <;> omega
  by_cases r : Disjoint Z D
  · have e := sum D dr
    rw [Finset.disjoint_iff_inter_eq_empty.mp r,Finset.card_empty] at e
    split <;> omega
  split
  · rename_i small
    have big : 6 ≤ (A ∪ D).card := largeUnion s ha hd ne no small
    obtain ⟨i,m,u⟩ := Finset.not_disjoint_iff.mp l
    obtain ⟨j,n,v⟩ := Finset.not_disjoint_iff.mp r
    have t : i ∈ Z ∩ A := Finset.mem_inter.mpr ⟨m,u⟩
    have w : j ∈ Z ∩ D := Finset.mem_inter.mpr ⟨n,v⟩
    have all : ∀ k ∈ Z ∩ (A ∪ D), k = j := by
      intro k mk
      obtain ⟨p,q⟩ := Finset.mem_inter.mp mk
      rcases Finset.mem_union.mp q with a|d
      · exact eq k (Finset.mem_inter.mpr ⟨p,a⟩) _ w
      · exact (eq _ t k (Finset.mem_inter.mpr ⟨p,d⟩)).symm.trans (eq _ t _ w)
    have one := (Finset.card_le_one (s := Z ∩ (A ∪ D))).mpr
      (fun _ p _ q => (all _ p).trans (all _ q).symm)
    have := sum _ (Finset.union_subset ar dr)
    omega
  · have := first l
    omega


private theorem twoRows (s : Setup c g B L R) (ha : a ∈ allV L) (hd : d ∈ allV L) :
    let T := rest L a d
    ∃ i ∈ T, ∃ j ∈ T, i ≠ j ∧
      ¬Disjoint (N c g (allV R) i) (N c g (allV R) a) ∧
      ¬Disjoint (N c g (allV R) j) (N c g (allV R) d) := by
  intro T
  obtain ⟨u,mu⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide) (deg s ha))
  obtain ⟨v,mv⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide) (deg s hd))
  have del := remDegree s a d (Finset.mem_filter.mp mu).1
  have der := remDegree s a d (Finset.mem_filter.mp mv).1
  obtain ⟨i,mi⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide) del)
  obtain ⟨j,mj,ne⟩ := Finset.exists_mem_ne (lt_of_lt_of_le (by decide) der) i
  obtain ⟨ti,ei⟩ := Finset.mem_filter.mp mi
  obtain ⟨tj,ej⟩ := Finset.mem_filter.mp mj
  exact ⟨i,ti,j,tj,ne.symm,Finset.not_disjoint_iff.mpr
    ⟨u,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp mu).1,(c.symmetric _ _).trans ei⟩,mu⟩,
    Finset.not_disjoint_iff.mpr
    ⟨v,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp mv).1,(c.symmetric _ _).trans ej⟩,mv⟩⟩

private theorem rowCheck : ∀ a b : Fin 27, a.val+b.val ≤ 26 → 5 ≤ a.val → 5 ≤ b.val →
    2*(b.val+1) + (a.val-4)*(b.val - if a.val ≤ 16 then 5 else 4) ≤ 4*(a.val+b.val) := by
  decide +kernel

theorem four (s : Setup c g B L R) (hi : size B ≤ 26)
    (ha : a ∈ verts L) (hd : d ∈ verts L) (ne : a ≠ d) :
    PathOn c g B a d 5 := by
  have al : a ∈ allV L := List.mem_toFinset.mpr ha
  have dl : d ∈ allV L := List.mem_toFinset.mpr hd
  have pos : 0 < size B := by
    have := List.length_pos_of_mem (inB s al)
    rwa [verts_length] at this
  have split := s.split
  obtain ⟨_,l,r⟩ := s.range.resolve_left (by omega)
  by_contra no
  let T := rest L a d
  obtain ⟨i,mi,j,mj,ij,u,v⟩ := twoRows s al dl
  have left := (missing s al dl ne no mi).2.1 u
  have right := (missing s al dl ne no mj).2.2 v
  let W := (T.erase i).erase j
  have len : W.card = size L - 4 := by
    have a : T.card+2 = size L := remSize al dl ne
    have b : (T.erase i).card + 1 = T.card := Finset.card_erase_add_one mi
    have z : W.card + 1 = (T.erase i).card :=
      Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨ij.symm,mj⟩)
    omega
  have row : edges c g W (allV R) ≤ W.card * (size R - if size L ≤ 16 then 5 else 4) := by
    rw [←smul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro z m
    have t := (missing s al dl ne no (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase m))).1
    omega
  rw [len] at row
  have eq := total s
  rw [takeOut _ _ _ al,takeOut _ _ _ (Finset.mem_erase.mpr ⟨ne.symm,dl⟩)] at eq
  change e c g B = _ + (_ + edges c g T (allV R)) at eq
  rw [takeOut _ _ _ mi,takeOut _ _ _ (Finset.mem_erase.mpr ⟨ij.symm,mj⟩)] at eq
  have ar : 2*(size R+1) + (size L-4)*(size R - if size L ≤ 16 then 5 else 4) ≤
      4*(size L+size R) :=
    rowCheck ⟨size L,by omega⟩ ⟨size R,by omega⟩ (by change size L+size R ≤ 26; omega) l r
  have over := s.strict pos
  unfold W T at *
  omega

end Start

#print axioms Erdos556.Nine.Detour.Start.four


namespace Start

def reach (c : Coloring 33) (g : Color) (U V : Group) :=
  U.filter (fun i => (N c g V i).Nonempty)

private theorem apart3 (s : Setup c g B L R) (ha : a ∈ allV L) (hd : d ∈ allV R)
    (no : ¬PathOn c g B a d 4)
    (u : i ∈ N c g ((allV L).erase a) d) (v : j ∈ N c g ((allV R).erase d) a) :
    c.color i j ≠ g := by
  intro e
  obtain ⟨l,di⟩ := Finset.mem_filter.mp u
  obtain ⟨r,aj⟩ := Finset.mem_filter.mp v
  obtain ⟨ia,il⟩ := Finset.mem_erase.mp l
  obtain ⟨jd,jr⟩ := Finset.mem_erase.mp r
  refine no ⟨[a,j,i,d],?_,?_,rfl,rfl,rfl,?_⟩
  · simp [apart s ha jr,Ne.symm ia,apart s ha hd,(apart s il jr).symm,jd,apart s il hd]
  · simp [List.cons_subset,inB s ha,inB s il,inB (Ear.flipSetup s) jr,inB (Ear.flipSetup s) hd]
  · simp [aj,(c.symmetric _ _).trans e,(c.symmetric _ _).trans di]

private theorem apart5 (s : Setup c g B L R) (ha : a ∈ allV L) (hd : d ∈ allV R)
    (no : ¬PathOn c g B a d 4) (long : ¬PathOn c g B a d 6)
    (u : i ∈ reach c g ((allV L).erase a) (N c g ((allV R).erase d) a))
    (v : j ∈ reach c g ((allV R).erase d) (N c g ((allV L).erase a) d)) :
    c.color i j ≠ g := by
  intro e
  obtain ⟨l,p,mp⟩ := Finset.mem_filter.mp u
  obtain ⟨r,q,mq⟩ := Finset.mem_filter.mp v
  obtain ⟨ia,il⟩ := Finset.mem_erase.mp l
  obtain ⟨jd,jr⟩ := Finset.mem_erase.mp r
  obtain ⟨pa,ip⟩ := Finset.mem_filter.mp mp
  obtain ⟨qd,jq⟩ := Finset.mem_filter.mp mq
  have miss := apart3 s ha hd no qd pa
  have iq : i ≠ q := fun k => miss (k ▸ ip)
  have pj : p ≠ j := fun k => miss ((c.symmetric _ _).trans (k.symm ▸ jq))
  obtain ⟨t,ap⟩ := Finset.mem_filter.mp pa
  obtain ⟨m,dq⟩ := Finset.mem_filter.mp qd
  obtain ⟨pd,pr⟩ := Finset.mem_erase.mp t
  obtain ⟨qa,ql⟩ := Finset.mem_erase.mp m
  refine long ⟨[a,p,i,j,q,d],?_,?_,rfl,rfl,rfl,?_⟩
  · simp [apart s ha pr,Ne.symm ia,apart s ha jr,Ne.symm qa,apart s ha hd,
      (apart s il pr).symm,pj,(apart s ql pr).symm,pd,apart s il jr,iq,
      apart s il hd,(apart s ql jr).symm,jd,apart s ql hd]
  · simp [List.cons_subset,inB s ha,inB s il,inB s ql,inB (Ear.flipSetup s) pr,
      inB (Ear.flipSetup s) jr,inB (Ear.flipSetup s) hd]
  · simp [ap,(c.symmetric _ _).trans ip,e,jq,(c.symmetric _ _).trans dq]

private theorem grow (s : Setup c g B L R) (ha : a ∈ allV L) (d : Vertex 33) :
    let U := (allV L).erase a
    let A := N c g ((allV R).erase d) a
    4 ≤ A.card ∧ 4 ≤ (reach c g U A).card := by
  intro U A
  have n := loseOne c g (allV R) a d
  have o := deg s ha
  have l : 4 ≤ A.card := by unfold A; omega
  obtain ⟨p,m⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide) l)
  have t := (Finset.mem_erase.mp (Finset.mem_filter.mp m).1).2
  have h := deg (Ear.flipSetup s) t
  have k := loseOne c g (allV L) p a
  have sub : N c g U p ⊆ reach c g U A := by
    intro i mi
    obtain ⟨li,e⟩ := Finset.mem_filter.mp mi
    exact Finset.mem_filter.mpr ⟨li,p,Finset.mem_filter.mpr ⟨m,(c.symmetric _ _).trans e⟩⟩
  exact ⟨l,le_trans (by unfold U; omega) (Finset.card_le_card sub)⟩

private theorem unreachable (c : Coloring 33) (g : Color) {U V : Group} :
    ∀ i ∈ U \ reach c g U V, ∀ j ∈ V, c.color i j ≠ g := by
  intro i mi j mj e
  obtain ⟨m,no⟩ := Finset.mem_sdiff.mp mi
  exact no (Finset.mem_filter.mpr ⟨m,j,Finset.mem_filter.mpr ⟨mj,e⟩⟩)

private theorem noEdges (h : ∀ i ∈ U, ∀ j ∈ V, c.color i j ≠ g) : edges c g U V = 0 := by
  apply Finset.sum_eq_zero
  intro i m
  apply Finset.card_eq_zero.mpr
  exact Finset.eq_empty_of_forall_notMem (fun j t =>
    h _ m j (Finset.mem_filter.mp t).1 (Finset.mem_filter.mp t).2)

end Start


namespace Start

private theorem layerArithmetic {a b c d u v : Nat}
    (la : 4 ≤ a) (lb : 4 ≤ b) (lc : 4 ≤ c) (ld : 4 ≤ d)
    (hi : 2+a+b+c+d+u+v ≤ 26) :
    1+a+b+c*a+b*d+c*v+u*d+u*v ≤ 4*(2+a+b+c+d+u+v) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le la
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le lb
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le lc
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ld
  have small : ∀ x y : Fin 9, x.val+y.val ≤ 8 → x.val*y.val ≤ 16 := by decide +kernel
  have cap : (c+b+u)*(a+d+v) ≤ 16 :=
    small ⟨c+b+u,by omega⟩ ⟨a+d+v,by omega⟩ (by change c+b+u+(a+d+v) ≤ 8; omega)
  simp only [Nat.add_mul,Nat.mul_add] at cap ⊢
  omega

private theorem layers {A D : Group} (asub : A ⊆ V) (dsub : D ⊆ U)
    (no : ∀ i ∈ D, ∀ j ∈ A, c.color i j ≠ g)
    (long : ∀ i ∈ reach c g U A, ∀ j ∈ reach c g V D, c.color i j ≠ g)
    (la : 4 ≤ A.card) (ld : 4 ≤ D.card) (ls : 4 ≤ (reach c g U A).card)
    (lt : 4 ≤ (reach c g V D).card) (hi : 2+U.card+V.card ≤ 26) :
    1+A.card+D.card+edges c g U V ≤ 4*(2+U.card+V.card) := by
  let S := reach c g U A
  let T := reach c g V D
  let W := (U \ S) \ D
  let Z := (V \ T) \ A
  have su : S ⊆ U := Finset.filter_subset _ _
  have tv : T ⊆ V := Finset.filter_subset _ _
  have ds : D ⊆ U \ S := by
    intro i m
    refine Finset.mem_sdiff.mpr ⟨dsub m,?_⟩
    intro h
    obtain ⟨_,j,t⟩ := Finset.mem_filter.mp h
    exact no _ m _ (Finset.mem_filter.mp t).1 (Finset.mem_filter.mp t).2
  have at' : A ⊆ V \ T := by
    intro j m
    refine Finset.mem_sdiff.mpr ⟨asub m,?_⟩
    intro h
    obtain ⟨_,i,t⟩ := Finset.mem_filter.mp h
    exact no _ (Finset.mem_filter.mp t).1 _ m ((c.symmetric _ _).trans (Finset.mem_filter.mp t).2)
  have wa : edges c g W A = 0 :=
    noEdges (fun _ m => unreachable c g _ (Finset.mem_sdiff.mp m).1)
  have dz : edges c g D Z = 0 := by
    rw [swap]
    exact noEdges (fun _ m => unreachable c g _ (Finset.mem_sdiff.mp m).1)
  have st : edges c g S T = 0 := noEdges long
  have da : edges c g D A = 0 := noEdges no
  have left (V : Group) :
      edges c g U V = edges c g W V + edges c g D V + edges c g S V := by
    have e := split c g (show Disjoint (U \ S) S from Finset.sdiff_disjoint) V
    have f := split c g (show Disjoint W D from Finset.sdiff_disjoint) V
    have k : W ∪ D = U \ S := Finset.sdiff_union_of_subset ds
    rw [k] at f
    rw [Finset.sdiff_union_of_subset su,f] at e
    exact e
  have right (U : Group) :
      edges c g U V = edges c g U Z + edges c g U A + edges c g U T := by
    have e := splitRight c g U (show Disjoint (V \ T) T from Finset.sdiff_disjoint)
    have f := splitRight c g U (show Disjoint Z A from Finset.sdiff_disjoint)
    have k : Z ∪ A = V \ T := Finset.sdiff_union_of_subset at'
    rw [k] at f
    rw [Finset.sdiff_union_of_subset tv,f] at e
    exact e
  have l : W.card+D.card+S.card = U.card := by
    rw [show W.card+D.card = (U \ S).card from Finset.card_sdiff_add_card_eq_card ds,
      Finset.card_sdiff_add_card_eq_card su]
  have r : Z.card+A.card+T.card = V.card := by
    rw [show Z.card+A.card = (V \ T).card from Finset.card_sdiff_add_card_eq_card at',
      Finset.card_sdiff_add_card_eq_card tv]
  change 4 ≤ S.card at ls
  change 4 ≤ T.card at lt
  have bound := layerArithmetic (u := W.card) (v := Z.card) la ld ls lt (by omega)
  rw [left,right W,right D,right S,wa,dz,st,da]
  have wz := upper c g W Z
  have wt := upper c g W T
  have dt := upper c g D T
  have sz := upper c g S Z
  have sa := upper c g S A
  omega

theorem five (s : Setup c g B L R) (lo : 17 ≤ size B) (hi : size B ≤ 26)
    (ha : a ∈ verts L) (hd : d ∈ verts R) : PathOn c g B a d 6 := by
  by_cases short : PathOn c g B a d 4
  · exact extendPath s lo hi ha (by decide) (by decide) short
  by_contra long
  have al : a ∈ allV L := List.mem_toFinset.mpr ha
  have dr : d ∈ allV R := List.mem_toFinset.mpr hd
  let U := (allV L).erase a
  let V := (allV R).erase d
  let A := N c g V a
  let D := N c g U d
  have eq : 2+U.card+V.card = size B := by
    have l : U.card+1 = size L := (Finset.card_erase_add_one al).trans (allSize _)
    have r : V.card+1 = size R := (Finset.card_erase_add_one dr).trans (allSize _)
    have t := s.split
    omega
  obtain ⟨la,ls⟩ := grow s al d
  obtain ⟨ld,lt⟩ := grow (Ear.flipSetup s) dr a
  have cap : 1+A.card+D.card+edges c g U V ≤ 4*(2+U.card+V.card) :=
    layers (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (fun _ p _ q => apart3 s al dr short p q)
      (fun _ p _ q => apart5 s al dr short long p q) la ld ls lt (eq.le.trans hi)
  have cost := total s
  rw [takeOut _ _ _ al,swap _ _ _ (allV R),takeOut _ _ _ dr,swap _ _ V U] at cost
  have upper : (N c g (allV R) a).card ≤ A.card+1 := loseOne c g (allV R) a d
  change e c g B = (N c g (allV R) a).card + (D.card + edges c g U V) at cost
  have gain := s.strict (by omega)
  omega

end Start

#print axioms Erdos556.Nine.Detour.Start.five


/-- Exact prescribed lengths four through seven, measured in edges.
Only bipartite optimality and the core order range enter this argument. -/
theorem paths (s : Setup c g B L R) (lo : 17 ≤ size B) (hi : size B ≤ 26) :
    Ear.Paths c g B L R := by
  have flip := Ear.flipSetup s
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro x m y n
    exact extendPath s lo hi m (by decide) (by decide) (Start.five s lo hi m n)
  · intro x m y n ne
    exact extendPath s lo hi m (by decide) (by decide) (Start.four s hi m n ne)
  · intro x m y n ne
    exact extendPath flip lo hi m (by decide) (by decide) (Start.four flip hi m n ne)
  · exact fun _ m _ n => Start.five s lo hi m n
  · exact fun _ m _ n ne => Start.four s hi m n ne
  · exact fun _ m _ n ne => Start.four flip hi m n ne

/-- For a nonempty core of order at most 26 in a counterexample,
all paths are supplied, the order falls to at most 23, and no wrong
ear can exist anywhere in the selected colour. -/
theorem medium (s : Setup c g B L R) (avoid : ¬HasMonoCycle c 9)
    (lo : 17 ≤ size B) (hi : size B ≤ 26) :
    size B ≤ 23 ∧ ¬ ∃ n v, Ear.Wrong c g B (whole 33) L n v := by
  have p := paths s lo hi
  have k := s.strictRange avoid p.seven p.sixL p.sixR
  exact ⟨k,Ear.noEar s avoid lo k p⟩

theorem remaining (s : Setup c g B L R) (avoid : ¬HasMonoCycle c 9) :
    size B = 0 ∨ 27 ≤ size B ∨
      (17 ≤ size B ∧ size B ≤ 23 ∧ ¬ ∃ n v, Ear.Wrong c g B (whole 33) L n v) := by
  rcases s.range with empty|⟨low,_⟩
  · exact .inl empty
  by_cases hi : size B ≤ 26
  · exact .inr (.inr ⟨low,medium s avoid low hi⟩)
  · exact .inr (.inl (by omega))

#print axioms Erdos556.Nine.Detour.paths
#print axioms Erdos556.Nine.Detour.medium
#print axioms Erdos556.Nine.Detour.remaining

end Erdos556.Nine.Detour
