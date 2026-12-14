import Erdos556.NineLargePrice
import Erdos556.NineLargePerm
import Erdos556.NineLargeSeed

/-! Supplement H, the last reordering and disjoint neighbourhoods. -/
namespace Erdos556.Nine.Large
open Core Repair Detour Finset
variable {c : Coloring 33} {g : Color} {B L R : Mask 33}
    {P : List (Vertex 33)} {x a d u w z : Vertex 33} {b : Bool}

def rich (c : Coloring 33) (g : Color) (x : Vertex 33) (v : Fin 6 → Vertex 33) :=
  extra c g (v 0) (v 3) + extra c g (v 0) (v 5) + extra c g (v 2) (v 5) +
  extra c g (v 4) (v 1) + extra c g x (v 1) + extra c g x (v 2) +
  extra c g x (v 3) + extra c g x (v 4)

namespace Trial
variable (t : Trial c g B L R x a d P)
include t

theorem corner {i : Fin P.length} (side : L (P.get i) = !b)
    (one : (∑ j ∈ P.toFinset, arc c g L (P.get i) j) ≤ 1) :
    4 ≤ #(hot c g B L x P b) := by
  have e := t.seed.degreeSplit (t.seed.sub (P.get_mem i))
  suffices (∑ j ∈ exterior B P, arc c g L (P.get i) j) ≤ #(hot c g B L x P b) by omega
  simp only [arc,sum_boole,Nat.cast_id]
  apply card_le_card
  intro y my
  obtain ⟨m,n,h⟩ := mem_filter.mp my
  apply active_hot
  have hit : i ∈ labels c g P y :=
    mem_filter.mpr ⟨mem_univ _,(c.symmetric _ _).trans h⟩
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨m,card_pos.mpr ⟨i,hit⟩⟩,?_⟩
  rw [side] at n
  revert n
  cases b <;> cases L y <;> simp

theorem chord (v : Fin 6 → Vertex 33) (eq : P = [v 0,v 1,v 2,v 3,v 4,v 5])
    (low : 12 ≤ e c g (restrict P.toFinset)+contacts c x g P)
    (high : 4 ≤ #(hot c g B L x P true) → 4 ≤ #(hot c g B L x P false) →
      13 ≤ e c g (restrict P.toFinset)+contacts c x g P) :
    5 ≤ rich c g x v ∧ (c.color (v 3) (v 0)=g ∨ c.color (v 5) (v 0)=g ∨
      c.color (v 5) (v 2)=g) := by
  subst P
  let Q := [v 0,v 1,v 2,v 3,v 4,v 5]
  have l0 : L (v 0)=true := (t.seed.atLabel ⟨0,by simp⟩).mpr (by simp)
  have l2 : L (v 2)=true := (t.seed.atLabel ⟨2,by simp⟩).mpr (by simp)
  have l4 : L (v 4)=true := (t.seed.atLabel ⟨4,by simp⟩).mpr (by simp)
  have l1 : L (v 1)=false := Bool.eq_false_iff.mpr fun h =>
    (by decide : ¬(1:Nat)%2=0) ((t.seed.atLabel ⟨1,by simp⟩).mp h)
  have l3 : L (v 3)=false := Bool.eq_false_iff.mpr fun h =>
    (by decide : ¬(3:Nat)%2=0) ((t.seed.atLabel ⟨3,by simp⟩).mp h)
  have l5 : L (v 5)=false := Bool.eq_false_iff.mpr fun h =>
    (by decide : ¬(5:Nat)%2=0) ((t.seed.atLabel ⟨5,by simp⟩).mp h)
  have sub : Q.toFinset ⊆ (verts B).toFinset :=
    fun _ m => List.mem_toFinset.mpr (t.seed.sub (List.mem_toFinset.mp m))
  have ed : e c g (restrict Q.toFinset) =
      5+extra c g (v 0) (v 3)+extra c g (v 0) (v 5)+extra c g (v 2) (v 5)+extra c g (v 4) (v 1) := by
    have ch := t.seed.chain
    simp only [List.isChain_cons_cons,List.isChain_singleton,and_true] at ch
    obtain ⟨a,b,p,d,f⟩ := ch
    rw [t.seed.induced sub]
    unfold links shore
    simp only [sum_filter,Q,List.sum_toFinset _ t.seed.nd,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,arc,extra,l0,l1,l2,l3,l4,l5,a,p,f,c.symmetric (v 2) (v 1),b,
      c.symmetric (v 4) (v 3),d,c.symmetric (v 0) (v 3),c.symmetric (v 0) (v 5),
      c.symmetric (v 2) (v 5),c.symmetric (v 4) (v 1)]
    simp
    omega
  have cnt : contacts c x g Q =
      2+extra c g x (v 1)+extra c g x (v 2)+extra c g x (v 3)+extra c g x (v 4) := by
    have hd : c.color x (v 0)=g := by rw [show v 0=a from Option.some.inj t.seed.head];exact t.first
    have tl : c.color x (v 5)=g := by
      rw [c.symmetric,show v 5=d from Option.some.inj t.seed.last];exact t.last
    simp [contacts,Q,List.countP_cons,extra,hd,tl,c.symmetric (v 1) x,c.symmetric (v 2) x,
      c.symmetric (v 3) x,c.symmetric (v 4) x]
    omega
  change 12 ≤ e c g (restrict Q.toFinset)+contacts c x g Q at low
  rw [ed,cnt] at low
  refine ⟨by unfold rich;omega,?_⟩
  by_contra! bad
  obtain ⟨a,b,p⟩ := bad
  have left : 4 ≤ #(hot c g B L x Q false) := by
    apply t.corner (b:=false) (i:=⟨0,by simp⟩) l0
    change (∑ j ∈ Q.toFinset, arc c g L (v 0) j) ≤ 1
    unfold Q
    rw [List.sum_toFinset _ t.seed.nd]
    simp [arc,l0,l1,l2,l3,l4,l5,c.symmetric (v 0) (v 3),c.symmetric (v 0) (v 5),a,b]
    split <;> omega
  have right : 4 ≤ #(hot c g B L x Q true) := by
    apply t.corner (b:=true) (i:=⟨5,by simp⟩) l5
    change (∑ j ∈ Q.toFinset, arc c g L (v 5) j) ≤ 1
    unfold Q
    rw [List.sum_toFinset _ t.seed.nd]
    simp [arc,l0,l1,l2,l3,l4,l5,b,p]
    split <;> omega
  have q : 13 ≤ e c g (restrict Q.toFinset)+contacts c x g Q := high right left
  have bd (u w) : extra c g u w ≤ 1 := by unfold extra;split <;> omega
  rw [ed] at q
  have top : contacts c x g Q ≤ 6 := List.countP_le_length
  have tail := bd (v 4) (v 1)
  simp only [extra,if_neg a,if_neg b,if_neg p] at q tail
  omega
end Trial

def zone (c : Coloring 33) (g : Color) (L : Mask 33) (U : Group) (i : Vertex 33) :=
  U.filter fun j => L i ≠ L j ∧ c.color i j = g

theorem zone_card (c : Coloring 33) (g : Color) (L : Mask 33) (U : Group) (i : Vertex 33) :
    #(zone c g L U i) = deg c g L U i := by
  simp only [zone,deg,arc,sum_boole,Nat.cast_id]

def hv (c : Coloring 33) (g : Color) (P : List (Vertex 33)) (U : Group) :=
  U.filter fun i => 2 ≤ count c g P i

structure Locked (c : Coloring 33) (g : Color) (B L R : Mask 33)
    (x a d : Vertex 33) (P : List (Vertex 33)) : Prop where
  trial : Trial c g B L R x a d P
  len : P.length=6
  independent : ∀ u ∈ positive c g P (exterior B P),
    ∀ z ∈ zone c g L (exterior B P) u, z ∉ positive c g P (exterior B P)
  shared : ∀ u ∈ positive c g P (exterior B P),
    ∀ w ∈ positive c g P (exterior B P), u ≠ w →
    ∀ z ∈ zone c g L (exterior B P) u, z ∈ zone c g L (exterior B P) w →
    count c g P u = 1 ∧ count c g P w = 1 ∧ labels c g P u = labels c g P w

private theorem representatives {α : Type} (S : Group)
    (f : Vertex 33 → α) :
    ∃ D ⊆ S, Set.InjOn f D ∧ ∀ y ∈ S, ∃ z ∈ D, f z=f y := by
  classical
  let A := S.powerset.filter fun U : Group => Set.InjOn f U
  have h : ∅ ∈ A := by simp [A]
  obtain ⟨D,m,top⟩ := exists_max_image A Finset.card ⟨_,h⟩
  obtain ⟨s,i⟩ := mem_filter.mp m
  have sub := mem_powerset.mp s
  refine ⟨D,sub,i,?_⟩
  intro y my
  by_contra! bad
  have no : y ∉ D := fun p => bad y p rfl
  have u : insert y D ∈ A := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset my sub),?_⟩
    intro p hp q hq e
    rcases mem_insert.mp hp with rfl|h <;> rcases mem_insert.mp hq with rfl|k
    · rfl
    · exact False.elim (bad q k e.symm)
    · exact False.elim (bad p h e)
    exact i h k e
  have a := top _ u
  rw [card_insert_of_notMem no] at a
  omega

namespace Locked
variable (k : Locked c g B L R x a d P)
include k

theorem rooms {D : Group} (sub : D ⊆ positive c g P (exterior B P))
    (inj : Set.InjOn (labels c g P) D)
    (h : ∀ i ∈ D, count c g P i=1) :
    let U := exterior B P
    let T := positive c g P U
    let H := hv c g P U
    let Z := U \ T
    let f := deg c g L U
    (∑ i ∈ H, f i) + 4*#D ≤ #Z ∧
      (∀ b, 2*#(shore H L (!b)) ≤ #(shore Z L b)) := by
  intro U T H Z f
  let N := zone c g L U
  have ht : H ⊆ T := fun i hi => by
    obtain ⟨m,a⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨m,show 0 < count c g P i by omega⟩
  have sep : Disjoint H D := by
    apply disjoint_left.mpr
    intro i hi di
    have u := (mem_filter.mp hi).2
    have v := h _ di;omega
  have ts : H ∪ D ⊆ T := union_subset ht sub
  have dis : ((H ∪ D : Group) : Set (Vertex 33)).PairwiseDisjoint N := by
    intro i mi j mj ne
    apply disjoint_left.mpr
    intro z zi zj
    obtain ⟨a,b,e⟩ := k.shared i (ts mi) j (ts mj) ne z zi zj
    have only {i} (m : i ∈ H ∪ D) (e : count c g P i=1) : i ∈ D := by
      refine (mem_union.mp m).resolve_left ?_
      intro l;have := (mem_filter.mp l).2;omega
    exact ne (inj (only mi a) (only mj b) e)
  have counting (A : Group) (p : A ⊆ H ∪ D) :
      (∑ i ∈ A, f i) = #(A.biUnion N) := by
    rw [card_biUnion (show (A : Set (Vertex 33)).PairwiseDisjoint N from
      fun _ mi _ mj => dis (p mi) (p mj))]
    exact sum_congr rfl fun i _ => (zone_card _ _ _ _ _).symm
  have into {i j} (mi : i ∈ T) (mj : j ∈ N i) : j ∈ Z :=
    mem_sdiff.mpr ⟨(mem_filter.mp mj).1,k.independent i mi j mj⟩
  constructor
  · have cap : (∑ i ∈ H ∪ D, f i) ≤ #Z := by
      rw [counting _ (Subset.refl _)]
      apply card_le_card
      intro j mj
      obtain ⟨i,mi,r⟩ := mem_biUnion.mp mj
      exact into (ts mi) r
    rw [sum_union sep] at cap
    have floor : 4*#D ≤ ∑ i ∈ D, f i := by
      rw [Nat.mul_comm,← Nat.nsmul_eq_mul,←sum_const]
      apply sum_le_sum
      intro i mi
      have m := (mem_filter.mp (sub mi)).1
      have a := k.trial.seed.degreeSplit (List.mem_toFinset.mp (mem_sdiff.mp m).1)
      have b : (∑ j ∈ P.toFinset, arc c g L i j) ≤ count c g P i := by
        rw [pathCount c g i k.trial.seed.nd]
        simp only [arc,sum_boole,Nat.cast_id]
        exact card_le_card fun j mj => mem_filter.mpr
          ⟨(mem_filter.mp mj).1,(mem_filter.mp mj).2.2⟩
      change 5 ≤ f i + _ at a
      have := h _ mi
      omega
    omega
  intro b
  have su : shore H L (!b) ⊆ H := filter_subset ..
  have bound : 2*#(shore H L (!b)) ≤ ∑ i ∈ shore H L (!b), f i := by
    rw [Nat.mul_comm,← Nat.nsmul_eq_mul,←sum_const]
    exact sum_le_sum fun i mi => k.trial.seed.exteriorDegree (mem_filter.mp (su mi)).1
  rw [counting _ (su.trans subset_union_left)] at bound
  apply bound.trans (card_le_card ?_)
  intro j mj
  obtain ⟨i,mi,r⟩ := mem_biUnion.mp mj
  refine mem_filter.mpr ⟨into (ht (su mi)) r,?_⟩
  have e := (mem_filter.mp r).2.1
  rw [(mem_filter.mp mi).2] at e
  revert e;cases b <;> cases L j <;> simp

theorem margin :
    let U := exterior B P
    let T := positive c g P U
    let H := hv c g P U
    let S := T \ H
    let f := deg c g L U
    2*#H ≤ (∑ i ∈ H, f i) ∧ 16 ≤ 3*#H + #S ∧
      64 ≤ 3*(∑ i ∈ H, f i) + 4*#S := by
  intro U T H S f
  have ht : H ⊆ T := fun i hi => by
    obtain ⟨m,a⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨m,show 0 < count c g P i by omega⟩
  have hu : H ⊆ U := filter_subset ..
  have tt : T ⊆ U := filter_subset ..
  have singleton (i) (mi : i ∈ S) : count c g P i=1 := by
    obtain ⟨p,n⟩ := mem_sdiff.mp mi
    obtain ⟨u,l⟩ := mem_filter.mp p
    have : ¬2 ≤ count c g P i := fun a => n (mem_filter.mpr ⟨u,a⟩)
    omega
  have total : (∑ i ∈ U, count c g P i) = (∑ i ∈ H, count c g P i) + #S := by
    have a : (∑ i ∈ T, count c g P i) = (∑ i ∈ U, count c g P i) := by
      apply sum_subset tt
      intro i mi e
      exact Nat.eq_zero_of_not_pos fun h => e (mem_filter.mpr ⟨mi,h⟩)
    rw [←a,←union_sdiff_of_subset ht,sum_union disjoint_sdiff]
    have eq : (∑ i ∈ S, count c g P i)=∑ _i ∈ S, (1:Nat) := sum_congr rfl singleton
    rw [eq,sum_const];simp
  have cap (i) (mi : i ∈ H) : count c g P i ≤ 3 := by
    have a := k.trial.seed.countBound (hu mi)
    unfold Seed.threshold at a
    rw [k.len] at a
    split at a <;> exact a
  have m : 16+loss c g L U ≤ (∑ i ∈ H, count c g P i) + #S := by
    have a := k.trial.totals.2.2.1
    change 4*P.length+1+loss c g L U ≤ _+(∑ i ∈ U, count c g P i) at a
    have b := k.trial.cap
    rw [k.len,total] at a
    rw [k.len] at b
    omega
  refine ⟨?_,?_,?_⟩
  · rw [Nat.mul_comm,←Nat.nsmul_eq_mul,←sum_const]
    exact sum_le_sum fun i mi => k.trial.seed.exteriorDegree (hu mi)
  · have q : (∑ i ∈ H, count c g P i) ≤ ∑ _i ∈ H, (3:Nat) := sum_le_sum cap
    rw [sum_const,Nat.nsmul_eq_mul] at q
    omega
  · have q : (∑ i ∈ H, 4*count c g P i) ≤ (∑ i ∈ H, (3*f i + 4*(4-f i))) := by
      apply sum_le_sum
      intro i mi
      have := cap _ mi
      omega
    rw [←Finset.mul_sum,sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at q
    have r : (∑ i ∈ H, (4-f i)) ≤ loss c g L U := sum_le_sum_of_subset hu
    omega

theorem sizes (avoid : ¬HasMonoCycle c 9) (b : Bool) :
    3 ≤ #(shore P.toFinset L b) ∧ #(shore (exterior B P) L b) ≤ 13 := by
  have three : 3 ≤ #(shore P.toFinset L b) := by
    obtain ⟨d,e⟩ := splitShore P.toFinset L
    have q := card_union_of_disjoint d
    rw [e,List.toFinset_card_of_nodup k.trial.seed.nd,k.len] at q
    have l := k.trial.seed.shoreBound true
    have r := k.trial.seed.shoreBound false
    rw [k.len] at l r
    change _ ≤ 3 at l
    change _ ≤ 3 at r
    cases b <;> omega
  let T := if b then L else R
  have inside : shore P.toFinset L b ∪ shore (exterior B P) L b ⊆ (verts T).toFinset := by
    intro i mi
    have p : i ∈ (verts B).toFinset ∧ L i=b := by
      rcases mem_union.mp mi with m|m
      · obtain ⟨q,e⟩ := mem_filter.mp m
        exact ⟨List.mem_toFinset.mpr (k.trial.seed.sub (List.mem_toFinset.mp q)),e⟩
      obtain ⟨q,e⟩ := mem_filter.mp m
      exact ⟨(mem_sdiff.mp q).1,e⟩
    have v := mem_verts.mp (List.mem_toFinset.mp p.1)
    rw [← k.trial.seed.core.union] at v
    apply List.mem_toFinset.mpr
    apply mem_verts.mpr
    cases b <;> simp_all only [T,join,Bool.or_eq_true,Bool.false_eq_true,false_or,if_false,if_true]
  have sep : Disjoint (shore P.toFinset L b) (shore (exterior B P) L b) := by
    apply disjoint_left.mpr
    intro i m n
    exact (mem_sdiff.mp (mem_filter.mp n).1).2 (mem_filter.mp m).1
  have bd := card_le_card inside
  rw [card_union_of_disjoint sep,List.toFinset_card_of_nodup (distinctVerts _),verts_length] at bd
  obtain ⟨l,r,_⟩ := k.trial.seed.core.sizeBounds avoid (even14OfAvoid avoid)
  refine ⟨three,?_⟩
  unfold T at bd;split at bd <;> omega

theorem force (avoid : ¬HasMonoCycle c 9)
    {D : Group} (small : #D ≤ 2) (one : ∀ i ∈ D, count c g P i=1)
    (cover : ∀ y ∈ positive c g P (exterior B P) \ hv c g P (exterior B P),
       ∃ z ∈ D, labels c g P z = labels c g P y) (b : Bool) :
    2 ≤ #(shore (hv c g P (exterior B P)) L b) := by
  let M := D.biUnion (labels c g P)
  have few : #(M.image P.get) ≤ 2 := by
    apply card_image_le.trans
    have e : (∑ i ∈ D, #(labels c g P i)) = ∑ _i ∈ D, (1:Nat) := sum_congr rfl one
    rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at e
    exact card_biUnion_le.trans (e.le.trans small)
  have miss : ¬ shore P.toFinset L (!b) ⊆ M.image P.get := by
    intro e
    have a := (k.sizes avoid (!b)).1.trans (card_le_card e)
    omega
  obtain ⟨y,my,ny⟩ := not_subset.mp miss
  obtain ⟨r,h⟩ := mem_filter.mp my
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp r)
  have lower : 2 ≤ need P.length b := by
    rw [k.len];cases b <;> decide
  apply (lower.trans (k.trial.seed.labelFloor j h)).trans
  apply card_le_card
  intro w mw
  obtain ⟨a,e⟩ := mem_filter.mp mw
  obtain ⟨m,l⟩ := mem_filter.mp a
  refine mem_filter.mpr ⟨?_,l⟩
  by_contra bad
  obtain ⟨z,mz,f⟩ := cover w (mem_sdiff.mpr ⟨m,bad⟩)
  exact ny (mem_image.mpr ⟨j,mem_biUnion.mpr ⟨z,mz,by rwa [f]⟩,rfl⟩)

theorem singleSide {u w : Vertex 33} (mu : u ∈ positive c g P (exterior B P))
    (mw : w ∈ positive c g P (exterior B P))
    (e : labels c g P u=labels c g P w) : L u=L w := by
  obtain ⟨p,h⟩ := mem_filter.mp mu
  obtain ⟨j,mj⟩ := card_pos.mp h
  have n : j ∈ labels c g P w := by rwa [←e]
  have side {z} (mz : z ∈ exterior B P) (hit : j ∈ labels c g P z) :
      L z ≠ L (P.get j) := by
    obtain ⟨a,s⟩ := mem_sdiff.mp mz
    exact k.trial.seed.acrossCore (List.mem_toFinset.mp a) (k.trial.seed.sub (P.get_mem j))
      (fun eq => s (List.mem_toFinset.mpr (eq.symm ▸ P.get_mem j))) (mem_filter.mp hit).2
  have a := side p mj
  have b := side (mem_filter.mp mw).1 n
  revert a b;cases L u <;> cases L w <;> cases L (P.get j) <;> simp

theorem impossible (avoid : ¬HasMonoCycle c 9) : False := by
  let U := exterior B P
  let T := positive c g P U
  let H := hv c g P U
  let S := T \ H
  let Z := U \ T
  let E := ∑ i ∈ H, deg c g L U i
  have ht : H ⊆ T := fun i hi => by
    obtain ⟨m,a⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨m,show 0 < count c g P i by omega⟩
  have tt : T ⊆ U := filter_subset ..
  have st : S ⊆ T := sdiff_subset
  have total : #H+#S+#Z ≤ 26 := by
    have a : #S+#H=#T := card_sdiff_add_card_eq_card ht
    have b : #Z+#T=#U := card_sdiff_add_card_eq_card tt
    have l : P.length+#U=size B := k.trial.totals.1
    have r := (k.trial.seed.core.sizeBounds avoid (even14OfAvoid avoid)).2.2
    rw [k.len] at l;omega
  obtain ⟨D,sub,inj,cover⟩ := representatives S (labels c g P)
  have one (i) (mi : i ∈ D) : count c g P i=1 := by
    obtain ⟨p,n⟩ := mem_sdiff.mp (sub mi)
    obtain ⟨u,l⟩ := mem_filter.mp p
    have : ¬2 ≤ count c g P i := fun a => n (mem_filter.mpr ⟨u,a⟩)
    omega
  obtain ⟨cap,side⟩ := k.rooms (sub.trans st) inj one
  obtain ⟨minD,minA,minW⟩ := k.margin
  change E+4*#D ≤ #Z at cap
  change 2*#H ≤ E at minD
  change 16 ≤ 3*#H+#S at minA
  change 64 ≤ 3*E+4*#S at minW
  have small : #D ≤ 2 := by omega
  have both (b) : 2 ≤ #(shore H L b) := k.force avoid small one cover b
  have heavy : 4 ≤ #H := by
    obtain ⟨d,e⟩ := splitShore H L
    have q := card_union_of_disjoint d
    rw [e] at q
    have a := both true
    have b := both false
    omega
  have nonempty : 0 < #S := by omega
  obtain ⟨w,mw⟩ := card_pos.mp nonempty
  obtain ⟨u,mu,hu⟩ := cover w mw
  have unique : #D ≤ 1 := by omega
  have few : #S ≤ 9 := by
    let b := L w
    have inS : S ⊆ shore U L b := by
      intro y my
      obtain ⟨z,mz,e⟩ := cover y my
      have eq := card_le_one.mp unique _ mz _ mu
      subst z
      exact mem_filter.mpr ⟨tt (st my),k.singleSide (st my) (st mw) (e.symm.trans hu)⟩
    have jt : S ∪ shore Z L b ⊆ shore U L b :=
      union_subset inS fun _ m => mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp m).1).1,
        (mem_filter.mp m).2⟩
    have sep : Disjoint S (shore Z L b) :=
      disjoint_left.mpr fun _ m n => (mem_sdiff.mp (mem_filter.mp n).1).2 (st m)
    have bd := (card_le_card jt).trans (k.sizes avoid b).2
    rw [card_union_of_disjoint sep] at bd
    have two := both (!b)
    have rooms : 2*#(shore H L (!b)) ≤ #(shore Z L b) := side b
    omega
  have pos : 0 < #D := card_pos.mpr ⟨u,mu⟩
  omega

end Locked

def arch (c : Coloring 33) (g : Color) (B : Mask 33) (x : Vertex 33) (q : Nat) :=
  ∃ a d, c.color x a=g ∧ c.color d x=g ∧ PathOn c g B a d q

private theorem longest (avoid : ¬ HasMonoCycle c 9) (out : B x=false)
    (start : ∃ q : Nat, (q=4 ∨ q=6) ∧ arch c g B x q) :
    ∃ q : Nat, (q=4 ∨ q=6) ∧ arch c g B x q ∧ ¬ arch c g B x (q+2) := by
  by_cases h : arch c g B x 6
  · refine ⟨6,Or.inr rfl,h,?_⟩
    rintro ⟨a,d,e,f,p⟩
    exact avoid (closeEar (W:=[x]) p (by simp) (by simpa) rfl rfl rfl (by simp) f e)
  obtain ⟨q,r|r,p⟩ := start
  · subst q;exact ⟨4,Or.inl rfl,p,h⟩
  subst q;exact False.elim (h p)

theorem trialOfArch (s : Setup c g B L R) (out : B x=false)
    {q : Nat} (len : q=4 ∨ q=6) (h : L a=true)
    (f : c.color x a=g) (l : c.color d x=g) (p : PathOn c g B a d q)
    (block : ¬ arch c g B x (q+2)) :
    ∃ P, Trial c g B L R x a d P := by
  obtain ⟨P,nd,sub,rfl,hd,tl,ch⟩ := p
  refine ⟨P,⟨s,h,nd,sub,hd,tl,ch,by omega,by omega,fun r => block ⟨a,d,f,l,r⟩⟩,
    len,out,f,l,?_⟩
  intro Q n m e chain
  have nz : Q ≠ [] := by intro w;rw [w,List.length_nil] at e;omega
  obtain ⟨beg,rest⟩ := List.isChain_cons.mp chain
  obtain ⟨mid,_,fin⟩ := List.isChain_append.mp rest
  refine block ⟨Q.head nz,Q.getLast nz,beg _ ?_,fin _ ?_ x rfl,
    Q,n,m,e,List.head?_eq_some_head nz,List.getLast?_eq_some_getLast nz,mid⟩
  · rw [List.head?_append,List.head?_eq_some_head nz];rfl
  exact List.getLast?_eq_some_getLast nz

theorem select (s : Setup c g B L R) (avoid : ¬ HasMonoCycle c 9) (out : B x=false)
    (start : ∃ q : Nat, (q=4 ∨ q=6) ∧ arch c g B x q) :
    ∃ a d P, Trial c g B L R x a d P ∨ Trial c g B R L x a d P := by
  obtain ⟨q,len,⟨a,d,f,l,p⟩,block⟩ := longest avoid out start
  have part : L a=true ∨ R a=true := by
    obtain ⟨P,_,sub,_,hd,_⟩ := p
    have m := mem_verts.mp (sub (List.mem_of_mem_head? hd))
    rwa [←s.union,join,Bool.or_eq_true] at m
  rcases part with h|h
  · obtain ⟨P,t⟩ := trialOfArch s out len h f l p block
    exact ⟨a,d,P,Or.inl t⟩
  obtain ⟨P,t⟩ := trialOfArch (Ear.flipSetup s) out len h f l p block
  exact ⟨a,d,P,Or.inr t⟩

namespace Trial
variable (t : Trial c g B L R x a d P)
include t

theorem lock (len : P.length=6)
    (low : 12 ≤ e c g (restrict P.toFinset)+contacts c x g P)
    (high : 4 ≤ #(hot c g B L x P true) → 4 ≤ #(hot c g B L x P false) →
      13 ≤ e c g (restrict P.toFinset)+contacts c x g P) :
    Locked c g B L R x a d P := by
  let v := fun i : Fin 6 => P.get (i.cast len.symm)
  have eq : P = [v 0,v 1,v 2,v 3,v 4,v 5] := by
    apply List.ext_get len
    intro n hn _
    have cases : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  obtain ⟨bd,good⟩ := t.chord v eq low high
  have forbid {u w} (mu : u ∈ exterior B P) (mw : w ∈ exterior B P)
      (ne : u ≠ w) {i j : Fin P.length}
      (hit : i ∈ labels c g P u) (hit' : j ∈ labels c g P w) (ij : i ≠ j) :
      ¬ ((i.val%2 ≠ j.val%2 ∧ c.color u w=g) ∨
          (i.val%2 = j.val%2 ∧ ∃ z ∈ exterior B P, z ≠ u ∧ z ≠ w ∧
            c.color u z=g ∧ c.color z w=g)) := by
    intro h
    exact t.detour v eq bd good mu mw ne (i.cast len) (j.cast len)
      (fun p => ij (Fin.cast_injective len p)) (mem_filter.mp hit).2 (mem_filter.mp hit').2 h
  have side {u} (mu : u ∈ exterior B P) {i : Fin P.length} (hit : i ∈ labels c g P u) :
      L u=true ↔ (i.val+1)%2=0 := (t.label mu (oldHit hit)).2.1
  refine ⟨t,len,?_,?_⟩
  · intro u mu w mw pos
    obtain ⟨m,s,e⟩ := mem_filter.mp mw
    obtain ⟨n,h⟩ := mem_filter.mp mu
    obtain ⟨i,hi⟩ := card_pos.mp h
    obtain ⟨j,hj⟩ := card_pos.mp (mem_filter.mp pos).2
    have diff : i.val%2 ≠ j.val%2 := by
      have a := side n hi
      have b := side m hj
      revert s a b
      cases L u <;> cases L w <;> simp <;> omega
    exact forbid n m (fun e => s (congrArg L e)) hi hj (fun p => diff (by rw [p]))
      (Or.inl ⟨diff,e⟩)
  · intro u mu w mw ne z zu zw
    obtain ⟨m,s,e⟩ := mem_filter.mp zu
    obtain ⟨_,s',e'⟩ := mem_filter.mp zw
    obtain ⟨a,h⟩ := mem_filter.mp mu
    obtain ⟨b,h'⟩ := mem_filter.mp mw
    have same (i) (hi : i ∈ labels c g P u) (j) (hj : j ∈ labels c g P w) : i=j := by
      have p : i.val%2=j.val%2 := by
        have r := side a hi
        have q := side b hj
        revert s s' r q
        cases L u <;> cases L w <;> cases L z <;> simp <;> omega
      by_contra ij
      exact forbid a b ne hi hj ij (Or.inr ⟨p,z,m,fun e => s (congrArg L e.symm),
        fun e => s' (congrArg L e.symm),e,(c.symmetric _ _).trans e'⟩)
    obtain ⟨i,hi⟩ := card_pos.mp h
    obtain ⟨j,hj⟩ := card_pos.mp h'
    have eq := same i hi j hj
    subst j
    have au : labels c g P u={i} := eq_singleton_iff_unique_mem.mpr
      ⟨hi,fun l ml => same _ ml _ hj⟩
    have aw : labels c g P w={i} := eq_singleton_iff_unique_mem.mpr
      ⟨hj,fun l ml => (same _ hi _ ml).symm⟩
    exact ⟨card_eq_one.mpr ⟨_,au⟩,card_eq_one.mpr ⟨_,aw⟩,au.trans aw.symm⟩

theorem impossible (avoid : ¬ HasMonoCycle c 9) (big : 27 ≤ size B)
    (five : 5 ≤ contacts c x g (verts B))
    (twelve : size B=32 → 12 ≤ contacts c x g (verts B))
    (mass : 352 ≤ 2*e c g B + 2*size (Nine.outside B)*contacts c x g (verts B) +
      size (Nine.outside B)*(size (Nine.outside B)-1)) : False := by
  obtain ⟨len,low,high⟩ := t.residual avoid big five twelve mass
  exact (t.lock len low high).impossible avoid

end Trial
end Erdos556.Nine.Large

namespace Erdos556.Nine
open Core Repair
/-- The large-core alternative is impossible, with no prescribed path
or auxiliary extremal assertion taken as a premise. -/
theorem largeImpossible {c : Coloring 33} {g : Color} {B L R : Mask 33}
    (s : Setup c g B L R) (avoid : ¬ HasMonoCycle c 9) (big : 27 ≤ size B) : False := by
  obtain ⟨x,out,five,twelve,mass,q,len,a,_,d,_,f,l,p⟩ := largeSeed s avoid big
  obtain ⟨_,_,_,t|t⟩ := Large.select s avoid out ⟨q,len,a,d,f,l,p⟩
  · exact t.impossible avoid big five twelve mass
  exact t.impossible avoid big five twelve mass
end Erdos556.Nine

#print axioms Erdos556.Nine.Large.Locked.impossible
#print axioms Erdos556.Nine.Large.Trial.lock
#print axioms Erdos556.Nine.largeImpossible
