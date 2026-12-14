import Erdos556.NineSeed

/-! Supplement H: a short mixed ear for a large bipartite optimum.
At order 27, the low-contact case forces an edge count strong enough to
run the elementary prescribed-path argument. Above the contact threshold
we use radius-three balls and strict deletion; this avoids any unproved
path theorem. -/
namespace Erdos556.Nine

open Core Repair Detour Detour.Start

variable {c : Coloring 33} {g : Color} {B L R : Mask 33}
  {U V X Y : Group} {a d i j x y : Vertex 33} {P : List (Vertex 33)}

namespace LargeSeed

/-! The same aggregate counts as in NineContact, now at exactly 27
vertices. The stronger hypothesis e(B) ≥ 137 replaces the strict
order-dependent lower bound on e(B). -/
open Price

private def exteriorOrder (q : Nat) := 27-q
private def test27 (q X Y : Nat) : Prop :=
  r q ≤ X → Price.y q ≤ Y → X+Y ≤ exteriorOrder q → T q ≤ h q*X + H q*Y →
  3*((exteriorOrder q-mx q X-my q Y)*(exteriorOrder q-mx q X-my q Y)) +
    8*min (X*(Y-Price.y q)) (Y*(X-r q)) + 4*((H q-1)*exteriorOrder q) + 12*(X+Y) <
  12*(137-h q*H q) + 12*((X-mx q X)*(Y-my q Y))

private instance (q X Y : Nat) : Decidable (test27 q X Y) := by unfold test27; infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
private theorem allRows : ∀ q : Fin 3, ∀ X Y : Fin 24, test27 (q.val+4) X.val Y.val := by
  decide +kernel

private theorem square (a b : Nat) : 4*(a*b) ≤ (a+b)*(a+b) := by
  rcases Nat.le_total a b with t|t
  · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le t
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm w a]
    omega
  · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le t
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm w b]
    omega

private theorem blocked27 {q m X Y u v A E Z : Nat}
    (ql : 4 ≤ q) (qh : q ≤ 6) (hi : q+m = 27)
    (parts : m = X+u+Y+v)
    (left : r q ≤ X) (right : Price.y q ≤ Y)
    (floor : T q ≤ A) (cap : A ≤ h q*X + H q*Y)
    (profit : 137-h q*H q ≤ A+E+Z)
    (positive : E ≤ min (X*(Y-Price.y q)) (Y*(X-r q)))
    (zero : Z ≤ u*v+u*(Y-my q Y)+(X-mx q X)*v)
    (contact : 3*A+E ≤ (H q-1)*m + 3*(X+Y)) : False := by
  have row : test27 q X Y := by
    have t := allRows ⟨q-4,by omega⟩ ⟨X,by omega⟩ ⟨Y,by omega⟩
    change test27 (q-4+4) X Y at t
    rwa [Nat.sub_add_cancel ql] at t

  have mn : m = exteriorOrder q := by unfold exteriorOrder; omega
  specialize row left right (by omega) (floor.trans cap)
  let d := mx q X + my q Y
  have eq : u+(X-mx q X)+(v+(Y-my q Y)) = m-d := by
    unfold d mx my
    omega
  have sq := square (u+(X-mx q X)) (v+(Y-my q Y))
  rw [eq,Nat.add_mul,Nat.mul_add u,Nat.mul_add (X-mx q X)] at sq
  have a : m - mx q X - my q Y = m - d := by unfold d; omega
  rw [←mn,a] at row
  omega

private theorem coreEdges (s : Seed c g B L R P x y) (dense : 137 ≤ e c g B) :
    let U := exterior B P
    let A := ∑ i ∈ U, count c g P i
    P.length + U.card = size B ∧ Price.T P.length ≤ A ∧
    137 - Price.h P.length*Price.H P.length ≤ A + links c g L (shore U L true) (shore U L false) := by
  intro U A
  let W := P.toFinset
  have sub : W ⊆ (verts B).toFinset :=
    fun _ m => List.mem_toFinset.mpr (s.sub (List.mem_toFinset.mp m))
  have us : U ⊆ (verts B).toFinset := Finset.sdiff_subset
  have ap : Disjoint U W := Finset.sdiff_disjoint
  have sep : Apart (restrict U) (restrict W) := fun _ m =>
    decide_eq_false (Finset.disjoint_left.mp ap (of_decide_eq_true m))
  have eq : join (restrict U) (restrict W) = B := by
    funext i
    cases h : B i <;> by_cases m : i ∈ P
    · exact False.elim (Bool.false_ne_true (h.symm.trans (mem_verts.mp (s.sub m))))
    all_goals simp [join,restrict,U,W,exterior,h,m]
  have len : size (restrict W) = P.length := (sizeRestrict _).trans
    (List.toFinset_card_of_nodup s.nd)
  have sizeEq := size_join sep
  rw [eq,len,sizeRestrict] at sizeEq
  have cap : e c g (restrict W) ≤ Price.h P.length * Price.H P.length := by
    rw [s.induced sub,linksSym]
    exact (linkCap _ _ _ _ _).trans (Nat.mul_le_mul (s.shoreBound false) (s.shoreBound true))
  have cutEq : cut c g (restrict U) (restrict W) = A := by
    rw [s.cutLinks ap us sub]
    apply Finset.sum_congr rfl
    intro i m
    rw [pathCount c g i s.nd]
    simp only [arc,Finset.sum_boole,Nat.cast_id]
    congr 1
    ext j
    simp only [Finset.mem_filter]
    exact ⟨fun p => ⟨p.1,p.2.2⟩,
      fun p => ⟨p.1,s.acrossCore (List.mem_toFinset.mp (us m)) (List.mem_toFinset.mp (sub p.1))
        (fun t => Finset.disjoint_left.mp ap m (t.symm ▸ p.1)) p.2,p.2⟩⟩
  have lo := s.low
  have high := s.high
  have opt := s.core.opt
  rw [←eq] at opt
  have deleted := bip_deletion opt sep (by omega)
  rw [len,cutEq] at deleted
  have total := e_join c g sep
  rw [eq,s.induced us,cutEq] at total
  have gain := s.core.strict (by omega)
  have small : Price.h P.length * Price.H P.length ≤ 4*P.length := by
    apply le_trans (Nat.mul_le_mul_right _ (show Price.h P.length ≤ 4 by unfold Price.h; omega))
    exact Nat.mul_le_mul_left _ (by unfold Price.H; omega)
  unfold Price.T
  omega

private theorem activeCap (s : Seed c g B L R P x y) :
    (∑ i ∈ exterior B P, count c g P i) ≤
    Price.h P.length*(active c g B L P true).card +
    Price.H P.length*(active c g B L P false).card := by
  let U := exterior B P
  let V := positive c g P U
  have eq : (∑ i ∈ V, count c g P i) = ∑ i ∈ U, count c g P i := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro z m n
    exact Nat.eq_zero_of_not_pos (fun t => n (Finset.mem_filter.mpr ⟨m,t⟩))
  obtain ⟨ap,u⟩ := splitShore V L
  rw [←eq,←u,Finset.sum_union ap]
  have bd (b : Bool) : (∑ i ∈ shore V L b, count c g P i) ≤
      (if b then Price.h P.length else Price.H P.length)*(shore V L b).card := by
    rw [Nat.mul_comm,←smul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro i m
    obtain ⟨t,k⟩ := Finset.mem_filter.mp m
    have v := s.countBound (Finset.mem_filter.mp t).1
    rw [Seed.threshold,k] at v
    exact v
  exact Nat.add_le_add (bd true) (bd false)

private theorem partition (c : Coloring 33) (g : Color) (B L : Mask 33)
    (P : List (Vertex 33)) (b : Bool) :
    Disjoint (active c g B L P b) (cold c g B L P b) ∧
    active c g B L P b ∪ cold c g B L P b = shore (exterior B P) L b := by
  constructor
  · apply Finset.disjoint_left.mpr
    intro i m n
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp n).1).2
      (Finset.mem_filter.mp (Finset.mem_filter.mp m).1).2
  · ext i
    by_cases h : 0 < count c g P i <;> simp [cold,active,positive,shore,h] <;> grind
private theorem notBlocked (s : Seed c g B L R P x y)
    (hi : size B = 27) (dense : 137 ≤ e c g B) : False := by
  let U := exterior B P
  let V := positive c g P U
  let X := active c g B L P true
  let Y := active c g B L P false
  let D := cold c g B L P true
  let F := cold c g B L P false
  let Z := links c g L D F + links c g L D Y + links c g L F X
  let E := links c g L X Y
  let A := ∑ i ∈ U, count c g P i
  obtain ⟨dx,l⟩ : Disjoint X D ∧ X ∪ D = shore U L true := partition _ _ _ _ _ _
  obtain ⟨fy,r⟩ : Disjoint Y F ∧ Y ∪ F = shore U L false := partition _ _ _ _ _ _
  have parts : U.card = X.card + D.card + Y.card + F.card := by
    obtain ⟨ap,eq⟩ := splitShore U L
    have len := Finset.card_union_of_disjoint ap
    rw [eq,←l,←r,Finset.card_union_of_disjoint dx,Finset.card_union_of_disjoint fy] at len
    omega
  have ed : links c g L (shore U L true) (shore U L false) = E + Z := by
    rw [←l,←r,linksAdd _ _ _ dx,linksSym _ _ _ X (Y ∪ F),linksSym _ _ _ D (Y ∪ F),
      linksAdd _ _ _ fy,linksAdd _ _ _ fy,linksSym _ _ _ Y X,linksSym _ _ _ Y D,
      linksSym _ _ _ F D]
    unfold E Z
    omega
  obtain ⟨len,floor,total⟩ := coreEdges s dense
  change P.length + U.card = size B at len
  change 137 - Price.h P.length*Price.H P.length ≤ A + links c g L (shore U L true) (shore U L false) at total
  rw [ed,←Nat.add_assoc] at total
  apply blocked27 (A := A) s.low s.high (by omega) parts
    (s.activeFloor true) (s.activeFloor false) floor (activeCap s) total
  · apply le_min
    · exact s.between false
    · rw [show E = links c g L Y X from linksSym _ _ _ _ _]
      exact s.between true
  · have d : links c g L D Y ≤ D.card*(Y.card-Price.my P.length Y.card) := s.fringe false
    have f : links c g L F X ≤ (X.card-Price.mx P.length X.card)*F.card := by
      rw [Nat.mul_comm]
      exact s.fringe true
    exact Nat.add_le_add (Nat.add_le_add (linkCap _ _ _ _ _) d) f
  · have w : 6*A + links c g L V V ≤ 2*((Price.H P.length-1)*U.card) + 6*V.card :=
      s.totalContact
    have de : links c g L V V = 2*E := acrossSum c g L V
    have pv : V.card = X.card + Y.card := by
      obtain ⟨ap,eq⟩ := splitShore V L
      exact (congrArg Finset.card eq.symm).trans (Finset.card_union_of_disjoint ap)
    rw [de,pv] at w
    omega

theorem extend27 (s : Setup c g B L R) (hi : size B = 27) (dense : 137 ≤ e c g B)
    (first : x ∈ verts L) {q : Nat} (low : 4 ≤ q) (high : q ≤ 6)
    (p : PathOn c g B x y q) : PathOn c g B x y (q+2) := by
  obtain ⟨P,nd,sub,rfl,hd,tl,ch⟩ := p
  by_contra no
  exact notBlocked ⟨s,mem_verts.mp first,nd,sub,hd,tl,ch,low,high,no⟩ hi dense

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

private theorem rowCheck : ∀ a b : Fin 28, a.val+b.val ≤ 27 → 5 ≤ a.val → 5 ≤ b.val →
    2*(b.val+1) + (a.val-4)*(b.val - if a.val ≤ 16 then 5 else 4) < 137 := by
  decide +kernel

theorem four27 (s : Setup c g B L R) (hi : size B = 27) (dense : 137 ≤ e c g B)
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
  have ar : 2*(size R+1) + (size L-4)*(size R - if size L ≤ 16 then 5 else 4) < 137 :=
    rowCheck ⟨size L,by omega⟩ ⟨size R,by omega⟩ (by change size L+size R ≤ 27; omega) l r
  have over := s.strict pos
  unfold W T at *
  omega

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
private theorem layerArithmetic {a b c d u v : Nat}
    (la : 4 ≤ a) (lb : 4 ≤ b) (lc : 4 ≤ c) (ld : 4 ≤ d)
    (hi : 2+a+b+c+d+u+v ≤ 27) :
    1+a+b+c*a+b*d+c*v+u*d+u*v ≤ 4*(2+a+b+c+d+u+v)+4 := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le la
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le lb
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le lc
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ld
  have small : ∀ x y : Fin 10, x.val+y.val ≤ 9 → x.val*y.val ≤ 20 := by decide +kernel
  have cap : (c+b+u)*(a+d+v) ≤ 20 :=
    small ⟨c+b+u,by omega⟩ ⟨a+d+v,by omega⟩ (by change c+b+u+(a+d+v) ≤ 9; omega)
  simp only [Nat.add_mul,Nat.mul_add] at cap ⊢
  omega

private theorem layers {A D : Group} (asub : A ⊆ V) (dsub : D ⊆ U)
    (no : ∀ i ∈ D, ∀ j ∈ A, c.color i j ≠ g)
    (long : ∀ i ∈ reach c g U A, ∀ j ∈ reach c g V D, c.color i j ≠ g)
    (la : 4 ≤ A.card) (ld : 4 ≤ D.card) (ls : 4 ≤ (reach c g U A).card)
    (lt : 4 ≤ (reach c g V D).card) (hi : 2+U.card+V.card ≤ 27) :
    1+A.card+D.card+edges c g U V ≤ 4*(2+U.card+V.card)+4 := by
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

theorem five27 (s : Setup c g B L R) (hi : size B = 27) (dense : 137 ≤ e c g B)
    (ha : a ∈ verts L) (hd : d ∈ verts R) : PathOn c g B a d 6 := by
  by_cases short : PathOn c g B a d 4
  · exact extend27 s hi dense ha (by decide) (by decide) short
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
  have cap : 1+A.card+D.card+edges c g U V ≤ 4*(2+U.card+V.card)+4 :=
    layers (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (fun _ p _ q => apart3 s al dr short p q)
      (fun _ p _ q => apart5 s al dr short long p q) la ld ls lt (eq.le.trans hi.le)
  have cost := total s
  rw [takeOut _ _ _ al,swap _ _ _ (allV R),takeOut _ _ _ dr,swap _ _ V U] at cost
  have upper : (N c g (allV R) a).card ≤ A.card+1 := loseOne c g (allV R) a d
  change e c g B = (N c g (allV R) a).card + (D.card + edges c g U V) at cost
  have gain := s.strict (by omega)
  omega

theorem exclude27 (s : Setup c g B L R) (avoid : ¬HasMonoCycle c 9)
    (hi : size B = 27) (dense : 137 ≤ e c g B) : False := by
  have f := Ear.flipSetup s
  have small := s.strictRange avoid
    (fun _ m _ n => extend27 s hi dense m (by decide) (by decide) (five27 s hi dense m n))
    (fun _ m _ n ne => extend27 s hi dense m (by decide) (by decide) (four27 s hi dense m n ne))
    (fun _ m _ n ne => extend27 f hi dense m (by decide) (by decide) (four27 f hi dense m n ne))
  omega

private theorem shares (s : Setup c g B L R) (x : Vertex 33) :
    contacts c x g (verts L) + contacts c x g (verts R) = contacts c x g (verts B) := by
  have perm : (verts B).Perm (verts L ++ verts R) := s.union ▸ verts_join s.ap
  unfold contacts
  rw [perm.countP_eq,List.countP_append]

private theorem disjointOutside (s : Setup c g B L R) :
    (verts (outside B) ++ verts L).Nodup := by
  refine List.nodup_append.mpr ⟨distinctVerts _,distinctVerts _,?_⟩
  rintro i hi j hj rfl
  have eq := mem_verts.mp (inB s (List.mem_toFinset.mpr hj))
  simp [outside,eq] at hi

private theorem cost {σ : Nat} (s : Setup c g B L R) (avoid : ¬HasMonoCycle c 9)
    (cap : ∀ x ∈ verts (outside B), contacts c x g (verts B) ≤ 4+σ) :
    (12-σ)/2 ≤ size (outside B) := by
  have law := sideLawOfEven (g := g) (by decide : 3 ≤ 4) avoid (even14OfAvoid avoid)
  have floor := correctedAssignment (σ := σ) (by decide : 4 ≤ 4) avoid law
    (by rw [verts_length,verts_length,verts_length,←s.split]; exact outside_count B)
    (disjointOutside s) (disjointOutside (Ear.flipSetup s)) s.fl s.fr
    (fun i hi => (shares s i).le.trans (cap i hi))
  rwa [verts_length] at floor

/-- Take an actual maximizer of the contact count. Its density budget
and the assignment bound are attached to this very same vertex. -/
theorem maximizer (s : Setup c g B L R) (avoid : ¬HasMonoCycle c 9)
    (big : 27 ≤ size B) :
    ∃ x : Vertex 33, B x = false ∧ 5 ≤ contacts c x g (verts B) ∧
      (size B = 32 → 12 ≤ contacts c x g (verts B)) ∧
      352 ≤ 2*e c g B + 2*size (outside B)*contacts c x g (verts B) +
        size (outside B)*(size (outside B)-1) := by
  have M := (s.sizeBounds avoid (even14OfAvoid avoid)).2.2
  have eq := outside_count B
  have nonempty : (allV (outside B)).Nonempty :=
    Finset.card_pos.mp (by rw [allSize]; omega)
  let w := fun x => contacts c x g (verts B)
  obtain ⟨x,hx,hh⟩ := Finset.exists_max_image _ w nonempty
  have out : B x = false := by simpa [allV,outside] using hx
  have bound : ∀ i ∈ verts (outside B), w i ≤ w x := fun i m => hh i (List.mem_toFinset.mpr m)
  have cutBound : cut c g (outside B) B ≤ size (outside B) * w x := by
    rw [cutSum c g (show Apart (outside B) B by simp [Apart,outside]),
      ←List.sum_toFinset _ (distinctVerts _),←allSize,←smul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ hh
  have de := s.dense
  rw [decompose c g B] at de
  have cap := completeCap c g (outside B)
  have density : 352 ≤ 2*e c g B + 2*size (outside B)*w x +
      size (outside B)*(size (outside B)-1) := by
    rw [Nat.mul_sub,Nat.mul_one,Nat.mul_assoc 2]
    omega
  refine ⟨x,out,?_,?_,density⟩
  · change 5 ≤ w x
    by_contra! h
    have f := cost (σ := 0) s avoid (fun i m => (bound i m).trans (by omega))
    have t : size (outside B) = 6 := by omega
    rw [t] at density
    exact exclude27 s avoid (by omega) (by omega)
  · change size B = 32 → 12 ≤ w x
    intro k
    by_contra! h
    have f := cost (σ := 7) s avoid (fun i m => (bound i m).trans (by omega))
    omega

#print axioms Erdos556.Nine.LargeSeed.maximizer

/-! Opposite non-adjacent ends in a strict core of order at most 32
must be connected by a path on 4, 6 or 8 vertices. Indeed, if not,
their radius-three balls are disjoint and anticomplete. -/
private structure Far (c : Coloring 33) (g : Color) (B L R : Mask 33)
    (a d : Vertex 33) : Prop where
  s : Setup c g B L R
  ha : a ∈ allV L
  hd : d ∈ allV R
  one : c.color a d ≠ g
  three : ¬PathOn c g B a d 4
  five : ¬PathOn c g B a d 6
  seven : ¬PathOn c g B a d 8

namespace Far

private theorem short (t : Far c g B L R a d)
    (p : x ∈ allV R) (q : y ∈ allV L)
    (ax : c.color a x = g) (xy : c.color x y = g) (yd : c.color y d = g) : False := by
  have s := t.s
  have h := t.ha
  have k := t.hd
  have ya : y ≠ a := fun e => t.one (e ▸ yd)
  have xd : x ≠ d := fun e => t.one (e ▸ ax)
  refine t.three ⟨[a,x,y,d],?_,?_,rfl,rfl,rfl,?_⟩
  · simp [apart s h p,ya.symm,apart s h k,(apart s q p).symm,xd,apart s q k]
  · simp [List.cons_subset,inB s h,inB s q,inB (Ear.flipSetup s) p,inB (Ear.flipSetup s) k]
  · simp [ax,xy,yd]

private theorem medium (t : Far c g B L R a d)
    (p : x ∈ allV R) (q : y ∈ allV L) (l : i ∈ allV R) (r : j ∈ allV L)
    (ax : c.color a x = g) (xy : c.color x y = g) (yi : c.color y i = g)
    (ij : c.color i j = g) (jd : c.color j d = g) : False := by
  have s := t.s
  have h := t.ha
  have k := t.hd
  have ay : a ≠ y := fun e => t.short l r (e.symm ▸ yi) ij jd
  have aj : a ≠ j := fun e => t.one (e.symm ▸ jd)
  have xi : x ≠ i := fun e => t.short p r ax (e.symm ▸ ij) jd
  have xd : x ≠ d := fun e => t.one (e ▸ ax)
  have yj : y ≠ j := fun e => t.short p q ax xy (e.symm ▸ jd)
  have id : i ≠ d := fun e => t.short p q ax xy (e ▸ yi)
  refine t.five ⟨[a,x,y,i,j,d],?_,?_,rfl,rfl,rfl,?_⟩
  · simp [apart s h p,ay,apart s h l,aj,apart s h k,(apart s q p).symm,xi,
      (apart s r p).symm,xd,apart s q l,yj,apart s q k,(apart s r l).symm,id,apart s r k]
  · simp [List.cons_subset,inB s h,inB s q,inB s r,inB (Ear.flipSetup s) p,
      inB (Ear.flipSetup s) l,inB (Ear.flipSetup s) k]
  · simp [ax,xy,yi,ij,jd]

private theorem long (t : Far c g B L R a d) {u v : Vertex 33}
    (p : x ∈ allV R) (q : y ∈ allV L) (l : i ∈ allV R) (r : j ∈ allV L)
    (o : u ∈ allV R) (z : v ∈ allV L)
    (ax : c.color a x = g) (xy : c.color x y = g) (yi : c.color y i = g)
    (ij : c.color i j = g) (ju : c.color j u = g) (uv : c.color u v = g)
    (vd : c.color v d = g) : False := by
  have s := t.s
  have h := t.ha
  have k := t.hd
  have ay : a ≠ y := fun e => t.medium l r o z (e.symm ▸ yi) ij ju uv vd
  have aj : a ≠ j := fun e => t.short o z (e.symm ▸ ju) uv vd
  have av : a ≠ v := fun e => t.one (e.symm ▸ vd)
  have xi : x ≠ i := fun e => t.medium p r o z ax (e.symm ▸ ij) ju uv vd
  have xu : x ≠ u := fun e => t.short p z ax (e.symm ▸ uv) vd
  have xd : x ≠ d := fun e => t.one (e ▸ ax)
  have yj : y ≠ j := fun e => t.medium p q o z ax xy (e.symm ▸ ju) uv vd
  have yv : y ≠ v := fun e => t.short p q ax xy (e.symm ▸ vd)
  have iu : i ≠ u := fun e => t.medium p q l z ax xy yi (e.symm ▸ uv) vd
  have id : i ≠ d := fun e => t.short p q ax xy (e ▸ yi)
  have jv : j ≠ v := fun e => t.medium p q l r ax xy yi ij (e.symm ▸ vd)
  have ud : u ≠ d := fun e => t.medium p q l r ax xy yi ij (e ▸ ju)
  refine t.seven ⟨[a,x,y,i,j,u,v,d],?_,?_,rfl,rfl,rfl,?_⟩
  · simp [apart s h p,ay,apart s h l,aj,apart s h o,av,apart s h k,(apart s q p).symm,
      xi,(apart s r p).symm,xu,(apart s z p).symm,xd,apart s q l,yj,apart s q o,yv,
      apart s q k,(apart s r l).symm,iu,(apart s z l).symm,id,apart s r o,jv,
      apart s r k,(apart s z o).symm,ud,apart s z k]
  · simp [List.cons_subset,inB s h,inB s q,inB s r,inB s z,inB (Ear.flipSetup s) p,
      inB (Ear.flipSetup s) l,inB (Ear.flipSetup s) o,inB (Ear.flipSetup s) k]
  · simp [ax,xy,yi,ij,ju,uv,vd]

end Far

private def inner (c : Coloring 33) (g : Color) (L R : Mask 33) (a : Vertex 33) :=
  reach c g (allV L) (N c g (allV R) a)

private def ball (c : Coloring 33) (g : Color) (L R : Mask 33) (a : Vertex 33) :=
  reach c g (allV R) (inner c g L R a)

private theorem separatedBalls (t : Far c g B L R a d)
    (mi : i ∈ ball c g L R a) (mj : j ∈ ball c g R L d) : c.color i j ≠ g := by
  intro e
  obtain ⟨ir,y,k⟩ := Finset.mem_filter.mp mi
  obtain ⟨my,iy⟩ := Finset.mem_filter.mp k
  obtain ⟨yl,x,k⟩ := Finset.mem_filter.mp my
  obtain ⟨mx,yx⟩ := Finset.mem_filter.mp k
  obtain ⟨xr,ax⟩ := Finset.mem_filter.mp mx
  obtain ⟨jl,u,k⟩ := Finset.mem_filter.mp mj
  obtain ⟨mu,ju⟩ := Finset.mem_filter.mp k
  obtain ⟨ur,v,k⟩ := Finset.mem_filter.mp mu
  obtain ⟨mv,uv⟩ := Finset.mem_filter.mp k
  obtain ⟨vl,dv⟩ := Finset.mem_filter.mp mv
  exact t.long xr yl ir jl ur vl ax ((c.symmetric _ _).trans yx) ((c.symmetric _ _).trans iy)
    e ju uv ((c.symmetric _ _).trans dv)

/-- The even and odd layers of one radius-three ball. The inner
five odd vertices have no links outside the even layers. -/
private structure Sphere (c : Coloring 33) (g : Color) (M T U V : Group) : Prop where
  left : U ⊆ M
  right : V ⊆ T
  large : 5 ≤ U.card
  cover : ∀ i ∈ U, ∃ j ∈ V, c.color i j = g
  closed : ∀ i ∈ U, ∀ j ∈ T, c.color i j = g → j ∈ V
  protection : ∃ A ⊆ V, 5 ≤ A.card ∧ ∀ i ∈ M, ∀ j ∈ A, c.color i j = g → i ∈ U

private theorem sphere (s : Setup c g B L R) (ha : a ∈ allV L) :
    Sphere c g (allV L) (allV R) (inner c g L R a) (ball c g L R a) := by
  let A := N c g (allV R) a
  have large : 5 ≤ A.card := deg s ha
  have inc : A ⊆ ball c g L R a := by
    intro z mz
    have edge := (Finset.mem_filter.mp mz).2
    have ma : a ∈ inner c g L R a :=
      Finset.mem_filter.mpr ⟨ha,z,Finset.mem_filter.mpr ⟨mz,edge⟩⟩
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp mz).1,a,
      Finset.mem_filter.mpr ⟨ma,(c.symmetric _ _).trans edge⟩⟩
  have protect : ∀ i ∈ allV L, ∀ j ∈ A, c.color i j = g → i ∈ inner c g L R a :=
    fun _ mi j mj e => Finset.mem_filter.mpr ⟨mi,j,Finset.mem_filter.mpr ⟨mj,e⟩⟩
  refine ⟨Finset.filter_subset _ _,Finset.filter_subset _ _,?_,?_,?_,A,inc,large,protect⟩
  · obtain ⟨z,mz⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
    have later := deg (Ear.flipSetup s) (Finset.mem_filter.mp mz).1
    refine later.trans (Finset.card_le_card ?_)
    intro i hi
    obtain ⟨mi,e⟩ := Finset.mem_filter.mp hi
    exact protect _ mi _ mz ((c.symmetric _ _).trans e)
  · intro i hi
    obtain ⟨_,j,mj⟩ := Finset.mem_filter.mp hi
    exact ⟨j,inc (Finset.mem_filter.mp mj).1,(Finset.mem_filter.mp mj).2⟩
  · intro i hi j hj e
    exact Finset.mem_filter.mpr ⟨hj,i,Finset.mem_filter.mpr ⟨hi,(c.symmetric _ _).trans e⟩⟩

variable {M T W Z : Group}

namespace Sphere

private theorem order (h : Sphere c g M T U V) : 10 ≤ U.card+V.card := by
  obtain ⟨A,sub,k,_⟩ := h.protection
  have := Finset.card_le_card sub
  have := h.large
  omega

private theorem apartBall (h : Sphere c g M T U V)
    (no : ∀ i ∈ V, ∀ j ∈ W, c.color i j ≠ g) : Disjoint U W := by
  apply Finset.disjoint_left.mpr
  intro i m n
  obtain ⟨j,mj,e⟩ := h.cover i m
  exact no j mj i n ((c.symmetric _ _).trans e)

private theorem flank (h : Sphere c g M T U V) (left : U ⊆ X) (right : V ⊆ Y)
    (inM : X ⊆ M) (inT : Y ⊆ T) (no : ∀ i ∈ V, ∀ j ∈ W, c.color i j ≠ g) :
    4*edges c g X Y ≤ 4*edges c g (X \ U) (Y \ V) +
      (U.card+V.card)*(U.card+V.card) +
      4*((U.card+V.card-10)*((X \ U) \ W).card) := by
  obtain ⟨A,sub,k,protect⟩ := h.protection
  have back : edges c g U (Y \ V) = 0 :=
    noEdges (fun _ m _ n e => (Finset.mem_sdiff.mp n).2
      (h.closed _ m _ (inT (Finset.mem_sdiff.mp n).1) e))
  let P := (X \ U) \ W
  have only : edges c g (X \ U) V = edges c g P V := by
    symm
    apply Finset.sum_subset Finset.sdiff_subset
    intro i m n
    have mw : i ∈ W := by
      by_contra k
      exact n (Finset.mem_sdiff.mpr ⟨m,k⟩)
    apply Finset.card_eq_zero.mpr
    exact Finset.eq_empty_of_forall_notMem (fun j t =>
      no j (Finset.mem_filter.mp t).1 i mw ((c.symmetric _ _).trans (Finset.mem_filter.mp t).2))
  have cost : edges c g P V ≤ (U.card+V.card-10)*P.card := by
    rw [Nat.mul_comm,←smul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro i m
    obtain ⟨mi,ni⟩ := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp m).1
    have bound : N c g V i ⊆ V \ A := by
      intro j t
      obtain ⟨mj,e⟩ := Finset.mem_filter.mp t
      exact Finset.mem_sdiff.mpr ⟨mj,fun ma => ni (protect _ (inM mi) _ ma e)⟩
    have wa := Finset.card_sdiff_add_card_eq_card sub
    have wb := Finset.card_le_card bound
    have wc := h.large
    omega
  have lhs := split c g (show Disjoint (X \ U) U from Finset.sdiff_disjoint) Y
  rw [Finset.sdiff_union_of_subset left] at lhs
  have rhs (D : Group) := splitRight c g D (show Disjoint (Y \ V) V from Finset.sdiff_disjoint)
  simp only [Finset.sdiff_union_of_subset right] at rhs
  have sq : 4*edges c g U V ≤ (U.card+V.card)*(U.card+V.card) :=
    (Nat.mul_le_mul_left _ (upper _ _ _ _)).trans (square _ _)
  rw [lhs,rhs U,rhs (X \ U),back,only]
  unfold P at *
  omega

end Sphere

private theorem remove (s : Setup c g B L R) (left : U ⊆ allV L) (right : V ⊆ allV R)
    (large : 10 ≤ U.card + V.card) :
    4*(U.card+V.card)+edges c g (allV L \ U) (allV R \ V) < e c g B := by
  let A := allV L \ U
  let D := allV R \ V
  have subA : A ⊆ allV L := Finset.sdiff_subset
  have subD : D ⊆ allV R := Finset.sdiff_subset
  have ap : Apart (restrict A) (restrict D) :=
    fun i m => decide_eq_false (fun n => apart s (subA (of_decide_eq_true m)) (subD n) rfl)
  have fl : Free c g (verts (restrict A)) := by
    intro i hi j hj ne
    exact s.fl _ (List.mem_toFinset.mp (subA (of_decide_eq_true (mem_verts.mp hi))))
      _ (List.mem_toFinset.mp (subA (of_decide_eq_true (mem_verts.mp hj)))) ne
  have fr : Free c g (verts (restrict D)) := by
    intro i hi j hj ne
    exact s.fr _ (List.mem_toFinset.mp (subD (of_decide_eq_true (mem_verts.mp hi))))
      _ (List.mem_toFinset.mp (subD (of_decide_eq_true (mem_verts.mp hj)))) ne
  have cost : e c g (join (restrict A) (restrict D)) = edges c g A D := by
    rw [e_join c g ap,freeEdges fl,freeEdges fr,Nat.zero_add,
      cutSum c g ap,←List.sum_toFinset _ (distinctVerts _),vertsRestrict]
    apply Finset.sum_congr rfl
    intro i _
    rw [contacts,List.countP_eq_length_filter,←List.toFinset_card_of_nodup
      ((distinctVerts _).filter _),List.toFinset_filter,vertsRestrict]
    simp only [N,decide_eq_true_eq]
  have eq : size (join (restrict A) (restrict D))+(U.card+V.card) = size B := by
    have l : A.card + U.card = size L :=
      (Finset.card_sdiff_add_card_eq_card left).trans (allSize _)
    have r : D.card + V.card = size R :=
      (Finset.card_sdiff_add_card_eq_card right).trans (allSize _)
    rw [size_join ap,sizeRestrict,sizeRestrict,s.split]
    omega
  have bip := bip_of_parts fl fr
  have lt : phi c g 4 (join (restrict A) (restrict D)) < phi c g 4 B := by
    have best := s.opt.best _ bip
    have least := s.opt.least _ bip
    omega
  unfold phi at lt
  rw [cost] at lt
  change 4*(U.card+V.card)+edges c g A D < e c g B
  omega

private def room (q r w : Nat) : Prop :=
  q ≤ r → q+r+w ≤ 32 → 16*q < q*q + 4*((q-10)*w) →
  q*q+r*r+w*w+4*((r-10)*w) ≤ 16*(q+r+w)

private instance (q r w : Nat) : Decidable (room q r w) := by unfold room; infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
private theorem roomTable : ∀ i j k : Fin 13, room (10+i.val) (10+j.val) k.val := by
  decide +kernel

private theorem notEnough {q r u v n : Nat}
    (a : 10 ≤ q) (b : 10 ≤ r) (ord : q ≤ r) (bound : q+r+(u+v) ≤ 32)
    (deletion : 16*q < q*q + 4*((q-10)*u))
    (total : 4*n ≤ q*q+r*r+(u+v)*(u+v)+4*((q-10)*u)+4*((r-10)*v))
    (profit : 4*(q+r+(u+v)) < n) : False := by
  have row : room q r (u+v) := by
    have k := roomTable ⟨q-10,by omega⟩ ⟨r-10,by omega⟩ ⟨u+v,by omega⟩
    change room (10+(q-10)) (10+(r-10)) (u+v) at k
    rwa [Nat.add_sub_of_le a,Nat.add_sub_of_le b] at k
  have inc := Nat.mul_le_mul_right u (show q-10 ≤ r-10 by omega)
  have del : 16*q < q*q + 4*((q-10)*(u+v)) := by rw [Nat.mul_add]; omega
  have limit := row ord bound del
  rw [Nat.mul_add (r-10)] at limit
  omega

private theorem ordered (s : Setup c g B L R) (bound : size B ≤ 32)
    (h : Sphere c g (allV L) (allV R) U V)
    (k : Sphere c g (allV R) (allV L) X Y)
    (no : ∀ i ∈ V, ∀ j ∈ Y, c.color i j ≠ g)
    (ord : U.card+V.card ≤ X.card+Y.card) : False := by
  let M := allV L
  let T := allV R
  let A := M \ U
  let D := T \ V
  let W := A \ Y
  let Z := D \ X
  have rev : ∀ j ∈ Y, ∀ i ∈ V, c.color j i ≠ g :=
    fun j mj i mi e => no i mi j mj ((c.symmetric _ _).trans e)
  have subY : Y ⊆ A := fun _ m => Finset.mem_sdiff.mpr
    ⟨k.right m,fun n => Finset.disjoint_left.mp (h.apartBall no) n m⟩
  have subX : X ⊆ D := fun _ m => Finset.mem_sdiff.mpr
    ⟨k.left m,Finset.disjoint_left.mp (k.apartBall rev) m⟩
  have len : U.card+V.card+(X.card+Y.card)+(W.card+Z.card) = size B := by
    have l : A.card + U.card = size L :=
      (Finset.card_sdiff_add_card_eq_card h.left).trans (allSize _)
    have r : D.card + V.card = size R :=
      (Finset.card_sdiff_add_card_eq_card h.right).trans (allSize _)
    have w : W.card + Y.card = A.card := Finset.card_sdiff_add_card_eq_card subY
    have z : Z.card + X.card = D.card := Finset.card_sdiff_add_card_eq_card subX
    rw [s.split]
    omega
  have first : 4*e c g B ≤ 4*edges c g A D + (U.card+V.card)*(U.card+V.card) +
      4*((U.card+V.card-10)*W.card) := by
    rw [total s]
    exact h.flank h.left h.right (Finset.Subset.refl _) (Finset.Subset.refl _) no
  have second : 4*edges c g A D ≤ 4*edges c g Z W + (X.card+Y.card)*(X.card+Y.card) +
      4*((X.card+Y.card-10)*Z.card) := by
    rw [swap _ _ A D]
    have t := k.flank subX subY Finset.sdiff_subset Finset.sdiff_subset
      (W := ∅) (by simp)
    rw [Finset.sdiff_empty] at t
    exact t
  have third : 4*edges c g Z W ≤ (W.card+Z.card)*(W.card+Z.card) := by
    rw [swap]
    exact (Nat.mul_le_mul_left _ (upper _ _ _ _)).trans (square _ _)
  have strict : 4*(U.card+V.card)+edges c g A D < e c g B :=
    remove s h.left h.right h.order
  have pos := h.order
  exact notEnough (u := W.card) (v := Z.card) (n := e c g B)
    pos k.order ord (len.le.trans bound) (by omega) (by omega) (by rw [len]; exact s.strict (by omega))

private theorem near (t : Far c g B L R a d) (bound : size B ≤ 32) : False := by
  have h := sphere t.s t.ha
  have k := sphere (Ear.flipSetup t.s) t.hd
  rcases Nat.le_total
      ((inner c g L R a).card+(ball c g L R a).card)
      ((inner c g R L d).card+(ball c g R L d).card) with e|e
  · exact ordered t.s bound h k (fun _ m _ n => separatedBalls t m n) e
  · exact ordered (Ear.flipSetup t.s) bound k h
      (fun _ m _ n f => separatedBalls t n m ((c.symmetric _ _).trans f)) e

/-! If all opposite contacted pairs are adjacent, the absence of
a three-edge path makes the common-neighbor rows disjoint. -/

private theorem fan (s : Setup c g B L R) (bound : size R ≤ 16)
    (sub : U ⊆ allV L) (hd : d ∈ allV R)
    (only : ∀ i ∈ U, ∀ j ∈ U, ∀ p ∈ allV R, c.color i p = g → c.color j p = g →
       i ≠ j → p = d) : U.card ≤ 3 := by
  let V := (allV R).erase d
  have lo : U.card*4 ≤ edges c g U V := by
    rw [←smul_eq_mul,←Finset.sum_const]
    apply Finset.sum_le_sum
    intro i m
    have p := deg s (sub m)
    have q := loseOne c g (allV R) i d
    unfold V
    omega
  have hi : edges c g V U ≤ V.card*1 := by
    rw [←smul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro p mp
    obtain ⟨pd,mr⟩ := Finset.mem_erase.mp mp
    apply Finset.card_le_one.mpr
    intro i mi j mj
    obtain ⟨li,pi⟩ := Finset.mem_filter.mp mi
    obtain ⟨lj,pj⟩ := Finset.mem_filter.mp mj
    by_contra ne
    exact pd (only i li j lj p mr ((c.symmetric _ _).trans pi) ((c.symmetric _ _).trans pj) ne)
  have count : V.card+1 = size R := (Finset.card_erase_add_one hd).trans (allSize _)
  rw [swap] at lo
  omega

private theorem completeHits (s : Setup c g B L R) (l : size L ≤ 16) (r : size R ≤ 16)
    (al : U ⊆ allV L) (dr : V ⊆ allV R)
    (nu : U.Nonempty) (nv : V.Nonempty)
    (cross : ∀ i ∈ U, ∀ j ∈ V, c.color i j = g)
    (no : ∀ i ∈ U, ∀ j ∈ V, ¬PathOn c g B i j 4) : U.card + V.card ≤ 4 := by
  have one (a : Vertex 33) (ma : a ∈ U) (d : Vertex 33) (md : d ∈ V)
      (i : Vertex 33) (il : i ∈ allV L) (p : Vertex 33) (pr : p ∈ allV R)
      (ap : c.color a p = g) (ip : c.color i p = g) (id : c.color i d = g)
      (ne : a ≠ i) : p = d := by
    have ha := al ma
    have hd := dr md
    by_contra bad
    refine no a ma d md ⟨[a,p,i,d],?_,?_,rfl,rfl,rfl,?_⟩
    · simp [apart s ha pr,ne,apart s ha hd,(apart s il pr).symm,bad,apart s il hd]
    · simp [List.cons_subset,inB s ha,inB s il,inB (Ear.flipSetup s) pr,inB (Ear.flipSetup s) hd]
    · simp [ap,(c.symmetric _ _).trans ip,id]
  obtain ⟨a,ma⟩ := nu
  obtain ⟨d,md⟩ := nv
  have cu := fan s r al (dr md) (fun i mi j mj p mp ip jp ne =>
    one i mi d md j (al mj) p mp ip jp (cross j mj d md) ne)
  have cv := fan (Ear.flipSetup s) l dr (al ma) (by
    intro u mu v mv p mp up vp ne
    by_contra bad
    exact ne (one a ma v mv p mp u (dr mu) (cross a ma u mu)
      ((c.symmetric _ _).trans up) ((c.symmetric _ _).trans vp) (Ne.symm bad)))
  by_contra! overflow
  obtain ⟨i,mi,j,mj,ne⟩ := Finset.one_lt_card.mp (show 1 < U.card by omega)
  obtain ⟨u,mu,v,mv,uv⟩ := Finset.one_lt_card.mp (show 1 < V.card by omega)
  exact uv (one i mi v mv j (al mj) u (dr mu) (cross i mi u mu)
    (cross j mj u mu) (cross j mj v mv) ne)

private theorem contactsCard (c : Coloring 33) (g : Color) (x : Vertex 33) (L : Mask 33) :
    contacts c x g (verts L) = (N c g (allV L) x).card := by
  rw [contacts,List.countP_eq_length_filter,←List.toFinset_card_of_nodup
    ((distinctVerts _).filter _),List.toFinset_filter]
  simp only [N,allV,decide_eq_true_eq]

private theorem hit (s : Setup c g B L R) (out : B x = false)
    (many : 5 ≤ contacts c x g (verts B)) : (N c g (allV R) x).Nonempty := by
  by_contra empty
  have miss : Miss c g x R :=
    fun i m e => empty ⟨i,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr m,e⟩⟩
  have cap : contacts c x g (verts B) ≤ 4 := by
    rw [←s.union] at out ⊢
    exact missedShorePrice (s.union.symm ▸ s.opt) s.fl s.fr out miss
  omega

theorem shortEar (s : Setup c g B L R) (avoid : ¬ HasMonoCycle c 9)
    (out : B x = false) (many : 5 ≤ contacts c x g (verts B)) :
    ∃ q : Nat, (q=4 ∨ q=6) ∧ ∃ a ∈ verts L, ∃ d ∈ verts R,
      c.color x a = g ∧ c.color d x = g ∧ PathOn c g B a d q := by
  let U := N c g (allV L) x
  let V := N c g (allV R) x
  have al : U ⊆ allV L := Finset.filter_subset _ _
  have dr : V ⊆ allV R := Finset.filter_subset _ _
  have nu : U.Nonempty := hit (Ear.flipSetup s) out many
  have nv : V.Nonempty := hit s out many
  have xa : ∀ a ∈ U, c.color x a = g := fun _ m => (Finset.mem_filter.mp m).2
  have dx : ∀ d ∈ V, c.color d x = g := fun _ m =>
    (c.symmetric _ _).trans (Finset.mem_filter.mp m).2
  obtain ⟨l,r,b⟩ := s.sizeBounds avoid (even14OfAvoid avoid)
  by_contra bad
  have no (a : Vertex 33) (ha : a ∈ U) (d : Vertex 33) (hd : d ∈ V) (q : Nat)
      (len : q = 4 ∨ q = 6) : ¬ PathOn c g B a d q :=
    fun p => bad ⟨q,len,a,List.mem_toFinset.mp (al ha),d,List.mem_toFinset.mp (dr hd),
      xa a ha,dx d hd,p⟩
  have cross : ∀ i ∈ U, ∀ j ∈ V, c.color i j = g := by
    intro i mi j mj
    by_contra ne
    have eight : ¬ PathOn c g B i j 8 := fun p =>
      avoid (closeEar (W := [x]) p (by simp) (by simpa) rfl rfl rfl (by simp) (dx j mj) (xa i mi))
    exact near ⟨s,al mi,dr mj,ne,no i mi j mj 4 (.inl rfl),no i mi j mj 6 (.inr rfl),eight⟩ b
  have lim := completeHits s l r al dr nu nv cross (fun _ m _ n => no _ m _ n 4 (.inl rfl))
  rw [←shares s x,contactsCard,contactsCard] at many
  unfold U V at lim
  omega

end LargeSeed

/-- The maximizing outsider and a short opposite-shore ear in one package. -/
theorem largeSeed (s : Setup c g B L R) (avoid : ¬ HasMonoCycle c 9) (big : 27 ≤ Core.size B) :
    ∃ x : Vertex 33, B x=false ∧ 5 ≤ Repair.contacts c x g (Core.verts B) ∧
      (Core.size B=32 → 12 ≤ Repair.contacts c x g (Core.verts B)) ∧
      352 ≤ 2*Core.e c g B + 2*Core.size (outside B)*Repair.contacts c x g (Core.verts B) +
        Core.size (outside B)*(Core.size (outside B)-1) ∧
      ∃ q : Nat, (q=4 ∨ q=6) ∧ ∃ a ∈ Core.verts L, ∃ d ∈ Core.verts R,
        c.color x a=g ∧ c.color d x=g ∧ PathOn c g B a d q := by
  obtain ⟨x,out,many,last,budget⟩ := LargeSeed.maximizer s avoid big
  exact ⟨x,out,many,last,budget,LargeSeed.shortEar s avoid out many⟩

#print axioms Erdos556.Nine.largeSeed
end Erdos556.Nine
