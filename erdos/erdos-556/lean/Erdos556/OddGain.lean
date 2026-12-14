import Erdos556.OddPanFinish
import Erdos556.OddSmallEar

/-! The finite gain argument at k=16,17,18,19. Pay for at least nine
nonsingleton positions or instead use the sum of at most eight large
contact counts. The second deletion has a price depending on the first
cycle length. The corrected assignment is applied twice: an initial
outsider floor reduces the order of the singleton test. -/
namespace Erdos556.OddGain
open Finset SimpleGraph Six Levels OddGeneral OddFinite OddEar OddLower
open OddAggregate (floorWithLoss)
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S D Q C : Finset V} {v : ℕ → V} {p k r l t : ℕ} {x y : V}

def credit (k p : ℕ) := (6*k+61-5*p)/2

def charge (k l m : ℕ) :=
  max ((l*m + k*m + k*(l-(k+1)) - (k*k + 9*k)) / (k+1)) (m+4+4*(l-1)-k)

def price (k l m g : ℕ) :=
  let d := min l (2*k-14)
  pairs d + peelCost l + charge k l (m-l) ≤ peelCost d + k*l + g

def certLoss (k l : ℕ) :=
  let d := min l (2*k-14)
  price k l (8*k+1) (98-credit k l) ∧ price k l (8*k+1-34) 0 ∧
  pairs d + peelCost l + OddPanFinish.charge k l (4*k+2-l) + k ≤ peelCost d + k*l ∧
  (l-1)*(l-1)/4 + (l-1) + charge k l (8*k+1-l) ≤ k*l + 19 ∧
  (l-1)*(l-1)/4 + (l-1) + charge k l (8*k+1-12-l) ≤ k*l ∧
  ∀ i : Fin 17, price k l (8*k+1-(17+i.val)) (credit k (17+i.val))

instance (k l : ℕ) : Decidable (certLoss k l) := by unfold certLoss price;infer_instance

set_option maxHeartbeats 2000000 in
theorem lossTable : ∀ i : Fin 4, ∀ j : Fin 11, 17+2*j.val < 2*(16+i.val) →
    certLoss (16+i.val) (17+2*j.val) := by
  decide +kernel

theorem lossCheck (hk : 16 ≤ k) (up : k ≤ 19)
    (hl : 17 ≤ l) (odd : l%2=1) (hu : l+1 ≤ 2*k) : certLoss k l := by
  have h := lossTable ⟨k-16,by omega⟩ ⟨(l-17)/2,by omega⟩
  simp only [show 16+(k-16)=k by omega,show 17+2*((l-17)/2)=l by omega] at h
  exact h (by omega)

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



private theorem bill {m z s : ℕ} (hk : 16 ≤ k) (hm : 4*k ≤ m) (hs : z+s ≤ m)
    (case : z+s+9 ≤ m ∨ z+5 ≤ k) :
    s*min k z + k*k + 9*k ≤ k*m := by
  rcases case with many|few
  · have h := singleton (k:=k) (m:=m-9) (show 2*k ≤ m-9 by omega)
      (show z+s ≤ m-9 by omega)
    have l := Nat.mul_le_mul_left k (show 9 ≤ m by omega)
    rw [Nat.mul_sub] at h
    omega
  have h := singleton (k:=k-5) (m:=m) (by omega) hs
  rw [min_eq_right (by omega),Nat.sub_mul,Nat.mul_sub,Nat.sub_mul] at h
  rw [min_eq_right (by omega)]
  have l := Nat.mul_le_mul_right k (show 5 ≤ k by omega)
  have j := Nat.mul_le_mul_right m (show 5 ≤ k by omega)
  omega

theorem chooseCharge (hk : 16 ≤ k) (hl : 17 ≤ l) (odd : l%2=1)
    (hC : #C = l) (sub : C ⊆ S) (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    {m : ℕ} (hm : 4*k ≤ m) (um : #(S \ C) ≤ m) :
    let U := S \ C
    counts G C U 1 * min k (counts G C U 0) + k*k + 9*k ≤ k*m ∨
      OddGeneral.contacts G C U + k ≤ m+4+4*(l-1) := by
  let U := S \ C
  let H := U.filter fun x => 2 ≤ d G C x
  let R := U \ H
  have hs : H ⊆ U := filter_subset ..
  have cr : #R+#H = #U := card_sdiff_add_card_eq_card hs
  have zr : counts G C U 0 + counts G C U 1 = #R := by
    have split : R = (U.filter fun x => d G C x = 0) ∪ (U.filter fun x => d G C x = 1) := by
      ext x
      by_cases a : x ∈ U <;> simp [R,H,a]; omega
    have sep : Disjoint (U.filter fun x => d G C x = 0) (U.filter fun x => d G C x = 1) :=
      disjoint_left.mpr fun x hx hy =>
        by have := (mem_filter.mp hx).2; have := (mem_filter.mp hy).2; omega
    rw [split,card_union_of_disjoint sep];rfl
  change #U ≤ m at um
  by_cases c : counts G C U 0 + counts G C U 1 + 9 ≤ m ∨ counts G C U 0 +5 ≤ k
  · exact Or.inl (bill (s:=counts G C U 1) (z:=counts G C U 0) hk hm (by omega) c)
  push Not at c
  have low : OddGeneral.contacts G C R = counts G C U 1 := by
    have step (x : V) (hx : x ∈ R) : d G C x = if d G C x = 1 then 1 else 0 := by
      obtain ⟨p,n⟩ := mem_sdiff.mp hx
      have a : ¬2 ≤ d G C x := fun h => n (mem_filter.mpr ⟨p,h⟩)
      split <;> omega
    have eq : (R.filter fun x => d G C x = 1) = (U.filter fun x => d G C x = 1) := by
      ext x
      by_cases a : x ∈ U <;> simp [R,H,a]; omega
    unfold OddGeneral.contacts
    rw [sum_congr rfl step,← sum_filter,eq,sum_const,smul_eq_mul,mul_one];rfl
  have high : OddGeneral.contacts G C H ≤ #H +4*(l-1) := by
    by_cases big : 2 ≤ #H
    · have a : OddGeneral.contacts G C H ≤ ((l+1)/2) * #H := by
        apply sumPair G big
        intro x hx y hy ne
        have := pair_cap G (by omega) hC sub cycle avoid x (hs hx) y (hs hy) ne
        omega
      have b := Nat.mul_le_mul_left ((l+1)/2-1) (show #H ≤ 8 by omega)
      rw [Nat.sub_mul,one_mul] at b
      omega
    have d : OddGeneral.contacts G C H ≤ #H*l := by
      unfold OddGeneral.contacts
      exact (sum_le_sum (s:=H) (fun x _ =>
        show d G C x ≤ l from (card_le_card (filter_subset ..)).trans hC.le)).trans
        (by rw [sum_const,smul_eq_mul])
    have m := Nat.mul_le_mul_right l (show #H ≤ 1 by omega)
    rw [one_mul] at m
    omega
  have split : OddGeneral.contacts G C R + OddGeneral.contacts G C H =
      OddGeneral.contacts G C U := sum_sdiff hs
  right
  unfold U at *
  omega

theorem contactCharge (hk : 16 ≤ k) (odd : l%2=1) (hl : 17 ≤ l) (hu : l+1 ≤ 2*k) (hC : #C = l)
    (sub : C ⊆ S) (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    {m : ℕ} (hm : 4*k ≤ m) (um : #(S \ C) ≤ m) :
    OddGeneral.contacts G C (S \ C) ≤ shortfall G k (S \ C) + charge k l m := by
  let U := S \ C
  have a := retainedSupport G (by omega) hC sub cycle avoid k
  have c := exceptionCost G (by omega) hC sub cycle avoid (by omega : l ≤ 2*k+1)
    (b:=l) (fun x _ => (card_le_card (filter_subset ..)).trans hC.le)
  have exc := Nat.mul_le_mul_left k c
  rcases chooseCharge hk hl odd hC sub cycle avoid hm um with pay|alt
  case inr =>
    unfold charge
    omega
  change #U ≤ m at um
  have total := Nat.mul_le_mul_left l um
  by_cases lo : OddGeneral.contacts G C U ≤ shortfall G k U
  · exact lo.trans (Nat.le_add_right _ _)
  change OddGeneral.contacts G C U ≤ shortfall G k U + charge k l m
  have bound : OddGeneral.contacts G C U - shortfall G k U ≤ charge k l m := by
    apply le_trans _ (le_max_left _ _)
    apply (Nat.le_div_iff_mul_le (show 0 < k+1 by omega)).mpr
    rw [Nat.mul_comm,Nat.mul_sub]
    have p := Nat.mul_le_mul_left (k+1) (le_of_not_ge lo)
    unfold U at *
    omega
  omega


open OddBlock
variable {H : Finset V}

theorem smallPan (hk : 16 ≤ k) (ku : k ≤ 19) {t : ℕ} (ht : t ≤ 1)
    (size : 2*k+2 ≤ #S) (cap : #S ≤ 8*k+1) (att : t=1 → #S ≤ 4*k+2)
    (h : blockStrict G k t S) (weak : #(S.filter fun x => d G S x ≤ k) ≤ 1)
    (nc : NoCut G S) (occ : OddIn G S) (free : ¬Occurs G S (2*k+1)) :
    ∃ l, ∃ C ⊆ S, 17 ≤ l ∧ l%2 = 1 ∧ l+1 ≤ 2*k ∧ #C = l ∧ Occurs G C l ∧
      ¬ Occurs G S (l+2) ∧ edges G C + peelCost (min l (2*k-14)) ≤
        pairs (min l (2*k-14)) + peelCost l := by
  obtain ⟨l,hl,le,o,cy,no⟩ := OddSmall.seed16 G hk cap ht h weak occ nc free
  obtain ⟨f,fi,fm,fe⟩ := cy
  let C := univ.image f
  have sub : C ⊆ S := by
    intro x hx;obtain ⟨i,_,rfl⟩ := mem_image.mp hx;exact fm _
  have hC : #C=l := by simp [C,card_image_of_injective _ fi]
  have cycle : Occurs G C l := ⟨f,fi,fun i => mem_image_of_mem _ (mem_univ i),fe⟩
  exact ⟨l,C,sub,hl,o,by omega,hC,cycle,no,
    OddSmallEar.cutoff hk ku ht size cap att h weak nc free hl o (by omega) hC sub cycle no⟩

theorem unattached (G : SimpleGraph V) [DecidableRel G.Adj]
    (hk : 16 ≤ k) (ku : k ≤ 19) (global : #H ≤ 8*k+1) (st : strict G k H)
    (odd : OddIn G H) (avoid : ¬Occurs G H (2*k+1)) :
    ∃ l, ∃ C ⊆ H, 17 ≤ l ∧ l%2 = 1 ∧ l+1 ≤ 2*k ∧ #C = l ∧ Occurs G C l ∧
      ¬ Occurs G H (l+2) ∧ edges G C + peelCost (min l (2*k-14)) ≤
        pairs (min l (2*k-14)) + peelCost l := by
  classical
  let P : Finset V → Prop := fun S => OddIn G S ∧ ∃ z, Piece G H S z
  have n := odd_size G odd
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < #H by omega)
  have whole : P H := ⟨odd,v,Subset.refl _,hv,fun _ _ _ _ h _ => h⟩
  obtain ⟨S,hS,hm⟩ := exists_min_image (H.powerset.filter P) card
    ⟨H,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),whole⟩⟩
  obtain ⟨occ,w,pc⟩ := (mem_filter.mp hS).2
  have least : LeastPiece G H S := fun T z pt ot =>
    hm T (mem_filter.mpr ⟨mem_powerset.mpr pt.1,ot,z,pt⟩)
  have free : ¬Occurs G S (2*k+1) := by
    rintro ⟨f,fi,fm,fa⟩
    exact avoid ⟨f,fi,fun i => pc.1 (fm i),fa⟩
  have bl := transfer G st pc
  have lo := size_avoid G bl (by have := odd_size G occ;omega) (by omega) free
  have low := at_most_one G st pc
  have nc := no_cut G global (by omega) st pc least occ
  by_cases eq : S = H
  · subst S
    exact smallPan hk ku (by decide : 0 ≤ 1) lo global (by simp) (strict_block G st)
      low nc occ free
  have cap := small_piece G global st pc least eq
  obtain ⟨l,C,sub,hl,o,hu,hC,cycle,missing,dense⟩ :=
    smallPan hk ku le_rfl lo (by omega) (fun _ => cap) bl low nc occ free
  have lim := (lossCheck hk ku hl o hu).2.2.1
  have um : #(S \ C) ≤ 4*k+2-l := by
    have a := card_sdiff_add_card_eq_card sub
    omega
  have pay := OddPanFinish.contactCharge hl hu hC sub cycle missing (by omega) um
  have d := (demands G bl sub (by omega)).1
  rw [hC,mul_one] at d
  omega


def budget (k m : ℕ) :=
  if m+34 ≤ 8*k+1 then 0 else if m+17 ≤ 8*k+1 then credit k (8*k+1-m) else 98

private theorem monotone {m n : ℕ} (hk : 16 ≤ k) (ku : k ≤ 19) (le : m ≤ n) :
    budget k m ≤ budget k n := by
  unfold budget credit
  split_ifs <;> omega

private theorem step (hk : 16 ≤ k) (ku : k ≤ 19) (size : #S ≤ 8*k+1)
    (st : strict G k S) (avoid : ¬Occurs G S (2*k+1)) (oddS : OddIn G S) :
    ∃ R ⊆ S, #R+17 ≤ #S ∧
      edges G S + k*#R + budget k #R ≤ edges G R + k*#S + budget k #S := by
  obtain ⟨l,C,sub,hl,o,hu,hC,cycle,missing,dense⟩ := unattached G hk ku size st oddS avoid
  let U := S \ C
  let X := U.filter fun x => d G U x < k
  have xs : X ⊆ U := filter_subset ..
  let R := U \ X
  have rs : R ⊆ S := sdiff_subset.trans sdiff_subset
  have a : #U + #C = #S := card_sdiff_add_card_eq_card sub
  have b : #R + #X = #U := card_sdiff_add_card_eq_card xs
  have eq : edges G S = edges G U + edges G C + OddGeneral.contacts G C U := by
    have sw : (∑ x ∈ C, d G U x) = ∑ x ∈ U, d G C x := by
      simpa only [d,sum_const_nat,Nat.mul_one] using sum_cross_weighted G C U (fun _ => 1)
    rw [split_edges G sub,sw]
    rfl
  have rem : shortfall G k U + ∑ x ∈ X, d G U x = k * #X := by
    have diff : shortfall G k U = ∑ x ∈ X, (k - d G U x) := by
      unfold shortfall X
      rw [sum_filter]
      refine sum_congr rfl fun x _ => ?_
      split <;> omega
    rw [diff,← sum_add_distrib]
    calc
      _ = ∑ _ ∈ X, k := sum_congr rfl fun x hx => Nat.sub_add_cancel (mem_filter.mp hx).2.le
      _ = k * #X := by rw [sum_const,smul_eq_mul,mul_comm]
  have pe : edges G U ≤ edges G R + ∑ x ∈ X, d G U x := EvenCore.peel G xs
  have sep : k * #S = k * #R + k * #X + k * #C := by
    rw [← Nat.mul_add,← Nat.mul_add,b,a]
  refine ⟨R,rs,by omega,?_⟩
  obtain ⟨big,small,_,_,_,mid⟩ := lossCheck hk ku hl o hu
  have pay {m g : ℕ} (cap : #S ≤ m) (min : 4*k ≤ m-l) (e : price k l m g) :
      edges G S + k*#R ≤ edges G R + k*#S + g := by
    have ch := contactCharge hk o hl hu hC sub cycle missing min (show #U ≤ m-l by omega)
    unfold price at e
    rw [hC] at sep
    change OddGeneral.contacts G C U ≤ shortfall G k U + charge k l (m-l) at ch
    omega
  by_cases deep : #S+34 ≤ 8*k+1
  · have := pay (by omega : #S ≤ 8*k+1-34) (by omega) small
    unfold budget
    split_ifs <;> omega
  by_cases thin : #S+17 ≤ 8*k+1
  · let j := 8*k+1-#S
    have lim : 17 ≤ j ∧ j < 34 := by unfold j;omega
    have v := mid ⟨j-17,by omega⟩
    simp only [show 17+(j-17)=j by omega] at v
    have := pay (by unfold j;omega : #S ≤ 8*k+1-j) (by omega) v
    unfold budget credit j at *
    split_ifs <;> omega
  have top := pay size (by omega) big
  have rel : #R+l ≤ #S := by omega
  unfold budget credit at *
  split_ifs <;> omega

theorem gain (hk : 16 ≤ k) (ku : k ≤ 19) (size : #H ≤ 8*k+1)
    (st : strict G k H) (avoid : ¬Occurs G H (2*k+1)) :
    ∃ B : Finset V, ¬ OddIn G B ∧ edges G H + k*#B ≤ edges G B + k*#H + budget k #H := by
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    by_cases odd : OddIn G H
    · obtain ⟨R,rs,sm,credit⟩ := step hk ku size st avoid odd
      obtain ⟨T,tr,tg,best⟩ := optimize G R k
      have le := card_le_card tr
      have th := tr.trans rs
      have price : budget k #T ≤ budget k #R := monotone hk ku le
      have no : ¬ Occurs G T (2*k+1) := by
        rintro ⟨f,fi,fm,fe⟩
        exact avoid ⟨f,fi,fun i => th (fm i),fe⟩
      obtain ⟨B,b0,bp⟩ := ih T ⟨th,fun h => by have := card_le_card h;omega⟩ (by omega) tg no
      exact ⟨B,b0,by omega⟩
    exact ⟨H,odd,by omega⟩

/-- The order-sensitive singleton gain on adjoining a vertex to an
optimal bipartite set. We do not assume this set itself is large. -/
theorem singletonPrice {B : Finset V} (hk : 16 ≤ k) (ku : k ≤ 19)
    (free : ¬OddIn G B) (st : strict G k B)
    (best : ∀ R, ¬OddIn G R → edges G R + k * #B ≤ edges G B + k * #R)
    (x : V) (out : x ∉ B) (size : #(insert x B) ≤ 8*k+1)
    (avoid : ¬Occurs G (insert x B) (2*k+1)) :
    d G B x ≤ k + (if #(insert x B)+12 ≤ 8*k+1 then 0 else 19) := by
  by_cases big : k < d G B x
  case neg => omega
  let H := insert x B
  have hx : x ∈ H := mem_insert_self x B
  have hb : H.erase x = B := erase_insert out
  have card : #H = #B + 1 := card_insert_of_notMem out
  have edge : edges G H = edges G B + d G B x := by
    have p := split_edges G (singleton_subset_iff.mpr hx)
    have one : edges G {x} = 0 := by simpa [pairs] using bound_edges G {x}
    rwa [sdiff_singleton_eq_erase,hb,one,add_zero,sum_singleton] at p
  have odd : OddIn G H := by
    by_contra no
    have := best H no
    rw [card,Nat.mul_add,Nat.mul_one] at this
    omega
  have strictH := OddSmallRound.strictInsert G st x out big
  obtain ⟨l,C,sub,hl,o,hu,hC,cy,missing,_⟩ :=
    unattached G hk ku (H:=H) size strictH odd avoid
  have miss : ¬OddIn G (H.erase x) := by rwa [hb]
  have cx : x ∈ C := by
    by_contra no
    obtain ⟨f,fi,fm,fe⟩ := cy
    exact miss ⟨l,by omega,o,f,fi,fun i =>
      mem_erase.mpr ⟨by intro h; exact no (h ▸ fm i),sub (fm i)⟩,fe⟩
  have sm : ¬OddIn G (C.erase x) := by
    rintro ⟨j,hj,jo,f,fi,fm,fe⟩
    exact miss ⟨j,hj,jo,f,fi,fun i => erase_subset_erase _ sub (fm i),fe⟩
  have cost := mantel G sm
  rw [card_erase_of_mem cx,hC] at cost
  have cut := split_edges G (singleton_subset_iff.mpr cx)
  have one : edges G {x} = 0 := by simpa [pairs] using bound_edges G {x}
  rw [one,sdiff_singleton_eq_erase,sum_singleton] at cut
  have le : d G (C.erase x) x ≤ l-1 := by
    apply (card_le_card (filter_subset ..)).trans
    rw [card_erase_of_mem cx,hC]
  let U := H \ C
  let X := U.filter fun x => d G U x < k
  have xs : X ⊆ U := filter_subset ..
  let R := U \ X
  have rb : R ⊆ B := by
    intro y hy
    have m := mem_sdiff.mp (mem_sdiff.mp hy).1
    rw [← hb]
    exact mem_erase.mpr ⟨fun e => m.2 (e.symm ▸ cx),m.1⟩
  have rf : ¬OddIn G R := by
    rintro ⟨j,hj,jo,f,fi,fm,fe⟩
    exact free ⟨j,hj,jo,f,fi,fun i => rb (fm i),fe⟩
  have a : #U + #C = #H := card_sdiff_add_card_eq_card sub
  have b : #R + #X = #U := card_sdiff_add_card_eq_card xs
  have eq : edges G H = edges G U + edges G C + OddGeneral.contacts G C U := by
    have sw : (∑ x ∈ C, d G U x) = ∑ x ∈ U, d G C x := by
      simpa only [d,sum_const_nat,Nat.mul_one] using sum_cross_weighted G C U (fun _ => 1)
    rw [split_edges G sub,sw]
    rfl
  have rem : shortfall G k U + ∑ x ∈ X, d G U x = k * #X := by
    have diff : shortfall G k U = ∑ x ∈ X, (k - d G U x) := by
      unfold shortfall X
      rw [sum_filter]
      refine sum_congr rfl fun x _ => ?_
      split <;> omega
    rw [diff,← sum_add_distrib]
    calc
      _ = ∑ _ ∈ X, k := sum_congr rfl fun x hx => Nat.sub_add_cancel (mem_filter.mp hx).2.le
      _ = k * #X := by rw [sum_const,smul_eq_mul,mul_comm]
  have pe : edges G U ≤ edges G R + ∑ x ∈ X, d G U x := EvenCore.peel G xs
  have sep : k * #B + k = k * #R + k * #X + k*l := by
    rw [← Nat.mul_add,← Nat.mul_add,b,← hC,a,card,Nat.mul_add,
      Nat.mul_one]
  have v := best R rf
  obtain ⟨_,_,_,full,small,_⟩ := lossCheck hk ku hl o hu
  change #H ≤ 8*k+1 at size
  change d G B x ≤ k + (if #H+12 ≤ 8*k+1 then 0 else 19)
  split
  · have pay := contactCharge hk o hl hu hC sub cy missing (m:=8*k+1-12-l) (by omega)
      (show #U ≤ 8*k+1-12-l by omega)
    unfold U at *
    omega
  · have pay := contactCharge hk o hl hu hC sub cy missing (m:=8*k+1-l) (by omega)
      (show #U ≤ 8*k+1-l by omega)
    unfold U at *
    omega

/-- The finite odd reduction: the original bound for all
odd lengths at least 33. -/
theorem ramsey_odd16 (n : ℕ) (hn : 33 ≤ n) (odd : n%2 = 1) :
    RamseyCycle n (4*n-3) := by
  by_cases high : 41 ≤ n
  · exact OddPanFinish.ramsey_odd20 n high odd
  intro c
  let k := n/2
  have hk : 16 ≤ k := by unfold k;omega
  have up : k ≤ 19 := by unfold k;omega
  have eq : 4*n-3 = 8*k+1 := by unfold k;omega
  by_contra no
  have avoid : ¬ HasMonoCycle c (2*k+1) := by
    rw [show 2*k+1 = n by unfold k;omega]
    exact no
  have limit (H : Finset (Vertex (4*n-3))) : #H ≤ 8*k+1 :=
    (card_le_univ _).trans (by simp [eq])
  have none (g : Color) (H : Finset (Vertex (4*n-3))) :
      ¬ Occurs (c.colourGraph g) H (2*k+1) := by
    rintro ⟨f,fi,_,fe⟩
    exact avoid ⟨f,g,fun _ _ e => fi e,fun i => (fe i).2⟩
  apply OddSmallRound.finish hk (by omega) eq avoid
  intro g
  let G := c.colourGraph g
  obtain ⟨B,free,st,order,best⟩ := OddSmallRound.bestBip G k
  obtain ⟨s,col⟩ := OddBip.bipOfNoOdd _ free
  refine ⟨B,s,col,?_,order,?_⟩
  · have first := floorWithLoss (σ:=19) (by omega) eq avoid g B s col (by
      intro x out
      have a := singletonPrice hk up free st best x out (limit _) (none g _)
      unfold G at a
      split at a <;> omega)
    have len : #(univ \ B) + #B = 8*k+1 :=
      (card_sdiff_add_card_eq_card (subset_univ _)).trans (by simp [eq])
    apply floorWithLoss (σ:=0) (by omega) eq avoid g B s col
    intro x out
    have a := singletonPrice hk up free st best x out (limit _) (none g _)
    rw [card_insert_of_notMem out, if_pos (by omega)] at a
    exact a
  · obtain ⟨H,_,hs,opt⟩ := optimize G univ k
    obtain ⟨A,af,lo⟩ := gain hk up (limit H) hs (none g H)
    have a := best A af
    have t := congrArg (fun u => k*u) (card_sdiff_add_card_eq_card (subset_univ B))
    rw [Nat.mul_add] at t
    have lim : budget k #H ≤ 15*k-142 := by unfold budget credit;split_ifs <;> omega
    unfold G at *
    omega

#print axioms Erdos556.OddGain.unattached
#print axioms Erdos556.OddGain.gain
#print axioms Erdos556.OddGain.singletonPrice
#print axioms Erdos556.OddGain.ramsey_odd16
end Erdos556.OddGain
