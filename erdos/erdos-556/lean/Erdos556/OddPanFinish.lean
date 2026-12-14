import Erdos556.OddPan
import Erdos556.OddSmallRound
namespace Erdos556.OddPanFinish
open Finset SimpleGraph Six Levels OddGeneral OddFinite OddEar OddLower
open OddMid (need weakBound)
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S D Q C : Finset V} {v : ℕ → V} {p k r l t : ℕ} {x y : V}

def w (k r : ℕ) := 9*(k-1-target r)
def alpha (k r : ℕ) := w k r + min (w k r) k
def testAt (k l r m t : ℕ) :=
  2*l*m + 18*(k+2*(k*t)) + 4*(w k r-min (w k r) k) <
    alpha k r*m + 18*need k l r
def table (k l r : ℕ) :=
  12*target r + k < need k l r ∧
  testAt k l r 13 1 ∧ testAt k l r (8*k+1-l) 0 ∧ testAt k l r (4*k+2-l) 1

instance (k l r : ℕ) : Decidable (table k l r) := by unfold table testAt; infer_instance

set_option maxHeartbeats 5000000 in
theorem verify : ∀ i : Fin 3, ∀ j : Fin 14, ∀ s : Fin 15,
    2*(20+i.val)+1 ≤ 17+2*j.val+(s.val+2) → 17+2*j.val < 2*(20+i.val) →
    table (20+i.val) (17+2*j.val) (s.val+2) := by
  decide +kernel

theorem cert (hk : 20 ≤ k) (up : k ≤ 22) (hl : 17 ≤ l) (odd : l%2=1)
    (hu : l+1 ≤ 2*k) (lo : 2 ≤ r) (hi : r ≤ 16) (ld : 2*k+1 ≤ l+r) :
    table k l r := by
  have h := verify ⟨k-20,by omega⟩ ⟨(l-17)/2,by omega⟩ ⟨r-2,by omega⟩
  simp only [show 20+(k-20)=k by omega,show 17+2*((l-17)/2)=l by omega,
    show r-2+2=r by omega] at h
  exact h ld (by omega)

theorem interpolate {m n : ℕ} (ma : 13 ≤ m) (mn : m ≤ n)
    (a : testAt k l r 13 t) (b : testAt k l r n t) : testAt k l r m t := by
  unfold testAt at *
  by_cases h : 2*l ≤ alpha k r
  · have p := Nat.mul_le_mul_right (m-13) h
    have g := Nat.mul_le_mul_left (2*l) ma
    have j := Nat.mul_le_mul_left (alpha k r) ma
    rw [Nat.mul_sub,Nat.mul_sub] at p
    omega
  · have p := Nat.mul_le_mul_right (n-m) (show alpha k r ≤ 2*l by omega)
    have g := Nat.mul_le_mul_left (2*l) mn
    have j := Nat.mul_le_mul_left (alpha k r) mn
    rw [Nat.mul_sub,Nat.mul_sub] at p
    omega

theorem margin {m a h : ℕ} (hk : 20 ≤ k) (hi : r ≤ 16)
    (ma : 13 ≤ m) (mb : m+l ≤ 8*k+1) (ht : t ≤ 1) (att : t = 1 → m+l ≤ 4*k+2)
    (half : 2*h ≤ m+4) (eq : a+h=m) (hcert : table k l r) :
    l*m + 9*(k+2*(k*t)) + 9*a + 9*(target r*a) <
      9*(k*a) + k*h + 9*need k l r := by
  obtain ⟨_,start,top,mid⟩ := hcert
  have val : testAt k l r m t := by
    rcases show t = 0 ∨ t = 1 by omega with rfl|rfl
    · apply interpolate ma (by omega : m ≤ 8*k+1-l) _ top
      unfold testAt at start ⊢
      rw [mul_zero]; rw [mul_one] at start; omega
    · exact interpolate ma (by have := att rfl;omega) start mid
  let s := min (w k r) k
  have p := Nat.mul_le_mul_right (2*h) (show s ≤ k by unfold s;omega)
  have g := Nat.mul_le_mul_left (w k r - s) (show m ≤ 2*a+4 by omega)
  rw [Nat.mul_add,Nat.sub_mul,Nat.sub_mul] at g
  have j := Nat.mul_le_mul_right m (show s ≤ w k r by unfold s;omega)
  have q := Nat.mul_le_mul_right (2*a) (show s ≤ w k r by unfold s;omega)
  have z := congrArg (fun u => s*u) eq
  rw [Nat.mul_add] at z
  change 2*l*m+18*(k+2*(k*t))+4*(w k r-s) < (w k r+s)*m+18*need k l r at val
  rw [Nat.add_mul] at val
  rw [Nat.mul_left_comm,Nat.mul_left_comm k] at p
  rw [Nat.mul_left_comm,Nat.mul_left_comm s] at g
  rw [Nat.mul_left_comm,Nat.mul_left_comm (w k r)] at q
  have e : w k r + 9*target r+9 = 9*k := by unfold w target;omega
  have e' := congrArg (fun u => u*a) e
  simp only [Nat.add_mul,Nat.mul_assoc] at e'
  rw [Nat.mul_assoc 2] at val
  omega
/-- High exterior contacts are charged together with the cost of
deleting their incident exterior edges. -/
theorem mixed (hk : 20 ≤ k) (low : 25 ≤ l) (hu : l+1 ≤ 2*k) (hC : #C = l)
    (sub : C ⊆ S) (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    (weak : #(S.filter fun x => d G S x ≤ k) ≤ t) :
    let U := S \ C
    let H := U.filter fun x => (l+2)/3 < d G C x
    let L := U \ H
    9 * OddGeneral.contacts G C U + 9*edges G U + k*#H ≤
      9*edges G L + l*#U + 9*(k*#H + #L + k + k*t) := by
  let U := S \ C
  let H := U.filter fun x => (l+2)/3 < d G C x
  let L := U \ H
  let R := retained G (d G C)
  let W := fun x => d G C x * (d R U x + 1)
  have hs : H ⊆ U := filter_subset ..
  have ls : L ⊆ U := sdiff_subset
  have eq (x : V) (a : 2 ≤ d G C x) : d G U x = d R U x := by
    change #(U.filter (G.Adj x)) = #(U.filter (R.Adj x))
    congr 1
    ext y
    rw [mem_filter,mem_filter]
    change _ ↔ (y ∈ U ∧ G.Adj x y ∧ 2 ≤ d G C x + d G C y)
    exact ⟨fun t => ⟨t.1,t.2,by omega⟩, fun t => ⟨t.1,t.2.1⟩⟩
  have light (x : V) (hx : x ∈ L) :
      9*d G C x ≤ W x + 9 + 9*(if d G S x ≤ k then k else 0) := by
    obtain ⟨xu,out⟩ := mem_sdiff.mp hx
    have b : ¬(l+2)/3 < d G C x := fun h => out (mem_filter.mpr ⟨xu,h⟩)
    by_cases small : d G S x ≤ k
    · rw [if_pos small];omega
    rw [if_neg small]
    by_cases a : 2 ≤ d G C x
    · rw [split_d G sub] at small
      have big : 9 ≤ d R U x + 1 := by rw [← eq x a]; unfold U; omega
      have p := Nat.mul_le_mul_left (d G C x) big
      unfold W;omega
    omega
  have heavy (x : V) (hx : x ∈ H) :
      9*d G C x + 9*d G U x + k ≤ W x + 9*k + 9*(d G C x-k) := by
    have a := (mem_filter.mp hx).2
    have b : 9 ≤ d G C x := by omega
    unfold W
    rw [← eq x (by omega),Nat.mul_add,mul_one]
    have := Nat.mul_le_mul_right (d G U x) b
    omega
  have p := sum_le_sum light
  have q := sum_le_sum heavy
  simp only [sum_add_distrib,← mul_sum,← sum_filter,sum_const,smul_eq_mul] at p q
  have small : #(L.filter fun x => d G S x ≤ k) ≤ t :=
    (card_le_card (filter_subset_filter _ (ls.trans sdiff_subset))).trans weak
  have st := Nat.mul_le_mul_right k small
  rw [Nat.mul_comm t k] at st
  have budget : (∑ x ∈ L, W x) + ∑ x ∈ H, W x ≤ l*#U :=
    (sum_sdiff hs (f:=W)).le.trans (chargeAll G (by omega) hC sub cycle avoid)
  have hc : (∑ x ∈ H, (d G C x-k)) ≤ k := by
    by_cases high : ∃ x ∈ H, k < d G C x
    · obtain ⟨x,hx,h⟩ := high
      rw [sum_eq_single_of_mem x hx]
      · have b : d G C x ≤ l := (card_le_card (filter_subset ..)).trans hC.le
        omega
      intro y hy ne
      have := pair_cap G (by omega) hC sub cycle avoid x (hs hx) y (hs hy) ne.symm
      omega
    push Not at high
    rw [sum_eq_zero (fun x hx => Nat.sub_eq_zero_of_le (high _ hx))]
    omega
  have pe : edges G U ≤ edges G L + ∑ x ∈ H, d G U x := EvenCore.peel G hs
  have totals : (∑ x ∈ L, d G C x) + ∑ x ∈ H, d G C x = ∑ x ∈ U, d G C x := sum_sdiff hs
  change 9 * (∑ x ∈ U, d G C x) + 9*edges G U + k*#H ≤
    9*edges G L + l*#U + 9*(k*#H + #L + k + k*t)
  rw [Nat.mul_comm #H k] at q
  omega

theorem exterior20 (hk : 20 ≤ k) (up : k ≤ 22) (lo : 2 ≤ r) (hi : r ≤ 16)
    (size : 2*k+2 ≤ #S) (cap : #S ≤ 8*k+1)
    (ht : t ≤ 1) (att : t=1 → #S ≤ 4*k+2) (st : blockStrict G k t S)
    (weak : #(S.filter fun x => d G S x ≤ k) ≤ 1)
    (hl : 17 ≤ l) (odd : l%2 = 1) (hu : l+1 ≤ 2*k) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    (dl : 2*k+1 ≤ l+r)
    (h : k * #(S \ C) + need k l r ≤ OddGeneral.contacts G C (S \ C) + edges G (S \ C) + k*t) :
    ∃ L ⊆ S \ C, target r * (#L-1) < edges G L := by
  let U := S \ C
  let H := U.filter fun x => (l+2)/3 < d G C x
  let L := U \ H
  have hs : H ⊆ U := filter_subset ..
  have ls : L ⊆ U := sdiff_subset
  have card : #U+l = #S := by rw [← hC]; exact card_sdiff_add_card_eq_card sub
  have parts : #L + #H = #U := card_sdiff_add_card_eq_card hs
  have tc := cert hk up hl odd hu lo hi dl
  have tk := Nat.mul_le_mul_left k ht
  rw [mul_one] at tk
  by_cases small : #U ≤ 12
  · have pay := tc.1
    have le : OddGeneral.contacts G C U ≤ k * #U := by
      refine sumPair G (by omega) ?_
      intro x hx y hy ne
      exact (pair_cap G (by omega) hC sub cycle avoid x hx y hy ne).trans hu
    have q := Nat.mul_le_mul_left (target r) (show #U-1 ≤ 12 by omega)
    refine ⟨U,Subset.rfl,?_⟩
    unfold U at *
    omega
  obtain ⟨a,_,_⟩ := highs53 G hl odd hu hC sub cycle avoid weak hs
    (fun x hx => (mem_filter.mp hx).2)
  have d := mixed hk (by omega : 25 ≤ l) hu hC sub cycle avoid (weakBound st ht weak)
  change 9 * OddGeneral.contacts G C U + 9*edges G U + k*#H ≤
    9*edges G L + l*#U + 9*(k*#H + #L + k + k*t) at d
  have num := margin hk hi (show 13 ≤ #U by omega) (by omega : #U+l ≤ 8*k+1)
    ht (by intro e;have := att e;omega) a parts tc
  have eq := congrArg (fun u => k*u) parts
  rw [Nat.mul_add] at eq
  refine ⟨L,ls,?_⟩
  have q := Nat.mul_le_mul_left (target r) (Nat.sub_le #L 1)
  unfold U at *
  omega

theorem smallPan (hk : 20 ≤ k) (up : k ≤ 22) {t : ℕ} (ht : t ≤ 1)
    (size : 2*k+2 ≤ #S) (cap : #S ≤ 8*k+1)
    (attached : t=1 → #S ≤ 4*k+2)
    (h : blockStrict G k t S) (weak : #(S.filter fun x => d G S x ≤ k) ≤ 1)
    (nc : OddBlock.NoCut G S)
    (o : OddBlock.OddIn G S) (avoid : ¬ Occurs G S (2*k+1)) :
    ∃ l, ∃ C ⊆ S, 17 ≤ l ∧ l%2 = 1 ∧ l+1 ≤ 2*k ∧ #C = l ∧ Occurs G C l ∧
      ¬ Occurs G S (l+2) ∧ edges G C + peelCost (min l (2*k-16)) ≤
        pairs (min l (2*k-16)) + peelCost l := by
  have long := OddLong.long G hk weak o nc
  obtain ⟨l,hl,hi,odd,c,missing⟩ := seed17 G (by omega) (by omega) ht h long avoid
  obtain ⟨f,fi,fm,fe⟩ := c
  let C := univ.image f
  have sub : C ⊆ S := by
    intro x hx; obtain ⟨i,_,rfl⟩ := mem_image.mp hx; exact fm _
  have hC : #C = l := by simp [C,card_image_of_injective _ fi]
  have cycle : Occurs G C l := ⟨f,fi,fun i => mem_image_of_mem _ (mem_univ i),fe⟩
  have hu : l+1 ≤ 2*k := by omega
  refine ⟨l,C,sub,hl,odd,hu,hC,cycle,missing,?_⟩
  obtain ⟨D,dc,δ,dense⟩ := adaptive G C
  rw [hC] at dense
  have dl := (card_le_card dc).trans hC.le
  by_cases little : #D ≤ 2*k-16
  · have cost := price_mono (d:=#D) (n:=min l (2*k-16)) (by omega) (by omega)
    omega
  let r := 2*k+1-#D
  have count : #D+r = 2*k+1 := by unfold r;omega
  have lo : 2 ≤ r := by omega
  have rt : r ≤ 16 := by omega
  have card : #(S \ C)+l = #S := by rw [← hC]; exact card_sdiff_add_card_eq_card sub
  have aa := (demands G h sub (by omega)).2
  have credit : k * #(S \ C) + need k l r ≤
      OddGeneral.contacts G C (S \ C) + edges G (S \ C) + k*t := by
    rw [← card,Nat.mul_add] at aa
    unfold need
    rw [show 2*k+1-r = #D by omega]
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
    have kd := Nat.mul_le_mul_left k dl
    rw [Nat.mul_sub] at fee
    have cost : pairs #D ≤ k * #D := by
      unfold pairs
      have b := Nat.mul_le_mul_left #D (show #D-1 ≤ 2*k by omega)
      rw [Nat.mul_left_comm,Nat.mul_comm #D k] at b
      omega
    omega
  have full : 4*k+2 < #S → #(S.filter fun x => d G S x ≤ k) = 0 := by
    intro big
    have h0 := weakBound h ht weak
    have := attached
    by_cases z : t=1
    · have := attached z;omega
    omega
  have sd := dc.trans sub
  have dr := (card_le_card dc).trans hC.le
  obtain ⟨L,ls,pay⟩ := exterior20 hk up lo rt size (by omega) ht attached h weak hl odd hu hC sub cycle
    missing (by omega) credit
  have out : L ⊆ S \ D := by
    intro x hx
    obtain ⟨a,b⟩ := mem_sdiff.mp (ls hx)
    exact mem_sdiff.mpr ⟨a,fun d => b (dc d)⟩
  obtain ⟨p,v,e⟩ := minimize (earOfDensity nc sd (by omega) out (r:=r)
    (by unfold target;omega) (by unfold target;omega) pay)
  have ep := e.eligible
  have short := OddPan.short14 e (by omega) (Or.inr ⟨hk,rt⟩) sd count cap weak full
  have len : 2*k+1-p+p = 2*k+1 := by omega
  exfalso
  apply avoid
  rw [← len]
  exact close e.toEar sd (by omega) δ (by omega) (by omega)


def charge (k l m : ℕ) :=
  (l*m + k*m + k*(l-(k+1)) - k*k) / (k+1)

def price (k l m g : ℕ) :=
  let d := min l (2*k-16)
  pairs d + peelCost l + charge k l (m-l) ≤ peelCost d + k*l + g

def certLoss (k l : ℕ) :=
  let d := min l (2*k-16)
  price k l (8*k+1) 85 ∧ price k l (8*k+1-17) 35 ∧ price k l (8*k+1-34) 0 ∧
  pairs d + peelCost l + charge k l (4*k+2-l) + k ≤ peelCost d + k*l ∧
  (l-1)*(l-1)/4 + (l-1) + charge k l (8*k+1-l) ≤ k*l

instance (k l : ℕ) : Decidable (certLoss k l) := by unfold certLoss price;infer_instance

theorem lossTable : ∀ i : Fin 3, ∀ j : Fin 14, 17+2*j.val < 2*(20+i.val) →
    certLoss (20+i.val) (17+2*j.val) := by
  decide +kernel

theorem lossCheck (hk : 20 ≤ k) (up : k ≤ 22)
    (hl : 17 ≤ l) (odd : l%2=1) (hu : l+1 ≤ 2*k) : certLoss k l := by
  have h := lossTable ⟨k-20,by omega⟩ ⟨(l-17)/2,by omega⟩
  simp only [show 20+(k-20)=k by omega,show 17+2*((l-17)/2)=l by omega] at h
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



theorem contactCharge (hl : 17 ≤ l) (hu : l+1 ≤ 2*k) (hC : #C = l)
    (sub : C ⊆ S) (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    {m : ℕ} (hm : 2*k ≤ m) (um : #(S \ C) ≤ m) :
    OddGeneral.contacts G C (S \ C) ≤ shortfall G k (S \ C) + charge k l m := by
  let U := S \ C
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
  change #U ≤ m at um
  have pay := singleton (k:=k) hm (counts_le.trans um)
  have total := Nat.mul_le_mul_left l um
  by_cases lo : OddGeneral.contacts G C U ≤ shortfall G k U
  · exact lo.trans (Nat.le_add_right _ _)
  change OddGeneral.contacts G C U ≤ shortfall G k U + charge k l m
  have bound : OddGeneral.contacts G C U - shortfall G k U ≤ charge k l m := by
    apply (Nat.le_div_iff_mul_le (show 0 < k+1 by omega)).mpr
    rw [Nat.mul_comm,Nat.mul_sub]
    have p := Nat.mul_le_mul_left (k+1) (le_of_not_ge lo)
    unfold U at *
    omega
  omega

open OddBlock
variable {H : Finset V}

theorem unattached (G : SimpleGraph V) [DecidableRel G.Adj]
    (hk : 20 ≤ k) (ku : k ≤ 22) (global : #H ≤ 8*k+1) (st : strict G k H)
    (odd : OddIn G H) (avoid : ¬Occurs G H (2*k+1)) :
    ∃ l, ∃ C ⊆ H, 17 ≤ l ∧ l%2 = 1 ∧ l+1 ≤ 2*k ∧ #C = l ∧ Occurs G C l ∧
      ¬ Occurs G H (l+2) ∧ edges G C + peelCost (min l (2*k-16)) ≤
        pairs (min l (2*k-16)) + peelCost l := by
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
  have lim := (lossCheck hk ku hl o hu).2.2.2.1
  have um : #(S \ C) ≤ 4*k+2-l := by
    have a := card_sdiff_add_card_eq_card sub
    omega
  have pay := contactCharge hl hu hC sub cycle missing (by omega) um
  have d := (demands G bl sub (by omega)).1
  rw [hC,mul_one] at d
  omega

/-- Removing a single vertex does not turn a strict nonbipartite
subset into a bipartite one: use the coarse Mantel charge on C−x. -/
theorem single (hk : 20 ≤ k) (ku : k ≤ 22) (size : #H ≤ 8*k+1)
    (st : strict G k H) (avoid : ¬Occurs G H (2*k+1))
    (x : V) (_hx : x ∈ H) (miss : ¬OddIn G (H.erase x)) : ¬OddIn G H := by
  intro odd
  obtain ⟨l,C,sub,hl,o,hu,hC,cycle,missing,_⟩ := unattached G hk ku size st odd avoid
  have cx : x ∈ C := by
    by_contra no
    obtain ⟨f,fi,fm,fe⟩ := cycle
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
  have um : #(H \ C) ≤ 8*k+1-l := by
    have a := card_sdiff_add_card_eq_card sub
    omega
  have pay := contactCharge hl hu hC sub cycle missing (by omega) um
  have d := (demands G (strict_block G st) sub (by omega)).1
  rw [hC,mul_zero] at d
  have lim := (lossCheck hk ku hl o hu).2.2.2.2
  omega

/-- One-step credit is 85 at full order, 35 after losing 17 vertices,
and zero after losing 34. No strict nonbipartite piece can continue
past the zero-credit row. -/
def budget (k m : ℕ) :=
  if m+34 ≤ 8*k+1 then 0 else if m+17 ≤ 8*k+1 then 35 else 120

private theorem step (hk : 20 ≤ k) (ku : k ≤ 22) (size : #S ≤ 8*k+1)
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
  obtain ⟨big,mid,small,_⟩ := lossCheck hk ku hl o hu
  have pay {m g : ℕ} (cap : #S ≤ m) (min : 2*k ≤ m-l) (e : price k l m g) :
      edges G S + k*#R ≤ edges G R + k*#S + g := by
    have ch := contactCharge hl hu hC sub cycle missing min (show #U ≤ m-l by omega)
    unfold price at e
    rw [hC] at sep
    change OddGeneral.contacts G C U ≤ shortfall G k U + charge k l (m-l) at ch
    omega
  unfold budget
  by_cases s : #S+34 ≤ 8*k+1
  · have := pay (by omega : #S ≤ 8*k+1-34) (by omega) small
    split_ifs <;> omega
  by_cases t : #S+17 ≤ 8*k+1
  · have := pay (by omega : #S ≤ 8*k+1-17) (by omega) mid
    split_ifs <;> omega
  have := pay size (by omega) big
  split_ifs <;> omega

theorem gain (hk : 20 ≤ k) (ku : k ≤ 22) (size : #H ≤ 8*k+1)
    (st : strict G k H) (avoid : ¬Occurs G H (2*k+1)) :
    ∃ B : Finset V, ¬ OddIn G B ∧ edges G H + k*#B ≤ edges G B + k*#H + budget k #H := by
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    by_cases odd : OddIn G H
    · obtain ⟨R,rs,sm,credit⟩ := step hk ku size st avoid odd
      obtain ⟨T,tr,tg,best⟩ := optimize G R k
      have le := card_le_card tr
      have th := tr.trans rs
      have price : budget k #T ≤ budget k #R := by unfold budget; split_ifs <;> omega
      have no : ¬ Occurs G T (2*k+1) := by
        rintro ⟨f,fi,fm,fe⟩
        exact avoid ⟨f,fi,fun i => th (fm i),fe⟩
      obtain ⟨B,b0,bp⟩ := ih T ⟨th,fun h => by have := card_le_card h;omega⟩ (by omega) tg no
      exact ⟨B,b0,by omega⟩
    exact ⟨H,odd,by omega⟩

/-- Full odd-order bound for n≥41. -/
theorem ramsey_odd20 (n : ℕ) (hn : 41 ≤ n) (odd : n%2 = 1) :
    RamseyCycle n (4*n-3) := by
  by_cases high : 47 ≤ n
  · exact OddMid.ramsey_odd23 n high odd
  intro c
  let k := n/2
  have hk : 20 ≤ k := by unfold k;omega
  have up : k ≤ 22 := by unfold k;omega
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
  apply OddSmallRound.ofGain (by omega) up eq avoid
  · intro g H st
    obtain ⟨B,b0,be⟩ := gain hk up (limit H) st (none g H)
    have pay : budget k #H ≤ 15*k-142 := by unfold budget; split_ifs <;> omega
    exact ⟨B,b0,by omega⟩
  intro g H st
  exact single hk up (limit H) st (none g H)

#print axioms Erdos556.OddPanFinish.smallPan
#print axioms Erdos556.OddPanFinish.unattached
#print axioms Erdos556.OddPanFinish.gain
#print axioms Erdos556.OddPanFinish.single
#print axioms Erdos556.OddPanFinish.ramsey_odd20
end Erdos556.OddPanFinish
