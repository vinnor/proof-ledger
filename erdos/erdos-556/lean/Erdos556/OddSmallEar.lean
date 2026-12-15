import Erdos556.OddPan
import Erdos556.OddSmall

/-! The small-parameter adaptive ear cutoff. Strengthen the weighted
exterior support to earn k+5 on high contacts, paying explicitly for the
unique contact exception and for one possible low-degree attachment. -/
namespace Erdos556.OddSmallEar
open Finset SimpleGraph Six Levels OddGeneral OddFinite OddEar OddLower
open OddMid (need weakBound)
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S D Q C : Finset V} {v : ℕ → V} {p k r l t : ℕ} {x y : V}

def w (k r : ℕ) := 7*(k-1-target r)
def alpha (k r : ℕ) := w k r + min (w k r) (k+5)
def testAt (k l r m t : ℕ) :=
  2*l*m + 20 + 14*(k+2*(k*t)) + 4*(w k r-min (w k r) (k+5)) <
    alpha k r*m + 14*need k l r
def table (k l r : ℕ) :=
  9*target r + k < need k l r ∧
  testAt k l r 10 1 ∧ testAt k l r (8*k+1-l) 0 ∧ testAt k l r (4*k+2-l) 1

instance (k l r : ℕ) : Decidable (table k l r) := by unfold table testAt; infer_instance

set_option maxHeartbeats 5000000 in
theorem verify : ∀ i : Fin 4, ∀ j : Fin 11, ∀ s : Fin 13,
    2*(16+i.val)+1 ≤ 17+2*j.val+(s.val+2) → 17+2*j.val < 2*(16+i.val) →
    table (16+i.val) (17+2*j.val) (s.val+2) := by
  decide +kernel

theorem cert (hk : 16 ≤ k) (up : k ≤ 19) (hl : 17 ≤ l) (odd : l%2=1)
    (hu : l+1 ≤ 2*k) (lo : 2 ≤ r) (hi : r ≤ 14) (ld : 2*k+1 ≤ l+r) :
    table k l r := by
  have h := verify ⟨k-16,by omega⟩ ⟨(l-17)/2,by omega⟩ ⟨r-2,by omega⟩
  simp only [show 16+(k-16)=k by omega,show 17+2*((l-17)/2)=l by omega,
    show r-2+2=r by omega] at h
  exact h ld (by omega)

theorem interpolate {m n : ℕ} (ma : 10 ≤ m) (mn : m ≤ n)
    (a : testAt k l r 10 t) (b : testAt k l r n t) : testAt k l r m t := by
  unfold testAt at *
  by_cases h : 2*l ≤ alpha k r
  · have p := Nat.mul_le_mul_right (m-10) h
    have g := Nat.mul_le_mul_left (2*l) ma
    have j := Nat.mul_le_mul_left (alpha k r) ma
    rw [Nat.mul_sub,Nat.mul_sub] at p
    omega
  · have p := Nat.mul_le_mul_right (n-m) (show alpha k r ≤ 2*l by omega)
    have g := Nat.mul_le_mul_left (2*l) mn
    have j := Nat.mul_le_mul_left (alpha k r) mn
    rw [Nat.mul_sub,Nat.mul_sub] at p
    omega

theorem margin {m a h : ℕ} (hk : 16 ≤ k) (hi : r ≤ 14)
    (ma : 10 ≤ m) (mb : m+l ≤ 8*k+1) (ht : t ≤ 1) (att : t = 1 → m+l ≤ 4*k+2)
    (half : 2*h ≤ m+4) (eq : a+h=m) (hcert : table k l r) :
    l*m + 10 + 7*(k+2*(k*t)) + 7*a + 7*(target r*a) <
      7*(k*a) + (k+5)*h + 7*need k l r := by
  obtain ⟨_,start,top,mid⟩ := hcert
  have val : testAt k l r m t := by
    rcases show t = 0 ∨ t = 1 by omega with rfl|rfl
    · apply interpolate ma (by omega : m ≤ 8*k+1-l) _ top
      unfold testAt at start ⊢
      rw [mul_zero]; rw [mul_one] at start; omega
    · exact interpolate ma (by have := att rfl;omega) start mid
  let s := min (w k r) (k+5)
  have p := Nat.mul_le_mul_right (2*h) (show s ≤ k+5 by unfold s;omega)
  have g := Nat.mul_le_mul_left (w k r - s) (show m ≤ 2*a+4 by omega)
  rw [Nat.mul_add,Nat.sub_mul,Nat.sub_mul] at g
  have j := Nat.mul_le_mul_right m (show s ≤ w k r by unfold s;omega)
  have q := Nat.mul_le_mul_right (2*a) (show s ≤ w k r by unfold s;omega)
  have z := congrArg (fun u => s*u) eq
  rw [Nat.mul_add] at z
  change 2*l*m+20+14*(k+2*(k*t))+4*(w k r-s) < (w k r+s)*m+14*need k l r at val
  rw [Nat.add_mul] at val
  rw [Nat.mul_left_comm,Nat.mul_left_comm (k+5)] at p
  rw [Nat.mul_left_comm,Nat.mul_left_comm s] at g
  rw [Nat.mul_left_comm,Nat.mul_left_comm (w k r)] at q
  have e : w k r + 7*target r+7 = 7*k := by unfold w target;omega
  have e' := congrArg (fun u => u*a) e
  simp only [Nat.add_mul,Nat.mul_assoc] at e'
  rw [Nat.mul_assoc 2] at val
  omega

/-- High exterior contacts are charged together with the cost of
deleting their incident exterior edges. -/
theorem mixed (hk : 16 ≤ k) (ht : t ≤ 1) (low : 19 ≤ l) (hu : l+1 ≤ 2*k) (hC : #C = l)
    (sub : C ⊆ S) (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    (weak : #(S.filter fun x => d G S x ≤ k) ≤ t) :
    let U := S \ C
    let H := U.filter fun x => (l+2)/3 < d G C x
    let L := U \ H
    7 * OddGeneral.contacts G C U + 7*edges G U + (k+5)*#H ≤
      7*edges G L + l*#U + 7*(k*#H + #L + k + k*t) + 10 := by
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
      7*d G C x ≤ W x + 7 + 7*(if d G S x ≤ k then k else 0) := by
    obtain ⟨xu,out⟩ := mem_sdiff.mp hx
    have b : ¬(l+2)/3 < d G C x := fun h => out (mem_filter.mpr ⟨xu,h⟩)
    by_cases small : d G S x ≤ k
    · rw [if_pos small];omega
    rw [if_neg small]
    by_cases a : 2 ≤ d G C x
    · rw [split_d G sub] at small
      have big : 7 ≤ d R U x + 1 := by rw [← eq x a]; unfold U; omega
      have p := Nat.mul_le_mul_left (d G C x) big
      unfold W;omega
    omega
  have heavy (x : V) (hx : x ∈ H) :
      7*d G C x + 7*d G U x + (k+5) ≤ W x + 7*k + 7*(d G C x-k) +
        (if k < d G C x then 5 else 0) + (if d G S x ≤ k then 5 else 0) := by
    have a := (mem_filter.mp hx).2
    have b : 7 ≤ d G C x := by omega
    unfold W
    rw [← eq x (by omega),Nat.mul_add,mul_one]
    have base := Nat.mul_le_mul_right (d G U x) b
    by_cases hi : k < d G C x
    · rw [if_pos hi];omega
    rw [if_neg hi]
    by_cases weak : d G S x ≤ k
    · rw [if_pos weak];omega
    rw [if_neg weak]
    rw [split_d G sub x] at weak
    have p : 1 ≤ d G U x := by unfold U;omega
    have w := Nat.mul_le_mul_left (d G C x-7) p
    rw [Nat.mul_one,Nat.sub_mul] at w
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
  have rare : #(H.filter fun x => k < d G C x) ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨a,xa⟩ := mem_filter.mp hx
    obtain ⟨b,ya⟩ := mem_filter.mp hy
    by_contra ne
    have := pair_cap G (by omega) hC sub cycle avoid x (hs a) y (hs b) ne
    omega
  have rare' : #(H.filter fun x => d G S x ≤ k) ≤ 1 :=
    (card_le_card (filter_subset_filter _ (hs.trans sdiff_subset))).trans
      (weak.trans ht)
  have pe : edges G U ≤ edges G L + ∑ x ∈ H, d G U x := EvenCore.peel G hs
  have totals : (∑ x ∈ L, d G C x) + ∑ x ∈ H, d G C x = ∑ x ∈ U, d G C x := sum_sdiff hs
  change 7 * (∑ x ∈ U, d G C x) + 7*edges G U + (k+5)*#H ≤
    7*edges G L + l*#U + 7*(k*#H + #L + k + k*t) + 10
  rw [Nat.mul_comm #H k] at q
  rw [Nat.add_mul (k) 5]
  omega

theorem exterior16 (hk : 16 ≤ k) (up : k ≤ 19) (lo : 2 ≤ r) (hi : r ≤ 14)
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
  by_cases small : #U ≤ 9
  · have pay := tc.1
    have le : OddGeneral.contacts G C U ≤ k * #U := by
      refine sumPair G (by omega) ?_
      intro x hx y hy ne
      exact (pair_cap G (by omega) hC sub cycle avoid x hx y hy ne).trans hu
    have q := Nat.mul_le_mul_left (target r) (show #U-1 ≤ 9 by omega)
    refine ⟨U,Subset.rfl,?_⟩
    unfold U at *
    omega
  obtain ⟨a,_,_⟩ := highs53 G hl odd hu hC sub cycle avoid weak hs
    (fun x hx => (mem_filter.mp hx).2)
  have d := mixed hk ht (by omega : 19 ≤ l) hu hC sub cycle avoid (weakBound st ht weak)
  change 7 * OddGeneral.contacts G C U + 7*edges G U + (k+5)*#H ≤
    7*edges G L + l*#U + 7*(k*#H + #L + k + k*t) + 10 at d
  have num := margin hk hi (show 10 ≤ #U by omega) (by omega : #U+l ≤ 8*k+1)
    ht (by intro e;have := att e;omega) a parts tc
  have eq := congrArg (fun u => k*u) parts
  rw [Nat.mul_add] at eq
  refine ⟨L,ls,?_⟩
  have q := Nat.mul_le_mul_left (target r) (Nat.sub_le #L 1)
  unfold U at *
  omega


/-- After adaptive peeling, order 2k−13 already forces a closing ear. -/
theorem cutoff (hk : 16 ≤ k) (up : k ≤ 19) (ht : t ≤ 1)
    (size : 2*k+2 ≤ #S) (cap : #S ≤ 8*k+1) (attached : t=1 → #S ≤ 4*k+2)
    (h : blockStrict G k t S) (weak : #(S.filter fun x => d G S x ≤ k) ≤ 1)
    (nc : OddBlock.NoCut G S) (avoid : ¬Occurs G S (2*k+1))
    (hl : 17 ≤ l) (odd : l%2=1) (hu : l+1 ≤ 2*k) (hC : #C=l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (missing : ¬Occurs G S (l+2)) :
    edges G C + peelCost (min l (2*k-14)) ≤ pairs (min l (2*k-14)) + peelCost l := by
  obtain ⟨D,dc,δ,price⟩ := adaptive G C
  have dl := (card_le_card dc).trans hC.le
  rw [hC] at price
  by_cases small : #D ≤ 2*k-14
  · have a := price_mono (d:=#D) (n:=min l (2*k-14)) (by omega) (by omega)
    omega
  let r := 2*k+1-#D
  have count : #D+r=2*k+1 := by unfold r;omega
  have lo : 2 ≤ r := by omega
  have hi : r ≤ 14 := by omega
  have card : #(S \ C)+l=#S := by rw [← hC];exact card_sdiff_add_card_eq_card sub
  have debt := (demands G h sub (by omega)).2
  rw [← card,Nat.mul_add] at debt
  have credit : k * #(S \ C) + need k l r ≤ OddGeneral.contacts G C (S \ C) +
      edges G (S \ C) + k*t := by
    unfold need
    rw [show 2*k+1-r=#D by omega]
    have lower := debt
    have z := Nat.mul_le_mul_left k dl
    have b : pairs #D ≤ k * #D := by
      unfold pairs
      have y := Nat.mul_le_mul_left #D (show #D-1 ≤ 2*k by omega)
      rw [Nat.mul_left_comm,Nat.mul_comm #D k] at y
      omega
    have p : peelCost l ≤ peelCost #D + k * (l-#D) := by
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
    rw [Nat.mul_sub] at p
    omega
  have sd := dc.trans sub
  obtain ⟨L,ls,pay⟩ := exterior16 hk up lo hi size cap ht attached h weak hl odd hu hC sub cycle
    missing (by omega) credit
  have out : L ⊆ S \ D := by
    intro x hx
    obtain ⟨a,b⟩ := mem_sdiff.mp (ls hx)
    exact mem_sdiff.mpr ⟨a,fun d => b (dc d)⟩
  obtain ⟨p,v,e⟩ := minimize (earOfDensity nc sd (by omega) out (r:=r)
    (by unfold target;omega) (by unfold target;omega) pay)
  have ep := e.eligible
  have short := OddPan.short14 e hk (Or.inl hi) sd count cap weak (by
    intro wide
    have bound := weakBound h ht weak
    by_cases t1 : t = 1
    · have := attached t1;omega
    omega)
  have len : 2*k+1-p+p = 2*k+1 := by omega
  exfalso
  apply avoid
  rw [← len]
  exact close e.toEar sd (by omega) δ (by omega) (by omega)

#print axioms Erdos556.OddSmallEar.mixed
#print axioms Erdos556.OddSmallEar.cutoff
end Erdos556.OddSmallEar
