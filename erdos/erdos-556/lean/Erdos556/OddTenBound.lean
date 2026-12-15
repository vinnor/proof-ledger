import Erdos556.OddPanFinish

/-! Sharp order-4k edge cap for k = 9, 10, 11.  No external extremal
or cycle-length theorem is assumed. -/
namespace Erdos556.OddTenBound
open Finset SimpleGraph Six Levels OddGeneral OddBlock OddFinite OddEar OddLower EvenCore
open OddMid (firstContact lastContact weakBound need)
open OddPanFinish (charge)
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S D Q C H : Finset V} {v : ℕ → V} {p k r l t : ℕ} {x y : V}

/-- Two pieces meeting at a cut vertex would have total order ≥4k+2. -/
theorem nocut (size : #S ≤ 4*k) (st : strict G k S) : NoCut G S := by
  intro z zs A B an bn dis cover
  by_contra h
  have no : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := fun a ha b hb ab => h ⟨a,ha,b,hb,ab⟩
  have pc : Piece G S S z := ⟨Subset.rfl,zs,fun _ _ _ _ h _ => h⟩
  have pa := subpiece G pc zs cover no (Or.inr rfl)
  have pb := subpiece G pc zs ((union_comm B A).trans cover)
    (fun b hb a ha e => no a ha b hb e.symm) (Or.inr rfl)
  have za : z ∉ A := by intro e; have h := mem_union_left B e;rw [cover] at h;simp at h
  have zb : z ∉ B := by intro e; have h := mem_union_right A e;rw [cover] at h;simp at h
  have sa := card_insert_of_notMem za
  have sb := card_insert_of_notMem zb
  have ah := card_pos.mpr an
  have bh := card_pos.mpr bn
  have sz := congrArg Finset.card cover
  rw [card_union_of_disjoint dis,card_erase_of_mem zs] at sz
  have ma := size_floor G (transfer G st pa) (by omega)
  have mb := size_floor G (transfer G st pb) (by omega)
  omega

omit [DecidableRel G.Adj] in
private theorem triangleEar (e : Ear G S D p v) (big : 3 ≤ p) (sd : D ⊆ S) (card : #D=3)
    (cl : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → G.Adj x y) :
    ∃ l, 5 ≤ l ∧ l%2 = 1 ∧ Occurs G S l := by
  have inside (i : ℕ) (hi : i ≤ p+1) : v i ∈ S := by
    by_cases l : i=0
    · subst i; exact sd e.start
    by_cases r : i=p+1
    · subst i;exact sd e.stop
    exact (mem_sdiff.mp (e.internal i (by omega) (by omega))).1
  have ne : v (p+1) ≠ v 0 := by
    intro h
    have := e.inj _ _ le_rfl (by omega) h
    omega
  by_cases odd : p%2=1
  · refine ⟨p+2,by omega,by omega,occurs_nat G (w:=v) (fun i hi => inside i (by omega))
      (fun i j hi hj => e.inj i j (by omega) (by omega)) (fun i hi => e.edge i (by omega)) ?_⟩
    exact cl _ e.stop _ e.start ne
  have haveZ : 0 < #((D.erase (v 0)).erase (v (p+1))) := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne,e.stop⟩),card_erase_of_mem e.start,card]
    decide
  obtain ⟨z,hz⟩ := card_pos.mp haveZ
  obtain ⟨zs,h⟩ := mem_erase.mp hz
  obtain ⟨z0,zd⟩ := mem_erase.mp h
  have fresh (i : ℕ) (hi : i ≤ p+1) : z ≠ v i := by
    by_cases l : i=0
    · subst i; exact z0
    by_cases r : i=p+1
    · subst i; exact zs
    exact fun eq => (mem_sdiff.mp (e.internal i (by omega) (by omega))).2 (eq ▸ zd)
  let w := fun i => if i = p+2 then z else v i
  refine ⟨p+3,by omega,by omega,occurs_nat G (w:=w) ?_ ?_ ?_ ?_⟩
  · intro i hi; unfold w; split
    · exact sd zd
    exact inside i (by omega)
  · intro i j hi hj eq
    unfold w at eq; split_ifs at eq
    · omega
    · exact False.elim (fresh _ (by omega) eq)
    · exact False.elim (fresh _ (by omega) eq.symm)
    exact e.inj _ _ (by omega) (by omega) eq
  · intro i hi
    by_cases endpt : i = p+1
    · subst i;simpa [w] using cl _ e.stop _ zd zs.symm
    unfold w
    rw [if_neg (by omega),if_neg (by omega)]
    exact e.edge i (by omega)
  · simpa [w] using cl _ zd _ e.start z0


theorem long (hk : 9 ≤ k) (st : strict G k S) (nc : NoCut G S)
    (odd : OddIn G S) : ∃ l, 5 ≤ l ∧ l%2 = 1 ∧ Occurs G S l := by
  obtain ⟨l,hl,o,cy⟩ := odd
  by_cases big : 5 ≤ l
  · exact ⟨l,big,o,cy⟩
  have eq : l=3 := by omega
  subst l
  obtain ⟨f,fi,fm,fe⟩ := cy
  let D := univ.image f
  have sd : D ⊆ S := by
    intro x hx;obtain ⟨i,_,rfl⟩ := mem_image.mp hx;exact fm _
  have card : #D = 3 := by simp [D,card_image_of_injective _ fi]
  have cl : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → G.Adj x y := by
    intro x hx y hy ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    have ij : i ≠ j := fun h => ne (congrArg f h)
    have step : j = next i ∨ i = next j := by
      fin_cases i <;> fin_cases j <;> first | decide | contradiction
    rcases step with h|h
    · rw [h]; exact fe i
    rw [h];exact (fe j).symm
  have sz : 2*k+1 ≤ #S := by
    have vs := fm (0 : Fin 3)
    have pc : Piece G S S (f 0) := ⟨Subset.rfl,vs,fun _ _ _ _ h _ => h⟩
    have := card_le_card sd
    exact size_floor G (transfer G st pc) (by omega)
  have dense : 1 * (#(S \ D)-1) < edges G (S \ D) := by
    have q : ∀ u ∈ S \ D, 3 ≤ d G (S \ D) u := by
      intro u hu
      have a := strict_degree G st u (mem_sdiff.mp hu).1
      rw [split_d G sd] at a
      have le : d G D u ≤ #D := card_le_card (filter_subset ..)
      omega
    have s := sum_le_sum q
    rw [hand,sum_const,smul_eq_mul] at s
    rw [card_sdiff_of_subset sd] at *
    omega
  obtain ⟨p,hp,v,ear⟩ := earOfDensity nc sd (by omega) Subset.rfl (by decide)
    (by decide : 3 ≤ 1+2) dense
  exact triangleEar ear hp sd card cl

theorem seed (hk : 9 ≤ k) (size : #S ≤ 4*k)
    (st : strict G k S) (nc : NoCut G S) (odd : OddIn G S)
    (avoid : ¬ Occurs G S (2*k+1)) :
    ∃ l, 5 ≤ l ∧ l+2 ≤ 2*k+1 ∧ l%2 = 1 ∧ Occurs G S l ∧ ¬ Occurs G S (l+2) := by
  classical
  have first := long hk st nc odd
  let P := fun j => 5 ≤ j ∧ j%2 = 1 ∧ Occurs G S j
  let l := Nat.find (show ∃ j, P j from first)
  have p : P l := Nat.find_spec first
  obtain ⟨large,o,cycle⟩ := p
  have lt : l < 2*k+1 := by
    by_contra! ge
    have ne : l ≠ 2*k+1 := by intro e; rw [e] at cycle; contradiction
    have len : 2*k+3 ≤ l := by omega
    have minimal (j : ℕ) (hj : 9 ≤ j) (small : j < l) (jo : j%2 = 1) (cy : Occurs G S j) :
        False := (Nat.find_min first small) ⟨by omega,jo,cy⟩
    have bad := seedBudget G (s:=9) (by decide) (by decide) (by omega) o
      (by omega) (strict_block G st) cycle minimal
    have sub : l ≤ #S := by
      obtain ⟨f,fi,fm,_⟩ := cycle
      have s : univ.image f ⊆ S := by
        intro x hx; obtain ⟨i,_,rfl⟩ := mem_image.mp hx; exact fm _
      simpa [card_image_of_injective _ fi] using card_le_card s
    have prod := Nat.mul_le_mul_left k (by omega : 21 ≤ l)
    omega
  obtain ⟨j,a,b,c,d,e⟩ := two_step_gap (Occurs G S) lt (by omega) cycle avoid
  exact ⟨j,by omega,b,by omega,d,e⟩


/-- At small order the middle of a long eligible ear itself gives a
low degree vertex: both core contacts and bypass chords are forbidden. -/
theorem short (e : Least G S D r p v) (hk : 9 ≤ k) (hr : r ≤ 7)
    (sd : D ⊆ S) (count : #D+r = 2*k+1)
    (size : #S ≤ 4*k) (st : strict G k S) : p ≤ 2*k-2 := by
  by_contra! bad
  have hp : 17 ≤ p := by omega
  let Q := (Icc 1 p).image v
  have qs : Q ⊆ S \ D := by
    intro x hx
    obtain ⟨i,h,rfl⟩ := mem_image.mp hx
    exact e.internal _ (mem_Icc.mp h).1 (mem_Icc.mp h).2
  have cq : #Q = p := by
    have inj : Set.InjOn v (Icc 1 p) := by
      intro i hi j hj eq
      exact e.inj _ _ ((mem_Icc.mp hi).2.trans (by omega))
        ((mem_Icc.mp hj).2.trans (by omega)) eq
    unfold Q;rw [card_image_of_injOn inj,Nat.card_Icc];omega
  have core : N G D (v 7) = ∅ := by
    ext x
    simp only [N,mem_filter,notMem_empty,iff_false]
    rintro ⟨xd,a⟩
    have f := firstContact e (by omega : r ≤ 7) (by omega) xd a
    have g := lastContact e (by omega : 2 ≤ 7) (by omega) xd a
    have := e.inj _ _ (by omega) (by omega) (f.symm.trans g)
    omega
  have path : N G Q (v 7) ⊆ {v 6,v 8} := by
    intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp a
    obtain ⟨jl,ju⟩ := mem_Icc.mp hj
    have ne : 7 ≠ j := fun h => b.ne (congrArg v h)
    by_cases low : j+2 ≤ 7
    · exact (e.bypass (b:=0) jl (by omega) low (by decide)
        (by omega) (v 0) (fun _ => b.symm) (by simp)).elim
    by_cases high : 7+2 ≤ j
    · exact (e.bypass (b:=0) (by omega) ju high (by decide)
        (by omega) (v 0) (fun _ => b) (by simp)).elim
    rcases show j=6 ∨ j=8 by omega with rfl|rfl <;> simp
  have lo := strict_degree G st (v 7) (mem_sdiff.mp (e.internal 7 (by omega) (by omega))).1
  rw [split_d G sd,split_d G qs] at lo
  have outer : d G ((S \ D) \ Q) (v 7) ≤ 7 := by
    apply (card_le_card (filter_subset ..)).trans
    rw [card_sdiff_of_subset qs,card_sdiff_of_subset sd]; omega
  have two : d G Q (v 7) ≤ 2 := (card_le_card path).trans (by
    have := card_insert_le (v 6) {v 8}
    simp only [card_singleton] at this
    exact this)
  have zero : d G D (v 7) = 0 := by simp [d,core]
  omega



def w (k r : ℕ) := 4*(k-1-target r)
def alpha (k r : ℕ) := w k r + min (w k r) k
def testAt (k l r m t : ℕ) :=
  2*l*m + 8*(k+2*(k*t)) + 4*(w k r-min (w k r) k) <
    alpha k r*m + 8*need k l r
def table (k l r : ℕ) :=
  target r*6 < need k l r ∧
  testAt k l r 8 0 ∧ testAt k l r (4*k-l) 0

instance (k l r : ℕ) : Decidable (table k l r) := by unfold table testAt; infer_instance

set_option maxHeartbeats 5000000 in
theorem verify : ∀ i : Fin 3, ∀ j : Fin 5, ∀ s : Fin 6,
    2*(9+i.val)+1 ≤ 13+2*j.val+(s.val+2) → 13+2*j.val < 2*(9+i.val) →
    table (9+i.val) (13+2*j.val) (s.val+2) := by
  decide +kernel

theorem cert (hk : 9 ≤ k) (up : k ≤ 11) (hl : 13 ≤ l) (odd : l%2=1)
    (hu : l+1 ≤ 2*k) (lo : 2 ≤ r) (hi : r ≤ 7) (ld : 2*k+1 ≤ l+r) :
    table k l r := by
  have h := verify ⟨k-9,by omega⟩ ⟨(l-13)/2,by omega⟩ ⟨r-2,by omega⟩
  simp only [show 9+(k-9)=k by omega,show 13+2*((l-13)/2)=l by omega,
    show r-2+2=r by omega] at h
  exact h ld (by omega)

theorem interpolate {m n : ℕ} (ma : 8 ≤ m) (mn : m ≤ n)
    (a : testAt k l r (8) t) (b : testAt k l r n t) : testAt k l r m t := by
  unfold testAt at *
  by_cases h : 2*l ≤ alpha k r
  · have p := Nat.mul_le_mul_right (m-8) h
    have g := Nat.mul_le_mul_left (2*l) ma
    have j := Nat.mul_le_mul_left (alpha k r) ma
    rw [Nat.mul_sub,Nat.mul_sub] at p
    omega
  · have p := Nat.mul_le_mul_right (n-m) (show alpha k r ≤ 2*l by omega)
    have g := Nat.mul_le_mul_left (2*l) mn
    have j := Nat.mul_le_mul_left (alpha k r) mn
    rw [Nat.mul_sub,Nat.mul_sub] at p
    omega

theorem margin {m a h : ℕ} (hk : 9 ≤ k) (hi : r ≤ 7)
    (ma : 8 ≤ m) (mb : m+l ≤ 4*k)
    (half : 2*h ≤ m+4) (eq : a+h=m) (hcert : table k l r) :
    l*m + 4*k + 4*a + 4*(target r*a) <
      4*(k*a) + k*h + 4*need k l r := by
  obtain ⟨_,start,top⟩ := hcert
  have val := interpolate ma (by omega : m ≤ 4*k-l) start top
  let s := min (w k r) k
  have p := Nat.mul_le_mul_right (2*h) (show s ≤ k by unfold s;omega)
  have g := Nat.mul_le_mul_left (w k r - s) (show m ≤ 2*a+4 by omega)
  rw [Nat.mul_add,Nat.sub_mul,Nat.sub_mul] at g
  have j := Nat.mul_le_mul_right m (show s ≤ w k r by unfold s;omega)
  have q := Nat.mul_le_mul_right (2*a) (show s ≤ w k r by unfold s;omega)
  have z := congrArg (fun u => s*u) eq
  rw [Nat.mul_add] at z
  change 2*l*m+8*(k+2*(k*0))+4*(w k r-s) < (w k r+s)*m+8*need k l r at val
  rw [Nat.add_mul] at val
  rw [Nat.mul_left_comm,Nat.mul_left_comm k] at p
  rw [Nat.mul_left_comm,Nat.mul_left_comm s] at g
  rw [Nat.mul_left_comm,Nat.mul_left_comm (w k r)] at q
  have e : w k r + 4*target r+4 = 4*k := by unfold w target;omega
  have e' := congrArg (fun u => u*a) e
  simp only [Nat.add_mul,Nat.mul_assoc] at e'
  rw [Nat.mul_assoc 2] at val
  omega
/-- High exterior contacts are charged together with the cost of
deleting their incident exterior edges. -/
theorem mixed (hk : 9 ≤ k) (low : 13 ≤ l) (hu : l+1 ≤ 2*k) (hC : #C = l)
    (sub : C ⊆ S) (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    (weak : #(S.filter fun x => d G S x ≤ k) ≤ t) :
    let U := S \ C
    let H := U.filter fun x => (l+2)/3 < d G C x
    let L := U \ H
    4 * OddGeneral.contacts G C U + 4*edges G U + k*#H ≤
      4*edges G L + l*#U + 4*(k*#H + #L + k + k*t) := by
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
      4*d G C x ≤ W x + 4 + 4*(if d G S x ≤ k then k else 0) := by
    obtain ⟨xu,out⟩ := mem_sdiff.mp hx
    have b : ¬(l+2)/3 < d G C x := fun h => out (mem_filter.mpr ⟨xu,h⟩)
    by_cases small : d G S x ≤ k
    · rw [if_pos small];omega
    rw [if_neg small]
    by_cases a : 2 ≤ d G C x
    · rw [split_d G sub] at small
      have big : 4 ≤ d R U x + 1 := by rw [← eq x a]; unfold U; omega
      have p := Nat.mul_le_mul_left (d G C x) big
      unfold W;omega
    omega
  have heavy (x : V) (hx : x ∈ H) :
      4*d G C x + 4*d G U x + k ≤ W x + 4*k + 4*(d G C x-k) := by
    have a := (mem_filter.mp hx).2
    have b : 4 ≤ d G C x := by omega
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
  change 4 * (∑ x ∈ U, d G C x) + 4*edges G U + k*#H ≤
    4*edges G L + l*#U + 4*(k*#H + #L + k + k*t)
  rw [Nat.mul_comm #H k] at q
  omega

theorem exterior (hk : 9 ≤ k) (up : k ≤ 11) (lo : 2 ≤ r) (hi : r ≤ 7)
    (size : 2*k+2 ≤ #S) (cap : #S ≤ 4*k)
    (st : strict G k S)
    (hl : 13 ≤ l) (odd : l%2 = 1) (hu : l+1 ≤ 2*k) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    (dl : 2*k+1 ≤ l+r)
    (h : k * #(S \ C) + need k l r ≤ OddGeneral.contacts G C (S \ C) + edges G (S \ C)) :
    ∃ L ⊆ S \ C, target r * (#L-1) < edges G L := by
  let U := S \ C
  let H := U.filter fun x => (l+2)/3 < d G C x
  let L := U \ H
  have hs : H ⊆ U := filter_subset ..
  have ls : L ⊆ U := sdiff_subset
  have card : #U+l = #S := by rw [← hC]; exact card_sdiff_add_card_eq_card sub
  have parts : #L + #H = #U := card_sdiff_add_card_eq_card hs
  have tc := cert hk up hl odd hu lo hi dl
  by_cases small : #U < 8
  · have pay := tc.1
    have le : OddGeneral.contacts G C U ≤ k * #U := by
      refine sumPair G (by omega) ?_
      intro x hx y hy ne
      exact (pair_cap G (by omega) hC sub cycle avoid x hx y hy ne).trans hu
    have q := Nat.mul_le_mul_left (target r) (show #U-1 ≤ 8-2 by omega)
    refine ⟨U,Subset.rfl,?_⟩
    unfold U at *
    omega
  have a : 2 * #H ≤ #U + 4 := by
    let X := H.filter fun x => k < d G C x
    have small : #X ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨p,a⟩ := mem_filter.mp hx
      obtain ⟨q,b⟩ := mem_filter.mp hy
      by_contra ne
      have := pair_cap G (by omega) hC sub cycle avoid x (hs p) y (hs q) ne
      omega
    have qs : H \ X ⊆ U := sdiff_subset.trans hs
    have half := halfCount G (by omega) odd hu hC sub cycle avoid qs
      (fun x hx => (mem_filter.mp (mem_sdiff.mp hx).1).2)
      (fun x hx => le_of_not_gt fun h => (mem_sdiff.mp hx).2
        (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h⟩))
      (fun x hx => strict_degree G st x (mem_sdiff.mp (qs hx)).1)
    have sz : #(H \ X)+#X=#H := card_sdiff_add_card_eq_card (filter_subset ..)
    change 2 * #(H \ X) ≤ #U at half
    omega
  have weak : #(S.filter fun x => d G S x ≤ k) ≤ 0 := by
    rw [filter_eq_empty_iff.mpr (fun x hx => (strict_degree G st x hx).not_ge)]
    simp
  have d := mixed hk (by omega : 13 ≤ l) hu hC sub cycle avoid weak
  change 4 * OddGeneral.contacts G C U + 4*edges G U + k*#H ≤
    4*edges G L + l*#U + 4*(k*#H + #L + k + k*0) at d
  have num := margin hk hi (show 8 ≤ #U by omega) (by omega : #U+l ≤ 4*k)
    a parts tc
  have eq := congrArg (fun u => k*u) parts
  rw [Nat.mul_add] at eq
  refine ⟨L,ls,?_⟩
  have q := Nat.mul_le_mul_left (target r) (Nat.sub_le #L 1)
  unfold U at *
  omega


theorem pan (hk : 9 ≤ k) (up : k ≤ 11) (size : 2*k+2 ≤ #S)
    (cap : #S ≤ 4*k) (st : strict G k S) (nc : NoCut G S)
    (o : OddBlock.OddIn G S) (avoid : ¬ Occurs G S (2*k+1)) :
    ∃ l, ∃ C ⊆ S, 5 ≤ l ∧ l%2 = 1 ∧ l+1 ≤ 2*k ∧ #C = l ∧ Occurs G C l ∧
      ¬ Occurs G S (l+2) ∧ edges G C + peelCost (min l (2*k-7)) ≤
        pairs (min l (2*k-7)) + peelCost l := by
  obtain ⟨l,hl,hi,odd,c,missing⟩ := seed hk cap st nc o avoid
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
  by_cases little : #D ≤ 2*k-7
  · have cost := price_mono (d:=#D) (n:=min l (2*k-7)) (by omega) (by omega)
    omega
  let r := 2*k+1-#D
  have count : #D+r = 2*k+1 := by unfold r;omega
  have lo : 2 ≤ r := by omega
  have rt : r ≤ 7 := by omega
  have card : #(S \ C)+l = #S := by rw [← hC]; exact card_sdiff_add_card_eq_card sub
  have aa := (demands G (strict_block G st) sub (by omega)).2
  have credit : k * #(S \ C) + need k l r ≤
      OddGeneral.contacts G C (S \ C) + edges G (S \ C) := by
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
  have sd := dc.trans sub
  obtain ⟨L,ls,pay⟩ := exterior hk up lo rt size cap st (by omega) odd hu hC sub cycle
    missing (by omega) credit
  have out : L ⊆ S \ D := by
    intro x hx
    obtain ⟨a,b⟩ := mem_sdiff.mp (ls hx)
    exact mem_sdiff.mpr ⟨a,fun d => b (dc d)⟩
  obtain ⟨p,v,e⟩ := minimize (earOfDensity nc sd (by omega) out (r:=r)
    (by unfold target;omega) (by unfold target;omega) pay)
  have ep := e.eligible
  have lenBound := short e hk rt sd count cap st
  have len : 2*k+1-p+p = 2*k+1 := by omega
  exfalso
  apply avoid
  rw [← len]
  exact close e.toEar sd (by omega) δ (by omega) (by omega)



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



theorem contactCharge (hl : 5 ≤ l) (hu : l+1 ≤ 2*k) (hC : #C = l)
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


def tight (k l : ℕ) :=
  let d := min l (2*k-7)
  pairs d + peelCost l + charge k l (4*k-l) ≤ peelCost d + k*l

instance (k l : ℕ) : Decidable (tight k l) := by unfold tight; infer_instance

theorem tightTable : ∀ i : Fin 3, ∀ j : Fin 9,
    5+2*j.val < 2*(9+i.val) →
    tight (9+i.val) (5+2*j.val) := by
  decide +kernel

theorem tightCheck (hk : 9 ≤ k) (up : k ≤ 11)
    (hl : 5 ≤ l) (odd : l%2=1) (hu : l+1 ≤ 2*k) : tight k l := by
  have h := tightTable ⟨k-9,by omega⟩ ⟨(l-5)/2,by omega⟩
  simp only [show 9+(k-9)=k by omega,show 5+2*((l-5)/2)=l by omega] at h
  exact h (by omega)


/-- Every induced set of order at most 4k satisfies the unrelaxed
edge estimate, including sets with isolated vertices. -/
theorem low (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {k : ℕ}
    (hk : 9 ≤ k) (up : k ≤ 11) (size : #S ≤ 4*k)
    (avoid : ¬Occurs G S (2*k+1)) : edges G S ≤ k*#S := by
  obtain ⟨T,sub,st,best⟩ := optimize G S k
  have le := (card_le_card sub).trans size
  have no : ¬Occurs G T (2*k+1) := by
    rintro ⟨f,fi,fm,fe⟩
    exact avoid ⟨f,fi,fun i => sub (fm i),fe⟩
  have free : ¬OddIn G T := by
    intro h
    have ord := odd_size G h
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < #T by omega)
    have pc : Piece G T T z := ⟨Subset.rfl,hz,fun _ _ _ _ g _ => g⟩
    have floor := size_avoid G (transfer G st pc) (by omega) (by omega) no
    obtain ⟨l,C,ct,hl,o,hu,hC,cycle,missing,dense⟩ :=
      pan hk up floor le st (nocut le st) h no
    have lim := tightCheck hk up hl o hu
    have um : #(T \ C) ≤ 4*k-l := by
      have a := card_sdiff_add_card_eq_card ct
      omega
    have pay := contactCharge hl hu hC ct cycle missing (by omega) um
    have d := (demands G (strict_block G st) ct (by omega)).1
    rw [hC] at d
    unfold tight at lim
    omega
  have p := mantel G free
  have q := Nat.mul_le_mul_right #T le
  rw [Nat.mul_assoc] at q
  omega

#print axioms Erdos556.OddTenBound.short
#print axioms Erdos556.OddTenBound.seed
#print axioms Erdos556.OddTenBound.verify
#print axioms Erdos556.OddTenBound.pan
#print axioms Erdos556.OddTenBound.tightTable
#print axioms Erdos556.OddTenBound.low

end Erdos556.OddTenBound
