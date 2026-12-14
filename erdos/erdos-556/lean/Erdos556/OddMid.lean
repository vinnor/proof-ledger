import Erdos556.OddLower
namespace Erdos556.OddMid
open Finset SimpleGraph Six Levels OddGeneral OddFinite OddEar OddLower
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S D Q C : Finset V} {v : ℕ → V} {p k r l t : ℕ} {x y : V}

def denseTest (k l : ℕ) : Prop :=
  let d := min l (2*k-22)
  let m := 8*k+1-l
  (k+1)*(pairs d + peelCost l) + l*m + k*m + k*(l-(k+1)) <
    (k+1)*(k*l+1+peelCost d) + k*k + 13*k ∧
  pairs d + peelCost l + m + 4 + 6*(l-1) < k*l+1+peelCost d+k

instance (k l : ℕ) : Decidable (denseTest k l) := by unfold denseTest; infer_instance

set_option maxHeartbeats 1000000 in
theorem denseTable : ∀ i : Fin 7, ∀ j : Fin 21,
    17+2*j.val < 2*(23+i.val) → denseTest (23+i.val) (17+2*j.val) := by
  decide +kernel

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



private theorem charge {m z s : ℕ} (hk : 23 ≤ k) (hm : 5*k ≤ m) (hs : z+s ≤ m)
    (case : z+s+13 ≤ m ∨ z+5 ≤ k) :
    s*min k z + k*k + 13*k ≤ k*m := by
  rcases case with many|few
  · have h := singleton (k:=k) (m:=m-13) (show 2*k ≤ m-13 by omega)
      (show z+s ≤ m-13 by omega)
    have l := Nat.mul_le_mul_left k (show 13 ≤ m by omega)
    rw [Nat.mul_sub] at h
    omega
  have h := singleton (k:=k-5) (m:=m) (by omega) hs
  rw [min_eq_right (by omega),Nat.sub_mul,Nat.mul_sub,Nat.sub_mul] at h
  rw [min_eq_right (by omega)]
  have l := Nat.mul_le_mul_right k (show 5 ≤ k by omega)
  have j := Nat.mul_le_mul_right m (show 5 ≤ k by omega)
  omega

theorem chooseCharge (hk : 23 ≤ k) (hl : 17 ≤ l) (odd : l%2=1)
    (hC : #C = l) (sub : C ⊆ S) (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    {m : ℕ} (hm : 5*k ≤ m) (um : #(S \ C) ≤ m) :
    let U := S \ C
    counts G C U 1 * min k (counts G C U 0) + k*k + 13*k ≤ k*m ∨
      OddGeneral.contacts G C U + k ≤ m+4+6*(l-1) := by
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
  by_cases c : counts G C U 0 + counts G C U 1 + 13 ≤ m ∨ counts G C U 0 +5 ≤ k
  · exact Or.inl (charge (s:=counts G C U 1) (z:=counts G C U 0) hk hm (by omega) c)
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
  have high : OddGeneral.contacts G C H ≤ #H +6*(l-1) := by
    by_cases big : 2 ≤ #H
    · have a : OddGeneral.contacts G C H ≤ ((l+1)/2) * #H := by
        apply sumPair G big
        intro x hx y hy ne
        have := pair_cap G (by omega) hC sub cycle avoid x (hs hx) y (hs hy) ne
        omega
      have b := Nat.mul_le_mul_left ((l+1)/2-1) (show #H ≤ 12 by omega)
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

def need (k l r : ℕ) := k*l+1 + peelCost (2*k+1-r) - (pairs (2*k+1-r)+peelCost l)

theorem dense23 (hk : 23 ≤ k) (up : k ≤ 29) (ht : t ≤ 1)
    (cap : #S + k*t ≤ 8*k+1)
    (h : blockStrict G k t S) (hl : 17 ≤ l) (odd : l%2 = 1)
    (hu : l+1 ≤ 2*k) (hC : #C = l)
    (sub : C ⊆ S) (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2)) :
    ∃ D ⊆ C, ∃ r, #D+r = 2*k+1 ∧ 2 ≤ r ∧ r ≤ 22 ∧
      (∀ x ∈ D, #D+2 ≤ 2 * d G D x) ∧
      k * #(S \ C) + need k l r ≤ OddGeneral.contacts G C (S \ C) + edges G (S \ C) + k*t := by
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
  let m := 8*k+1-l
  have w := Nat.mul_le_mul_left k ht
  rw [mul_one] at w
  have um : #U + k*t ≤ m := by unfold m; omega
  have pay := Nat.mul_le_mul_left l um
  rw [Nat.mul_add] at pay
  have att := Nat.mul_le_mul_right (k*t) (show k+1 ≤ k+l by omega)
  rw [Nat.add_mul k l] at att
  have jm := chooseCharge hk hl odd hC sub cycle avoid (m:=m-k*t)
    (by unfold m;omega) (by unfold U at *;omega)
  have lower : 2*k ≤ #D+21 := by
    by_contra! bad
    let u := min l (2*k-22)
    have price := price_mono (d:=#D) (n:=u) (by unfold u;omega) (by unfold u;omega)
    have price' := Nat.mul_le_mul_left (k+1) price
    have t0 := denseTable ⟨k-23,by omega⟩ ⟨(l-17)/2,by omega⟩
    simp only [show 23+(k-23)=k by omega,show 17+2*((l-17)/2)=l by omega] at t0
    obtain ⟨t1,t2⟩ := t0 (by omega)
    change (k+1)*(pairs u + peelCost l) + l*m + k*m + k*(l-(k+1)) <
      (k+1)*(k*l+1+peelCost u) + k*k + 13*k at t1
    change pairs u + peelCost l + m + 4 + 6*(l-1) < k*l+1+peelCost u+k at t2
    have owed := Nat.mul_le_mul_left k (show k*t ≤ m by omega)
    simp only [Nat.mul_add] at price' demand t1
    unfold U at *
    rcases jm with l|r
    · rw [Nat.mul_sub] at l; omega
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
  unfold need
  rw [show 2*k+1-r = #D by omega]
  have le := bound_edges G D
  have cost : pairs #D ≤ k * #D := by
    unfold pairs
    have b := Nat.mul_le_mul_left #D (show #D-1 ≤ 2*k by omega)
    rw [Nat.mul_left_comm,Nat.mul_comm #D k] at b
    omega
  unfold U at *
  omega

def w (k r : ℕ) := 10*(k-1-target r)
def alpha (k r : ℕ) := w k r + min (w k r) k
def testAt (k l r m t : ℕ) :=
  2*l*m + 20*(k+2*(k*t)) + 4*(w k r-min (w k r) k) <
    alpha k r*m + 20*need k l r
def table (k l r : ℕ) :=
  12*target r + k < need k l r ∧
  testAt k l r 13 1 ∧ testAt k l r (8*k+1-l) 0 ∧ testAt k l r (4*k+2-l) 1

instance (k l r : ℕ) : Decidable (table k l r) := by unfold table testAt; infer_instance

set_option maxHeartbeats 5000000 in
theorem verify : ∀ i : Fin 7, ∀ j : Fin 21, ∀ s : Fin 21,
    2*(23+i.val)+1 ≤ 17+2*j.val+(s.val+2) → 17+2*j.val < 2*(23+i.val) →
    table (23+i.val) (17+2*j.val) (s.val+2) := by
  decide +kernel

theorem cert (hk : 23 ≤ k) (up : k ≤ 29) (hl : 17 ≤ l) (odd : l%2=1)
    (hu : l+1 ≤ 2*k) (lo : 2 ≤ r) (hi : r ≤ 22) (ld : 2*k+1 ≤ l+r) :
    table k l r := by
  have h := verify ⟨k-23,by omega⟩ ⟨(l-17)/2,by omega⟩ ⟨r-2,by omega⟩
  simp only [show 23+(k-23)=k by omega,show 17+2*((l-17)/2)=l by omega,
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

theorem margin {m a h : ℕ} (hk : 23 ≤ k) (hi : r ≤ 22)
    (ma : 13 ≤ m) (mb : m+l ≤ 8*k+1) (ht : t ≤ 1) (att : t = 1 → m+l ≤ 4*k+2)
    (half : 2*h ≤ m+4) (eq : a+h=m) (hcert : table k l r) :
    l*m + 10*(k+2*(k*t)) + 10*a + 10*(target r*a) <
      10*(k*a) + k*h + 10*need k l r := by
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
  change 2*l*m+20*(k+2*(k*t))+4*(w k r-s) < (w k r+s)*m+20*need k l r at val
  rw [Nat.add_mul] at val
  rw [Nat.mul_left_comm,Nat.mul_left_comm k] at p
  rw [Nat.mul_left_comm,Nat.mul_left_comm s] at g
  rw [Nat.mul_left_comm,Nat.mul_left_comm (w k r)] at q
  have e : w k r + 10*target r+10 = 10*k := by unfold w target;omega
  have e' := congrArg (fun u => u*a) e
  simp only [Nat.add_mul,Nat.mul_assoc] at e'
  rw [Nat.mul_assoc 2] at val
  omega

omit [DecidableRel G.Adj] in
theorem firstContact (e : Least G S D r p v) 
    {i : ℕ} (lo : r ≤ i) (hi : i < p) {x : V} (hx : x ∈ D) (a : G.Adj (v i) x) :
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
theorem lastContact (e : Least G S D r p v) 
    {i : ℕ} (lo : 2 ≤ i) (hi : i+r ≤ p+1) {x : V} (hx : x ∈ D) (a : G.Adj (v i) x) :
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


def cost (i : ℕ) := 3 + (i-24) + (22-i)

/-- In the first 25-position window, every internal position has only
the two path edges, at most one edge to D, and long chords. -/
theorem interior (e : Least G S D r p v) (hp : 45 ≤ p) (hr : r ≤ 22)
    {i : ℕ} (lo : 11 ≤ i) (hi : i ≤ 35) :
    d G D (v i) + d G ((Icc 1 p).image v) (v i) ≤ cost i := by
  have core : d G D (v i) ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨xd,a⟩ := mem_filter.mp hx
    obtain ⟨yd,b⟩ := mem_filter.mp hy
    by_cases h : r ≤ i
    · exact (firstContact e h (by omega) xd a).trans (firstContact e h (by omega) yd b).symm
    exact (lastContact e (by omega) (by omega) xd a).trans
      (lastContact e (by omega) (by omega) yd b).symm
  let J := ({i-1,i+1} : Finset ℕ) ∪ (Icc 1 (i-24) ∪ Icc (p+i+1-22+1) p)
  have span : N G ((Icc 1 p).image v) (v i) ⊆ J.image v := by
    intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp a
    obtain ⟨jl,ju⟩ := mem_Icc.mp hj
    have ne : i ≠ j := fun h => b.ne (congrArg v h)
    have f : i+2 ≤ j → r ≤ p-j+i+1 → False := by
      intro ij le
      exact e.bypass (b:=0) (by omega) ju ij (by decide) (by omega) (v 0) (fun _ => b) (by simp)
    have g : j+2 ≤ i → r ≤ p-i+j+1 → False := by
      intro ji le
      exact e.bypass (b:=0) jl (by omega) ji (by decide) (by omega) (v 0) (fun _ => b.symm) (by simp)
    apply mem_image_of_mem
    simp only [J,mem_union,mem_insert,mem_singleton,mem_Icc]
    by_contra! bad
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact f (by omega) (by omega)
    exact g (by omega) (by omega)
  have le := (card_le_card span).trans (card_image_le (f:=v))
  have sz : #J ≤ 2+(i-24)+(22-i) := by
    have nb : #({i-1,i+1} : Finset ℕ) ≤ 2 := by
      simp [show i-1 ≠ i+1 by omega]
    have v := (card_union_le ({i-1,i+1} : Finset ℕ) (Icc 1 (i-24) ∪ Icc (p+i+1-22+1) p)).trans
      (Nat.add_le_add nb (card_union_le ..))
    rw [Nat.card_Icc,Nat.card_Icc] at v
    unfold J;omega
  unfold cost d at *
  omega

theorem costSum : ∑ i ∈ Icc 11 35, cost i = 207 := by decide +kernel
theorem short (e : Least G S D r p v) (hk : 23 ≤ k) (hr : r ≤ 22)
    (sd : D ⊆ S) (count : #D+r = 2*k+1)
    (size : #S ≤ 8*k+1) (weak : #(S.filter fun x => d G S x ≤ k) ≤ 1) :
    p ≤ 2*k-2 := by
  by_contra! bad
  have hp : 45 ≤ p := by omega
  let I := Finset.Icc 11 35
  let T := I.image v
  have tiv : Set.InjOn v I := by
    intro i hi j hj eq
    obtain ⟨_,a⟩ := mem_Icc.mp hi
    obtain ⟨_,b⟩ := mem_Icc.mp hj
    exact e.inj _ _ (by omega) (by omega) eq
  have c : #T = 25 := by
    unfold T
    rw [card_image_of_injOn tiv]
    decide
  have sub : T ⊆ S := by
    intro x hx
    obtain ⟨i,h,rfl⟩ := mem_image.mp hx
    obtain ⟨a,b⟩ := mem_Icc.mp h
    exact (mem_sdiff.mp (e.internal i (by omega) (by omega))).1
  let Q := (Icc 1 p).image v
  let X := (S \ D) \ Q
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
  have small : #X ≤ 4*k+23 := by
    have a := card_sdiff_add_card_eq_card sd
    have b := card_sdiff_add_card_eq_card qs
    unfold X;omega
  have near (x : V) (hx : x ∈ X) : d G T x ≤ 3 := by
    obtain ⟨xu,xq⟩ := mem_sdiff.mp hx
    have fresh (t : ℕ) (ht : t ≤ p+1) : x ≠ v t := by
      intro eq
      have out := (mem_sdiff.mp xu).2
      by_cases z : t = 0
      · subst t; exact out (eq.symm ▸ e.start)
      by_cases u : t = p+1
      · subst t; exact out (eq.symm ▸ e.stop)
      exact xq (mem_image.mpr ⟨t,mem_Icc.mpr ⟨by omega,by omega⟩,eq.symm⟩)
    let J := I.filter fun i => G.Adj x (v i)
    have eq : d G T x = #J := by
      unfold d N T
      rw [filter_image, card_image_of_injOn (tiv.mono (filter_subset ..))]
    rw [eq]
    by_cases ne : J.Nonempty
    · obtain ⟨i,hi,m⟩ := exists_min_image J id ne
      obtain ⟨ui,a⟩ := mem_filter.mp hi
      have wi := (mem_Icc.mp ui).1
      have span : J ⊆ {i,i+1,i+2} := by
        intro j hj
        have le : i ≤ j := m j hj
        obtain ⟨uj,b⟩ := mem_filter.mp hj
        have wj := (mem_Icc.mp uj).2
        have n : ¬ i+3 ≤ j := fun g => e.bypass (b:=1) (i:=i) (j:=j) (by omega) (by omega)
          g (by decide) (by omega) x (by simp) (fun _ => ⟨xu,fresh,a.symm,b⟩)
        simp only [mem_insert,mem_singleton]
        omega
      exact (card_le_card span).trans (by simp)
    · simp [not_nonempty_iff_eq_empty.mp ne]
  have outer := sum_le_sum near
  rw [sum_const,smul_eq_mul] at outer
  have eq : (∑ x ∈ T, d G X x) = ∑ x ∈ X, d G T x := by
    simpa only [d,sum_const_nat,Nat.mul_one] using sum_cross_weighted G T X (fun _ => 1)
  have upper : (∑ x ∈ T, d G S x) ≤ 207 + ∑ x ∈ T, d G X x := by
    unfold T
    rw [sum_image tiv,sum_image tiv,← costSum,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    have v1 := interior e hp hr (mem_Icc.mp hi).1 (mem_Icc.mp hi).2
    rw [split_d G sd,split_d G qs,← Nat.add_assoc]
    exact Nat.add_le_add_right v1 _
  let R := T.filter fun x => k < d G S x
  have sizeR : 24 ≤ #R := by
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

theorem weakBound (h : blockStrict G k t S) (ht : t ≤ 1)
    (weak : #(S.filter fun x => d G S x ≤ k) ≤ 1) :
    #(S.filter fun x => d G S x ≤ k) ≤ t := by
  rcases show t = 0 ∨ t = 1 by omega with rfl|rfl
  · have st : strict G k S := by
      intro R rs
      simpa using h R rs.1 (by have := card_lt_card rs;omega)
    apply Nat.le_zero.mpr
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨m,d⟩ := mem_filter.mp hx
    exact (strict_degree G st _ m).not_ge d
  exact weak

/-- High exterior contacts are charged together with the cost of
deleting their incident exterior edges. -/
theorem mixed (hk : 23 ≤ k) (low : 25 ≤ l) (hu : l+1 ≤ 2*k) (hC : #C = l)
    (sub : C ⊆ S) (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    (weak : #(S.filter fun x => d G S x ≤ k) ≤ t) :
    let U := S \ C
    let H := U.filter fun x => (l+2)/3 < d G C x
    let L := U \ H
    10 * OddGeneral.contacts G C U + 10*edges G U + k*#H ≤
      10*edges G L + l*#U + 10*(k*#H + #L + k + k*t) := by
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
      10*d G C x ≤ W x + 10 + 10*(if d G S x ≤ k then k else 0) := by
    obtain ⟨xu,out⟩ := mem_sdiff.mp hx
    have b : ¬(l+2)/3 < d G C x := fun h => out (mem_filter.mpr ⟨xu,h⟩)
    by_cases small : d G S x ≤ k
    · rw [if_pos small];omega
    rw [if_neg small]
    by_cases a : 2 ≤ d G C x
    · rw [split_d G sub] at small
      have big : 10 ≤ d R U x + 1 := by rw [← eq x a]; unfold U; omega
      have p := Nat.mul_le_mul_left (d G C x) big
      unfold W;omega
    omega
  have heavy (x : V) (hx : x ∈ H) :
      10*d G C x + 10*d G U x + k ≤ W x + 10*k + 10*(d G C x-k) := by
    have a := (mem_filter.mp hx).2
    have b : 10 ≤ d G C x := by omega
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
  change 10 * (∑ x ∈ U, d G C x) + 10*edges G U + k*#H ≤
    10*edges G L + l*#U + 10*(k*#H + #L + k + k*t)
  rw [Nat.mul_comm #H k] at q
  omega

theorem exterior23 (hk : 23 ≤ k) (up : k ≤ 29) (lo : 2 ≤ r) (hi : r ≤ 22)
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
  change 10 * OddGeneral.contacts G C U + 10*edges G U + k*#H ≤
    10*edges G L + l*#U + 10*(k*#H + #L + k + k*t) at d
  have num := margin hk hi (show 13 ≤ #U by omega) (by omega : #U+l ≤ 8*k+1)
    ht (by intro e;have := att e;omega) a parts tc
  have eq := congrArg (fun u => k*u) parts
  rw [Nat.mul_add] at eq
  refine ⟨L,ls,?_⟩
  have q := Nat.mul_le_mul_left (target r) (Nat.sub_le #L 1)
  unfold U at *
  omega

theorem force23 (hk : 23 ≤ k) (up : k ≤ 29) {t : ℕ} (ht : t ≤ 1)
    (size : 2*k+2 ≤ #S) (cap : #S + k*t ≤ 8*k+1)
    (attached : t=1 → #S ≤ 4*k+2)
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
  obtain ⟨D,dc,r,count,lo,hi,δ,credit⟩ := dense23 hk up ht cap h hl odd hu hC sub cycle missing
  have sd := dc.trans sub
  have dr := (card_le_card dc).trans hC.le
  obtain ⟨L,ls,pay⟩ := exterior23 hk up lo hi size (by omega) ht attached h weak hl odd hu hC sub cycle
    missing (by omega) credit
  have out : L ⊆ S \ D := by
    intro x hx
    obtain ⟨a,b⟩ := mem_sdiff.mp (ls hx)
    exact mem_sdiff.mpr ⟨a,fun d => b (dc d)⟩
  obtain ⟨p,v,e⟩ := minimize (earOfDensity nc sd (by omega) out (r:=r)
    (by unfold target;omega) (by unfold target;omega) pay)
  have ep := e.eligible
  have short := short e hk hi sd count (by omega) weak
  have len : 2*k+1-p+p = 2*k+1 := by omega
  apply avoid
  rw [← len]
  exact close e.toEar sd (by omega) δ (by omega) (by omega)

/-- No strict optimum, or indeed any strict induced subset of the
allowed order, contains an odd cycle in a target-avoiding graph. -/
theorem strictNoOdd23 {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {H : Finset V} {k : ℕ} (hk : 23 ≤ k) (upper : k ≤ 29) (size : #H ≤ 8*k+1)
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
  obtain ⟨f,fi,fm,fe⟩ := force23 hk upper ht large cap attached h w nc seed
  exact avoid ⟨f,fi,fun i => sub (fm i),fe⟩

/-- Exact three-colour odd bound through the intermediate range. -/
theorem ramsey_odd23 (n : ℕ) (hn : 47 ≤ n) (odd : n%2 = 1) :
    RamseyCycle n (4*n-3) := by
  by_cases high : 61 ≤ n
  · exact OddLower.ramsey_odd30 n high odd
  intro c
  let k := n/2
  have hk : 23 ≤ k := by unfold k;omega
  have up : k ≤ 29 := by unfold k;omega
  have eq : 4*n-3 = 8*k+1 := by unfold k;omega
  by_contra no
  have avoid : ¬ HasMonoCycle c (2*k+1) := by
    rw [show 2*k+1 = n by unfold k;omega]
    exact no
  have noOdd (j : Color) (H : Finset (Vertex (4*n-3)))
      (st : strict (c.colourGraph j) k H) : ¬ OddBlock.OddIn (c.colourGraph j) H := by
    have lim : #H ≤ 4*n-3 := (card_le_univ _).trans (by simp)
    apply strictNoOdd23 _ hk up (by omega) st
    rintro ⟨f,fi,_,fe⟩
    exact avoid ⟨f,j,fun _ _ e => fi e,fun i => (fe i).2⟩
  obtain ⟨T⟩ := OddAggregate.packOfNoOdd c (by omega) eq avoid noOdd
  exact T.impossible16 (by omega) eq avoid

#print axioms Erdos556.OddMid.dense23
#print axioms Erdos556.OddMid.exterior23
#print axioms Erdos556.OddMid.strictNoOdd23
#print axioms Erdos556.OddMid.ramsey_odd23
end Erdos556.OddMid
