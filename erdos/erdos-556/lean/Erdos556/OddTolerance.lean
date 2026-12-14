import Erdos556.OddRounding

/-! Finite odd rounding. A common budget pays both face vertices and
edge vertices adjacent to a large class. This removes the large-order
restriction on the ordinary three-core rounding at k = 16. -/
namespace Erdos556.OddAggregate
open Finset SimpleGraph Six Levels OddGeneral
variable {m k : ℕ} {c : Coloring m}

/-- Tolerant outsider floor with the repaired two-clique insertion. -/
theorem floorWithLoss {σ : ℕ} (hk : 4 ≤ k) (eq : m = 8*k+1) (avoid : ¬ HasMonoCycle c (2*k+1))
    (j : Color) (B : Finset (Vertex m)) (s : Vertex m → Bool)
    (col : ∀ x ∈ B, ∀ y ∈ B, (c.colourGraph j).Adj x y → s x ≠ s y)
    (cap : ∀ x ∉ B, d (c.colourGraph j) B x ≤ k+σ) :
    (3*k-σ)/2 ≤ #(univ \ B) := by
  let X := univ \ B
  let L := B.filter fun x => s x = false
  let R := B \ L
  have ls : L ⊆ B := filter_subset ..
  have rs : R ⊆ B := sdiff_subset
  have free (A : Finset (Vertex m)) (ab : A ⊆ B)
      (v : Bool) (mono : ∀ x ∈ A, s x = v) : Repair.Free c j A.toList := by
    intro x hx y hy ne e
    have a := mem_toList.mp hx
    have b := mem_toList.mp hy
    exact col x (ab a) y (ab b) ⟨ne,e⟩ ((mono _ a).trans (mono _ b).symm)
  have nd (A : Finset (Vertex m)) (ab : A ⊆ B) : (X.toList ++ A.toList).Nodup := by
    refine List.nodup_append.mpr ⟨X.nodup_toList,A.nodup_toList,?_⟩
    intro x hx y hy h
    subst y
    exact (mem_sdiff.mp (mem_toList.mp hx)).2 (ab (mem_toList.mp hy))
  have degree (A : Finset (Vertex m)) (ab : A ⊆ B) (x : Vertex m) (out : x ∉ B) :
      Repair.contacts c x j A.toList = d (c.colourGraph j) A x := by
    unfold Repair.contacts d N
    rw [List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup (A.nodup_toList.filter _),List.toFinset_filter,toList_toFinset]
    congr 1
    ext y
    rw [mem_filter,mem_filter,decide_eq_true_eq]
    exact ⟨fun p => ⟨p.1,fun e => out (e.symm ▸ ab p.1),p.2⟩,fun p => ⟨p.1,p.2.2⟩⟩
  have fl := free L ls false (fun x hx => (mem_filter.mp hx).2)
  have fr := free R rs true (by
    intro x hx
    obtain ⟨a,b⟩ := mem_sdiff.mp hx
    simpa [L,a] using b)
  have order : L.toList.length + R.toList.length + X.toList.length = 8*k+1 := by
    have b : #R+#L = #B := card_sdiff_add_card_eq_card ls
    have xs : #X+#B = m := (card_sdiff_add_card_eq_card (subset_univ B)).trans (by simp)
    simp only [length_toList]; omega
  have floor := Repair.correctedAssignment (σ:=σ) hk avoid (Repair.sideLawExact hk avoid)
    order (nd L ls) (nd R rs) fl fr (by
      intro x hx
      have out := (mem_sdiff.mp (mem_toList.mp hx)).2
      rw [degree L ls x out,degree R rs x out,← split_d _ ls x]
      exact cap x out)
  simpa only [length_toList] using floor

private theorem ordinaryOptimum {V : Type} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    ∃ B, strict G k B ∧ ∀ X ⊆ univ \ B, edges G X + ∑ x ∈ X, d G B x ≤ k * #X := by
  let f := fun B : Finset V => (edges G B : ℤ) - ↑(k * #B)
  obtain ⟨S,_,max⟩ := exists_max_image univ f univ_nonempty
  obtain ⟨B,_,st,h⟩ := optimize G S k
  refine ⟨B,st,?_⟩
  intro X xs
  have d : Disjoint X B := disjoint_left.mpr (fun _ hx => (mem_sdiff.mp (xs hx)).2)
  have m := max (X ∪ B) (mem_univ _)
  have e := split_edges G (show X ⊆ X ∪ B from subset_union_left)
  have rem : (X ∪ B) \ X = B := by
    ext v
    have n : v ∈ B → v ∉ X := fun b x => disjoint_left.mp d x b
    simp; tauto
  rw [rem] at e
  unfold f at m
  rw [card_union_of_disjoint d,Nat.mul_add] at m
  omega

theorem packOfNoOdd (c : Coloring m) {k : ℕ} (hk : 16 ≤ k) (eq : m = 8*k+1) (avoid : ¬ HasMonoCycle c (2*k+1))
    (no : ∀ g : Color, ∀ H : Finset (Vertex m), strict (c.colourGraph g) k H →
      ¬ OddBlock.OddIn (c.colourGraph g) H) :
    Nonempty (Pack c k) := by
  choose B st cap using fun j => ordinaryOptimum (c.colourGraph j) k
  choose side col using fun j => OddBip.bipOfNoOdd _ (no j (B j) (st j))
  let b := fun x j => if x ∈ B j then some (side j x) else none
  let w := fun x => (b x 0,b x 1,b x 2)
  have entry (x : Vertex m) (j : Color) : bit (w x) j = b x j := by
    fin_cases j <;> rfl
  refine ⟨⟨B,w,?_,?_,?_,cap⟩⟩
  · intro i x; simp [star,entry,b]
  · intro i x hx y hy e
    simpa [entry,b,hx,hy] using col i x hx y hy e
  · intro i
    apply floorWithLoss (σ:=0) (by omega) eq avoid i (B i) (side i) (col i)
    intro x hx
    have a := cap i {x} (singleton_subset_iff.mpr (by simp [hx]))
    rw [sum_singleton,card_singleton,mul_one] at a
    omega

namespace Pack
variable (T : Pack c k)

theorem fiberLimit (hk : 16 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1)) (a : Slot) :
    #(T.fiber a) ≤ 2*k := by
  by_contra! big
  have cl : Repair.Clique c a.1 (T.fiber a).toList := by
    intro x hx y hy ne
    let j := c.color x y
    have wx := T.memFiber.mp (mem_toList.mp hx)
    have wy := T.memFiber.mp (mem_toList.mp hy)
    by_contra bad
    have s : ¬ star (label a) j := fun h => bad (((slots a).2.1 j).mp h)
    have xb : x ∈ T.B j := by
      by_contra n; exact s (wx ▸ (T.outside j x).mpr n)
    have yb : y ∈ T.B j := by
      by_contra n; exact s (wy ▸ (T.outside j y).mpr n)
    exact T.separate j x xb y yb ⟨ne,rfl⟩ (by rw [wx,wy])
  exact avoid (Repair.cliqueCycle cl (nodup_toList _) (by omega) (by rw [length_toList]; omega))

/-- At most seven other cube edges are disjoint from one edge, and
at most four disjoint from both of two disjoint edges. -/
private theorem vacantOne : ∀ a : Slot,
    #(univ.filter fun e => e ≠ a ∧ blocks e a = false) ≤ 7 := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem vacantTwo : ∀ a b : Slot, overlaps (label a) (label b) = false →
    #(univ.filter fun e => e ≠ a ∧ e ≠ b ∧ blocks e a = false ∧ blocks e b = false) ≤ 4 := by
  decide +kernel

private def threshold (k : ℕ) := if k = 16 then 10 else max 11 (k/2+2)

private theorem thresholdCost (hk : 16 ≤ k) : 24*k+3 < 4*(threshold k * threshold k) := by
  unfold threshold
  split
  · omega
  by_cases large : 21 ≤ k
  · have a : k+3 ≤ 2*max 11 (k/2+2) := by omega
    have p := Nat.mul_le_mul a a
    have b := Nat.mul_le_mul_right k large
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm _ 2] at p
    omega
  have p := Nat.mul_le_mul (le_max_left 11 (k/2+2)) (le_max_left 11 (k/2+2))
  omega

private def large := univ.filter fun e => threshold k ≤ #(T.fiber e)
private def costly := univ.filter fun x => nstar (T.w x) = 1 ∧ 2*threshold k ≤ T.row x
private def excess := T.other ∪ T.costly

private theorem excessCharge :
    #(T.group 2)*((3*k)/2-#(T.group 3)) + #T.costly * (2*threshold k) ≤ T.totalLoss := by
  have row (x : Vertex m) (h : x ∈ T.group 2) :
      (3*k)/2-#(T.group 3) ≤ ∑ y, loss (T.w x) (T.w y) := by
    obtain ⟨i,forced⟩ := transverse _ (mem_filter.mp h).2
    let A := (univ \ T.B i) \ T.group 3
    have cover : univ \ T.B i ⊆ A ∪ T.group 3 := by
      intro y hy; by_cases d : y ∈ T.group 3
      · exact mem_union_right _ d
      exact mem_union_left _ (mem_sdiff.mpr ⟨hy,d⟩)
    have count := (T.floor i).trans ((card_le_card cover).trans (card_union_le ..))
    calc
      _ ≤ ∑ _ ∈ A, 1 := by rw [sum_const,smul_eq_mul,mul_one];omega
      _ ≤ ∑ y ∈ A, loss (T.w x) (T.w y) := by
        refine sum_le_sum fun y hy => ?_
        obtain ⟨a,b⟩ := mem_sdiff.mp hy
        exact forced _ ((T.outside i y).mpr (mem_sdiff.mp a).2)
          (fun e => b (mem_filter.mpr ⟨mem_univ _,e⟩))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have tot := sum_le_sum row
  rw [sum_const,smul_eq_mul] at tot
  have extra := sum_le_sum (s:=T.costly) (f:=fun _ => 2*threshold k) (g:=T.row)
    fun _ hx => (mem_filter.mp hx).2.2
  rw [sum_const,smul_eq_mul] at extra
  have dis : Disjoint (T.group 2) T.costly := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have a := (mem_filter.mp hx).2
    have b := (mem_filter.mp hy).2.1
    omega
  apply le_trans (Nat.add_le_add tot extra)
  change (∑ x ∈ T.group 2, T.row x) + (∑ x ∈ T.costly, T.row x) ≤ T.totalLoss
  rw [← sum_union dis]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

private theorem budget {r q z b : ℕ} (hk : 16 ≤ k)
    (pay : q*((3*k)/2-z)+b*(2*threshold k)+r*(8*k-4)+q*2+z*(2*k+3) ≤ 24*k+3) :
    r+q+z ≤ 16 ∧ r+q+z+b ≤ 23 := by
  have limit : z ≤ 11 := by
    by_contra! bad
    have := Nat.mul_le_mul_right (2*k+3) (show 12 ≤ z by omega)
    omega
  have point := Nat.mul_le_mul_left r (show (3*k)/2-z+2 ≤ 8*k-4 by omega)
  have qcost : (q+r)*((3*k)/2-z+2) + b*(2*threshold k)+z*(2*k+3) ≤ 24*k+3 := by
    rw [Nat.add_mul,Nat.mul_add q];omega
  have other : r+q+z ≤ 16 := by
    by_contra! bad
    have p := Nat.mul_le_mul_right ((3*k)/2-z+2) (show 17-z ≤ q+r by omega)
    rcases show z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6 ∨ z = 7 ∨ z = 8 ∨ z = 9 ∨ z = 10 ∨ z = 11 by omega with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (simp only [Nat.reduceSub] at p; omega)
  refine ⟨other,?_⟩
  have x := Nat.mul_le_mul_left (q+r) (show k+1 ≤ (3*k)/2-z+2+z by omega)
  have y := Nat.mul_le_mul_right z (show q+r ≤ 16 by omega)
  have t := Nat.mul_le_mul_left b (show k+1 ≤ 2*threshold k by unfold threshold;split <;> omega)
  have u := Nat.mul_le_mul_left z (show k+1+16 ≤ 2*k+3 by omega)
  by_contra! bad
  have a := Nat.mul_le_mul_right (k+1) (show 24 ≤ q+r+z+b by omega)
  rw [Nat.mul_add (q+r) _ z] at x
  rw [Nat.mul_add z, Nat.mul_comm z 16] at u
  rw [Nat.add_mul,Nat.add_mul (q+r)] at a
  omega

private theorem bounds16 (hk : 16 ≤ k) (eq : m = 8*k+1) :
    #T.other ≤ 16 ∧ #T.excess ≤ 23 ∧ T.totalLoss ≤ 24*k+3 := by
  have val := T.allowance (by omega) eq
  have charge := T.excessCharge
  obtain ⟨a,b⟩ := budget (r:=#(T.group 0)) (q:=#(T.group 2)) (z:=#(T.group 3))
    (b:=#T.costly) hk (by omega)
  have p : #T.other ≤ #(T.group 0)+#(T.group 2)+#(T.group 3) :=
    (card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _)
  exact ⟨p.trans a,(card_union_le ..).trans ((Nat.add_le_add_right p _).trans b),by omega⟩

private theorem largeDisjoint (hk : 16 ≤ k) (eq : m = 8*k+1)
    {a b : Slot} (ha : a ∈ T.large) (hb : b ∈ T.large) (ne : a ≠ b) :
    overlaps (label a) (label b) = false := by
  by_contra! h
  have meet : blocks a b = true := by simp [blocks,h,ne]
  obtain ⟨u,v⟩ := twoLoss a b meet
  have x := sum_le_sum (s:=T.fiber a) fun _ hx => T.rowCost hx u
  have y := sum_le_sum (s:=T.fiber b) fun _ hy => T.rowCost hy v
  rw [sum_const,smul_eq_mul] at x y
  have z := Nat.add_le_add x y
  rw [← sum_union (T.distinctFibers ne)] at z
  have total : (∑ s ∈ T.fiber a ∪ T.fiber b, T.row s) ≤ T.totalLoss :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have val := z.trans (total.trans (T.bounds16 hk eq).2.2)
  have product := Nat.mul_le_mul (mem_filter.mp ha).2 (mem_filter.mp hb).2
  rw [← Nat.mul_assoc,← Nat.mul_assoc #(T.fiber b),Nat.mul_comm #(T.fiber b) #(T.fiber a)] at val
  have := thresholdCost hk
  omega

private theorem freeSlot {x : Vertex m} (out : x ∉ T.excess) :
    ∃ e : Slot, x ∈ T.fiber e ∧ ∀ a ∈ T.large, blocks e a = false := by
  obtain ⟨e,hx⟩ := T.fromSlot x (fun h => out (mem_union_left _ h))
  refine ⟨e,hx,?_⟩
  intro a ha
  by_contra! h
  have row := T.rowCost hx (twoLoss e a (by simpa using h)).1
  have lim : threshold k ≤ #(T.fiber a) := (mem_filter.mp ha).2
  apply out
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,by rw [T.memFiber.mp hx]; exact (slots e).1,
    by omega⟩)

private theorem lightUnion (L : Finset Slot) (out : ∀ a ∈ L, a ∉ T.large) :
    #(L.biUnion T.fiber) ≤ #L * (threshold k - 1) := by
  apply card_biUnion_le.trans
  apply le_trans _ (le_of_eq (show (∑ _ ∈ L, (threshold k-1)) = #L*(threshold k-1) by
    rw [sum_const,smul_eq_mul]))
  refine sum_le_sum fun a ha => ?_
  have low := out a ha
  simp [large] at low
  omega

private theorem enough (hk : 16 ≤ k) (eq : m = 8*k+1)
    (avoid : ¬HasMonoCycle c (2*k+1)) : 2 < #T.large := by
  obtain ⟨small,few,_⟩ := T.bounds16 hk eq
  have one : T.large.Nonempty := by
    by_contra bad
    have light := T.lightUnion univ (fun a _ h => bad ⟨a,h⟩)
    have cover : univ ⊆ T.other ∪ univ.biUnion T.fiber := by
      intro x _
      by_cases p : x ∈ T.other
      · exact mem_union_left _ p
      obtain ⟨e,he⟩ := T.fromSlot x p
      exact mem_union_right _ (mem_biUnion.mpr ⟨e,mem_univ _,he⟩)
    have pay := ((card_le_card cover).trans (card_union_le ..)).trans (Nat.add_le_add small light)
    rw [card_univ,Fintype.card_fin,show #(univ : Finset Slot) = 12 by decide] at pay
    unfold threshold at pay
    split at pay <;> omega
  obtain ⟨a,ha⟩ := one
  have second : ∃ b ∈ T.large, b ≠ a := by
    by_contra! only
    let L := univ.filter fun e => e ≠ a ∧ blocks e a = false
    have light := (T.lightUnion L (fun e he h => (mem_filter.mp he).2.1 (only e h))).trans
      (Nat.mul_le_mul_right _ (vacantOne a))
    have cover : univ ⊆ T.excess ∪ (T.fiber a ∪ L.biUnion T.fiber) := by
      intro x _
      by_cases p : x ∈ T.excess
      · exact mem_union_left _ p
      obtain ⟨e,he,out⟩ := T.freeSlot p
      apply mem_union_right
      by_cases d : e = a
      · exact mem_union_left _ (d ▸ he)
      exact mem_union_right _ (mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,d,out a ha⟩,he⟩)
    have pay := ((card_le_card cover).trans (card_union_le ..)).trans
      (Nat.add_le_add few ((card_union_le ..).trans (Nat.add_le_add (T.fiberLimit hk avoid a) light)))
    rw [card_univ,Fintype.card_fin] at pay
    unfold threshold at pay
    split at pay <;> omega
  obtain ⟨b,hb,ne⟩ := second
  have dis := T.largeDisjoint hk eq ha hb ne.symm
  by_contra! bad
  have only (e : Slot) (he : e ∈ T.large) (x : e ≠ a) (y : e ≠ b) : False :=
    (two_lt_card_iff.mpr ⟨a,b,e,ha,hb,he,ne.symm,x.symm,y.symm⟩).not_ge bad
  let L := univ.filter fun e => e ≠ a ∧ e ≠ b ∧ blocks e a = false ∧ blocks e b = false
  have light := (T.lightUnion L (fun e he h =>
    only e h (mem_filter.mp he).2.1 (mem_filter.mp he).2.2.1)).trans
      (Nat.mul_le_mul_right _ (vacantTwo a b dis))
  have cover : univ ⊆ T.excess ∪ ((T.fiber a ∪ T.fiber b) ∪ L.biUnion T.fiber) := by
    intro x _
    by_cases p : x ∈ T.excess
    · exact mem_union_left _ p
    obtain ⟨e,he,out⟩ := T.freeSlot p
    apply mem_union_right
    by_cases d : e = a
    · exact mem_union_left _ (mem_union_left _ (d ▸ he))
    by_cases u : e = b
    · exact mem_union_left _ (mem_union_right _ (u ▸ he))
    exact mem_union_right _ (mem_biUnion.mpr ⟨e,mem_filter.mpr
      ⟨mem_univ _,d,u,out a ha,out b hb⟩,he⟩)
  have f := T.fiberLimit hk avoid
  have pay := ((card_le_card cover).trans (card_union_le ..)).trans
    (Nat.add_le_add few ((card_union_le ..).trans (Nat.add_le_add
      ((card_union_le ..).trans (Nat.add_le_add (f a) (f b))) light)))
  rw [card_univ,Fintype.card_fin] at pay
  unfold threshold at pay
  split at pay <;> omega

include T in
theorem impossible16 (hk : 16 ≤ k) (eq : m = 8*k+1) (avoid : ¬ HasMonoCycle c (2*k+1)) :
    False := by
  obtain ⟨a,b,d,ha,hb,hd,ab,ad,bd⟩ := two_lt_card_iff.mp (T.enough hk eq avoid)
  let F := T.excess
  have small : #F ≤ 23 := (T.bounds16 hk eq).2.1
  have safe (x : Vertex m) (out : x ∉ F) :
      ∃ e : Slot, x ∈ T.fiber e ∧ barred a b d e = false := by
    obtain ⟨e,hx,n⟩ := T.freeSlot out
    exact ⟨e,hx,by simp [barred,n a ha,n b hb,n d hd]⟩
  rcases slotTest a b d (T.largeDisjoint hk eq ha hb ab)
    (T.largeDisjoint hk eq ha hd ad) (T.largeDisjoint hk eq hb hd bd) with ⟨i,no⟩|only
  · have sub : univ \ T.B i ⊆ F := by
      intro x hx
      by_contra out
      obtain ⟨e,mx,safe'⟩ := safe x out
      have z := (T.outside i x).mpr (mem_sdiff.mp hx).2
      rw [T.memFiber.mp mx] at z
      exact Bool.false_ne_true (safe'.symm.trans (no _ (((slots e).2.1 _).mp z).symm))
    have := (T.floor i).trans ((card_le_card sub).trans small)
    omega
  · have sub : univ ⊆ F ∪ (T.fiber a ∪ T.fiber b ∪ T.fiber d) := by
      intro x _
      by_cases f : x ∈ F
      · exact mem_union_left _ f
      obtain ⟨e,hx,n⟩ := safe x f
      apply mem_union_right
      rcases only e with rfl|rfl|rfl|t
      · exact mem_union_left _ (mem_union_left _ hx)
      · exact mem_union_left _ (mem_union_right _ hx)
      · exact mem_union_right _ hx
      · exact False.elim (Bool.false_ne_true (n.symm.trans t))
    have z := T.fiberLimit hk avoid
    have t := (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add small
      ((card_union_le ..).trans (Nat.add_le_add
        ((card_union_le ..).trans (Nat.add_le_add (z a) (z b))) (z d)))))
    rw [card_univ,Fintype.card_fin] at t
    omega
end Pack

#print axioms Erdos556.OddAggregate.floorWithLoss
#print axioms Erdos556.OddAggregate.packOfNoOdd
#print axioms Erdos556.OddAggregate.Pack.impossible16
end Erdos556.OddAggregate
