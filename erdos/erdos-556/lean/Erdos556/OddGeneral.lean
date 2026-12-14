import Erdos556.EvenDeletion
import Erdos556.OddTwoColourRamsey
import Erdos556.OddCoreBridge
import Erdos556.CycleGap

/-! Odd-order reduction. Strict optima are taken on vertex sets. No
density or connectivity theorem from the literature is assumed. -/
namespace Erdos556.OddGeneral
open Finset SimpleGraph Six Levels EvenCore
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {S C : Finset V} {l k : ℕ}

def strict (k : ℕ) (S : Finset V) : Prop :=
  ∀ R ⊂ S, edges G R + k * #S < edges G S + k * #R

omit [DecidableEq V] in
theorem optimize (S : Finset V) (k : ℕ) :
    ∃ T ⊆ S, strict G k T ∧ edges G S + k * #T ≤ edges G T + k * #S := by
  let f := fun B : Finset V => (edges G B : ℤ) - ↑(k * #B)
  obtain ⟨U,hu,hm⟩ := exists_max_image S.powerset f ⟨S,mem_powerset.mpr Subset.rfl⟩
  obtain ⟨T,ht,htm⟩ := exists_min_image (S.powerset.filter fun B => f B = f U)
    card ⟨U,mem_filter.mpr ⟨hu,rfl⟩⟩
  obtain ⟨ts,e⟩ := mem_filter.mp ht
  have sub := mem_powerset.mp ts
  refine ⟨T,sub,?_,?_⟩
  · intro R r
    have rs := mem_powerset.mpr (r.1.trans sub)
    have lt : f R < f T := by
      rw [e]
      exact lt_of_le_of_ne (hm R rs) (fun eq =>
        (card_lt_card r).not_ge (htm R (mem_filter.mpr ⟨rs,eq⟩)))
    unfold f at lt
    omega
  · have h := hm S (mem_powerset.mpr Subset.rfl)
    unfold f at h e
    omega

theorem strict_degree (h : strict G k S) (x : V) (hx : x ∈ S) : k < d G S x := by
  have hv : S \ {x} = S.erase x := sdiff_singleton_eq_erase x S
  have e := split_edges G (singleton_subset_iff.mpr hx)
  have one : edges G {x} = 0 := by
    have := bound_edges G {x}
    simpa [pairs] using this
  have de : d G (S.erase x) x ≤ d G S x := card_le_card (filter_subset_filter _ (erase_subset ..))
  rw [hv,one,sum_singleton] at e
  have p := h _ (erase_ssubset hx)
  rw [← card_erase_add_one hx, Nat.mul_add, Nat.mul_one] at p
  omega

/-- A parity-free form of the retained contact inequality. -/
theorem chargeAll (hl : 2 ≤ l) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2)) :
    (∑ x ∈ S \ C, d G C x * (d (retained G (d G C)) (S \ C) x + 1)) ≤ l * #(S \ C) := by
  let U := S \ C
  let H := retained G (d G C)
  have h := PPDC.weighted_bound (H.induce (U : Set V)) (fun x => d G C x.val) l
    (retained_path G hl hC sub cycle avoid)
  change (∑ x : ↥U, d G C x.val * ((H.induce (U : Set V)).degree x + 1)) ≤
    l * Fintype.card ↥U at h
  simp only [degree_in, Fintype.card_coe] at h
  rw [sum_coe_sort U (fun x => d G C x * (d H U x + 1))] at h
  exact h

/-- One deletion from an arbitrary set, with the actual number of edges
on the cycle retained in the output. -/
theorem peel_cycle (hl : 2 ≤ l) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    (hk : l ≤ 2*k+1) (small : #S ≤ 8*k+1) :
    ∃ R ⊆ S, #R + l ≤ #S ∧
      edges G S + k * (#R + l) ≤ edges G R + k * #S + edges G C + 9*l + #(S \ C) := by
  let U := S \ C
  let a := d G C
  let b := d G U
  let r := d (retained G a) U
  let T := 6*k
  let X := U.filter (fun x => EvenCore.remove T (a x) (b x))
  let E := U.filter (fun x => T+6 < 6*a x)
  let P := U.filter (fun x => 1 ≤ a x)
  have single : #E ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,h1⟩ := mem_filter.mp hx
    obtain ⟨hy,h2⟩ := mem_filter.mp hy
    by_contra xy
    have cap := pair_cap G hl hC sub cycle avoid x hx y hy xy
    unfold a T at *; omega
  have cost := Nat.mul_le_mul_left ((T+6)*6*l) single
  have rh (x : V) (h : 2 ≤ a x) : b x = r x := by
    unfold r b d
    congr 1
    ext y
    simp only [N,mem_filter]
    change _ ↔ (y ∈ U ∧ G.Adj x y ∧ 2 ≤ a x + a y)
    exact ⟨fun t => ⟨t.1,t.2,by omega⟩, fun t => ⟨t.1,t.2.1⟩⟩
  have ha (x : V) : a x ≤ l := (card_le_card (filter_subset ..)).trans hC.le
  have sum := sum_le_sum (s:=U) fun x _ => vertex T l (a x) (b x) (r x) (ha x) (rh x)
  simp only [← mul_sum, sum_add_distrib, ← sum_filter, sum_const,smul_eq_mul] at sum
  change (T+6)*6*((∑ x ∈ U, a x) + (∑ x ∈ X, b x)) ≤
      (T+6)*(#X*T) + (T+6)*(#P*6) + (T+6)*6*(#E*l) + 36*(∑ x ∈ U, a x*(r x+1)) at sum
  have ch : (∑ x ∈ U, a x * (r x + 1)) ≤ l * #U := chargeAll G hl hC sub cycle avoid
  have su : #U + l = #S := by rw [← hC]; exact card_sdiff_add_card_eq_card sub
  have lim := Nat.mul_le_mul_left l (show #U ≤ 8*(k+1) by omega)
  have paid : (∑ x ∈ U, a x) + (∑ x ∈ X, b x) ≤ k * #X + #P + 9*l := by
    apply Nat.le_of_mul_le_mul_left (c:=(T+6)*6) _ (by omega)
    unfold T at *
    grind
  have xs : X ⊆ U := filter_subset ..
  have e : edges G S = edges G U + edges G C + ∑ x ∈ U, a x := by
    have eq : (∑ x ∈ C, d G U x) = ∑ x ∈ U, d G C x := by
      simpa only [d,sum_const_nat,Nat.mul_one] using sum_cross_weighted G C U (fun _ => 1)
    rw [split_edges G sub,eq]
  have pe : edges G U ≤ edges G (U \ X) + ∑ x ∈ X, b x := peel G xs
  have pp : #P ≤ #U := card_le_card (filter_subset ..)
  have card : #(U \ X) + #X = #U := card_sdiff_add_card_eq_card xs
  refine ⟨U \ X,sdiff_subset.trans sdiff_subset,by omega,?_⟩
  have sp : k * #S = k * (#(U \ X) + l) + k * #X := by
    rw [← Nat.mul_add, show #(U \ X) + l + #X = #S by omega]
  change _ ≤ _ + #U
  omega

/-- The restricted strict-deletion hypothesis for one block. Here t=1
allows one attachment, t=0 is the usual strict optimum. -/
def blockStrict (k t : ℕ) (S : Finset V) : Prop :=
  ∀ R ⊆ S, #R + t < #S →
    edges G R + k * #S < edges G S + k * #R + k*t

omit [DecidableEq V] in
theorem strict_block (h : strict G k S) : blockStrict G k 0 S := by
  intro R sub small
  simpa using h R (Finset.ssubset_iff_subset_ne.mpr ⟨sub,by intro eq; subst R; omega⟩)

def contacts (C U : Finset V) := ∑ x ∈ U, d G C x

def shortfall (k : ℕ) (U : Finset V) := ∑ x ∈ U, (k - d G U x)

/-- Strict simultaneous demands on A and J in PAN, with J represented by
A minus the shortfall. The same estimate applies inside a one-attachment
block and uses only deletions omitting at least t+1 vertices. -/
theorem demands {t : ℕ} (h : blockStrict G k t S) (sub : C ⊆ S)
    (hc : t < #C) :
    let U := S \ C
    k * #C + shortfall G k U < edges G C + contacts G C U + k*t ∧
    k * #S < edges G C + contacts G C U + edges G U + k*t := by
  let U := S \ C
  let X := U.filter fun x => d G U x < k
  have xs : X ⊆ U := filter_subset ..
  let R := U \ X
  have rs : R ⊆ S := sdiff_subset.trans sdiff_subset
  have a : #U + #C = #S := card_sdiff_add_card_eq_card sub
  have b : #R + #X = #U := card_sdiff_add_card_eq_card xs
  have eq : edges G S = edges G U + edges G C + contacts G C U := by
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
  have pe : edges G U ≤ edges G R + ∑ x ∈ X, d G U x := peel G xs
  have p := h R rs (by omega)
  have e := h ∅ (empty_subset _) (by simp; omega)
  rw [card_empty,Nat.mul_zero] at e
  have sep : k * #S = k * #R + k * #X + k * #C := by
    rw [← Nat.mul_add,← Nat.mul_add,b,a]
  change k * #C + shortfall G k U < edges G C + contacts G C U + k*t ∧
    k * #S < edges G C + contacts G C U + edges G U + k*t
  omega

private theorem pointwise (a d r k z : ℕ)
    (heavy : 2 ≤ a → d = r) (light : a = 1 → d ≤ r+z) :
    (k+1)*a ≤ a*(r+1) + (k+1)*(k-d) +
      (if a = 1 then min k z else 0) + k*(a-(k+1)) := by
  by_cases low : d ≤ k
  · by_cases sm : a ≤ k+1
    · have pay := Nat.mul_le_mul_right (k-d) sm
      have eq := congrArg (fun t => t*a) (Nat.sub_add_cancel low)
      rw [Nat.sub_eq_zero_of_le sm, Nat.mul_zero, Nat.add_zero]
      by_cases big : 2 ≤ a
      · rw [← heavy big]; grind
      · have tiny : a = 0 ∨ a = 1 := by omega
        rcases tiny with rfl|rfl
        · simp
        simp
        have := light rfl
        omega
    have eq := congrArg (fun t => (k+1)*t) (Nat.sub_add_cancel low)
    have eq' := congrArg (fun t => k*t) (Nat.sub_add_cancel (show k+1 ≤ a by omega))
    have le := Nat.mul_le_mul_left d (show k+1 ≤ a by omega)
    rw [Nat.mul_add] at eq eq'
    rw [← heavy (by omega), Nat.add_mul, Nat.one_mul, Nat.mul_add a d, Nat.mul_one,
      Nat.mul_comm a d]
    rw [Nat.mul_comm d] at le
    rw [Nat.mul_comm (k+1) k] at eq
    omega
  by_cases big : 2 ≤ a
  · have le := Nat.mul_le_mul_right a (show k+1 ≤ d+1 by omega)
    rw [← heavy big]
    grind
  have tiny : a = 0 ∨ a = 1 := by omega
  rcases tiny with rfl|rfl
  · simp
  simp
  have := light rfl
  omega

def counts (C U : Finset V) (i : ℕ) := #(U.filter fun x => d G C x = i)

/-- Sharp retained-contact support, with exact singleton and exception
terms. This estimate permits k to be any price, even if degrees are lower. -/
theorem retainedSupport (hl : 2 ≤ l) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2)) (k : ℕ) :
    let U := S \ C
    (k+1) * contacts G C U ≤ l * #U + (k+1) * shortfall G k U +
      counts G C U 1 * min k (counts G C U 0) + k * ∑ x ∈ U, (d G C x - (k+1)) := by
  let U := S \ C
  let H := retained G (d G C)
  let Z := U.filter fun x => d G C x = 0
  have localBound (x : V) := pointwise (d G C x) (d G U x) (d H U x) k #Z
    (by
      intro h
      change #(U.filter (G.Adj x)) = #(U.filter (H.Adj x))
      congr 1
      ext y
      rw [mem_filter,mem_filter]
      change _ ↔ (y ∈ U ∧ G.Adj x y ∧ 2 ≤ d G C x + d G C y)
      exact ⟨fun t => ⟨t.1,t.2,by omega⟩, fun t => ⟨t.1,t.2.1⟩⟩)
    (by
      intro h
      apply le_trans _ (card_union_le (N H U x) Z)
      apply card_le_card
      intro y hy
      obtain ⟨m,e⟩ := mem_filter.mp hy
      by_cases zero : d G C y = 0
      · exact mem_union_right _ (mem_filter.mpr ⟨m,zero⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨m,e,by omega⟩))
  have p := sum_le_sum (s:=U) fun x _ => localBound x
  simp only [sum_add_distrib,← mul_sum,← sum_filter,sum_const,smul_eq_mul] at p
  have ch : (∑ x ∈ U, d G C x * (d H U x + 1)) ≤ l * #U :=
    chargeAll G hl hC sub cycle avoid
  dsimp only [contacts,shortfall,counts]
  unfold Z U at *
  omega

/-- The single possible heavy exception can be bounded by any upper
bound b on the contact count. -/
theorem exceptionCost (hl : 2 ≤ l) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2)) (hk : l ≤ 2*k+1)
    {b : ℕ} (cap : ∀ x ∈ S \ C, d G C x ≤ b) :
    (∑ x ∈ S \ C, (d G C x - (k+1))) ≤ b - (k+1) := by
  by_cases high : ∃ x ∈ S \ C, k+1 < d G C x
  · obtain ⟨x,hx,h⟩ := high
    rw [sum_eq_single_of_mem x hx]
    · exact Nat.sub_le_sub_right (cap x hx) _
    · intro y hy yx
      have := pair_cap G hl hC sub cycle avoid y hy x hx yx
      omega
  push Not at high
  rw [sum_eq_zero (fun x hx => Nat.sub_eq_zero_of_le (high x hx))]
  omega

def peelCost : ℕ → ℕ
  | 0 => 0
  | i+1 => peelCost i + (i+2)/2

/-- Adaptive PAN peeling. All deleted vertices are charged at their
actual position in the peeling sequence, including parity rounding. -/
theorem adaptive (C : Finset V) :
    ∃ D ⊆ C, (∀ x ∈ D, #D+2 ≤ 2 * d G D x) ∧
      edges G C + peelCost #D ≤ pairs #D + peelCost #C := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    by_cases all : ∀ x ∈ C, #C+2 ≤ 2 * d G C x
    · exact ⟨C, Subset.rfl, all, Nat.add_le_add_right (bound_edges G C) _⟩
    push Not at all
    obtain ⟨x,hx,low⟩ := all
    obtain ⟨D,s,p,b⟩ := ih (C.erase x) (erase_ssubset hx)
    refine ⟨D,s.trans (erase_subset ..),p,?_⟩
    have e := split_edges G (singleton_subset_iff.mpr hx)
    have one : edges G {x} = 0 := by
      have := bound_edges G {x}
      simpa [pairs] using this
    have de : d G (C.erase x) x ≤ d G C x :=
      card_le_card (filter_subset_filter _ (erase_subset ..))
    rw [sdiff_singleton_eq_erase,one,sum_singleton] at e
    have card := card_erase_add_one hx
    rw [← card,peelCost]
    omega

/-- Simultaneous lower demands after adaptive peeling. This is valid
for either choice of attachment cost, and does not assume an ear. -/
theorem panDemands {t : ℕ} (h : blockStrict G k t S) (sub : C ⊆ S)
    (hc : t < #C) :
    let U := S \ C
    ∃ D ⊆ C, (∀ x ∈ D, #D+2 ≤ 2 * d G D x) ∧
      k * #C + 1 + peelCost #D + shortfall G k U ≤
        pairs #D + peelCost #C + contacts G C U + k*t ∧
      k * #S + 1 + peelCost #D ≤
        pairs #D + peelCost #C + contacts G C U + edges G U + k*t := by
  obtain ⟨D,s,de,cost⟩ := adaptive G C
  obtain ⟨j,a⟩ := demands G h sub hc
  exact ⟨D,s,de,by omega,by omega⟩

section Pair
variable [NeZero l] {f : Fin l → V} {x y z u : V}

def hit (f : Fin l → V) (x y : V) (s : ℕ) :=
  univ.filter fun i : Fin l => G.Adj x (f (i + Fin.ofNat l s)) ∧
    G.Adj y (f (i + Fin.ofNat l (s+1)))

/-- Two translated contact sets of distinct outsiders meet in at most
one position. Two meeting positions permit the reversing splice. -/
theorem hit_le (hl : 2 ≤ l) (sub : C ⊆ S)
    (fi : Function.Injective f) (fm : ∀ i, f i ∈ C)
    (fe : ∀ i, G.Adj (f i) (f (next i)))
    (avoid : ¬ Occurs G S (l+2))
    (hx : x ∈ S \ C) (hy : y ∈ S \ C) (xy : x ≠ y) (s : ℕ) :
    #(hit G f x y s) ≤ 1 := by
  let v := fun t : ℕ => f (Fin.ofNat l t)
  have e (i : Fin l) : v i.val = f i := by simp [v]
  have no (i j : Fin l) (ij : i < j)
      (a : G.Adj x (f i)) (b : G.Adj x (f j))
      (c : G.Adj y (f (i+1))) (d : G.Adj y (f (j+1))) : False := by
    refine avoid (splice G (i:=i.val) (j:=j.val) (v:=v) sub hx hy xy
      (fun _ _ => fm _) ?_ ?_ (by simp [v]) ij j.isLt
      (by rw [e]; exact a) (by rw [e]; exact b) ?_ ?_)
    · intro r s hr hs he
      have he' := congrArg Fin.val (fi he)
      change r%l = s%l at he'
      simpa only [Nat.mod_eq_of_lt hr,Nat.mod_eq_of_lt hs] using he'
    · intro t ht
      unfold v
      rw [ofSucc hl,← next_eq_add_one hl]
      exact fe _
    · unfold v; rw [ofSucc hl]; simpa using c
    · unfold v; rw [ofSucc hl]; simpa using d
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨a,b⟩ := (mem_filter.mp hi).2
  obtain ⟨c,d⟩ := (mem_filter.mp hj).2
  rw [ofSucc hl, ← add_assoc] at b d
  rcases lt_trichotomy (i + Fin.ofNat l s) (j + Fin.ofNat l s) with h|h|h
  · exact False.elim (no _ _ h a c b d)
  · exact add_right_cancel h
  · exact False.elim (no _ _ h c a d b)

/-- Contact interpolation through a common neighbour of y and z. -/
theorem three_cost (hl : 2 ≤ l) (hC : #C = l) (sub : C ⊆ S)
    (fi : Function.Injective f) (fm : ∀ i, f i ∈ C)
    (fe : ∀ i, G.Adj (f i) (f (next i)))
    (avoid : ¬ Occurs G S (l+2))
    (hy : y ∈ S \ C) (hz : z ∈ S \ C) (yz : y ≠ z)
    (hu : u ∈ S \ C) (a : G.Adj y u) (b : G.Adj z u) (x : V) :
    d G C y + d G C x + d G C z ≤ l + #(hit G f y x 0) + #(hit G f x z 1) := by
  let w := fun i : ℕ => if i = 0 then y else if i = 1 then u else z
  have dis (i : Fin l) (p : G.Adj y (f (i + Fin.ofNat l 0)))
      (q : G.Adj z (f (i + Fin.ofNat l 2))) : False := by
    have ay := a.ne
    have bz := b.ne
    apply avoid
    refine detour G hl sub fi fm fe (q:=2) (x:=w) (by decide) hl ?_ ?_ ?_
      (a:=i) (by simpa [w] using p) q
    · intro j hj; unfold w; split_ifs <;> assumption
    · intro j t hj ht eq
      unfold w at eq
      split_ifs at eq <;> grind
    · intro j hj
      rcases show j = 0 ∨ j = 1 by omega with rfl|rfl
      · exact a
      · exact b.symm
  rw [row G hC fi fm y 0, row G hC fi fm x 1, row G hC fi fm z 2]
  unfold hit
  rw [card_filter,card_filter,← sum_add_distrib,← sum_add_distrib]
  have card : l = ∑ _ : Fin l, 1 := by simp
  conv_rhs => lhs; lhs; rw [card]
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have n := dis i
  dsimp
  split_ifs <;> first | omega | grind

omit [DecidableRel G.Adj] in
private theorem insert_two (hl : 2 ≤ l) (sub : C ⊆ S)
    (fi : Function.Injective f) (fm : ∀ i, f i ∈ C)
    (fe : ∀ i, G.Adj (f i) (f (next i)))
    (hx : x ∈ S \ C) (hy : y ∈ S \ C) (xy : x ≠ y)
    {i j : Fin l} (ij : i < j)
    (a : G.Adj x (f i)) (b : G.Adj x (f (i+1)))
    (c : G.Adj y (f j)) (d : G.Adj y (f (j+1))) : Occurs G S (l+2) := by
  obtain ⟨xs,xn⟩ := mem_sdiff.mp hx
  obtain ⟨ys,yn⟩ := mem_sdiff.mp hy
  have lt := i.isLt
  have lt' := j.isLt
  change i.val < j.val at ij
  let k := fun t : ℕ => if t ≤ i.val then t else if t ≤ j.val+1 then t-1 else t-2
  let v := fun r : ℕ => f (Fin.ofNat l r)
  let w := fun t => if t = i.val+1 then x else if t = j.val+2 then y else v (k t)
  have ev (t : ℕ) (t1 : t ≠ i.val+1) (t2 : t ≠ j.val+2) : w t = v (k t) := by
    simp [w,t1,t2]
  have wx : w (i.val+1) = x := by simp [w]
  have wy : w (j.val+2) = y := by simp [w,show j.val+2 ≠ i.val+1 by omega]
  have mem (t : ℕ) : v (k t) ∈ C := fm _
  have vi : v i.val = f i := by simp [v]
  have vj : v j.val = f j := by simp [v]
  have ni : v (i.val+1) = f (i+1) := by unfold v; rw [ofSucc hl]; simp
  have nj : v (j.val+1) = f (j+1) := by unfold v; rw [ofSucc hl]; simp
  have step (t : ℕ) : G.Adj (v t) (v (t+1)) := by
    unfold v
    rw [ofSucc hl,← next_eq_add_one hl]
    exact fe _
  refine occurs_nat G (w:=w) ?_ ?_ ?_ ?_
  · intro t _
    unfold w
    split_ifs
    · exact xs
    · exact ys
    · exact sub (mem _)
  · intro r s hr hs h
    have ex (t : ℕ) (e : w t = x) : t = i.val+1 := by
      by_contra n
      by_cases t2 : t = j.val+2
      · rw [t2,wy] at e; exact xy e.symm
      rw [ev t n t2] at e; exact xn (e ▸ mem t)
    have ey (t : ℕ) (e : w t = y) : t = j.val+2 := by
      by_contra n
      by_cases t1 : t = i.val+1
      · rw [t1,wx] at e; exact xy e
      rw [ev t t1 n] at e; exact yn (e ▸ mem t)
    by_cases a1 : r = i.val+1
    · rw [a1,wx] at h; exact a1.trans (ex s h.symm).symm
    by_cases a2 : r = j.val+2
    · rw [a2,wy] at h; exact a2.trans (ey s h.symm).symm
    have b1 : s ≠ i.val+1 := by intro e; rw [e,wx] at h; exact a1 (ex r h)
    have b2 : s ≠ j.val+2 := by intro e; rw [e,wy] at h; exact a2 (ey r h)
    rw [ev _ a1 a2,ev _ b1 b2] at h
    have eq := congrArg Fin.val (fi h)
    change k r % l = k s % l at eq
    have small (t : ℕ) (ht : t < l+2) : k t < l := by unfold k; split_ifs <;> omega
    rw [Nat.mod_eq_of_lt (small _ hr),Nat.mod_eq_of_lt (small _ hs)] at eq
    unfold k at eq; split_ifs at eq <;> omega
  · intro t ht
    by_cases t0 : t = i.val
    · rw [t0,wx,ev _ (by omega) (by omega),show k i.val = i.val by simp [k],vi]
      exact a.symm
    by_cases t1 : t = i.val+1
    · rw [t1,wx,ev _ (by omega) (by omega),
        show k (i.val+1+1) = i.val+1 by unfold k; split_ifs <;> omega,ni]
      exact b
    by_cases t2 : t = j.val+1
    · rw [t2,wy,ev _ (by omega) (by omega),
        show k (j.val+1) = j.val by unfold k; split_ifs <;> omega,vj]
      exact c.symm
    by_cases t3 : t = j.val+2
    · rw [t3,wy,ev _ (by omega) (by omega),
        show k (j.val+2+1) = j.val+1 by unfold k; split_ifs <;> omega,nj]
      exact d
    have q : k (t+1) = k t + 1 := by unfold k; split_ifs <;> omega
    rw [ev _ t1 t3,ev _ (by omega) (by omega),q]
    exact step _
  · have fst : w 0 = v 0 := by simp [w,k]
    rw [fst]
    have per : v l = v 0 := by simp [v]
    by_cases last : j.val+1 = l
    · rw [show l+2-1 = j.val+2 by omega,wy,← per,← last,nj]
      exact d
    · rw [ev _ (by omega) (by omega),
        show k (l+2-1) = l-1 by unfold k; split_ifs <;> omega, ← per]
      simpa only [show l-1+1 = l by omega] using step (l-1)

end Pair

/-- If two outsiders share a neighbour in U, every third outsider
limits their combined contact count. In particular one may take that
third outsider to be the exceptional heavy vertex. -/
theorem tripleCap (hl : 2 ≤ l) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    {x y z u : V} (hx : x ∈ S \ C) (hy : y ∈ S \ C) (hz : z ∈ S \ C)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (hu : u ∈ S \ C) (a : G.Adj y u) (b : G.Adj z u) :
    d G C y + d G C x + d G C z ≤ l+2 := by
  let _ : NeZero l := ⟨by omega⟩
  obtain ⟨f,fi,fm,fe⟩ := cycle
  have cost := three_cost G hl hC sub fi fm fe avoid hy hz yz hu a b x
  have c := hit_le G hl sub fi fm fe avoid hy hx xy.symm 0
  have e := hit_le G hl sub fi fm fe avoid hx hz xz 1
  omega

/-- Unconditional ordinary high-contact threshold. This statement, in
contrast to a pairwise sum cap, provides actual private neighbourhoods. -/
theorem privateAbove (hl : 2 ≤ l) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    {y z u : V} (hy : y ∈ S \ C) (hz : z ∈ S \ C) (yz : y ≠ z)
    (hu : u ∈ S \ C) (a : G.Adj y u) (b : G.Adj z u)
    (high : (l+2)/3 < d G C y) (high' : (l+2)/3 < d G C z) : False := by
  let _ : NeZero l := ⟨by omega⟩
  obtain ⟨f,fi,fm,fe⟩ := cycle
  have cost := three_cost G hl hC sub fi fm fe avoid hy hz yz hu a b y
  have cost' := three_cost G hl hC sub fi fm fe avoid hz hy yz.symm hu b a z
  have c := hit_le G hl sub fi fm fe avoid hy hz yz 1
  have e := hit_le G hl sub fi fm fe avoid hz hy yz.symm 1
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #(hit G f y y 0) by omega)
  have other : ∃ j ∈ hit G f z z 0, j ≠ i := by
    by_contra! h
    have le : #(hit G f z z 0) ≤ 1 :=
      card_le_one.mpr fun s hs t ht => (h s hs).trans (h t ht).symm
    omega
  obtain ⟨j,hj,ji⟩ := other
  have m : G.Adj y (f i) ∧ G.Adj y (f (i+1)) := by
    have t := (mem_filter.mp hi).2
    rw [ofSucc hl] at t
    simpa using t
  have n : G.Adj z (f j) ∧ G.Adj z (f (j+1)) := by
    have t := (mem_filter.mp hj).2
    rw [ofSucc hl] at t
    simpa using t
  apply avoid
  rcases lt_or_gt_of_ne ji with p|p
  · exact insert_two G hl sub fi fm fe hz hy yz.symm p n.1 n.2 m.1 m.2
  · exact insert_two G hl sub fi fm fe hy hz yz p m.1 m.2 n.1 n.2

omit [DecidableEq V] in
theorem privateSum {U Q : Finset V}
    (priv : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → ∀ u ∈ U, G.Adj x u → G.Adj y u → False) :
    (∑ x ∈ Q, d G U x) ≤ #U := by
  have eq : (∑ x ∈ Q, d G U x) = ∑ x ∈ U, d G Q x := by
    simpa only [d,sum_const_nat,Nat.mul_one] using sum_cross_weighted G Q U (fun _ => 1)
  rw [eq]
  calc
    _ ≤ ∑ _ ∈ U, 1 := by
      apply sum_le_sum
      intro u hu
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨hi,a⟩ := mem_filter.mp hx
      obtain ⟨hj,b⟩ := mem_filter.mp hy
      exact by_contra fun ne => priv x hi y hj ne u hu a.symm b.symm
    _ = _ := by simp

theorem highDegreeSum (hl : 2 ≤ l) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    {Q : Finset V} (qs : Q ⊆ S \ C)
    (high : ∀ x ∈ Q, (l+2)/3 < d G C x) :
    (∑ x ∈ Q, d G (S \ C) x) ≤ #(S \ C) := by
  apply privateSum G
  intro x hx y hy ne u hu a b
  exact privateAbove G hl hC sub cycle avoid (qs hx) (qs hy) ne hu a b (high x hx) (high y hy)


/-- Equality in both unit-shift inequalities would give period two on
the cycle. Odd length rules this out for a nonconstant contact set. -/
theorem positiveAdjacent (hl : 2 ≤ l) (odd : l % 2 = 1)
    (hC : #C = l) (sub : C ⊆ S) (cycle : Occurs G C l)
    (avoid : ¬ Occurs G S (l+2))
    {x y : V} (hx : x ∈ S \ C) (hy : y ∈ S \ C) (xy : G.Adj x y)
    (px : 0 < d G C x) (py : 0 < d G C y) :
    d G C x + d G C y < l := by
  let _ : NeZero l := ⟨by omega⟩
  obtain ⟨f,fi,fm,fe⟩ := cycle
  by_contra! ge
  have basic {s t : V} (hs : s ∈ S \ C) (ht : t ∈ S \ C) (a : G.Adj s t)
      (le : l ≤ d G C s + d G C t) (i : Fin l) :
      G.Adj s (f i) ↔ ¬ G.Adj t (f (i+1)) := by
    let w := fun r : ℕ => if r = 0 then s else t
    have dis (j : Fin l) (b : G.Adj s (f j)) (c : G.Adj t (f (j+1))) : False := by
      apply avoid
      refine detour G hl sub fi fm fe (q:=1) (x:=w) (by decide) (by omega)
        ?_ ?_ ?_ (a:=j) b c
      · intro r hr; unfold w; split <;> assumption
      · intro r p hr hp eq; have := a.ne; unfold w at eq; split_ifs at eq <;> grind
      · intro r hr; rw [show r = 0 by omega]; exact a
    refine ⟨dis i,fun n => ?_⟩
    by_contra no
    let v := fun j : Fin l => (if G.Adj s (f j) then 1 else 0 : ℕ) +
      (if G.Adj t (f (j+1)) then 1 else 0)
    have e : (∑ j, v j) < ∑ _ : Fin l, 1 := by
      refine sum_lt_sum ?_ ⟨i,mem_univ _,?_⟩
      · intro j _
        have := dis j
        unfold v; split_ifs <;> first | omega | contradiction | grind
      · simp [v,no,n]
    unfold v at e
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at e
    rw [row G hC fi fm s 0,row G hC fi fm t 1] at le
    rw [ofSucc hl] at le
    simp only [Fin.ofNat_zero,add_zero,zero_add] at le
    exact le.not_gt e
  have step (i : Fin l) : G.Adj x (f i) ↔ G.Adj x (f (i+1+1)) := by
    rw [basic hx hy xy ge i,basic hy hx xy.symm (by omega) (i+1), not_not]
  have walk (i : Fin l) (n : ℕ) :
      G.Adj x (f i) ↔ G.Adj x (f (i + Fin.ofNat l (2*n))) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2*(n+1) = 2*n+1+1 by omega,ofSucc hl,ofSucc hl,← add_assoc,← add_assoc]
      exact ih.trans (step _)
  have unit (i : Fin l) : G.Adj x (f i) ↔ G.Adj x (f (i+1)) := by
    have h := walk i (l/2+1)
    rw [show 2*(l/2+1) = l+1 by omega,ofSucc hl] at h
    simpa using h
  have same (i : Fin l) : G.Adj x (f 0) ↔ G.Adj x (f i) := by
    have gen (n : ℕ) : G.Adj x (f 0) ↔ G.Adj x (f (Fin.ofNat l n)) := by
      induction n with
      | zero => simp
      | succ n ih => rw [ofSucc hl]; exact ih.trans (unit _)
    simpa using gen i.val
  rw [row G hC fi fm x 0] at px
  rw [row G hC fi fm y 1] at py
  by_cases hx0 : G.Adj x (f 0)
  · have none (i : Fin l) : ¬ G.Adj y (f (i+1)) := (basic hx hy xy ge i).mp ((same i).mp hx0)
    rw [ofSucc hl] at py
    simp [none] at py
  · have none (i : Fin l) : ¬ G.Adj x (f i) := fun a => hx0 ((same i).mpr a)
    simp [none] at px


/-- PAN20's improvement: in the induced graph on ordinary high-contact
vertices, isolates require one private neighbour and each matched pair
requires two private neighbours outside that graph. -/
theorem halfCount (hl : 2 ≤ l) (odd : l % 2 = 1) (hk : l+1 ≤ 2*k)
    (hC : #C = l) (sub : C ⊆ S) (cycle : Occurs G C l)
    (avoid : ¬ Occurs G S (l+2)) {Q : Finset V} (qs : Q ⊆ S \ C)
    (high : ∀ x ∈ Q, (l+2)/3 < d G C x)
    (ord : ∀ x ∈ Q, d G C x ≤ k) (deg : ∀ x ∈ Q, k < d G S x) :
    2 * #Q ≤ #(S \ C) := by
  let U := S \ C
  let R := U \ Q
  let w := d G R
  have one (u : V) (hu : u ∈ U) : d G Q u ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hi,a⟩ := mem_filter.mp hx
    obtain ⟨hj,b⟩ := mem_filter.mp hy
    exact by_contra fun ne => privateAbove G hl hC sub cycle avoid (qs hi) (qs hj) ne hu
      a.symm b.symm (high _ hi) (high _ hj)
  have lower (x : V) (hx : x ∈ Q) : k < d G C x + d G Q x + w x := by
    have h := deg x hx
    rw [split_d G sub x,split_d G qs x,← Nat.add_assoc] at h
    exact h
  have upper : (∑ x ∈ Q, w x) ≤ #R := by
    refine privateSum G ?_
    intro x hx y hy ne u hu a b
    exact privateAbove G hl hC sub cycle avoid (qs hx) (qs hy) ne
      (mem_sdiff.mp hu).1 a b (high _ hx) (high _ hy)
  have localPay (x : V) (hx : x ∈ Q) :
      2 + d G Q x * w x ≤ 2 * w x + ∑ y ∈ N G Q x, w y := by
    have dx := one x (qs hx)
    have op := ord x hx
    have dn := lower x hx
    by_cases e : d G Q x = 0
    · rw [e,zero_mul]; omega
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < #(N G Q x) from Nat.pos_of_ne_zero e)
    obtain ⟨qy,a⟩ := mem_filter.mp hy
    have dy := one y (qs qy)
    have yn := lower y qy
    have sum := positiveAdjacent G hl odd hC sub cycle avoid (qs hx) (qs qy) a
      (by have := high x hx; omega) (by have := high y qy; omega)
    have paid := single_le_sum (f:=w) (fun _ _ => Nat.zero_le _) hy
    rw [show d G Q x = 1 by omega,one_mul]
    omega
  have total := sum_le_sum localPay
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_cross_weighted G Q Q w,
    sum_const,smul_eq_mul] at total
  have size : #R + #Q = #U := card_sdiff_add_card_eq_card qs
  change 2 * #Q ≤ #U
  omega

#print axioms Erdos556.OddGeneral.tripleCap
#print axioms Erdos556.OddGeneral.highDegreeSum
#print axioms Erdos556.OddGeneral.halfCount

#print axioms Erdos556.OddGeneral.optimize
#print axioms Erdos556.OddGeneral.strict_degree
#print axioms Erdos556.OddGeneral.peel_cycle
#print axioms Erdos556.OddGeneral.retainedSupport
#print axioms Erdos556.OddGeneral.exceptionCost
#print axioms Erdos556.OddGeneral.panDemands
end Erdos556.OddGeneral
