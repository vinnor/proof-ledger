import Erdos556.OddTenBound
import Erdos556.OddTeenSeed
import Erdos556.LevelsClosure
import Erdos556.OddLowRound

/-! Low odd cases k = 10,11.

If every induced bipartite gain is nonpositive, the gain of a host on
m vertices is bounded by budget k m. At each possible residual order,
a challenger beats all smaller hosts at ordinary price k or at price
k+2. The raised price controls the initial odd cycle at the top orders.
The two price schedules are checked by the kernel, not assumed.

The singleton inequality and low-degree exterior deletion calculation
below adapt the corresponding steps of the higher-order gain argument. The
resulting gain recurrence, price switch, and budgets here are distinct.
The nonempty-core case and the final overlap accounting use OddLowRound.
-/
namespace Erdos556.OddSmall.Join
open Finset SimpleGraph Six Levels EvenCore OddGeneral
variable {k m n l a : ℕ}

def budget (k m : ℕ) : ℕ :=
  if m ≤ 4*k then 0
  else (if k=10 then
    [25,27,29,31,33,35,38,40,43,45,48,52,56,60,64,68,72,77,81,97,101,106,111,115,120,126,130,136,141,146,162,168,175,182,188,195,203,209,219,226,233]
  else
    [27,29,31,33,35,37,40,42,45,48,50,53,56,59,63,67,71,76,80,85,90,107,111,116,121,125,130,136,140,146,152,156,173,179,186,193,199,206,214,220,228,236,243,261,269])[m-(4*k+1)]?.getD 0


def charge (k l m : ℕ) :=
  (l*m+k*(m-k)+k*(l-(k+1)))/(k+1)

def row (k m : ℕ) : Prop :=
  (budget k (m-1)+2 ≤ budget k m) ∧
  (4*m+12 ≤ (k+3)*(2*k+3) ∨ 2*m ≤ budget k m) ∧
  (∀ j : Fin 6, let l := 11+2*j.val
   l+1 ≤ 2*k →
    budget k (m-l) + pairs l + max (charge k l (m-l)-(l-4)) (2*(m-l)) ≤ k*l+budget k m)

instance (k m : ℕ) : Decidable (row k m) := by unfold row;infer_instance

set_option maxHeartbeats 4000000 in
theorem table : ∀ i : Fin 2, ∀ j : Fin 45, let k := 10+i.val
    let m := 4*k+1+j.val
    m ≤ 8*k+1 → row k m := by
  decide +kernel

theorem price (hk : 10 ≤ k) (up : k ≤ 11) (large : 4*k < m) (size : m ≤ 8*k+1) : row k m := by
  have h := table ⟨k-10,by omega⟩ ⟨m-(4*k+1),by omega⟩
  simp only [show 10+(k-10)=k by omega,show 4*k+1+(m-(4*k+1))=m by omega] at h
  exact h size

theorem add (hk : 10 ≤ k) (up : k ≤ 11) (size : m ≤ 8*k+1) (le : n ≤ m) :
    budget k n ≤ budget k m ∧
    (2*m ≤ budget k m → budget k n + 2*m ≤ budget k m + 2*n) := by
  by_cases h : n ≤ 4*k
  · have b : budget k n = 0 := by simp [budget,h]
    omega
  have big (z : ℕ) (z1 : n ≤ z) (z2 : z ≤ m) :
      budget k n + 2*z ≤ budget k z + 2*n := by
    induction z, z1 using Nat.le_induction with
    | base => omega
    | succ x hx ih =>
      have t := (price hk up (show 4*k < x+1 by omega) (by omega)).1
      rw [Nat.add_sub_cancel] at t
      have := ih (by omega)
      omega
  have := big m le le_rfl
  omega

#print axioms Erdos556.OddSmall.Join.price
end Erdos556.OddSmall.Join

namespace Erdos556.OddSmall.Join
open Finset SimpleGraph Six Levels EvenCore OddGeneral
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S C H : Finset V} {k n l m : ℕ}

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




private theorem chargeSupport (hl : 11 ≤ l) (hu : l+1 ≤ 2*k) (hC : #C = l)
    (sub : C ⊆ S) (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    (hm : 2*k ≤ #(S \ C)) :
    OddGeneral.contacts G C (S \ C) ≤ shortfall G k (S \ C) + charge k l #(S \ C) := by
  let U := S \ C
  have a := retainedSupport G (by omega) hC sub cycle avoid k
  have c := exceptionCost G (by omega) hC sub cycle avoid (by omega : l ≤ 2*k+1)
    (b:=l) (fun x _ => (card_le_card (filter_subset ..)).trans hC.le)
  have exc := Nat.mul_le_mul_left k c
  have dis : Disjoint (U.filter fun x => d G C x = 0) (U.filter fun x => d G C x = 1) := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    have := (mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2
    contradiction
  have tot : counts G C U 0 + counts G C U 1 ≤ #U := by
    unfold counts
    rw [←card_union_of_disjoint dis]
    exact card_le_card (union_subset (filter_subset ..) (filter_subset ..))
  have pay := singleton hm tot
  have base := Nat.mul_le_mul_left k (show k ≤ #U by unfold U;omega)
  by_cases lo : OddGeneral.contacts G C U ≤ shortfall G k U
  · exact lo.trans (Nat.le_add_right _ _)
  have bound : OddGeneral.contacts G C U - shortfall G k U ≤ charge k l #U := by
    apply (Nat.le_div_iff_mul_le (show 0 < k+1 by omega)).mpr
    rw [Nat.mul_comm,Nat.mul_sub,Nat.mul_sub]
    have p := Nat.mul_le_mul_left (k+1) (le_of_not_ge lo)
    unfold U at *
    omega
  unfold U at *
  omega

private theorem denseSupport (hl : 11 ≤ l) (hC : #C = l)
    (sub : C ⊆ S) (avoid : ¬ Occurs G S (l+2)) (hm : l ≤ #(S \ C))
    (dense : pairs l - (l-4) < edges G C) :
    OddGeneral.contacts G C (S \ C) ≤ 2 * #(S \ C) := by
  let U := S \ C
  change (∑ x ∈ U, d G C x) ≤ 2 * #U
  by_cases big : ∃ x ∈ U, 2 < d G C x
  · obtain ⟨x,hx,h⟩ := big
    have low (y) (hy : y ∈ U.erase x) : d G C y ≤ 1 := by
      by_contra! hy'
      have ⟨ne,u⟩ := mem_erase.mp hy
      have := heavy_limit G (by omega) hC dense sub avoid hx u ne.symm (by omega) hy'
      omega
    have small := sum_le_sum low
    rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem hx] at small
    have a : d G C x ≤ l := (card_le_card (filter_subset ..)).trans hC.le
    rw [← add_sum_erase _ _ hx]
    change l ≤ #U at hm
    omega
  push Not at big
  simpa only [sum_const,smul_eq_mul,Nat.mul_comm] using sum_le_sum big

private theorem cost (hl : 11 ≤ l) (hu : l+1 ≤ 2*k) (hC : #C = l)
    (sub : C ⊆ S) (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    (hm : 2*k ≤ #(S \ C)) :
    edges G C + OddGeneral.contacts G C (S \ C) ≤
      shortfall G k (S \ C) + pairs l + max (charge k l #(S \ C)-(l-4)) (2*#(S \ C)) := by
  have b := bound_edges G C
  rw [hC] at b
  by_cases dense : pairs l - (l-4) < edges G C
  · have := denseSupport hl hC sub avoid (by omega) dense
    omega
  have := chargeSupport hl hu hC sub cycle avoid hm
  have p : l-4 ≤ pairs l := by
    have v := Nat.mul_le_mul_left l (show 2 ≤ l-1 by omega)
    unfold pairs
    omega
  omega


open OddBlock

theorem bound (hk : 10 ≤ k) (up : k ≤ 11)
    (size : #H ≤ 8*k+1) (avoid : ¬ Occurs G H (2*k+1))
    (low : ∀ T ⊆ H, #T ≤ 4*k → edges G T ≤ k*#T)
    (blank : ∀ B ⊆ H, ¬ OddIn G B → edges G B ≤ k*#B) :
    edges G H ≤ k*#H + budget k #H := by
  induction H using Finset.strongInductionOn with
  | _ S ih =>
  have recu (R) (rs : R ⊂ S) : edges G R ≤ k*#R + budget k #R := by
    have le := card_lt_card rs
    exact ih R rs (by omega) (fun ⟨f,fi,fm,fe⟩ =>
      avoid ⟨f,fi,fun i => rs.1 (fm i),fe⟩) (fun _ h => low _ (h.trans rs.1))
        (fun _ h => blank _ (h.trans rs.1))
  by_contra! high
  have large : 4*k < #S := by
    by_contra! h
    have := low _ (Subset.refl _) h
    omega
  have odd : OddIn G S := by
    by_contra h
    have := blank _ (Subset.refl _) h
    omega
  have p := price hk up large size
  let a := if 2*#S ≤ budget k #S then k+2 else k
  have ak : k ≤ a := by unfold a;split <;> omega
  have room : 4*#S+12 ≤ (a+3)*(2*k+3) := by
    have := p.2.1
    unfold a
    split
    · rcases show k=10 ∨ k=11 by omega with rfl|rfl <;> omega
    omega
  have st : strict G a S := by
    intro R rs
    have h := recu R rs
    have ⟨sm,lg⟩ := add hk up size (card_lt_card rs).le
    unfold a
    split
    · rename_i test
      specialize lg test
      rw [Nat.add_mul,Nat.add_mul]
      omega
    omega
  obtain ⟨l,C,sub,hl,o,hu,hC,cycle,missing⟩ :=
    OddTeenSeed.gap9 G hk up size ak room st odd avoid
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

  have us : #U = #S-l := by omega
  have h := cost hl hu hC sub cycle missing (show 2*k ≤ #U by omega)
  change edges G C + OddGeneral.contacts G C U ≤
    shortfall G k U + pairs l + max (charge k l #U-(l-4)) (2*#U) at h
  have pay := p.2.2 ⟨(l-11)/2,by omega⟩
  simp only [show 11+2*((l-11)/2)=l by omega,←us] at pay
  specialize pay hu
  have red := recu R ⟨rs,fun e => by have := card_le_card e;omega⟩
  have mono := (add hk up (show #U ≤ 8*k+1 by omega) (show #R ≤ #U by omega)).1
  rw [hC] at sep
  omega

theorem emptyBound (hk : 10 ≤ k) (up : k ≤ 11)
    (size : #H ≤ 8*k+1) (avoid : ¬ Occurs G H (2*k+1))
    (low : ∀ T ⊆ H, #T ≤ 4*k → edges G T ≤ k*#T)
    (blank : ∀ B ⊆ H, ¬ OddIn G B → edges G B ≤ k*#B) :
    edges G H ≤ k*#H + (if k=10 then 248 else 301) := by
  have h := bound hk up size avoid low blank
  have le := (add hk up le_rfl size).1
  have top : budget k (8*k+1) ≤ (if k=10 then 248 else 301) := by
    rcases show k=10 ∨ k=11 by omega with rfl|rfl <;> decide +kernel
  omega

#print axioms Erdos556.OddSmall.Join.emptyBound


theorem ofLocal {m : ℕ} {c : Coloring m} (hk : 10 ≤ k) (up : k ≤ 11)
    (eq : m = 8*k+1) (avoid : ¬ HasMonoCycle c (2*k+1))
    (low : ∀ g : Color, ∀ T : Finset (Vertex m), #T ≤ 4*k → edges (c.colourGraph g) T ≤ k*#T) :
    False := by
  apply OddLowRound.ofEmpty hk up eq avoid low
  intro g H blank
  have size : #H ≤ 8*k+1 := (card_le_univ _).trans (by simp [eq])
  have free : ¬ Occurs (c.colourGraph g) H (2*k+1) := by
    rintro ⟨f,fi,_,fe⟩
    exact avoid ⟨f,g,fun _ _ e => fi e,fun i => (fe i).2⟩
  exact emptyBound hk up size free (fun T _ => low g T) blank

#print axioms Erdos556.OddSmall.Join.ofLocal

/-- The exact two odd orders n = 21,23. -/
theorem ramsey_odd10 (n : ℕ) (lo : 21 ≤ n) (hi : n ≤ 23) (odd : n%2 = 1) :
    RamseyCycle n (4*n-3) := by
  intro c
  let k := n/2
  have hk : 10 ≤ k := by unfold k;omega
  have up : k ≤ 11 := by unfold k;omega
  have eq : 4*n-3 = 8*k+1 := by unfold k;omega
  by_contra no
  have avoid : ¬ HasMonoCycle c (2*k+1) := by
    rw [show 2*k+1 = n by unfold k;omega]
    exact no
  apply ofLocal hk up eq avoid
  intro g T size
  apply OddTenBound.low _ (by omega : 9 ≤ k) up size
  rintro ⟨f,fi,_,fe⟩
  exact avoid ⟨f,g,fun _ _ e => fi e,fun i => (fe i).2⟩

#print axioms Erdos556.OddSmall.Join.ramsey_odd10
end Erdos556.OddSmall.Join
