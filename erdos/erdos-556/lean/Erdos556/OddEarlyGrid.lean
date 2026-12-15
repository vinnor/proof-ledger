import Erdos556.OddEarlyBound
import Erdos556.OddEarlyCut

/-! Variable prices for k=6,7. A monotone chain through the degree ties
must meet a certified interval. The retained-graph inequality supplies
the contact bound at every price. -/
namespace Erdos556.OddEarly

open Finset Six Levels Nine.Gap

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {U S C : Finset V} {a : V → Nat} {ℓ m j k R T : Nat} {p : Nat → Nat}

def shortfall (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (j : Nat) :=
  ∑ x ∈ U, (j-d G U x)

omit [DecidableEq V] in
private theorem fullDegree (a : V → Nat) {x : V} (big : 1 < a x) :
    d G U x = d (retained G a) U x := by
  unfold d
  congr 1
  ext y
  change (y ∈ U.filter (G.Adj x)) ↔
    y ∈ U.filter (fun y => G.Adj x y ∧ 2 ≤ a x + a y)
  simp only [mem_filter]
  exact ⟨fun h => ⟨h.1,h.2,by omega⟩,fun h => ⟨h.1,h.2.1⟩⟩

omit [DecidableEq V] in
private theorem highCost (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V)
    (a : V → Nat) (j i : Nat) (hi : 1 ≤ i) :
    j * #(level U a i) ≤ charge G U a i + shortfall G U j := by
  let H := level U a i
  have step : (∑ _ ∈ H, j) ≤ ∑ x ∈ H, (d (retained G a) U x + (j-d G U x)) := by
    refine sum_le_sum fun x hx => ?_
    have h := (mem_filter.mp hx).2
    rw [←fullDegree a (by omega)]
    omega
  rw [sum_const,smul_eq_mul,Nat.mul_comm,sum_add_distrib] at step
  exact step.trans (Nat.add_le_add_left (sum_le_sum_of_subset (filter_subset ..)) _)

private theorem lowCost (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V)
    (a : V → Nat) (j : Nat) :
    let y := #(level U a 0)
    j*y ≤ charge G U a 0 + shortfall G U j + min j (#U-y)*(y-#(level U a 1)) := by
  let P := level U a 0
  let H := level U a 1
  let z := min j (#U-#P)
  have sub : H ⊆ P := levelSub (by decide)
  have ps : P ⊆ U := filter_subset ..
  have loss : (∑ x ∈ P, (j-d G U x)) ≤ shortfall G U j := sum_le_sum_of_subset ps
  have step : (∑ _ ∈ P, j) ≤ ∑ x ∈ P, (d (retained G a) U x +
      (j-d G U x) + if x ∈ P \ H then z else 0) := by
    apply sum_le_sum
    intro x hx
    by_cases heavy : x ∈ H
    · rw [←fullDegree a (mem_filter.mp heavy).2]
      omega
    rw [if_pos (mem_sdiff.mpr ⟨hx,heavy⟩)]
    have cap : d G (U \ P) x ≤ #U-#P := by
      rw [←card_sdiff_of_subset ps];exact card_filter_le ..
    have retainedBound : d G P x ≤ d (retained G a) U x := by
      apply card_le_card
      intro y hy
      obtain ⟨yp,e⟩ := mem_filter.mp hy
      have tx := (mem_filter.mp hx).2
      have ty := (mem_filter.mp yp).2
      exact mem_filter.mpr ⟨ps yp,e,by omega⟩
    have := split_d G ps x
    unfold z
    omega
  have eq : P.filter (· ∈ P \ H) = P \ H := by ext; simp
  rw [sum_const,smul_eq_mul,Nat.mul_comm,sum_add_distrib,sum_add_distrib,
      ←sum_filter,eq,sum_const,smul_eq_mul,card_sdiff_of_subset sub,Nat.mul_comm _ z] at step
  exact step.trans (Nat.add_le_add_right (Nat.add_le_add_left loss _) _)

theorem variableCost (r : Rim G S C ℓ) (j : Nat) :
    Costs (fun i => #(level (S \ C) (d G C) i)) (charge G (S \ C) (d G C))
      ℓ #(S \ C) 0 (∑ x ∈ S \ C, d G C x) j (shortfall G (S \ C) j) := by
  have size := r.size
  have le := (show 1 ≤ ℓ by omega)
  have bd : ∀ x ∈ S \ C, d G C x ≤ ℓ := fun x _ => r.cap x
  refine ⟨card_filter_le ..,fun _ => card_le_card (levelSub (Nat.le_succ _)),
    ?_,level_area le bd,?_,Nat.zero_le _,?_,?_⟩
  · intro i h
    apply card_le_one.mpr
    intro x hx y hy
    by_contra ne
    obtain ⟨mx,dx⟩ := mem_filter.mp hx
    obtain ⟨my,dy⟩ := mem_filter.mp hy
    have := pair_cap G r.size r.card r.sub r.cycle r.no x mx y my ne
    omega
  · have b := r.budget
    unfold Budget at b
    simp only [Nat.mul_add,Nat.mul_one,sum_add_distrib] at b
    rw [level_measure (d (retained G (d G C)) (S \ C)) le bd,add_comm,←add_assoc] at b
    exact b
  · rw [zero_add]; exact lowCost _ _ _ _
  · intro i hi
    rw [zero_add];exact highCost _ _ _ _ _ hi

omit [DecidableEq V] in
private theorem heavyRaw (big : 2 ≤ #U)
    (pair : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → a x+a y ≤ 2*k) :
    (∑ x ∈ U, a x) ≤ k*#U := by
  classical
  by_cases huge : ∃ x ∈ U, k < a x
  · obtain ⟨x,hx,high⟩ := huge
    obtain ⟨y,hy,ne⟩ := exists_mem_ne big x
    have m : y ∈ U.erase x := mem_erase.mpr ⟨ne,hy⟩
    let R := (U.erase x).erase y
    have small : (∑ z ∈ R, a z) ≤ ∑ _ ∈ R, k := by
      apply sum_le_sum
      intro z hz
      obtain ⟨nz,zu⟩ := mem_erase.mp (mem_erase.mp hz).2
      have := pair z zu x hx nz
      omega
    have c := pair y hy x hx ne
    rw [sum_const,smul_eq_mul,Nat.mul_comm] at small
    have e : #U = #R + 2 := by unfold R;rw [card_erase_of_mem m,card_erase_of_mem hx];omega
    rw [←add_sum_erase _ _ hx,←add_sum_erase _ _ m,e,Nat.mul_add,Nat.mul_comm k 2]
    change a x + (a y + ∑ z ∈ R, a z) ≤ _
    omega
  · have h : ∀ x ∈ U, a x ≤ k := fun x hx => le_of_not_gt fun t => huge ⟨x,hx,t⟩
    simpa [Nat.mul_comm] using sum_le_card_nsmul U a k h

theorem rawTight (r : Rim G S C ℓ) (odd : ℓ%2=1) :
    let a := d G C
    let U := S \ C
    (∑ x ∈ U, a x) ≤ #(level U a 0) + (ℓ/2)*max 2 #(level U a 1) := by
  let a := d G C
  let U := S \ C
  let Y := level U a 0
  let H := level U a 1
  have sub : H ⊆ Y := levelSub (by decide)
  have yu : Y ⊆ U := filter_subset ..
  change (∑ x ∈ U, a x) ≤ #Y + (ℓ/2)*max 2 #H
  by_cases big : 2 ≤ #H
  · have heavy : (∑ x ∈ H, a x) ≤ (ℓ/2+1)*#H := by
      apply heavyRaw big
      intro x hx y hy ne
      have b := pair_cap G r.size r.card r.sub r.cycle r.no _ (yu (sub hx)) _ (yu (sub hy)) ne
      exact b.trans (by omega)
    have eq : (∑ x ∈ Y, a x) = ∑ x ∈ U, a x := by
      apply sum_subset yu
      intro x hx out
      exact Nat.eq_zero_of_not_pos (fun pos => out (mem_filter.mpr ⟨hx,pos⟩))
    have sm : (∑ x ∈ Y \ H, a x) ≤ ∑ _ ∈ Y \ H, 1 := by
      refine sum_le_sum fun x hx => le_of_not_gt ?_
      obtain ⟨xy,xh⟩ := mem_sdiff.mp hx
      exact fun e => xh (mem_filter.mpr ⟨yu xy,e⟩)
    rw [sum_const,smul_eq_mul,mul_one,card_sdiff_of_subset sub] at sm
    rw [←eq,←sum_sdiff sub,max_eq_right big]
    rw [Nat.succ_mul] at heavy
    have := card_le_card sub
    omega
  · have b : (∑ x ∈ U, a x) ≤ #Y + ℓ/2*#H + ℓ/2 := (variableCost r 0).raw
    have c := Nat.mul_le_mul_left (ℓ/2) (by omega : #H ≤ 1)
    rw [Nat.mul_one] at c
    rw [max_eq_left (by omega : #H ≤ 2)]
    omega

def testSite (ℓ m j R z : Nat) :=
  let y := m-z
  let h := (R-y)/(ℓ/2)
  let low := if 2 ≤ h then h+1 else 0
  decide (y + ℓ/2 * max 2 y ≤ R) ||
    decide (ℓ*m + z*(y-low) + j*(ℓ-1-j) < (j+1)*(R+1))

theorem fee (r : Rim G S C ℓ) (odd : ℓ%2 = 1) (wide : ℓ/2 ≤ j)
    (ok : allTo (testSite ℓ #(S \ C) j R) j = true) :
    (∑ x ∈ S \ C, d G C x) ≤ shortfall G (S \ C) j + R := by
  let U := S \ C
  let Y := #(level U (d G C) 0)
  let H := #(level U (d G C) 1)
  let A := ∑ x ∈ U, d G C x
  let D := shortfall G U j
  let z := min j (#U-Y)
  let y := #U-z
  have le : Y ≤ y := by
    have top : Y ≤ #U := card_filter_le ..
    unfold y z
    omega
  have cap : H ≤ y := le_trans (card_le_card (levelSub (by decide : 0 ≤ 1))) le
  have t := extract ok (show z ≤ j from min_le_left ..)
  have raw : A ≤ Y + ℓ/2*max 2 H := rawTight r odd
  change A ≤ D + R
  by_contra bad
  have cost : (j+1)*(A+0) ≤ (j+1)*D + ℓ*#U + z*(Y-H) + j*(ℓ-1-j) :=
    (variableCost r j).cash wide
  let h := (R-y)/(ℓ/2)
  let low := if 2 ≤ h then h+1 else 0
  have size := r.size
  have pressure : h < max 2 H := by
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < ℓ/2)).mpr
    rw [Nat.mul_comm]
    have pos : 0 < ℓ/2 * max 2 H := Nat.mul_pos (by omega) (by omega)
    omega
  have ct : low ≤ H := by unfold low;split <;> omega
  have w := Nat.mul_le_mul_left z (show Y-H ≤ y-low by omega)
  have strict := Nat.mul_le_mul_left (j+1) (show D+(R+1) ≤ A+0 by omega)
  rw [Nat.mul_add] at strict
  change (decide (y + ℓ/2 * max 2 y ≤ R) ||
    decide (ℓ*#U + z*(y-low) + j*(ℓ-1-j) < (j+1)*(R+1))) = true at t
  simp only [Bool.or_eq_true,decide_eq_true_eq] at t
  have := Nat.mul_le_mul_left (ℓ/2) (max_le_max_left 2 cap)
  omega

def below (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (j : Nat) :=
  U.filter fun x => d G U x < j

theorem trim (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V)
    (ih : ∀ T ⊆ U, edges G T ≤ p #T)
    {t : Nat} (lo : #(below G U j) ≤ t) (hi : t ≤ #(below G U (j+1))) :
    edges G U + shortfall G U j ≤ p (#U-t) + j*t := by
  have sub : below G U j ⊆ below G U (j+1) :=
    filter_subset_filter _ (Subset.refl _) |>.trans (by
      intro x hx; exact mem_filter.mpr ⟨(mem_filter.mp hx).1,
        Nat.lt_succ_of_lt (mem_filter.mp hx).2⟩)
  obtain ⟨X,a,b,c⟩ := exists_subsuperset_card_eq sub lo hi
  have xu : X ⊆ U := b.trans (filter_subset ..)
  have r := ih (U \ X) sdiff_subset
  rw [card_sdiff_of_subset xu,c] at r
  have loss : (∑ x ∈ X, (j-d G U x)) = shortfall G U j := by
    apply sum_subset xu
    intro x hx out
    exact Nat.sub_eq_zero_of_le (le_of_not_gt fun h => out (a (mem_filter.mpr ⟨hx,h⟩)))
  have cost : (∑ x ∈ X, (d G U x + (j-d G U x))) = ∑ _ ∈ X, j := by
    apply sum_congr rfl
    intro x hx
    exact Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_filter.mp (b hx)).2)
  rw [sum_add_distrib,loss,sum_const,smul_eq_mul,c,Nat.mul_comm t j] at cost
  have eq : (∑ x ∈ X, d G U x) = 2*edges G X + ∑ x ∈ X, d G (U \ X) x := by
    simp only [split_d G xu,sum_add_distrib,hand]
  have := split_edges G xu
  omega
/-- Each pair records a contact cap and the next ceiling on the count
of deleted vertices. Degree ties allow every intermediate count. -/
def barrier (p : Nat → Nat) (ℓ m T : Nat) : List (Nat × Nat) → Nat → Nat → Bool
  | [], _, b => decide (b = 0)
  | (r,u)::rest, j, b =>
    allTo (testSite ℓ m j r) j &&
    allTo (fun t => decide (t < u) || decide (m < t) || decide (p (m-t) + j*t + r ≤ T)) (max u (b-1)) &&
    barrier p ℓ m T rest (j+1) u

theorem ladder (r : Rim G S C ℓ) (odd : ℓ%2=1) (wide : ℓ/2 ≤ j)
    (ih : ∀ U ⊆ S \ C, edges G U ≤ p #U) {b : Nat}
    (start : #(below G (S \ C) j) < b)
    {rows : List (Nat × Nat)} (ok : barrier p ℓ #(S \ C) T rows j b) :
    edges G (S \ C) + (∑ x ∈ S \ C, d G C x) ≤ T := by
  induction rows generalizing j b with
  | nil =>
    rw [barrier,decide_eq_true_eq] at ok
    omega
  | cons row rest ind =>
    obtain ⟨v,u⟩ := row
    rw [barrier,Bool.and_eq_true,Bool.and_eq_true] at ok
    by_cases step : #(below G (S \ C) (j+1)) < u
    · exact ind (by omega) step ok.2
    let t := max u #(below G (S \ C) j)
    have t0 : #(below G (S \ C) j) ≤ t := le_max_right ..
    have t1 : t ≤ #(below G (S \ C) (j+1)) := by
      apply max_le (le_of_not_gt step)
      apply card_le_card
      intro x hx
      obtain ⟨a,q⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨a,Nat.lt_succ_of_lt q⟩
    have cut := trim G _ ih t0 t1
    have pay := fee r odd wide ok.1.1
    have bound := extract ok.1.2 (show t ≤ max u (b-1) by unfold t;omega)
    have tm : t ≤ #(S \ C) := t1.trans (card_filter_le ..)
    simp only [Bool.or_eq_true,decide_eq_true_eq] at bound
    have := (show u ≤ t from le_max_left ..)
    omega

abbrev Scheme := List (Nat × Nat)

def gridTest (k ℓ n : Nat) (prev p : Nat → Nat) (rows : Scheme) : Bool :=
  if n < 2*k+1 then decide (pairs n ≤ p n) else
  let m := n-ℓ
  decide (prev n ≤ p n) && decide (thinCost ℓ ≤ p n) &&
  barrier p ℓ m (p n - thinCost ℓ) rows k (m+1) &&
  (decide (ℓ = 5) ||
    (decide (pairs ℓ + p (m-1) + ℓ + m ≤ p n + 1) &&
     allTo (fun u => decide (pairs ℓ + p u + 2*m ≤ p n + u)) m))

def gridStage (k ℓ : Nat) (prev p : Nat → Nat) (rows : Nat → Scheme) :=
  allTo (fun n => gridTest k ℓ n prev p (rows n)) (8*k+1)

def Truncated (G : SimpleGraph V) [DecidableRel G.Adj] (k ℓ : Nat) (q : Nat → Nat) :=
  ∀ S : Finset V, #S ≤ 8*k+1 → Tail G k ℓ S → SmallCap G k S → edges G S ≤ q #S

theorem gridStart (G : SimpleGraph V) [DecidableRel G.Adj] (lo : 5 ≤ k) (hi : k ≤ 7) :
    Truncated G k 3 (cutBase k) := fun _ size no bip => cutBound lo hi size no bip

theorem gridAdvance {q : Nat → Nat} {rows : Nat → Scheme}
    (earlier : Truncated G k (ℓ-2) q)
    (len : 5 ≤ ℓ) (up : ℓ ≤ 2*k-1) (odd : ℓ%2=1)
    (ok : gridStage k ℓ q p rows = true) : Truncated G k ℓ p := by
  intro S small no bip
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have row := extract ok small
    by_cases early : #S < 2*k+1
    · rw [gridTest,if_pos early,decide_eq_true_eq] at row
      exact (bound_edges G S).trans row
    rw [gridTest,if_neg early] at row
    simp only [Bool.and_eq_true,decide_eq_true_eq] at row
    obtain ⟨⟨⟨prev,cover⟩,bar⟩,nearTest⟩ := row
    by_cases has : Occurs G S ℓ
    case neg =>
      have prior : Tail G k (ℓ-2) S := by
        intro n lo hi parity
        by_cases nℓ : n = ℓ
        · exact nℓ.symm ▸ has
        exact no n (by omega) hi parity
      exact (earlier S small prior bip).trans prev
    obtain ⟨f,fi,fm,fe⟩ := has
    let C := univ.image f
    have card : #C = ℓ := by simp [C,card_image_of_injective _ fi]
    have sub : C ⊆ S := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact fm _
    have r : Rim G S C ℓ := ⟨by omega,card,sub,⟨f,fi,fun i =>
      mem_image_of_mem _ (mem_univ i),fe⟩,no _ le_rfl (by omega) (by omega)⟩
    have bound (X) (ht : X ⊆ S \ C) : edges G X ≤ p #X := by
      have ts := ht.trans (show S \ C ⊆ S from sdiff_subset)
      have order := card_le_card ht
      rw [card_sdiff_of_subset sub,card] at order
      exact ih X (Nine.Gap.Thin.strictCard ts (by omega)) ((card_le_card ts).trans small)
        (no.mono ts) (bip.mono ts)
    have eq : #S-ℓ = #(S \ C) := by rw [card_sdiff_of_subset sub,card]
    rw [eq] at bar nearTest
    by_cases thin : edges G C ≤ thinCost ℓ
    · have h := ladder r odd (by omega : ℓ/2 ≤ k) bound
        (Nat.lt_succ_of_le (card_filter_le ..)) bar
      rw [split_edges G (show S \ C ⊆ S from sdiff_subset),Finset.sdiff_sdiff_eq_self sub]
      omega
    have long : 6 ≤ ℓ := by
      by_contra h
      have f : ℓ = 5 := by omega
      have d := bound_edges G C
      rw [card,f] at d
      rw [f] at thin
      exact thin d
    have ne : ℓ ≠ 5 := by omega
    rw [thinCost,if_neg ne] at thin
    simp only [Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,ne,false_or] at nearTest
    rcases near (p:=p) r long (by omega) bound with e|⟨u,hu,d⟩
    · omega
    · have line := of_decide_eq_true (extract nearTest.2 hu)
      omega

#print axioms Erdos556.OddEarly.gridAdvance
end Erdos556.OddEarly
