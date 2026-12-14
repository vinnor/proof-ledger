import Erdos556.OddMidLowRound
import Erdos556.OddMidLowSeed
import Erdos556.OddEarlyLarge

/-! Restrict the optimization to sets of size at most 8k−7.
The first enlarged core is an admissible comparison, because the
second layer still has at most 6k vertices. There is no assumption
that a larger bipartite optimum has nonpositive gain. -/
namespace Erdos556.OddMidTruncate
open Finset SimpleGraph Six Levels OddGeneral OddSmall OddBlock OddEarly
open private Erdos556.OddMidLowRound.finish from Erdos556.OddMidLowRound
open private Erdos556.OddTeenGrowth.step Erdos556.OddTeenGrowth.outside from Erdos556.OddTeenGrowth
open private Erdos556.OddEarlyRound.peak Erdos556.OddEarlyRound.peak_le
  Erdos556.OddEarlyRound.price from Erdos556.OddEarlyRound

variable {m k : ℕ} {c : Coloring m} {g : Color}
theorem growth (hk : 4 ≤ k) (eq : m = 8*k+1)
    (avoid : ¬HasMonoCycle c (2*k+1))
    {B : Finset (Vertex m)} {s : Vertex m → Bool}
    (pos : B.Nonempty) (p : Low.Supply c g B s k (2*k-5))
    (best : ∀ T, #T ≤ 8*k-7 → ¬OddIn (c.colourGraph g) T →
      edges (c.colourGraph g) T + k*#B ≤ edges (c.colourGraph g) B + k*#T) :
    edges (c.colourGraph g) univ ≤ edges (c.colourGraph g) B +
      k * #(univ \ B) + OddMidLowRound.budget k #B := by
  let G := c.colourGraph g
  let A := Low.raise G B
  let C := Low.raise G A
  have ba : B ⊆ A := subset_union_left
  have ac : A ⊆ C := subset_union_left
  obtain ⟨_,r⟩ := p.grow (by omega) avoid
  obtain ⟨_,v⟩ := r.grow (by omega) avoid
  have bound : #C ≤ 6*k := v.cap hk (by omega) eq avoid
  have first : ∀ x ∈ univ \ A, d G B x ≤ 1 := by
    simpa only [univ_inter] using
      Erdos556.OddTeenGrowth.outside G (H:=univ) (show B ⊆ B from Subset.rfl)
  have second : ∀ x ∈ univ \ C, d G A x ≤ 1 := by
    simpa only [univ_inter] using
      Erdos556.OddTeenGrowth.outside G (H:=univ) (show A ⊆ A from Subset.rfl)
  have cut := Erdos556.OddTeenGrowth.step G ba ac (subset_univ _) first second
  have smallA : #A ≤ 8*k-7 := (card_le_card ac).trans (by omega)
  have bestA : edges G A + k*#B ≤ edges G B + k*#A := best A smallA r.bip.noOdd
  have one := card_sdiff_add_card_eq_card ba
  have two := card_sdiff_add_card_eq_card ac
  have u := card_sdiff_add_card_eq_card (subset_univ A)
  have w := card_sdiff_add_card_eq_card (subset_univ B)
  let U := univ \ A
  let a := #(A \ B)
  let t := 6*k-#B
  have exactU : #U = 2*k+1+t-a := by
    have size : #(univ : Finset (Vertex m)) = m := by simp
    unfold U t a
    omega
  have pay : edges G U + peelCost (2*k) ≤ pairs (2*k) + peelCost #U :=
    OddEarlyRound.adaptivePrice (g:=g) (by omega) avoid U
  have hi : a ≤ t := by unfold a t;omega
  have loss := Erdos556.OddEarlyRound.peak_le (Erdos556.OddEarlyRound.price k t) hi
  change pairs (2*k) + peelCost (2*k+1+t-a) + a*(t-a) -
    (peelCost (2*k) + (k-1)*(2*k+1+t-a)) ≤ Erdos556.OddEarlyRound.peak (Erdos556.OddEarlyRound.price k t) t at loss
  simp only [←exactU] at loss
  have cs := Nat.mul_le_mul_left a (show #(C \ A) ≤ t-a by unfold a t;omega)
  have e : (k-1)*#U + #U = k*#U := by
    rw [←Nat.succ_mul,show (k-1).succ = k by omega]
  have y := congrArg (fun n => k*n) u
  have z := congrArg (fun n => k*n) w
  rw [Nat.mul_add] at y z
  rw [OddMidLowRound.budget,if_neg (card_pos.mpr pos).ne']
  unfold U t a G at *
  omega

theorem ofEmpty (hk : 6 ≤ k) (up : k ≤ 7) (eq : m = 8*k+1)
    (avoid : ¬HasMonoCycle c (2*k+1))
    (base : ∀ g : Color,
      (∀ B : Finset (Vertex m), #B ≤ 8*k-7 → ¬OddIn (c.colourGraph g) B →
        edges (c.colourGraph g) B ≤ k*#B) →
      edges (c.colourGraph g) univ ≤ k*m + (if k=6 then 88 else 121)) : False := by
  apply Erdos556.OddMidLowRound.finish hk up eq avoid
  intro g
  let G := c.colourGraph g
  obtain ⟨B,free,st,order,short,best⟩ := bestShort G k
  obtain ⟨s,col⟩ := OddBip.bipOfNoOdd G free
  have r := supply67 hk up eq avoid st col short
  have cap := r.cap (by omega) (by omega) eq avoid
  refine ⟨B,s,r.bip,cap,order,?_,?_⟩
  · intro x hx y hy ne
    apply r.paths x hx y hy ne
    · split <;> omega
    · split <;> omega
    · split
      · rename_i e;exact iff_of_true e (by omega)
      · rename_i e;exact iff_of_false e (by omega)
  by_cases empty : B = ∅
  · subst B
    have zero : edges G ∅ = 0 := by simp [edges]
    have a := base g (by
      intro T small h
      have p := best T small h
      rw [zero,card_empty,Nat.mul_zero] at p
      simpa using p)
    unfold G at zero
    rw [zero,zero_add,sdiff_empty,card_empty,OddMidLowRound.budget,if_pos rfl]
    simpa using a
  exact growth (by omega) eq avoid (nonempty_iff_ne_empty.mpr empty) r best

#print axioms Erdos556.OddMidTruncate.growth
#print axioms Erdos556.OddMidTruncate.ofEmpty
end Erdos556.OddMidTruncate
