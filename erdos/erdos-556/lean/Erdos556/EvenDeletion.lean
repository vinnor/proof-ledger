import Erdos556.EvenCore

namespace Erdos556.EvenCore
open Finset SimpleGraph Six Levels
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {S C : Finset V} {T l : ℕ}

/-- The budget per vertex is T/6. -/
def tight (S : Finset V) (T : ℕ) : Prop :=
  S.Nonempty ∧ T * #S ≤ 6 * edges G S ∧
    ∀ U : Finset V, U ⊂ S → U.Nonempty → 6 * edges G U < T * #U

omit [DecidableEq V] in
lemma minimal (hs : S.Nonempty) (hd : T * #S ≤ 6 * edges G S) :
    ∃ U ⊆ S, tight G U T := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : ∃ U ⊂ S, U.Nonempty ∧ T * #U ≤ 6 * edges G U
    · obtain ⟨U,hu,ne,den⟩ := h
      obtain ⟨Y,hy,ht⟩ := ih U hu ne den
      exact ⟨Y,hy.trans hu.1,ht⟩
    exact ⟨S,Subset.rfl,hs,hd,fun U hu ne =>
      Nat.lt_of_not_ge (fun le => h ⟨U,hu,ne,le⟩)⟩

lemma tight_min (ht : tight G S T) (hT : 0 < T) (x : V) (hx : x ∈ S) :
    T < 6 * d G S x := by
  have hd := ht.2.1
  have hv : S \ {x} = S.erase x := sdiff_singleton_eq_erase x S
  have e := split_edges G (singleton_subset_iff.mpr hx)
  have one : edges G {x} = 0 := by
    have := bound_edges G {x}
    simpa [pairs] using this
  have de : d G (S.erase x) x ≤ d G S x := card_le_card (filter_subset_filter _ (erase_subset ..))
  rw [hv,one, sum_singleton] at e
  rw [← card_erase_add_one hx, Nat.mul_add, Nat.mul_one] at hd
  by_cases ne : (S.erase x).Nonempty
  · have := ht.2.2 _ (erase_ssubset hx) ne
    omega
  · have nil := not_nonempty_iff_eq_empty.mp ne
    simp [nil,edges,d,N] at e hd
    omega

lemma peel {U X : Finset V} (sub : X ⊆ U) :
    edges G U ≤ edges G (U \ X) + ∑ x ∈ X, d G U x := by
  rw [split_edges G sub]
  have sp : (∑ x ∈ X, d G U x) = ∑ x ∈ X, (d G X x + d G (U \ X) x) :=
    sum_congr rfl (fun x _ => split_d G sub x)
  rw [sp,sum_add_distrib,hand]
  omega

lemma raw_delete (neC : C.Nonempty) (ht : tight G S T) (sub : C ⊆ S)
    {X : Finset V} (xs : X ⊆ S \ C) :
    T * (#C + #X) ≤
      6 * (edges G C + (∑ x ∈ S \ C, d G C x) + (∑ x ∈ X, d G (S \ C) x)) := by
  let U := S \ C
  let Y := U \ X
  have e : edges G S = edges G U + edges G C + ∑ x ∈ U, d G C x := by
    have eq : (∑ x ∈ C, d G U x) = ∑ x ∈ U, d G C x := by
      simpa only [d,sum_const_nat,Nat.mul_one] using sum_cross_weighted G C U (fun _ => 1)
    rw [split_edges G sub,eq]
  have pe := peel G xs
  have hd := ht.2.1
  have card : #S = #Y + (#C + #X) := by
    have a : #U + #C = #S := card_sdiff_add_card_eq_card sub
    have b : #Y + #X = #U := card_sdiff_add_card_eq_card xs
    omega
  have := card_pos.mpr neC
  have ys : Y ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset.trans sdiff_subset,
    fun e' => by rw [e'] at card; omega⟩
  have dens : 6 * edges G Y ≤ T * #Y := by
    by_cases ne : Y.Nonempty
    · exact (ht.2.2 Y ys ne).le
    · simp [not_nonempty_iff_eq_empty.mp ne,edges]
  rw [card,Nat.mul_add] at hd
  unfold Y U at *; omega

def remove (T a b : ℕ) := 2 ≤ a ∧ 6*a ≤ T+6 ∧ 6*b < T
instance (T a b : ℕ) : Decidable (remove T a b) :=
  inferInstanceAs (Decidable (2 ≤ a ∧ 6*a ≤ T+6 ∧ 6*b < T))

lemma vertex (T l a b r : ℕ) (ha : a ≤ l) (hr : 2 ≤ a → b = r) :
    (T+6)*6*(a + if remove T a b then b else 0) ≤
      (if remove T a b then (T+6)*T else 0) +
      (if 1 ≤ a then (T+6)*6 else 0) + (if T+6 < 6*a then (T+6)*6*l else 0) +
      36*(a*(r+1)) := by
  by_cases h : remove T a b
  · have ⟨h1,h2,h3⟩ := h
    have k := Nat.mul_le_mul_left (T - 6*b) h2
    have m1 := Nat.sub_add_cancel h3.le
    have m2 := congrArg (fun s => s*(6*a)) m1
    have m3 := congrArg (fun s => s*(T+6)) m1
    rw [← hr h1,if_pos h,if_pos h]
    grind
  rw [if_neg h,if_neg h,Nat.add_zero]
  by_cases hi : T+6 < 6*a
  · rw [if_pos hi]
    simp only [Nat.add_zero]
    have := Nat.mul_le_mul_left ((T+6)*6) ha
    omega
  by_cases big : 2 ≤ a
  · have hb : T ≤ 6*b := Nat.le_of_not_gt (fun k => h ⟨big,by omega,k⟩)
    have m := Nat.mul_le_mul_left (6*a) (Nat.add_le_add_right hb 6)
    rw [← hr big]
    grind
  have aa : a = 0 ∨ a = 1 := by omega
  rcases aa with rfl | rfl <;> simp

lemma charge_delete (ht : tight G S T) (hl : 2 ≤ l) (he : l % 2 = 0)
    (hC : #C = l) (sub : C ⊆ S) (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    (hT : 3*(l+1) ≤ T+6) :
    (T+6)*T*l ≤ (T+6)*6*(pairs l + l + #((S \ C).filter (fun x => 1 ≤ d G C x))) +
      36*(l * #(S \ C)) := by
  let U := S \ C
  let a := d G C
  let b := d G U
  let r := d (retained G a) U
  let X := U.filter (fun x => remove T (a x) (b x))
  let E := U.filter (fun x => T+6 < 6*a x)
  let P := U.filter (fun x => 1 ≤ a x)
  have single : #E ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,h1⟩ := mem_filter.mp hx
    obtain ⟨hy,h2⟩ := mem_filter.mp hy
    by_contra xy
    have cap := pair_cap G hl hC sub cycle avoid x hx y hy xy
    unfold a at *; omega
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
  have del := raw_delete G (card_pos.mp (by omega)) ht sub (X:=X) (filter_subset ..)
  rw [hC] at del
  have raw := Nat.mul_le_mul_left (T+6) del
  have ec := bound_edges G C
  rw [hC] at ec
  have bc := Nat.mul_le_mul_left ((T+6)*6) ec
  have ch : (∑ x ∈ U, a x * (r x+1)) ≤ l * #U := charge G hl he hC sub cycle avoid
  change (T+6)*T*l ≤ (T+6)*6*(pairs l + l + #P) + 36*(l * #U)
  change (T+6) * (T * (l + #X)) ≤
    (T+6)*(6*(edges G C + (∑ x ∈ U, a x) + (∑ x ∈ X, b x))) at raw
  grind

lemma positive_saving (ht : tight G S T) (hT : 0 < T) (hn : #S ≤ T+1)
    (hl : 2 ≤ l) (he : l % 2 = 0)
    (hC : #C = l) (sub : C ⊆ S) (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2)) :
    6 * #((S \ C).filter (fun x => 1 ≤ d G C x)) + T + 6 ≤ 6 * (T + 1 + l) := by
  let U := S \ C
  let P := U.filter (fun x => 1 ≤ d G C x)
  have ps : P ⊆ U := filter_subset ..
  have card : #U + l = #S := by rw [← hC]; exact card_sdiff_add_card_eq_card sub
  have cP : #(U \ P) + #P = #U := card_sdiff_add_card_eq_card ps
  change 6 * #P + T + 6 ≤ _
  by_cases ne : P.Nonempty
  · have pos := card_pos.mpr ne
    have eq : (C ∪ P) \ C = P := by
      ext x
      have sep : x ∈ P → x ∉ C := fun hx => (mem_sdiff.mp (ps hx)).2
      simp; grind
    have av : ¬ Occurs G (C ∪ P) (l+2) := by
      rintro ⟨f,fi,fm,fa⟩
      exact avoid ⟨f, fi, fun i => union_subset sub (ps.trans sdiff_subset) (fm i), fa⟩
    have ch := charge G hl he hC (subset_union_left (s₁:=C) (s₂:=P)) cycle av
    rw [eq] at ch
    by_contra bad
    have low : (∑ _x ∈ P, (l+1)) ≤ ∑ x ∈ P,
        d G C x * (d (retained G (d G C)) P x + 1) := by
      apply sum_le_sum
      intro x hx
      have a := (mem_filter.mp hx).2
      have b := tight_min G ht hT x (mem_sdiff.mp (ps hx)).1
      have sp : d G S x = d G C x + d G P x + d G (U \ P) x := by
        rw [split_d G sub, Nat.add_assoc, ← split_d G ps]
      have ll : d G C x ≤ l := (card_le_card (filter_subset ..)).trans hC.le
      have mm : d G (U \ P) x ≤ #(U \ P) := card_le_card (filter_subset ..)
      have rr : d (retained G (d G C)) P x = d G P x := by
        change #(N (retained G (d G C)) P x) = #(N G P x); congr 1
        ext y
        simp only [N,mem_filter]
        change (y ∈ P ∧ G.Adj x y ∧ 2 ≤ d G C x + d G C y) ↔ _
        refine ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,?_⟩⟩
        have yy : 1 ≤ d G C y := (mem_filter.mp h.1).2
        omega
      rw [rr]
      exact Nat.le_trans (show l+1 ≤ d G P x + 1 by omega) (Nat.le_mul_of_pos_left _ a)
    rw [sum_const,smul_eq_mul,Nat.mul_add, Nat.mul_one,Nat.mul_comm] at low
    omega
  · have z := not_nonempty_iff_eq_empty.mp ne
    rw [z,card_empty]; omega

#print axioms Erdos556.EvenCore.charge_delete
#print axioms Erdos556.EvenCore.positive_saving
end Erdos556.EvenCore
