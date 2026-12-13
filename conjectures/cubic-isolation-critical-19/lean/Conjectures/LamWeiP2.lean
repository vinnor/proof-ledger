import Conjectures.TotalDomination
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Order.Lattice.Nat

set_option autoImplicit false

open SimpleGraph

/-!
# Lam–Wei (2007) Section 2: Lemmas 2, 4(ii), 5, and 6

This module formalizes Condition (1) (`SatisfiesLW`), Lam–Wei Lemma 2 (adding an edge between
distance-2 vertices), Lemma 4(ii) (4-cycle reduction), and the combined Lemma 5 & Lemma 6
structural reduction theorem (`lam_wei_lemma6`) for edge-minimal `SatisfiesLW` graphs containing
an adjacent pair of degree-2 vertices.
-/

/-! ## 1. Condition (1) and Basic Degree/Neighborhood Helpers -/

/-- Lam–Wei Condition (1): minimum degree at least 2 and no `P₃` of degree-2 vertices. -/
def SatisfiesLW {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  (∀ v : V, 2 ≤ G.degree v) ∧
  (∀ v : V, G.degree v = 2 →
    ∀ u w : V, G.Adj v u → G.Adj v w → G.degree u = 2 → G.degree w = 2 → u = w)

/-- Abbreviation for the existence of a valid Lam–Wei reduction `(Q, G')`. -/
def HasLWReduction {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Prop :=
  ∃ (Q : Finset V) (G' : SimpleGraph {v : V // v ∉ Q}) (_ : DecidableRel G'.Adj),
    Q.Nonempty ∧
    (∀ v, 2 ≤ G'.degree v) ∧
    (∀ v, G'.degree v = 2 →
      ∀ u w, G'.Adj v u → G'.Adj v w → G'.degree u = 2 → G'.degree w = 2 → u = w) ∧
    2 * totalDominationNumber G ≤ 2 * totalDominationNumber G' + Q.card

lemma hasNoIsolated_of_satisfiesLW {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : SatisfiesLW G) : HasNoIsolated G :=
  hasNoIsolated_of_two_le_degree h.1

lemma exists_other_neighbor_of_deg_ge_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {v a : V} (hdeg : 2 ≤ G.degree v) :
    ∃ b : V, G.Adj v b ∧ b ≠ a := by
  have hgt : 1 < (G.neighborFinset v).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
  obtain ⟨b, hb, hne⟩ := Finset.exists_mem_ne hgt a
  exact ⟨b, (SimpleGraph.mem_neighborFinset G v b).mp hb, hne⟩

private lemma neighborFinset_eq_pair_of_deg_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {v a b : V} (hdeg : G.degree v = 2) (hab : a ≠ b) (ha : G.Adj v a) (hb : G.Adj v b) :
    G.neighborFinset v = {a, b} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [SimpleGraph.mem_neighborFinset]
    rcases hx with rfl | rfl <;> assumption
  · rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg, Finset.card_pair hab]

lemma adj_iff_of_deg_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {v a b : V} (hdeg : G.degree v = 2) (hab : a ≠ b) (ha : G.Adj v a) (hb : G.Adj v b) (x : V) :
    G.Adj v x ↔ x = a ∨ x = b := by
  have h := neighborFinset_eq_pair_of_deg_two hdeg hab ha hb
  rw [← SimpleGraph.mem_neighborFinset, h]
  simp

lemma adj_eq_of_deg_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {v a x : V} (hdeg : G.degree v = 1) (ha : G.Adj v a) (hx : G.Adj v x) :
    x = a := by
  have hsub : ({a} : Finset V) ⊆ G.neighborFinset v := by
    intro y hy
    rw [Finset.mem_singleton] at hy
    rw [hy, SimpleGraph.mem_neighborFinset]
    exact ha
  have heq : ({a} : Finset V) = G.neighborFinset v := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg, Finset.card_singleton]
  have hmem : x ∈ ({a} : Finset V) := by
    rw [heq, SimpleGraph.mem_neighborFinset]; exact hx
  simpa using hmem

lemma exists_third_neighbor_of_deg_ge_three {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {v a b : V} (hdeg : 3 ≤ G.degree v) :
    ∃ c : V, G.Adj v c ∧ c ≠ a ∧ c ≠ b := by
  have hpos : 0 < ((G.neighborFinset v) \ {a, b}).card := by
    have h1 : (G.neighborFinset v).card ≤ ((G.neighborFinset v) \ {a, b}).card + ({a, b} : Finset V).card :=
      Finset.card_le_card_sdiff_add_card
    have h2 : ({a, b} : Finset V).card ≤ 2 := Finset.card_le_two
    rw [SimpleGraph.card_neighborFinset_eq_degree] at h1
    omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
    Finset.mem_singleton, not_or] at hc
  exact ⟨c, hc.1, hc.2.1, hc.2.2⟩

lemma exists_fourth_neighbor_of_deg_ge_four {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {v a b c : V} (hdeg : 4 ≤ G.degree v) :
    ∃ d : V, G.Adj v d ∧ d ≠ a ∧ d ≠ b ∧ d ≠ c := by
  have hpos : 0 < ((G.neighborFinset v) \ {a, b, c}).card := by
    have h1 : (G.neighborFinset v).card ≤ ((G.neighborFinset v) \ {a, b, c}).card + ({a, b, c} : Finset V).card :=
      Finset.card_le_card_sdiff_add_card
    have h2 : ({a, b, c} : Finset V).card ≤ 3 := by
      calc ({a, b, c} : Finset V).card ≤ ({b, c} : Finset V).card + 1 := Finset.card_insert_le _ _
        _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1
    rw [SimpleGraph.card_neighborFinset_eq_degree] at h1
    omega
  obtain ⟨d, hd⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
    Finset.mem_singleton, not_or] at hd
  exact ⟨d, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2⟩

lemma deg_ge_three_of_adj_p2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hLW : SatisfiesLW G)
    {x₁ x₂ u : V} (h12 : G.Adj x₁ x₂) (hd1 : G.degree x₁ = 2) (hd2 : G.degree x₂ = 2)
    (hu : G.Adj x₁ u) (hne : u ≠ x₂) :
    3 ≤ G.degree u := by
  have hge := hLW.1 u
  by_contra hlt
  have hdu : G.degree u = 2 := by omega
  exact hne (hLW.2 x₁ hd1 u x₂ hu h12 hdu hd2)

/-! ## 2. Edge Addition and Lam–Wei Lemma 2 -/

/-- Add the single edge `{x₁, x₂}` to `G`. -/
def addEdge {V : Type*} (G : SimpleGraph V) (x₁ x₂ : V) : SimpleGraph V :=
  G ⊔ SimpleGraph.fromEdgeSet {s(x₁, x₂)}

lemma addEdge_adj {V : Type*} (G : SimpleGraph V) (x₁ x₂ a b : V) :
    (addEdge G x₁ x₂).Adj a b ↔ G.Adj a b ∨ (a ≠ b ∧ ((a = x₁ ∧ b = x₂) ∨ (a = x₂ ∧ b = x₁))) := by
  simp only [addEdge, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff,
    Sym2.eq_iff]
  tauto

instance instDecidableRelAddEdge {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x₁ x₂ : V) :
    DecidableRel (addEdge G x₁ x₂).Adj := fun a b =>
  decidable_of_iff (G.Adj a b ∨ (a ≠ b ∧ ((a = x₁ ∧ b = x₂) ∨ (a = x₂ ∧ b = x₁))))
    (addEdge_adj G x₁ x₂ a b).symm

lemma le_addEdge {V : Type*} (G : SimpleGraph V) (x₁ x₂ : V) : G ≤ addEdge G x₁ x₂ :=
  le_sup_left

lemma addEdge_neighborFinset_left {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x₁ x₂ : V} (hne : x₁ ≠ x₂) :
    (addEdge G x₁ x₂).neighborFinset x₁ = insert x₂ (G.neighborFinset x₁) := by
  ext y
  simp only [SimpleGraph.mem_neighborFinset, addEdge_adj, Finset.mem_insert]
  constructor
  · rintro (h | ⟨_, ⟨_, rfl⟩ | ⟨h12, _⟩⟩)
    · exact Or.inr h
    · exact Or.inl rfl
    · exact (hne h12).elim
  · rintro (rfl | h)
    · exact Or.inr ⟨hne, Or.inl ⟨trivial, rfl⟩⟩
    · exact Or.inl h

lemma addEdge_neighborFinset_right {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x₁ x₂ : V} (hne : x₁ ≠ x₂) :
    (addEdge G x₁ x₂).neighborFinset x₂ = insert x₁ (G.neighborFinset x₂) := by
  ext y
  simp only [SimpleGraph.mem_neighborFinset, addEdge_adj, Finset.mem_insert]
  constructor
  · rintro (h | ⟨_, ⟨h21, _⟩ | ⟨_, rfl⟩⟩)
    · exact Or.inr h
    · exact (hne h21.symm).elim
    · exact Or.inl rfl
  · rintro (rfl | h)
    · exact Or.inr ⟨hne.symm, Or.inr ⟨trivial, rfl⟩⟩
    · exact Or.inl h

lemma addEdge_neighborFinset_other {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x₁ x₂ v : V} (hv1 : v ≠ x₁) (hv2 : v ≠ x₂) :
    (addEdge G x₁ x₂).neighborFinset v = G.neighborFinset v := by
  ext y
  simp only [SimpleGraph.mem_neighborFinset, addEdge_adj]
  constructor
  · rintro (h | ⟨_, ⟨h1, _⟩ | ⟨h2, _⟩⟩)
    · exact h
    · exact (hv1 h1).elim
    · exact (hv2 h2).elim
  · exact Or.inl

lemma addEdge_degree_left {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x₁ x₂ : V} (hne : x₁ ≠ x₂) (hnadj : ¬ G.Adj x₁ x₂) :
    (addEdge G x₁ x₂).degree x₁ = G.degree x₁ + 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, addEdge_neighborFinset_left G hne,
    Finset.card_insert_of_notMem, SimpleGraph.card_neighborFinset_eq_degree]
  rw [SimpleGraph.mem_neighborFinset]
  exact hnadj

lemma addEdge_degree_right {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x₁ x₂ : V} (hne : x₁ ≠ x₂) (hnadj : ¬ G.Adj x₁ x₂) :
    (addEdge G x₁ x₂).degree x₂ = G.degree x₂ + 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, addEdge_neighborFinset_right G hne,
    Finset.card_insert_of_notMem, SimpleGraph.card_neighborFinset_eq_degree]
  rw [SimpleGraph.mem_neighborFinset]
  exact fun h => hnadj h.symm

lemma addEdge_degree_other {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x₁ x₂ v : V} (hv1 : v ≠ x₁) (hv2 : v ≠ x₂) :
    (addEdge G x₁ x₂).degree v = G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, addEdge_neighborFinset_other G hv1 hv2,
    SimpleGraph.card_neighborFinset_eq_degree]

/-- **Lam–Wei Lemma 2(i)-(ii):**
If `T` is a TDS of `G' = addEdge G x₁ x₂` and either `T` contains a common `G`-neighbor of `x₁, x₂`
or `x₁ ∉ T ∧ x₂ ∉ T`, then `T` is already a TDS of `G`. -/
lemma isTotalDominatingSet_of_addEdge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {x₁ x₂ : V} {T : Finset V}
    (hT : IsTotalDominatingSet (addEdge G x₁ x₂) T)
    (hcond : (∃ v ∈ T, G.Adj v x₁ ∧ G.Adj v x₂) ∨ (x₁ ∉ T ∧ x₂ ∉ T)) :
    IsTotalDominatingSet G T := by
  intro w
  obtain ⟨u, huT, hadj⟩ := hT w
  rw [addEdge_adj] at hadj
  rcases hadj with hG | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact ⟨u, huT, hG⟩
  · rcases hcond with ⟨v, hvT, _, hv2⟩ | ⟨h1, _⟩
    · exact ⟨v, hvT, hv2⟩
    · exact (h1 huT).elim
  · rcases hcond with ⟨v, hvT, hv1, _⟩ | ⟨_, h2⟩
    · exact ⟨v, hvT, hv1⟩
    · exact (h2 huT).elim

/-- **Lam–Wei Lemma 2(iii):**
If `G' = addEdge G x₁ x₂` where `x₁ ≠ x₂`, `¬ G.Adj x₁ x₂`, `v` is a common `G`-neighbor of
`x₁, x₂`, `G'.degree x₁ = 2`, and `T` is a TDS of `G'` with `x₁ ∈ T`, then there is a TDS `T'`
of `G` with `T'.card ≤ T.card`. -/
lemma exists_tds_of_addEdge_of_deg_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {x₁ x₂ v : V} (hne : x₁ ≠ x₂) (hnadj : ¬ G.Adj x₁ x₂)
    (hv1 : G.Adj v x₁) (hv2 : G.Adj v x₂)
    (hdeg1 : (addEdge G x₁ x₂).degree x₁ = 2)
    {T : Finset V} (hT : IsTotalDominatingSet (addEdge G x₁ x₂) T) (hx1 : x₁ ∈ T) :
    ∃ T' : Finset V, IsTotalDominatingSet G T' ∧ T'.card ≤ T.card := by
  have hv_ne2 : v ≠ x₂ := G.ne_of_adj hv2
  have hadj1v : (addEdge G x₁ x₂).Adj x₁ v := (addEdge_adj G x₁ x₂ x₁ v).mpr (Or.inl hv1.symm)
  have hadj12 : (addEdge G x₁ x₂).Adj x₁ x₂ :=
    (addEdge_adj G x₁ x₂ x₁ x₂).mpr (Or.inr ⟨hne, Or.inl ⟨rfl, rfl⟩⟩)
  have hN1 : ∀ y : V, (addEdge G x₁ x₂).Adj x₁ y ↔ y = v ∨ y = x₂ :=
    adj_iff_of_deg_two hdeg1 hv_ne2 hadj1v hadj12
  by_cases hx2 : x₂ ∈ T
  · refine ⟨insert v (T.erase x₁), ?_, ?_⟩
    · intro w
      by_cases hw1 : w = x₁
      · subst hw1; exact ⟨v, Finset.mem_insert_self v _, hv1⟩
      · by_cases hw2 : w = x₂
        · subst hw2; exact ⟨v, Finset.mem_insert_self v _, hv2⟩
        · by_cases hwv : w = v
          · subst hwv
            exact ⟨x₂, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hx2⟩), hv2.symm⟩
          · obtain ⟨u, huT, hadj⟩ := hT w
            have hu1 : u ≠ x₁ := by
              intro h
              subst h
              rcases (hN1 w).mp hadj with rfl | rfl
              · exact hwv rfl
              · exact hw2 rfl
            rw [addEdge_adj] at hadj
            rcases hadj with hG | ⟨_, ⟨hux1, _⟩ | ⟨_, hwx1⟩⟩
            · exact ⟨u, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hu1, huT⟩), hG⟩
            · exact (hu1 hux1).elim
            · exact (hw1 hwx1).elim
    · calc (insert v (T.erase x₁)).card ≤ (T.erase x₁).card + 1 := Finset.card_insert_le _ _
        _ = T.card := by rw [Finset.card_erase_of_mem hx1]; have := Finset.card_pos.mpr ⟨x₁, hx1⟩; omega
  · obtain ⟨u, huT, hadj⟩ := hT x₁
    rcases (hN1 u).mp hadj.symm with rfl | rfl
    · exact ⟨T, isTotalDominatingSet_of_addEdge hT (Or.inl ⟨u, huT, hv1, hv2⟩), le_rfl⟩
    · exact (hx2 huT).elim

/-- **Lam–Wei Lemma 2(iv):**
If `x₁ ≠ x₂`, `¬ G.Adj x₁ x₂`, `v` is a common `G`-neighbor of `x₁, x₂`, `HasNoIsolated G`,
and `(addEdge G x₁ x₂).degree x₁ = 2 ∧ (addEdge G x₁ x₂).degree x₂ = 2`, then
`totalDominationNumber G = totalDominationNumber (addEdge G x₁ x₂)`. -/
theorem totalDominationNumber_addEdge_eq_of_deg_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {x₁ x₂ v : V} (hne : x₁ ≠ x₂) (hnadj : ¬ G.Adj x₁ x₂)
    (hv1 : G.Adj v x₁) (hv2 : G.Adj v x₂)
    (hdeg1 : (addEdge G x₁ x₂).degree x₁ = 2)
    (hdeg2 : (addEdge G x₁ x₂).degree x₂ = 2)
    (hiso : HasNoIsolated G) :
    totalDominationNumber G = totalDominationNumber (addEdge G x₁ x₂) := by
  apply le_antisymm
  · have hiso' : HasNoIsolated (addEdge G x₁ x₂) := hasNoIsolated_mono (le_addEdge G x₁ x₂) hiso
    obtain ⟨T, hcard, hT⟩ := exists_totalDominationNumber_card_eq hiso'
    rw [← hcard]
    by_cases hx1 : x₁ ∈ T
    · obtain ⟨T', hT', hle⟩ :=
        exists_tds_of_addEdge_of_deg_two hne hnadj hv1 hv2 hdeg1 hT hx1
      exact (totalDominationNumber_le hT').trans hle
    · by_cases hx2 : x₂ ∈ T
      · have hcomm : addEdge G x₁ x₂ = addEdge G x₂ x₁ := by
          ext a b; simp only [addEdge_adj]; tauto
        rw [hcomm] at hT
        have hdeg2' : (addEdge G x₂ x₁).degree x₂ = 2 := by
          rw [addEdge_degree_left G hne.symm (fun h => hnadj h.symm)]
          rw [addEdge_degree_right G hne hnadj] at hdeg2
          exact hdeg2
        obtain ⟨T', hT', hle⟩ :=
          exists_tds_of_addEdge_of_deg_two hne.symm (fun h => hnadj h.symm) hv2 hv1 hdeg2' hT hx2
        exact (totalDominationNumber_le hT').trans hle
      · exact totalDominationNumber_le (isTotalDominatingSet_of_addEdge hT (Or.inr ⟨hx1, hx2⟩))
  · exact totalDominationNumber_anti (le_addEdge G x₁ x₂) hiso

/-! ## 3. Lam–Wei Lemma 4(ii) (4-Cycle Reduction) -/

/-- **Lam–Wei Lemma 4(ii) (TDS lifting form):**
For a 4-cycle `x₁ - x₂ - x₃ - x₄ - x₁` with `P = {x₁, x₂, x₃, x₄}`, deleting `P` and adding
any edges inside `N_{G-P}(x₁) ∪ N_{G-P}(x₄)` lifts every TDS `D'` of `G'` to the TDS
`D'.map Subtype.val ∪ {x₁, x₄}` of `G`. -/
lemma isTotalDominatingSet_of_fourCycleReduction {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {x₁ x₂ x₃ x₄ : V}
    (h12 : G.Adj x₁ x₂) (h34 : G.Adj x₃ x₄) (h14 : G.Adj x₁ x₄)
    {G' : SimpleGraph {v : V // v ∉ ({x₁, x₂, x₃, x₄} : Finset V)}}
    (hnew : ∀ a b, G'.Adj a b →
      G.Adj a.1 b.1 ∨ ((G.Adj x₁ a.1 ∨ G.Adj x₄ a.1) ∧ (G.Adj x₁ b.1 ∨ G.Adj x₄ b.1)))
    {D' : Finset {v : V // v ∉ ({x₁, x₂, x₃, x₄} : Finset V)}}
    (hD' : IsTotalDominatingSet G' D') :
    IsTotalDominatingSet G (D'.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ {x₁, x₄}) := by
  let P : Finset V := {x₁, x₂, x₃, x₄}
  intro v
  by_cases hv : v ∈ P
  · simp only [P, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact ⟨x₄, Finset.mem_union_right _ (by simp), h14.symm⟩
    · exact ⟨x₁, Finset.mem_union_right _ (by simp), h12⟩
    · exact ⟨x₄, Finset.mem_union_right _ (by simp), h34.symm⟩
    · exact ⟨x₁, Finset.mem_union_right _ (by simp), h14⟩
  · obtain ⟨u', hu', hadj'⟩ := hD' ⟨v, hv⟩
    rcases hnew u' ⟨v, hv⟩ hadj' with hG | ⟨_, h1v | h4v⟩
    · exact ⟨u'.1, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨u', hu', rfl⟩), hG⟩
    · exact ⟨x₁, Finset.mem_union_right _ (by simp), h1v⟩
    · exact ⟨x₄, Finset.mem_union_right _ (by simp), h4v⟩

/-- **Lam–Wei Lemma 4(ii) (`totalDominationNumber` form):**
`totalDominationNumber G ≤ totalDominationNumber G' + 2`. -/
theorem totalDominationNumber_le_of_fourCycleReduction {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {x₁ x₂ x₃ x₄ : V}
    (h12 : G.Adj x₁ x₂) (h34 : G.Adj x₃ x₄) (h14 : G.Adj x₁ x₄)
    {G' : SimpleGraph {v : V // v ∉ ({x₁, x₂, x₃, x₄} : Finset V)}}
    (hnew : ∀ a b, G'.Adj a b →
      G.Adj a.1 b.1 ∨ ((G.Adj x₁ a.1 ∨ G.Adj x₄ a.1) ∧ (G.Adj x₁ b.1 ∨ G.Adj x₄ b.1)))
    (hiso' : HasNoIsolated G') :
    totalDominationNumber G ≤ totalDominationNumber G' + 2 := by
  obtain ⟨D', hcard', hD'⟩ := exists_totalDominationNumber_card_eq hiso'
  have hD := isTotalDominatingSet_of_fourCycleReduction h12 h34 h14 hnew hD'
  calc totalDominationNumber G
      ≤ (D'.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ {x₁, x₄}).card := totalDominationNumber_le hD
    _ ≤ (D'.map ⟨Subtype.val, Subtype.val_injective⟩).card + ({x₁, x₄} : Finset V).card :=
        Finset.card_union_le _ _
    _ ≤ D'.card + 2 := by
        rw [Finset.card_map]
        exact Nat.add_le_add_left Finset.card_le_two _
    _ = totalDominationNumber G' + 2 := by rw [hcard']

/-! ## 4. Induced Subgraph Deletion, Edge-Addition Constructors, and General Reduction Helpers -/

/-- Induced subgraph on `{v : V // v ∉ Q}`. -/
def delGraph {V : Type*} [DecidableEq V] (G : SimpleGraph V) (Q : Finset V) :
    SimpleGraph {v : V // v ∉ Q} where
  Adj a b := G.Adj a.1 b.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun a h => G.loopless.irrefl a.1 h⟩

instance instDecidableRelDelGraph {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V) :
    DecidableRel (delGraph G Q).Adj := fun a b =>
  inferInstanceAs (Decidable (G.Adj a.1 b.1))

lemma delGraph_neighborFinset_map {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V) (a : {v : V // v ∉ Q}) :
    ((delGraph G Q).neighborFinset a).map ⟨Subtype.val, Subtype.val_injective⟩ =
      (G.neighborFinset a.1) \ Q := by
  ext x
  simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, Function.Embedding.coeFn_mk,
    Finset.mem_sdiff]
  constructor
  · rintro ⟨b, hab, rfl⟩
    exact ⟨hab, b.2⟩
  · rintro ⟨hax, hxQ⟩
    exact ⟨⟨x, hxQ⟩, hax, rfl⟩

lemma delGraph_degree_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V) (a : {v : V // v ∉ Q}) :
    (delGraph G Q).degree a = ((G.neighborFinset a.1) \ Q).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, delGraph_neighborFinset_map]

lemma delGraph_degree_eq_of_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V) (a : {v : V // v ∉ Q})
    (hdisj : ∀ x ∈ Q, ¬ G.Adj a.1 x) :
    (delGraph G Q).degree a = G.degree a.1 := by
  rw [delGraph_degree_eq, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext x
  simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, and_iff_left_iff_imp]
  intro hax hxQ
  exact hdisj x hxQ hax

lemma delGraph_degree_eq_sub_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V) (a : {v : V // v ∉ Q})
    {x : V} (hxQ : x ∈ Q) (hax : G.Adj a.1 x)
    (huniq : ∀ y ∈ Q, G.Adj a.1 y → y = x) :
    (delGraph G Q).degree a = G.degree a.1 - 1 := by
  rw [delGraph_degree_eq, ← SimpleGraph.card_neighborFinset_eq_degree]
  have heq : (G.neighborFinset a.1) \ Q = (G.neighborFinset a.1).erase x := by
    ext y
    simp only [Finset.mem_sdiff, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨hay, hyQ⟩
      exact ⟨fun h => hyQ (h ▸ hxQ), hay⟩
    · rintro ⟨hne, hay⟩
      exact ⟨hay, fun hyQ => hne (huniq y hyQ hay)⟩
  rw [heq, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G a.1 x).mpr hax)]

lemma delGraph_degree_eq_sub_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V) (a : {v : V // v ∉ Q})
    {x y : V} (hxy : x ≠ y) (hxQ : x ∈ Q) (hyQ : y ∈ Q)
    (hax : G.Adj a.1 x) (hay : G.Adj a.1 y)
    (huniq : ∀ z ∈ Q, G.Adj a.1 z → z = x ∨ z = y) :
    (delGraph G Q).degree a = G.degree a.1 - 2 := by
  rw [delGraph_degree_eq, ← SimpleGraph.card_neighborFinset_eq_degree]
  have heq : (G.neighborFinset a.1) \ Q = ((G.neighborFinset a.1).erase x).erase y := by
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨haz, hzQ⟩
      exact ⟨fun h => hzQ (h ▸ hyQ), fun h => hzQ (h ▸ hxQ), haz⟩
    · rintro ⟨hzy, hzx, haz⟩
      exact ⟨haz, fun hzQ => (huniq z hzQ haz).elim hzx hzy⟩
  rw [heq, Finset.card_erase_of_mem, Finset.card_erase_of_mem]
  · omega
  · exact (SimpleGraph.mem_neighborFinset G a.1 x).mpr hax
  · exact Finset.mem_erase.mpr ⟨hxy.symm, (SimpleGraph.mem_neighborFinset G a.1 y).mpr hay⟩

/-- Add all missing edges inside a set `S` on `{v : V // v ∉ Q}`. -/
def delAddClique {V : Type*} [DecidableEq V] (G : SimpleGraph V) (Q S : Finset V) :
    SimpleGraph {v : V // v ∉ Q} where
  Adj a b := G.Adj a.1 b.1 ∨ (a.1 ≠ b.1 ∧ a.1 ∈ S ∧ b.1 ∈ S)
  symm := ⟨fun _ _ h => by
    rcases h with hG | ⟨hne, ha, hb⟩
    · exact Or.inl hG.symm
    · exact Or.inr ⟨hne.symm, hb, ha⟩⟩
  loopless := ⟨fun a h => by
    rcases h with hG | ⟨hne, _, _⟩
    · exact G.loopless.irrefl a.1 hG
    · exact hne rfl⟩

instance instDecidableRelDelAddClique {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Q S : Finset V) :
    DecidableRel (delAddClique G Q S).Adj := fun a b =>
  inferInstanceAs (Decidable (G.Adj a.1 b.1 ∨ (a.1 ≠ b.1 ∧ a.1 ∈ S ∧ b.1 ∈ S)))

/-- Add all missing edges between `A` and `B` on `{v : V // v ∉ Q}`. -/
def delAddBipartite {V : Type*} [DecidableEq V] (G : SimpleGraph V) (Q A B : Finset V) :
    SimpleGraph {v : V // v ∉ Q} where
  Adj a b := G.Adj a.1 b.1 ∨ (a.1 ≠ b.1 ∧ ((a.1 ∈ A ∧ b.1 ∈ B) ∨ (a.1 ∈ B ∧ b.1 ∈ A)))
  symm := ⟨fun _ _ h => by
    rcases h with hG | ⟨hne, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
    · exact Or.inl hG.symm
    · exact Or.inr ⟨hne.symm, Or.inr ⟨hb, ha⟩⟩
    · exact Or.inr ⟨hne.symm, Or.inl ⟨hb, ha⟩⟩⟩
  loopless := ⟨fun a h => by
    rcases h with hG | ⟨hne, _⟩
    · exact G.loopless.irrefl a.1 hG
    · exact hne rfl⟩

instance instDecidableRelDelAddBipartite {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Q A B : Finset V) :
    DecidableRel (delAddBipartite G Q A B).Adj := fun a b =>
  inferInstanceAs (Decidable (G.Adj a.1 b.1 ∨ (a.1 ≠ b.1 ∧ ((a.1 ∈ A ∧ b.1 ∈ B) ∨ (a.1 ∈ B ∧ b.1 ∈ A)))))

/-- Helper: if `G'` on `{v // v ∉ Q}` satisfies `SatisfiesLW G'` and every TDS `T` of `G'`
yields a TDS `D` of `G` with `2 * D.card ≤ 2 * T.card + Q.card`, then `HasLWReduction G`. -/
lemma hasLWReduction_of_lift {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {Q : Finset V}
    (G' : SimpleGraph {v : V // v ∉ Q}) [DecidableRel G'.Adj]
    (hQ : Q.Nonempty) (hLW' : SatisfiesLW G')
    (hlift : ∀ T : Finset {v : V // v ∉ Q}, IsTotalDominatingSet G' T →
      ∃ D : Finset V, IsTotalDominatingSet G D ∧ 2 * D.card ≤ 2 * T.card + Q.card) :
    HasLWReduction G := by
  refine ⟨Q, G', inferInstance, hQ, hLW'.1, hLW'.2, ?_⟩
  obtain ⟨T, hcard, hT⟩ := exists_totalDominationNumber_card_eq (hasNoIsolated_of_satisfiesLW hLW')
  obtain ⟨D, hD, hle⟩ := hlift T hT
  calc 2 * totalDominationNumber G
      ≤ 2 * D.card := Nat.mul_le_mul_left 2 (totalDominationNumber_le hD)
    _ ≤ 2 * T.card + Q.card := hle
    _ = 2 * totalDominationNumber G' + Q.card := by rw [hcard]

/-- Helper: `reduce_of_delGraph` — when `delGraph G Q` already satisfies `SatisfiesLW` and
`D₀` dominates `Q` with `2 * D₀.card ≤ Q.card`. -/
lemma reduce_of_delGraph {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {Q D₀ : Finset V} (hQ : Q.Nonempty)
    (hLW' : SatisfiesLW (delGraph G Q))
    (hdom : ∀ x ∈ Q, ∃ d ∈ D₀, G.Adj d x)
    (hcard : 2 * D₀.card ≤ Q.card) :
    HasLWReduction G := by
  apply hasLWReduction_of_lift (delGraph G Q) hQ hLW'
  intro T hT
  refine ⟨T.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ D₀, ?_, ?_⟩
  · intro v
    by_cases hv : v ∈ Q
    · obtain ⟨d, hd, hadj⟩ := hdom v hv
      exact ⟨d, Finset.mem_union_right _ hd, hadj⟩
    · obtain ⟨u, huT, hadj⟩ := hT ⟨v, hv⟩
      exact ⟨u.1, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨u, huT, rfl⟩), hadj⟩
  · have h1 : (T.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ D₀).card ≤ T.card + D₀.card := by
      calc (T.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ D₀).card
          ≤ (T.map ⟨Subtype.val, Subtype.val_injective⟩).card + D₀.card := Finset.card_union_le _ _
        _ = T.card + D₀.card := by rw [Finset.card_map]
    omega

/-- Helper: `reduce_of_closed` — when `Q` has no edges leaving `Q` (`N_G(Q) ⊆ Q`),
`delGraph G Q` automatically satisfies `SatisfiesLW`. -/
lemma reduce_of_closed {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hLW : SatisfiesLW G)
    {Q D₀ : Finset V} (hQ : Q.Nonempty)
    (hclosed : ∀ x ∈ Q, ∀ y : V, G.Adj x y → y ∈ Q)
    (hdom : ∀ x ∈ Q, ∃ d ∈ D₀, G.Adj d x)
    (hcard : 2 * D₀.card ≤ Q.card) :
    HasLWReduction G := by
  have hdeg : ∀ a : {v : V // v ∉ Q}, (delGraph G Q).degree a = G.degree a.1 := fun a =>
    delGraph_degree_eq_of_disjoint G Q a (fun x hxQ hax => a.2 (hclosed x hxQ a.1 hax.symm))
  refine reduce_of_delGraph hQ ⟨?_, ?_⟩ hdom hcard
  · intro a; rw [hdeg a]; exact hLW.1 a.1
  · intro v hv u w hvu hvw hu hw
    rw [hdeg] at hv hu hw
    exact Subtype.ext (hLW.2 v.1 hv u.1 w.1 hvu hvw hu hw)

/-- Helper: `reduce_of_addEdge_lemma2` — deleting `Q` and adding a single edge `a b` where
`a` has degree 1 in `delGraph G Q`, `c ∉ Q` is a common neighbor of `a` and `b`, and `D₀`
dominates `Q ∪ {a}` with `2 * D₀.card ≤ Q.card`. -/
lemma reduce_of_addEdge_lemma2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {Q D₀ : Finset V} {a b c : V}
    (hQ : Q.Nonempty)
    (haQ : a ∉ Q) (hbQ : b ∉ Q) (hcQ : c ∉ Q)
    (hab : a ≠ b) (hnadj : ¬ G.Adj a b)
    (hca : G.Adj c a) (hcb : G.Adj c b)
    (hdeg_a : (delGraph G Q).degree ⟨a, haQ⟩ = 1)
    (hLW' : SatisfiesLW (addEdge (delGraph G Q) ⟨a, haQ⟩ ⟨b, hbQ⟩))
    (hdom : ∀ x ∈ insert a Q, ∃ d ∈ D₀, G.Adj d x)
    (hcard : 2 * D₀.card ≤ Q.card) :
    HasLWReduction G := by
  let a' : {v : V // v ∉ Q} := ⟨a, haQ⟩
  let b' : {v : V // v ∉ Q} := ⟨b, hbQ⟩
  let c' : {v : V // v ∉ Q} := ⟨c, hcQ⟩
  let G' := addEdge (delGraph G Q) a' b'
  have hab' : a' ≠ b' := fun h => hab (congrArg Subtype.val h)
  have hdeg_a' : G'.degree a' = 2 := by
    rw [addEdge_degree_left (delGraph G Q) hab' hnadj, hdeg_a]
  apply hasLWReduction_of_lift G' hQ hLW'
  intro T hT
  have lift_from_del : ∀ T₁ : Finset {v : V // v ∉ Q},
      IsTotalDominatingSet (delGraph G Q) T₁ → T₁.card ≤ T.card →
      ∃ D : Finset V, IsTotalDominatingSet G D ∧ 2 * D.card ≤ 2 * T.card + Q.card := by
    intro T₁ hT₁ hle
    refine ⟨T₁.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ D₀, ?_, ?_⟩
    · intro v
      by_cases hv : v ∈ Q
      · obtain ⟨d, hd, hadj⟩ := hdom v (Finset.mem_insert_of_mem hv)
        exact ⟨d, Finset.mem_union_right _ hd, hadj⟩
      · obtain ⟨u, hu, hadj⟩ := hT₁ ⟨v, hv⟩
        exact ⟨u.1, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨u, hu, rfl⟩), hadj⟩
    · have h1 : (T₁.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ D₀).card ≤ T₁.card + D₀.card := by
        calc (T₁.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ D₀).card
            ≤ (T₁.map ⟨Subtype.val, Subtype.val_injective⟩).card + D₀.card := Finset.card_union_le _ _
          _ = T₁.card + D₀.card := by rw [Finset.card_map]
      omega
  by_cases hcT : c' ∈ T
  · exact lift_from_del T (isTotalDominatingSet_of_addEdge hT (Or.inl ⟨c', hcT, hca, hcb⟩)) le_rfl
  · by_cases haT : a' ∈ T
    · obtain ⟨T₁, hT₁, hle⟩ :=
        exists_tds_of_addEdge_of_deg_two (v := c') hab' hnadj hca hcb hdeg_a' hT haT
      exact lift_from_del T₁ hT₁ hle
    · refine ⟨T.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ D₀, ?_, ?_⟩
      · intro v
        by_cases hv : v ∈ Q
        · obtain ⟨d, hd, hadj⟩ := hdom v (Finset.mem_insert_of_mem hv)
          exact ⟨d, Finset.mem_union_right _ hd, hadj⟩
        · by_cases hva : v = a
          · subst hva
            obtain ⟨d, hd, hadj⟩ := hdom v (Finset.mem_insert_self v Q)
            exact ⟨d, Finset.mem_union_right _ hd, hadj⟩
          · obtain ⟨u, huT, hadj⟩ := hT ⟨v, hv⟩
            rw [addEdge_adj] at hadj
            rcases hadj with hG | ⟨_, ⟨hua, _⟩ | ⟨_, hvb⟩⟩
            · exact ⟨u.1, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨u, huT, rfl⟩), hG⟩
            · exact (haT (hua ▸ huT)).elim
            · exact (hva (congrArg Subtype.val hvb)).elim
      · have h1 : (T.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ D₀).card ≤ T.card + D₀.card := by
          calc (T.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ D₀).card
              ≤ (T.map ⟨Subtype.val, Subtype.val_injective⟩).card + D₀.card := Finset.card_union_le _ _
            _ = T.card + D₀.card := by rw [Finset.card_map]
        omega

/-- Helper: `reduce_of_addEdge_diamond` — deleting `Q` and adding edge `a b` where in
`delGraph G Q`, `a, b` have common neighbors `c, d` with `deg(a) = deg(b) = deg(c) = 2` in
`delGraph G Q`, and `D₀` dominates `Q` with `2 * D₀.card ≤ Q.card`. -/
lemma reduce_of_addEdge_diamond {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {Q D₀ : Finset V} {a b c d : V}
    (hQ : Q.Nonempty)
    (haQ : a ∉ Q) (hbQ : b ∉ Q) (hcQ : c ∉ Q) (hdQ : d ∉ Q)
    (hab : a ≠ b) (hcd : c ≠ d) (hnadj : ¬ G.Adj a b)
    (hca : G.Adj c a) (hcb : G.Adj c b) (hda : G.Adj d a) (hdb : G.Adj d b)
    (hdeg_a : (delGraph G Q).degree ⟨a, haQ⟩ = 2)
    (hdeg_b : (delGraph G Q).degree ⟨b, hbQ⟩ = 2)
    (hdeg_c : (delGraph G Q).degree ⟨c, hcQ⟩ = 2)
    (hLW' : SatisfiesLW (addEdge (delGraph G Q) ⟨a, haQ⟩ ⟨b, hbQ⟩))
    (hdom : ∀ x ∈ Q, ∃ u ∈ D₀, G.Adj u x)
    (hcard : 2 * D₀.card ≤ Q.card) :
    HasLWReduction G := by
  let a' : {v : V // v ∉ Q} := ⟨a, haQ⟩
  let b' : {v : V // v ∉ Q} := ⟨b, hbQ⟩
  let c' : {v : V // v ∉ Q} := ⟨c, hcQ⟩
  let d' : {v : V // v ∉ Q} := ⟨d, hdQ⟩
  let G' := addEdge (delGraph G Q) a' b'
  have hab' : a' ≠ b' := fun h => hab (congrArg Subtype.val h)
  have hcd' : c' ≠ d' := fun h => hcd (congrArg Subtype.val h)
  have hc_ne_a : c' ≠ a' := fun h => G.ne_of_adj hca (congrArg Subtype.val h)
  have hc_ne_b : c' ≠ b' := fun h => G.ne_of_adj hcb (congrArg Subtype.val h)
  have hNb : ∀ x : {v : V // v ∉ Q}, (delGraph G Q).Adj b' x ↔ x = c' ∨ x = d' :=
    adj_iff_of_deg_two hdeg_b hcd' hcb.symm hdb.symm
  have hNa : ∀ x : {v : V // v ∉ Q}, (delGraph G Q).Adj a' x ↔ x = c' ∨ x = d' :=
    adj_iff_of_deg_two hdeg_a hcd' hca.symm hda.symm
  have hNc : ∀ x : {v : V // v ∉ Q}, G'.Adj c' x ↔ x = a' ∨ x = b' := by
    have hdc' : G'.degree c' = 2 := by
      rw [addEdge_degree_other (delGraph G Q) hc_ne_a hc_ne_b, hdeg_c]
    exact adj_iff_of_deg_two hdc' hab'
      ((addEdge_adj _ _ _ _ _).mpr (Or.inl hca))
      ((addEdge_adj _ _ _ _ _).mpr (Or.inl hcb))
  apply hasLWReduction_of_lift G' hQ hLW'
  intro T hT
  by_cases hcdT : c' ∈ T ∨ d' ∈ T
  · have hTdel : IsTotalDominatingSet (delGraph G Q) T := by
      rcases hcdT with hcT | hdT
      · exact isTotalDominatingSet_of_addEdge hT (Or.inl ⟨c', hcT, hca, hcb⟩)
      · exact isTotalDominatingSet_of_addEdge hT (Or.inl ⟨d', hdT, hda, hdb⟩)
    refine ⟨T.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ D₀, ?_, ?_⟩
    · intro v
      by_cases hv : v ∈ Q
      · obtain ⟨u, hu, hadj⟩ := hdom v hv
        exact ⟨u, Finset.mem_union_right _ hu, hadj⟩
      · obtain ⟨u, hu, hadj⟩ := hTdel ⟨v, hv⟩
        exact ⟨u.1, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨u, hu, rfl⟩), hadj⟩
    · have h1 : (T.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ D₀).card ≤ T.card + D₀.card := by
        calc (T.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ D₀).card
            ≤ (T.map ⟨Subtype.val, Subtype.val_injective⟩).card + D₀.card := Finset.card_union_le _ _
          _ = T.card + D₀.card := by rw [Finset.card_map]
      omega
  · push Not at hcdT
    obtain ⟨hcT, hdT⟩ := hcdT
    -- To dominate c', either a' ∈ T or b' ∈ T; then to dominate that one, the other must be in T too
    have hab_or : a' ∈ T ∨ b' ∈ T := by
      obtain ⟨u, huT, hadj⟩ := hT c'
      rcases (hNc u).mp hadj.symm with rfl | rfl
      · exact Or.inl huT
      · exact Or.inr huT
    have haT : a' ∈ T := by
      rcases hab_or with h | hbT
      · exact h
      · obtain ⟨u, huT, hadj⟩ := hT b'
        rw [addEdge_adj] at hadj
        rcases hadj with hG | ⟨_, ⟨rfl, _⟩ | ⟨rfl, hba⟩⟩
        · rcases (hNb u).mp hG.symm with rfl | rfl
          · exact (hcT huT).elim
          · exact (hdT huT).elim
        · exact huT
        · exact (hab' hba.symm).elim
    have hbT : b' ∈ T := by
      obtain ⟨u, huT, hadj⟩ := hT a'
      rw [addEdge_adj] at hadj
      rcases hadj with hG | ⟨_, ⟨_, hab_eq⟩ | ⟨rfl, _⟩⟩
      · rcases (hNa u).mp hG.symm with rfl | rfl
        · exact (hcT huT).elim
        · exact (hdT huT).elim
      · exact (hab' hab_eq).elim
      · exact huT
    refine ⟨(T.erase b').map ⟨Subtype.val, Subtype.val_injective⟩ ∪ insert d D₀, ?_, ?_⟩
    · intro v
      by_cases hv : v ∈ Q
      · obtain ⟨u, hu, hadj⟩ := hdom v hv
        exact ⟨u, Finset.mem_union_right _ (Finset.mem_insert_of_mem hu), hadj⟩
      · by_cases hva : v = a
        · subst hva; exact ⟨d, Finset.mem_union_right _ (Finset.mem_insert_self _ _), hda⟩
        · by_cases hvb : v = b
          · subst hvb; exact ⟨d, Finset.mem_union_right _ (Finset.mem_insert_self _ _), hdb⟩
          · by_cases hvc : v = c
            · subst hvc
              exact ⟨a, Finset.mem_union_left _ (Finset.mem_map.mpr
                ⟨a', Finset.mem_erase.mpr ⟨hab', haT⟩, rfl⟩), hca.symm⟩
            · by_cases hvd : v = d
              · subst hvd
                exact ⟨a, Finset.mem_union_left _ (Finset.mem_map.mpr
                  ⟨a', Finset.mem_erase.mpr ⟨hab', haT⟩, rfl⟩), hda.symm⟩
              · obtain ⟨u, huT, hadj⟩ := hT ⟨v, hv⟩
                have hub : u ≠ b' := by
                  intro h; subst h
                  rw [addEdge_adj] at hadj
                  rcases hadj with hG | ⟨_, ⟨hba, _⟩ | ⟨_, hxa⟩⟩
                  · rcases (hNb ⟨v, hv⟩).mp hG with h1 | h2
                    · exact hvc (congrArg Subtype.val h1)
                    · exact hvd (congrArg Subtype.val h2)
                  · exact hab' hba.symm
                  · exact hva (congrArg Subtype.val hxa)
                rw [addEdge_adj] at hadj
                rcases hadj with hG | ⟨_, ⟨_, hvb'⟩ | ⟨_, hva'⟩⟩
                · exact ⟨u.1, Finset.mem_union_left _ (Finset.mem_map.mpr
                    ⟨u, Finset.mem_erase.mpr ⟨hub, huT⟩, rfl⟩), hG⟩
                · exact (hvb (congrArg Subtype.val hvb')).elim
                · exact (hva (congrArg Subtype.val hva')).elim
    · have h1 : ((T.erase b').map ⟨Subtype.val, Subtype.val_injective⟩ ∪ insert d D₀).card ≤
          (T.erase b').card + (insert d D₀).card := by
        calc ((T.erase b').map ⟨Subtype.val, Subtype.val_injective⟩ ∪ insert d D₀).card
            ≤ ((T.erase b').map ⟨Subtype.val, Subtype.val_injective⟩).card + (insert d D₀).card :=
              Finset.card_union_le _ _
          _ = (T.erase b').card + (insert d D₀).card := by rw [Finset.card_map]
      have h2 : (T.erase b').card = T.card - 1 := Finset.card_erase_of_mem hbT
      have h3 : (insert d D₀).card ≤ D₀.card + 1 := Finset.card_insert_le _ _
      have hpos : 0 < T.card := Finset.card_pos.mpr ⟨b', hbT⟩
      omega

/-! ## 5. `SatisfiesLW` Preservation Helpers, Edge-Minimality, and Lam–Wei Lemma 5 -/

/-- General `SatisfiesLW` preservation: if `G'` has minimum degree ≥ 2, every degree-2 vertex in
`G'` already had degree 2 in `G`, and every `G'`-edge between two `G'`-degree-2 vertices is a `G`-edge,
then `SatisfiesLW G'`. -/
lemma satisfiesLW_of_deg2_old_edges {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hLW : SatisfiesLW G)
    {Q : Finset V} (G' : SimpleGraph {v : V // v ∉ Q}) [DecidableRel G'.Adj]
    (hmin : ∀ a, 2 ≤ G'.degree a)
    (hdeg2 : ∀ a, G'.degree a = 2 → G.degree a.1 = 2)
    (hedge2 : ∀ a b, G'.degree a = 2 → G'.degree b = 2 → G'.Adj a b → G.Adj a.1 b.1) :
    SatisfiesLW G' := by
  refine ⟨hmin, ?_⟩
  intro v hv u w hvu hvw hu hw
  exact Subtype.ext (hLW.2 v.1 (hdeg2 v hv) u.1 w.1
    (hedge2 v u hv hu hvu) (hedge2 v w hv hw hvw) (hdeg2 u hu) (hdeg2 w hw))

/-- If every vertex outside `Q` that has a `G`-neighbor in `Q` retains degree ≥ 3 in `delGraph G Q`,
then `SatisfiesLW (delGraph G Q)`. -/
lemma satisfiesLW_delGraph_of_deg_ge_three {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hLW : SatisfiesLW G)
    {Q : Finset V}
    (hge3 : ∀ a : {v : V // v ∉ Q}, (∃ x ∈ Q, G.Adj a.1 x) → 3 ≤ (delGraph G Q).degree a) :
    SatisfiesLW (delGraph G Q) := by
  apply satisfiesLW_of_deg2_old_edges hLW (delGraph G Q)
  · intro a
    by_cases h : ∃ x ∈ Q, G.Adj a.1 x
    · have := hge3 a h; omega
    · push Not at h
      rw [delGraph_degree_eq_of_disjoint G Q a h]
      exact hLW.1 a.1
  · intro a ha
    by_cases h : ∃ x ∈ Q, G.Adj a.1 x
    · have := hge3 a h; omega
    · push Not at h
      rw [delGraph_degree_eq_of_disjoint G Q a h] at ha
      exact ha
  · intro _ _ _ _ hadj; exact hadj

/-- `SatisfiesLW` preservation for `addEdge (delGraph G Q) a' b'` when `a'` has degree 1 in
`delGraph G Q` with unique neighbor `c'`, `G.Adj c b`, `b'` has degree ≥ 3 in the resulting graph,
and every other vertex either has degree ≥ 3 in `delGraph G Q` or keeps its `G`-degree. -/
lemma satisfiesLW_addEdge_of_deg1_ge3 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hLW : SatisfiesLW G)
    {Q : Finset V} {a b c : V}
    (haQ : a ∉ Q) (hbQ : b ∉ Q) (hcQ : c ∉ Q)
    (hab : a ≠ b) (hnadj : ¬ G.Adj a b)
    (hca : G.Adj c a) (hcb : G.Adj c b)
    (hdeg_a : (delGraph G Q).degree ⟨a, haQ⟩ = 1)
    (hdeg_b : 3 ≤ (addEdge (delGraph G Q) ⟨a, haQ⟩ ⟨b, hbQ⟩).degree ⟨b, hbQ⟩)
    (hdeg_c : 2 ≤ (delGraph G Q).degree ⟨c, hcQ⟩)
    (hother : ∀ v : {v : V // v ∉ Q}, v.1 ≠ a → v.1 ≠ b → v.1 ≠ c →
      3 ≤ (delGraph G Q).degree v ∨ (delGraph G Q).degree v = G.degree v.1) :
    SatisfiesLW (addEdge (delGraph G Q) ⟨a, haQ⟩ ⟨b, hbQ⟩) := by
  let a' : {v : V // v ∉ Q} := ⟨a, haQ⟩
  let b' : {v : V // v ∉ Q} := ⟨b, hbQ⟩
  let c' : {v : V // v ∉ Q} := ⟨c, hcQ⟩
  let G' := addEdge (delGraph G Q) a' b'
  have hab' : a' ≠ b' := fun h => hab (congrArg Subtype.val h)
  have hda' : G'.degree a' = 2 := by
    rw [addEdge_degree_left (delGraph G Q) hab' hnadj, hdeg_a]
  have hdb' : 3 ≤ G'.degree b' := hdeg_b
  have hmin : ∀ v : {v : V // v ∉ Q}, 2 ≤ G'.degree v := by
    intro v
    by_cases hva : v = a'
    · subst hva; omega
    · by_cases hvb : v = b'
      · subst hvb; omega
      · rw [addEdge_degree_other (delGraph G Q) hva hvb]
        by_cases hvc : v = c'
        · subst hvc; exact hdeg_c
        · rcases hother v (fun h => hva (Subtype.ext h)) (fun h => hvb (Subtype.ext h))
            (fun h => hvc (Subtype.ext h)) with h3 | heq
          · omega
          · rw [heq]; exact hLW.1 v.1
  have ha_nbr : ∀ x : {v : V // v ∉ Q}, G'.Adj a' x ↔ x = c' ∨ x = b' := by
    have hcb' : c' ≠ b' := fun h => G.ne_of_adj hcb (congrArg Subtype.val h)
    exact adj_iff_of_deg_two hda' hcb'
      ((addEdge_adj _ _ _ _ _).mpr (Or.inl hca.symm))
      ((addEdge_adj _ _ _ _ _).mpr (Or.inr ⟨hab', Or.inl ⟨rfl, rfl⟩⟩))
  refine ⟨hmin, ?_⟩
  intro v hv u w hvu hvw hu hw
  have hvb : v ≠ b' := by intro h; subst h; change G'.degree b' = 2 at hv; omega
  have hub : u ≠ b' := by intro h; subst h; change G'.degree b' = 2 at hu; omega
  have hwb : w ≠ b' := by intro h; subst h; change G'.degree b' = 2 at hw; omega
  by_cases hva : v = a'
  · subst hva
    rcases (ha_nbr u).mp hvu with rfl | rfl
    · rcases (ha_nbr w).mp hvw with rfl | rfl
      · rfl
      · exact (hwb rfl).elim
    · exact (hub rfl).elim
  · have hv_del : (delGraph G Q).degree v = 2 := by
      rwa [addEdge_degree_other (delGraph G Q) hva hvb] at hv
    by_cases hvc : v = c'
    · subst hvc
      have hc_nbr : ∀ x : {v : V // v ∉ Q}, G'.Adj c' x ↔ x = a' ∨ x = b' :=
        adj_iff_of_deg_two hv hab'
          ((addEdge_adj _ _ _ _ _).mpr (Or.inl hca))
          ((addEdge_adj _ _ _ _ _).mpr (Or.inl hcb))
      rcases (hc_nbr u).mp hvu with rfl | rfl
      · rcases (hc_nbr w).mp hvw with rfl | rfl
        · rfl
        · exact (hwb rfl).elim
      · exact (hub rfl).elim
    · have hua : u ≠ a' := by
        intro h; subst h
        rcases (ha_nbr v).mp hvu.symm with rfl | rfl
        · exact hvc rfl
        · exact hvb rfl
      have hwa : w ≠ a' := by
        intro h; subst h
        rcases (ha_nbr v).mp hvw.symm with rfl | rfl
        · exact hvc rfl
        · exact hvb rfl
      have huc : u ≠ c' := by
        intro h; subst h
        have hc_nbr : ∀ x : {v : V // v ∉ Q}, G'.Adj c' x ↔ x = a' ∨ x = b' :=
          adj_iff_of_deg_two hu hab'
            ((addEdge_adj _ _ _ _ _).mpr (Or.inl hca))
            ((addEdge_adj _ _ _ _ _).mpr (Or.inl hcb))
        rcases (hc_nbr v).mp hvu.symm with rfl | rfl
        · exact hva rfl
        · exact hvb rfl
      have hwc : w ≠ c' := by
        intro h; subst h
        have hc_nbr : ∀ x : {v : V // v ∉ Q}, G'.Adj c' x ↔ x = a' ∨ x = b' :=
          adj_iff_of_deg_two hw hab'
            ((addEdge_adj _ _ _ _ _).mpr (Or.inl hca))
            ((addEdge_adj _ _ _ _ _).mpr (Or.inl hcb))
        rcases (hc_nbr v).mp hvw.symm with rfl | rfl
        · exact hva rfl
        · exact hvb rfl
      have hu_del : (delGraph G Q).degree u = 2 := by
        rwa [addEdge_degree_other (delGraph G Q) hua hub] at hu
      have hw_del : (delGraph G Q).degree w = 2 := by
        rwa [addEdge_degree_other (delGraph G Q) hwa hwb] at hw
      have hvG : G.degree v.1 = 2 := by
        rcases hother v (fun h => hva (Subtype.ext h)) (fun h => hvb (Subtype.ext h))
          (fun h => hvc (Subtype.ext h)) with h3 | heq
        · omega
        · omega
      have huG : G.degree u.1 = 2 := by
        rcases hother u (fun h => hua (Subtype.ext h)) (fun h => hub (Subtype.ext h))
          (fun h => huc (Subtype.ext h)) with h3 | heq
        · omega
        · omega
      have hwG : G.degree w.1 = 2 := by
        rcases hother w (fun h => hwa (Subtype.ext h)) (fun h => hwb (Subtype.ext h))
          (fun h => hwc (Subtype.ext h)) with h3 | heq
        · omega
        · omega
      have hvuG : G.Adj v.1 u.1 := by
        rw [addEdge_adj] at hvu
        rcases hvu with hG | ⟨_, ⟨h1, _⟩ | ⟨h2, _⟩⟩
        · exact hG
        · exact (hva h1).elim
        · exact (hvb h2).elim
      have hvwG : G.Adj v.1 w.1 := by
        rw [addEdge_adj] at hvw
        rcases hvw with hG | ⟨_, ⟨h1, _⟩ | ⟨h2, _⟩⟩
        · exact hG
        · exact (hva h1).elim
        · exact (hvb h2).elim
      exact Subtype.ext (hLW.2 v.1 hvG u.1 w.1 hvuG hvwG huG hwG)

/-- `SatisfiesLW` preservation for `addEdge (delGraph G Q) a' b'` when both `a'` and `b'` have
degree 2 in `delGraph G Q` (hence degree 3 after adding `a' b'`) and every other vertex either
has degree ≥ 3 in `delGraph G Q` or keeps its `G`-degree. -/
lemma satisfiesLW_addEdge_diamond {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hLW : SatisfiesLW G)
    {Q : Finset V} {a b : V}
    (haQ : a ∉ Q) (hbQ : b ∉ Q)
    (hab : a ≠ b) (hnadj : ¬ G.Adj a b)
    (hdeg_a : (delGraph G Q).degree ⟨a, haQ⟩ = 2)
    (hdeg_b : (delGraph G Q).degree ⟨b, hbQ⟩ = 2)
    (hother : ∀ v : {v : V // v ∉ Q}, v.1 ≠ a → v.1 ≠ b →
      3 ≤ (delGraph G Q).degree v ∨ (delGraph G Q).degree v = G.degree v.1) :
    SatisfiesLW (addEdge (delGraph G Q) ⟨a, haQ⟩ ⟨b, hbQ⟩) := by
  let a' : {v : V // v ∉ Q} := ⟨a, haQ⟩
  let b' : {v : V // v ∉ Q} := ⟨b, hbQ⟩
  let G' := addEdge (delGraph G Q) a' b'
  have hab' : a' ≠ b' := fun h => hab (congrArg Subtype.val h)
  have hda' : G'.degree a' = 3 := by
    rw [addEdge_degree_left (delGraph G Q) hab' hnadj, hdeg_a]
  have hdb' : G'.degree b' = 3 := by
    rw [addEdge_degree_right (delGraph G Q) hab' hnadj, hdeg_b]
  apply satisfiesLW_of_deg2_old_edges hLW G'
  · intro v
    by_cases hva : v = a'
    · subst hva; omega
    · by_cases hvb : v = b'
      · subst hvb; omega
      · rw [addEdge_degree_other (delGraph G Q) hva hvb]
        rcases hother v (fun h => hva (Subtype.ext h)) (fun h => hvb (Subtype.ext h)) with h3 | heq
        · omega
        · rw [heq]; exact hLW.1 v.1
  · intro v hv
    have hva : v ≠ a' := by intro h; subst h; omega
    have hvb : v ≠ b' := by intro h; subst h; omega
    rw [addEdge_degree_other (delGraph G Q) hva hvb] at hv
    rcases hother v (fun h => hva (Subtype.ext h)) (fun h => hvb (Subtype.ext h)) with h3 | heq
    · omega
    · omega
  · intro v w hv _ hvw
    have hva : v ≠ a' := by intro h; subst h; omega
    have hvb : v ≠ b' := by intro h; subst h; omega
    rw [addEdge_adj] at hvw
    rcases hvw with hG | ⟨_, ⟨h1, _⟩ | ⟨h2, _⟩⟩
    · exact hG
    · exact (hva h1).elim
    · exact (hvb h2).elim

/-! ### Edge-Minimality Dichotomy (`hnorem`) -/

/-- Edge-minimality hypothesis from Lam–Wei Lemma 6. -/
def EdgeMinimalLW {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ u v : V, G.Adj u v → ¬ SatisfiesLW (G.deleteEdges {s(u, v)})

lemma deleteEdges_singleton_adj {V : Type*} (G : SimpleGraph V) (u v a b : V) :
    (G.deleteEdges {s(u, v)}).Adj a b ↔
      G.Adj a b ∧ ¬ ((a = u ∧ b = v) ∨ (a = v ∧ b = u)) := by
  simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]

lemma deleteEdges_singleton_degree_left {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) :
    (G.deleteEdges {s(u, v)}).degree u = G.degree u - 1 := by
  have heq : (G.deleteEdges {s(u, v)}).neighborFinset u = (G.neighborFinset u).erase v := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset, deleteEdges_singleton_adj, Finset.mem_erase]
    have hne := G.ne_of_adj huv
    constructor
    · rintro ⟨hux, hnot⟩
      refine ⟨?_, hux⟩
      intro hxv; subst hxv
      exact hnot (Or.inl ⟨trivial, rfl⟩)
    · rintro ⟨hxv, hux⟩
      refine ⟨hux, ?_⟩
      rintro (⟨_, rfl⟩ | ⟨huv', _⟩)
      · exact hxv rfl
      · exact hne huv'
  rw [← SimpleGraph.card_neighborFinset_eq_degree, heq,
    Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G u v).mpr huv),
    SimpleGraph.card_neighborFinset_eq_degree]

lemma deleteEdges_singleton_degree_right {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) :
    (G.deleteEdges {s(u, v)}).degree v = G.degree v - 1 := by
  have h1 : (G.deleteEdges {s(u, v)}).neighborFinset v = (G.deleteEdges {s(v, u)}).neighborFinset v := by
    ext x; simp [SimpleGraph.mem_neighborFinset]; tauto
  rw [← SimpleGraph.card_neighborFinset_eq_degree, h1, SimpleGraph.card_neighborFinset_eq_degree]
  exact deleteEdges_singleton_degree_left G huv.symm

lemma deleteEdges_singleton_degree_other {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v w : V} (hwu : w ≠ u) (hwv : w ≠ v) :
    (G.deleteEdges {s(u, v)}).degree w = G.degree w := by
  have heq : (G.deleteEdges {s(u, v)}).neighborFinset w = G.neighborFinset w := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset, deleteEdges_singleton_adj]
    constructor
    · exact And.left
    · intro h
      refine ⟨h, ?_⟩
      rintro (⟨h1, _⟩ | ⟨h2, _⟩)
      · exact hwu h1
      · exact hwv h2
  rw [← SimpleGraph.card_neighborFinset_eq_degree, heq, SimpleGraph.card_neighborFinset_eq_degree]

/-- Structural consequence of `EdgeMinimalLW` on any edge `u v` with `G.degree u ≥ 3` and
`G.degree v ≥ 3`. -/
lemma hnorem_edge_dichotomy {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hLW : SatisfiesLW G) (hnorem : EdgeMinimalLW G)
    {u v : V} (huv : G.Adj u v) (hdu : 3 ≤ G.degree u) (hdv : 3 ≤ G.degree v) :
    (G.degree u = 3 ∧ ∃ a b : V, a ≠ b ∧ a ≠ v ∧ b ≠ v ∧
      G.Adj u a ∧ G.Adj u b ∧ G.degree a = 2 ∧ G.degree b = 2) ∨
    (G.degree v = 3 ∧ ∃ a b : V, a ≠ b ∧ a ≠ u ∧ b ≠ u ∧
      G.Adj v a ∧ G.Adj v b ∧ G.degree a = 2 ∧ G.degree b = 2) ∨
    (G.degree u = 3 ∧ G.degree v = 3 ∧ ∃ w : V, G.degree w = 2 ∧ G.Adj w u ∧ G.Adj w v) ∨
    (G.degree u = 3 ∧ ∃ w b : V, w ≠ u ∧ w ≠ v ∧ b ≠ u ∧ b ≠ v ∧
      G.Adj u w ∧ G.Adj w b ∧ G.degree w = 2 ∧ G.degree b = 2) ∨
    (G.degree v = 3 ∧ ∃ w b : V, w ≠ u ∧ w ≠ v ∧ b ≠ u ∧ b ≠ v ∧
      G.Adj v w ∧ G.Adj w b ∧ G.degree w = 2 ∧ G.degree b = 2) := by
  let H := G.deleteEdges {s(u, v)}
  have hne : u ≠ v := G.ne_of_adj huv
  have hHu : H.degree u = G.degree u - 1 := deleteEdges_singleton_degree_left G huv
  have hHv : H.degree v = G.degree v - 1 := deleteEdges_singleton_degree_right G huv
  have hminH : ∀ w : V, 2 ≤ H.degree w := by
    intro w
    by_cases hwu : w = u
    · subst hwu; omega
    · by_cases hwv : w = v
      · subst hwv; omega
      · rw [deleteEdges_singleton_degree_other G hwu hwv]; exact hLW.1 w
  have hfail : ¬ (∀ w : V, H.degree w = 2 →
      ∀ a b : V, H.Adj w a → H.Adj w b → H.degree a = 2 → H.degree b = 2 → a = b) := by
    intro hnoP3H
    exact hnorem u v huv ⟨hminH, hnoP3H⟩
  push Not at hfail
  obtain ⟨w, hdw, a, b, hwa, hwb, hda, hdb, hab⟩ := hfail
  have hwaG : G.Adj w a := ((deleteEdges_singleton_adj G u v w a).mp hwa).1
  have hwbG : G.Adj w b := ((deleteEdges_singleton_adj G u v w b).mp hwb).1
  by_cases hwu : w = u
  · subst hwu
    have ha_ne_v : a ≠ v := fun h => ((deleteEdges_singleton_adj G w v w a).mp hwa).2 (Or.inl ⟨rfl, h⟩)
    have hb_ne_v : b ≠ v := fun h => ((deleteEdges_singleton_adj G w v w b).mp hwb).2 (Or.inl ⟨rfl, h⟩)
    have ha_ne_w : a ≠ w := (G.ne_of_adj hwaG).symm
    have hb_ne_w : b ≠ w := (G.ne_of_adj hwbG).symm
    rw [deleteEdges_singleton_degree_other G ha_ne_w ha_ne_v] at hda
    rw [deleteEdges_singleton_degree_other G hb_ne_w hb_ne_v] at hdb
    exact Or.inl ⟨by omega, a, b, hab, ha_ne_v, hb_ne_v, hwaG, hwbG, hda, hdb⟩
  · by_cases hwv : w = v
    · subst hwv
      have ha_ne_u : a ≠ u := fun h => ((deleteEdges_singleton_adj G u w w a).mp hwa).2 (Or.inr ⟨rfl, h⟩)
      have hb_ne_u : b ≠ u := fun h => ((deleteEdges_singleton_adj G u w w b).mp hwb).2 (Or.inr ⟨rfl, h⟩)
      have ha_ne_w : a ≠ w := (G.ne_of_adj hwaG).symm
      have hb_ne_w : b ≠ w := (G.ne_of_adj hwbG).symm
      rw [deleteEdges_singleton_degree_other G ha_ne_u ha_ne_w] at hda
      rw [deleteEdges_singleton_degree_other G hb_ne_u hb_ne_w] at hdb
      exact Or.inr (Or.inl ⟨by omega, a, b, hab, ha_ne_u, hb_ne_u, hwaG, hwbG, hda, hdb⟩)
    · rw [deleteEdges_singleton_degree_other G hwu hwv] at hdw
      by_cases hau : a = u
      · subst hau
        by_cases hbv : b = v
        · subst hbv
          exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, w, hdw, hwaG, hwbG⟩))
        · have hbu : b ≠ a := hab.symm
          rw [deleteEdges_singleton_degree_other G hbu hbv] at hdb
          exact Or.inr (Or.inr (Or.inr (Or.inl
            ⟨by omega, w, b, hwu, hwv, hbu, hbv, hwaG.symm, hwbG, hdw, hdb⟩)))
      · by_cases hav : a = v
        · subst hav
          by_cases hbu : b = u
          · subst hbu
            exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, w, hdw, hwbG, hwaG⟩))
          · have hbv : b ≠ a := hab.symm
            rw [deleteEdges_singleton_degree_other G hbu hbv] at hdb
            exact Or.inr (Or.inr (Or.inr (Or.inr
              ⟨by omega, w, b, hwu, hwv, hbu, hbv, hwaG.symm, hwbG, hdw, hdb⟩)))
        · rw [deleteEdges_singleton_degree_other G hau hav] at hda
          by_cases hbu : b = u
          · subst hbu
            exact Or.inr (Or.inr (Or.inr (Or.inl
              ⟨by omega, w, a, hwu, hwv, hau, hav, hwbG.symm, hwaG, hdw, hda⟩)))
          · by_cases hbv : b = v
            · subst hbv
              exact Or.inr (Or.inr (Or.inr (Or.inr
                ⟨by omega, w, a, hwu, hwv, hau, hav, hwbG.symm, hwaG, hdw, hda⟩)))
            · rw [deleteEdges_singleton_degree_other G hbu hbv] at hdb
              exact (hab (hLW.2 w hdw a b hwaG hwbG hda hdb)).elim

/-! ### No-Lemma-5 Hypothesis (`NoLem5P2`) -/

/-- No `P₂` of degree-2 vertices has `|N_{G-P}(u₁) ∪ N_{G-P}(u₂)| ≥ 3`. -/
def NoLem5P2 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ x₁ x₂ u₁ u₂ : V,
    G.Adj x₁ x₂ → G.degree x₁ = 2 → G.degree x₂ = 2 →
    G.Adj x₁ u₁ → u₁ ≠ x₂ →
    G.Adj x₂ u₂ → u₂ ≠ x₁ →
    ((G.neighborFinset u₁ ∪ G.neighborFinset u₂) \ {u₁, x₁, x₂, u₂}).card ≤ 2

/-- Convenient contradiction helper for `NoLem5P2`: three distinct vertices `a, b, c` outside
`{u₁, x₁, x₂, u₂}` in `N(u₁) ∪ N(u₂)` contradict `NoLem5P2`. -/
lemma noLem5P2_false_of_three {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hno5 : NoLem5P2 G)
    {x₁ x₂ u₁ u₂ a b c : V}
    (h12 : G.Adj x₁ x₂) (hd1 : G.degree x₁ = 2) (hd2 : G.degree x₂ = 2)
    (hu1 : G.Adj x₁ u₁) (hu1ne : u₁ ≠ x₂) (hu2 : G.Adj x₂ u₂) (hu2ne : u₂ ≠ x₁)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (haP : a ∉ ({u₁, x₁, x₂, u₂} : Finset V))
    (hbP : b ∉ ({u₁, x₁, x₂, u₂} : Finset V))
    (hcP : c ∉ ({u₁, x₁, x₂, u₂} : Finset V))
    (haN : G.Adj u₁ a ∨ G.Adj u₂ a)
    (hbN : G.Adj u₁ b ∨ G.Adj u₂ b)
    (hcN : G.Adj u₁ c ∨ G.Adj u₂ c) : False := by
  have hle := hno5 x₁ x₂ u₁ u₂ h12 hd1 hd2 hu1 hu1ne hu2 hu2ne
  let S := (G.neighborFinset u₁ ∪ G.neighborFinset u₂) \ {u₁, x₁, x₂, u₂}
  have hsub : ({a, b, c} : Finset V) ⊆ S := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    simp only [S, Finset.mem_sdiff, Finset.mem_union, SimpleGraph.mem_neighborFinset]
    rcases hy with rfl | rfl | rfl
    · exact ⟨haN, haP⟩
    · exact ⟨hbN, hbP⟩
    · exact ⟨hcN, hcP⟩
  have hcard3 : ({a, b, c} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]
    simp [hab, hac]
  have hle3 : 3 ≤ S.card := by rw [← hcard3]; exact Finset.card_le_card hsub
  change S.card ≤ 2 at hle
  omega

/-! ### Lam–Wei Lemma 5 (`lam_wei_lemma5`) -/

/-- Asymmetric `K_{2,2}` miracle construction inside Lemma 5 Branch 3:
`P = {u₁, x₁, x₂, u₂}`, `A = {a₁, a₂}`, `B = {b₁, b₂}` all pairwise distinct, `a₁` has an outside
neighbor `w₀`, while `a₂, b₁, b₂` have no neighbors outside `M = P ∪ A ∪ B` and `¬ G.Adj a₁ a₂`.
Delete `Q = {x₂, u₂, b₁, b₂}` and add edges `x₁ a₂` and `a₁ a₂`. -/
lemma lam_wei_lemma5_k22_asymm {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hLW : SatisfiesLW G)
    {u₁ x₁ x₂ u₂ a₁ a₂ b₁ b₂ w₀ : V}
    (hx12 : G.Adj x₁ x₂) (hu1 : G.Adj x₁ u₁) (hu2 : G.Adj x₂ u₂)
    (hd1 : G.degree x₁ = 2) (hd2 : G.degree x₂ = 2)
    (hu1a1 : G.Adj u₁ a₁) (hu1a2 : G.Adj u₁ a₂)
    (hu2b1 : G.Adj u₂ b₁) (hu2b2 : G.Adj u₂ b₂)
    (hu1_nbr : ∀ y : V, G.Adj u₁ y → y = x₁ ∨ y = a₁ ∨ y = a₂)
    (hu2_nbr : ∀ y : V, G.Adj u₂ y → y = x₂ ∨ y = b₁ ∨ y = b₂)
    (ha2_nbr : ∀ y : V, G.Adj a₂ y → y = u₁ ∨ y = b₁ ∨ y = b₂)
    (hb1_nbr : ∀ y : V, G.Adj b₁ y → y = u₂ ∨ y = a₁ ∨ y = a₂)
    (hb2_nbr : ∀ y : V, G.Adj b₂ y → y = u₂ ∨ y = a₁ ∨ y = a₂)
    (ha1w0 : G.Adj a₁ w₀)
    (hdist : [u₁, x₁, x₂, u₂, a₁, a₂, b₁, b₂, w₀].Nodup) :
    HasLWReduction G := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hdist
  obtain ⟨⟨hu1x1, hu1x2, hu1u2, hu1a1_ne, hu1a2_ne, hu1b1, hu1b2, hu1w0⟩,
    ⟨hx1x2, hx1u2, hx1a1, hx1a2, hx1b1, hx1b2, hx1w0⟩,
    ⟨hx2u2, hx2a1, hx2a2, hx2b1, hx2b2, hx2w0⟩,
    ⟨hu2a1, hu2a2, hu2b1_ne, hu2b2_ne, hu2w0⟩,
    ⟨ha1a2, ha1b1, ha1b2, ha1w0_ne⟩,
    ⟨ha2b1, ha2b2, ha2w0⟩,
    ⟨hb1b2, hb1w0⟩,
    hb2w0⟩ := hdist
  let Q : Finset V := {x₂, u₂, b₁, b₂}
  have hQne : Q.Nonempty := ⟨x₂, by simp [Q]⟩
  have hQcard : Q.card = 4 := by
    simp only [Q]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hb1b2]
    · simp [hu2b1_ne, hu2b2_ne]
    · simp [hx2u2, hx2b1, hx2b2]
  have hu1Q : u₁ ∉ Q := by simp [Q, hu1x2, hu1u2, hu1b1, hu1b2]
  have hx1Q : x₁ ∉ Q := by simp [Q, hx1x2, hx1u2, hx1b1, hx1b2]
  have ha1Q : a₁ ∉ Q := by simp [Q, Ne.symm hx2a1, Ne.symm hu2a1, ha1b1, ha1b2]
  have ha2Q : a₂ ∉ Q := by simp [Q, Ne.symm hx2a2, Ne.symm hu2a2, ha2b1, ha2b2]
  have hw0Q : w₀ ∉ Q := by simp [Q, Ne.symm hx2w0, Ne.symm hu2w0, Ne.symm hb1w0, Ne.symm hb2w0]
  let u₁' : {v : V // v ∉ Q} := ⟨u₁, hu1Q⟩
  let x₁' : {v : V // v ∉ Q} := ⟨x₁, hx1Q⟩
  let a₁' : {v : V // v ∉ Q} := ⟨a₁, ha1Q⟩
  let a₂' : {v : V // v ∉ Q} := ⟨a₂, ha2Q⟩
  let w₀' : {v : V // v ∉ Q} := ⟨w₀, hw0Q⟩
  let G₀ := addEdge (delGraph G Q) x₁' a₂'
  let G₁ := addEdge G₀ a₁' a₂'
  have hx1_nbr : ∀ y : V, G.Adj x₁ y ↔ y = x₂ ∨ y = u₁ :=
    adj_iff_of_deg_two hd1 (Ne.symm hu1x2) hx12 hu1
  have hx2_nbr : ∀ y : V, G.Adj x₂ y ↔ y = x₁ ∨ y = u₂ :=
    adj_iff_of_deg_two hd2 hx1u2 hx12.symm hu2
  have hn_x1a2 : ¬ G.Adj x₁ a₂ := by
    intro h; rcases (hx1_nbr a₂).mp h with rfl | rfl
    · exact hx2a2 rfl
    · exact hu1a2_ne rfl
  have hn_a1a2 : ¬ G.Adj a₁ a₂ := by
    intro h; rcases ha2_nbr a₁ h.symm with rfl | rfl | rfl
    · exact hu1a1_ne rfl
    · exact ha1b1 rfl
    · exact ha1b2 rfl
  have hx1a2' : x₁' ≠ a₂' := fun h => hx1a2 (congrArg Subtype.val h)
  have ha1a2' : a₁' ≠ a₂' := fun h => ha1a2 (congrArg Subtype.val h)
  have hx1a1' : x₁' ≠ a₁' := fun h => hx1a1 (congrArg Subtype.val h)
  have hu1x1' : u₁' ≠ x₁' := fun h => hu1x1 (congrArg Subtype.val h)
  have hu1a1' : u₁' ≠ a₁' := fun h => hu1a1_ne (congrArg Subtype.val h)
  have hu1a2' : u₁' ≠ a₂' := fun h => hu1a2_ne (congrArg Subtype.val h)
  have hG1_adj : ∀ y z : {v : V // v ∉ Q},
      G₁.Adj y z ↔ G.Adj y.1 z.1 ∨
        (y = x₁' ∧ z = a₂') ∨ (y = a₂' ∧ z = x₁') ∨
        (y = a₁' ∧ z = a₂') ∨ (y = a₂' ∧ z = a₁') := by
    intro y z
    simp only [G₁, G₀, addEdge_adj]
    constructor
    · rintro ((hG | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩) | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
      · exact Or.inl hG
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    · rintro (hG | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inl (Or.inl hG)
      · exact Or.inl (Or.inr ⟨hx1a2', Or.inl ⟨rfl, rfl⟩⟩)
      · exact Or.inl (Or.inr ⟨hx1a2'.symm, Or.inr ⟨rfl, rfl⟩⟩)
      · exact Or.inr ⟨ha1a2', Or.inl ⟨rfl, rfl⟩⟩
      · exact Or.inr ⟨ha1a2'.symm, Or.inr ⟨rfl, rfl⟩⟩
  -- Neighborhoods of x₁', u₁', a₂', a₁', and all other vertices in G₁
  have hNx1 : G₁.neighborFinset x₁' = {u₁', a₂'} := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, hG1_adj, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (hG | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
      · rcases (hx1_nbr y.1).mp hG with hyx2 | hyu1
        · exact (y.2 (hyx2 ▸ by simp [Q])).elim
        · exact Or.inl (Subtype.ext hyu1)
      · exact Or.inr rfl
      · exact (hx1a2' h).elim
      · exact (hx1a1' h).elim
      · exact (hx1a2' h).elim
    · rintro (rfl | rfl)
      · exact Or.inl hu1
      · exact Or.inr (Or.inl ⟨trivial, rfl⟩)
  have hNu1 : G₁.neighborFinset u₁' = {x₁', a₁', a₂'} := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, hG1_adj, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (hG | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
      · rcases hu1_nbr y.1 hG with rfl | rfl | rfl
        · exact Or.inl (Subtype.ext rfl)
        · exact Or.inr (Or.inl (Subtype.ext rfl))
        · exact Or.inr (Or.inr (Subtype.ext rfl))
      · exact (hu1x1' h).elim
      · exact (hu1a2' h).elim
      · exact (hu1a1' h).elim
      · exact (hu1a2' h).elim
    · rintro (rfl | rfl | rfl)
      · exact Or.inl hu1.symm
      · exact Or.inl hu1a1
      · exact Or.inl hu1a2
  have hNa2 : G₁.neighborFinset a₂' = {u₁', x₁', a₁'} := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, hG1_adj, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (hG | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨_, rfl⟩)
      · rcases ha2_nbr y.1 hG with hyu1 | hyb1 | hyb2
        · exact Or.inl (Subtype.ext hyu1)
        · exact (y.2 (hyb1 ▸ by simp [Q])).elim
        · exact (y.2 (hyb2 ▸ by simp [Q])).elim
      · exact (hx1a2' h.symm).elim
      · exact Or.inr (Or.inl rfl)
      · exact (ha1a2' h.symm).elim
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact Or.inl hu1a2.symm
      · exact Or.inr (Or.inr (Or.inl ⟨trivial, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨trivial, rfl⟩)))
  have hdx1 : G₁.degree x₁' = 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hNx1, Finset.card_pair hu1a2']
  have hdu1 : G₁.degree u₁' = 3 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hNu1, Finset.card_insert_of_notMem,
      Finset.card_pair ha1a2']
    simp [hx1a1', hx1a2']
  have hda2 : G₁.degree a₂' = 3 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hNa2, Finset.card_insert_of_notMem,
      Finset.card_pair hx1a1']
    simp [hu1x1', hu1a1']
  have hda1 : 3 ≤ G₁.degree a₁' := by
    have hsub : ({u₁', w₀', a₂'} : Finset {v : V // v ∉ Q}) ⊆ G₁.neighborFinset a₁' := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rw [SimpleGraph.mem_neighborFinset, hG1_adj]
      rcases hy with rfl | rfl | rfl
      · exact Or.inl hu1a1.symm
      · exact Or.inl ha1w0
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    have hcard3 : ({u₁', w₀', a₂'} : Finset {v : V // v ∉ Q}).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair]
      · exact fun h => ha2w0 (congrArg Subtype.val h).symm
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨fun h => hu1w0 (congrArg Subtype.val h), hu1a2'⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hcard3]
    exact Finset.card_le_card hsub
  have hother_noQ : ∀ y : {v : V // v ∉ Q}, y ≠ x₁' → y ≠ a₁' → y ≠ a₂' →
      ∀ q ∈ Q, ¬ G.Adj y.1 q := by
    intro y hyx1 hya1 hya2 q hq hadj
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · rcases (hx2_nbr y.1).mp hadj.symm with hy1 | hy2
      · exact hyx1 (Subtype.ext hy1)
      · exact y.2 (hy2 ▸ by simp [Q])
    · rcases hu2_nbr y.1 hadj.symm with hy | hy | hy
      · exact y.2 (hy ▸ by simp [Q])
      · exact y.2 (hy ▸ by simp [Q])
      · exact y.2 (hy ▸ by simp [Q])
    · rcases hb1_nbr y.1 hadj.symm with hy | hy | hy
      · exact y.2 (hy ▸ by simp [Q])
      · exact hya1 (Subtype.ext hy)
      · exact hya2 (Subtype.ext hy)
    · rcases hb2_nbr y.1 hadj.symm with hy | hy | hy
      · exact y.2 (hy ▸ by simp [Q])
      · exact hya1 (Subtype.ext hy)
      · exact hya2 (Subtype.ext hy)
  have hother_deg : ∀ y : {v : V // v ∉ Q}, y ≠ x₁' → y ≠ a₁' → y ≠ a₂' →
      G₁.degree y = G.degree y.1 := by
    intro y hyx1 hya1 hya2
    rw [addEdge_degree_other G₀ hya1 hya2, addEdge_degree_other (delGraph G Q) hyx1 hya2]
    exact delGraph_degree_eq_of_disjoint G Q y (hother_noQ y hyx1 hya1 hya2)
  have hLW1 : SatisfiesLW G₁ := by
    refine ⟨?_, ?_⟩
    · intro y
      by_cases hyx1 : y = x₁'
      · subst hyx1; omega
      · by_cases hya1 : y = a₁'
        · subst hya1; omega
        · by_cases hya2 : y = a₂'
          · subst hya2; omega
          · rw [hother_deg y hyx1 hya1 hya2]; exact hLW.1 y.1
    · intro v hv u w hvu hvw hu hw
      have hvu1 : v ≠ u₁' := by intro h; subst h; omega
      have hva1 : v ≠ a₁' := by intro h; subst h; omega
      have hva2 : v ≠ a₂' := by intro h; subst h; omega
      have huu1 : u ≠ u₁' := by intro h; subst h; omega
      have hua1 : u ≠ a₁' := by intro h; subst h; omega
      have hua2 : u ≠ a₂' := by intro h; subst h; omega
      have hwu1 : w ≠ u₁' := by intro h; subst h; omega
      have hwa1 : w ≠ a₁' := by intro h; subst h; omega
      have hwa2 : w ≠ a₂' := by intro h; subst h; omega
      have hvx1 : v ≠ x₁' := by
        intro h; subst h
        have hu_mem : u ∈ G₁.neighborFinset x₁' := (SimpleGraph.mem_neighborFinset _ _ _).mpr hvu
        rw [hNx1] at hu_mem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem
        rcases hu_mem with rfl | rfl
        · exact huu1 rfl
        · exact hua2 rfl
      have hux1 : u ≠ x₁' := by
        intro h; subst h
        have hv_mem : v ∈ G₁.neighborFinset x₁' := (SimpleGraph.mem_neighborFinset _ _ _).mpr hvu.symm
        rw [hNx1] at hv_mem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv_mem
        rcases hv_mem with rfl | rfl
        · exact hvu1 rfl
        · exact hva2 rfl
      have hwx1 : w ≠ x₁' := by
        intro h; subst h
        have hv_mem : v ∈ G₁.neighborFinset x₁' := (SimpleGraph.mem_neighborFinset _ _ _).mpr hvw.symm
        rw [hNx1] at hv_mem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv_mem
        rcases hv_mem with rfl | rfl
        · exact hvu1 rfl
        · exact hva2 rfl
      rw [hother_deg v hvx1 hva1 hva2] at hv
      rw [hother_deg u hux1 hua1 hua2] at hu
      rw [hother_deg w hwx1 hwa1 hwa2] at hw
      have hvuG : G.Adj v.1 u.1 := by
        rw [hG1_adj] at hvu
        rcases hvu with hG | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact hG
        · exact (hvx1 h).elim
        · exact (hva2 h).elim
        · exact (hva1 h).elim
        · exact (hva2 h).elim
      have hvwG : G.Adj v.1 w.1 := by
        rw [hG1_adj] at hvw
        rcases hvw with hG | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact hG
        · exact (hvx1 h).elim
        · exact (hva2 h).elim
        · exact (hva1 h).elim
        · exact (hva2 h).elim
      exact Subtype.ext (hLW.2 v.1 hv u.1 w.1 hvuG hvwG hu hw)
  apply hasLWReduction_of_lift G₁ hQne hLW1
  intro T hT
  by_cases hu1T : u₁' ∈ T
  · refine ⟨T.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ {u₂, b₁}, ?_, ?_⟩
    · intro y
      by_cases hyQ : y ∈ Q
      · simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hyQ
        rcases hyQ with rfl | rfl | rfl | rfl
        · exact ⟨u₂, Finset.mem_union_right _ (by simp), hu2.symm⟩
        · exact ⟨b₁, Finset.mem_union_right _ (by simp), hu2b1.symm⟩
        · exact ⟨u₂, Finset.mem_union_right _ (by simp), hu2b1⟩
        · exact ⟨u₂, Finset.mem_union_right _ (by simp), hu2b2⟩
      · by_cases hy1 : y = x₁
        · subst hy1
          exact ⟨u₁, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨u₁', hu1T, rfl⟩), hu1.symm⟩
        · by_cases hya1 : y = a₁
          · subst hya1
            exact ⟨u₁, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨u₁', hu1T, rfl⟩), hu1a1⟩
          · by_cases hya2 : y = a₂
            · subst hya2
              exact ⟨u₁, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨u₁', hu1T, rfl⟩), hu1a2⟩
            · obtain ⟨t, htT, hadj⟩ := hT ⟨y, hyQ⟩
              rw [hG1_adj] at hadj
              rcases hadj with hG | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
              · exact ⟨t.1, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨t, htT, rfl⟩), hG⟩
              · exact (hya2 (congrArg Subtype.val h)).elim
              · exact (hy1 (congrArg Subtype.val h)).elim
              · exact (hya2 (congrArg Subtype.val h)).elim
              · exact (hya1 (congrArg Subtype.val h)).elim
    · have h1 : (T.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ {u₂, b₁}).card ≤ T.card + 2 := by
        calc (T.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ {u₂, b₁}).card
            ≤ (T.map ⟨Subtype.val, Subtype.val_injective⟩).card + ({u₂, b₁} : Finset V).card :=
              Finset.card_union_le _ _
          _ ≤ T.card + 2 := by rw [Finset.card_map]; exact Nat.add_le_add_left Finset.card_le_two _
      omega
  · -- u₁' ∉ T ⇒ a₂' ∈ T (to dominate x₁') and (x₁' ∈ T ∨ a₁' ∈ T) (to dominate a₂')
    have ha2T : a₂' ∈ T := by
      obtain ⟨t, htT, hadj⟩ := hT x₁'
      have ht_mem : t ∈ G₁.neighborFinset x₁' := (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj.symm
      rw [hNx1] at ht_mem
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht_mem
      rcases ht_mem with rfl | rfl
      · exact (hu1T htT).elim
      · exact htT
    have hx1_or_a1 : x₁' ∈ T ∨ a₁' ∈ T := by
      obtain ⟨t, htT, hadj⟩ := hT a₂'
      have ht_mem : t ∈ G₁.neighborFinset a₂' := (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj.symm
      rw [hNa2] at ht_mem
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht_mem
      rcases ht_mem with rfl | rfl | rfl
      · exact (hu1T htT).elim
      · exact Or.inl htT
      · exact Or.inr htT
    rcases hx1_or_a1 with hx1T | ha1T
    · refine ⟨(T.erase x₁').map ⟨Subtype.val, Subtype.val_injective⟩ ∪ {u₁, u₂, b₁}, ?_, ?_⟩
      · intro y
        by_cases hyQ : y ∈ Q
        · simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hyQ
          rcases hyQ with rfl | rfl | rfl | rfl
          · exact ⟨u₂, Finset.mem_union_right _ (by simp), hu2.symm⟩
          · exact ⟨b₁, Finset.mem_union_right _ (by simp), hu2b1.symm⟩
          · exact ⟨u₂, Finset.mem_union_right _ (by simp), hu2b1⟩
          · exact ⟨u₂, Finset.mem_union_right _ (by simp), hu2b2⟩
        · by_cases hyu1 : y = u₁
          · subst hyu1
            exact ⟨a₂, Finset.mem_union_left _ (Finset.mem_map.mpr
              ⟨a₂', Finset.mem_erase.mpr ⟨hx1a2'.symm, ha2T⟩, rfl⟩), hu1a2.symm⟩
          · by_cases hyx1 : y = x₁
            · subst hyx1; exact ⟨u₁, Finset.mem_union_right _ (by simp), hu1.symm⟩
            · by_cases hya1 : y = a₁
              · subst hya1; exact ⟨u₁, Finset.mem_union_right _ (by simp), hu1a1⟩
              · by_cases hya2 : y = a₂
                · subst hya2; exact ⟨u₁, Finset.mem_union_right _ (by simp), hu1a2⟩
                · obtain ⟨t, htT, hadj⟩ := hT ⟨y, hyQ⟩
                  have htx1 : t ≠ x₁' := by
                    intro h; subst h
                    have hy_mem : ⟨y, hyQ⟩ ∈ G₁.neighborFinset x₁' :=
                      (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj
                    rw [hNx1] at hy_mem
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hy_mem
                    rcases hy_mem with h1 | h2
                    · exact hyu1 (congrArg Subtype.val h1)
                    · exact hya2 (congrArg Subtype.val h2)
                  rw [hG1_adj] at hadj
                  rcases hadj with hG | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
                  · exact ⟨t.1, Finset.mem_union_left _ (Finset.mem_map.mpr
                      ⟨t, Finset.mem_erase.mpr ⟨htx1, htT⟩, rfl⟩), hG⟩
                  · exact (hya2 (congrArg Subtype.val h)).elim
                  · exact (hyx1 (congrArg Subtype.val h)).elim
                  · exact (hya2 (congrArg Subtype.val h)).elim
                  · exact (hya1 (congrArg Subtype.val h)).elim
      · have h3 : ({u₁, u₂, b₁} : Finset V).card ≤ 3 := by
          calc ({u₁, u₂, b₁} : Finset V).card ≤ ({u₂, b₁} : Finset V).card + 1 := Finset.card_insert_le _ _
            _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1
        have h1 : ((T.erase x₁').map ⟨Subtype.val, Subtype.val_injective⟩ ∪ {u₁, u₂, b₁}).card ≤
            (T.erase x₁').card + 3 := by
          calc ((T.erase x₁').map ⟨Subtype.val, Subtype.val_injective⟩ ∪ {u₁, u₂, b₁}).card
              ≤ ((T.erase x₁').map ⟨Subtype.val, Subtype.val_injective⟩).card + ({u₁, u₂, b₁} : Finset V).card :=
                Finset.card_union_le _ _
            _ ≤ (T.erase x₁').card + 3 := by rw [Finset.card_map]; omega
        have h2 : (T.erase x₁').card = T.card - 1 := Finset.card_erase_of_mem hx1T
        have hpos : 0 < T.card := Finset.card_pos.mpr ⟨x₁', hx1T⟩
        omega
    · refine ⟨(T.erase a₂').map ⟨Subtype.val, Subtype.val_injective⟩ ∪ {u₁, u₂, b₁}, ?_, ?_⟩
      · intro y
        by_cases hyQ : y ∈ Q
        · simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hyQ
          rcases hyQ with rfl | rfl | rfl | rfl
          · exact ⟨u₂, Finset.mem_union_right _ (by simp), hu2.symm⟩
          · exact ⟨b₁, Finset.mem_union_right _ (by simp), hu2b1.symm⟩
          · exact ⟨u₂, Finset.mem_union_right _ (by simp), hu2b1⟩
          · exact ⟨u₂, Finset.mem_union_right _ (by simp), hu2b2⟩
        · by_cases hyu1 : y = u₁
          · subst hyu1
            exact ⟨a₁, Finset.mem_union_left _ (Finset.mem_map.mpr
              ⟨a₁', Finset.mem_erase.mpr ⟨ha1a2', ha1T⟩, rfl⟩), hu1a1.symm⟩
          · by_cases hyx1 : y = x₁
            · subst hyx1; exact ⟨u₁, Finset.mem_union_right _ (by simp), hu1.symm⟩
            · by_cases hya1 : y = a₁
              · subst hya1; exact ⟨u₁, Finset.mem_union_right _ (by simp), hu1a1⟩
              · by_cases hya2 : y = a₂
                · subst hya2; exact ⟨u₁, Finset.mem_union_right _ (by simp), hu1a2⟩
                · obtain ⟨t, htT, hadj⟩ := hT ⟨y, hyQ⟩
                  have hta2 : t ≠ a₂' := by
                    intro h; subst h
                    have hy_mem : ⟨y, hyQ⟩ ∈ G₁.neighborFinset a₂' :=
                      (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj
                    rw [hNa2] at hy_mem
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hy_mem
                    rcases hy_mem with h1 | h2 | h3
                    · exact hyu1 (congrArg Subtype.val h1)
                    · exact hyx1 (congrArg Subtype.val h2)
                    · exact hya1 (congrArg Subtype.val h3)
                  rw [hG1_adj] at hadj
                  rcases hadj with hG | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
                  · exact ⟨t.1, Finset.mem_union_left _ (Finset.mem_map.mpr
                      ⟨t, Finset.mem_erase.mpr ⟨hta2, htT⟩, rfl⟩), hG⟩
                  · exact (hya2 (congrArg Subtype.val h)).elim
                  · exact (hyx1 (congrArg Subtype.val h)).elim
                  · exact (hya2 (congrArg Subtype.val h)).elim
                  · exact (hya1 (congrArg Subtype.val h)).elim
      · have h3 : ({u₁, u₂, b₁} : Finset V).card ≤ 3 := by
          calc ({u₁, u₂, b₁} : Finset V).card ≤ ({u₂, b₁} : Finset V).card + 1 := Finset.card_insert_le _ _
            _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1
        have h1 : ((T.erase a₂').map ⟨Subtype.val, Subtype.val_injective⟩ ∪ {u₁, u₂, b₁}).card ≤
            (T.erase a₂').card + 3 := by
          calc ((T.erase a₂').map ⟨Subtype.val, Subtype.val_injective⟩ ∪ {u₁, u₂, b₁}).card
              ≤ ((T.erase a₂').map ⟨Subtype.val, Subtype.val_injective⟩).card + ({u₁, u₂, b₁} : Finset V).card :=
                Finset.card_union_le _ _
            _ ≤ (T.erase a₂').card + 3 := by rw [Finset.card_map]; omega
        have h2 : (T.erase a₂').card = T.card - 1 := Finset.card_erase_of_mem ha2T
        have hpos : 0 < T.card := Finset.card_pos.mpr ⟨a₂', ha2T⟩
        omega

/-- **Lam–Wei Lemma 5:**
If `G` satisfies Condition (1) (`SatisfiesLW G`) and has a `P₂` of degree-2 vertices `x₁ ~ x₂`
with outer neighbors `u₁, u₂` satisfying `|(N(u₁) ∪ N(u₂)) \ {u₁, x₁, x₂, u₂}| ≥ 3`, then
`HasLWReduction G`. -/
theorem lam_wei_lemma5 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hLW : SatisfiesLW G)
    {x₁ x₂ u₁ u₂ : V}
    (h12 : G.Adj x₁ x₂) (hd1 : G.degree x₁ = 2) (hd2 : G.degree x₂ = 2)
    (hu1 : G.Adj x₁ u₁) (hu1ne : u₁ ≠ x₂)
    (hu2 : G.Adj x₂ u₂) (hu2ne : u₂ ≠ x₁)
    (hS : 3 ≤ ((G.neighborFinset u₁ ∪ G.neighborFinset u₂) \ {u₁, x₁, x₂, u₂}).card) :
    HasLWReduction G := by
  let P : Finset V := {u₁, x₁, x₂, u₂}
  let A : Finset V := (G.neighborFinset u₁) \ P
  let B : Finset V := (G.neighborFinset u₂) \ P
  let S : Finset V := A ∪ B
  let M : Finset V := P ∪ S
  have hS_eq : S = (G.neighborFinset u₁ ∪ G.neighborFinset u₂) \ P := by
    ext v; simp only [S, A, B, Finset.mem_union, Finset.mem_sdiff]; tauto
  have hScard : 3 ≤ S.card := by rw [hS_eq]; exact hS
  have hx12_ne : x₁ ≠ x₂ := G.ne_of_adj h12
  have hu1x1_ne : u₁ ≠ x₁ := (G.ne_of_adj hu1).symm
  have hu2x2_ne : u₂ ≠ x₂ := (G.ne_of_adj hu2).symm
  have hdu1 : 3 ≤ G.degree u₁ := deg_ge_three_of_adj_p2 hLW h12 hd1 hd2 hu1 hu1ne
  have hdu2 : 3 ≤ G.degree u₂ := deg_ge_three_of_adj_p2 hLW h12.symm hd2 hd1 hu2 hu2ne
  have hx1_nbr : ∀ y : V, G.Adj x₁ y ↔ y = x₂ ∨ y = u₁ :=
    adj_iff_of_deg_two hd1 hu1ne.symm h12 hu1
  have hx2_nbr : ∀ y : V, G.Adj x₂ y ↔ y = x₁ ∨ y = u₂ :=
    adj_iff_of_deg_two hd2 hu2ne.symm h12.symm hu2
  have hP_disj_S : Disjoint P S := by
    rw [hS_eq]; exact Finset.disjoint_sdiff
  -- Branch 1: u₁ = u₂
  by_cases hu12 : u₁ = u₂
  · subst hu12
    let Q : Finset V := {x₁, x₂}
    have hQne : Q.Nonempty := ⟨x₁, by simp [Q]⟩
    have hQcard : Q.card = 2 := Finset.card_pair hx12_ne
    have hLW' : SatisfiesLW (delGraph G Q) := by
      apply satisfiesLW_delGraph_of_deg_ge_three hLW
      rintro ⟨v, hvQ⟩ ⟨q, hqQ, hvq⟩
      have hv_eq : v = u₁ := by
        simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hqQ
        rcases hqQ with rfl | rfl
        · rcases (hx1_nbr v).mp hvq.symm with rfl | rfl
          · exact (hvQ (by simp [Q])).elim
          · rfl
        · rcases (hx2_nbr v).mp hvq.symm with rfl | rfl
          · exact (hvQ (by simp [Q])).elim
          · rfl
      subst hv_eq
      rw [delGraph_degree_eq]
      have hsub : S ⊆ (G.neighborFinset v) \ Q := by
        intro w hw
        rw [hS_eq] at hw
        simp only [Finset.mem_sdiff, Finset.mem_union, SimpleGraph.mem_neighborFinset,
          P, Q, Finset.mem_insert, Finset.mem_singleton, not_or] at hw ⊢
        exact ⟨hw.1.elim id id, hw.2.2.1, hw.2.2.2.1⟩
      exact hScard.trans (Finset.card_le_card hsub)
    refine reduce_of_delGraph hQne hLW' (D₀ := {u₁}) ?_ ?_
    · intro x hx
      simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ⟨u₁, Finset.mem_singleton_self _, hu1.symm⟩
      · exact ⟨u₁, Finset.mem_singleton_self _, hu2.symm⟩
    · simp [hQcard]
  -- Now u₁ ≠ u₂, so P has cardinality 4
  have hPcard : P.card = 4 := by
    simp only [P]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hu2x2_ne.symm]
    · simp [hx12_ne, hu2ne.symm]
    · simp [hu1x1_ne, hu1ne, hu12]
  have hMcard : M.card = 4 + S.card := by
    rw [Finset.card_union_of_disjoint hP_disj_S, hPcard]
  have hP_nbr : ∀ x ∈ P, ∀ y : V, G.Adj x y → y ∈ M := by
    intro x hx y hxy
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · by_cases hyP : y ∈ P
      · exact Finset.mem_union_left _ hyP
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hxy, hyP⟩))
    · rcases (hx1_nbr y).mp hxy with rfl | rfl <;> exact Finset.mem_union_left _ (by simp [P])
    · rcases (hx2_nbr y).mp hxy with rfl | rfl <;> exact Finset.mem_union_left _ (by simp [P])
    · by_cases hyP : y ∈ P
      · exact Finset.mem_union_left _ hyP
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hxy, hyP⟩))
  -- Branch 2: u₁ ≠ u₂ and G.Adj u₁ u₂
  by_cases hadj12 : G.Adj u₁ u₂
  · by_cases hMclosed : ∀ z ∈ S, ∀ w : V, G.Adj z w → w ∈ M
    · refine reduce_of_closed hLW (Q := M) (D₀ := {u₁, u₂}) ⟨u₁, Finset.mem_union_left _ (by simp [P])⟩ ?_ ?_ ?_
      · intro x hx y hxy
        rcases Finset.mem_union.mp hx with hxP | hxS
        · exact hP_nbr x hxP y hxy
        · exact hMclosed x hxS y hxy
      · intro x hx
        rcases Finset.mem_union.mp hx with hxP | hxS
        · simp only [P, Finset.mem_insert, Finset.mem_singleton] at hxP
          rcases hxP with rfl | rfl | rfl | rfl
          · exact ⟨u₂, by simp, hadj12.symm⟩
          · exact ⟨u₁, by simp, hu1.symm⟩
          · exact ⟨u₂, by simp, hu2.symm⟩
          · exact ⟨u₁, by simp, hadj12⟩
        · rcases Finset.mem_union.mp hxS with hxA | hxB
          · exact ⟨u₁, by simp, (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp hxA).1⟩
          · exact ⟨u₂, by simp, (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp hxB).1⟩
      · have hle2 : ({u₁, u₂} : Finset V).card ≤ 2 := Finset.card_le_two
        omega
    · push Not at hMclosed
      obtain ⟨z₀, hz₀S, w₀, hz₀w₀, hw₀M⟩ := hMclosed
      let G' := delAddClique G P S
      have hG'_nonS : ∀ v : {v : V // v ∉ P}, v.1 ∉ S →
          G'.degree v = G.degree v.1 ∧ ∀ u, G'.Adj v u → G.Adj v.1 u.1 := by
        intro v hvS
        have hv_noP : ∀ q ∈ P, ¬ G.Adj v.1 q := by
          intro q hq hadj
          rcases Finset.mem_union.mp (hP_nbr q hq v.1 hadj.symm) with h1 | h2
          · exact v.2 h1
          · exact hvS h2
        have hedge : ∀ u : {v : V // v ∉ P}, G'.Adj v u ↔ G.Adj v.1 u.1 := by
          intro u
          simp only [G', delAddClique]
          constructor
          · rintro (hG | ⟨_, hvS', _⟩)
            · exact hG
            · exact (hvS hvS').elim
          · exact Or.inl
        have hdeg : G'.degree v = G.degree v.1 := by
          have hnf : G'.neighborFinset v = (delGraph G P).neighborFinset v := by
            ext u; rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]; exact hedge u
          rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf,
            SimpleGraph.card_neighborFinset_eq_degree, delGraph_degree_eq_of_disjoint G P v hv_noP]
        exact ⟨hdeg, fun u h => (hedge u).mp h⟩
      have hG'_inS : ∀ v : {v : V // v ∉ P}, v.1 ∈ S →
          2 ≤ G'.degree v ∧ (G'.degree v = 2 → S.card = 3 ∧ ∀ u, G'.Adj v u → u.1 ∈ S) := by
        intro v hvS
        let f : {v : V // v ∉ P} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
        have hsub : S.erase v.1 ⊆ (G'.neighborFinset v).map f := by
          intro y hy
          obtain ⟨hyne, hyS⟩ := Finset.mem_erase.mp hy
          have hyP : y ∉ P := Finset.disjoint_right.mp hP_disj_S hyS
          refine Finset.mem_map.mpr ⟨⟨y, hyP⟩, ?_, rfl⟩
          rw [SimpleGraph.mem_neighborFinset]
          exact Or.inr ⟨hyne.symm, hvS, hyS⟩
        have hcard_er : (S.erase v.1).card = S.card - 1 := Finset.card_erase_of_mem hvS
        have hge : S.card - 1 ≤ G'.degree v := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_map f, ← hcard_er]
          exact Finset.card_le_card hsub
        refine ⟨by omega, fun hdeg2 => ?_⟩
        have hS3 : S.card = 3 := by omega
        have heq : S.erase v.1 = (G'.neighborFinset v).map f := by
          apply Finset.eq_of_subset_of_card_le hsub
          rw [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree, hdeg2, hcard_er, hS3]
        refine ⟨hS3, fun u hvu => ?_⟩
        have hu_mem : u.1 ∈ S.erase v.1 := by
          rw [heq]
          exact Finset.mem_map.mpr ⟨u, (SimpleGraph.mem_neighborFinset _ _ _).mpr hvu, rfl⟩
        exact (Finset.mem_erase.mp hu_mem).2
      have hz₀P : z₀ ∉ P := Finset.disjoint_right.mp hP_disj_S hz₀S
      have hw₀P : w₀ ∉ P := fun h => hw₀M (Finset.mem_union_left _ h)
      have hw₀S : w₀ ∉ S := fun h => hw₀M (Finset.mem_union_right _ h)
      have hz₀_ge3 : 3 ≤ G'.degree ⟨z₀, hz₀P⟩ := by
        have h1 := (hG'_inS ⟨z₀, hz₀P⟩ hz₀S).1
        by_contra hlt
        have hd2z : G'.degree ⟨z₀, hz₀P⟩ = 2 := by omega
        have hw_in_S := ((hG'_inS ⟨z₀, hz₀P⟩ hz₀S).2 hd2z).2 ⟨w₀, hw₀P⟩ (Or.inl hz₀w₀)
        exact hw₀S hw_in_S
      have hLW' : SatisfiesLW G' := by
        refine ⟨?_, ?_⟩
        · intro v
          by_cases hvS : v.1 ∈ S
          · exact (hG'_inS v hvS).1
          · rw [(hG'_nonS v hvS).1]; exact hLW.1 v.1
        · intro v hv u w hvu hvw hu hw
          by_cases hvS : v.1 ∈ S
          · obtain ⟨hS3, hv_nbrS⟩ := (hG'_inS v hvS).2 hv
            have huS : u.1 ∈ S := hv_nbrS u hvu
            have hwS : w.1 ∈ S := hv_nbrS w hvw
            have hvz : v.1 ≠ z₀ := by
              intro h; have : v = ⟨z₀, hz₀P⟩ := Subtype.ext h; subst this; omega
            have huz : u.1 ≠ z₀ := by
              intro h; have : u = ⟨z₀, hz₀P⟩ := Subtype.ext h; subst this; omega
            have hwz : w.1 ≠ z₀ := by
              intro h; have : w = ⟨z₀, hz₀P⟩ := Subtype.ext h; subst this; omega
            have huv_ne : u.1 ≠ v.1 := fun h => G'.ne_of_adj hvu.symm (Subtype.ext h)
            have hwv_ne : w.1 ≠ v.1 := fun h => G'.ne_of_adj hvw.symm (Subtype.ext h)
            let T := (S.erase z₀).erase v.1
            have hTcard : T.card = 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hvz, hvS⟩),
                Finset.card_erase_of_mem hz₀S, hS3]
            obtain ⟨t, ht⟩ := Finset.card_eq_one.mp hTcard
            have huT : u.1 ∈ T := Finset.mem_erase.mpr ⟨huv_ne, Finset.mem_erase.mpr ⟨huz, huS⟩⟩
            have hwT : w.1 ∈ T := Finset.mem_erase.mpr ⟨hwv_ne, Finset.mem_erase.mpr ⟨hwz, hwS⟩⟩
            rw [ht, Finset.mem_singleton] at huT hwT
            exact Subtype.ext (huT.trans hwT.symm)
          · have huS : u.1 ∉ S := by
              intro h
              exact hvS (((hG'_inS u h).2 hu).2 v hvu.symm)
            have hwS : w.1 ∉ S := by
              intro h
              exact hvS (((hG'_inS w h).2 hw).2 v hvw.symm)
            rw [(hG'_nonS v hvS).1] at hv
            rw [(hG'_nonS u huS).1] at hu
            rw [(hG'_nonS w hwS).1] at hw
            exact Subtype.ext (hLW.2 v.1 hv u.1 w.1
              ((hG'_nonS v hvS).2 u hvu) ((hG'_nonS v hvS).2 w hvw) hu hw)
      refine ⟨P, G', inferInstance, ⟨u₁, by simp [P]⟩, hLW'.1, hLW'.2, ?_⟩
      have hle := totalDominationNumber_le_of_fourCycleReduction
        (x₁ := u₁) (x₂ := x₁) (x₃ := x₂) (x₄ := u₂)
        hu1.symm hu2 hadj12 (G' := G')
        (fun a b hab => by
          rcases hab with hG | ⟨_, haS, hbS⟩
          · exact Or.inl hG
          · refine Or.inr ⟨?_, ?_⟩
            · rcases Finset.mem_union.mp haS with haA | haB
              · exact Or.inl ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp haA).1)
              · exact Or.inr ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp haB).1)
            · rcases Finset.mem_union.mp hbS with hbA | hbB
              · exact Or.inl ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp hbA).1)
              · exact Or.inr ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp hbB).1))
        (hasNoIsolated_of_satisfiesLW hLW')
      omega
  -- Branch 3: u₁ ≠ u₂ and ¬ G.Adj u₁ u₂
  have hAcard : 2 ≤ A.card := by
    have heq : A = (G.neighborFinset u₁).erase x₁ := by
      ext y
      simp only [A, Finset.mem_sdiff, Finset.mem_erase, SimpleGraph.mem_neighborFinset,
        P, Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor
      · rintro ⟨hu1y, _, hyx1, _, _⟩; exact ⟨hyx1, hu1y⟩
      · rintro ⟨hyx1, hu1y⟩
        refine ⟨hu1y, (G.ne_of_adj hu1y).symm, hyx1, ?_, ?_⟩
        · intro h; subst h
          rcases (hx2_nbr u₁).mp hu1y.symm with rfl | rfl
          · exact hu1x1_ne rfl
          · exact hu12 rfl
        · intro h; subst h; exact hadj12 hu1y
    rw [heq, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr hu1.symm),
      SimpleGraph.card_neighborFinset_eq_degree]
    omega
  have hBcard : 2 ≤ B.card := by
    have heq : B = (G.neighborFinset u₂).erase x₂ := by
      ext y
      simp only [B, Finset.mem_sdiff, Finset.mem_erase, SimpleGraph.mem_neighborFinset,
        P, Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor
      · rintro ⟨hu2y, _, _, hyx2, _⟩; exact ⟨hyx2, hu2y⟩
      · rintro ⟨hyx2, hu2y⟩
        refine ⟨hu2y, ?_, ?_, hyx2, (G.ne_of_adj hu2y).symm⟩
        · intro h; subst h; exact hadj12 hu2y.symm
        · intro h; subst h
          rcases (hx1_nbr u₂).mp hu2y.symm with rfl | rfl
          · exact hu2x2_ne rfl
          · exact hu12 rfl
    rw [heq, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr hu2.symm),
      SimpleGraph.card_neighborFinset_eq_degree]
    omega
  let G' := delAddBipartite G P A B
  by_cases hLW' : SatisfiesLW G'
  · refine ⟨P, G', inferInstance, ⟨u₁, by simp [P]⟩, hLW'.1, hLW'.2, ?_⟩
    have hle := totalDominationNumber_le_of_fourPathReduction
      (x₁ := u₁) (x₂ := x₁) (x₃ := x₂) (x₄ := u₂)
      hu1.symm h12 hu2 (G' := G')
      (fun _ _ hG => Or.inl hG)
      (fun a b hab => by
        rcases hab with hG | ⟨_, ⟨haA, hbB⟩ | ⟨haB, hbA⟩⟩
        · exact Or.inl hG
        · exact Or.inr (Or.inl ⟨(SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp haA).1,
            (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp hbB).1⟩)
        · exact Or.inr (Or.inr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp haB).1,
            (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp hbA).1⟩))
      (hasNoIsolated_of_satisfiesLW hLW')
    omega
  -- If M is closed, reduce_of_closed works directly!
  by_cases hMclosed : ∀ z ∈ S, ∀ w : V, G.Adj z w → w ∈ M
  · have hMcl : ∀ x ∈ M, ∀ y : V, G.Adj x y → y ∈ M := by
      intro x hx y hxy
      rcases Finset.mem_union.mp hx with hxP | hxS
      · exact hP_nbr x hxP y hxy
      · exact hMclosed x hxS y hxy
    by_cases hAB : (A ∩ B).Nonempty
    · obtain ⟨w, hw⟩ := hAB
      obtain ⟨hwA, hwB⟩ := Finset.mem_inter.mp hw
      have hwu1 : G.Adj u₁ w := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp hwA).1
      have hwu2 : G.Adj u₂ w := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp hwB).1
      refine reduce_of_closed hLW (Q := M) (D₀ := {u₁, u₂, w})
        ⟨u₁, Finset.mem_union_left _ (by simp [P])⟩ hMcl ?_ ?_
      · intro x hx
        rcases Finset.mem_union.mp hx with hxP | hxS
        · simp only [P, Finset.mem_insert, Finset.mem_singleton] at hxP
          rcases hxP with rfl | rfl | rfl | rfl
          · exact ⟨w, by simp, hwu1.symm⟩
          · exact ⟨u₁, by simp, hu1.symm⟩
          · exact ⟨u₂, by simp, hu2.symm⟩
          · exact ⟨w, by simp, hwu2.symm⟩
        · rcases Finset.mem_union.mp hxS with hxA | hxB
          · exact ⟨u₁, by simp, (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp hxA).1⟩
          · exact ⟨u₂, by simp, (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp hxB).1⟩
      · have hle3 : ({u₁, u₂, w} : Finset V).card ≤ 3 := by
          calc ({u₁, u₂, w} : Finset V).card ≤ ({u₂, w} : Finset V).card + 1 := Finset.card_insert_le _ _
            _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1
        omega
    · have hdisj : Disjoint A B := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hAB)
      obtain ⟨a₁, ha₁A⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      obtain ⟨b₁, hb₁B⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
      have ha1u1 : G.Adj u₁ a₁ := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp ha₁A).1
      have hb1u2 : G.Adj u₂ b₁ := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp hb₁B).1
      refine reduce_of_closed hLW (Q := M) (D₀ := {u₁, u₂, a₁, b₁})
        ⟨u₁, Finset.mem_union_left _ (by simp [P])⟩ hMcl ?_ ?_
      · intro x hx
        rcases Finset.mem_union.mp hx with hxP | hxS
        · simp only [P, Finset.mem_insert, Finset.mem_singleton] at hxP
          rcases hxP with rfl | rfl | rfl | rfl
          · exact ⟨a₁, by simp, ha1u1.symm⟩
          · exact ⟨u₁, by simp, hu1.symm⟩
          · exact ⟨u₂, by simp, hu2.symm⟩
          · exact ⟨b₁, by simp, hb1u2.symm⟩
        · rcases Finset.mem_union.mp hxS with hxA | hxB
          · exact ⟨u₁, by simp, (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp hxA).1⟩
          · exact ⟨u₂, by simp, (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp hxB).1⟩
      · have hS4 : 4 ≤ S.card := by
          rw [Finset.card_union_of_disjoint hdisj]; omega
        have hle4 : ({u₁, u₂, a₁, b₁} : Finset V).card ≤ 4 := by
          calc ({u₁, u₂, a₁, b₁} : Finset V).card
              ≤ ({u₂, a₁, b₁} : Finset V).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({a₁, b₁} : Finset V).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
            _ ≤ 2 + 1 + 1 := Nat.add_le_add_right (Nat.add_le_add_right Finset.card_le_two 1) 1
        omega
  -- Now ¬ SatisfiesLW G' and M is not closed: forces K_{2,2} with 1 exit vertex z₀!
  push Not at hMclosed
  obtain ⟨z₀, hz₀S, w₀, hz₀w₀, hw₀M⟩ := hMclosed
  have hG'_nonS : ∀ v : {v : V // v ∉ P}, v.1 ∉ S →
      G'.degree v = G.degree v.1 ∧ ∀ u, G'.Adj v u → G.Adj v.1 u.1 := by
    intro v hvS
    have hv_noP : ∀ q ∈ P, ¬ G.Adj v.1 q := by
      intro q hq hadj
      rcases Finset.mem_union.mp (hP_nbr q hq v.1 hadj.symm) with h1 | h2
      · exact v.2 h1
      · exact hvS h2
    have hedge : ∀ u : {v : V // v ∉ P}, G'.Adj v u ↔ G.Adj v.1 u.1 := by
      intro u
      simp only [G', delAddBipartite]
      constructor
      · rintro (hG | ⟨_, ⟨hvA, _⟩ | ⟨hvB, _⟩⟩)
        · exact hG
        · exact (hvS (Finset.mem_union_left _ hvA)).elim
        · exact (hvS (Finset.mem_union_right _ hvB)).elim
      · exact Or.inl
    have hdeg : G'.degree v = G.degree v.1 := by
      have hnf : G'.neighborFinset v = (delGraph G P).neighborFinset v := by
        ext u; rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]; exact hedge u
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf,
        SimpleGraph.card_neighborFinset_eq_degree, delGraph_degree_eq_of_disjoint G P v hv_noP]
    exact ⟨hdeg, fun u h => (hedge u).mp h⟩
  let f : {v : V // v ∉ P} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hG'_inAB : ∀ v : {v : V // v ∉ P}, v.1 ∈ A → v.1 ∈ B →
      2 ≤ G'.degree v ∧ (G'.degree v = 2 → S.card = 3 ∧ ∀ u, G'.Adj v u → u.1 ∈ S) := by
    intro v hvA hvB
    have hsub : S.erase v.1 ⊆ (G'.neighborFinset v).map f := by
      intro y hy
      obtain ⟨hyne, hyS⟩ := Finset.mem_erase.mp hy
      have hyP : y ∉ P := Finset.disjoint_right.mp hP_disj_S hyS
      refine Finset.mem_map.mpr ⟨⟨y, hyP⟩, ?_, rfl⟩
      rw [SimpleGraph.mem_neighborFinset]
      rcases Finset.mem_union.mp hyS with hyA | hyB
      · exact Or.inr ⟨hyne.symm, Or.inr ⟨hvB, hyA⟩⟩
      · exact Or.inr ⟨hyne.symm, Or.inl ⟨hvA, hyB⟩⟩
    have hcard_er : (S.erase v.1).card = S.card - 1 :=
      Finset.card_erase_of_mem (Finset.mem_union_left _ hvA)
    have hge : S.card - 1 ≤ G'.degree v := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_map f, ← hcard_er]
      exact Finset.card_le_card hsub
    refine ⟨by omega, fun hdeg2 => ?_⟩
    have hS3 : S.card = 3 := by omega
    have heq : S.erase v.1 = (G'.neighborFinset v).map f := by
      apply Finset.eq_of_subset_of_card_le hsub
      rw [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree, hdeg2, hcard_er, hS3]
    refine ⟨hS3, fun u hvu => ?_⟩
    have hu_mem : u.1 ∈ S.erase v.1 := by
      rw [heq]; exact Finset.mem_map.mpr ⟨u, (SimpleGraph.mem_neighborFinset _ _ _).mpr hvu, rfl⟩
    exact (Finset.mem_erase.mp hu_mem).2
  have hG'_inAonly : ∀ v : {v : V // v ∉ P}, v.1 ∈ A → v.1 ∉ B →
      2 ≤ G'.degree v ∧ (G'.degree v = 2 → B.card = 2 ∧ ∀ u, G'.Adj v u → u.1 ∈ B) := by
    intro v hvA hvB
    have hsub : B ⊆ (G'.neighborFinset v).map f := by
      intro y hyB
      have hyP : y ∉ P := Finset.disjoint_right.mp hP_disj_S (Finset.mem_union_right _ hyB)
      have hne : v.1 ≠ y := fun h => hvB (h ▸ hyB)
      refine Finset.mem_map.mpr ⟨⟨y, hyP⟩, ?_, rfl⟩
      rw [SimpleGraph.mem_neighborFinset]
      exact Or.inr ⟨hne, Or.inl ⟨hvA, hyB⟩⟩
    have hge : B.card ≤ G'.degree v := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_map f]
      exact Finset.card_le_card hsub
    refine ⟨by omega, fun hdeg2 => ?_⟩
    have hB2 : B.card = 2 := by omega
    have heq : B = (G'.neighborFinset v).map f := by
      apply Finset.eq_of_subset_of_card_le hsub
      rw [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree, hdeg2, hB2]
    refine ⟨hB2, fun u hvu => ?_⟩
    rw [heq]
    exact Finset.mem_map.mpr ⟨u, (SimpleGraph.mem_neighborFinset _ _ _).mpr hvu, rfl⟩
  have hG'_inBonly : ∀ v : {v : V // v ∉ P}, v.1 ∈ B → v.1 ∉ A →
      2 ≤ G'.degree v ∧ (G'.degree v = 2 → A.card = 2 ∧ ∀ u, G'.Adj v u → u.1 ∈ A) := by
    intro v hvB hvA
    have hsub : A ⊆ (G'.neighborFinset v).map f := by
      intro y hyA
      have hyP : y ∉ P := Finset.disjoint_right.mp hP_disj_S (Finset.mem_union_left _ hyA)
      have hne : v.1 ≠ y := fun h => hvA (h ▸ hyA)
      refine Finset.mem_map.mpr ⟨⟨y, hyP⟩, ?_, rfl⟩
      rw [SimpleGraph.mem_neighborFinset]
      exact Or.inr ⟨hne, Or.inr ⟨hvB, hyA⟩⟩
    have hge : A.card ≤ G'.degree v := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_map f]
      exact Finset.card_le_card hsub
    refine ⟨by omega, fun hdeg2 => ?_⟩
    have hA2 : A.card = 2 := by omega
    have heq : A = (G'.neighborFinset v).map f := by
      apply Finset.eq_of_subset_of_card_le hsub
      rw [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree, hdeg2, hA2]
    refine ⟨hA2, fun u hvu => ?_⟩
    rw [heq]
    exact Finset.mem_map.mpr ⟨u, (SimpleGraph.mem_neighborFinset _ _ _).mpr hvu, rfl⟩
  have hG'_inS : ∀ v : {v : V // v ∉ P}, v.1 ∈ S →
      2 ≤ G'.degree v ∧ (G'.degree v = 2 → ∀ u, G'.Adj v u → u.1 ∈ S) := by
    intro v hvS
    rcases Finset.mem_union.mp hvS with hvA | hvB
    · by_cases hvB : v.1 ∈ B
      · exact ⟨(hG'_inAB v hvA hvB).1, fun h => ((hG'_inAB v hvA hvB).2 h).2⟩
      · exact ⟨(hG'_inAonly v hvA hvB).1, fun h u hu =>
          Finset.mem_union_right _ (((hG'_inAonly v hvA hvB).2 h).2 u hu)⟩
    · by_cases hvA : v.1 ∈ A
      · exact ⟨(hG'_inAB v hvA hvB).1, fun h => ((hG'_inAB v hvA hvB).2 h).2⟩
      · exact ⟨(hG'_inBonly v hvB hvA).1, fun h u hu =>
          Finset.mem_union_left _ (((hG'_inBonly v hvB hvA).2 h).2 u hu)⟩
  have hmin' : ∀ v : {v : V // v ∉ P}, 2 ≤ G'.degree v := by
    intro v
    by_cases hvS : v.1 ∈ S
    · exact (hG'_inS v hvS).1
    · rw [(hG'_nonS v hvS).1]; exact hLW.1 v.1
  have hfail' : ¬ (∀ v, G'.degree v = 2 →
      ∀ u w, G'.Adj v u → G'.Adj v w → G'.degree u = 2 → G'.degree w = 2 → u = w) :=
    fun h => hLW' ⟨hmin', h⟩
  push Not at hfail'
  obtain ⟨v, hdv, a, b, hva, hvb, hda, hdb, hab⟩ := hfail'
  have hvS : v.1 ∈ S := by
    by_contra hvS
    have haS : a.1 ∉ S := fun h => hvS ((hG'_inS a h).2 hda v hva.symm)
    have hbS : b.1 ∉ S := fun h => hvS ((hG'_inS b h).2 hdb v hvb.symm)
    rw [(hG'_nonS v hvS).1] at hdv
    rw [(hG'_nonS a haS).1] at hda
    rw [(hG'_nonS b hbS).1] at hdb
    exact hab (Subtype.ext (hLW.2 v.1 hdv a.1 b.1
      ((hG'_nonS v hvS).2 a hva) ((hG'_nonS v hvS).2 b hvb) hda hdb))
  have haS : a.1 ∈ S := (hG'_inS v hvS).2 hdv a hva
  have hbS : b.1 ∈ S := (hG'_inS v hvS).2 hdv b hvb
  have hz₀P : z₀ ∉ P := Finset.disjoint_right.mp hP_disj_S hz₀S
  have hw₀P : w₀ ∉ P := fun h => hw₀M (Finset.mem_union_left _ h)
  have hw₀S : w₀ ∉ S := fun h => hw₀M (Finset.mem_union_right _ h)
  have hz₀_ge3 : 3 ≤ G'.degree ⟨z₀, hz₀P⟩ := by
    have h1 := (hG'_inS ⟨z₀, hz₀P⟩ hz₀S).1
    by_contra hlt
    have hd2z : G'.degree ⟨z₀, hz₀P⟩ = 2 := by omega
    exact hw₀S ((hG'_inS ⟨z₀, hz₀P⟩ hz₀S).2 hd2z ⟨w₀, hw₀P⟩ (Or.inl hz₀w₀))
  have hv_ne_z₀ : v.1 ≠ z₀ := fun h => by
    have : v = ⟨z₀, hz₀P⟩ := Subtype.ext h; subst this; omega
  have ha_ne_z₀ : a.1 ≠ z₀ := fun h => by
    have : a = ⟨z₀, hz₀P⟩ := Subtype.ext h; subst this; omega
  have hb_ne_z₀ : b.1 ≠ z₀ := fun h => by
    have : b = ⟨z₀, hz₀P⟩ := Subtype.ext h; subst this; omega
  have hva_ne : v.1 ≠ a.1 := fun h => G'.loopless.irrefl v (by rw [← Subtype.ext h] at hva; exact hva)
  have hvb_ne : v.1 ≠ b.1 := fun h => G'.loopless.irrefl v (by rw [← Subtype.ext h] at hvb; exact hvb)
  have hab_ne : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
  have hS4 : 4 ≤ S.card := by
    have hsub : ({v.1, a.1, b.1, z₀} : Finset V) ⊆ S := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> assumption
    have hcard4 : ({v.1, a.1, b.1, z₀} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hb_ne_z₀]
      · simp [hab_ne, ha_ne_z₀]
      · simp [hva_ne, hvb_ne, hv_ne_z₀]
    rw [← hcard4]; exact Finset.card_le_card hsub
  have hv_notAB : ¬ (v.1 ∈ A ∧ v.1 ∈ B) := fun ⟨hA, hB⟩ => by
    have := ((hG'_inAB v hA hB).2 hdv).1; omega
  have ha_notAB : ¬ (a.1 ∈ A ∧ a.1 ∈ B) := fun ⟨hA, hB⟩ => by
    have := ((hG'_inAB a hA hB).2 hda).1; omega
  have hb_notAB : ¬ (b.1 ∈ A ∧ b.1 ∈ B) := fun ⟨hA, hB⟩ => by
    have := ((hG'_inAB b hA hB).2 hdb).1; omega
  -- Helper: given exact A = {a₁, a₂}, B = {b₁, b₂} disjoint, derive neighbor constraints for k22_asymm
  rcases Finset.mem_union.mp hvS with hvA | hvB
  · -- v.1 ∈ A \ B ⇒ B = {a.1, b.1}, A = {z₀, v.1}
    have hvB : v.1 ∉ B := fun h => hv_notAB ⟨hvA, h⟩
    obtain ⟨hB2, hv_nbrB⟩ := (hG'_inAonly v hvA hvB).2 hdv
    have haB : a.1 ∈ B := hv_nbrB a hva
    have hbB : b.1 ∈ B := hv_nbrB b hvb
    have haA : a.1 ∉ A := fun h => ha_notAB ⟨h, haB⟩
    have hbA : b.1 ∉ A := fun h => hb_notAB ⟨h, hbB⟩
    obtain ⟨hA2, ha_nbrA⟩ := (hG'_inBonly a haB haA).2 hda
    obtain ⟨_, hb_nbrA⟩ := (hG'_inBonly b hbB hbA).2 hdb
    have hBeq : B = {a.1, b.1} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> assumption
      · rw [hB2, Finset.card_pair hab_ne]
    have hz₀A : z₀ ∈ A := by
      rcases Finset.mem_union.mp hz₀S with h | h
      · exact h
      · rw [hBeq] at h
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h1 | h2
        · exact (ha_ne_z₀ h1.symm).elim
        · exact (hb_ne_z₀ h2.symm).elim
    have hAeq : A = {z₀, v.1} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> assumption
      · rw [hA2, Finset.card_pair hv_ne_z₀.symm]
    refine lam_wei_lemma5_k22_asymm hLW
      (u₁ := u₁) (x₁ := x₁) (x₂ := x₂) (u₂ := u₂)
      (a₁ := z₀) (a₂ := v.1) (b₁ := a.1) (b₂ := b.1) (w₀ := w₀)
      h12 hu1 hu2 hd1 hd2
      ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp hz₀A).1)
      ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp hvA).1)
      ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp haB).1)
      ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp hbB).1)
      ?_ ?_ ?_ ?_ ?_ hz₀w₀ ?_
    · intro y hy
      by_cases hyP : y ∈ P
      · simp only [P, Finset.mem_insert, Finset.mem_singleton] at hyP
        rcases hyP with rfl | rfl | rfl | rfl
        · exact (G.loopless.irrefl _ hy).elim
        · exact Or.inl rfl
        · rcases (hx2_nbr u₁).mp hy.symm with rfl | rfl
          · exact (hu1x1_ne rfl).elim
          · exact (hu12 rfl).elim
        · exact (hadj12 hy).elim
      · have hyA : y ∈ A := Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hy, hyP⟩
        rw [hAeq] at hyA
        simp only [Finset.mem_insert, Finset.mem_singleton] at hyA
        exact Or.inr hyA
    · intro y hy
      by_cases hyP : y ∈ P
      · simp only [P, Finset.mem_insert, Finset.mem_singleton] at hyP
        rcases hyP with rfl | rfl | rfl | rfl
        · exact (hadj12 hy.symm).elim
        · rcases (hx1_nbr u₂).mp hy.symm with rfl | rfl
          · exact (hu2x2_ne rfl).elim
          · exact (hu12 rfl).elim
        · exact Or.inl rfl
        · exact (G.loopless.irrefl _ hy).elim
      · have hyB : y ∈ B := Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hy, hyP⟩
        rw [hBeq] at hyB
        simp only [Finset.mem_insert, Finset.mem_singleton] at hyB
        exact Or.inr hyB
    · intro y hy
      by_cases hyP : y ∈ P
      · simp only [P, Finset.mem_insert, Finset.mem_singleton] at hyP
        rcases hyP with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · rcases (hx1_nbr v.1).mp hy.symm with h | h
          · exact (v.2 (h ▸ by simp [P])).elim
          · exact (v.2 (h ▸ by simp [P])).elim
        · rcases (hx2_nbr v.1).mp hy.symm with h | h
          · exact (v.2 (h ▸ by simp [P])).elim
          · exact (v.2 (h ▸ by simp [P])).elim
        · exact (hvB (Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hy.symm, v.2⟩)).elim
      · have hyB := hv_nbrB ⟨y, hyP⟩ (Or.inl hy)
        rw [hBeq] at hyB
        simp only [Finset.mem_insert, Finset.mem_singleton] at hyB
        exact Or.inr hyB
    · intro y hy
      by_cases hyP : y ∈ P
      · simp only [P, Finset.mem_insert, Finset.mem_singleton] at hyP
        rcases hyP with rfl | rfl | rfl | rfl
        · exact (haA (Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hy.symm, a.2⟩)).elim
        · rcases (hx1_nbr a.1).mp hy.symm with h | h
          · exact (a.2 (h ▸ by simp [P])).elim
          · exact (a.2 (h ▸ by simp [P])).elim
        · rcases (hx2_nbr a.1).mp hy.symm with h | h
          · exact (a.2 (h ▸ by simp [P])).elim
          · exact (a.2 (h ▸ by simp [P])).elim
        · exact Or.inl rfl
      · have hyA := ha_nbrA ⟨y, hyP⟩ (Or.inl hy)
        rw [hAeq] at hyA
        simp only [Finset.mem_insert, Finset.mem_singleton] at hyA
        exact Or.inr hyA
    · intro y hy
      by_cases hyP : y ∈ P
      · simp only [P, Finset.mem_insert, Finset.mem_singleton] at hyP
        rcases hyP with rfl | rfl | rfl | rfl
        · exact (hbA (Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hy.symm, b.2⟩)).elim
        · rcases (hx1_nbr b.1).mp hy.symm with h | h
          · exact (b.2 (h ▸ by simp [P])).elim
          · exact (b.2 (h ▸ by simp [P])).elim
        · rcases (hx2_nbr b.1).mp hy.symm with h | h
          · exact (b.2 (h ▸ by simp [P])).elim
          · exact (b.2 (h ▸ by simp [P])).elim
        · exact Or.inl rfl
      · have hyA := hb_nbrA ⟨y, hyP⟩ (Or.inl hy)
        rw [hAeq] at hyA
        simp only [Finset.mem_insert, Finset.mem_singleton] at hyA
        exact Or.inr hyA
    · have hnotP : ∀ x : V, x ∉ P → x ≠ u₁ ∧ x ≠ x₁ ∧ x ≠ x₂ ∧ x ≠ u₂ := by
        intro x hx; simp only [P, Finset.mem_insert, Finset.mem_singleton, not_or] at hx; exact hx
      have hnotS : ∀ x : V, x ∉ S → x ≠ z₀ ∧ x ≠ v.1 ∧ x ≠ a.1 ∧ x ≠ b.1 := by
        intro x hx
        exact ⟨fun h => hx (h ▸ hz₀S), fun h => hx (h ▸ hvS), fun h => hx (h ▸ haS), fun h => hx (h ▸ hbS)⟩
      obtain ⟨hz1, hz2, hz3, hz4⟩ := hnotP z₀ hz₀P
      obtain ⟨hv1, hv2, hv3, hv4⟩ := hnotP v.1 v.2
      obtain ⟨ha1, ha2, ha3, ha4⟩ := hnotP a.1 a.2
      obtain ⟨hb1, hb2, hb3, hb4⟩ := hnotP b.1 b.2
      obtain ⟨hw1, hw2, hw3, hw4⟩ := hnotP w₀ hw₀P
      obtain ⟨hwz, hwv, hwa, hwb⟩ := hnotS w₀ hw₀S
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      refine ⟨⟨hu1x1_ne, hu1ne, hu12, hz1.symm, hv1.symm, ha1.symm, hb1.symm, hw1.symm⟩,
        ⟨hx12_ne, hu2ne.symm, hz2.symm, hv2.symm, ha2.symm, hb2.symm, hw2.symm⟩,
        ⟨hu2x2_ne.symm, hz3.symm, hv3.symm, ha3.symm, hb3.symm, hw3.symm⟩,
        ⟨hz4.symm, hv4.symm, ha4.symm, hb4.symm, hw4.symm⟩,
        ⟨hv_ne_z₀.symm, ha_ne_z₀.symm, hb_ne_z₀.symm, hwz.symm⟩,
        ⟨hva_ne, hvb_ne, hwv.symm⟩,
        ⟨hab_ne, hwa.symm⟩, hwb.symm⟩
  · -- Symmetric case: v.1 ∈ B \ A ⇒ A = {a.1, b.1}, B = {z₀, v.1}
    have hvA : v.1 ∉ A := fun h => hv_notAB ⟨h, hvB⟩
    obtain ⟨hA2, hv_nbrA⟩ := (hG'_inBonly v hvB hvA).2 hdv
    have haA : a.1 ∈ A := hv_nbrA a hva
    have hbA : b.1 ∈ A := hv_nbrA b hvb
    have haB : a.1 ∉ B := fun h => ha_notAB ⟨haA, h⟩
    have hbB : b.1 ∉ B := fun h => hb_notAB ⟨hbA, h⟩
    obtain ⟨hB2, ha_nbrB⟩ := (hG'_inAonly a haA haB).2 hda
    obtain ⟨_, hb_nbrB⟩ := (hG'_inAonly b hbA hbB).2 hdb
    have hAeq : A = {a.1, b.1} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> assumption
      · rw [hA2, Finset.card_pair hab_ne]
    have hz₀B : z₀ ∈ B := by
      rcases Finset.mem_union.mp hz₀S with h | h
      · rw [hAeq] at h
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h1 | h2
        · exact (ha_ne_z₀ h1.symm).elim
        · exact (hb_ne_z₀ h2.symm).elim
      · exact h
    have hBeq : B = {z₀, v.1} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> assumption
      · rw [hB2, Finset.card_pair hv_ne_z₀.symm]
    refine lam_wei_lemma5_k22_asymm hLW
      (u₁ := u₂) (x₁ := x₂) (x₂ := x₁) (u₂ := u₁)
      (a₁ := z₀) (a₂ := v.1) (b₁ := a.1) (b₂ := b.1) (w₀ := w₀)
      h12.symm hu2 hu1 hd2 hd1
      ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp hz₀B).1)
      ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp hvB).1)
      ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp haA).1)
      ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp hbA).1)
      ?_ ?_ ?_ ?_ ?_ hz₀w₀ ?_
    · intro y hy
      by_cases hyP : y ∈ P
      · simp only [P, Finset.mem_insert, Finset.mem_singleton] at hyP
        rcases hyP with rfl | rfl | rfl | rfl
        · exact (hadj12 hy.symm).elim
        · rcases (hx1_nbr u₂).mp hy.symm with rfl | rfl
          · exact (hu2x2_ne rfl).elim
          · exact (hu12 rfl).elim
        · exact Or.inl rfl
        · exact (G.loopless.irrefl _ hy).elim
      · have hyB : y ∈ B := Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hy, hyP⟩
        rw [hBeq] at hyB
        simp only [Finset.mem_insert, Finset.mem_singleton] at hyB
        exact Or.inr hyB
    · intro y hy
      by_cases hyP : y ∈ P
      · simp only [P, Finset.mem_insert, Finset.mem_singleton] at hyP
        rcases hyP with rfl | rfl | rfl | rfl
        · exact (G.loopless.irrefl _ hy).elim
        · exact Or.inl rfl
        · rcases (hx2_nbr u₁).mp hy.symm with rfl | rfl
          · exact (hu1x1_ne rfl).elim
          · exact (hu12 rfl).elim
        · exact (hadj12 hy).elim
      · have hyA : y ∈ A := Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hy, hyP⟩
        rw [hAeq] at hyA
        simp only [Finset.mem_insert, Finset.mem_singleton] at hyA
        exact Or.inr hyA
    · intro y hy
      by_cases hyP : y ∈ P
      · simp only [P, Finset.mem_insert, Finset.mem_singleton] at hyP
        rcases hyP with rfl | rfl | rfl | rfl
        · exact (hvA (Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hy.symm, v.2⟩)).elim
        · rcases (hx1_nbr v.1).mp hy.symm with h | h
          · exact (v.2 (h ▸ by simp [P])).elim
          · exact (v.2 (h ▸ by simp [P])).elim
        · rcases (hx2_nbr v.1).mp hy.symm with h | h
          · exact (v.2 (h ▸ by simp [P])).elim
          · exact (v.2 (h ▸ by simp [P])).elim
        · exact Or.inl rfl
      · have hyA := hv_nbrA ⟨y, hyP⟩ (Or.inl hy)
        rw [hAeq] at hyA
        simp only [Finset.mem_insert, Finset.mem_singleton] at hyA
        exact Or.inr hyA
    · intro y hy
      by_cases hyP : y ∈ P
      · simp only [P, Finset.mem_insert, Finset.mem_singleton] at hyP
        rcases hyP with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · rcases (hx1_nbr a.1).mp hy.symm with h | h
          · exact (a.2 (h ▸ by simp [P])).elim
          · exact (a.2 (h ▸ by simp [P])).elim
        · rcases (hx2_nbr a.1).mp hy.symm with h | h
          · exact (a.2 (h ▸ by simp [P])).elim
          · exact (a.2 (h ▸ by simp [P])).elim
        · exact (haB (Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hy.symm, a.2⟩)).elim
      · have hyB := ha_nbrB ⟨y, hyP⟩ (Or.inl hy)
        rw [hBeq] at hyB
        simp only [Finset.mem_insert, Finset.mem_singleton] at hyB
        exact Or.inr hyB
    · intro y hy
      by_cases hyP : y ∈ P
      · simp only [P, Finset.mem_insert, Finset.mem_singleton] at hyP
        rcases hyP with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · rcases (hx1_nbr b.1).mp hy.symm with h | h
          · exact (b.2 (h ▸ by simp [P])).elim
          · exact (b.2 (h ▸ by simp [P])).elim
        · rcases (hx2_nbr b.1).mp hy.symm with h | h
          · exact (b.2 (h ▸ by simp [P])).elim
          · exact (b.2 (h ▸ by simp [P])).elim
        · exact (hbB (Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hy.symm, b.2⟩)).elim
      · have hyB := hb_nbrB ⟨y, hyP⟩ (Or.inl hy)
        rw [hBeq] at hyB
        simp only [Finset.mem_insert, Finset.mem_singleton] at hyB
        exact Or.inr hyB
    · have hnotP : ∀ x : V, x ∉ P → x ≠ u₁ ∧ x ≠ x₁ ∧ x ≠ x₂ ∧ x ≠ u₂ := by
        intro x hx; simp only [P, Finset.mem_insert, Finset.mem_singleton, not_or] at hx; exact hx
      have hnotS : ∀ x : V, x ∉ S → x ≠ z₀ ∧ x ≠ v.1 ∧ x ≠ a.1 ∧ x ≠ b.1 := by
        intro x hx
        exact ⟨fun h => hx (h ▸ hz₀S), fun h => hx (h ▸ hvS), fun h => hx (h ▸ haS), fun h => hx (h ▸ hbS)⟩
      obtain ⟨hz1, hz2, hz3, hz4⟩ := hnotP z₀ hz₀P
      obtain ⟨hv1, hv2, hv3, hv4⟩ := hnotP v.1 v.2
      obtain ⟨ha1, ha2, ha3, ha4⟩ := hnotP a.1 a.2
      obtain ⟨hb1, hb2, hb3, hb4⟩ := hnotP b.1 b.2
      obtain ⟨hw1, hw2, hw3, hw4⟩ := hnotP w₀ hw₀P
      obtain ⟨hwz, hwv, hwa, hwb⟩ := hnotS w₀ hw₀S
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      refine ⟨⟨hu2x2_ne, hu2ne, Ne.symm hu12, hz4.symm, hv4.symm, ha4.symm, hb4.symm, hw4.symm⟩,
        ⟨hx12_ne.symm, hu1ne.symm, hz3.symm, hv3.symm, ha3.symm, hb3.symm, hw3.symm⟩,
        ⟨hu1x1_ne.symm, hz2.symm, hv2.symm, ha2.symm, hb2.symm, hw2.symm⟩,
        ⟨hz1.symm, hv1.symm, ha1.symm, hb1.symm, hw1.symm⟩,
        ⟨hv_ne_z₀.symm, ha_ne_z₀.symm, hb_ne_z₀.symm, hwz.symm⟩,
        ⟨hva_ne, hvb_ne, hwv.symm⟩,
        ⟨hab_ne, hwa.symm⟩, hwb.symm⟩

/-! ## 6. Reusable Block-Reduction Lemmas for Lam–Wei Lemma 6 -/

/-- **Block Reduction 1 (`reduce_of_single_exit_block`):**
If `Q₀` is nonempty, every edge leaving `Q₀` goes to a single vertex `v ∉ Q₀`, `v` has at least
one neighbor in `Q₀`, and `D₀` dominates `insert v Q₀` with `2 * D₀.card ≤ Q₀.card`, then
`HasLWReduction G` (assuming `SatisfiesLW G` and `NoLem5P2 G`). -/
lemma reduce_of_single_exit_block {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hLW : SatisfiesLW G) (hno5 : NoLem5P2 G)
    {Q₀ D₀ : Finset V} {v : V}
    (hQ₀ : Q₀.Nonempty) (hvQ₀ : v ∉ Q₀)
    (hexit : ∀ x ∈ Q₀, ∀ z : V, z ∉ Q₀ → G.Adj x z → z = v)
    (hvy : ∃ y ∈ Q₀, G.Adj v y)
    (hdom : ∀ x ∈ insert v Q₀, ∃ d ∈ D₀, G.Adj d x)
    (hcard : 2 * D₀.card ≤ Q₀.card) :
    HasLWReduction G := by
  let H₀ := delGraph G Q₀
  let v' : {x : V // x ∉ Q₀} := ⟨v, hvQ₀⟩
  have hother_noQ : ∀ z : {x : V // x ∉ Q₀}, z ≠ v' → ∀ q ∈ Q₀, ¬ G.Adj z.1 q := by
    intro z hzv q hq hadj
    exact hzv (Subtype.ext (hexit q hq z.1 z.2 hadj.symm))
  have hother_deg : ∀ z : {x : V // x ∉ Q₀}, z ≠ v' → H₀.degree z = G.degree z.1 := fun z hzv =>
    delGraph_degree_eq_of_disjoint G Q₀ z (hother_noQ z hzv)
  -- Case 1: H₀ already satisfies SatisfiesLW
  by_cases hLW₀ : SatisfiesLW H₀
  · exact reduce_of_delGraph hQ₀ hLW₀ (fun x hx => hdom x (Finset.mem_insert_of_mem hx)) hcard
  -- Case 2: H₀.degree v' = 0 ⇒ insert v Q₀ is closed
  by_cases hdv0 : H₀.degree v' = 0
  · refine reduce_of_closed hLW (Q := insert v Q₀) (D₀ := D₀) ⟨v, Finset.mem_insert_self _ _⟩ ?_ hdom ?_
    · intro x hx y hxy
      rcases Finset.mem_insert.mp hx with rfl | hxQ
      · by_contra hy
        have hyQ : y ∉ Q₀ := fun h => hy (Finset.mem_insert_of_mem h)
        have hmem : ⟨y, hyQ⟩ ∈ H₀.neighborFinset v' := (SimpleGraph.mem_neighborFinset _ _ _).mpr hxy
        have hpos : 0 < H₀.degree v' := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨⟨y, hyQ⟩, hmem⟩
        omega
      · by_cases hyQ : y ∈ Q₀
        · exact Finset.mem_insert_of_mem hyQ
        · exact Finset.mem_insert.mpr (Or.inl (hexit x hxQ y hyQ hxy))
    · rw [Finset.card_insert_of_notMem hvQ₀]; omega
  -- Case 3: H₀.degree v' = 1 ⇒ addEdge Lemma 2
  by_cases hdv1 : H₀.degree v' = 1
  · have hpos : 0 < (H₀.neighborFinset v').card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
    obtain ⟨w', hw'⟩ := Finset.card_pos.mp hpos
    have hvw' : H₀.Adj v' w' := (SimpleGraph.mem_neighborFinset _ _ _).mp hw'
    have hvw_ne : w' ≠ v' := (H₀.ne_of_adj hvw').symm
    have hdw' : 2 ≤ H₀.degree w' := by rw [hother_deg w' hvw_ne]; exact hLW.1 w'.1
    obtain ⟨w'', hww'', hw''_ne_v⟩ := exists_other_neighbor_of_deg_ge_two (a := v') hdw'
    have hww''_ne : w'' ≠ w' := (H₀.ne_of_adj hww'').symm
    have hnadj_vw'' : ¬ G.Adj v w''.1 := by
      intro hadj
      have hEq : w'' = w' := adj_eq_of_deg_one hdv1 hvw' hadj
      exact hww''_ne hEq
    have hv_ne_w'' : v ≠ w''.1 := fun h => hw''_ne_v (Subtype.ext h.symm)
    have hLW' : SatisfiesLW (addEdge H₀ v' w'') := by
      apply satisfiesLW_addEdge_of_deg1_ge3 hLW hvQ₀ w''.2 w'.2 hv_ne_w'' hnadj_vw''
        hvw'.symm hww'' hdv1 ?_ hdw'
      · intro z hzv _ _
        exact Or.inr (hother_deg z (fun h => hzv (congrArg Subtype.val h)))
      · rw [addEdge_degree_right H₀ hw''_ne_v.symm hnadj_vw'', hother_deg w'' hw''_ne_v]
        have := hLW.1 w''.1; omega
    exact reduce_of_addEdge_lemma2 hQ₀ hvQ₀ w''.2 w'.2 hv_ne_w'' hnadj_vw'' hvw'.symm hww''
      hdv1 hLW' hdom hcard
  -- Case 4: H₀.degree v' ≥ 3 is impossible since H₀ would satisfy SatisfiesLW
  have hdv2 : H₀.degree v' = 2 := by
    by_contra hne2
    have hge3 : 3 ≤ H₀.degree v' := by omega
    apply hLW₀
    apply satisfiesLW_delGraph_of_deg_ge_three hLW
    rintro z ⟨q, hq, hzq⟩
    have hzv : z = v' := Subtype.ext (hexit q hq z.1 z.2 hzq.symm)
    subst hzv; exact hge3
  -- Extract the two distinct H₀-neighbors v₁', v₂' of v'
  have hpos1 : 0 < (H₀.neighborFinset v').card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
  obtain ⟨v₁', hv₁'mem⟩ := Finset.card_pos.mp hpos1
  have hvv1' : H₀.Adj v' v₁' := (SimpleGraph.mem_neighborFinset _ _ _).mp hv₁'mem
  obtain ⟨v₂', hvv2', hv2_ne_v1⟩ := exists_other_neighbor_of_deg_ge_two (a := v₁') (by omega : 2 ≤ H₀.degree v')
  have hv1_ne_v2 : v₁' ≠ v₂' := hv2_ne_v1.symm
  have hv1_ne_v : v₁' ≠ v' := (H₀.ne_of_adj hvv1').symm
  have hv2_ne_v : v₂' ≠ v' := (H₀.ne_of_adj hvv2').symm
  have hv_nbr : ∀ z : {x : V // x ∉ Q₀}, H₀.Adj v' z ↔ z = v₁' ∨ z = v₂' :=
    adj_iff_of_deg_two hdv2 hv1_ne_v2 hvv1' hvv2'
  -- Since min deg of H₀ is ≥ 2 and ¬ SatisfiesLW H₀, there is a P₃ of deg-2 vertices in H₀
  have hminH₀ : ∀ z : {x : V // x ∉ Q₀}, 2 ≤ H₀.degree z := by
    intro z
    by_cases hzv : z = v'
    · subst hzv; omega
    · rw [hother_deg z hzv]; exact hLW.1 z.1
  have hfailH₀ : ¬ (∀ z, H₀.degree z = 2 →
      ∀ a b, H₀.Adj z a → H₀.Adj z b → H₀.degree a = 2 → H₀.degree b = 2 → a = b) :=
    fun h => hLW₀ ⟨hminH₀, h⟩
  push Not at hfailH₀
  obtain ⟨p, hdp, a, b, hpa, hpb, hda, hdb, hab⟩ := hfailH₀
  -- Subcase 5a: G.Adj v₁'.1 v₂'.1 ⇒ both v₁', v₂' have G-degree 2, so Q₀ ∪ {v, v₁, v₂} is closed!
  by_cases hv12_adj : G.Adj v₁'.1 v₂'.1
  · have hboth2 : G.degree v₁'.1 = 2 ∧ G.degree v₂'.1 = 2 := by
      have hp_eq : p = v' ∨ a = v' ∨ b = v' := by
        by_contra hnone
        push Not at hnone
        obtain ⟨hpv, hav, hbv⟩ := hnone
        rw [hother_deg p hpv] at hdp
        rw [hother_deg a hav] at hda
        rw [hother_deg b hbv] at hdb
        exact hab (Subtype.ext (hLW.2 p.1 hdp a.1 b.1 hpa hpb hda hdb))
      rcases hp_eq with rfl | rfl | rfl
      · have ha_ne : a ≠ v' := (H₀.ne_of_adj hpa).symm
        have hb_ne : b ≠ v' := (H₀.ne_of_adj hpb).symm
        rw [hother_deg a ha_ne] at hda
        rw [hother_deg b hb_ne] at hdb
        rcases (hv_nbr a).mp hpa with rfl | rfl
        · rcases (hv_nbr b).mp hpb with rfl | rfl
          · exact (hab rfl).elim
          · exact ⟨hda, hdb⟩
        · rcases (hv_nbr b).mp hpb with rfl | rfl
          · exact ⟨hdb, hda⟩
          · exact (hab rfl).elim
      · have hp_ne : p ≠ v' := H₀.ne_of_adj hpa
        have hb_ne : b ≠ v' := fun h => hab h.symm
        rw [hother_deg p hp_ne] at hdp
        rw [hother_deg b hb_ne] at hdb
        rcases (hv_nbr p).mp hpa.symm with rfl | rfl
        · have hp_nbr := adj_iff_of_deg_two hdp (fun h => hv2_ne_v (Subtype.ext h.symm)) hvv1'.symm hv12_adj
          rcases (hp_nbr b.1).mp hpb with hb_eq | hb_eq
          · exact (hb_ne (Subtype.ext hb_eq)).elim
          · exact ⟨hdp, hb_eq ▸ hdb⟩
        · have hp_nbr := adj_iff_of_deg_two hdp (fun h => hv1_ne_v (Subtype.ext h.symm)) hvv2'.symm hv12_adj.symm
          rcases (hp_nbr b.1).mp hpb with hb_eq | hb_eq
          · exact (hb_ne (Subtype.ext hb_eq)).elim
          · exact ⟨hb_eq ▸ hdb, hdp⟩
      · have hp_ne : p ≠ v' := H₀.ne_of_adj hpb
        have ha_ne : a ≠ v' := hab
        rw [hother_deg p hp_ne] at hdp
        rw [hother_deg a ha_ne] at hda
        rcases (hv_nbr p).mp hpb.symm with rfl | rfl
        · have hp_nbr := adj_iff_of_deg_two hdp (fun h => hv2_ne_v (Subtype.ext h.symm)) hvv1'.symm hv12_adj
          rcases (hp_nbr a.1).mp hpa with ha_eq | ha_eq
          · exact (ha_ne (Subtype.ext ha_eq)).elim
          · exact ⟨hdp, ha_eq ▸ hda⟩
        · have hp_nbr := adj_iff_of_deg_two hdp (fun h => hv1_ne_v (Subtype.ext h.symm)) hvv2'.symm hv12_adj.symm
          rcases (hp_nbr a.1).mp hpa with ha_eq | ha_eq
          · exact (ha_ne (Subtype.ext ha_eq)).elim
          · exact ⟨ha_eq ▸ hda, hdp⟩
    obtain ⟨hdv1G, hdv2G⟩ := hboth2
    have hv1_nbrG : ∀ x : V, G.Adj v₁'.1 x ↔ x = v ∨ x = v₂'.1 :=
      adj_iff_of_deg_two hdv1G (fun h => hv2_ne_v (Subtype.ext h.symm)) hvv1'.symm hv12_adj
    have hv2_nbrG : ∀ x : V, G.Adj v₂'.1 x ↔ x = v ∨ x = v₁'.1 :=
      adj_iff_of_deg_two hdv2G (fun h => hv1_ne_v (Subtype.ext h.symm)) hvv2'.symm hv12_adj.symm
    let Q := insert v₂'.1 (insert v₁'.1 (insert v Q₀))
    have hv1_not : v₁'.1 ∉ insert v Q₀ := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨fun h => hv1_ne_v (Subtype.ext h), v₁'.2⟩
    have hv2_not : v₂'.1 ∉ insert v₁'.1 (insert v Q₀) := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨fun h => hv2_ne_v1 (Subtype.ext h), fun h => hv2_ne_v (Subtype.ext h), v₂'.2⟩
    have hQcard : Q.card = Q₀.card + 3 := by
      simp only [Q]
      rw [Finset.card_insert_of_notMem hv2_not, Finset.card_insert_of_notMem hv1_not,
        Finset.card_insert_of_notMem hvQ₀]
    refine reduce_of_closed hLW (Q := Q) (D₀ := insert v D₀) ⟨v, by simp [Q]⟩ ?_ ?_ ?_
    · intro x hx y hxy
      simp only [Q, Finset.mem_insert] at hx ⊢
      rcases hx with rfl | rfl | rfl | hxQ
      · rcases (hv2_nbrG y).mp hxy with rfl | rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)
      · rcases (hv1_nbrG y).mp hxy with rfl | rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inl rfl
      · by_cases hyQ : y ∈ Q₀
        · exact Or.inr (Or.inr (Or.inr hyQ))
        · rcases (hv_nbr ⟨y, hyQ⟩).mp hxy with h1 | h2
          · exact Or.inr (Or.inl (congrArg Subtype.val h1))
          · exact Or.inl (congrArg Subtype.val h2)
      · by_cases hyQ : y ∈ Q₀
        · exact Or.inr (Or.inr (Or.inr hyQ))
        · exact Or.inr (Or.inr (Or.inl (hexit x hxQ y hyQ hxy)))
    · intro x hx
      simp only [Q, Finset.mem_insert] at hx
      rcases hx with rfl | rfl | rfl | hxQ
      · exact ⟨v, Finset.mem_insert_self _ _, hvv2'⟩
      · exact ⟨v, Finset.mem_insert_self _ _, hvv1'⟩
      · obtain ⟨d, hd, hdx⟩ := hdom x (Finset.mem_insert_self _ _)
        exact ⟨d, Finset.mem_insert_of_mem hd, hdx⟩
      · obtain ⟨d, hd, hdx⟩ := hdom x (Finset.mem_insert_of_mem hxQ)
        exact ⟨d, Finset.mem_insert_of_mem hd, hdx⟩
    · have hle : (insert v D₀).card ≤ D₀.card + 1 := Finset.card_insert_le _ _
      omega
  -- Subcase 5b: ¬ G.Adj v₁'.1 v₂'.1
  -- Helper for diamond reduction when one of (v₁', v₂') has a deg-2 other neighbor r'
  have diamond_of_p2 : ∀ (u₁' u₂' : {x : V // x ∉ Q₀}),
      u₁' ≠ u₂' → H₀.Adj v' u₁' → H₀.Adj v' u₂' → ¬ G.Adj u₁'.1 u₂'.1 →
      (∀ z : {x : V // x ∉ Q₀}, H₀.Adj v' z ↔ z = u₁' ∨ z = u₂') →
      G.degree u₁'.1 = 2 →
      (∃ r' : {x : V // x ∉ Q₀}, r' ≠ v' ∧ H₀.Adj u₁' r' ∧ G.degree r'.1 = 2) →
      HasLWReduction G := by
    intro u₁' u₂' hu12 hvu1 hvu2 hnadj12 hvnbr hdu1 ⟨r', hr'v, hu1r', hdr'⟩
    have hu1_ne_v : u₁' ≠ v' := (H₀.ne_of_adj hvu1).symm
    have hu2_ne_v : u₂' ≠ v' := (H₀.ne_of_adj hvu2).symm
    have hr'_ne_u1 : r' ≠ u₁' := (H₀.ne_of_adj hu1r').symm
    have hr'_ne_u2 : r' ≠ u₂' := fun h => hnadj12 (h ▸ hu1r')
    have hu1_nbrG : ∀ x : V, G.Adj u₁'.1 x ↔ x = v ∨ x = r'.1 :=
      adj_iff_of_deg_two hdu1 (fun h => hr'v (Subtype.ext h.symm)) hvu1.symm hu1r'
    obtain ⟨q, hrq, hq_ne_u1⟩ := exists_other_neighbor_of_deg_ge_two (a := u₁'.1) (by omega : 2 ≤ G.degree r'.1)
    have hq_deg3 : 3 ≤ G.degree q :=
      deg_ge_three_of_adj_p2 hLW hu1r'.symm hdr' hdu1 hrq hq_ne_u1
    have hq_notQ : q ∉ Q₀ := fun hqQ => hother_noQ r' hr'v q hqQ hrq
    have hnr_v : ¬ G.Adj v r'.1 := fun h => by
      rcases (hvnbr r').mp h with h1 | h2
      · exact hr'_ne_u1 h1
      · exact hr'_ne_u2 h2
    have hq_ne_v : q ≠ v := fun h => hnr_v (h ▸ hrq.symm)
    have hq_ne_r : q ≠ r'.1 := (G.ne_of_adj hrq).symm
    have hq_eq_u2 : q = u₂'.1 := by
      by_contra hq_ne_u2
      obtain ⟨y, hyQ, hvy_adj⟩ := hvy
      have hq_no_v : ¬ G.Adj q v := fun h => by
        rcases (hvnbr ⟨q, hq_notQ⟩).mp h.symm with h1 | h2
        · exact hq_ne_u1 (congrArg Subtype.val h1)
        · exact hq_ne_u2 (congrArg Subtype.val h2)
      have hq_no_u1 : ¬ G.Adj q u₁'.1 := fun h => by
        rcases (hu1_nbrG q).mp h.symm with rfl | rfl
        · exact hq_ne_v rfl
        · exact hq_ne_r rfl
      obtain ⟨t, hqt, ht_ne_r, ht_ne_u2⟩ :=
        exists_third_neighbor_of_deg_ge_three (v := q) (a := r'.1) (b := u₂'.1) hq_deg3
      have ht_ne_v : t ≠ v := fun h => hq_no_v (h ▸ hqt)
      have ht_ne_u1 : t ≠ u₁'.1 := fun h => hq_no_u1 (h ▸ hqt)
      have ht_ne_q : t ≠ q := (G.ne_of_adj hqt).symm
      have ht_notQ : t ∉ Q₀ := fun htQ => hother_noQ ⟨q, hq_notQ⟩ (fun h => hq_ne_v (congrArg Subtype.val h)) t htQ hqt
      have hy_ne_t : y ≠ t := fun h => ht_notQ (h ▸ hyQ)
      have hy_ne_u2 : y ≠ u₂'.1 := fun h => u₂'.2 (h ▸ hyQ)
      have hyP : y ∉ ({v, u₁'.1, r'.1, q} : Finset V) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hvQ₀ (h ▸ hyQ), fun h => u₁'.2 (h ▸ hyQ),
          fun h => r'.2 (h ▸ hyQ), fun h => hq_notQ (h ▸ hyQ)⟩
      have hu2P : u₂'.1 ∉ ({v, u₁'.1, r'.1, q} : Finset V) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hu2_ne_v (Subtype.ext h), fun h => hu12 (Subtype.ext h.symm),
          fun h => hr'_ne_u2 (Subtype.ext h.symm), Ne.symm hq_ne_u2⟩
      have htP : t ∉ ({v, u₁'.1, r'.1, q} : Finset V) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨ht_ne_v, ht_ne_u1, ht_ne_r, ht_ne_q⟩
      exact noLem5P2_false_of_three hno5 hu1r' hdu1 hdr' hvu1.symm
        (fun h => hr'v (Subtype.ext h.symm)) hrq hq_ne_u1
        hy_ne_u2 hy_ne_t (Ne.symm ht_ne_u2) hyP hu2P htP
        (Or.inl hvy_adj) (Or.inl hvu2) (Or.inr hqt)
    subst hq_eq_u2
    have hLW' : SatisfiesLW (addEdge H₀ v' r') := by
      apply satisfiesLW_addEdge_diamond hLW hvQ₀ r'.2 (fun h => hr'v (Subtype.ext h.symm)) hnr_v
        hdv2 (by rw [hother_deg r' hr'v]; exact hdr')
      intro z hzv _
      exact Or.inr (hother_deg z (fun h => hzv (congrArg Subtype.val h)))
    exact reduce_of_addEdge_diamond hQ₀ hvQ₀ r'.2 u₁'.2 u₂'.2
      (fun h => hr'v (Subtype.ext h.symm)) (fun h => hu12 (Subtype.ext h)) hnr_v
      hvu1.symm hu1r' hvu2.symm hrq.symm hdv2
      (by rw [hother_deg r' hr'v]; exact hdr')
      (by rw [hother_deg u₁' hu1_ne_v]; exact hdu1)
      hLW' (fun x hx => hdom x (Finset.mem_insert_of_mem hx)) hcard
  -- Check if v₁' or v₂' has a deg-2 other neighbor
  by_cases h1p2 : G.degree v₁'.1 = 2 ∧ ∃ r' : {x : V // x ∉ Q₀}, r' ≠ v' ∧ H₀.Adj v₁' r' ∧ G.degree r'.1 = 2
  · exact diamond_of_p2 v₁' v₂' hv1_ne_v2 hvv1' hvv2' hv12_adj hv_nbr h1p2.1 h1p2.2
  by_cases h2p2 : G.degree v₂'.1 = 2 ∧ ∃ r' : {x : V // x ∉ Q₀}, r' ≠ v' ∧ H₀.Adj v₂' r' ∧ G.degree r'.1 = 2
  · exact diamond_of_p2 v₂' v₁' hv2_ne_v1 hvv2' hvv1' (fun h => hv12_adj h.symm)
      (fun z => (hv_nbr z).trans or_comm) h2p2.1 h2p2.2
  -- Otherwise, v' MUST be the middle of the P₃ in H₀, so G.degree v₁'.1 = 2 ∧ G.degree v₂'.1 = 2
  have hboth2 : G.degree v₁'.1 = 2 ∧ G.degree v₂'.1 = 2 := by
    by_cases hpv : p = v'
    · subst hpv
      have ha_ne : a ≠ v' := (H₀.ne_of_adj hpa).symm
      have hb_ne : b ≠ v' := (H₀.ne_of_adj hpb).symm
      rw [hother_deg a ha_ne] at hda
      rw [hother_deg b hb_ne] at hdb
      rcases (hv_nbr a).mp hpa with rfl | rfl
      · rcases (hv_nbr b).mp hpb with rfl | rfl
        · exact (hab rfl).elim
        · exact ⟨hda, hdb⟩
      · rcases (hv_nbr b).mp hpb with rfl | rfl
        · exact ⟨hdb, hda⟩
        · exact (hab rfl).elim
    · rw [hother_deg p hpv] at hdp
      by_cases hav : a = v'
      · subst hav
        have hbv : b ≠ v' := fun h => hab h.symm
        rw [hother_deg b hbv] at hdb
        rcases (hv_nbr p).mp hpa.symm with rfl | rfl
        · exact (h1p2 ⟨hdp, b, hbv, hpb, hdb⟩).elim
        · exact (h2p2 ⟨hdp, b, hbv, hpb, hdb⟩).elim
      · by_cases hbv : b = v'
        · subst hbv
          rw [hother_deg a hav] at hda
          rcases (hv_nbr p).mp hpb.symm with rfl | rfl
          · exact (h1p2 ⟨hdp, a, hav, hpa, hda⟩).elim
          · exact (h2p2 ⟨hdp, a, hav, hpa, hda⟩).elim
        · rw [hother_deg a hav] at hda
          rw [hother_deg b hbv] at hdb
          exact (hab (Subtype.ext (hLW.2 p.1 hdp a.1 b.1 hpa hpb hda hdb))).elim
  obtain ⟨hdv1G, hdv2G⟩ := hboth2
  -- Extract other neighbors r₁, r₂ of v₁', v₂' (both have G-degree ≥ 3!)
  obtain ⟨r₁, hv1r1, hr1_ne_v⟩ := exists_other_neighbor_of_deg_ge_two (a := v) (by omega : 2 ≤ G.degree v₁'.1)
  obtain ⟨r₂, hv2r2, hr2_ne_v⟩ := exists_other_neighbor_of_deg_ge_two (a := v) (by omega : 2 ≤ G.degree v₂'.1)
  have hr1_notQ : r₁ ∉ Q₀ := fun h => hother_noQ v₁' hv1_ne_v r₁ h hv1r1
  have hr2_notQ : r₂ ∉ Q₀ := fun h => hother_noQ v₂' hv2_ne_v r₂ h hv2r2
  have hdr1 : 3 ≤ G.degree r₁ := by
    have hge := hLW.1 r₁
    by_contra hlt
    exact h1p2 ⟨hdv1G, ⟨r₁, hr1_notQ⟩, fun h => hr1_ne_v (congrArg Subtype.val h), hv1r1, by dsimp only; omega⟩
  have hdr2 : 3 ≤ G.degree r₂ := by
    have hge := hLW.1 r₂
    by_contra hlt
    exact h2p2 ⟨hdv2G, ⟨r₂, hr2_notQ⟩, fun h => hr2_ne_v (congrArg Subtype.val h), hv2r2, by dsimp only; omega⟩
  have hr1_ne_v1 : r₁ ≠ v₁'.1 := (G.ne_of_adj hv1r1).symm
  have hr1_ne_v2 : r₁ ≠ v₂'.1 := fun h => hv12_adj (h ▸ hv1r1)
  have hr2_ne_v2 : r₂ ≠ v₂'.1 := (G.ne_of_adj hv2r2).symm
  have hr2_ne_v1 : r₂ ≠ v₁'.1 := fun h => hv12_adj (h ▸ hv2r2).symm
  have hv1_nbrG : ∀ x : V, G.Adj v₁'.1 x ↔ x = v ∨ x = r₁ :=
    adj_iff_of_deg_two hdv1G hr1_ne_v.symm hvv1'.symm hv1r1
  have hv2_nbrG : ∀ x : V, G.Adj v₂'.1 x ↔ x = v ∨ x = r₂ :=
    adj_iff_of_deg_two hdv2G hr2_ne_v.symm hvv2'.symm hv2r2
  -- Subcase (1): r₁ = r₂ ⇒ Q = insert v Q₀, G' = addEdge (delGraph G Q) v₁ v₂, Lemma 2(iv)!
  by_cases hr12 : r₁ = r₂
  · subst hr12
    let Q := insert v Q₀
    let H₁ := delGraph G Q
    have hv1Q : v₁'.1 ∉ Q := by
      simp only [Q, Finset.mem_insert, not_or]; exact ⟨fun h => hv1_ne_v (Subtype.ext h), v₁'.2⟩
    have hv2Q : v₂'.1 ∉ Q := by
      simp only [Q, Finset.mem_insert, not_or]; exact ⟨fun h => hv2_ne_v (Subtype.ext h), v₂'.2⟩
    have hr1Q : r₁ ∉ Q := by simp [Q, hr1_ne_v, hr1_notQ]
    let v₁'' : {x : V // x ∉ Q} := ⟨v₁'.1, hv1Q⟩
    let v₂'' : {x : V // x ∉ Q} := ⟨v₂'.1, hv2Q⟩
    let r₁'' : {x : V // x ∉ Q} := ⟨r₁, hr1Q⟩
    let G' := addEdge H₁ v₁'' v₂''
    have hv12'' : v₁'' ≠ v₂'' := fun h => hv1_ne_v2 (Subtype.ext (congrArg (Subtype.val : {x : V // x ∉ Q} → V) h))
    have hH1_v1 : H₁.degree v₁'' = 1 := by
      have h := delGraph_degree_eq_sub_one G Q v₁'' (x := v) (Finset.mem_insert_self _ _) hvv1'.symm
        (fun y hyQ hadj => by
          rcases (hv1_nbrG y).mp hadj with rfl | rfl
          · rfl
          · exact (hr1Q hyQ).elim)
      change (delGraph G Q).degree v₁'' = 1; rw [h]; dsimp only [v₁'']; omega
    have hH1_v2 : H₁.degree v₂'' = 1 := by
      have h := delGraph_degree_eq_sub_one G Q v₂'' (x := v) (Finset.mem_insert_self _ _) hvv2'.symm
        (fun y hyQ hadj => by
          rcases (hv2_nbrG y).mp hadj with rfl | rfl
          · rfl
          · exact (hr1Q hyQ).elim)
      change (delGraph G Q).degree v₂'' = 1; rw [h]; dsimp only [v₂'']; omega
    have hH1_other : ∀ z : {x : V // x ∉ Q}, z ≠ v₁'' → z ≠ v₂'' → H₁.degree z = G.degree z.1 := by
      intro z hz1 hz2
      apply delGraph_degree_eq_of_disjoint
      intro q hq hadj
      have hzQ0 : z.1 ∉ Q₀ := fun h => z.2 (Finset.mem_insert_of_mem h)
      have hzv : z.1 ≠ v := fun h => z.2 (h ▸ Finset.mem_insert_self _ _)
      rcases Finset.mem_insert.mp hq with rfl | hqQ0
      · rcases (hv_nbr ⟨z.1, hzQ0⟩).mp hadj.symm with h1 | h2
        · exact hz1 (Subtype.ext (show z.1 = v₁'.1 from congrArg Subtype.val h1))
        · exact hz2 (Subtype.ext (show z.1 = v₂'.1 from congrArg Subtype.val h2))
      · exact hother_noQ ⟨z.1, hzQ0⟩ (fun h => hzv (congrArg Subtype.val h)) q hqQ0 hadj
    have hG'_v1 : G'.degree v₁'' = 2 := by rw [addEdge_degree_left H₁ hv12'' hv12_adj, hH1_v1]
    have hG'_v2 : G'.degree v₂'' = 2 := by rw [addEdge_degree_right H₁ hv12'' hv12_adj, hH1_v2]
    have hG'_r1 : 3 ≤ G'.degree r₁'' := by
      rw [addEdge_degree_other H₁ (fun h => hr1_ne_v1 (congrArg Subtype.val h))
          (fun h => hr1_ne_v2 (congrArg Subtype.val h)),
        hH1_other r₁'' (fun h => hr1_ne_v1 (congrArg Subtype.val h))
          (fun h => hr1_ne_v2 (congrArg Subtype.val h))]
      exact hdr1
    have hG'_v1_nbr : ∀ x : {x : V // x ∉ Q}, G'.Adj v₁'' x ↔ x = v₂'' ∨ x = r₁'' :=
      adj_iff_of_deg_two hG'_v1 (fun h => hr1_ne_v2 (congrArg Subtype.val h).symm)
        ((addEdge_adj _ _ _ _ _).mpr (Or.inr ⟨hv12'', Or.inl ⟨rfl, rfl⟩⟩))
        ((addEdge_adj _ _ _ _ _).mpr (Or.inl hv1r1))
    have hG'_v2_nbr : ∀ x : {x : V // x ∉ Q}, G'.Adj v₂'' x ↔ x = v₁'' ∨ x = r₁'' :=
      adj_iff_of_deg_two hG'_v2 (fun h => hr1_ne_v1 (congrArg Subtype.val h).symm)
        ((addEdge_adj _ _ _ _ _).mpr (Or.inr ⟨hv12''.symm, Or.inr ⟨rfl, rfl⟩⟩))
        ((addEdge_adj _ _ _ _ _).mpr (Or.inl hv2r2))
    have hLW' : SatisfiesLW G' := by
      refine ⟨?_, ?_⟩
      · intro z
        by_cases hz1 : z = v₁''
        · subst hz1; omega
        · by_cases hz2 : z = v₂''
          · subst hz2; omega
          · rw [addEdge_degree_other H₁ hz1 hz2, hH1_other z hz1 hz2]; exact hLW.1 z.1
      · intro z hz x y hzx hzy hx hy
        have hxr1 : x ≠ r₁'' := by intro h; subst h; change G'.degree r₁'' = 2 at hx; omega
        have hyr1 : y ≠ r₁'' := by intro h; subst h; change G'.degree r₁'' = 2 at hy; omega
        have hzr1 : z ≠ r₁'' := by intro h; subst h; change G'.degree r₁'' = 2 at hz; omega
        by_cases hz1 : z = v₁''
        · subst hz1
          rcases (hG'_v1_nbr x).mp hzx with rfl | rfl
          · rcases (hG'_v1_nbr y).mp hzy with rfl | rfl
            · rfl
            · exact (hyr1 rfl).elim
          · exact (hxr1 rfl).elim
        · by_cases hz2 : z = v₂''
          · subst hz2
            rcases (hG'_v2_nbr x).mp hzx with rfl | rfl
            · rcases (hG'_v2_nbr y).mp hzy with rfl | rfl
              · rfl
              · exact (hyr1 rfl).elim
            · exact (hxr1 rfl).elim
          · have hx1 : x ≠ v₁'' := by
              intro h; subst h
              rcases (hG'_v1_nbr z).mp hzx.symm with rfl | rfl
              · exact hz2 rfl
              · exact hzr1 rfl
            have hx2 : x ≠ v₂'' := by
              intro h; subst h
              rcases (hG'_v2_nbr z).mp hzx.symm with rfl | rfl
              · exact hz1 rfl
              · exact hzr1 rfl
            have hy1 : y ≠ v₁'' := by
              intro h; subst h
              rcases (hG'_v1_nbr z).mp hzy.symm with rfl | rfl
              · exact hz2 rfl
              · exact hzr1 rfl
            have hy2 : y ≠ v₂'' := by
              intro h; subst h
              rcases (hG'_v2_nbr z).mp hzy.symm with rfl | rfl
              · exact hz1 rfl
              · exact hzr1 rfl
            rw [addEdge_degree_other H₁ hz1 hz2, hH1_other z hz1 hz2] at hz
            rw [addEdge_degree_other H₁ hx1 hx2, hH1_other x hx1 hx2] at hx
            rw [addEdge_degree_other H₁ hy1 hy2, hH1_other y hy1 hy2] at hy
            have hzxG : G.Adj z.1 x.1 := by
              rw [addEdge_adj] at hzx
              rcases hzx with hG | ⟨_, ⟨h1, _⟩ | ⟨h2, _⟩⟩
              · exact hG
              · exact (hz1 h1).elim
              · exact (hz2 h2).elim
            have hzyG : G.Adj z.1 y.1 := by
              rw [addEdge_adj] at hzy
              rcases hzy with hG | ⟨_, ⟨h1, _⟩ | ⟨h2, _⟩⟩
              · exact hG
              · exact (hz1 h1).elim
              · exact (hz2 h2).elim
            exact Subtype.ext (hLW.2 z.1 hz x.1 y.1 hzxG hzyG hx hy)
    have hisoH1 : HasNoIsolated H₁ := by
      apply hasNoIsolated_of_one_le_degree
      intro z
      by_cases hz1 : z = v₁''
      · subst hz1; omega
      · by_cases hz2 : z = v₂''
        · subst hz2; omega
        · rw [hH1_other z hz1 hz2]; have := hLW.1 z.1; omega
    have htd_eq : totalDominationNumber H₁ = totalDominationNumber G' :=
      totalDominationNumber_addEdge_eq_of_deg_two (v := r₁'') hv12'' hv12_adj
        hv1r1.symm hv2r2.symm hG'_v1 hG'_v2 hisoH1
    refine ⟨Q, G', inferInstance, ⟨v, Finset.mem_insert_self _ _⟩, hLW'.1, hLW'.2, ?_⟩
    obtain ⟨T₁, hT₁card, hT₁⟩ := exists_totalDominationNumber_card_eq hisoH1
    have hD : IsTotalDominatingSet G (T₁.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ D₀) := by
      intro x
      by_cases hxQ : x ∈ Q
      · obtain ⟨d, hd, hdx⟩ := hdom x hxQ
        exact ⟨d, Finset.mem_union_right _ hd, hdx⟩
      · obtain ⟨t, ht, htx⟩ := hT₁ ⟨x, hxQ⟩
        exact ⟨t.1, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨t, ht, rfl⟩), htx⟩
    have hcardD : (T₁.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ D₀).card ≤ T₁.card + D₀.card := by
      calc (T₁.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ D₀).card
          ≤ (T₁.map ⟨Subtype.val, Subtype.val_injective⟩).card + D₀.card := Finset.card_union_le _ _
        _ = T₁.card + D₀.card := by rw [Finset.card_map]
    have hQcard : Q.card = Q₀.card + 1 := Finset.card_insert_of_notMem hvQ₀
    have hle := totalDominationNumber_le hD
    omega
  -- Now r₁ ≠ r₂!
  -- Subcase (2): G.Adj r₁ r₂ ⇒ Q = Q₀ ∪ {v, v₂}, reduce_of_addEdge_lemma2 with a=v₁, b=r₂, c=r₁!
  let Q₂ := insert v₂'.1 (insert v Q₀)
  have hQ₂card : Q₂.card = Q₀.card + 2 := by
    simp only [Q₂]
    have hv2_not : v₂'.1 ∉ insert v Q₀ := by
      simp only [Finset.mem_insert, not_or]; exact ⟨fun h => hv2_ne_v (Subtype.ext h), v₂'.2⟩
    rw [Finset.card_insert_of_notMem hv2_not, Finset.card_insert_of_notMem hvQ₀]
  have hv1Q₂ : v₁'.1 ∉ Q₂ := by
    simp only [Q₂, Finset.mem_insert, not_or]
    exact ⟨fun h => hv1_ne_v2 (Subtype.ext h), fun h => hv1_ne_v (Subtype.ext h), v₁'.2⟩
  have hr1Q₂ : r₁ ∉ Q₂ := by simp [Q₂, hr1_ne_v2, hr1_ne_v, hr1_notQ]
  have hr2Q₂ : r₂ ∉ Q₂ := by simp [Q₂, hr2_ne_v2, hr2_ne_v, hr2_notQ]
  have hnadj_v1r2 : ¬ G.Adj v₁'.1 r₂ := by
    intro h; rcases (hv1_nbrG r₂).mp h with h1 | h2
    · exact hr2_ne_v h1
    · exact hr12 h2.symm
  have hdeg_v1_Q₂ : (delGraph G Q₂).degree ⟨v₁'.1, hv1Q₂⟩ = 1 := by
    have h := delGraph_degree_eq_sub_one G Q₂ ⟨v₁'.1, hv1Q₂⟩ (x := v)
      (by simp [Q₂]) hvv1'.symm
      (fun y hyQ hadj => by
        rcases (hv1_nbrG y).mp hadj with rfl | rfl
        · rfl
        · exact (hr1Q₂ hyQ).elim)
    dsimp only at h; omega
  have hdeg_r2_Q₂ : (delGraph G Q₂).degree ⟨r₂, hr2Q₂⟩ = G.degree r₂ - 1 := by
    apply delGraph_degree_eq_sub_one G Q₂ ⟨r₂, hr2Q₂⟩ (x := v₂'.1) (by simp [Q₂]) hv2r2.symm
    intro y hyQ hadj
    simp only [Q₂, Finset.mem_insert] at hyQ
    rcases hyQ with rfl | rfl | hyQ₀
    · rfl
    · rcases (hv_nbr ⟨r₂, hr2_notQ⟩).mp hadj.symm with h1 | h2
      · exact (hr2_ne_v1 (congrArg Subtype.val h1)).elim
      · exact (hr2_ne_v2 (congrArg Subtype.val h2)).elim
    · exact (hother_noQ ⟨r₂, hr2_notQ⟩ (fun h => hr2_ne_v (congrArg Subtype.val h)) y hyQ₀ hadj).elim
  have hother_Q₂ : ∀ z : {x : V // x ∉ Q₂}, z.1 ≠ v₁'.1 → z.1 ≠ r₂ →
      (delGraph G Q₂).degree z = G.degree z.1 := by
    intro z hzv1 hzr2
    apply delGraph_degree_eq_of_disjoint
    intro q hq hadj
    have hzQ0 : z.1 ∉ Q₀ := fun h => z.2 (by simp [Q₂, h])
    have hzv : z.1 ≠ v := fun h => z.2 (by simp [Q₂, h])
    have hzv2 : z.1 ≠ v₂'.1 := fun h => z.2 (by simp [Q₂, h])
    simp only [Q₂, Finset.mem_insert] at hq
    rcases hq with rfl | rfl | hqQ0
    · rcases (hv2_nbrG z.1).mp hadj.symm with h1 | h2
      · exact hzv h1
      · exact hzr2 h2
    · rcases (hv_nbr ⟨z.1, hzQ0⟩).mp hadj.symm with h1 | h2
      · exact hzv1 (congrArg Subtype.val h1)
      · exact hzv2 (congrArg Subtype.val h2)
    · exact hother_noQ ⟨z.1, hzQ0⟩ (fun h => hzv (congrArg Subtype.val h)) q hqQ0 hadj
  have hdom_Q₂ : ∀ x ∈ insert v₁'.1 Q₂, ∃ d ∈ insert v D₀, G.Adj d x := by
    intro x hx
    simp only [Q₂, Finset.mem_insert] at hx
    rcases hx with rfl | rfl | rfl | hxQ
    · exact ⟨v, Finset.mem_insert_self _ _, hvv1'⟩
    · exact ⟨v, Finset.mem_insert_self _ _, hvv2'⟩
    · obtain ⟨d, hd, hdx⟩ := hdom x (Finset.mem_insert_self _ _)
      exact ⟨d, Finset.mem_insert_of_mem hd, hdx⟩
    · obtain ⟨d, hd, hdx⟩ := hdom x (Finset.mem_insert_of_mem hxQ)
      exact ⟨d, Finset.mem_insert_of_mem hd, hdx⟩
  have hcard_Q₂ : 2 * (insert v D₀).card ≤ Q₂.card := by
    have hle := Finset.card_insert_le v D₀
    omega
  by_cases hadj_r1r2 : G.Adj r₁ r₂
  · have hLW' : SatisfiesLW (addEdge (delGraph G Q₂) ⟨v₁'.1, hv1Q₂⟩ ⟨r₂, hr2Q₂⟩) := by
      apply satisfiesLW_addEdge_of_deg1_ge3 hLW hv1Q₂ hr2Q₂ hr1Q₂ hr2_ne_v1.symm hnadj_v1r2
        hv1r1.symm hadj_r1r2 hdeg_v1_Q₂ ?_ ?_
      · intro z hzv1 hzr2 _
        exact Or.inr (hother_Q₂ z hzv1 hzr2)
      · rw [addEdge_degree_right (delGraph G Q₂) (x₁ := ⟨v₁'.1, hv1Q₂⟩) (x₂ := ⟨r₂, hr2Q₂⟩)
            (fun h => hr2_ne_v1 (congrArg Subtype.val h).symm) hnadj_v1r2,
          hdeg_r2_Q₂]
        omega
      · rw [hother_Q₂ ⟨r₁, hr1Q₂⟩ hr1_ne_v1 hr12]; dsimp only; omega
    exact reduce_of_addEdge_lemma2 ⟨v, by simp [Q₂]⟩ hv1Q₂ hr2Q₂ hr1Q₂ hr2_ne_v1.symm hnadj_v1r2
      hv1r1.symm hadj_r1r2 hdeg_v1_Q₂ hLW' hdom_Q₂ hcard_Q₂
  -- Subcase (3): ¬ G.Adj r₁ r₂ and ∃ common neighbor w outside Q₀ ∪ {v, v₁, v₂}
  by_cases hcommon : ∃ w : V, w ∉ Q₀ ∧ w ≠ v ∧ w ≠ v₁'.1 ∧ w ≠ v₂'.1 ∧ G.Adj r₁ w ∧ G.Adj r₂ w
  · obtain ⟨w, _, _, _, _, hr1w, hr2w⟩ := hcommon
    let v₁'' : {x : V // x ∉ Q₂} := ⟨v₁'.1, hv1Q₂⟩
    let r₁'' : {x : V // x ∉ Q₂} := ⟨r₁, hr1Q₂⟩
    let r₂'' : {x : V // x ∉ Q₂} := ⟨r₂, hr2Q₂⟩
    let G' := addEdge (delGraph G Q₂) v₁'' r₂''
    have hv1r2'' : v₁'' ≠ r₂'' := fun h => hr2_ne_v1 (congrArg Subtype.val h).symm
    have hG'_v1 : G'.degree v₁'' = 2 := by
      rw [addEdge_degree_left (delGraph G Q₂) hv1r2'' hnadj_v1r2, hdeg_v1_Q₂]
    have hG'_r2 : G'.degree r₂'' = G.degree r₂ := by
      rw [addEdge_degree_right (delGraph G Q₂) hv1r2'' hnadj_v1r2, hdeg_r2_Q₂]
      omega
    have hLW' : SatisfiesLW G' := by
      apply satisfiesLW_of_deg2_old_edges hLW G'
      · intro z
        by_cases hz1 : z = v₁''
        · subst hz1; omega
        · by_cases hz2 : z = r₂''
          · subst hz2; omega
          · rw [addEdge_degree_other (delGraph G Q₂) hz1 hz2,
              hother_Q₂ z (fun h => hz1 (Subtype.ext h)) (fun h => hz2 (Subtype.ext h))]
            exact hLW.1 z.1
      · intro z hz
        by_cases hz1 : z = v₁''
        · subst hz1; exact hdv1G
        · by_cases hz2 : z = r₂''
          · subst hz2; omega
          · rw [addEdge_degree_other (delGraph G Q₂) hz1 hz2,
              hother_Q₂ z (fun h => hz1 (Subtype.ext h)) (fun h => hz2 (Subtype.ext h))] at hz
            exact hz
      · intro x y hx hy hxy
        have hxr2 : x ≠ r₂'' := by intro h; subst h; omega
        have hyr2 : y ≠ r₂'' := by intro h; subst h; omega
        rw [addEdge_adj] at hxy
        rcases hxy with hG | ⟨_, ⟨_, h2⟩ | ⟨h2, _⟩⟩
        · exact hG
        · exact (hyr2 h2).elim
        · exact (hxr2 h2).elim
    have hG'_v1_nbr : ∀ x : {x : V // x ∉ Q₂}, G'.Adj v₁'' x ↔ x = r₁'' ∨ x = r₂'' :=
      adj_iff_of_deg_two hG'_v1 (fun h => hr12 (congrArg Subtype.val h))
        ((addEdge_adj _ _ _ _ _).mpr (Or.inl hv1r1))
        ((addEdge_adj _ _ _ _ _).mpr (Or.inr ⟨hv1r2'', Or.inl ⟨rfl, rfl⟩⟩))
    apply hasLWReduction_of_lift G' ⟨v, by simp [Q₂]⟩ hLW'
    intro T hT
    by_cases hv1T : v₁'' ∈ T
    · refine ⟨(T.erase v₁'').map ⟨Subtype.val, Subtype.val_injective⟩ ∪ (insert w (insert v D₀)), ?_, ?_⟩
      · intro x
        by_cases hxQ : x ∈ insert v₁'.1 Q₂
        · obtain ⟨d, hd, hdx⟩ := hdom_Q₂ x hxQ
          exact ⟨d, Finset.mem_union_right _ (Finset.mem_insert_of_mem hd), hdx⟩
        · by_cases hxr1 : x = r₁
          · subst hxr1; exact ⟨w, Finset.mem_union_right _ (Finset.mem_insert_self _ _), hr1w.symm⟩
          · by_cases hxr2 : x = r₂
            · subst hxr2; exact ⟨w, Finset.mem_union_right _ (Finset.mem_insert_self _ _), hr2w.symm⟩
            · have hxQ₂ : x ∉ Q₂ := fun h => hxQ (Finset.mem_insert_of_mem h)
              have hxv1 : x ≠ v₁'.1 := fun h => hxQ (h ▸ Finset.mem_insert_self _ _)
              obtain ⟨t, htT, hadj⟩ := hT ⟨x, hxQ₂⟩
              have htv1 : t ≠ v₁'' := by
                intro h; subst h
                rcases (hG'_v1_nbr ⟨x, hxQ₂⟩).mp hadj with h1 | h2
                · exact hxr1 (congrArg Subtype.val h1)
                · exact hxr2 (congrArg Subtype.val h2)
              rw [addEdge_adj] at hadj
              rcases hadj with hG | ⟨_, ⟨h1, _⟩ | ⟨_, h2⟩⟩
              · exact ⟨t.1, Finset.mem_union_left _ (Finset.mem_map.mpr
                  ⟨t, Finset.mem_erase.mpr ⟨htv1, htT⟩, rfl⟩), hG⟩
              · exact (htv1 h1).elim
              · exact (hxv1 (congrArg Subtype.val h2)).elim
      · have h1 : ((T.erase v₁'').map ⟨Subtype.val, Subtype.val_injective⟩ ∪ insert w (insert v D₀)).card ≤
            (T.erase v₁'').card + (insert w (insert v D₀)).card := by
          calc ((T.erase v₁'').map ⟨Subtype.val, Subtype.val_injective⟩ ∪ insert w (insert v D₀)).card
              ≤ ((T.erase v₁'').map ⟨Subtype.val, Subtype.val_injective⟩).card +
                  (insert w (insert v D₀)).card := Finset.card_union_le _ _
            _ = (T.erase v₁'').card + (insert w (insert v D₀)).card := by rw [Finset.card_map]
        have h2 : (T.erase v₁'').card = T.card - 1 := Finset.card_erase_of_mem hv1T
        have h3 : (insert w (insert v D₀)).card ≤ (insert v D₀).card + 1 := Finset.card_insert_le _ _
        have hpos : 0 < T.card := Finset.card_pos.mpr ⟨v₁'', hv1T⟩
        omega
    · refine ⟨T.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ insert v D₀, ?_, ?_⟩
      · intro x
        by_cases hxQ : x ∈ insert v₁'.1 Q₂
        · obtain ⟨d, hd, hdx⟩ := hdom_Q₂ x hxQ
          exact ⟨d, Finset.mem_union_right _ hd, hdx⟩
        · have hxQ₂ : x ∉ Q₂ := fun h => hxQ (Finset.mem_insert_of_mem h)
          have hxv1 : x ≠ v₁'.1 := fun h => hxQ (h ▸ Finset.mem_insert_self _ _)
          obtain ⟨t, htT, hadj⟩ := hT ⟨x, hxQ₂⟩
          rw [addEdge_adj] at hadj
          rcases hadj with hG | ⟨_, ⟨h1, _⟩ | ⟨_, h2⟩⟩
          · exact ⟨t.1, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨t, htT, rfl⟩), hG⟩
          · exact (hv1T (h1 ▸ htT)).elim
          · exact (hxv1 (congrArg Subtype.val h2)).elim
      · have h1 : (T.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ insert v D₀).card ≤
            T.card + (insert v D₀).card := by
          calc (T.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ insert v D₀).card
              ≤ (T.map ⟨Subtype.val, Subtype.val_injective⟩).card + (insert v D₀).card :=
                Finset.card_union_le _ _
            _ = T.card + (insert v D₀).card := by rw [Finset.card_map]
        omega
  -- Subcase (4): ¬ G.Adj r₁ r₂ and no common neighbor outside Q₀ ∪ {v, v₁, v₂}
  -- Q = Q₀ ∪ {v, v₁, v₂, r₂} (card = Q₀.card + 4), G' = delAddBipartite G Q {r₁} N₂
  push Not at hcommon
  let Q₄ := insert r₂ (insert v₁'.1 Q₂)
  have hQ₄card : Q₄.card = Q₀.card + 4 := by
    simp only [Q₄]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hv1Q₂]
    · omega
    · simp [hr2_ne_v1, hr2Q₂]
  let N₂ : Finset V := (G.neighborFinset r₂) \ Q₄
  have hN₂_eq : N₂ = (G.neighborFinset r₂).erase v₂'.1 := by
    ext x
    simp only [N₂, Finset.mem_sdiff, Finset.mem_erase, SimpleGraph.mem_neighborFinset,
      Q₄, Q₂, Finset.mem_insert, not_or]
    constructor
    · rintro ⟨hr2x, _, _, hxv2, _, _⟩; exact ⟨hxv2, hr2x⟩
    · rintro ⟨hxv2, hr2x⟩
      refine ⟨hr2x, (G.ne_of_adj hr2x).symm, ?_, hxv2, ?_, ?_⟩
      · intro h; subst h; exact hnadj_v1r2 hr2x.symm
      · intro h; subst h
        rcases (hv_nbr ⟨r₂, hr2_notQ⟩).mp hr2x.symm with h1 | h2
        · exact hr2_ne_v1 (congrArg Subtype.val h1)
        · exact hr2_ne_v2 (congrArg Subtype.val h2)
      · intro hxQ0
        exact hother_noQ ⟨r₂, hr2_notQ⟩ (fun h => hr2_ne_v (congrArg Subtype.val h)) x hxQ0 hr2x
  have hN₂card : 2 ≤ N₂.card := by
    rw [hN₂_eq, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr hv2r2.symm),
      SimpleGraph.card_neighborFinset_eq_degree]
    omega
  have hr1Q₄ : r₁ ∉ Q₄ := by simp [Q₄, hr12, hr1_ne_v1, hr1Q₂]
  have hr1_notN₂ : r₁ ∉ N₂ := by
    simp only [N₂, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset]
    exact fun h => hadj_r1r2 h.1.symm
  have hN₂_no_r1 : ∀ x ∈ N₂, ¬ G.Adj r₁ x := by
    intro x hx hr1x
    obtain ⟨hr2x, hxQ₄⟩ := Finset.mem_sdiff.mp hx
    have hr2x' : G.Adj r₂ x := (SimpleGraph.mem_neighborFinset _ _ _).mp hr2x
    simp only [Q₄, Q₂, Finset.mem_insert, not_or] at hxQ₄
    exact hcommon x hxQ₄.2.2.2.2 hxQ₄.2.2.2.1 hxQ₄.2.1 hxQ₄.2.2.1 hr1x hr2x'
  let G' := delAddBipartite G Q₄ {r₁} N₂
  let r₁'' : {x : V // x ∉ Q₄} := ⟨r₁, hr1Q₄⟩
  have hQ₄_nbr : ∀ z : {x : V // x ∉ Q₄}, ∀ q ∈ Q₄, G.Adj z.1 q →
      (z.1 = r₁ ∧ q = v₁'.1) ∨ (z.1 ∈ N₂ ∧ q = r₂) := by
    intro z q hq hadj
    have hzQ0 : z.1 ∉ Q₀ := fun h => z.2 (by simp [Q₄, Q₂, h])
    have hzv : z.1 ≠ v := fun h => z.2 (by simp [Q₄, Q₂, h])
    have hzv1 : z.1 ≠ v₁'.1 := fun h => z.2 (by simp [Q₄, Q₂, h])
    have hzv2 : z.1 ≠ v₂'.1 := fun h => z.2 (by simp [Q₄, Q₂, h])
    simp only [Q₄, Q₂, Finset.mem_insert] at hq
    rcases hq with rfl | rfl | rfl | rfl | hqQ0
    · exact Or.inr ⟨Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj.symm, z.2⟩, rfl⟩
    · rcases (hv1_nbrG z.1).mp hadj.symm with h1 | h2
      · exact (hzv h1).elim
      · exact Or.inl ⟨h2, rfl⟩
    · rcases (hv2_nbrG z.1).mp hadj.symm with h1 | h2
      · exact (hzv h1).elim
      · exact (z.2 (by simp [Q₄, h2])).elim
    · rcases (hv_nbr ⟨z.1, hzQ0⟩).mp hadj.symm with h1 | h2
      · exact (hzv1 (congrArg Subtype.val h1)).elim
      · exact (hzv2 (congrArg Subtype.val h2)).elim
    · exact (hother_noQ ⟨z.1, hzQ0⟩ (fun h => hzv (congrArg Subtype.val h)) q hqQ0 hadj).elim
  have hG'_r1_ge3 : 3 ≤ G'.degree r₁'' := by
    let f : {x : V // x ∉ Q₄} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    have hmap : (G'.neighborFinset r₁'').map f = ((G.neighborFinset r₁).erase v₁'.1) ∪ N₂ := by
      ext x
      simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, Finset.mem_union,
        Finset.mem_erase]
      constructor
      · rintro ⟨y, hy, rfl⟩
        rcases hy with hG | ⟨_, ⟨_, hyN2⟩ | ⟨hr1N2, _⟩⟩
        · refine Or.inl ⟨fun h => y.2 (by change y.1 = v₁'.1 at h; simp [Q₄, h]), hG⟩
        · exact Or.inr hyN2
        · exact (hr1_notN₂ hr1N2).elim
      · rintro (⟨hxv1, hr1x⟩ | hxN2)
        · have hxQ₄ : x ∉ Q₄ := by
            intro hxQ
            simp only [Q₄, Q₂, Finset.mem_insert] at hxQ
            rcases hxQ with rfl | rfl | rfl | rfl | hxQ0
            · exact hadj_r1r2 hr1x
            · exact hxv1 rfl
            · exact hr1_ne_v2 (by rcases (hv2_nbrG r₁).mp hr1x.symm with h | h; exact (hr1_ne_v h).elim; exact (hr12 h).elim)
            · rcases (hv_nbr ⟨r₁, hr1_notQ⟩).mp hr1x.symm with h1 | h2
              · exact hr1_ne_v1 (congrArg Subtype.val h1)
              · exact hr1_ne_v2 (congrArg Subtype.val h2)
            · exact hother_noQ ⟨r₁, hr1_notQ⟩ (fun h => hr1_ne_v (congrArg Subtype.val h)) x hxQ0 hr1x
          exact ⟨⟨x, hxQ₄⟩, Or.inl hr1x, rfl⟩
        · have hxQ₄ : x ∉ Q₄ := (Finset.mem_sdiff.mp hxN2).2
          have hne : r₁ ≠ x := fun h => hr1_notN₂ (h ▸ hxN2)
          exact ⟨⟨x, hxQ₄⟩, Or.inr ⟨hne, Or.inl ⟨Finset.mem_singleton_self _, hxN2⟩⟩, rfl⟩
    have hdisj : Disjoint ((G.neighborFinset r₁).erase v₁'.1) N₂ := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hN₂_no_r1 x hx2 ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_erase.mp hx1).2)
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_map f, hmap,
      Finset.card_union_of_disjoint hdisj,
      Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr hv1r1.symm),
      SimpleGraph.card_neighborFinset_eq_degree]
    omega
  have hG'_other_deg : ∀ z : {x : V // x ∉ Q₄}, z ≠ r₁'' → G'.degree z = G.degree z.1 := by
    intro z hzr1
    have hzr1' : z.1 ≠ r₁ := fun h => hzr1 (Subtype.ext h)
    by_cases hzN2 : z.1 ∈ N₂
    · let f : {x : V // x ∉ Q₄} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
      have hmap : (G'.neighborFinset z).map f = insert r₁ ((G.neighborFinset z.1).erase r₂) := by
        ext x
        simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
          Finset.mem_erase]
        constructor
        · rintro ⟨y, hy, rfl⟩
          rcases hy with hG | ⟨_, ⟨hz1, _⟩ | ⟨_, hy1⟩⟩
          · exact Or.inr ⟨fun h => y.2 (by change y.1 = r₂ at h; simp [Q₄, h]), hG⟩
          · exact (hzr1' (Finset.mem_singleton.mp hz1)).elim
          · exact Or.inl (Finset.mem_singleton.mp hy1)
        · rintro (rfl | ⟨hxr2, hzx⟩)
          · exact ⟨r₁'', Or.inr ⟨hzr1', Or.inr ⟨hzN2, Finset.mem_singleton_self _⟩⟩, rfl⟩
          · have hxQ₄ : x ∉ Q₄ := by
              intro hxQ
              rcases hQ₄_nbr z x hxQ hzx with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact hzr1' h1
              · exact hxr2 h2
            exact ⟨⟨x, hxQ₄⟩, Or.inl hzx, rfl⟩
      have hr2_mem : r₂ ∈ G.neighborFinset z.1 :=
        (SimpleGraph.mem_neighborFinset _ _ _).mpr ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp hzN2).1).symm
      have hr1_notmem : r₁ ∉ (G.neighborFinset z.1).erase r₂ := fun h =>
        hN₂_no_r1 z.1 hzN2 ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_erase.mp h).2).symm
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_map f, hmap,
        Finset.card_insert_of_notMem hr1_notmem, Finset.card_erase_of_mem hr2_mem,
        SimpleGraph.card_neighborFinset_eq_degree]
      have := hLW.1 z.1; omega
    · have hnf : G'.neighborFinset z = (delGraph G Q₄).neighborFinset z := by
        ext y
        rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
        simp only [G', delAddBipartite, delGraph]
        constructor
        · rintro (hG | ⟨_, ⟨hz1, _⟩ | ⟨hz2, _⟩⟩)
          · exact hG
          · exact (hzr1' (Finset.mem_singleton.mp hz1)).elim
          · exact (hzN2 hz2).elim
        · exact Or.inl
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf,
        SimpleGraph.card_neighborFinset_eq_degree]
      apply delGraph_degree_eq_of_disjoint
      intro q hq hadj
      rcases hQ₄_nbr z q hq hadj with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact hzr1' h1
      · exact hzN2 h2
  have hLW' : SatisfiesLW G' := by
    apply satisfiesLW_of_deg2_old_edges hLW G'
    · intro z
      by_cases hz1 : z = r₁''
      · subst hz1; omega
      · rw [hG'_other_deg z hz1]; exact hLW.1 z.1
    · intro z hz
      have hz1 : z ≠ r₁'' := by intro h; subst h; omega
      rw [hG'_other_deg z hz1] at hz; exact hz
    · intro x y hx hy hxy
      have hxr1 : x ≠ r₁'' := by intro h; subst h; omega
      have hyr1 : y ≠ r₁'' := by intro h; subst h; omega
      rcases hxy with hG | ⟨_, ⟨hx1, _⟩ | ⟨_, hy1⟩⟩
      · exact hG
      · exact (hxr1 (Subtype.ext (Finset.mem_singleton.mp hx1))).elim
      · exact (hyr1 (Subtype.ext (Finset.mem_singleton.mp hy1))).elim
  apply hasLWReduction_of_lift G' ⟨v, by simp [Q₄, Q₂]⟩ hLW'
  intro T hT
  let T_V := T.map ⟨Subtype.val, Subtype.val_injective⟩
  have hTV_card : T_V.card = T.card := Finset.card_map _
  have hcard_add2 : ∀ a b : V, 2 * (T_V ∪ {a, b} ∪ D₀).card ≤ 2 * T.card + Q₄.card := by
    intro a b
    have h1 : (T_V ∪ {a, b} ∪ D₀).card ≤ T.card + 2 + D₀.card := by
      calc (T_V ∪ {a, b} ∪ D₀).card
          ≤ (T_V ∪ {a, b}).card + D₀.card := Finset.card_union_le _ _
        _ ≤ T_V.card + ({a, b} : Finset V).card + D₀.card :=
            Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ T.card + 2 + D₀.card := by rw [hTV_card]; have := Finset.card_le_two (a := a) (b := b); omega
    omega
  have hout : ∀ z : V, z ∉ Q₄ →
      (∃ u ∈ T_V, G.Adj u z) ∨ (r₁ ∈ T_V ∧ z ∈ N₂) ∨ ((∃ u ∈ T_V, u ∈ N₂) ∧ z = r₁) := by
    intro z hz
    obtain ⟨t, htT, hadj⟩ := hT ⟨z, hz⟩
    have htV : t.1 ∈ T_V := Finset.mem_map.mpr ⟨t, htT, rfl⟩
    rcases hadj with hG | ⟨_, ⟨ht1, hzN2⟩ | ⟨htN2, hz1⟩⟩
    · exact Or.inl ⟨t.1, htV, hG⟩
    · exact Or.inr (Or.inl ⟨Finset.mem_singleton.mp ht1 ▸ htV, hzN2⟩)
    · exact Or.inr (Or.inr ⟨⟨t.1, htV, htN2⟩, Finset.mem_singleton.mp hz1⟩)
  by_cases hr1T : r₁ ∈ T_V
  · by_cases hN2T : ∃ u ∈ T_V, u ∈ N₂
    · obtain ⟨u₀, hu₀T, hu₀N2⟩ := hN2T
      have hu0r2 : G.Adj u₀ r₂ := ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp hu₀N2).1).symm
      refine ⟨T_V ∪ {v₁'.1, r₂} ∪ D₀, ?_, hcard_add2 v₁'.1 r₂⟩
      intro x
      by_cases hxQ : x ∈ Q₄
      · simp only [Q₄, Q₂, Finset.mem_insert] at hxQ
        rcases hxQ with rfl | rfl | rfl | rfl | hxQ0
        · exact ⟨u₀, Finset.mem_union_left _ (Finset.mem_union_left _ hu₀T), hu0r2⟩
        · exact ⟨r₁, Finset.mem_union_left _ (Finset.mem_union_left _ hr1T), hv1r1.symm⟩
        · exact ⟨r₂, Finset.mem_union_left _ (Finset.mem_union_right _ (by simp)), hv2r2.symm⟩
        · obtain ⟨d, hd, hdx⟩ := hdom x (Finset.mem_insert_self _ _)
          exact ⟨d, Finset.mem_union_right _ hd, hdx⟩
        · obtain ⟨d, hd, hdx⟩ := hdom x (Finset.mem_insert_of_mem hxQ0)
          exact ⟨d, Finset.mem_union_right _ hd, hdx⟩
      · rcases hout x hxQ with ⟨u, hu, hux⟩ | ⟨_, hxN2⟩ | ⟨_, rfl⟩
        · exact ⟨u, Finset.mem_union_left _ (Finset.mem_union_left _ hu), hux⟩
        · exact ⟨r₂, Finset.mem_union_left _ (Finset.mem_union_right _ (by simp)),
            (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp hxN2).1⟩
        · exact ⟨v₁'.1, Finset.mem_union_left _ (Finset.mem_union_right _ (by simp)), hv1r1⟩
    · refine ⟨T_V ∪ {v₂'.1, r₂} ∪ D₀, ?_, hcard_add2 v₂'.1 r₂⟩
      intro x
      by_cases hxQ : x ∈ Q₄
      · simp only [Q₄, Q₂, Finset.mem_insert] at hxQ
        rcases hxQ with rfl | rfl | rfl | rfl | hxQ0
        · exact ⟨v₂'.1, Finset.mem_union_left _ (Finset.mem_union_right _ (by simp)), hv2r2⟩
        · exact ⟨r₁, Finset.mem_union_left _ (Finset.mem_union_left _ hr1T), hv1r1.symm⟩
        · exact ⟨r₂, Finset.mem_union_left _ (Finset.mem_union_right _ (by simp)), hv2r2.symm⟩
        · obtain ⟨d, hd, hdx⟩ := hdom x (Finset.mem_insert_self _ _)
          exact ⟨d, Finset.mem_union_right _ hd, hdx⟩
        · obtain ⟨d, hd, hdx⟩ := hdom x (Finset.mem_insert_of_mem hxQ0)
          exact ⟨d, Finset.mem_union_right _ hd, hdx⟩
      · rcases hout x hxQ with ⟨u, hu, hux⟩ | ⟨_, hxN2⟩ | ⟨hN2, _⟩
        · exact ⟨u, Finset.mem_union_left _ (Finset.mem_union_left _ hu), hux⟩
        · exact ⟨r₂, Finset.mem_union_left _ (Finset.mem_union_right _ (by simp)),
            (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp hxN2).1⟩
        · exact (hN2T hN2).elim
  · by_cases hN2T : ∃ u ∈ T_V, u ∈ N₂
    · obtain ⟨u₀, hu₀T, hu₀N2⟩ := hN2T
      have hu0r2 : G.Adj u₀ r₂ := ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp hu₀N2).1).symm
      refine ⟨T_V ∪ {v₁'.1, v} ∪ D₀, ?_, hcard_add2 v₁'.1 v⟩
      intro x
      by_cases hxQ : x ∈ Q₄
      · simp only [Q₄, Q₂, Finset.mem_insert] at hxQ
        rcases hxQ with rfl | rfl | rfl | rfl | hxQ0
        · exact ⟨u₀, Finset.mem_union_left _ (Finset.mem_union_left _ hu₀T), hu0r2⟩
        · exact ⟨v, Finset.mem_union_left _ (Finset.mem_union_right _ (by simp)), hvv1'⟩
        · exact ⟨v, Finset.mem_union_left _ (Finset.mem_union_right _ (by simp)), hvv2'⟩
        · obtain ⟨d, hd, hdx⟩ := hdom x (Finset.mem_insert_self _ _)
          exact ⟨d, Finset.mem_union_right _ hd, hdx⟩
        · obtain ⟨d, hd, hdx⟩ := hdom x (Finset.mem_insert_of_mem hxQ0)
          exact ⟨d, Finset.mem_union_right _ hd, hdx⟩
      · rcases hout x hxQ with ⟨u, hu, hux⟩ | ⟨hr1', _⟩ | ⟨_, rfl⟩
        · exact ⟨u, Finset.mem_union_left _ (Finset.mem_union_left _ hu), hux⟩
        · exact (hr1T hr1').elim
        · exact ⟨v₁'.1, Finset.mem_union_left _ (Finset.mem_union_right _ (by simp)), hv1r1⟩
    · refine ⟨T_V ∪ {v, v₂'.1} ∪ D₀, ?_, hcard_add2 v v₂'.1⟩
      intro x
      by_cases hxQ : x ∈ Q₄
      · simp only [Q₄, Q₂, Finset.mem_insert] at hxQ
        rcases hxQ with rfl | rfl | rfl | rfl | hxQ0
        · exact ⟨v₂'.1, Finset.mem_union_left _ (Finset.mem_union_right _ (by simp)), hv2r2⟩
        · exact ⟨v, Finset.mem_union_left _ (Finset.mem_union_right _ (by simp)), hvv1'⟩
        · exact ⟨v, Finset.mem_union_left _ (Finset.mem_union_right _ (by simp)), hvv2'⟩
        · obtain ⟨d, hd, hdx⟩ := hdom x (Finset.mem_insert_self _ _)
          exact ⟨d, Finset.mem_union_right _ hd, hdx⟩
        · obtain ⟨d, hd, hdx⟩ := hdom x (Finset.mem_insert_of_mem hxQ0)
          exact ⟨d, Finset.mem_union_right _ hd, hdx⟩
      · rcases hout x hxQ with ⟨u, hu, hux⟩ | ⟨hr1', _⟩ | ⟨hN2, _⟩
        · exact ⟨u, Finset.mem_union_left _ (Finset.mem_union_left _ hu), hux⟩
        · exact (hr1T hr1').elim
        · exact (hN2T hN2).elim

/-- **Block Reduction 2 (`reduce_of_port_block`):**
If `Q₀` has a single port vertex `y ∈ Q₀` (with an internal neighbor `u ∈ Q₀`) such that every
edge leaving `Q₀` is incident to `y`, and `D₀` dominates `Q₀ ∪ N_G(y)` with `2 * D₀.card ≤ Q₀.card`,
then `HasLWReduction G` (assuming `SatisfiesLW G`, `EdgeMinimalLW G`, `NoLem5P2 G`). -/
lemma reduce_of_port_block {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hLW : SatisfiesLW G) (hnorem : EdgeMinimalLW G) (hno5 : NoLem5P2 G)
    {Q₀ D₀ : Finset V} {y u : V}
    (hyQ₀ : y ∈ Q₀) (huQ₀ : u ∈ Q₀) (hyu : G.Adj y u)
    (hport : ∀ x ∈ Q₀, ∀ z : V, z ∉ Q₀ → G.Adj x z → x = y)
    (hdom : ∀ x : V, (x ∈ Q₀ ∨ G.Adj y x) → ∃ d ∈ D₀, G.Adj d x)
    (hcard : 2 * D₀.card ≤ Q₀.card) :
    HasLWReduction G := by
  let W : Finset V := (G.neighborFinset y) \ Q₀
  have hQ₀ne : Q₀.Nonempty := ⟨y, hyQ₀⟩
  have hQ₀_exit : ∀ x ∈ Q₀, ∀ z : V, z ∉ Q₀ → G.Adj x z → x = y ∧ z ∈ W := by
    intro x hx z hz hxz
    have hxy := hport x hx z hz hxz
    subst hxy
    exact ⟨rfl, Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hxz, hz⟩⟩
  -- Case 1: W.card = 0 ⇒ Q₀ is closed
  by_cases hW0 : W.card = 0
  · refine reduce_of_closed hLW hQ₀ne ?_ (fun x hx => hdom x (Or.inl hx)) hcard
    intro x hx z hxz
    by_contra hz
    have hmem := (hQ₀_exit x hx z hz hxz).2
    have hpos := Finset.card_pos.mpr ⟨z, hmem⟩
    omega
  -- Case 2: W.card = 1 ⇒ single-exit block!
  by_cases hW1 : W.card = 1
  · obtain ⟨v, hWv⟩ := Finset.card_eq_one.mp hW1
    have hvW : v ∈ W := by rw [hWv]; exact Finset.mem_singleton_self v
    obtain ⟨hyv, hvQ₀⟩ := Finset.mem_sdiff.mp hvW
    have hyv' : G.Adj y v := (SimpleGraph.mem_neighborFinset _ _ _).mp hyv
    refine reduce_of_single_exit_block hLW hno5 hQ₀ne hvQ₀ ?_ ⟨y, hyQ₀, hyv'.symm⟩ ?_ hcard
    · intro x hx z hz hxz
      have hzW := (hQ₀_exit x hx z hz hxz).2
      rw [hWv, Finset.mem_singleton] at hzW
      exact hzW
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxQ
      · exact hdom x (Or.inr hyv')
      · exact hdom x (Or.inl hxQ)
  -- Case 3: 3 ≤ W.card ⇒ delAddClique G Q₀ W (or Q₀ ∪ W closed)
  by_cases hW3 : 3 ≤ W.card
  · by_cases hcl : ∀ w ∈ W, ∀ t : V, G.Adj w t → t ∈ Q₀ ∪ W
    · refine reduce_of_closed hLW (Q := Q₀ ∪ W) (D₀ := D₀) ⟨y, Finset.mem_union_left _ hyQ₀⟩ ?_ ?_ ?_
      · intro x hx t hxt
        rcases Finset.mem_union.mp hx with hxQ | hxW
        · by_cases htQ : t ∈ Q₀
          · exact Finset.mem_union_left _ htQ
          · exact Finset.mem_union_right _ (hQ₀_exit x hxQ t htQ hxt).2
        · exact hcl x hxW t hxt
      · intro x hx
        rcases Finset.mem_union.mp hx with hxQ | hxW
        · exact hdom x (Or.inl hxQ)
        · exact hdom x (Or.inr ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp hxW).1))
      · have hle : Q₀.card ≤ (Q₀ ∪ W).card := Finset.card_le_card Finset.subset_union_left
        omega
    · push Not at hcl
      obtain ⟨w₀, hw₀W, t₀, hw₀t₀, ht₀not⟩ := hcl
      let G' := delAddClique G Q₀ W
      have hdisjQW : Disjoint Q₀ W := Finset.disjoint_sdiff
      have hG'_nonW : ∀ z : {x : V // x ∉ Q₀}, z.1 ∉ W →
          G'.degree z = G.degree z.1 ∧ ∀ a, G'.Adj z a → G.Adj z.1 a.1 := by
        intro z hzW
        have hz_noQ : ∀ q ∈ Q₀, ¬ G.Adj z.1 q := fun q hq hadj =>
          hzW (hQ₀_exit q hq z.1 z.2 hadj.symm).2
        have hedge : ∀ a : {x : V // x ∉ Q₀}, G'.Adj z a ↔ G.Adj z.1 a.1 := by
          intro a
          simp only [G', delAddClique]
          constructor
          · rintro (hG | ⟨_, hzW', _⟩)
            · exact hG
            · exact (hzW hzW').elim
          · exact Or.inl
        have hdeg : G'.degree z = G.degree z.1 := by
          have hnf : G'.neighborFinset z = (delGraph G Q₀).neighborFinset z := by
            ext a; rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]; exact hedge a
          rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf,
            SimpleGraph.card_neighborFinset_eq_degree, delGraph_degree_eq_of_disjoint G Q₀ z hz_noQ]
        exact ⟨hdeg, fun a h => (hedge a).mp h⟩
      let f : {x : V // x ∉ Q₀} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
      have hG'_inW : ∀ z : {x : V // x ∉ Q₀}, z.1 ∈ W →
          2 ≤ G'.degree z ∧ (G'.degree z = 2 → W.card = 3 ∧ ∀ a, G'.Adj z a → a.1 ∈ W) := by
        intro z hzW
        have hsub : W.erase z.1 ⊆ (G'.neighborFinset z).map f := by
          intro x hx
          obtain ⟨hxne, hxW⟩ := Finset.mem_erase.mp hx
          have hxQ : x ∉ Q₀ := Finset.disjoint_right.mp hdisjQW hxW
          refine Finset.mem_map.mpr ⟨⟨x, hxQ⟩, ?_, rfl⟩
          rw [SimpleGraph.mem_neighborFinset]
          exact Or.inr ⟨hxne.symm, hzW, hxW⟩
        have hcard_er : (W.erase z.1).card = W.card - 1 := Finset.card_erase_of_mem hzW
        have hge : W.card - 1 ≤ G'.degree z := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_map f, ← hcard_er]
          exact Finset.card_le_card hsub
        refine ⟨by omega, fun hdeg2 => ?_⟩
        have hW3' : W.card = 3 := by omega
        have heq : W.erase z.1 = (G'.neighborFinset z).map f := by
          apply Finset.eq_of_subset_of_card_le hsub
          rw [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree, hdeg2, hcard_er, hW3']
        refine ⟨hW3', fun a hza => ?_⟩
        have ha_mem : a.1 ∈ W.erase z.1 := by
          rw [heq]; exact Finset.mem_map.mpr ⟨a, (SimpleGraph.mem_neighborFinset _ _ _).mpr hza, rfl⟩
        exact (Finset.mem_erase.mp ha_mem).2
      have hw₀Q : w₀ ∉ Q₀ := Finset.disjoint_right.mp hdisjQW hw₀W
      have ht₀Q : t₀ ∉ Q₀ := fun h => ht₀not (Finset.mem_union_left _ h)
      have ht₀W : t₀ ∉ W := fun h => ht₀not (Finset.mem_union_right _ h)
      have hw₀_ge3 : 3 ≤ G'.degree ⟨w₀, hw₀Q⟩ := by
        have h1 := (hG'_inW ⟨w₀, hw₀Q⟩ hw₀W).1
        by_contra hlt
        exact ht₀W (((hG'_inW ⟨w₀, hw₀Q⟩ hw₀W).2 (by omega)).2 ⟨t₀, ht₀Q⟩ (Or.inl hw₀t₀))
      have hLW' : SatisfiesLW G' := by
        refine ⟨?_, ?_⟩
        · intro z
          by_cases hzW : z.1 ∈ W
          · exact (hG'_inW z hzW).1
          · rw [(hG'_nonW z hzW).1]; exact hLW.1 z.1
        · intro z hz a b hza hzb ha hb
          by_cases hzW : z.1 ∈ W
          · obtain ⟨hW3', hznbr⟩ := (hG'_inW z hzW).2 hz
            have haW : a.1 ∈ W := hznbr a hza
            have hbW : b.1 ∈ W := hznbr b hzb
            have hzw : z.1 ≠ w₀ := fun h => by have : z = ⟨w₀, hw₀Q⟩ := Subtype.ext h; subst this; omega
            have haw : a.1 ≠ w₀ := fun h => by have : a = ⟨w₀, hw₀Q⟩ := Subtype.ext h; subst this; omega
            have hbw : b.1 ≠ w₀ := fun h => by have : b = ⟨w₀, hw₀Q⟩ := Subtype.ext h; subst this; omega
            have haz : a.1 ≠ z.1 := fun h => G'.ne_of_adj hza.symm (Subtype.ext h)
            have hbz : b.1 ≠ z.1 := fun h => G'.ne_of_adj hzb.symm (Subtype.ext h)
            let U := (W.erase w₀).erase z.1
            have hU1 : U.card = 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hzw, hzW⟩),
                Finset.card_erase_of_mem hw₀W, hW3']
            obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hU1
            have haU : a.1 ∈ U := Finset.mem_erase.mpr ⟨haz, Finset.mem_erase.mpr ⟨haw, haW⟩⟩
            have hbU : b.1 ∈ U := Finset.mem_erase.mpr ⟨hbz, Finset.mem_erase.mpr ⟨hbw, hbW⟩⟩
            rw [hc, Finset.mem_singleton] at haU hbU
            exact Subtype.ext (haU.trans hbU.symm)
          · have haW : a.1 ∉ W := fun h => hzW (((hG'_inW a h).2 ha).2 z hza.symm)
            have hbW : b.1 ∉ W := fun h => hzW (((hG'_inW b h).2 hb).2 z hzb.symm)
            rw [(hG'_nonW z hzW).1] at hz
            rw [(hG'_nonW a haW).1] at ha
            rw [(hG'_nonW b hbW).1] at hb
            exact Subtype.ext (hLW.2 z.1 hz a.1 b.1
              ((hG'_nonW z hzW).2 a hza) ((hG'_nonW z hzW).2 b hzb) ha hb)
      apply hasLWReduction_of_lift G' hQ₀ne hLW'
      intro T hT
      refine ⟨T.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ D₀, ?_, ?_⟩
      · intro x
        by_cases hxQ : x ∈ Q₀
        · obtain ⟨d, hd, hdx⟩ := hdom x (Or.inl hxQ)
          exact ⟨d, Finset.mem_union_right _ hd, hdx⟩
        · by_cases hxW : x ∈ W
          · obtain ⟨d, hd, hdx⟩ := hdom x (Or.inr ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp hxW).1))
            exact ⟨d, Finset.mem_union_right _ hd, hdx⟩
          · obtain ⟨t, htT, hadj⟩ := hT ⟨x, hxQ⟩
            exact ⟨t.1, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨t, htT, rfl⟩),
              ((hG'_nonW ⟨x, hxQ⟩ hxW).2 t hadj.symm).symm⟩
      · have h1 : (T.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ D₀).card ≤ T.card + D₀.card := by
          calc (T.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ D₀).card
              ≤ (T.map ⟨Subtype.val, Subtype.val_injective⟩).card + D₀.card := Finset.card_union_le _ _
            _ = T.card + D₀.card := by rw [Finset.card_map]
        omega
  -- Case 4: W.card = 2 ⇒ W = {w₁, w₂}
  have hW2 : W.card = 2 := by omega
  obtain ⟨w₁, w₂, hw12, hW_eq⟩ := Finset.card_eq_two.mp hW2
  have hw₁W : w₁ ∈ W := by rw [hW_eq]; simp
  have hw₂W : w₂ ∈ W := by rw [hW_eq]; simp
  have hw₁Q : w₁ ∉ Q₀ := (Finset.mem_sdiff.mp hw₁W).2
  have hw₂Q : w₂ ∉ Q₀ := (Finset.mem_sdiff.mp hw₂W).2
  have hyw₁ : G.Adj y w₁ := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp hw₁W).1
  have hyw₂ : G.Adj y w₂ := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp hw₂W).1
  have hdy3 : 3 ≤ G.degree y := by
    have hsub : ({u, w₁, w₂} : Finset V) ⊆ G.neighborFinset y := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [SimpleGraph.mem_neighborFinset]
      rcases hx with rfl | rfl | rfl <;> assumption
    have hcard3 : ({u, w₁, w₂} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hw12]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨fun h => hw₁Q (h ▸ huQ₀), fun h => hw₂Q (h ▸ huQ₀)⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hcard3]
    exact Finset.card_le_card hsub
  let w₁' : {x : V // x ∉ Q₀} := ⟨w₁, hw₁Q⟩
  let w₂' : {x : V // x ∉ Q₀} := ⟨w₂, hw₂Q⟩
  have hw12' : w₁' ≠ w₂' := fun h => hw12 (congrArg Subtype.val h)
  have hdel_w₁ : (delGraph G Q₀).degree w₁' = G.degree w₁ - 1 :=
    delGraph_degree_eq_sub_one G Q₀ w₁' hyQ₀ hyw₁.symm (fun q hq hadj => hport q hq w₁ hw₁Q hadj.symm)
  have hdel_w₂ : (delGraph G Q₀).degree w₂' = G.degree w₂ - 1 :=
    delGraph_degree_eq_sub_one G Q₀ w₂' hyQ₀ hyw₂.symm (fun q hq hadj => hport q hq w₂ hw₂Q hadj.symm)
  have hdel_other : ∀ z : {x : V // x ∉ Q₀}, z ≠ w₁' → z ≠ w₂' →
      (delGraph G Q₀).degree z = G.degree z.1 := by
    intro z hz1 hz2
    apply delGraph_degree_eq_of_disjoint
    intro q hq hadj
    have hzW := (hQ₀_exit q hq z.1 z.2 hadj.symm).2
    rw [hW_eq] at hzW
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzW
    rcases hzW with h1 | h2
    · exact hz1 (Subtype.ext h1)
    · exact hz2 (Subtype.ext h2)
  -- Subcase 4a: ¬ G.Adj w₁ w₂ ⇒ G' = addEdge (delGraph G Q₀) w₁' w₂' ALWAYS satisfies SatisfiesLW!
  by_cases hw12_adj : G.Adj w₁ w₂
  · -- Subcase 4b: G.Adj w₁ w₂
    -- (i) G.degree w₁ = 2 ∧ G.degree w₂ = 2 ⇒ Q₀ ∪ {w₁, w₂} closed!
    by_cases hboth2 : G.degree w₁ = 2 ∧ G.degree w₂ = 2
    · obtain ⟨hd1, hd2⟩ := hboth2
      have hw1_nbr : ∀ x : V, G.Adj w₁ x ↔ x = y ∨ x = w₂ :=
        adj_iff_of_deg_two hd1 (fun h => hw₂Q (h ▸ hyQ₀)) hyw₁.symm hw12_adj
      have hw2_nbr : ∀ x : V, G.Adj w₂ x ↔ x = y ∨ x = w₁ :=
        adj_iff_of_deg_two hd2 (fun h => hw₁Q (h ▸ hyQ₀)) hyw₂.symm hw12_adj.symm
      refine reduce_of_closed hLW (Q := Q₀ ∪ W) (D₀ := D₀) ⟨y, Finset.mem_union_left _ hyQ₀⟩ ?_ ?_ ?_
      · intro x hx t hxt
        rcases Finset.mem_union.mp hx with hxQ | hxW
        · by_cases htQ : t ∈ Q₀
          · exact Finset.mem_union_left _ htQ
          · exact Finset.mem_union_right _ (hQ₀_exit x hxQ t htQ hxt).2
        · rw [hW_eq] at hxW
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxW
          rcases hxW with rfl | rfl
          · rcases (hw1_nbr t).mp hxt with rfl | rfl
            · exact Finset.mem_union_left _ hyQ₀
            · exact Finset.mem_union_right _ hw₂W
          · rcases (hw2_nbr t).mp hxt with rfl | rfl
            · exact Finset.mem_union_left _ hyQ₀
            · exact Finset.mem_union_right _ hw₁W
      · intro x hx
        rcases Finset.mem_union.mp hx with hxQ | hxW
        · exact hdom x (Or.inl hxQ)
        · exact hdom x (Or.inr ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp hxW).1))
      · have hle : Q₀.card ≤ (Q₀ ∪ W).card := Finset.card_le_card Finset.subset_union_left
        omega
    -- (ii) One has degree 2, the other has degree ≥ 3 ⇒ reduce_of_addEdge_lemma2!
    have deg2_deg3_case : ∀ (a b : V) (haQ : a ∉ Q₀) (hbQ : b ∉ Q₀),
        a ≠ b → G.Adj y a → G.Adj y b → G.Adj a b →
        (delGraph G Q₀).degree ⟨a, haQ⟩ = 1 →
        2 ≤ (delGraph G Q₀).degree ⟨b, hbQ⟩ →
        (∀ z : {x : V // x ∉ Q₀}, z.1 ≠ a → z.1 ≠ b → (delGraph G Q₀).degree z = G.degree z.1) →
        G.degree a = 2 → 3 ≤ G.degree b → HasLWReduction G := by
      intro a b haQ hbQ hab hya hyb hadj hda_del hdb_del hoth hda hdb
      obtain ⟨z, hbz, hzy, hza⟩ := exists_third_neighbor_of_deg_ge_three (v := b) (a := y) (b := a) hdb
      have hzQ : z ∉ Q₀ := fun hzQ => hzy (hport z hzQ b hbQ hbz.symm)
      have ha_nbr : ∀ x : V, G.Adj a x ↔ x = y ∨ x = b :=
        adj_iff_of_deg_two hda (fun h => hbQ (h ▸ hyQ₀)) hya.symm hadj
      have hnadj_az : ¬ G.Adj a z := fun h => by
        rcases (ha_nbr z).mp h with rfl | rfl
        · exact hzy rfl
        · exact (G.ne_of_adj hbz).symm rfl
      have hzb : z ≠ b := (G.ne_of_adj hbz).symm
      have hLW' : SatisfiesLW (addEdge (delGraph G Q₀) ⟨a, haQ⟩ ⟨z, hzQ⟩) := by
        apply satisfiesLW_addEdge_of_deg1_ge3 hLW haQ hzQ hbQ hza.symm hnadj_az hadj.symm hbz
          hda_del ?_ hdb_del
        · intro v hva _ hvb
          exact Or.inr (hoth v hva hvb)
        · rw [addEdge_degree_right (delGraph G Q₀) (x₁ := ⟨a, haQ⟩) (x₂ := ⟨z, hzQ⟩) (fun h => hza (congrArg Subtype.val h).symm) hnadj_az,
            hoth ⟨z, hzQ⟩ hza hzb]
          dsimp only; have := hLW.1 z; omega
      exact reduce_of_addEdge_lemma2 hQ₀ne haQ hzQ hbQ hza.symm hnadj_az hadj.symm hbz hda_del hLW'
        (fun x hx => by
          rcases Finset.mem_insert.mp hx with rfl | hxQ
          · exact hdom x (Or.inr hya)
          · exact hdom x (Or.inl hxQ))
        hcard
    by_cases hdw1_2 : G.degree w₁ = 2
    · have hdw2_3 : 3 ≤ G.degree w₂ := by have := hLW.1 w₂; omega
      exact deg2_deg3_case w₁ w₂ hw₁Q hw₂Q hw12 hyw₁ hyw₂ hw12_adj (by change (delGraph G Q₀).degree w₁' = 1; omega) (by change 2 ≤ (delGraph G Q₀).degree w₂'; omega)
        (fun z hz1 hz2 => hdel_other z (fun h => hz1 (congrArg Subtype.val h))
          (fun h => hz2 (congrArg Subtype.val h)))
        hdw1_2 hdw2_3
    by_cases hdw2_2 : G.degree w₂ = 2
    · have hdw1_3 : 3 ≤ G.degree w₁ := by have := hLW.1 w₁; omega
      exact deg2_deg3_case w₂ w₁ hw₂Q hw₁Q hw12.symm hyw₂ hyw₁ hw12_adj.symm (by change (delGraph G Q₀).degree w₂' = 1; omega) (by change 2 ≤ (delGraph G Q₀).degree w₁'; omega)
        (fun z hz2 hz1 => hdel_other z (fun h => hz1 (congrArg Subtype.val h))
          (fun h => hz2 (congrArg Subtype.val h)))
        hdw2_2 hdw1_3
    -- (iii) 3 ≤ G.degree w₁ ∧ 3 ≤ G.degree w₂
    have hdw1_3 : 3 ≤ G.degree w₁ := by have := hLW.1 w₁; omega
    have hdw2_3 : 3 ≤ G.degree w₂ := by have := hLW.1 w₂; omega
    by_cases hLW_del : SatisfiesLW (delGraph G Q₀)
    · exact reduce_of_delGraph hQ₀ne hLW_del (fun x hx => hdom x (Or.inl hx)) hcard
    -- Apply hnorem_edge_dichotomy to G.Adj w₁ w₂!
    have no_two_deg2' : ∀ (a b : V), b ∉ Q₀ → G.Adj a y → G.Adj a b → G.degree a = 3 →
        ¬ (∃ p q : V, p ≠ q ∧ p ≠ b ∧ q ≠ b ∧ G.Adj a p ∧ G.Adj a q ∧ G.degree p = 2 ∧ G.degree q = 2) := by
      rintro a b hbQ hay hab hda ⟨p, q, hpq, hpb, hqb, hap, haq, hdp, hdq⟩
      have hpy : p ≠ y := by intro h; subst h; omega
      have hqy : q ≠ y := by intro h; subst h; omega
      have hby : b ≠ y := fun h => hbQ (h ▸ hyQ₀)
      have hsub : ({b, y, p, q} : Finset V) ⊆ G.neighborFinset a := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [SimpleGraph.mem_neighborFinset]
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      have hcard4 : ({b, y, p, q} : Finset V).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hpq]
        · simp [hpy.symm, hqy.symm]
        · simp [hby, hpb.symm, hqb.symm]
      have hle := Finset.card_le_card hsub
      rw [hcard4, SimpleGraph.card_neighborFinset_eq_degree, hda] at hle
      omega
    -- Symmetric helper for hnorem branch 4/5 (a has deg 3, P₂ z - r attached to a)
    have p2_branch : ∀ (a b : V) (haQ : a ∉ Q₀) (hbQ : b ∉ Q₀),
        a ≠ b → G.Adj y a → G.Adj y b → G.Adj a b →
        W = {a, b} →
        G.degree a = 3 → 3 ≤ G.degree b →
        (delGraph G Q₀).degree ⟨a, haQ⟩ = 2 →
        (delGraph G Q₀).degree ⟨b, hbQ⟩ = G.degree b - 1 →
        (∀ z : {x : V // x ∉ Q₀}, z.1 ≠ a → z.1 ≠ b → (delGraph G Q₀).degree z = G.degree z.1) →
        (∃ z r : V, z ≠ a ∧ z ≠ b ∧ r ≠ a ∧ r ≠ b ∧
          G.Adj a z ∧ G.Adj z r ∧ G.degree z = 2 ∧ G.degree r = 2) →
        HasLWReduction G := by
      intro a b haQ hbQ hab hya hyb hadj hWab hda hdb hda_del hdb_del hoth
        ⟨z, r, hza, hzb, hra, hrb, haz, hzr, hdz, hdr⟩
      have hzy : z ≠ y := by intro h; subst h; omega
      have hry : r ≠ y := by intro h; subst h; omega
      have hzQ : z ∉ Q₀ := fun hzQ => hzy (hport z hzQ a haQ haz.symm)
      have hrQ : r ∉ Q₀ := fun hrQ => hry (hport r hrQ z hzQ hzr.symm)
      have ha_nbr : ∀ x : V, G.Adj a x ↔ x = y ∨ x = b ∨ x = z := by
        have heq : G.neighborFinset a = {y, b, z} := by
          symm
          apply Finset.eq_of_subset_of_card_le
          · intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rw [SimpleGraph.mem_neighborFinset]
            rcases hx with rfl | rfl | rfl
            · exact hya.symm
            · exact hadj
            · exact haz
          · rw [SimpleGraph.card_neighborFinset_eq_degree, hda, Finset.card_insert_of_notMem,
              Finset.card_pair hzb.symm]
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨fun h => hbQ (h ▸ hyQ₀), hzy.symm⟩
        intro x; rw [← SimpleGraph.mem_neighborFinset, heq]; simp
      have hz_nbr : ∀ x : V, G.Adj z x ↔ x = a ∨ x = r :=
        adj_iff_of_deg_two hdz hra.symm haz.symm hzr
      have hnar : ¬ G.Adj a r := fun h => by
        rcases (ha_nbr r).mp h with rfl | rfl | rfl
        · exact hry rfl
        · exact hrb rfl
        · exact (G.ne_of_adj hzr) rfl
      obtain ⟨q, hrq, hqz⟩ := exists_other_neighbor_of_deg_ge_two (a := z) (by omega : 2 ≤ G.degree r)
      have hq_deg3 : 3 ≤ G.degree q := deg_ge_three_of_adj_p2 hLW hzr.symm hdr hdz hrq hqz
      have hq_ne_a : q ≠ a := fun h => hnar (h ▸ hrq.symm)
      have hq_ne_r : q ≠ r := (G.ne_of_adj hrq).symm
      have hq_notQ : q ∉ Q₀ := by
        intro hqQ
        have hqy := hport q hqQ r hrQ hrq.symm
        subst hqy
        have hrW : r ∈ W := Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hrq.symm, hrQ⟩
        rw [hWab] at hrW
        simp only [Finset.mem_insert, Finset.mem_singleton] at hrW
        rcases hrW with rfl | rfl
        · exact hra rfl
        · exact hrb rfl
      have hq_eq_b : q = b := by
        by_contra hqb
        have hq_no_y : ¬ G.Adj q y := fun h => by
          have hqW : q ∈ W := Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h.symm, hq_notQ⟩
          rw [hWab] at hqW
          simp only [Finset.mem_insert, Finset.mem_singleton] at hqW
          rcases hqW with h1 | h2
          · exact hq_ne_a h1
          · exact hqb h2
        have hq_no_a : ¬ G.Adj q a := fun h => by
          rcases (ha_nbr q).mp h.symm with rfl | rfl | rfl
          · exact hq_notQ hyQ₀
          · exact hqb rfl
          · exact hqz rfl
        have hq_no_z : ¬ G.Adj q z := fun h => by
          rcases (hz_nbr q).mp h.symm with rfl | rfl
          · exact hq_ne_a rfl
          · exact hq_ne_r rfl
        obtain ⟨t, hqt, htr, htb⟩ := exists_third_neighbor_of_deg_ge_three (v := q) (a := r) (b := b) hq_deg3
        have hta : t ≠ a := fun h => hq_no_a (h ▸ hqt)
        have htz : t ≠ z := fun h => hq_no_z (h ▸ hqt)
        have htq : t ≠ q := (G.ne_of_adj hqt).symm
        have hty : t ≠ y := fun h => hq_no_y (h ▸ hqt)
        have hy_ne_b : y ≠ b := fun h => hbQ (h ▸ hyQ₀)
        have hyP : y ∉ ({a, z, r, q} : Finset V) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => haQ (h ▸ hyQ₀), hzy.symm, hry.symm, fun h => hq_notQ (h ▸ hyQ₀)⟩
        have hbP : b ∉ ({a, z, r, q} : Finset V) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hab.symm, hzb.symm, hrb.symm, Ne.symm hqb⟩
        have htP : t ∉ ({a, z, r, q} : Finset V) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hta, htz, htr, htq⟩
        exact noLem5P2_false_of_three hno5 hzr hdz hdr haz.symm hra.symm hrq hqz
          hy_ne_b hty.symm htb.symm hyP hbP htP
          (Or.inl hya.symm) (Or.inl hadj) (Or.inr hqt)
      subst q
      by_cases hdb3 : G.degree b = 3
      · have hb_nbr : ∀ x : V, G.Adj b x ↔ x = y ∨ x = a ∨ x = r := by
          have heq : G.neighborFinset b = {y, a, r} := by
            symm
            apply Finset.eq_of_subset_of_card_le
            · intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rw [SimpleGraph.mem_neighborFinset]
              rcases hx with rfl | rfl | rfl
              · exact hyb.symm
              · exact hadj.symm
              · exact hrq.symm
            · rw [SimpleGraph.card_neighborFinset_eq_degree, hdb3, Finset.card_insert_of_notMem,
                Finset.card_pair hra.symm]
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h => haQ (h ▸ hyQ₀), hry.symm⟩
          intro x; rw [← SimpleGraph.mem_neighborFinset, heq]; simp
        have hr_nbr : ∀ x : V, G.Adj r x ↔ x = z ∨ x = b :=
          adj_iff_of_deg_two hdr hzb hzr.symm hrq
        let Q := insert r (insert z (insert b (insert a Q₀)))
        have hb_not : b ∉ insert a Q₀ := by simp [hab.symm, hbQ]
        have hz_not : z ∉ insert b (insert a Q₀) := by simp [hzb, hza, hzQ]
        have hr_not : r ∉ insert z (insert b (insert a Q₀)) := by
          simp [(G.ne_of_adj hzr).symm, hrb, hra, hrQ]
        have hQcard : Q.card = Q₀.card + 4 := by
          simp only [Q]
          rw [Finset.card_insert_of_notMem hr_not, Finset.card_insert_of_notMem hz_not,
            Finset.card_insert_of_notMem hb_not, Finset.card_insert_of_notMem haQ]
        refine reduce_of_closed hLW (Q := Q) (D₀ := insert z (insert a D₀)) ⟨y, by simp [Q, hyQ₀]⟩ ?_ ?_ ?_
        · intro x hx t hxt
          simp only [Q, Finset.mem_insert] at hx ⊢
          rcases hx with rfl | rfl | rfl | rfl | hxQ
          · rcases (hr_nbr t).mp hxt with rfl | rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl))
          · rcases (hz_nbr t).mp hxt with rfl | rfl
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inl rfl
          · rcases (hb_nbr t).mp hxt with rfl | rfl | rfl
            · exact Or.inr (Or.inr (Or.inr (Or.inr hyQ₀)))
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inl rfl
          · rcases (ha_nbr t).mp hxt with rfl | rfl | rfl
            · exact Or.inr (Or.inr (Or.inr (Or.inr hyQ₀)))
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inl rfl)
          · by_cases htQ : t ∈ Q₀
            · exact Or.inr (Or.inr (Or.inr (Or.inr htQ)))
            · have htW := (hQ₀_exit x hxQ t htQ hxt).2
              rw [hWab] at htW
              simp only [Finset.mem_insert, Finset.mem_singleton] at htW
              rcases htW with rfl | rfl
              · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
              · exact Or.inr (Or.inr (Or.inl rfl))
        · intro x hx
          simp only [Q, Finset.mem_insert] at hx
          rcases hx with rfl | rfl | rfl | rfl | hxQ
          · exact ⟨z, Finset.mem_insert_self _ _, hzr⟩
          · exact ⟨a, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), haz⟩
          · obtain ⟨d, hd, hdx⟩ := hdom x (Or.inr hyb)
            exact ⟨d, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hd), hdx⟩
          · obtain ⟨d, hd, hdx⟩ := hdom x (Or.inr hya)
            exact ⟨d, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hd), hdx⟩
          · obtain ⟨d, hd, hdx⟩ := hdom x (Or.inl hxQ)
            exact ⟨d, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hd), hdx⟩
        · have hle : (insert z (insert a D₀)).card ≤ D₀.card + 2 := by
            calc (insert z (insert a D₀)).card ≤ (insert a D₀).card + 1 := Finset.card_insert_le _ _
              _ ≤ D₀.card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
          omega
      · have hdb4 : 4 ≤ G.degree b := by omega
        have hLW' : SatisfiesLW (addEdge (delGraph G Q₀) ⟨a, haQ⟩ ⟨r, hrQ⟩) := by
          apply satisfiesLW_addEdge_diamond hLW haQ hrQ hra.symm hnar hda_del
            (by rw [hoth ⟨r, hrQ⟩ hra hrb]; exact hdr)
          intro v hva _
          by_cases hvb : v.1 = b
          · have : v = ⟨b, hbQ⟩ := Subtype.ext hvb; subst this; left; omega
          · exact Or.inr (hoth v hva hvb)
        exact reduce_of_addEdge_diamond hQ₀ne haQ hrQ hzQ hbQ hra.symm hzb hnar
          haz.symm hzr hadj.symm hrq.symm hda_del
          (by rw [hoth ⟨r, hrQ⟩ hra hrb]; exact hdr)
          (by rw [hoth ⟨z, hzQ⟩ hza hzb]; exact hdz)
          hLW' (fun x hx => hdom x (Or.inl hx)) hcard
    rcases hnorem_edge_dichotomy hLW hnorem hw12_adj hdw1_3 hdw2_3 with
      ⟨hd1, h⟩ | ⟨hd2, h⟩ | ⟨hd1, hd2, r, hdr, hr1, hr2⟩ | ⟨hd1, h⟩ | ⟨hd2, h⟩
    · exact (no_two_deg2' w₁ w₂ hw₂Q hyw₁.symm hw12_adj hd1 h).elim
    · exact (no_two_deg2' w₂ w₁ hw₁Q hyw₂.symm hw12_adj.symm hd2 h).elim
    · -- Both have degree 3 and share deg-2 neighbor r ⇒ Q₀ ∪ {w₁, w₂, r} closed!
      have hry : r ≠ y := by intro h; subst h; omega
      have hrQ : r ∉ Q₀ := fun hrQ => hry (hport r hrQ w₁ hw₁Q hr1)
      have hrw1 : r ≠ w₁ := G.ne_of_adj hr1
      have hrw2 : r ≠ w₂ := G.ne_of_adj hr2
      have hw1_nbr : ∀ x : V, G.Adj w₁ x ↔ x = y ∨ x = w₂ ∨ x = r := by
        have heq : G.neighborFinset w₁ = {y, w₂, r} := by
          symm
          apply Finset.eq_of_subset_of_card_le
          · intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rw [SimpleGraph.mem_neighborFinset]
            rcases hx with rfl | rfl | rfl
            · exact hyw₁.symm
            · exact hw12_adj
            · exact hr1.symm
          · rw [SimpleGraph.card_neighborFinset_eq_degree, hd1, Finset.card_insert_of_notMem,
              Finset.card_pair hrw2.symm]
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨fun h => hw₂Q (h ▸ hyQ₀), hry.symm⟩
        intro x; rw [← SimpleGraph.mem_neighborFinset, heq]; simp
      have hw2_nbr : ∀ x : V, G.Adj w₂ x ↔ x = y ∨ x = w₁ ∨ x = r := by
        have heq : G.neighborFinset w₂ = {y, w₁, r} := by
          symm
          apply Finset.eq_of_subset_of_card_le
          · intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rw [SimpleGraph.mem_neighborFinset]
            rcases hx with rfl | rfl | rfl
            · exact hyw₂.symm
            · exact hw12_adj.symm
            · exact hr2.symm
          · rw [SimpleGraph.card_neighborFinset_eq_degree, hd2, Finset.card_insert_of_notMem,
              Finset.card_pair hrw1.symm]
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨fun h => hw₁Q (h ▸ hyQ₀), hry.symm⟩
        intro x; rw [← SimpleGraph.mem_neighborFinset, heq]; simp
      have hr_nbr : ∀ x : V, G.Adj r x ↔ x = w₁ ∨ x = w₂ :=
        adj_iff_of_deg_two hdr hw12 hr1 hr2
      let Q := insert r (insert w₂ (insert w₁ Q₀))
      have hw2_not : w₂ ∉ insert w₁ Q₀ := by simp [hw12.symm, hw₂Q]
      have hr_not : r ∉ insert w₂ (insert w₁ Q₀) := by simp [hrw2, hrw1, hrQ]
      have hQcard : Q.card = Q₀.card + 3 := by
        simp only [Q]
        rw [Finset.card_insert_of_notMem hr_not, Finset.card_insert_of_notMem hw2_not,
          Finset.card_insert_of_notMem hw₁Q]
      refine reduce_of_closed hLW (Q := Q) (D₀ := insert w₁ D₀) ⟨y, by simp [Q, hyQ₀]⟩ ?_ ?_ ?_
      · intro x hx t hxt
        simp only [Q, Finset.mem_insert] at hx ⊢
        rcases hx with rfl | rfl | rfl | hxQ
        · rcases (hr_nbr t).mp hxt with rfl | rfl
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inl rfl)
        · rcases (hw2_nbr t).mp hxt with rfl | rfl | rfl
          · exact Or.inr (Or.inr (Or.inr hyQ₀))
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inl rfl
        · rcases (hw1_nbr t).mp hxt with rfl | rfl | rfl
          · exact Or.inr (Or.inr (Or.inr hyQ₀))
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
        · by_cases htQ : t ∈ Q₀
          · exact Or.inr (Or.inr (Or.inr htQ))
          · have htW := (hQ₀_exit x hxQ t htQ hxt).2
            rw [hW_eq] at htW
            simp only [Finset.mem_insert, Finset.mem_singleton] at htW
            rcases htW with rfl | rfl
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inl rfl)
      · intro x hx
        simp only [Q, Finset.mem_insert] at hx
        rcases hx with rfl | rfl | rfl | hxQ
        · exact ⟨w₁, Finset.mem_insert_self _ _, hr1.symm⟩
        · obtain ⟨d, hd, hdx⟩ := hdom x (Or.inr hyw₂)
          exact ⟨d, Finset.mem_insert_of_mem hd, hdx⟩
        · obtain ⟨d, hd, hdx⟩ := hdom x (Or.inr hyw₁)
          exact ⟨d, Finset.mem_insert_of_mem hd, hdx⟩
        · obtain ⟨d, hd, hdx⟩ := hdom x (Or.inl hxQ)
          exact ⟨d, Finset.mem_insert_of_mem hd, hdx⟩
      · have hle := Finset.card_insert_le w₁ D₀
        omega
    · exact p2_branch w₁ w₂ hw₁Q hw₂Q hw12 hyw₁ hyw₂ hw12_adj hW_eq hd1 hdw2_3 (by change (delGraph G Q₀).degree w₁' = 2; omega) hdel_w₂
        (fun z hz1 hz2 => hdel_other z (fun h => hz1 (congrArg Subtype.val h))
          (fun h => hz2 (congrArg Subtype.val h))) h
    · exact p2_branch w₂ w₁ hw₂Q hw₁Q hw12.symm hyw₂ hyw₁ hw12_adj.symm
        (by rw [hW_eq, Finset.pair_comm]) hd2 hdw1_3 (by change (delGraph G Q₀).degree w₂' = 2; omega) hdel_w₁
        (fun z hz2 hz1 => hdel_other z (fun h => hz1 (congrArg Subtype.val h))
          (fun h => hz2 (congrArg Subtype.val h)))
        (by obtain ⟨z, r, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h; exact ⟨z, r, h2, h1, h4, h3, h5, h6, h7, h8⟩)
  · -- Subcase 4a: ¬ G.Adj w₁ w₂ ⇒ addEdge (delGraph G Q₀) w₁' w₂' satisfies SatisfiesLW!
    let G' := addEdge (delGraph G Q₀) w₁' w₂'
    have hG'_deg : ∀ z : {x : V // x ∉ Q₀}, G'.degree z = G.degree z.1 := by
      intro z
      by_cases hz1 : z = w₁'
      · subst hz1
        rw [addEdge_degree_left (delGraph G Q₀) hw12' hw12_adj, hdel_w₁]
        dsimp only [w₁']; have := hLW.1 w₁; omega
      · by_cases hz2 : z = w₂'
        · subst hz2
          rw [addEdge_degree_right (delGraph G Q₀) hw12' hw12_adj, hdel_w₂]
          dsimp only [w₂']; have := hLW.1 w₂; omega
        · rw [addEdge_degree_other (delGraph G Q₀) hz1 hz2, hdel_other z hz1 hz2]
    have no_p3_at : ∀ (a b : V) (haQ : a ∉ Q₀) (hbQ : b ∉ Q₀),
        a ≠ b → G.Adj y a → G.Adj y b → ¬ G.Adj a b → W = {a, b} →
        G.degree a = 2 → G.degree b = 2 →
        ¬ (∃ c : V, c ∉ Q₀ ∧ c ≠ b ∧ G.Adj a c ∧ G.degree c = 2) := by
      rintro a b haQ hbQ hab hya hyb hnab hWab hda hdb ⟨c, hcQ, hcb, hac, hdc⟩
      have hca : c ≠ a := (G.ne_of_adj hac).symm
      have hcy : c ≠ y := fun h => hcQ (h ▸ hyQ₀)
      have ha_nbr : ∀ x : V, G.Adj a x ↔ x = y ∨ x = c :=
        adj_iff_of_deg_two hda hcy.symm hya.symm hac
      obtain ⟨q, hcq, hqa⟩ := exists_other_neighbor_of_deg_ge_two (a := a) (by omega : 2 ≤ G.degree c)
      have hq_deg3 : 3 ≤ G.degree q := deg_ge_three_of_adj_p2 hLW hac.symm hdc hda hcq hqa
      have hqb : q ≠ b := by intro h; subst h; omega
      have hqc : q ≠ c := (G.ne_of_adj hcq).symm
      have hq_notQ : q ∉ Q₀ := by
        intro hqQ
        have hqy := hport q hqQ c hcQ hcq.symm
        subst hqy
        have hcW : c ∈ W := Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hcq.symm, hcQ⟩
        rw [hWab] at hcW
        simp only [Finset.mem_insert, Finset.mem_singleton] at hcW
        rcases hcW with rfl | rfl
        · exact hca rfl
        · exact hcb rfl
      have hq_no_y : ¬ G.Adj q y := fun h => by
        have hqW : q ∈ W := Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h.symm, hq_notQ⟩
        rw [hWab] at hqW
        simp only [Finset.mem_insert, Finset.mem_singleton] at hqW
        rcases hqW with rfl | rfl
        · exact hqa rfl
        · exact hqb rfl
      have hq_no_a : ¬ G.Adj q a := fun h => by
        rcases (ha_nbr q).mp h.symm with rfl | rfl
        · exact hq_notQ hyQ₀
        · exact hqc rfl
      obtain ⟨t, hqt, htc, htb⟩ := exists_third_neighbor_of_deg_ge_three (v := q) (a := c) (b := b) hq_deg3
      have hta : t ≠ a := fun h => hq_no_a (h ▸ hqt)
      have hty : t ≠ y := fun h => hq_no_y (h ▸ hqt)
      have htq : t ≠ q := (G.ne_of_adj hqt).symm
      have ht_notQ : t ∉ Q₀ := fun htQ => hty (hport t htQ q hq_notQ hqt.symm)
      have hu_ne_b : u ≠ b := fun h => hbQ (h ▸ huQ₀)
      have hu_ne_t : u ≠ t := fun h => ht_notQ (h ▸ huQ₀)
      have huP : u ∉ ({y, a, c, q} : Finset V) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨(G.ne_of_adj hyu).symm, fun h => haQ (h ▸ huQ₀),
          fun h => hcQ (h ▸ huQ₀), fun h => hq_notQ (h ▸ huQ₀)⟩
      have hbP : b ∉ ({y, a, c, q} : Finset V) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hbQ (h ▸ hyQ₀), hab.symm, hcb.symm, hqb.symm⟩
      have htP : t ∉ ({y, a, c, q} : Finset V) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hty, hta, htc, htq⟩
      exact noLem5P2_false_of_three hno5 hac hda hdc hya.symm hcy.symm hcq hqa
        hu_ne_b hu_ne_t htb.symm huP hbP htP
        (Or.inl hyu) (Or.inl hyb) (Or.inr hqt)
    have hLW' : SatisfiesLW G' := by
      refine ⟨fun z => by rw [hG'_deg z]; exact hLW.1 z.1, ?_⟩
      intro z hz a b hza hzb ha hb
      rw [hG'_deg z] at hz
      rw [hG'_deg a] at ha
      rw [hG'_deg b] at hb
      by_contra hab
      rw [addEdge_adj] at hza hzb
      rcases hza with hzaG | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · rcases hzb with hzbG | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact hab (Subtype.ext (hLW.2 z.1 hz a.1 b.1 hzaG hzbG ha hb))
        · exact no_p3_at w₁ w₂ hw₁Q hw₂Q hw12 hyw₁ hyw₂ hw12_adj hW_eq hz hb
            ⟨a.1, a.2, fun h => hab (Subtype.ext h), hzaG, ha⟩
        · exact no_p3_at w₂ w₁ hw₂Q hw₁Q hw12.symm hyw₂ hyw₁ (fun h => hw12_adj h.symm)
            (by rw [hW_eq, Finset.pair_comm]) hz hb
            ⟨a.1, a.2, fun h => hab (Subtype.ext h), hzaG, ha⟩
      · rcases hzb with hzbG | ⟨_, ⟨_, rfl⟩ | ⟨h21, _⟩⟩
        · exact no_p3_at w₁ w₂ hw₁Q hw₂Q hw12 hyw₁ hyw₂ hw12_adj hW_eq hz ha
            ⟨b.1, b.2, fun h => hab (Subtype.ext h.symm), hzbG, hb⟩
        · exact hab rfl
        · exact hw12' h21
      · rcases hzb with hzbG | ⟨_, ⟨h12, _⟩ | ⟨_, rfl⟩⟩
        · exact no_p3_at w₂ w₁ hw₂Q hw₁Q hw12.symm hyw₂ hyw₁ (fun h => hw12_adj h.symm)
            (by rw [hW_eq, Finset.pair_comm]) hz ha
            ⟨b.1, b.2, fun h => hab (Subtype.ext h.symm), hzbG, hb⟩
        · exact hw12' h12.symm
        · exact hab rfl
    apply hasLWReduction_of_lift G' hQ₀ne hLW'
    intro T hT
    refine ⟨T.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ D₀, ?_, ?_⟩
    · intro x
      by_cases hxQ : x ∈ Q₀
      · obtain ⟨d, hd, hdx⟩ := hdom x (Or.inl hxQ)
        exact ⟨d, Finset.mem_union_right _ hd, hdx⟩
      · by_cases hx1 : x = w₁
        · subst hx1
          obtain ⟨d, hd, hdx⟩ := hdom x (Or.inr hyw₁)
          exact ⟨d, Finset.mem_union_right _ hd, hdx⟩
        · by_cases hx2 : x = w₂
          · subst hx2
            obtain ⟨d, hd, hdx⟩ := hdom x (Or.inr hyw₂)
            exact ⟨d, Finset.mem_union_right _ hd, hdx⟩
          · obtain ⟨t, htT, hadj⟩ := hT ⟨x, hxQ⟩
            rw [addEdge_adj] at hadj
            rcases hadj with hG | ⟨_, ⟨_, h2⟩ | ⟨_, h1⟩⟩
            · exact ⟨t.1, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨t, htT, rfl⟩), hG⟩
            · exact (hx2 (congrArg Subtype.val h2)).elim
            · exact (hx1 (congrArg Subtype.val h1)).elim
    · have h1 : (T.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ D₀).card ≤ T.card + D₀.card := by
        calc (T.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ D₀).card
            ≤ (T.map ⟨Subtype.val, Subtype.val_injective⟩).card + D₀.card := Finset.card_union_le _ _
          _ = T.card + D₀.card := by rw [Finset.card_map]
      omega

/-- **Block Reduction 3 (`reduce_of_two_one_exit`):**
Shared reduction for Lemma 6 Cases 1.1.1 and 1.2.1 when `M` has size 6 with two distinct single-exit
ports `y₁ → v₁` and `y₂ → v₂` (`v₁ ≠ v₂`), `G.degree v₂ = 2` with other neighbor `w₂` of degree ≥ 3,
and `y₁` has at least 2 neighbors inside `M`. -/
lemma reduce_of_two_one_exit {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hLW : SatisfiesLW G) (hno5 : NoLem5P2 G)
    {M D₁ D₂ D₃ : Finset V} {y₁ y₂ v₁ v₂ w₂ : V}
    (hMcard : M.card = 6) (hy₁M : y₁ ∈ M) (hy₂M : y₂ ∈ M) (hy12 : y₁ ≠ y₂)
    (hv₁M : v₁ ∉ M) (hv₂M : v₂ ∉ M) (hv12 : v₁ ≠ v₂)
    (hMexit : ∀ x ∈ M, ∀ z : V, z ∉ M → G.Adj x z → (x = y₁ ∧ z = v₁) ∨ (x = y₂ ∧ z = v₂))
    (hy1v1 : G.Adj y₁ v₁) (hy2v2 : G.Adj y₂ v₂)
    (hdv2 : G.degree v₂ = 2) (hv2w2 : G.Adj v₂ w₂) (hw2_ne_y2 : w₂ ≠ y₂) (hdw2 : 3 ≤ G.degree w₂)
    (hdom1 : ∀ x ∈ insert v₁ M, ∃ d ∈ D₁, G.Adj d x) (hcard1 : D₁.card ≤ 3)
    (hdom2 : ∀ x ∈ insert v₂ M, ∃ d ∈ D₂, G.Adj d x) (hcard2 : D₂.card ≤ 3)
    (hdom3 : ∀ x : V, (x ∈ M.erase y₁ ∨ x = v₂ ∨ x = w₂ ∨ G.Adj w₂ x) → ∃ d ∈ D₃, G.Adj d x)
    (hcard3 : D₃.card ≤ 4) :
    HasLWReduction G := by
  have hMne : M.Nonempty := ⟨y₁, hy₁M⟩
  have hw2M : w₂ ∉ M := by
    intro hw2M
    rcases hMexit w₂ hw2M v₂ hv₂M hv2w2.symm with ⟨_, h1⟩ | ⟨h2, _⟩
    · exact hv12 h1.symm
    · exact hw2_ne_y2 h2
  have hv2_nbrG : ∀ x : V, G.Adj v₂ x ↔ x = y₂ ∨ x = w₂ :=
    adj_iff_of_deg_two hdv2 hw2_ne_y2.symm hy2v2.symm hv2w2
  have hdel_v2 : (delGraph G M).degree ⟨v₂, hv₂M⟩ = 1 := by
    have h := delGraph_degree_eq_sub_one G M ⟨v₂, hv₂M⟩ hy₂M hy2v2.symm
      (fun q hq hadj => by
        rcases (hv2_nbrG q).mp hadj with rfl | rfl
        · rfl
        · exact (hw2M hq).elim)
    dsimp only at h; omega
  have hdel_v1 : (delGraph G M).degree ⟨v₁, hv₁M⟩ = G.degree v₁ - 1 := by
    apply delGraph_degree_eq_sub_one G M ⟨v₁, hv₁M⟩ hy₁M hy1v1.symm
    intro q hq hadj
    rcases hMexit q hq v₁ hv₁M hadj.symm with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1
    · exact (hv12 h2).elim
  have hdel_other : ∀ z : {x : V // x ∉ M}, z.1 ≠ v₁ → z.1 ≠ v₂ →
      (delGraph G M).degree z = G.degree z.1 := by
    intro z hz1 hz2
    apply delGraph_degree_eq_of_disjoint
    intro q hq hadj
    rcases hMexit q hq z.1 z.2 hadj.symm with ⟨_, h1⟩ | ⟨_, h2⟩
    · exact hz1 h1
    · exact hz2 h2
  -- Subcase 1: w₂ = v₁ ⇒ addEdge Lemma 2 on M with a=v₂, b=r, c=v₁, D₂
  by_cases hw2v1 : w₂ = v₁
  · subst hw2v1
    have hdv1_del : 2 ≤ (delGraph G M).degree ⟨w₂, hv₁M⟩ := by rw [hdel_v1]; omega
    obtain ⟨r', hv1r', hr'_ne_v2⟩ := exists_other_neighbor_of_deg_ge_two (a := ⟨v₂, hv₂M⟩) hdv1_del
    have hr_ne_v1 : r'.1 ≠ w₂ := (G.ne_of_adj hv1r').symm
    have hr_ne_v2 : r'.1 ≠ v₂ := fun h => hr'_ne_v2 (Subtype.ext h)
    have hnadj_v2r : ¬ G.Adj v₂ r'.1 := fun h => by
      rcases (hv2_nbrG r'.1).mp h with rfl | rfl
      · exact r'.2 hy₂M
      · exact hr_ne_v1 rfl
    have hLW' : SatisfiesLW (addEdge (delGraph G M) ⟨v₂, hv₂M⟩ r') := by
      apply satisfiesLW_addEdge_of_deg1_ge3 hLW hv₂M r'.2 hv₁M hr_ne_v2.symm hnadj_v2r
        hv2w2.symm hv1r' hdel_v2 ?_ hdv1_del
      · intro z hzv2 _ hzv1
        exact Or.inr (hdel_other z hzv1 hzv2)
      · rw [addEdge_degree_right (delGraph G M) hr'_ne_v2.symm hnadj_v2r,
          hdel_other r' hr_ne_v1 hr_ne_v2]
        have := hLW.1 r'.1; omega
    exact reduce_of_addEdge_lemma2 hMne hv₂M r'.2 hv₁M hr_ne_v2.symm hnadj_v2r
      hv2w2.symm hv1r' hdel_v2 hLW' hdom2 (by omega)
  -- Now w₂ ≠ v₁!
  have hnadj_v2v1 : ¬ G.Adj v₂ v₁ := fun h => by
    rcases (hv2_nbrG v₁).mp h with rfl | rfl
    · exact hv₁M hy₂M
    · exact hw2v1 rfl
  let v₁' : {x : V // x ∉ M} := ⟨v₁, hv₁M⟩
  let v₂' : {x : V // x ∉ M} := ⟨v₂, hv₂M⟩
  let w₂' : {x : V // x ∉ M} := ⟨w₂, hw2M⟩
  have hv12' : v₁' ≠ v₂' := fun h => hv12 (congrArg Subtype.val h)
  have hw2v1' : w₂' ≠ v₁' := fun h => hw2v1 (congrArg Subtype.val h)
  have hw2v2' : w₂' ≠ v₂' := fun h => (G.ne_of_adj hv2w2).symm (congrArg Subtype.val h)
  -- Subcase 2: G.Adj v₁ w₂ ⇒ addEdge Lemma 2 on M with a=v₂, b=v₁, c=w₂, D₂
  by_cases hadj_v1w2 : G.Adj v₁ w₂
  · let G' := addEdge (delGraph G M) v₂' v₁'
    have hG'_v2 : G'.degree v₂' = 2 := by
      rw [addEdge_degree_left (delGraph G M) hv12'.symm hnadj_v2v1, hdel_v2]
    have hG'_v1 : G'.degree v₁' = G.degree v₁ := by
      rw [addEdge_degree_right (delGraph G M) hv12'.symm hnadj_v2v1, hdel_v1]
      have := hLW.1 v₁; omega
    have hG'_other : ∀ z : {x : V // x ∉ M}, z ≠ v₁' → z ≠ v₂' → G'.degree z = G.degree z.1 := by
      intro z hz1 hz2
      rw [addEdge_degree_other (delGraph G M) hz2 hz1,
        hdel_other z (fun h => hz1 (Subtype.ext h)) (fun h => hz2 (Subtype.ext h))]
    have hG'_w2 : 3 ≤ G'.degree w₂' := by rw [hG'_other w₂' hw2v1' hw2v2']; exact hdw2
    have hG'_v2_nbr : ∀ x : {x : V // x ∉ M}, G'.Adj v₂' x ↔ x = w₂' ∨ x = v₁' :=
      adj_iff_of_deg_two hG'_v2 hw2v1'
        ((addEdge_adj _ _ _ _ _).mpr (Or.inl hv2w2))
        ((addEdge_adj _ _ _ _ _).mpr (Or.inr ⟨hv12'.symm, Or.inl ⟨rfl, rfl⟩⟩))
    have hLW' : SatisfiesLW G' := by
      refine ⟨?_, ?_⟩
      · intro z
        by_cases hz1 : z = v₁'
        · subst hz1; rw [hG'_v1]; exact hLW.1 v₁
        · by_cases hz2 : z = v₂'
          · subst hz2; omega
          · rw [hG'_other z hz1 hz2]; exact hLW.1 z.1
      · intro z hz a b hza hzb ha hb
        have haw2 : a ≠ w₂' := by intro h; subst h; change G'.degree w₂' = 2 at ha; omega
        have hbw2 : b ≠ w₂' := by intro h; subst h; change G'.degree w₂' = 2 at hb; omega
        have hzw2 : z ≠ w₂' := by intro h; subst h; change G'.degree w₂' = 2 at hz; omega
        by_cases hz2 : z = v₂'
        · subst hz2
          rcases (hG'_v2_nbr a).mp hza with rfl | rfl
          · exact (haw2 rfl).elim
          · rcases (hG'_v2_nbr b).mp hzb with rfl | rfl
            · exact (hbw2 rfl).elim
            · rfl
        · by_cases hz1 : z = v₁'
          · subst hz1
            have hv1_nbr : ∀ x : {x : V // x ∉ M}, G'.Adj v₁' x ↔ x = w₂' ∨ x = v₂' :=
              adj_iff_of_deg_two hz hw2v2'
                ((addEdge_adj _ _ _ _ _).mpr (Or.inl hadj_v1w2))
                ((addEdge_adj _ _ _ _ _).mpr (Or.inr ⟨hv12', Or.inr ⟨rfl, rfl⟩⟩))
            rcases (hv1_nbr a).mp hza with rfl | rfl
            · exact (haw2 rfl).elim
            · rcases (hv1_nbr b).mp hzb with rfl | rfl
              · exact (hbw2 rfl).elim
              · rfl
          · have ha2 : a ≠ v₂' := by
              intro h; subst h
              rcases (hG'_v2_nbr z).mp hza.symm with rfl | rfl
              · exact hzw2 rfl
              · exact hz1 rfl
            have hb2 : b ≠ v₂' := by
              intro h; subst h
              rcases (hG'_v2_nbr z).mp hzb.symm with rfl | rfl
              · exact hzw2 rfl
              · exact hz1 rfl
            have hzaG : G.Adj z.1 a.1 := by
              rw [addEdge_adj] at hza
              rcases hza with hG | ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩
              · exact hG
              · exact (hz2 h).elim
              · exact (ha2 h).elim
            have hzbG : G.Adj z.1 b.1 := by
              rw [addEdge_adj] at hzb
              rcases hzb with hG | ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩
              · exact hG
              · exact (hz2 h).elim
              · exact (hb2 h).elim
            have hzG : G.degree z.1 = 2 := by rw [← hG'_other z hz1 hz2]; exact hz
            have haG : G.degree a.1 = 2 := by
              by_cases ha1 : a = v₁'
              · subst ha1; rwa [hG'_v1] at ha
              · rwa [hG'_other a ha1 ha2] at ha
            have hbG : G.degree b.1 = 2 := by
              by_cases hb1 : b = v₁'
              · subst hb1; rwa [hG'_v1] at hb
              · rwa [hG'_other b hb1 hb2] at hb
            exact Subtype.ext (hLW.2 z.1 hzG a.1 b.1 hzaG hzbG haG hbG)
    exact reduce_of_addEdge_lemma2 hMne hv₂M hv₁M hw2M hv12.symm hnadj_v2v1
      hv2w2.symm hadj_v1w2.symm hdel_v2 hLW' hdom2 (by omega)
  -- Subcase 3: ¬ G.Adj v₁ w₂ and ∃ common neighbor z outside M ∪ {v₂, w₂}
  by_cases hcommon : ∃ z : V, z ∉ M ∧ z ≠ v₂ ∧ z ≠ w₂ ∧ G.Adj v₁ z ∧ G.Adj w₂ z
  · obtain ⟨z, hzM, hzv2, hzw2, hv1z, hw2z⟩ := hcommon
    let G' := addEdge (delGraph G M) v₁' v₂'
    have hG'_v1 : G'.degree v₁' = G.degree v₁ := by
      rw [addEdge_degree_left (delGraph G M) hv12' (fun h => hnadj_v2v1 h.symm), hdel_v1]
      have := hLW.1 v₁; omega
    have hG'_v2 : G'.degree v₂' = 2 := by
      rw [addEdge_degree_right (delGraph G M) hv12' (fun h => hnadj_v2v1 h.symm), hdel_v2]
    have hG'_other : ∀ x : {x : V // x ∉ M}, x ≠ v₁' → x ≠ v₂' → G'.degree x = G.degree x.1 := by
      intro x hx1 hx2
      rw [addEdge_degree_other (delGraph G M) hx1 hx2,
        hdel_other x (fun h => hx1 (Subtype.ext h)) (fun h => hx2 (Subtype.ext h))]
    have hG'_w2 : 3 ≤ G'.degree w₂' := by rw [hG'_other w₂' hw2v1' hw2v2']; exact hdw2
    have hG'_v2_nbr : ∀ x : {x : V // x ∉ M}, G'.Adj v₂' x ↔ x = v₁' ∨ x = w₂' :=
      adj_iff_of_deg_two hG'_v2 hw2v1'.symm
        ((addEdge_adj _ _ _ _ _).mpr (Or.inr ⟨hv12'.symm, Or.inr ⟨rfl, rfl⟩⟩))
        ((addEdge_adj _ _ _ _ _).mpr (Or.inl hv2w2))
    have hLW' : SatisfiesLW G' := by
      refine ⟨?_, ?_⟩
      · intro x
        by_cases hx1 : x = v₁'
        · subst hx1; rw [hG'_v1]; exact hLW.1 v₁
        · by_cases hx2 : x = v₂'
          · subst hx2; omega
          · rw [hG'_other x hx1 hx2]; exact hLW.1 x.1
      · intro x hx a b hxa hxb ha hb
        have haw2 : a ≠ w₂' := by intro h; subst h; change G'.degree w₂' = 2 at ha; omega
        have hbw2 : b ≠ w₂' := by intro h; subst h; change G'.degree w₂' = 2 at hb; omega
        have hxw2 : x ≠ w₂' := by intro h; subst h; change G'.degree w₂' = 2 at hx; omega
        by_cases hx2 : x = v₂'
        · subst hx2
          rcases (hG'_v2_nbr a).mp hxa with rfl | rfl
          · rcases (hG'_v2_nbr b).mp hxb with rfl | rfl
            · rfl
            · exact (hbw2 rfl).elim
          · exact (haw2 rfl).elim
        · -- Helper: if G.degree v₁ = 2 and G.degree z = 2, hno5 gives False!
          have hno_v1z : ¬ (G.degree v₁ = 2 ∧ G.degree z = 2) := by
            rintro ⟨hdv1, hdz⟩
            by_cases hdy1 : G.degree y₁ = 2
            · exact hzM ((hLW.2 v₁ hdv1 y₁ z hy1v1.symm hv1z hdy1 hdz) ▸ hy₁M)
            have hdy1_ge3 : 3 ≤ G.degree y₁ := by have := hLW.1 y₁; omega
            have hy1_eq : G.neighborFinset y₁ ∩ M = (G.neighborFinset y₁).erase v₁ := by
              ext q
              simp only [Finset.mem_inter, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
              constructor
              · rintro ⟨hq, hqM⟩
                exact ⟨fun h => hv₁M (h ▸ hqM), hq⟩
              · rintro ⟨hqv1, hq⟩
                refine ⟨hq, ?_⟩
                by_contra hqM
                rcases hMexit y₁ hy₁M q hqM hq with ⟨_, h1⟩ | ⟨h2, _⟩
                · exact hqv1 h1
                · exact hy12 h2
            have hy1_inM : 2 ≤ (G.neighborFinset y₁ ∩ M).card := by
              rw [hy1_eq, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr hy1v1),
                SimpleGraph.card_neighborFinset_eq_degree]
              omega
            obtain ⟨m₁, hm₁⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset y₁ ∩ M).card)
            obtain ⟨m₂, hm₂, hm21⟩ := Finset.exists_mem_ne (by omega : 1 < (G.neighborFinset y₁ ∩ M).card) m₁
            obtain ⟨hm1N, hm1M⟩ := Finset.mem_inter.mp hm₁
            obtain ⟨hm2N, hm2M⟩ := Finset.mem_inter.mp hm₂
            have hy1m1 : G.Adj y₁ m₁ := (SimpleGraph.mem_neighborFinset _ _ _).mp hm1N
            have hy1m2 : G.Adj y₁ m₂ := (SimpleGraph.mem_neighborFinset _ _ _).mp hm2N
            have hm1P : m₁ ∉ ({y₁, v₁, z, w₂} : Finset V) := by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨(G.ne_of_adj hy1m1).symm, fun h => hv₁M (h ▸ hm1M),
                fun h => hzM (h ▸ hm1M), fun h => hw2M (h ▸ hm1M)⟩
            have hm2P : m₂ ∉ ({y₁, v₁, z, w₂} : Finset V) := by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨(G.ne_of_adj hy1m2).symm, fun h => hv₁M (h ▸ hm2M),
                fun h => hzM (h ▸ hm2M), fun h => hw2M (h ▸ hm2M)⟩
            have hv2P : v₂ ∉ ({y₁, v₁, z, w₂} : Finset V) := by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h => hv₂M (h ▸ hy₁M), hv12.symm, hzv2.symm, G.ne_of_adj hv2w2⟩
            exact noLem5P2_false_of_three hno5 hv1z hdv1 hdz hy1v1.symm
              (fun h => hzM (h ▸ hy₁M)) hw2z.symm hw2v1
              hm21.symm (fun h : m₁ = v₂ => hv₂M (h ▸ hm1M)) (fun h : m₂ = v₂ => hv₂M (h ▸ hm2M))
              hm1P hm2P hv2P (Or.inl hy1m1) (Or.inl hy1m2) (Or.inr hv2w2.symm)
          by_cases hx1 : x = v₁'
          · subst hx1
            rw [hG'_v1] at hx
            have hv1_nbrG : ∀ u : V, G.Adj v₁ u ↔ u = y₁ ∨ u = z :=
              adj_iff_of_deg_two hx (fun h => hzM (h ▸ hy₁M)) hy1v1.symm hv1z
            have hz' : {u : V // u ∉ M} := ⟨z, hzM⟩
            have hv1_nbr' : ∀ u : {u : V // u ∉ M}, G'.Adj v₁' u ↔ u = v₂' ∨ u = ⟨z, hzM⟩ := by
              intro u
              rw [addEdge_adj]
              constructor
              · rintro (hG | ⟨_, ⟨_, rfl⟩ | ⟨h21, _⟩⟩)
                · rcases (hv1_nbrG u.1).mp hG with h1 | h2
                  · exact (u.2 (h1 ▸ hy₁M)).elim
                  · exact Or.inr (Subtype.ext h2)
                · exact Or.inl rfl
                · exact (hv12' h21).elim
              · rintro (rfl | rfl)
                · exact Or.inr ⟨hv12', Or.inl ⟨rfl, rfl⟩⟩
                · exact Or.inl hv1z
            have hz_ne_v1' : (⟨z, hzM⟩ : {u : V // u ∉ M}) ≠ v₁' :=
              fun h => (G.ne_of_adj hv1z).symm (congrArg Subtype.val h)
            have hz_ne_v2' : (⟨z, hzM⟩ : {u : V // u ∉ M}) ≠ v₂' :=
              fun h => hzv2 (congrArg Subtype.val h)
            rcases (hv1_nbr' a).mp hxa with rfl | rfl
            · rcases (hv1_nbr' b).mp hxb with rfl | rfl
              · rfl
              · rw [hG'_other ⟨z, hzM⟩ hz_ne_v1' hz_ne_v2'] at hb
                exact (hno_v1z ⟨hx, hb⟩).elim
            · rw [hG'_other ⟨z, hzM⟩ hz_ne_v1' hz_ne_v2'] at ha
              exact (hno_v1z ⟨hx, ha⟩).elim
          · have ha2 : a ≠ v₂' := by
              intro h; subst h
              rcases (hG'_v2_nbr x).mp hxa.symm with rfl | rfl
              · exact hx1 rfl
              · exact hxw2 rfl
            have hb2 : b ≠ v₂' := by
              intro h; subst h
              rcases (hG'_v2_nbr x).mp hxb.symm with rfl | rfl
              · exact hx1 rfl
              · exact hxw2 rfl
            have hxaG : G.Adj x.1 a.1 := by
              rw [addEdge_adj] at hxa
              rcases hxa with hG | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩
              · exact hG
              · exact (hx1 h).elim
              · exact (hx2 h).elim
            have hxbG : G.Adj x.1 b.1 := by
              rw [addEdge_adj] at hxb
              rcases hxb with hG | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩
              · exact hG
              · exact (hx1 h).elim
              · exact (hx2 h).elim
            have hxG : G.degree x.1 = 2 := by rw [← hG'_other x hx1 hx2]; exact hx
            have haG : G.degree a.1 = 2 := by
              by_cases ha1 : a = v₁'
              · subst ha1; rwa [hG'_v1] at ha
              · rwa [hG'_other a ha1 ha2] at ha
            have hbG : G.degree b.1 = 2 := by
              by_cases hb1 : b = v₁'
              · subst hb1; rwa [hG'_v1] at hb
              · rwa [hG'_other b hb1 hb2] at hb
            exact Subtype.ext (hLW.2 x.1 hxG a.1 b.1 hxaG hxbG haG hbG)
    apply hasLWReduction_of_lift G' hMne hLW'
    intro T hT
    by_cases hv2T : v₂' ∈ T
    · refine ⟨(T.erase v₂').map ⟨Subtype.val, Subtype.val_injective⟩ ∪ insert z D₂, ?_, ?_⟩
      · intro x
        by_cases hxM : x ∈ insert v₂ M
        · obtain ⟨d, hd, hdx⟩ := hdom2 x hxM
          exact ⟨d, Finset.mem_union_right _ (Finset.mem_insert_of_mem hd), hdx⟩
        · by_cases hxv1 : x = v₁
          · subst hxv1; exact ⟨z, Finset.mem_union_right _ (Finset.mem_insert_self _ _), hv1z.symm⟩
          · by_cases hxw2 : x = w₂
            · subst hxw2; exact ⟨z, Finset.mem_union_right _ (Finset.mem_insert_self _ _), hw2z.symm⟩
            · have hxM' : x ∉ M := fun h => hxM (Finset.mem_insert_of_mem h)
              have hxv2 : x ≠ v₂ := fun h => hxM (h ▸ Finset.mem_insert_self _ _)
              obtain ⟨t, htT, hadj⟩ := hT ⟨x, hxM'⟩
              have htv2 : t ≠ v₂' := by
                intro h; subst h
                rcases (hG'_v2_nbr ⟨x, hxM'⟩).mp hadj with h1 | h2
                · exact hxv1 (congrArg Subtype.val h1)
                · exact hxw2 (congrArg Subtype.val h2)
              rw [addEdge_adj] at hadj
              rcases hadj with hG | ⟨_, ⟨_, h2⟩ | ⟨h2, _⟩⟩
              · exact ⟨t.1, Finset.mem_union_left _ (Finset.mem_map.mpr
                  ⟨t, Finset.mem_erase.mpr ⟨htv2, htT⟩, rfl⟩), hG⟩
              · exact (hxv2 (congrArg Subtype.val h2)).elim
              · exact (htv2 h2).elim
      · have h1 : ((T.erase v₂').map ⟨Subtype.val, Subtype.val_injective⟩ ∪ insert z D₂).card ≤
            (T.erase v₂').card + (insert z D₂).card := by
          calc ((T.erase v₂').map ⟨Subtype.val, Subtype.val_injective⟩ ∪ insert z D₂).card
              ≤ ((T.erase v₂').map ⟨Subtype.val, Subtype.val_injective⟩).card + (insert z D₂).card :=
                Finset.card_union_le _ _
            _ = (T.erase v₂').card + (insert z D₂).card := by rw [Finset.card_map]
        have h2 : (T.erase v₂').card = T.card - 1 := Finset.card_erase_of_mem hv2T
        have h3 : (insert z D₂).card ≤ D₂.card + 1 := Finset.card_insert_le _ _
        have hpos : 0 < T.card := Finset.card_pos.mpr ⟨v₂', hv2T⟩
        omega
    · refine ⟨T.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ D₂, ?_, ?_⟩
      · intro x
        by_cases hxM : x ∈ insert v₂ M
        · obtain ⟨d, hd, hdx⟩ := hdom2 x hxM
          exact ⟨d, Finset.mem_union_right _ hd, hdx⟩
        · have hxM' : x ∉ M := fun h => hxM (Finset.mem_insert_of_mem h)
          have hxv2 : x ≠ v₂ := fun h => hxM (h ▸ Finset.mem_insert_self _ _)
          obtain ⟨t, htT, hadj⟩ := hT ⟨x, hxM'⟩
          rw [addEdge_adj] at hadj
          rcases hadj with hG | ⟨_, ⟨_, h2⟩ | ⟨h2, _⟩⟩
          · exact ⟨t.1, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨t, htT, rfl⟩), hG⟩
          · exact (hxv2 (congrArg Subtype.val h2)).elim
          · exact (hv2T (h2 ▸ htT)).elim
      · have h1 : (T.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ D₂).card ≤ T.card + D₂.card := by
          calc (T.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ D₂).card
              ≤ (T.map ⟨Subtype.val, Subtype.val_injective⟩).card + D₂.card := Finset.card_union_le _ _
            _ = T.card + D₂.card := by rw [Finset.card_map]
        omega
  -- Subcase 4: ¬ G.Adj v₁ w₂ and disjoint outside M ∪ {v₂, w₂}
  -- Q = M ∪ {v₂, w₂} (card = 8), G' = delAddBipartite G Q {v₁} N₂
  push Not at hcommon
  let Q := insert w₂ (insert v₂ M)
  have hQcard : Q.card = 8 := by
    simp only [Q]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hv₂M, hMcard]
    simp [(G.ne_of_adj hv2w2).symm, hw2M]
  let N₂ : Finset V := (G.neighborFinset w₂) \ Q
  have hN₂_eq : N₂ = (G.neighborFinset w₂).erase v₂ := by
    ext x
    simp only [N₂, Finset.mem_sdiff, Finset.mem_erase, SimpleGraph.mem_neighborFinset,
      Q, Finset.mem_insert, not_or]
    constructor
    · rintro ⟨hw2x, _, hxv2, _⟩; exact ⟨hxv2, hw2x⟩
    · rintro ⟨hxv2, hw2x⟩
      refine ⟨hw2x, (G.ne_of_adj hw2x).symm, hxv2, ?_⟩
      intro hxM
      rcases hMexit x hxM w₂ hw2M hw2x.symm with ⟨_, h1⟩ | ⟨_, h2⟩
      · exact hw2v1 h1
      · exact (G.ne_of_adj hv2w2).symm h2
  have hN₂card : 2 ≤ N₂.card := by
    rw [hN₂_eq, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr hv2w2.symm),
      SimpleGraph.card_neighborFinset_eq_degree]
    omega
  have hv₁Q : v₁ ∉ Q := by simp [Q, Ne.symm hw2v1, hv12, hv₁M]
  have hv₁_notN₂ : v₁ ∉ N₂ := by
    simp only [N₂, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset]
    exact fun h => hadj_v1w2 h.1.symm
  have hN₂_no_v1 : ∀ x ∈ N₂, ¬ G.Adj v₁ x := by
    intro x hx hv1x
    obtain ⟨hw2x, hxQ⟩ := Finset.mem_sdiff.mp hx
    have hw2x' : G.Adj w₂ x := (SimpleGraph.mem_neighborFinset _ _ _).mp hw2x
    simp only [Q, Finset.mem_insert, not_or] at hxQ
    exact hcommon x hxQ.2.2 hxQ.2.1 hxQ.1 hv1x hw2x'
  let G' := delAddBipartite G Q {v₁} N₂
  let v₁'' : {x : V // x ∉ Q} := ⟨v₁, hv₁Q⟩
  have hQ_nbr : ∀ z : {x : V // x ∉ Q}, ∀ q ∈ Q, G.Adj z.1 q →
      (z.1 = v₁ ∧ q = y₁) ∨ (z.1 ∈ N₂ ∧ q = w₂) := by
    intro z q hq hadj
    have hzM : z.1 ∉ M := fun h => z.2 (by simp [Q, h])
    have hzv2 : z.1 ≠ v₂ := fun h => z.2 (by simp [Q, h])
    have hzw2 : z.1 ≠ w₂ := fun h => z.2 (by simp [Q, h])
    simp only [Q, Finset.mem_insert] at hq
    rcases hq with rfl | rfl | hqM
    · exact Or.inr ⟨Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj.symm, z.2⟩, rfl⟩
    · rcases (hv2_nbrG z.1).mp hadj.symm with h1 | h2
      · exact (hzM (h1 ▸ hy₂M)).elim
      · exact (hzw2 h2).elim
    · rcases hMexit q hqM z.1 hzM hadj.symm with ⟨rfl, rfl⟩ | ⟨_, h2⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact (hzv2 h2).elim
  have hG'_v1_ge3 : 3 ≤ G'.degree v₁'' := by
    let f : {x : V // x ∉ Q} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    have hmap : (G'.neighborFinset v₁'').map f = ((G.neighborFinset v₁).erase y₁) ∪ N₂ := by
      ext x
      simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, Finset.mem_union,
        Finset.mem_erase]
      constructor
      · rintro ⟨y, hy, rfl⟩
        rcases hy with hG | ⟨_, ⟨_, hyN2⟩ | ⟨hv1N2, _⟩⟩
        · exact Or.inl ⟨fun h => y.2 (by change y.1 = y₁ at h; simp [Q, h, hy₁M]), hG⟩
        · exact Or.inr hyN2
        · exact (hv₁_notN₂ hv1N2).elim
      · rintro (⟨hxy1, hv1x⟩ | hxN2)
        · have hxQ : x ∉ Q := by
            intro hxQ
            simp only [Q, Finset.mem_insert] at hxQ
            rcases hxQ with rfl | rfl | hxM
            · exact hadj_v1w2 hv1x
            · exact hnadj_v2v1 hv1x.symm
            · rcases hMexit x hxM v₁ hv₁M hv1x.symm with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact hxy1 h1
              · exact hv12 h2
          exact ⟨⟨x, hxQ⟩, Or.inl hv1x, rfl⟩
        · have hxQ : x ∉ Q := (Finset.mem_sdiff.mp hxN2).2
          have hne : v₁ ≠ x := fun h => hv₁_notN₂ (h ▸ hxN2)
          exact ⟨⟨x, hxQ⟩, Or.inr ⟨hne, Or.inl ⟨Finset.mem_singleton_self _, hxN2⟩⟩, rfl⟩
    have hdisj : Disjoint ((G.neighborFinset v₁).erase y₁) N₂ := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hN₂_no_v1 x hx2 ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_erase.mp hx1).2)
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_map f, hmap,
      Finset.card_union_of_disjoint hdisj,
      Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr hy1v1.symm),
      SimpleGraph.card_neighborFinset_eq_degree]
    have := hLW.1 v₁; omega
  have hG'_other_deg : ∀ z : {x : V // x ∉ Q}, z ≠ v₁'' → G'.degree z = G.degree z.1 := by
    intro z hzv1
    have hzv1' : z.1 ≠ v₁ := fun h => hzv1 (Subtype.ext h)
    by_cases hzN2 : z.1 ∈ N₂
    · let f : {x : V // x ∉ Q} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
      have hmap : (G'.neighborFinset z).map f = insert v₁ ((G.neighborFinset z.1).erase w₂) := by
        ext x
        simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
          Finset.mem_erase]
        constructor
        · rintro ⟨y, hy, rfl⟩
          rcases hy with hG | ⟨_, ⟨hz1, _⟩ | ⟨_, hy1⟩⟩
          · exact Or.inr ⟨fun h => y.2 (by change y.1 = w₂ at h; simp [Q, h]), hG⟩
          · exact (hzv1' (Finset.mem_singleton.mp hz1)).elim
          · exact Or.inl (Finset.mem_singleton.mp hy1)
        · rintro (rfl | ⟨hxw2, hzx⟩)
          · exact ⟨v₁'', Or.inr ⟨hzv1', Or.inr ⟨hzN2, Finset.mem_singleton_self _⟩⟩, rfl⟩
          · have hxQ : x ∉ Q := by
              intro hxQ
              rcases hQ_nbr z x hxQ hzx with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact hzv1' h1
              · exact hxw2 h2
            exact ⟨⟨x, hxQ⟩, Or.inl hzx, rfl⟩
      have hw2_mem : w₂ ∈ G.neighborFinset z.1 :=
        (SimpleGraph.mem_neighborFinset _ _ _).mpr ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp hzN2).1).symm
      have hv1_notmem : v₁ ∉ (G.neighborFinset z.1).erase w₂ := fun h =>
        hN₂_no_v1 z.1 hzN2 ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_erase.mp h).2).symm
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_map f, hmap,
        Finset.card_insert_of_notMem hv1_notmem, Finset.card_erase_of_mem hw2_mem,
        SimpleGraph.card_neighborFinset_eq_degree]
      have := hLW.1 z.1; omega
    · have hnf : G'.neighborFinset z = (delGraph G Q).neighborFinset z := by
        ext y
        rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
        simp only [G', delAddBipartite, delGraph]
        constructor
        · rintro (hG | ⟨_, ⟨hz1, _⟩ | ⟨hz2, _⟩⟩)
          · exact hG
          · exact (hzv1' (Finset.mem_singleton.mp hz1)).elim
          · exact (hzN2 hz2).elim
        · exact Or.inl
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf,
        SimpleGraph.card_neighborFinset_eq_degree]
      apply delGraph_degree_eq_of_disjoint
      intro q hq hadj
      rcases hQ_nbr z q hq hadj with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact hzv1' h1
      · exact hzN2 h2
  have hLW' : SatisfiesLW G' := by
    apply satisfiesLW_of_deg2_old_edges hLW G'
    · intro z
      by_cases hz1 : z = v₁''
      · subst hz1; omega
      · rw [hG'_other_deg z hz1]; exact hLW.1 z.1
    · intro z hz
      have hz1 : z ≠ v₁'' := by intro h; subst h; omega
      rw [hG'_other_deg z hz1] at hz; exact hz
    · intro x y hx hy hxy
      have hxv1 : x ≠ v₁'' := by intro h; subst h; omega
      have hyv1 : y ≠ v₁'' := by intro h; subst h; omega
      rcases hxy with hG | ⟨_, ⟨hx1, _⟩ | ⟨_, hy1⟩⟩
      · exact hG
      · exact (hxv1 (Subtype.ext (Finset.mem_singleton.mp hx1))).elim
      · exact (hyv1 (Subtype.ext (Finset.mem_singleton.mp hy1))).elim
  apply hasLWReduction_of_lift G' ⟨w₂, Finset.mem_insert_self _ _⟩ hLW'
  intro T hT
  let T_V := T.map ⟨Subtype.val, Subtype.val_injective⟩
  have hTV_card : T_V.card = T.card := Finset.card_map _
  have hout : ∀ z : V, z ∉ Q →
      (∃ u ∈ T_V, G.Adj u z) ∨ (v₁ ∈ T_V ∧ z ∈ N₂) ∨ ((∃ u ∈ T_V, u ∈ N₂) ∧ z = v₁) := by
    intro z hz
    obtain ⟨t, htT, hadj⟩ := hT ⟨z, hz⟩
    have htV : t.1 ∈ T_V := Finset.mem_map.mpr ⟨t, htT, rfl⟩
    rcases hadj with hG | ⟨_, ⟨ht1, hzN2⟩ | ⟨htN2, hz1⟩⟩
    · exact Or.inl ⟨t.1, htV, hG⟩
    · exact Or.inr (Or.inl ⟨Finset.mem_singleton.mp ht1 ▸ htV, hzN2⟩)
    · exact Or.inr (Or.inr ⟨⟨t.1, htV, htN2⟩, Finset.mem_singleton.mp hz1⟩)
  by_cases hN2T : ∃ u ∈ T_V, u ∈ N₂
  · obtain ⟨u₀, hu₀T, hu₀N2⟩ := hN2T
    have hu0w2 : G.Adj u₀ w₂ := ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp hu₀N2).1).symm
    refine ⟨T_V ∪ insert w₂ D₁, ?_, ?_⟩
    · intro x
      by_cases hxQ : x ∈ Q
      · simp only [Q, Finset.mem_insert] at hxQ
        rcases hxQ with rfl | rfl | hxM
        · exact ⟨u₀, Finset.mem_union_left _ hu₀T, hu0w2⟩
        · exact ⟨w₂, Finset.mem_union_right _ (Finset.mem_insert_self _ _), hv2w2.symm⟩
        · obtain ⟨d, hd, hdx⟩ := hdom1 x (Finset.mem_insert_of_mem hxM)
          exact ⟨d, Finset.mem_union_right _ (Finset.mem_insert_of_mem hd), hdx⟩
      · rcases hout x hxQ with ⟨u, hu, hux⟩ | ⟨_, hxN2⟩ | ⟨_, rfl⟩
        · exact ⟨u, Finset.mem_union_left _ hu, hux⟩
        · exact ⟨w₂, Finset.mem_union_right _ (Finset.mem_insert_self _ _),
            (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp hxN2).1⟩
        · obtain ⟨d, hd, hdx⟩ := hdom1 x (Finset.mem_insert_self _ _)
          exact ⟨d, Finset.mem_union_right _ (Finset.mem_insert_of_mem hd), hdx⟩
    · have h1 : (T_V ∪ insert w₂ D₁).card ≤ T.card + (insert w₂ D₁).card := by
        calc (T_V ∪ insert w₂ D₁).card ≤ T_V.card + (insert w₂ D₁).card := Finset.card_union_le _ _
          _ = T.card + (insert w₂ D₁).card := by rw [hTV_card]
      have h2 := Finset.card_insert_le w₂ D₁
      omega
  · by_cases hv1T : v₁ ∈ T_V
    · refine ⟨T_V ∪ D₃, ?_, ?_⟩
      · intro x
        by_cases hxQ : x ∈ Q
        · simp only [Q, Finset.mem_insert] at hxQ
          rcases hxQ with rfl | rfl | hxM
          · obtain ⟨d, hd, hdx⟩ := hdom3 x (Or.inr (Or.inr (Or.inl rfl)))
            exact ⟨d, Finset.mem_union_right _ hd, hdx⟩
          · obtain ⟨d, hd, hdx⟩ := hdom3 x (Or.inr (Or.inl rfl))
            exact ⟨d, Finset.mem_union_right _ hd, hdx⟩
          · by_cases hxy1 : x = y₁
            · subst hxy1; exact ⟨v₁, Finset.mem_union_left _ hv1T, hy1v1.symm⟩
            · obtain ⟨d, hd, hdx⟩ := hdom3 x (Or.inl (Finset.mem_erase.mpr ⟨hxy1, hxM⟩))
              exact ⟨d, Finset.mem_union_right _ hd, hdx⟩
        · rcases hout x hxQ with ⟨u, hu, hux⟩ | ⟨_, hxN2⟩ | ⟨hN2, _⟩
          · exact ⟨u, Finset.mem_union_left _ hu, hux⟩
          · obtain ⟨d, hd, hdx⟩ := hdom3 x (Or.inr (Or.inr (Or.inr
              ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp hxN2).1))))
            exact ⟨d, Finset.mem_union_right _ hd, hdx⟩
          · exact (hN2T hN2).elim
      · have h1 : (T_V ∪ D₃).card ≤ T.card + D₃.card := by
          calc (T_V ∪ D₃).card ≤ T_V.card + D₃.card := Finset.card_union_le _ _
            _ = T.card + D₃.card := by rw [hTV_card]
        omega
    · refine ⟨T_V ∪ insert v₂ D₂, ?_, ?_⟩
      · intro x
        by_cases hxQ : x ∈ Q
        · simp only [Q, Finset.mem_insert] at hxQ
          rcases hxQ with rfl | rfl | hxM
          · exact ⟨v₂, Finset.mem_union_right _ (Finset.mem_insert_self _ _), hv2w2⟩
          · obtain ⟨d, hd, hdx⟩ := hdom2 x (Finset.mem_insert_self _ _)
            exact ⟨d, Finset.mem_union_right _ (Finset.mem_insert_of_mem hd), hdx⟩
          · obtain ⟨d, hd, hdx⟩ := hdom2 x (Finset.mem_insert_of_mem hxM)
            exact ⟨d, Finset.mem_union_right _ (Finset.mem_insert_of_mem hd), hdx⟩
        · rcases hout x hxQ with ⟨u, hu, hux⟩ | ⟨hv1', _⟩ | ⟨hN2, _⟩
          · exact ⟨u, Finset.mem_union_left _ hu, hux⟩
          · exact (hv1T hv1').elim
          · exact (hN2T hN2).elim
      · have h1 : (T_V ∪ insert v₂ D₂).card ≤ T.card + (insert v₂ D₂).card := by
          calc (T_V ∪ insert v₂ D₂).card ≤ T_V.card + (insert v₂ D₂).card := Finset.card_union_le _ _
            _ = T.card + (insert v₂ D₂).card := by rw [hTV_card]
        have h2 := Finset.card_insert_le v₂ D₂
        omega

/-! ## 7. Lam–Wei Lemma 6 (`lam_wei_lemma6`) -/

/-- Shared tail for Lemma 6 Cases 4 and 5 when `M = {u₁, x₁, x₂, u₂, y₁, y₂}` (`card = 6`) has
exactly two single-exit ports `y₁ → v₁` and `y₂ → v₂` with `G.degree v₂ = 2`. -/
lemma lam_wei_lemma6_two_exits_tail {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hLW : SatisfiesLW G) (hno5 : NoLem5P2 G)
    {M D₁ D₂ : Finset V} {u₁ x₁ x₂ u₂ y₁ y₂ v₁ v₂ : V}
    (hMcard : M.card = 6)
    (hMmem : ∀ z : V, z ∈ M ↔ z = u₁ ∨ z = x₁ ∨ z = x₂ ∨ z = u₂ ∨ z = y₁ ∨ z = y₂)
    (hy12 : y₁ ≠ y₂) (hv₁M : v₁ ∉ M) (hv₂M : v₂ ∉ M)
    (hMexit : ∀ z ∈ M, ∀ w : V, w ∉ M → G.Adj z w → (z = y₁ ∧ w = v₁) ∨ (z = y₂ ∧ w = v₂))
    (hy1v1 : G.Adj y₁ v₁) (hy2v2 : G.Adj y₂ v₂)
    (hu1x1 : G.Adj u₁ x₁) (hx1x2 : G.Adj x₁ x₂) (hx2u2 : G.Adj x₂ u₂)
    (hdv2 : G.degree v₂ = 2)
    (hdom1 : ∀ z ∈ insert v₁ M, ∃ d ∈ D₁, G.Adj d z) (hcard1 : D₁.card ≤ 3)
    (hdom2 : ∀ z ∈ insert v₂ M, ∃ d ∈ D₂, G.Adj d z) (hcard2 : D₂.card ≤ 3) :
    HasLWReduction G := by
  have hy₁M : y₁ ∈ M := (hMmem y₁).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have hy₂M : y₂ ∈ M := (hMmem y₂).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  -- Subcase 1: v₁ = v₂ ⇒ insert v₁ M (card 7) is closed, dominated by D₁ (card ≤ 3)
  by_cases hv12 : v₁ = v₂
  · subst hv12
    have hv1_nbr : ∀ z : V, G.Adj v₁ z ↔ z = y₁ ∨ z = y₂ :=
      adj_iff_of_deg_two hdv2 hy12 hy1v1.symm hy2v2.symm
    refine reduce_of_closed hLW (Q := insert v₁ M) (D₀ := D₁)
      ⟨v₁, Finset.mem_insert_self _ _⟩ ?_ hdom1 ?_
    · intro z hz w hzw
      rcases Finset.mem_insert.mp hz with rfl | hzM
      · rcases (hv1_nbr w).mp hzw with rfl | rfl
        · exact Finset.mem_insert_of_mem hy₁M
        · exact Finset.mem_insert_of_mem hy₂M
      · by_cases hwM : w ∈ M
        · exact Finset.mem_insert_of_mem hwM
        · rcases hMexit z hzM w hwM hzw with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_self _ _
    · rw [Finset.card_insert_of_notMem hv₁M]; omega
  -- Now v₁ ≠ v₂. Let w₂ ≠ y₂ be the other neighbor of v₂.
  obtain ⟨w₂, hv2w2, hw2_ne_y2⟩ := exists_other_neighbor_of_deg_ge_two (a := y₂) (by omega : 2 ≤ G.degree v₂)
  have hw2M : w₂ ∉ M := by
    intro hw2M
    rcases hMexit w₂ hw2M v₂ hv₂M hv2w2.symm with ⟨_, h1⟩ | ⟨h2, _⟩
    · exact hv12 h1.symm
    · exact hw2_ne_y2 h2
  have hv2_nbr : ∀ z : V, G.Adj v₂ z ↔ z = y₂ ∨ z = w₂ :=
    adj_iff_of_deg_two hdv2 hw2_ne_y2.symm hy2v2.symm hv2w2
  -- Subcase 2: w₂ = v₁ ∧ G.degree v₁ = 2 ⇒ insert v₂ (insert v₁ M) (card 8) is closed
  by_cases hloop : w₂ = v₁ ∧ G.degree v₁ = 2
  · obtain ⟨rfl, hdv1⟩ := hloop
    have hv1_nbr : ∀ z : V, G.Adj w₂ z ↔ z = y₁ ∨ z = v₂ :=
      adj_iff_of_deg_two hdv1 (fun h => hv₂M (h ▸ hy₁M)) hy1v1.symm hv2w2.symm
    refine reduce_of_closed hLW (Q := insert v₂ (insert w₂ M)) (D₀ := insert y₁ D₂)
      ⟨v₂, Finset.mem_insert_self _ _⟩ ?_ ?_ ?_
    · intro z hz w hzw
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · rcases (hv2_nbr w).mp hzw with rfl | rfl
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hy₂M)
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · rcases Finset.mem_insert.mp hz' with rfl | hzM
        · rcases (hv1_nbr w).mp hzw with rfl | rfl
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hy₁M)
          · exact Finset.mem_insert_self _ _
        · by_cases hwM : w ∈ M
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hwM)
          · rcases hMexit z hzM w hwM hzw with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            · exact Finset.mem_insert_self _ _
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · obtain ⟨d, hd, hdz⟩ := hdom2 z (Finset.mem_insert_self _ _)
        exact ⟨d, Finset.mem_insert_of_mem hd, hdz⟩
      · rcases Finset.mem_insert.mp hz' with rfl | hzM
        · exact ⟨y₁, Finset.mem_insert_self _ _, hy1v1⟩
        · obtain ⟨d, hd, hdz⟩ := hdom2 z (Finset.mem_insert_of_mem hzM)
          exact ⟨d, Finset.mem_insert_of_mem hd, hdz⟩
    · have hv2_not : v₂ ∉ insert w₂ M := by
        simp only [Finset.mem_insert, not_or]; exact ⟨Ne.symm hv12, hv₂M⟩
      rw [Finset.card_insert_of_notMem hv2_not, Finset.card_insert_of_notMem hv₁M]
      have hcard' : (insert y₁ D₂).card ≤ D₂.card + 1 := Finset.card_insert_le _ _
      omega
  -- Subcase 3: G.degree w₂ = 2 ∧ w₂ ≠ v₁ ⇒ impossible by hno5!
  have hdw2 : 3 ≤ G.degree w₂ := by
    by_contra hlt
    have hdw2_eq : G.degree w₂ = 2 := by have := hLW.1 w₂; omega
    have hw2_ne_v1 : w₂ ≠ v₁ := fun h => hloop ⟨h, h ▸ hdw2_eq⟩
    have hdy2 : 3 ≤ G.degree y₂ := deg_ge_three_of_adj_p2 hLW hv2w2 hdv2 hdw2_eq hy2v2.symm hw2_ne_y2.symm
    obtain ⟨q, hw2q, hq_ne_v2⟩ := exists_other_neighbor_of_deg_ge_two (a := v₂) (by omega : 2 ≤ G.degree w₂)
    have hdq : 3 ≤ G.degree q := deg_ge_three_of_adj_p2 hLW hv2w2.symm hdw2_eq hdv2 hw2q hq_ne_v2
    have hqM : q ∉ M := by
      intro hqM
      rcases hMexit q hqM w₂ hw2M hw2q.symm with ⟨_, h1⟩ | ⟨_, h2⟩
      · exact hw2_ne_v1 h1
      · exact (G.ne_of_adj hv2w2).symm h2
    have hy2_eq : G.neighborFinset y₂ ∩ M = (G.neighborFinset y₂).erase v₂ := by
      ext z
      simp only [Finset.mem_inter, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨hz, hzM⟩; exact ⟨fun h => hv₂M (h ▸ hzM), hz⟩
      · rintro ⟨hzv2, hz⟩
        refine ⟨hz, ?_⟩
        by_contra hzM
        rcases hMexit y₂ hy₂M z hzM hz with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hy12 h1.symm
        · exact hzv2 h2
    have hy2_inM : 2 ≤ (G.neighborFinset y₂ ∩ M).card := by
      rw [hy2_eq, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr hy2v2),
        SimpleGraph.card_neighborFinset_eq_degree]
      omega
    obtain ⟨m₁, hm₁⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset y₂ ∩ M).card)
    obtain ⟨m₂, hm₂, hm21⟩ := Finset.exists_mem_ne (by omega : 1 < (G.neighborFinset y₂ ∩ M).card) m₁
    obtain ⟨hm1N, hm1M⟩ := Finset.mem_inter.mp hm₁
    obtain ⟨hm2N, hm2M⟩ := Finset.mem_inter.mp hm₂
    have hy2m1 : G.Adj y₂ m₁ := (SimpleGraph.mem_neighborFinset _ _ _).mp hm1N
    have hy2m2 : G.Adj y₂ m₂ := (SimpleGraph.mem_neighborFinset _ _ _).mp hm2N
    obtain ⟨t, hqt, ht_ne_w2, ht_ne_y1⟩ := exists_third_neighbor_of_deg_ge_three (a := w₂) (b := y₁) hdq
    have htM : t ∉ M := by
      intro htM
      rcases hMexit t htM q hqM hqt.symm with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact ht_ne_y1 h1
      · exact hq_ne_v2 h2
    have ht_ne_v2 : t ≠ v₂ := by
      intro h; subst h
      rcases (hv2_nbr q).mp hqt.symm with rfl | rfl
      · exact hqM hy₂M
      · exact (G.ne_of_adj hw2q) rfl
    have hm1P : m₁ ∉ ({y₂, v₂, w₂, q} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(G.ne_of_adj hy2m1).symm, fun h => hv₂M (h ▸ hm1M),
        fun h => hw2M (h ▸ hm1M), fun h => hqM (h ▸ hm1M)⟩
    have hm2P : m₂ ∉ ({y₂, v₂, w₂, q} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(G.ne_of_adj hy2m2).symm, fun h => hv₂M (h ▸ hm2M),
        fun h => hw2M (h ▸ hm2M), fun h => hqM (h ▸ hm2M)⟩
    have htP : t ∉ ({y₂, v₂, w₂, q} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => htM (h ▸ hy₂M), ht_ne_v2, ht_ne_w2, (G.ne_of_adj hqt).symm⟩
    exact noLem5P2_false_of_three hno5 hv2w2 hdv2 hdw2_eq hy2v2.symm hw2_ne_y2.symm hw2q hq_ne_v2
      hm21.symm (fun h : m₁ = t => htM (h ▸ hm1M)) (fun h : m₂ = t => htM (h ▸ hm2M))
      hm1P hm2P htP (Or.inl hy2m1) (Or.inl hy2m2) (Or.inr hqt)
  -- Subcase 4: 3 ≤ G.degree w₂ ⇒ apply reduce_of_two_one_exit with D₃ = {x₁, x₂, v₂, w₂}!
  let D₃ : Finset V := {x₁, x₂, v₂, w₂}
  have hcard3 : D₃.card ≤ 4 := by
    calc D₃.card ≤ ({x₂, v₂, w₂} : Finset V).card + 1 := Finset.card_insert_le _ _
      _ ≤ (({v₂, w₂} : Finset V).card + 1) + 1 := by
          have := Finset.card_insert_le x₂ ({v₂, w₂} : Finset V); omega
      _ ≤ 4 := by have := Finset.card_le_two (a := v₂) (b := w₂); omega
  have hdom3 : ∀ z : V, (z ∈ M.erase y₁ ∨ z = v₂ ∨ z = w₂ ∨ G.Adj w₂ z) → ∃ d ∈ D₃, G.Adj d z := by
    intro z hz
    rcases hz with hzM | rfl | rfl | hwz
    · obtain ⟨hzy1, hzM'⟩ := Finset.mem_erase.mp hzM
      rcases (hMmem z).mp hzM' with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨x₁, by simp [D₃], hu1x1.symm⟩
      · exact ⟨x₂, by simp [D₃], hx1x2.symm⟩
      · exact ⟨x₁, by simp [D₃], hx1x2⟩
      · exact ⟨x₂, by simp [D₃], hx2u2⟩
      · exact (hzy1 rfl).elim
      · exact ⟨v₂, by simp [D₃], hy2v2.symm⟩
    · exact ⟨w₂, by simp [D₃], hv2w2.symm⟩
    · exact ⟨v₂, by simp [D₃], hv2w2⟩
    · exact ⟨w₂, by simp [D₃], hwz⟩
  exact reduce_of_two_one_exit hLW hno5 hMcard hy₁M hy₂M hy12 hv₁M hv₂M hv12 hMexit
    hy1v1 hy2v2 hdv2 hv2w2 hw2_ne_y2 hdw2 hdom1 hcard1 hdom2 hcard2 hdom3 hcard3

/-- Shared impossibility lemma for Lemma 6 Cases 4c and 5c (`¬ G.Adj y₁ y₂`):
when `Z₂ = {v₂}` has size 1 and `Z₁` has size ≥ 2, `v₂` cannot be part of a `P₂` `v₂ - w`
with `w ∉ M`. -/
lemma not_p2_at_single_exit_of_no_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hLW : SatisfiesLW G) (hno5 : NoLem5P2 G)
    {P M : Finset V} {u₁ x₁ x₂ u₂ y₁ y₂ v₂ w : V}
    (hu12 : u₁ ≠ u₂) (hy12 : y₁ ≠ y₂)
    (hPmem : ∀ z : V, z ∈ P ↔ z = u₁ ∨ z = x₁ ∨ z = x₂ ∨ z = u₂)
    (hMmem : ∀ z : V, z ∈ M ↔ z ∈ P ∨ z = y₁ ∨ z = y₂)
    (hy₁P : y₁ ∉ P) (hy₂P : y₂ ∉ P) (hnadj_y12 : ¬ G.Adj y₁ y₂)
    (hx1_noM : ∀ z : V, G.Adj x₁ z → z ∈ P) (hx2_noM : ∀ z : V, G.Adj x₂ z → z ∈ P)
    (hPexit : ∀ z ∈ P, ∀ t : V, t ∉ P → G.Adj z t → t = y₁ ∨ t = y₂)
    (hv₂M : v₂ ∉ M) (hy2v2 : G.Adj y₂ v₂)
    (hZ2_only : ∀ z : V, z ∉ M → G.Adj y₂ z → z = v₂)
    (hZ1_ge2 : 2 ≤ ((G.neighborFinset y₁) \ M).card)
    (hwM : w ∉ M) (hv2w : G.Adj v₂ w) (hdv2 : G.degree v₂ = 2) (hdw : G.degree w = 2) :
    False := by
  have hdy2 : 3 ≤ G.degree y₂ :=
    deg_ge_three_of_adj_p2 hLW hv2w hdv2 hdw hy2v2.symm (fun h => hwM (h ▸ (hMmem y₂).mpr (Or.inr (Or.inr rfl))))
  -- Since ¬ G.Adj y₁ y₂ and y₂'s only neighbor outside M is v₂, N_G(y₂) ⊆ {u₁, u₂, v₂}.
  have hy2_sub : G.neighborFinset y₂ ⊆ {u₁, u₂, v₂} := by
    intro z hz
    have hy2z : G.Adj y₂ z := (SimpleGraph.mem_neighborFinset _ _ _).mp hz
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hzM : z ∈ M
    · rcases (hMmem z).mp hzM with hzP | rfl | rfl
      · rcases (hPmem z).mp hzP with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact (hy₂P (hx1_noM y₂ hy2z.symm)).elim
        · exact (hy₂P (hx2_noM y₂ hy2z.symm)).elim
        · exact Or.inr (Or.inl rfl)
      · exact (hnadj_y12 hy2z.symm).elim
      · exact (G.loopless.irrefl z hy2z).elim
    · exact Or.inr (Or.inr (hZ2_only z hzM hy2z))
  have hy2_eq : G.neighborFinset y₂ = {u₁, u₂, v₂} := by
    apply Finset.eq_of_subset_of_card_le hy2_sub
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    have hle : ({u₁, u₂, v₂} : Finset V).card ≤ 3 := by
      calc ({u₁, u₂, v₂} : Finset V).card ≤ ({u₂, v₂} : Finset V).card + 1 := Finset.card_insert_le _ _
        _ ≤ 3 := by have := Finset.card_le_two (a := u₂) (b := v₂); omega
    omega
  have hy2u1 : G.Adj y₂ u₁ := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hy2_eq]; simp)
  have hy2u2 : G.Adj y₂ u₂ := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hy2_eq]; simp)
  have hu₁P : u₁ ∈ P := (hPmem u₁).mpr (Or.inl rfl)
  have hu₂P : u₂ ∈ P := (hPmem u₂).mpr (Or.inr (Or.inr (Or.inr rfl)))
  have hu₁M : u₁ ∈ M := (hMmem u₁).mpr (Or.inl hu₁P)
  have hu₂M : u₂ ∈ M := (hMmem u₂).mpr (Or.inl hu₂P)
  have hy₁M : y₁ ∈ M := (hMmem y₁).mpr (Or.inr (Or.inl rfl))
  have hy₂M : y₂ ∈ M := (hMmem y₂).mpr (Or.inr (Or.inr rfl))
  have hv2_nbr : ∀ z : V, G.Adj v₂ z ↔ z = y₂ ∨ z = w :=
    adj_iff_of_deg_two hdv2 (fun h => hwM (h ▸ hy₂M)) hy2v2.symm hv2w
  obtain ⟨q, hwq, hq_ne_v2⟩ := exists_other_neighbor_of_deg_ge_two (a := v₂) (by omega : 2 ≤ G.degree w)
  have hdq : 3 ≤ G.degree q := deg_ge_three_of_adj_p2 hLW hv2w.symm hdw hdv2 hwq hq_ne_v2
  have hqP : q ∉ P := by
    intro hqP
    rcases hPexit q hqP w (fun h => hwM ((hMmem w).mpr (Or.inl h))) hwq.symm with h1 | h2
    · exact hwM (h1 ▸ hy₁M)
    · exact hwM (h2 ▸ hy₂M)
  have hq_ne_y2 : q ≠ y₂ := by
    intro h; subst h
    exact (G.ne_of_adj hv2w).symm (hZ2_only w hwM hwq.symm)
  have hu1_notQ : u₁ ∉ ({y₂, v₂, w, q} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hy₂P (h ▸ hu₁P), fun h => hv₂M (h ▸ hu₁M),
      fun h => hwM (h ▸ hu₁M), fun h => hqP (h ▸ hu₁P)⟩
  have hu2_notQ : u₂ ∉ ({y₂, v₂, w, q} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hy₂P (h ▸ hu₂P), fun h => hv₂M (h ▸ hu₂M),
      fun h => hwM (h ▸ hu₂M), fun h => hqP (h ▸ hu₂P)⟩
  by_cases hqy1 : q = y₁
  · subst hqy1
    obtain ⟨t, htZ1, ht_ne_w⟩ := Finset.exists_mem_ne (by omega : 1 < ((G.neighborFinset q) \ M).card) w
    obtain ⟨hqt, htM⟩ := Finset.mem_sdiff.mp htZ1
    have hqt' : G.Adj q t := (SimpleGraph.mem_neighborFinset _ _ _).mp hqt
    have ht_ne_v2 : t ≠ v₂ := by
      intro h; subst h
      rcases (hv2_nbr q).mp hqt'.symm with rfl | rfl
      · exact hy12 rfl
      · exact hwM hy₁M
    have ht_notQ : t ∉ ({y₂, v₂, w, q} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => htM (h ▸ hy₂M), ht_ne_v2, ht_ne_w, (G.ne_of_adj hqt').symm⟩
    exact noLem5P2_false_of_three hno5 hv2w hdv2 hdw hy2v2.symm
      (fun h => hwM (h ▸ hy₂M)) hwq hq_ne_v2
      hu12 (fun h : u₁ = t => htM (h ▸ hu₁M)) (fun h : u₂ = t => htM (h ▸ hu₂M))
      hu1_notQ hu2_notQ ht_notQ (Or.inl hy2u1) (Or.inl hy2u2) (Or.inr hqt')
  · have hqM : q ∉ M := by
      intro hqM
      rcases (hMmem q).mp hqM with h1 | h2 | h3
      · exact hqP h1
      · exact hqy1 h2
      · exact hq_ne_y2 h3
    obtain ⟨t, hqt, ht_ne_w⟩ := exists_other_neighbor_of_deg_ge_two (a := w) (by omega : 2 ≤ G.degree q)
    have htP : t ∉ P := by
      intro htP
      rcases hPexit t htP q hqP hqt.symm with h1 | h2
      · exact hqM (h1 ▸ hy₁M)
      · exact hqM (h2 ▸ hy₂M)
    have ht_ne_v2 : t ≠ v₂ := by
      intro h; subst h
      rcases (hv2_nbr q).mp hqt.symm with rfl | rfl
      · exact hqM hy₂M
      · exact (G.ne_of_adj hwq) rfl
    have ht_ne_y2 : t ≠ y₂ := by
      intro h; subst h
      exact hq_ne_v2 (hZ2_only q hqM hqt.symm)
    have ht_notQ : t ∉ ({y₂, v₂, w, q} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨ht_ne_y2, ht_ne_v2, ht_ne_w, (G.ne_of_adj hqt).symm⟩
    exact noLem5P2_false_of_three hno5 hv2w hdv2 hdw hy2v2.symm
      (fun h => hwM (h ▸ hy₂M)) hwq hq_ne_v2
      hu12 (fun h : u₁ = t => htP (h ▸ hu₁P)) (fun h : u₂ = t => htP (h ▸ hu₂P))
      hu1_notQ hu2_notQ ht_notQ (Or.inl hy2u1) (Or.inl hy2u2) (Or.inr hqt)

/-- Shared Lemma 6 reduction when `u₁ ≠ u₂`, `S = {y₁, y₂}`, `¬ G.Adj y₁ y₂`, and
`1 ≤ Z₂.card ≤ Z₁.card`. Works for both Case 4c (`G.Adj u₁ u₂`) and Case 5c (`¬ G.Adj u₁ u₂`). -/
lemma lam_wei_lemma6_no_adj_y1y2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hLW : SatisfiesLW G) (hno5 : NoLem5P2 G)
    {P M : Finset V} {u₁ x₁ x₂ u₂ y₁ y₂ : V}
    (hu12 : u₁ ≠ u₂) (hy12 : y₁ ≠ y₂)
    (hPmem : ∀ z : V, z ∈ P ↔ z = u₁ ∨ z = x₁ ∨ z = x₂ ∨ z = u₂)
    (hMcard : M.card = 6)
    (hMmem : ∀ z : V, z ∈ M ↔ z ∈ P ∨ z = y₁ ∨ z = y₂)
    (hy₁P : y₁ ∉ P) (hy₂P : y₂ ∉ P) (hnadj_y12 : ¬ G.Adj y₁ y₂)
    (hu1x1 : G.Adj u₁ x₁) (hx1x2 : G.Adj x₁ x₂) (hx2u2 : G.Adj x₂ u₂)
    (hx1_noM : ∀ z : V, G.Adj x₁ z → z ∈ P) (hx2_noM : ∀ z : V, G.Adj x₂ z → z ∈ P)
    (hPexit : ∀ z ∈ P, ∀ t : V, t ∉ P → G.Adj z t → t = y₁ ∨ t = y₂)
    (hZ2_pos : 1 ≤ ((G.neighborFinset y₂) \ M).card)
    (hZle : ((G.neighborFinset y₂) \ M).card ≤ ((G.neighborFinset y₁) \ M).card)
    (hifLW : SatisfiesLW (addEdge (delGraph G P) ⟨y₁, hy₁P⟩ ⟨y₂, hy₂P⟩) → HasLWReduction G)
    (hdomM1 : ∀ z ∈ M, ∃ d ∈ ({u₁, u₂, y₁} : Finset V), G.Adj d z)
    (hdomM2 : ∀ z ∈ M, ∃ d ∈ ({u₁, u₂, y₂} : Finset V), G.Adj d z) :
    HasLWReduction G := by
  let Z₁ : Finset V := (G.neighborFinset y₁) \ M
  let Z₂ : Finset V := (G.neighborFinset y₂) \ M
  let y₁' : {v : V // v ∉ P} := ⟨y₁, hy₁P⟩
  let y₂' : {v : V // v ∉ P} := ⟨y₂, hy₂P⟩
  let G' := addEdge (delGraph G P) y₁' y₂'
  by_cases hLW' : SatisfiesLW G'
  · exact hifLW hLW'
  have hy12' : y₁' ≠ y₂' := fun h => hy12 (congrArg Subtype.val h)
  have hMmem6 : ∀ z : V, z ∈ M ↔ z = u₁ ∨ z = x₁ ∨ z = x₂ ∨ z = u₂ ∨ z = y₁ ∨ z = y₂ := by
    intro z; rw [hMmem, hPmem, or_assoc, or_assoc, or_assoc]
  have hdel_other : ∀ z : {v : V // v ∉ P}, z ≠ y₁' → z ≠ y₂' →
      (delGraph G P).degree z = G.degree z.1 := by
    intro z hz1 hz2
    apply delGraph_degree_eq_of_disjoint
    intro q hq hadj
    rcases hPexit q hq z.1 z.2 hadj.symm with h1 | h2
    · exact hz1 (Subtype.ext h1)
    · exact hz2 (Subtype.ext h2)
  have hdel_y1 : (delGraph G P).degree y₁' = Z₁.card := by
    have hmap : ((delGraph G P).neighborFinset y₁').map ⟨Subtype.val, Subtype.val_injective⟩ = Z₁ := by
      ext z
      simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, Function.Embedding.coeFn_mk,
        Z₁, Finset.mem_sdiff]
      constructor
      · rintro ⟨w, hadj, rfl⟩
        have hadjG : G.Adj y₁ w.1 := hadj
        refine ⟨hadjG, ?_⟩
        intro hwM
        rcases (hMmem w.1).mp hwM with hP | h1 | h2
        · exact w.2 hP
        · exact G.loopless.irrefl y₁ (h1 ▸ hadjG)
        · exact hnadj_y12 (h2 ▸ hadjG)
      · rintro ⟨hadj, hzM⟩
        have hzP : z ∉ P := fun h => hzM ((hMmem z).mpr (Or.inl h))
        exact ⟨⟨z, hzP⟩, hadj, rfl⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, hmap]
  have hdel_y2 : (delGraph G P).degree y₂' = Z₂.card := by
    have hmap : ((delGraph G P).neighborFinset y₂').map ⟨Subtype.val, Subtype.val_injective⟩ = Z₂ := by
      ext z
      simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, Function.Embedding.coeFn_mk,
        Z₂, Finset.mem_sdiff]
      constructor
      · rintro ⟨w, hadj, rfl⟩
        have hadjG : G.Adj y₂ w.1 := hadj
        refine ⟨hadjG, ?_⟩
        intro hwM
        rcases (hMmem w.1).mp hwM with hP | h1 | h2
        · exact w.2 hP
        · exact hnadj_y12 (h1 ▸ hadjG).symm
        · exact G.loopless.irrefl y₂ (h2 ▸ hadjG)
      · rintro ⟨hadj, hzM⟩
        have hzP : z ∉ P := fun h => hzM ((hMmem z).mpr (Or.inl h))
        exact ⟨⟨z, hzP⟩, hadj, rfl⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, hmap]
  have hG'_y1 : G'.degree y₁' = Z₁.card + 1 := by
    rw [addEdge_degree_left (delGraph G P) hy12' hnadj_y12, hdel_y1]
  have hG'_y2 : G'.degree y₂' = Z₂.card + 1 := by
    rw [addEdge_degree_right (delGraph G P) hy12' hnadj_y12, hdel_y2]
  have hG'_other : ∀ z : {v : V // v ∉ P}, z ≠ y₁' → z ≠ y₂' → G'.degree z = G.degree z.1 := by
    intro z hz1 hz2
    rw [addEdge_degree_other (delGraph G P) hz1 hz2, hdel_other z hz1 hz2]
  change 1 ≤ Z₂.card at hZ2_pos
  change Z₂.card ≤ Z₁.card at hZle
  have hmin' : ∀ z : {v : V // v ∉ P}, 2 ≤ G'.degree z := by
    intro z
    by_cases hz1 : z = y₁'
    · subst hz1; omega
    · by_cases hz2 : z = y₂'
      · subst hz2; omega
      · rw [hG'_other z hz1 hz2]; exact hLW.1 z.1
  -- Helper: finish whenever Z₁.card = 1 ∧ Z₂.card = 1 ∧ (G.degree v₁ = 2 ∨ G.degree v₂ = 2)
  have finish_two_exits : ∀ (hZ1_1 : Z₁.card = 1) (hZ2_1 : Z₂.card = 1)
      (v₁ v₂ : V) (hv1 : v₁ ∈ Z₁) (hv2 : v₂ ∈ Z₂),
      (G.degree v₁ = 2 ∨ G.degree v₂ = 2) → HasLWReduction G := by
    intro hZ1_1 hZ2_1 v₁ v₂ hv1 hv2 hdeg
    obtain ⟨hy1v1', hv₁M⟩ := Finset.mem_sdiff.mp hv1
    obtain ⟨hy2v2', hv₂M⟩ := Finset.mem_sdiff.mp hv2
    have hy1v1 : G.Adj y₁ v₁ := (SimpleGraph.mem_neighborFinset _ _ _).mp hy1v1'
    have hy2v2 : G.Adj y₂ v₂ := (SimpleGraph.mem_neighborFinset _ _ _).mp hy2v2'
    have hZ1_eq : Z₁ = {v₁} := by
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hZ1_1
      have : v₁ = a := Finset.mem_singleton.mp (ha ▸ hv1)
      subst this; exact ha
    have hZ2_eq : Z₂ = {v₂} := by
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hZ2_1
      have : v₂ = a := Finset.mem_singleton.mp (ha ▸ hv2)
      subst this; exact ha
    have hMexit : ∀ z ∈ M, ∀ w : V, w ∉ M → G.Adj z w → (z = y₁ ∧ w = v₁) ∨ (z = y₂ ∧ w = v₂) := by
      intro z hzM w hwM hzw
      rcases (hMmem z).mp hzM with hzP | rfl | rfl
      · rcases hPexit z hzP w (fun h => hwM ((hMmem w).mpr (Or.inl h))) hzw with rfl | rfl
        · exact (hwM ((hMmem w).mpr (Or.inr (Or.inl rfl)))).elim
        · exact (hwM ((hMmem w).mpr (Or.inr (Or.inr rfl)))).elim
      · have hwZ1 : w ∈ Z₁ := Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hzw, hwM⟩
        rw [hZ1_eq] at hwZ1
        exact Or.inl ⟨rfl, Finset.mem_singleton.mp hwZ1⟩
      · have hwZ2 : w ∈ Z₂ := Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hzw, hwM⟩
        rw [hZ2_eq] at hwZ2
        exact Or.inr ⟨rfl, Finset.mem_singleton.mp hwZ2⟩
    have hdom1 : ∀ z ∈ insert v₁ M, ∃ d ∈ ({u₁, u₂, y₁} : Finset V), G.Adj d z := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hzM
      · exact ⟨y₁, by simp, hy1v1⟩
      · exact hdomM1 z hzM
    have hdom2 : ∀ z ∈ insert v₂ M, ∃ d ∈ ({u₁, u₂, y₂} : Finset V), G.Adj d z := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hzM
      · exact ⟨y₂, by simp, hy2v2⟩
      · exact hdomM2 z hzM
    have hcard1 : ({u₁, u₂, y₁} : Finset V).card ≤ 3 := by
      calc ({u₁, u₂, y₁} : Finset V).card ≤ ({u₂, y₁} : Finset V).card + 1 := Finset.card_insert_le _ _
        _ ≤ 3 := by have := Finset.card_le_two (a := u₂) (b := y₁); omega
    have hcard2 : ({u₁, u₂, y₂} : Finset V).card ≤ 3 := by
      calc ({u₁, u₂, y₂} : Finset V).card ≤ ({u₂, y₂} : Finset V).card + 1 := Finset.card_insert_le _ _
        _ ≤ 3 := by have := Finset.card_le_two (a := u₂) (b := y₂); omega
    rcases hdeg with hdv1 | hdv2
    · exact lam_wei_lemma6_two_exits_tail hLW hno5 hMcard
        (fun z => by rw [hMmem6]; constructor <;> rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp) hy12.symm hv₂M hv₁M
        (fun z hz w hw hzw => (hMexit z hz w hw hzw).symm)
        hy2v2 hy1v1 hu1x1 hx1x2 hx2u2 hdv1 hdom2 hcard2 hdom1 hcard1
    · exact lam_wei_lemma6_two_exits_tail hLW hno5 hMcard hMmem6 hy12 hv₁M hv₂M hMexit
        hy1v1 hy2v2 hu1x1 hx1x2 hx2u2 hdv2 hdom1 hcard1 hdom2 hcard2
  -- Extract a P₃ in G'
  have hfail : ¬ (∀ b : {v : V // v ∉ P}, G'.degree b = 2 →
      ∀ a c : {v : V // v ∉ P}, G'.Adj b a → G'.Adj b c → G'.degree a = 2 → G'.degree c = 2 → a = c) :=
    fun h => hLW' ⟨hmin', h⟩
  push Not at hfail
  obtain ⟨b, hdb, a, c, hba, hbc, hda, hdc, hac⟩ := hfail
  -- Helper: if b = yᵢ', get both Z₁.card = 1, Z₂.card = 1, and degree-2 exit
  by_cases hb1 : b = y₁'
  · subst hb1
    have hZ1_1 : Z₁.card = 1 := by omega
    have hZ2_1 : Z₂.card = 1 := by omega
    obtain ⟨v₁, hv1Z1⟩ := Finset.card_pos.mp (by omega : 0 < Z₁.card)
    obtain ⟨v₂, hv2Z2⟩ := Finset.card_pos.mp (by omega : 0 < Z₂.card)
    obtain ⟨hy1v1', hv₁M⟩ := Finset.mem_sdiff.mp hv1Z1
    have hv₁P : v₁ ∉ P := fun h => hv₁M ((hMmem v₁).mpr (Or.inl h))
    have hy1v1 : G.Adj y₁ v₁ := (SimpleGraph.mem_neighborFinset _ _ _).mp hy1v1'
    have hv1'_ne_y2' : (⟨v₁, hv₁P⟩ : {v : V // v ∉ P}) ≠ y₂' :=
      fun h => hv₁M (by rw [show v₁ = y₂ from congrArg Subtype.val h]; exact (hMmem y₂).mpr (Or.inr (Or.inr rfl)))
    have hy1_nbr : ∀ z : {v : V // v ∉ P}, G'.Adj y₁' z ↔ z = y₂' ∨ z = ⟨v₁, hv₁P⟩ :=
      adj_iff_of_deg_two hdb hv1'_ne_y2'.symm
        ((addEdge_adj _ _ _ _ _).mpr (Or.inr ⟨hy12', Or.inl ⟨rfl, rfl⟩⟩))
        ((addEdge_adj _ _ _ _ _).mpr (Or.inl hy1v1))
    have hdv1' : G'.degree ⟨v₁, hv₁P⟩ = 2 := by
      rcases (hy1_nbr a).mp hba with rfl | rfl
      · rcases (hy1_nbr c).mp hbc with rfl | rfl
        · exact (hac rfl).elim
        · exact hdc
      · exact hda
    have hv1'_ne_y1' : (⟨v₁, hv₁P⟩ : {v : V // v ∉ P}) ≠ y₁' :=
      fun h => hv₁M (by rw [show v₁ = y₁ from congrArg Subtype.val h]; exact (hMmem y₁).mpr (Or.inr (Or.inl rfl)))
    rw [hG'_other ⟨v₁, hv₁P⟩ hv1'_ne_y1' hv1'_ne_y2'] at hdv1'
    exact finish_two_exits hZ1_1 hZ2_1 v₁ v₂ hv1Z1 hv2Z2 (Or.inl hdv1')
  · by_cases hb2 : b = y₂'
    · subst hb2
      have hZ2_1 : Z₂.card = 1 := by omega
      obtain ⟨v₂, hv2Z2⟩ := Finset.card_pos.mp (by omega : 0 < Z₂.card)
      obtain ⟨hy2v2', hv₂M⟩ := Finset.mem_sdiff.mp hv2Z2
      have hv₂P : v₂ ∉ P := fun h => hv₂M ((hMmem v₂).mpr (Or.inl h))
      have hy2v2 : G.Adj y₂ v₂ := (SimpleGraph.mem_neighborFinset _ _ _).mp hy2v2'
      have hv2'_ne_y1' : (⟨v₂, hv₂P⟩ : {v : V // v ∉ P}) ≠ y₁' :=
        fun h => hv₂M (by rw [show v₂ = y₁ from congrArg Subtype.val h]; exact (hMmem y₁).mpr (Or.inr (Or.inl rfl)))
      have hy2_nbr : ∀ z : {v : V // v ∉ P}, G'.Adj y₂' z ↔ z = y₁' ∨ z = ⟨v₂, hv₂P⟩ :=
        adj_iff_of_deg_two hdb hv2'_ne_y1'.symm
          ((addEdge_adj _ _ _ _ _).mpr (Or.inr ⟨hy12'.symm, Or.inr ⟨rfl, rfl⟩⟩))
          ((addEdge_adj _ _ _ _ _).mpr (Or.inl hy2v2))
      have hboth : G'.degree y₁' = 2 ∧ G'.degree ⟨v₂, hv₂P⟩ = 2 := by
        rcases (hy2_nbr a).mp hba with rfl | rfl
        · rcases (hy2_nbr c).mp hbc with rfl | rfl
          · exact (hac rfl).elim
          · exact ⟨hda, hdc⟩
        · rcases (hy2_nbr c).mp hbc with rfl | rfl
          · exact ⟨hdc, hda⟩
          · exact (hac rfl).elim
      have hZ1_1 : Z₁.card = 1 := by omega
      obtain ⟨v₁, hv1Z1⟩ := Finset.card_pos.mp (by omega : 0 < Z₁.card)
      have hv2'_ne_y2' : (⟨v₂, hv₂P⟩ : {v : V // v ∉ P}) ≠ y₂' :=
        fun h => hv₂M (by rw [show v₂ = y₂ from congrArg Subtype.val h]; exact (hMmem y₂).mpr (Or.inr (Or.inr rfl)))
      have hdv2 : G.degree v₂ = 2 := by
        have := hboth.2; rwa [hG'_other ⟨v₂, hv₂P⟩ hv2'_ne_y1' hv2'_ne_y2'] at this
      exact finish_two_exits hZ1_1 hZ2_1 v₁ v₂ hv1Z1 hv2Z2 (Or.inr hdv2)
    · -- b ∉ {y₁', y₂'}
      have hbM : b.1 ∉ M := by
        intro hbM
        rcases (hMmem b.1).mp hbM with hP | h1 | h2
        · exact b.2 hP
        · exact hb1 (Subtype.ext h1)
        · exact hb2 (Subtype.ext h2)
      have hdbG : G.degree b.1 = 2 := by rwa [hG'_other b hb1 hb2] at hdb
      have hbaG : G.Adj b.1 a.1 := by
        rw [addEdge_adj] at hba
        rcases hba with hG | ⟨_, ⟨h1, _⟩ | ⟨h2, _⟩⟩
        · exact hG
        · exact (hb1 h1).elim
        · exact (hb2 h2).elim
      have hbcG : G.Adj b.1 c.1 := by
        rw [addEdge_adj] at hbc
        rcases hbc with hG | ⟨_, ⟨h1, _⟩ | ⟨h2, _⟩⟩
        · exact hG
        · exact (hb1 h1).elim
        · exact (hb2 h2).elim
      -- If either a = y₁' or c = y₁', then Z₁.card = 1 ⇒ Z₂.card = 1 and b.1 ∈ Z₁ has deg 2!
      by_cases hy1_ac : a = y₁' ∨ c = y₁'
      · have hdy1' : G'.degree y₁' = 2 := by
          rcases hy1_ac with rfl | rfl
          · exact hda
          · exact hdc
        have hZ1_1 : Z₁.card = 1 := by omega
        have hZ2_1 : Z₂.card = 1 := by omega
        have hbZ1 : b.1 ∈ Z₁ := by
          refine Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr ?_, hbM⟩
          rcases hy1_ac with rfl | rfl
          · exact hbaG.symm
          · exact hbcG.symm
        obtain ⟨v₂, hv2Z2⟩ := Finset.card_pos.mp (by omega : 0 < Z₂.card)
        exact finish_two_exits hZ1_1 hZ2_1 b.1 v₂ hbZ1 hv2Z2 (Or.inl hdbG)
      · push Not at hy1_ac
        obtain ⟨ha1, hc1⟩ := hy1_ac
        -- Can both a ≠ y₂' and c ≠ y₂'? No, P₃ in G!
        by_cases ha2 : a = y₂'
        · subst ha2
          have hc2 : c ≠ y₂' := hac.symm
          have hZ2_1 : Z₂.card = 1 := by omega
          have hbZ2 : b.1 ∈ Z₂ :=
            Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hbaG.symm, hbM⟩
          by_cases hZ1_1 : Z₁.card = 1
          · obtain ⟨v₁, hv1Z1⟩ := Finset.card_pos.mp (by omega : 0 < Z₁.card)
            exact finish_two_exits hZ1_1 hZ2_1 v₁ b.1 hv1Z1 hbZ2 (Or.inr hdbG)
          · have hZ1_ge2 : 2 ≤ Z₁.card := by omega
            have hcM : c.1 ∉ M := by
              intro hcM
              rcases (hMmem c.1).mp hcM with hP | h1 | h2
              · exact c.2 hP
              · exact hc1 (Subtype.ext h1)
              · exact hc2 (Subtype.ext h2)
            have hdcG : G.degree c.1 = 2 := by rwa [hG'_other c hc1 hc2] at hdc
            have hZ2_only : ∀ z : V, z ∉ M → G.Adj y₂ z → z = b.1 := by
              intro z hzM hy2z
              have hZ2_eq : Z₂ = {b.1} := by
                obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hZ2_1
                have : b.1 = q := Finset.mem_singleton.mp (hq ▸ hbZ2)
                subst this; exact hq
              have hzZ2 : z ∈ Z₂ := Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hy2z, hzM⟩
              rw [hZ2_eq] at hzZ2
              exact Finset.mem_singleton.mp hzZ2
            exact (not_p2_at_single_exit_of_no_adj hLW hno5 hu12 hy12 hPmem hMmem hy₁P hy₂P
              hnadj_y12 hx1_noM hx2_noM hPexit hbM hbaG.symm hZ2_only hZ1_ge2 hcM hbcG hdbG hdcG).elim
        · by_cases hc2 : c = y₂'
          · subst hc2
            have hZ2_1 : Z₂.card = 1 := by omega
            have hbZ2 : b.1 ∈ Z₂ :=
              Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hbcG.symm, hbM⟩
            by_cases hZ1_1 : Z₁.card = 1
            · obtain ⟨v₁, hv1Z1⟩ := Finset.card_pos.mp (by omega : 0 < Z₁.card)
              exact finish_two_exits hZ1_1 hZ2_1 v₁ b.1 hv1Z1 hbZ2 (Or.inr hdbG)
            · have hZ1_ge2 : 2 ≤ Z₁.card := by omega
              have haM : a.1 ∉ M := by
                intro haM
                rcases (hMmem a.1).mp haM with hP | h1 | h2
                · exact a.2 hP
                · exact ha1 (Subtype.ext h1)
                · exact ha2 (Subtype.ext h2)
              have hdaG : G.degree a.1 = 2 := by rwa [hG'_other a ha1 ha2] at hda
              have hZ2_only : ∀ z : V, z ∉ M → G.Adj y₂ z → z = b.1 := by
                intro z hzM hy2z
                have hZ2_eq : Z₂ = {b.1} := by
                  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hZ2_1
                  have : b.1 = q := Finset.mem_singleton.mp (hq ▸ hbZ2)
                  subst this; exact hq
                have hzZ2 : z ∈ Z₂ := Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hy2z, hzM⟩
                rw [hZ2_eq] at hzZ2
                exact Finset.mem_singleton.mp hzZ2
              exact (not_p2_at_single_exit_of_no_adj hLW hno5 hu12 hy12 hPmem hMmem hy₁P hy₂P
                hnadj_y12 hx1_noM hx2_noM hPexit hbM hbcG.symm hZ2_only hZ1_ge2 haM hbaG hdbG hdaG).elim
          · have hdaG : G.degree a.1 = 2 := by rwa [hG'_other a ha1 ha2] at hda
            have hdcG : G.degree c.1 = 2 := by rwa [hG'_other c hc1 hc2] at hdc
            exact (hac (Subtype.ext (hLW.2 b.1 hdbG a.1 c.1 hbaG hbcG hdaG hdcG))).elim

/-- Lemma 6 Case 2: `u₁ = u₂` and `|(N(u₁)) \ {u₁, x₁, x₂}| = 2`. -/
lemma lam_wei_lemma6_case2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hLW : SatisfiesLW G) (hnorem : EdgeMinimalLW G) (hno5 : NoLem5P2 G)
    {x₁ x₂ u₁ y₁ y₂ : V}
    (h12 : G.Adj x₁ x₂) (hd1 : G.degree x₁ = 2) (hd2 : G.degree x₂ = 2)
    (hu1 : G.Adj x₁ u₁) (hu1ne : u₁ ≠ x₂) (hu2 : G.Adj x₂ u₁)
    (hy12 : y₁ ≠ y₂) (hy₁P : y₁ ∉ ({u₁, x₁, x₂} : Finset V)) (hy₂P : y₂ ∉ ({u₁, x₁, x₂} : Finset V))
    (hu1_nbr : ∀ z : V, G.Adj u₁ z ↔ z = x₁ ∨ z = x₂ ∨ z = y₁ ∨ z = y₂) :
    HasLWReduction G := by
  have hx12_ne : x₁ ≠ x₂ := G.ne_of_adj h12
  have hu1x1_ne : u₁ ≠ x₁ := (G.ne_of_adj hu1).symm
  have hx1_nbr : ∀ z : V, G.Adj x₁ z ↔ z = x₂ ∨ z = u₁ := adj_iff_of_deg_two hd1 hu1ne.symm h12 hu1
  have hx2_nbr : ∀ z : V, G.Adj x₂ z ↔ z = x₁ ∨ z = u₁ := adj_iff_of_deg_two hd2 hu1x1_ne.symm h12.symm hu2
  have hu1y1 : G.Adj u₁ y₁ := (hu1_nbr y₁).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hu1y2 : G.Adj u₁ y₂ := (hu1_nbr y₂).mpr (Or.inr (Or.inr (Or.inr rfl)))
  have hy₁_ne : y₁ ≠ u₁ ∧ y₁ ≠ x₁ ∧ y₁ ≠ x₂ := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy₁P; exact hy₁P
  have hy₂_ne : y₂ ≠ u₁ ∧ y₂ ≠ x₁ ∧ y₂ ≠ x₂ := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy₂P; exact hy₂P
  have hdu1 : G.degree u₁ = 4 := by
    have heq : G.neighborFinset u₁ = {x₁, x₂, y₁, y₂} := by
      ext z; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      exact hu1_nbr z
    rw [← SimpleGraph.card_neighborFinset_eq_degree, heq]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hy12]
    · simp [hy₁_ne.2.2.symm, hy₂_ne.2.2.symm]
    · simp [hx12_ne, hy₁_ne.2.1.symm, hy₂_ne.2.1.symm]
  -- Step 1: try deleting Q₂ = {x₁, x₂}
  let Q₂ : Finset V := {x₁, x₂}
  have hu1Q₂ : u₁ ∉ Q₂ := by simp [Q₂, hu1x1_ne, hu1ne]
  have hy1Q₂ : y₁ ∉ Q₂ := by simp [Q₂, hy₁_ne.2.1, hy₁_ne.2.2]
  have hy2Q₂ : y₂ ∉ Q₂ := by simp [Q₂, hy₂_ne.2.1, hy₂_ne.2.2]
  let H := delGraph G Q₂
  by_cases hLWH : SatisfiesLW H
  · refine reduce_of_delGraph (Q := Q₂) (D₀ := {u₁}) ⟨x₁, by simp [Q₂]⟩ hLWH ?_ ?_
    · intro z hz
      simp only [Q₂, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact ⟨u₁, by simp, hu1.symm⟩
      · exact ⟨u₁, by simp, hu2.symm⟩
    · rw [Finset.card_pair hx12_ne, Finset.card_singleton]
  -- Compute degrees in H
  let u₁' : {v : V // v ∉ Q₂} := ⟨u₁, hu1Q₂⟩
  have hH_other : ∀ z : {v : V // v ∉ Q₂}, z ≠ u₁' → H.degree z = G.degree z.1 := by
    intro z hzu1
    apply delGraph_degree_eq_of_disjoint
    intro q hq hadj
    simp only [Q₂, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · rcases (hx1_nbr z.1).mp hadj.symm with h1 | h2
      · exact z.2 (by simp [Q₂, h1])
      · exact hzu1 (Subtype.ext h2)
    · rcases (hx2_nbr z.1).mp hadj.symm with h1 | h2
      · exact z.2 (by simp [Q₂, h1])
      · exact hzu1 (Subtype.ext h2)
  have hH_u1 : H.degree u₁' = 2 := by
    have h := delGraph_degree_eq_sub_two G Q₂ u₁' (x := x₁) (y := x₂) hx12_ne (by simp [Q₂]) (by simp [Q₂])
      hu1.symm hu2.symm (fun q hq _ => by
        simp only [Q₂, Finset.mem_insert, Finset.mem_singleton] at hq; exact hq)
    change H.degree u₁' = G.degree u₁ - 2 at h; omega
  have hH_u1_nbr : ∀ z : {v : V // v ∉ Q₂}, H.Adj u₁' z ↔ z = ⟨y₁, hy1Q₂⟩ ∨ z = ⟨y₂, hy2Q₂⟩ :=
    adj_iff_of_deg_two hH_u1 (fun h => hy12 (congrArg Subtype.val h)) hu1y1 hu1y2
  -- Key helper: neither y₁ nor y₂ can have degree 2 with an outside degree-2 neighbor r ∉ {u₁, y₁, y₂}
  have hno_ext_p2 : ∀ (y y' r : V), ((y = y₁ ∧ y' = y₂) ∨ (y = y₂ ∧ y' = y₁)) →
      G.degree y = 2 → G.Adj y r → r ≠ u₁ → r ≠ y' → G.degree r = 2 → False := by
    intro y y' r hpair hdy hyr hr_ne_u1 hr_ne_y' hdr
    have hu1y : G.Adj u₁ y := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hu1y' : G.Adj u₁ y' := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hy_ne_y' : y ≠ y' := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hy12; exact hy12.symm
    have hy_ne_x1 : y ≠ x₁ := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hy₁_ne.2.1; exact hy₂_ne.2.1
    have hy_ne_x2 : y ≠ x₂ := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hy₁_ne.2.2; exact hy₂_ne.2.2
    have hy'_ne_u1 : y' ≠ u₁ := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hy₂_ne.1; exact hy₁_ne.1
    have hy'_ne_x1 : y' ≠ x₁ := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hy₂_ne.2.1; exact hy₁_ne.2.1
    have hy'_ne_x2 : y' ≠ x₂ := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hy₂_ne.2.2; exact hy₁_ne.2.2
    have hr_ne_x1 : r ≠ x₁ := fun h => by
      rcases (hx1_nbr y).mp (h ▸ hyr.symm) with h1 | h2
      · exact hy_ne_x2 h1
      · exact (G.ne_of_adj hu1y).symm h2
    have hr_ne_x2 : r ≠ x₂ := fun h => by
      rcases (hx2_nbr y).mp (h ▸ hyr.symm) with h1 | h2
      · exact hy_ne_x1 h1
      · exact (G.ne_of_adj hu1y).symm h2
    obtain ⟨q, hrq, hq_ne_y⟩ := exists_other_neighbor_of_deg_ge_two (a := y) (by omega : 2 ≤ G.degree r)
    have hdq : 3 ≤ G.degree q := deg_ge_three_of_adj_p2 hLW hyr.symm hdr hdy hrq hq_ne_y
    have hq_ne_x1 : q ≠ x₁ := fun h => by
      rcases (hx1_nbr r).mp (h ▸ hrq.symm) with h1 | h2
      · exact hr_ne_x2 h1
      · exact hr_ne_u1 h2
    have hq_ne_x2 : q ≠ x₂ := fun h => by
      rcases (hx2_nbr r).mp (h ▸ hrq.symm) with h1 | h2
      · exact hr_ne_x1 h1
      · exact hr_ne_u1 h2
    have hx1_notQ : x₁ ∉ ({u₁, y, r, q} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hu1x1_ne.symm, hy_ne_x1.symm, hr_ne_x1.symm, hq_ne_x1.symm⟩
    have hx2_notQ : x₂ ∉ ({u₁, y, r, q} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hu1ne.symm, hy_ne_x2.symm, hr_ne_x2.symm, hq_ne_x2.symm⟩
    by_cases hqy' : q = y'
    · subst hqy'
      obtain ⟨t, hqt, ht_ne_r, ht_ne_u1⟩ := exists_third_neighbor_of_deg_ge_three (a := r) (b := u₁) hdq
      have ht_ne_x1 : t ≠ x₁ := fun h => by
        rcases (hx1_nbr q).mp (h ▸ hqt.symm) with h1 | h2
        · exact hy'_ne_x2 h1
        · exact hy'_ne_u1 h2
      have ht_ne_x2 : t ≠ x₂ := fun h => by
        rcases (hx2_nbr q).mp (h ▸ hqt.symm) with h1 | h2
        · exact hy'_ne_x1 h1
        · exact hy'_ne_u1 h2
      have hy_nbr : ∀ z : V, G.Adj y z ↔ z = u₁ ∨ z = r := adj_iff_of_deg_two hdy hr_ne_u1.symm hu1y.symm hyr
      have ht_ne_y : t ≠ y := fun h => by
        rcases (hy_nbr q).mp (h ▸ hqt.symm) with h1 | h2
        · exact hy'_ne_u1 h1
        · exact (G.ne_of_adj hrq).symm h2
      have ht_notQ : t ∉ ({u₁, y, r, q} : Finset V) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨ht_ne_u1, ht_ne_y, ht_ne_r, (G.ne_of_adj hqt).symm⟩
      exact noLem5P2_false_of_three hno5 hyr hdy hdr hu1y.symm hr_ne_u1.symm hrq hq_ne_y
        hx12_ne ht_ne_x1.symm ht_ne_x2.symm hx1_notQ hx2_notQ ht_notQ
        (Or.inl hu1.symm) (Or.inl hu2.symm) (Or.inr hqt)
    · have hy'_notQ : y' ∉ ({u₁, y, r, q} : Finset V) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hy'_ne_u1, hy_ne_y'.symm, hr_ne_y'.symm, Ne.symm hqy'⟩
      exact noLem5P2_false_of_three hno5 hyr hdy hdr hu1y.symm hr_ne_u1.symm hrq hq_ne_y
        hx12_ne hy'_ne_x1.symm hy'_ne_x2.symm hx1_notQ hx2_notQ hy'_notQ
        (Or.inl hu1.symm) (Or.inl hu2.symm) (Or.inl hu1y')
  -- Since ¬ SatisfiesLW H and ∀ z, 2 ≤ H.degree z, we deduce G.degree y₁ = 2 ∧ G.degree y₂ = 2
  have hminH : ∀ z : {v : V // v ∉ Q₂}, 2 ≤ H.degree z := by
    intro z
    by_cases hzu1 : z = u₁'
    · subst hzu1; omega
    · rw [hH_other z hzu1]; exact hLW.1 z.1
  have hfailH : ¬ (∀ b : {v : V // v ∉ Q₂}, H.degree b = 2 →
      ∀ a c : {v : V // v ∉ Q₂}, H.Adj b a → H.Adj b c → H.degree a = 2 → H.degree c = 2 → a = c) :=
    fun h => hLWH ⟨hminH, h⟩
  push Not at hfailH
  obtain ⟨b, hdb, a, c, hba, hbc, hda, hdc, hac⟩ := hfailH
  have hdy1_dy2 : G.degree y₁ = 2 ∧ G.degree y₂ = 2 := by
    by_cases hbu1 : b = u₁'
    · subst hbu1
      have hboth : H.degree ⟨y₁, hy1Q₂⟩ = 2 ∧ H.degree ⟨y₂, hy2Q₂⟩ = 2 := by
        rcases (hH_u1_nbr a).mp hba with rfl | rfl
        · rcases (hH_u1_nbr c).mp hbc with rfl | rfl
          · exact (hac rfl).elim
          · exact ⟨hda, hdc⟩
        · rcases (hH_u1_nbr c).mp hbc with rfl | rfl
          · exact ⟨hdc, hda⟩
          · exact (hac rfl).elim
      rw [hH_other ⟨y₁, hy1Q₂⟩ (fun h => hy₁_ne.1 (congrArg Subtype.val h)),
          hH_other ⟨y₂, hy2Q₂⟩ (fun h => hy₂_ne.1 (congrArg Subtype.val h))] at hboth
      exact hboth
    · have hdbG : G.degree b.1 = 2 := by rwa [hH_other b hbu1] at hdb
      have hau1_or : a = u₁' ∨ c = u₁' := by
        by_contra hnot; push Not at hnot
        rw [hH_other a hnot.1] at hda
        rw [hH_other c hnot.2] at hdc
        exact hac (Subtype.ext (hLW.2 b.1 hdbG a.1 c.1 hba hbc hda hdc))
      have extract : ∀ (r : {v : V // v ∉ Q₂}), r ≠ u₁' → H.Adj b u₁' → H.Adj b r → H.degree r = 2 →
          G.degree y₁ = 2 ∧ G.degree y₂ = 2 := by
        intro r hru1 hbu hbr hdr
        have hdrG : G.degree r.1 = 2 := by rwa [hH_other r hru1] at hdr
        have hru1' : r.1 ≠ u₁ := fun h => hru1 (Subtype.ext h)
        rcases (hH_u1_nbr b).mp hbu.symm with rfl | rfl
        · by_cases hry2 : r.1 = y₂
          · subst hry2; exact ⟨hdbG, hdrG⟩
          · exact (hno_ext_p2 y₁ y₂ r.1 (Or.inl ⟨rfl, rfl⟩) hdbG hbr hru1' hry2 hdrG).elim
        · by_cases hry1 : r.1 = y₁
          · subst hry1; exact ⟨hdrG, hdbG⟩
          · exact (hno_ext_p2 y₂ y₁ r.1 (Or.inr ⟨rfl, rfl⟩) hdbG hbr hru1' hry1 hdrG).elim
      rcases hau1_or with rfl | rfl
      · exact extract c hac.symm hba hbc hdc
      · exact extract a hac hbc hba hda
  obtain ⟨hdy1, hdy2⟩ := hdy1_dy2
  -- Subcase 2a: G.Adj y₁ y₂ ⇒ M = {u₁, x₁, x₂, y₁, y₂} (card 5) is closed, D₀ = {u₁, x₁}
  by_cases hy1y2 : G.Adj y₁ y₂
  · let M : Finset V := {u₁, x₁, x₂, y₁, y₂}
    have hy1_nbr : ∀ z : V, G.Adj y₁ z ↔ z = u₁ ∨ z = y₂ :=
      adj_iff_of_deg_two hdy1 hy₂_ne.1.symm hu1y1.symm hy1y2
    have hy2_nbr : ∀ z : V, G.Adj y₂ z ↔ z = u₁ ∨ z = y₁ :=
      adj_iff_of_deg_two hdy2 hy₁_ne.1.symm hu1y2.symm hy1y2.symm
    refine reduce_of_closed hLW (Q := M) (D₀ := {u₁, x₁}) ⟨u₁, by simp [M]⟩ ?_ ?_ ?_
    · intro z hz w hzw
      simp only [M, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with rfl | rfl | rfl | rfl | rfl
      · rcases (hu1_nbr w).mp hzw with rfl | rfl | rfl | rfl <;> simp
      · rcases (hx1_nbr w).mp hzw with rfl | rfl <;> simp
      · rcases (hx2_nbr w).mp hzw with rfl | rfl <;> simp
      · rcases (hy1_nbr w).mp hzw with rfl | rfl <;> simp
      · rcases (hy2_nbr w).mp hzw with rfl | rfl <;> simp
    · intro z hz
      simp only [M, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl
      · exact ⟨x₁, by simp, hu1⟩
      · exact ⟨u₁, by simp, hu1.symm⟩
      · exact ⟨u₁, by simp, hu2.symm⟩
      · exact ⟨u₁, by simp, hu1y1⟩
      · exact ⟨u₁, by simp, hu1y2⟩
    · have hM5 : M.card = 5 := by
        simp only [M]
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_pair hy12]
        · simp [hy₁_ne.2.2.symm, hy₂_ne.2.2.symm]
        · simp [hx12_ne, hy₁_ne.2.1.symm, hy₂_ne.2.1.symm]
        · simp [hu1x1_ne, hu1ne, hy₁_ne.1.symm, hy₂_ne.1.symm]
      have hD2 : ({u₁, x₁} : Finset V).card ≤ 2 := Finset.card_le_two
      omega
  -- Subcase 2b: ¬ G.Adj y₁ y₂. Let w₁ ≠ u₁ and w₂ ≠ u₁ be the other neighbors of y₁, y₂.
  obtain ⟨w₁, hy1w1, hw1_ne_u1⟩ := exists_other_neighbor_of_deg_ge_two (a := u₁) (by omega : 2 ≤ G.degree y₁)
  obtain ⟨w₂, hy2w2, hw2_ne_u1⟩ := exists_other_neighbor_of_deg_ge_two (a := u₁) (by omega : 2 ≤ G.degree y₂)
  have hw1_ne_y2 : w₁ ≠ y₂ := fun h => hy1y2 (h ▸ hy1w1)
  have hw2_ne_y1 : w₂ ≠ y₁ := fun h => hy1y2 (h ▸ hy2w2).symm
  have hdw1 : 3 ≤ G.degree w₁ := by
    by_contra hlt
    exact hno_ext_p2 y₁ y₂ w₁ (Or.inl ⟨rfl, rfl⟩) hdy1 hy1w1 hw1_ne_u1 hw1_ne_y2 (by have := hLW.1 w₁; omega)
  have hdw2 : 3 ≤ G.degree w₂ := by
    by_contra hlt
    exact hno_ext_p2 y₂ y₁ w₂ (Or.inr ⟨rfl, rfl⟩) hdy2 hy2w2 hw2_ne_u1 hw2_ne_y1 (by have := hLW.1 w₂; omega)
  have hy1_nbr : ∀ z : V, G.Adj y₁ z ↔ z = u₁ ∨ z = w₁ :=
    adj_iff_of_deg_two hdy1 hw1_ne_u1.symm hu1y1.symm hy1w1
  have hy2_nbr : ∀ z : V, G.Adj y₂ z ↔ z = u₁ ∨ z = w₂ :=
    adj_iff_of_deg_two hdy2 hw2_ne_u1.symm hu1y2.symm hy2w2
  have hw1_ne_x1 : w₁ ≠ x₁ := fun h => by
    rcases (hx1_nbr y₁).mp (h ▸ hy1w1.symm) with h1 | h2
    · exact hy₁_ne.2.2 h1
    · exact hy₁_ne.1 h2
  have hw1_ne_x2 : w₁ ≠ x₂ := fun h => by
    rcases (hx2_nbr y₁).mp (h ▸ hy1w1.symm) with h1 | h2
    · exact hy₁_ne.2.1 h1
    · exact hy₁_ne.1 h2
  have hw1_ne_y1 : w₁ ≠ y₁ := (G.ne_of_adj hy1w1).symm
  -- Subcase 2b(i): w₁ = w₂ ⇒ reduce_of_port_block on Q₀ = {w₁, u₁, x₁, x₂, y₁, y₂} (card 6)
  by_cases hw12 : w₁ = w₂
  · subst hw12
    let Q₀ : Finset V := {w₁, u₁, x₁, x₂, y₁, y₂}
    have hQ₀card : Q₀.card = 6 := by
      simp only [Q₀]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_pair hy12]
      · simp [hy₁_ne.2.2.symm, hy₂_ne.2.2.symm]
      · simp [hx12_ne, hy₁_ne.2.1.symm, hy₂_ne.2.1.symm]
      · simp [hu1x1_ne, hu1ne, hy₁_ne.1.symm, hy₂_ne.1.symm]
      · simp [hw1_ne_u1, hw1_ne_x1, hw1_ne_x2, hw1_ne_y1, hw1_ne_y2]
    refine reduce_of_port_block hLW hnorem hno5 (Q₀ := Q₀) (D₀ := {u₁, y₁, w₁}) (y := w₁) (u := y₁)
      (by simp [Q₀]) (by simp [Q₀]) hy1w1.symm ?_ ?_ ?_
    · intro z hz w hw hzw
      simp only [Q₀, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
      · rfl
      · rcases (hu1_nbr w).mp hzw with rfl | rfl | rfl | rfl <;> exact (hw (by simp [Q₀])).elim
      · rcases (hx1_nbr w).mp hzw with rfl | rfl <;> exact (hw (by simp [Q₀])).elim
      · rcases (hx2_nbr w).mp hzw with rfl | rfl <;> exact (hw (by simp [Q₀])).elim
      · rcases (hy1_nbr w).mp hzw with rfl | rfl <;> exact (hw (by simp [Q₀])).elim
      · rcases (hy2_nbr w).mp hzw with rfl | rfl <;> exact (hw (by simp [Q₀])).elim
    · intro z hz
      rcases hz with hzQ | hw1z
      · simp only [Q₀, Finset.mem_insert, Finset.mem_singleton] at hzQ
        rcases hzQ with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨y₁, by simp, hy1w1⟩
        · exact ⟨y₁, by simp, hu1y1.symm⟩
        · exact ⟨u₁, by simp, hu1.symm⟩
        · exact ⟨u₁, by simp, hu2.symm⟩
        · exact ⟨u₁, by simp, hu1y1⟩
        · exact ⟨u₁, by simp, hu1y2⟩
      · exact ⟨w₁, by simp, hw1z⟩
    · have hD3 : ({u₁, y₁, w₁} : Finset V).card ≤ 3 := by
        calc ({u₁, y₁, w₁} : Finset V).card ≤ ({y₁, w₁} : Finset V).card + 1 := Finset.card_insert_le _ _
          _ ≤ 3 := by have := Finset.card_le_two (a := y₁) (b := w₁); omega
      omega
  -- Subcase 2b(ii): w₁ ≠ w₂ ⇒ Q = {x₁, x₂, u₁, y₁} (card 4), G' = addEdge (delGraph G Q) y₂' w₁'
  let Q : Finset V := {x₁, x₂, u₁, y₁}
  have hQcard : Q.card = 4 := by
    simp only [Q]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hy₁_ne.1.symm]
    · simp [hu1ne.symm, hy₁_ne.2.2.symm]
    · simp [hx12_ne, hu1x1_ne.symm, hy₁_ne.2.1.symm]
  have hy2Q : y₂ ∉ Q := by simp [Q, hy₂_ne.1, hy₂_ne.2.1, hy₂_ne.2.2, hy12.symm]
  have hw1Q : w₁ ∉ Q := by simp [Q, hw1_ne_x1, hw1_ne_x2, hw1_ne_u1, hw1_ne_y1]
  have hnadj_y2w1 : ¬ G.Adj y₂ w₁ := fun h => by
    rcases (hy2_nbr w₁).mp h with h1 | h2
    · exact hw1_ne_u1 h1
    · exact hw12 h2
  let y₂' : {v : V // v ∉ Q} := ⟨y₂, hy2Q⟩
  let w₁' : {v : V // v ∉ Q} := ⟨w₁, hw1Q⟩
  have hy2w1' : y₂' ≠ w₁' := fun h => hw1_ne_y2 (congrArg Subtype.val h).symm
  let G' := addEdge (delGraph G Q) y₂' w₁'
  have hdel_y2 : (delGraph G Q).degree y₂' = 1 := by
    have h := delGraph_degree_eq_sub_one G Q y₂' (by simp [Q]) hu1y2.symm (fun q hq hadj => by
      rcases (hy2_nbr q).mp hadj with rfl | rfl
      · rfl
      · simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · rcases (hx1_nbr y₂).mp hadj.symm with h1 | h2
          · exact (hy₂_ne.2.2 h1).elim
          · exact (hy₂_ne.1 h2).elim
        · rcases (hx2_nbr y₂).mp hadj.symm with h1 | h2
          · exact (hy₂_ne.2.1 h1).elim
          · exact (hy₂_ne.1 h2).elim
        · exact (hw2_ne_u1 rfl).elim
        · exact (hw2_ne_y1 rfl).elim)
    change (delGraph G Q).degree y₂' = G.degree y₂ - 1 at h
    omega
  have hdel_w1 : (delGraph G Q).degree w₁' = G.degree w₁ - 1 := by
    apply delGraph_degree_eq_sub_one G Q w₁' (by simp [Q]) hy1w1.symm
    intro q hq hadj
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · rcases (hx1_nbr w₁).mp hadj.symm with h1 | h2
      · exact (hw1_ne_x2 h1).elim
      · exact (hw1_ne_u1 h2).elim
    · rcases (hx2_nbr w₁).mp hadj.symm with h1 | h2
      · exact (hw1_ne_x1 h1).elim
      · exact (hw1_ne_u1 h2).elim
    · rcases (hu1_nbr w₁).mp hadj.symm with h1 | h2 | h3 | h4
      · exact (hw1_ne_x1 h1).elim
      · exact (hw1_ne_x2 h2).elim
      · exact (hw1_ne_y1 h3).elim
      · exact (hw1_ne_y2 h4).elim
    · rfl
  have hdel_other : ∀ z : {v : V // v ∉ Q}, z ≠ y₂' → z ≠ w₁' → (delGraph G Q).degree z = G.degree z.1 := by
    intro z hzy2 hzw1
    apply delGraph_degree_eq_of_disjoint
    intro q hq hadj
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · rcases (hx1_nbr z.1).mp hadj.symm with h1 | h2
      · exact z.2 (by simp [Q, h1])
      · exact z.2 (by simp [Q, h2])
    · rcases (hx2_nbr z.1).mp hadj.symm with h1 | h2
      · exact z.2 (by simp [Q, h1])
      · exact z.2 (by simp [Q, h2])
    · rcases (hu1_nbr z.1).mp hadj.symm with h1 | h2 | h3 | h4
      · exact z.2 (by simp [Q, h1])
      · exact z.2 (by simp [Q, h2])
      · exact z.2 (by simp [Q, h3])
      · exact hzy2 (Subtype.ext h4)
    · rcases (hy1_nbr z.1).mp hadj.symm with h1 | h2
      · exact z.2 (by simp [Q, h1])
      · exact hzw1 (Subtype.ext h2)
  have hG'_y2 : G'.degree y₂' = 2 := by
    rw [addEdge_degree_left (delGraph G Q) hy2w1' hnadj_y2w1, hdel_y2]
  have hG'_w1 : G'.degree w₁' = G.degree w₁ := by
    rw [addEdge_degree_right (delGraph G Q) hy2w1' hnadj_y2w1, hdel_w1]; omega
  have hG'_other : ∀ z : {v : V // v ∉ Q}, z ≠ y₂' → z ≠ w₁' → G'.degree z = G.degree z.1 := by
    intro z hzy2 hzw1
    rw [addEdge_degree_other (delGraph G Q) hzy2 hzw1, hdel_other z hzy2 hzw1]
  have hLW' : SatisfiesLW G' := by
    apply satisfiesLW_of_deg2_old_edges hLW G'
    · intro z
      by_cases h1 : z = y₂'
      · subst h1; omega
      · by_cases h2 : z = w₁'
        · subst h2; omega
        · rw [hG'_other z h1 h2]; exact hLW.1 z.1
    · intro z hz
      by_cases h1 : z = y₂'
      · subst h1; exact hdy2
      · by_cases h2 : z = w₁'
        · subst h2; omega
        · rwa [hG'_other z h1 h2] at hz
    · intro a b ha hb hab
      have haw1 : a ≠ w₁' := by intro h; subst h; omega
      have hbw1 : b ≠ w₁' := by intro h; subst h; omega
      rw [addEdge_adj] at hab
      rcases hab with hG | ⟨_, ⟨_, h2⟩ | ⟨h1, _⟩⟩
      · exact hG
      · exact (hbw1 h2).elim
      · exact (haw1 h1).elim
  apply hasLWReduction_of_lift G' ⟨x₁, by simp [Q]⟩ hLW'
  intro T hT
  refine ⟨T.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ {u₁, y₁}, ?_, ?_⟩
  · intro z
    by_cases hzQ : z ∈ Q
    · simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hzQ
      rcases hzQ with rfl | rfl | rfl | rfl
      · exact ⟨u₁, Finset.mem_union_right _ (by simp), hu1.symm⟩
      · exact ⟨u₁, Finset.mem_union_right _ (by simp), hu2.symm⟩
      · exact ⟨y₁, Finset.mem_union_right _ (by simp), hu1y1.symm⟩
      · exact ⟨u₁, Finset.mem_union_right _ (by simp), hu1y1⟩
    · by_cases hzy2 : z = y₂
      · subst hzy2; exact ⟨u₁, Finset.mem_union_right _ (by simp), hu1y2⟩
      · by_cases hzw1 : z = w₁
        · subst hzw1; exact ⟨y₁, Finset.mem_union_right _ (by simp), hy1w1⟩
        · obtain ⟨t, htT, hadj⟩ := hT ⟨z, hzQ⟩
          rw [addEdge_adj] at hadj
          rcases hadj with hG | ⟨_, ⟨_, h2⟩ | ⟨_, h1⟩⟩
          · exact ⟨t.1, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨t, htT, rfl⟩), hG⟩
          · exact (hzw1 (congrArg Subtype.val h2)).elim
          · exact (hzy2 (congrArg Subtype.val h1)).elim
  · have h1 : (T.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ {u₁, y₁}).card ≤ T.card + 2 := by
      calc (T.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ {u₁, y₁}).card
          ≤ (T.map ⟨Subtype.val, Subtype.val_injective⟩).card + ({u₁, y₁} : Finset V).card :=
            Finset.card_union_le _ _
        _ ≤ T.card + 2 := by rw [Finset.card_map]; exact Nat.add_le_add_left Finset.card_le_two _
    omega

/-- Lemma 6 Case 4: `u₁ ≠ u₂`, `G.Adj u₁ u₂`, `S = {y₁, y₂}`, and `Z₂.card ≤ Z₁.card`. -/
lemma lam_wei_lemma6_case4 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hLW : SatisfiesLW G) (hnorem : EdgeMinimalLW G) (hno5 : NoLem5P2 G)
    {u₁ x₁ x₂ u₂ y₁ y₂ : V}
    (h12 : G.Adj x₁ x₂) (hd1 : G.degree x₁ = 2) (hd2 : G.degree x₂ = 2)
    (hu1 : G.Adj x₁ u₁) (hu1ne : u₁ ≠ x₂) (hu2 : G.Adj x₂ u₂) (hu2ne : u₂ ≠ x₁)
    (hu12 : u₁ ≠ u₂) (hu1u2 : G.Adj u₁ u₂)
    (hy12 : y₁ ≠ y₂)
    (hSeq : ((G.neighborFinset u₁ ∪ G.neighborFinset u₂) \ {u₁, x₁, x₂, u₂}) = {y₁, y₂})
    (hZle : ((G.neighborFinset y₂) \ ({u₁, x₁, x₂, u₂} ∪ {y₁, y₂})).card ≤
            ((G.neighborFinset y₁) \ ({u₁, x₁, x₂, u₂} ∪ {y₁, y₂})).card) :
    HasLWReduction G := by
  let P : Finset V := {u₁, x₁, x₂, u₂}
  let M : Finset V := P ∪ {y₁, y₂}
  let Z₁ : Finset V := (G.neighborFinset y₁) \ M
  let Z₂ : Finset V := (G.neighborFinset y₂) \ M
  have hx12_ne : x₁ ≠ x₂ := G.ne_of_adj h12
  have hu1x1_ne : u₁ ≠ x₁ := (G.ne_of_adj hu1).symm
  have hu2x2_ne : u₂ ≠ x₂ := (G.ne_of_adj hu2).symm
  have hx1_nbr : ∀ z : V, G.Adj x₁ z ↔ z = x₂ ∨ z = u₁ := adj_iff_of_deg_two hd1 hu1ne.symm h12 hu1
  have hx2_nbr : ∀ z : V, G.Adj x₂ z ↔ z = x₁ ∨ z = u₂ := adj_iff_of_deg_two hd2 hu2ne.symm h12.symm hu2
  have hx1_noM : ∀ z : V, G.Adj x₁ z → z ∈ P := by
    intro z hz; rcases (hx1_nbr z).mp hz with rfl | rfl <;> simp [P]
  have hx2_noM : ∀ z : V, G.Adj x₂ z → z ∈ P := by
    intro z hz; rcases (hx2_nbr z).mp hz with rfl | rfl <;> simp [P]
  have hPmem : ∀ z : V, z ∈ P ↔ z = u₁ ∨ z = x₁ ∨ z = x₂ ∨ z = u₂ := by
    intro z; simp [P]
  have hMmem : ∀ z : V, z ∈ M ↔ z ∈ P ∨ z = y₁ ∨ z = y₂ := by
    intro z; simp only [M, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  have hMmem6 : ∀ z : V, z ∈ M ↔ z = u₁ ∨ z = x₁ ∨ z = x₂ ∨ z = u₂ ∨ z = y₁ ∨ z = y₂ := by
    intro z; rw [hMmem, hPmem, or_assoc, or_assoc, or_assoc]
  have hy₁S : y₁ ∈ (G.neighborFinset u₁ ∪ G.neighborFinset u₂) \ P := by rw [hSeq]; simp
  have hy₂S : y₂ ∈ (G.neighborFinset u₁ ∪ G.neighborFinset u₂) \ P := by rw [hSeq]; simp
  obtain ⟨hy₁N, hy₁P⟩ := Finset.mem_sdiff.mp hy₁S
  obtain ⟨hy₂N, hy₂P⟩ := Finset.mem_sdiff.mp hy₂S
  have hy₁_adj : G.Adj u₁ y₁ ∨ G.Adj u₂ y₁ := by simpa [Finset.mem_union, SimpleGraph.mem_neighborFinset] using hy₁N
  have hy₂_adj : G.Adj u₁ y₂ ∨ G.Adj u₂ y₂ := by simpa [Finset.mem_union, SimpleGraph.mem_neighborFinset] using hy₂N
  have hPcard : P.card = 4 := by
    simp only [P]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hu2x2_ne.symm]
    · simp [hx12_ne, hu2ne.symm]
    · simp [hu1x1_ne, hu1ne, hu12]
  have hMcard : M.card = 6 := by
    have hdisj : Disjoint P {y₁, y₂} := by
      rw [Finset.disjoint_right]
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hy₁P
      · exact hy₂P
    rw [Finset.card_union_of_disjoint hdisj, hPcard, Finset.card_pair hy12]
  have hPexit : ∀ z ∈ P, ∀ t : V, t ∉ P → G.Adj z t → t = y₁ ∨ t = y₂ := by
    intro z hzP t htP hzt
    rcases (hPmem z).mp hzP with rfl | rfl | rfl | rfl
    · have htS : t ∈ (G.neighborFinset z ∪ G.neighborFinset u₂) \ P :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ ((SimpleGraph.mem_neighborFinset _ _ _).mpr hzt), htP⟩
      rw [hSeq] at htS; simpa using htS
    · exact (htP (hx1_noM t hzt)).elim
    · exact (htP (hx2_noM t hzt)).elim
    · have htS : t ∈ (G.neighborFinset u₁ ∪ G.neighborFinset z) \ P :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ ((SimpleGraph.mem_neighborFinset _ _ _).mpr hzt), htP⟩
      rw [hSeq] at htS; simpa using htS
  have hdomM_u12 : ∀ z ∈ M, ∃ d ∈ ({u₁, u₂} : Finset V), G.Adj d z := by
    intro z hz
    rcases (hMmem6 z).mp hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨u₂, by simp, hu1u2.symm⟩
    · exact ⟨u₁, by simp, hu1.symm⟩
    · exact ⟨u₂, by simp, hu2.symm⟩
    · exact ⟨u₁, by simp, hu1u2⟩
    · rcases hy₁_adj with h | h
      · exact ⟨u₁, by simp, h⟩
      · exact ⟨u₂, by simp, h⟩
    · rcases hy₂_adj with h | h
      · exact ⟨u₁, by simp, h⟩
      · exact ⟨u₂, by simp, h⟩
  change Z₂.card ≤ Z₁.card at hZle
  -- Subcase 4a: Z₁.card = 0 ⇒ M is closed, dominated by {u₁, u₂}
  by_cases hZ1_0 : Z₁.card = 0
  · have hZ2_0 : Z₂.card = 0 := by omega
    refine reduce_of_closed hLW (Q := M) (D₀ := {u₁, u₂}) ⟨u₁, (hMmem6 u₁).mpr (Or.inl rfl)⟩ ?_ hdomM_u12 ?_
    · intro z hzM w hzw
      by_contra hwM
      rcases (hMmem z).mp hzM with hzP | rfl | rfl
      · rcases hPexit z hzP w (fun h => hwM ((hMmem w).mpr (Or.inl h))) hzw with rfl | rfl
        · exact hwM ((hMmem w).mpr (Or.inr (Or.inl rfl)))
        · exact hwM ((hMmem w).mpr (Or.inr (Or.inr rfl)))
      · have hwZ1 : w ∈ Z₁ := Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hzw, hwM⟩
        have := Finset.card_pos.mpr ⟨w, hwZ1⟩; omega
      · have hwZ2 : w ∈ Z₂ := Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hzw, hwM⟩
        have := Finset.card_pos.mpr ⟨w, hwZ2⟩; omega
    · have := Finset.card_le_two (a := u₁) (b := u₂); omega
  -- Subcase 4b: Z₂.card = 0 ⇒ single port y₁ on M, D₀ = {u₁, u₂, y₁}
  by_cases hZ2_0 : Z₂.card = 0
  · obtain ⟨u, huM, hy1u⟩ : ∃ u ∈ M, G.Adj y₁ u := by
      rcases hy₁_adj with h | h
      · exact ⟨u₁, (hMmem6 u₁).mpr (Or.inl rfl), h.symm⟩
      · exact ⟨u₂, (hMmem6 u₂).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), h.symm⟩
    refine reduce_of_port_block hLW hnorem hno5 (Q₀ := M) (D₀ := {u₁, u₂, y₁}) (y := y₁) (u := u)
      ((hMmem y₁).mpr (Or.inr (Or.inl rfl))) huM hy1u ?_ ?_ ?_
    · intro z hzM w hwM hzw
      rcases (hMmem z).mp hzM with hzP | rfl | rfl
      · rcases hPexit z hzP w (fun h => hwM ((hMmem w).mpr (Or.inl h))) hzw with rfl | rfl
        · exact (hwM ((hMmem w).mpr (Or.inr (Or.inl rfl)))).elim
        · exact (hwM ((hMmem w).mpr (Or.inr (Or.inr rfl)))).elim
      · rfl
      · have hwZ2 : w ∈ Z₂ := Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hzw, hwM⟩
        have := Finset.card_pos.mpr ⟨w, hwZ2⟩; omega
    · intro z hz
      rcases hz with hzM | hy1z
      · obtain ⟨d, hd, hdz⟩ := hdomM_u12 z hzM
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl
        · exact ⟨d, by simp, hdz⟩
        · exact ⟨d, by simp, hdz⟩
      · exact ⟨y₁, by simp, hy1z⟩
    · have hD3 : ({u₁, u₂, y₁} : Finset V).card ≤ 3 := by
        calc ({u₁, u₂, y₁} : Finset V).card ≤ ({u₂, y₁} : Finset V).card + 1 := Finset.card_insert_le _ _
          _ ≤ 3 := by have := Finset.card_le_two (a := u₂) (b := y₁); omega
      omega
  -- Now 1 ≤ Z₂.card ≤ Z₁.card
  have hZ2_pos : 1 ≤ Z₂.card := by omega
  -- Subcase 4c: ¬ G.Adj y₁ y₂ ⇒ shared helper with Lemma 4(ii)
  by_cases hy1y2 : G.Adj y₁ y₂
  · -- Subcase 4d: G.Adj y₁ y₂ ⇒ try H = delGraph G P
    let H := delGraph G P
    by_cases hLWH : SatisfiesLW H
    · refine reduce_of_delGraph (Q := P) (D₀ := {u₁, u₂}) ⟨u₁, (hPmem u₁).mpr (Or.inl rfl)⟩ hLWH ?_ ?_
      · intro z hzP; exact hdomM_u12 z ((hMmem z).mpr (Or.inl hzP))
      · have := Finset.card_le_two (a := u₁) (b := u₂); omega
    let y₁' : {v : V // v ∉ P} := ⟨y₁, hy₁P⟩
    let y₂' : {v : V // v ∉ P} := ⟨y₂, hy₂P⟩
    have hy12' : y₁' ≠ y₂' := fun h => hy12 (congrArg Subtype.val h)
    have hH_other : ∀ z : {v : V // v ∉ P}, z ≠ y₁' → z ≠ y₂' → H.degree z = G.degree z.1 := by
      intro z hz1 hz2
      apply delGraph_degree_eq_of_disjoint
      intro q hq hadj
      rcases hPexit q hq z.1 z.2 hadj.symm with h1 | h2
      · exact hz1 (Subtype.ext h1)
      · exact hz2 (Subtype.ext h2)
    have hH_y1 : H.degree y₁' = Z₁.card + 1 := by
      have hmap : (H.neighborFinset y₁').map ⟨Subtype.val, Subtype.val_injective⟩ = insert y₂ Z₁ := by
        ext z
        simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, Function.Embedding.coeFn_mk,
          Finset.mem_insert, Z₁, Finset.mem_sdiff]
        constructor
        · rintro ⟨w, hadj, rfl⟩
          have hadjG : G.Adj y₁ w.1 := hadj
          by_cases hwM : w.1 ∈ M
          · rcases (hMmem w.1).mp hwM with hP | h1 | h2
            · exact (w.2 hP).elim
            · exact (G.loopless.irrefl y₁ (h1 ▸ hadjG)).elim
            · exact Or.inl h2
          · exact Or.inr ⟨hadjG, hwM⟩
        · rintro (rfl | ⟨hadj, hzM⟩)
          · exact ⟨y₂', hy1y2, rfl⟩
          · exact ⟨⟨z, fun h => hzM ((hMmem z).mpr (Or.inl h))⟩, hadj, rfl⟩
      have hy2Z1 : y₂ ∉ Z₁ := fun h => (Finset.mem_sdiff.mp h).2 ((hMmem y₂).mpr (Or.inr (Or.inr rfl)))
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩,
          hmap, Finset.card_insert_of_notMem hy2Z1]
    have hH_y2 : H.degree y₂' = Z₂.card + 1 := by
      have hmap : (H.neighborFinset y₂').map ⟨Subtype.val, Subtype.val_injective⟩ = insert y₁ Z₂ := by
        ext z
        simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, Function.Embedding.coeFn_mk,
          Finset.mem_insert, Z₂, Finset.mem_sdiff]
        constructor
        · rintro ⟨w, hadj, rfl⟩
          have hadjG : G.Adj y₂ w.1 := hadj
          by_cases hwM : w.1 ∈ M
          · rcases (hMmem w.1).mp hwM with hP | h1 | h2
            · exact (w.2 hP).elim
            · exact Or.inl h1
            · exact (G.loopless.irrefl y₂ (h2 ▸ hadjG)).elim
          · exact Or.inr ⟨hadjG, hwM⟩
        · rintro (rfl | ⟨hadj, hzM⟩)
          · exact ⟨y₁', hy1y2.symm, rfl⟩
          · exact ⟨⟨z, fun h => hzM ((hMmem z).mpr (Or.inl h))⟩, hadj, rfl⟩
      have hy1Z2 : y₁ ∉ Z₂ := fun h => (Finset.mem_sdiff.mp h).2 ((hMmem y₁).mpr (Or.inr (Or.inl rfl)))
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩,
          hmap, Finset.card_insert_of_notMem hy1Z2]
    have hminH : ∀ z : {v : V // v ∉ P}, 2 ≤ H.degree z := by
      intro z
      by_cases hz1 : z = y₁'
      · subst hz1; omega
      · by_cases hz2 : z = y₂'
        · subst hz2; omega
        · rw [hH_other z hz1 hz2]; exact hLW.1 z.1
    -- Helper: finish when Z₁.card = 1 ∧ Z₂.card = 1 ∧ (deg v₁ = 2 ∨ deg v₂ = 2)
    have finish_two_exits : ∀ (hZ1_1 : Z₁.card = 1) (hZ2_1 : Z₂.card = 1)
        (v₁ v₂ : V) (hv1 : v₁ ∈ Z₁) (hv2 : v₂ ∈ Z₂),
        (G.degree v₁ = 2 ∨ G.degree v₂ = 2) → HasLWReduction G := by
      intro hZ1_1 hZ2_1 v₁ v₂ hv1 hv2 hdeg
      obtain ⟨hy1v1', hv₁M⟩ := Finset.mem_sdiff.mp hv1
      obtain ⟨hy2v2', hv₂M⟩ := Finset.mem_sdiff.mp hv2
      have hy1v1 : G.Adj y₁ v₁ := (SimpleGraph.mem_neighborFinset _ _ _).mp hy1v1'
      have hy2v2 : G.Adj y₂ v₂ := (SimpleGraph.mem_neighborFinset _ _ _).mp hy2v2'
      have hZ1_eq : Z₁ = {v₁} := by
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hZ1_1
        have : v₁ = a := Finset.mem_singleton.mp (ha ▸ hv1); subst this; exact ha
      have hZ2_eq : Z₂ = {v₂} := by
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hZ2_1
        have : v₂ = a := Finset.mem_singleton.mp (ha ▸ hv2); subst this; exact ha
      have hMexit : ∀ z ∈ M, ∀ w : V, w ∉ M → G.Adj z w → (z = y₁ ∧ w = v₁) ∨ (z = y₂ ∧ w = v₂) := by
        intro z hzM w hwM hzw
        rcases (hMmem z).mp hzM with hzP | rfl | rfl
        · rcases hPexit z hzP w (fun h => hwM ((hMmem w).mpr (Or.inl h))) hzw with rfl | rfl
          · exact (hwM ((hMmem w).mpr (Or.inr (Or.inl rfl)))).elim
          · exact (hwM ((hMmem w).mpr (Or.inr (Or.inr rfl)))).elim
        · have hwZ1 : w ∈ Z₁ := Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hzw, hwM⟩
          rw [hZ1_eq] at hwZ1; exact Or.inl ⟨rfl, Finset.mem_singleton.mp hwZ1⟩
        · have hwZ2 : w ∈ Z₂ := Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hzw, hwM⟩
          rw [hZ2_eq] at hwZ2; exact Or.inr ⟨rfl, Finset.mem_singleton.mp hwZ2⟩
      have hdom1 : ∀ z ∈ insert v₁ M, ∃ d ∈ ({u₁, u₂, y₁} : Finset V), G.Adj d z := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hzM
        · exact ⟨y₁, by simp, hy1v1⟩
        · obtain ⟨d, hd, hdz⟩ := hdomM_u12 z hzM
          simp only [Finset.mem_insert, Finset.mem_singleton] at hd
          rcases hd with rfl | rfl
          · exact ⟨d, by simp, hdz⟩
          · exact ⟨d, by simp, hdz⟩
      have hdom2 : ∀ z ∈ insert v₂ M, ∃ d ∈ ({u₁, u₂, y₂} : Finset V), G.Adj d z := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hzM
        · exact ⟨y₂, by simp, hy2v2⟩
        · obtain ⟨d, hd, hdz⟩ := hdomM_u12 z hzM
          simp only [Finset.mem_insert, Finset.mem_singleton] at hd
          rcases hd with rfl | rfl
          · exact ⟨d, by simp, hdz⟩
          · exact ⟨d, by simp, hdz⟩
      have hcard1 : ({u₁, u₂, y₁} : Finset V).card ≤ 3 := by
        calc ({u₁, u₂, y₁} : Finset V).card ≤ ({u₂, y₁} : Finset V).card + 1 := Finset.card_insert_le _ _
          _ ≤ 3 := by have := Finset.card_le_two (a := u₂) (b := y₁); omega
      have hcard2 : ({u₁, u₂, y₂} : Finset V).card ≤ 3 := by
        calc ({u₁, u₂, y₂} : Finset V).card ≤ ({u₂, y₂} : Finset V).card + 1 := Finset.card_insert_le _ _
          _ ≤ 3 := by have := Finset.card_le_two (a := u₂) (b := y₂); omega
      rcases hdeg with hdv1 | hdv2
      · exact lam_wei_lemma6_two_exits_tail hLW hno5 hMcard
          (fun z => by rw [hMmem6]; constructor <;> rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp) hy12.symm hv₂M hv₁M
          (fun z hz w hw hzw => (hMexit z hz w hw hzw).symm)
          hy2v2 hy1v1 hu1.symm h12 hu2 hdv1 hdom2 hcard2 hdom1 hcard1
      · exact lam_wei_lemma6_two_exits_tail hLW hno5 hMcard hMmem6 hy12 hv₁M hv₂M hMexit
          hy1v1 hy2v2 hu1.symm h12 hu2 hdv2 hdom1 hcard1 hdom2 hcard2
    -- Helper: diamond reduction when Z₂ = {v₂}, 2 ≤ Z₁.card, v₂ - w is P₂ outside M
    have finish_diamond : ∀ (hZ1_ge2 : 2 ≤ Z₁.card) (hZ2_1 : Z₂.card = 1)
        (v₂ w : V), v₂ ∉ M → w ∉ M → G.Adj y₂ v₂ → G.Adj v₂ w →
        G.degree v₂ = 2 → G.degree w = 2 → HasLWReduction G := by
      intro hZ1_ge2 hZ2_1 v₂ w hv₂M hwM hy2v2 hv2w hdv2 hdw
      have hv2Z2 : v₂ ∈ Z₂ := Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hy2v2, hv₂M⟩
      have hZ2_eq : Z₂ = {v₂} := by
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hZ2_1
        have : v₂ = a := Finset.mem_singleton.mp (ha ▸ hv2Z2); subst this; exact ha
      have hZ2_only : ∀ z : V, z ∉ M → G.Adj y₂ z → z = v₂ := by
        intro z hzM hy2z
        have hzZ2 : z ∈ Z₂ := Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hy2z, hzM⟩
        rw [hZ2_eq] at hzZ2; exact Finset.mem_singleton.mp hzZ2
      have hv2_nbr : ∀ z : V, G.Adj v₂ z ↔ z = y₂ ∨ z = w :=
        adj_iff_of_deg_two hdv2 (fun h => hwM (h ▸ (hMmem y₂).mpr (Or.inr (Or.inr rfl)))) hy2v2.symm hv2w
      obtain ⟨q, hwq, hq_ne_v2⟩ := exists_other_neighbor_of_deg_ge_two (a := v₂) (by omega : 2 ≤ G.degree w)
      have hdq : 3 ≤ G.degree q := deg_ge_three_of_adj_p2 hLW hv2w.symm hdw hdv2 hwq hq_ne_v2
      have hqP : q ∉ P := by
        intro hqP
        rcases hPexit q hqP w (fun h => hwM ((hMmem w).mpr (Or.inl h))) hwq.symm with h1 | h2
        · exact hwM (h1 ▸ (hMmem y₁).mpr (Or.inr (Or.inl rfl)))
        · exact hwM (h2 ▸ (hMmem y₂).mpr (Or.inr (Or.inr rfl)))
      have hq_ne_y2 : q ≠ y₂ := fun h => (G.ne_of_adj hv2w).symm (hZ2_only w hwM (h ▸ hwq).symm)
      -- Prove q = y₁ via hno5!
      have hqy1 : q = y₁ := by
        by_contra hq_ne_y1
        have hqM : q ∉ M := by
          intro hqM
          rcases (hMmem q).mp hqM with h1 | h2 | h3
          · exact hqP h1
          · exact hq_ne_y1 h2
          · exact hq_ne_y2 h3
        obtain ⟨u, huP, hy2u⟩ : ∃ u ∈ P, G.Adj y₂ u := by
          rcases hy₂_adj with h | h
          · exact ⟨u₁, (hPmem u₁).mpr (Or.inl rfl), h.symm⟩
          · exact ⟨u₂, (hPmem u₂).mpr (Or.inr (Or.inr (Or.inr rfl))), h.symm⟩
        have huM : u ∈ M := (hMmem u).mpr (Or.inl huP)
        obtain ⟨t, hqt, ht_ne_w, ht_ne_y1⟩ := exists_third_neighbor_of_deg_ge_three (a := w) (b := y₁) hdq
        have htP : t ∉ P := by
          intro htP
          rcases hPexit t htP q hqP hqt.symm with h1 | h2
          · exact hqM (h1 ▸ (hMmem y₁).mpr (Or.inr (Or.inl rfl)))
          · exact hqM (h2 ▸ (hMmem y₂).mpr (Or.inr (Or.inr rfl)))
        have ht_ne_v2 : t ≠ v₂ := fun h => by
          rcases (hv2_nbr q).mp (h ▸ hqt.symm) with rfl | rfl
          · exact hqM ((hMmem q).mpr (Or.inr (Or.inr rfl)))
          · exact (G.ne_of_adj hwq) rfl
        have ht_ne_y2 : t ≠ y₂ := fun h => hq_ne_v2 (hZ2_only q hqM (h ▸ hqt.symm))
        have hu_notQ : u ∉ ({y₂, v₂, w, q} : Finset V) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => hy₂P (h ▸ huP), fun h => hv₂M (h ▸ huM),
            fun h => hwM (h ▸ huM), fun h => hqP (h ▸ huP)⟩
        have hy1_notQ : y₁ ∉ ({y₂, v₂, w, q} : Finset V) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hy12, fun h => hv₂M (h ▸ (hMmem y₁).mpr (Or.inr (Or.inl rfl))),
            fun h => hwM (h ▸ (hMmem y₁).mpr (Or.inr (Or.inl rfl))), Ne.symm hq_ne_y1⟩
        have ht_notQ : t ∉ ({y₂, v₂, w, q} : Finset V) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨ht_ne_y2, ht_ne_v2, ht_ne_w, (G.ne_of_adj hqt).symm⟩
        exact noLem5P2_false_of_three hno5 hv2w hdv2 hdw hy2v2.symm
          (fun h => hwM (h ▸ (hMmem y₂).mpr (Or.inr (Or.inr rfl)))) hwq hq_ne_v2
          (fun h : u = y₁ => hy₁P (h ▸ huP)) (fun h : u = t => htP (h ▸ huP)) (Ne.symm ht_ne_y1)
          hu_notQ hy1_notQ ht_notQ (Or.inl hy2u) (Or.inl hy1y2.symm) (Or.inr hqt)
      subst q
      have hwP : w ∉ P := fun h => hwM ((hMmem w).mpr (Or.inl h))
      have hv2P : v₂ ∉ P := fun h => hv₂M ((hMmem v₂).mpr (Or.inl h))
      have hy2_ne_w : y₂ ≠ w := fun h => hwM (h ▸ (hMmem y₂).mpr (Or.inr (Or.inr rfl)))
      have hv2_ne_y1 : v₂ ≠ y₁ := fun h => hv₂M (h ▸ (hMmem y₁).mpr (Or.inr (Or.inl rfl)))
      have hnadj_y2w : ¬ G.Adj y₂ w := fun h => (G.ne_of_adj hv2w).symm (hZ2_only w hwM h)
      have hdeg_y2 : H.degree ⟨y₂, hy₂P⟩ = 2 := by change H.degree y₂' = 2; omega
      have hdeg_w : H.degree ⟨w, hwP⟩ = 2 := by
        rw [hH_other ⟨w, hwP⟩ (fun h => hwM (by rw [show w = y₁ from congrArg Subtype.val h]; exact (hMmem y₁).mpr (Or.inr (Or.inl rfl))))
          (fun h => hwM (by rw [show w = y₂ from congrArg Subtype.val h]; exact (hMmem y₂).mpr (Or.inr (Or.inr rfl))))]; exact hdw
      have hdeg_v2 : H.degree ⟨v₂, hv2P⟩ = 2 := by
        rw [hH_other ⟨v₂, hv2P⟩ (fun h => hv₂M (by rw [show v₂ = y₁ from congrArg Subtype.val h]; exact (hMmem y₁).mpr (Or.inr (Or.inl rfl))))
          (fun h => hv₂M (by rw [show v₂ = y₂ from congrArg Subtype.val h]; exact (hMmem y₂).mpr (Or.inr (Or.inr rfl))))]; exact hdv2
      have hLW_diam : SatisfiesLW (addEdge H ⟨y₂, hy₂P⟩ ⟨w, hwP⟩) := by
        apply satisfiesLW_addEdge_diamond hLW hy₂P hwP hy2_ne_w hnadj_y2w hdeg_y2 hdeg_w
        intro z hzy2 _
        by_cases hzy1 : z = y₁'
        · subst hzy1; exact Or.inl (by change 3 ≤ H.degree y₁'; omega)
        · exact Or.inr (hH_other z hzy1 (fun h => hzy2 (congrArg Subtype.val h)))
      refine reduce_of_addEdge_diamond (Q := P) (D₀ := {u₁, u₂})
        ⟨u₁, (hPmem u₁).mpr (Or.inl rfl)⟩ hy₂P hwP hv2P hy₁P
        hy2_ne_w hv2_ne_y1 hnadj_y2w hy2v2.symm hv2w hy1y2 hwq.symm
        hdeg_y2 hdeg_w hdeg_v2 hLW_diam
        (fun z hzP => hdomM_u12 z ((hMmem z).mpr (Or.inl hzP)))
        (by have := Finset.card_le_two (a := u₁) (b := u₂); omega)
    -- Extract a P₃ in H = delGraph G P
    have hfailH : ¬ (∀ b : {v : V // v ∉ P}, H.degree b = 2 →
        ∀ a c : {v : V // v ∉ P}, H.Adj b a → H.Adj b c → H.degree a = 2 → H.degree c = 2 → a = c) :=
      fun h => hLWH ⟨hminH, h⟩
    push Not at hfailH
    obtain ⟨b, hdb, a, c, hba, hbc, hda, hdc, hac⟩ := hfailH
    by_cases hb1 : b = y₁'
    · subst hb1
      have hZ1_1 : Z₁.card = 1 := by omega
      have hZ2_1 : Z₂.card = 1 := by omega
      obtain ⟨v₁, hv1Z1⟩ := Finset.card_pos.mp (by omega : 0 < Z₁.card)
      obtain ⟨v₂, hv2Z2⟩ := Finset.card_pos.mp (by omega : 0 < Z₂.card)
      obtain ⟨hy1v1', hv₁M⟩ := Finset.mem_sdiff.mp hv1Z1
      have hv₁P : v₁ ∉ P := fun h => hv₁M ((hMmem v₁).mpr (Or.inl h))
      have hy1v1 : G.Adj y₁ v₁ := (SimpleGraph.mem_neighborFinset _ _ _).mp hy1v1'
      have hv1'_ne_y2' : (⟨v₁, hv₁P⟩ : {v : V // v ∉ P}) ≠ y₂' :=
        fun h => hv₁M (by rw [show v₁ = y₂ from congrArg Subtype.val h]; exact (hMmem y₂).mpr (Or.inr (Or.inr rfl)))
      have hy1_nbr : ∀ z : {v : V // v ∉ P}, H.Adj y₁' z ↔ z = y₂' ∨ z = ⟨v₁, hv₁P⟩ :=
        adj_iff_of_deg_two hdb hv1'_ne_y2'.symm hy1y2 hy1v1
      have hdv1' : H.degree ⟨v₁, hv₁P⟩ = 2 := by
        rcases (hy1_nbr a).mp hba with rfl | rfl
        · rcases (hy1_nbr c).mp hbc with rfl | rfl
          · exact (hac rfl).elim
          · exact hdc
        · exact hda
      have hv1'_ne_y1' : (⟨v₁, hv₁P⟩ : {v : V // v ∉ P}) ≠ y₁' :=
        fun h => hv₁M (by rw [show v₁ = y₁ from congrArg Subtype.val h]; exact (hMmem y₁).mpr (Or.inr (Or.inl rfl)))
      rw [hH_other ⟨v₁, hv₁P⟩ hv1'_ne_y1' hv1'_ne_y2'] at hdv1'
      exact finish_two_exits hZ1_1 hZ2_1 v₁ v₂ hv1Z1 hv2Z2 (Or.inl hdv1')
    · by_cases hb2 : b = y₂'
      · subst hb2
        have hZ2_1 : Z₂.card = 1 := by omega
        obtain ⟨v₂, hv2Z2⟩ := Finset.card_pos.mp (by omega : 0 < Z₂.card)
        obtain ⟨hy2v2', hv₂M⟩ := Finset.mem_sdiff.mp hv2Z2
        have hv₂P : v₂ ∉ P := fun h => hv₂M ((hMmem v₂).mpr (Or.inl h))
        have hy2v2 : G.Adj y₂ v₂ := (SimpleGraph.mem_neighborFinset _ _ _).mp hy2v2'
        have hv2'_ne_y1' : (⟨v₂, hv₂P⟩ : {v : V // v ∉ P}) ≠ y₁' :=
          fun h => hv₂M (by rw [show v₂ = y₁ from congrArg Subtype.val h]; exact (hMmem y₁).mpr (Or.inr (Or.inl rfl)))
        have hy2_nbr : ∀ z : {v : V // v ∉ P}, H.Adj y₂' z ↔ z = y₁' ∨ z = ⟨v₂, hv₂P⟩ :=
          adj_iff_of_deg_two hdb hv2'_ne_y1'.symm hy1y2.symm hy2v2
        have hboth : H.degree y₁' = 2 ∧ H.degree ⟨v₂, hv₂P⟩ = 2 := by
          rcases (hy2_nbr a).mp hba with rfl | rfl
          · rcases (hy2_nbr c).mp hbc with rfl | rfl
            · exact (hac rfl).elim
            · exact ⟨hda, hdc⟩
          · rcases (hy2_nbr c).mp hbc with rfl | rfl
            · exact ⟨hdc, hda⟩
            · exact (hac rfl).elim
        have hZ1_1 : Z₁.card = 1 := by omega
        obtain ⟨v₁, hv1Z1⟩ := Finset.card_pos.mp (by omega : 0 < Z₁.card)
        have hv2'_ne_y2' : (⟨v₂, hv₂P⟩ : {v : V // v ∉ P}) ≠ y₂' :=
          fun h => hv₂M (by rw [show v₂ = y₂ from congrArg Subtype.val h]; exact (hMmem y₂).mpr (Or.inr (Or.inr rfl)))
        have hdv2 : G.degree v₂ = 2 := by
          have := hboth.2; rwa [hH_other ⟨v₂, hv₂P⟩ hv2'_ne_y1' hv2'_ne_y2'] at this
        exact finish_two_exits hZ1_1 hZ2_1 v₁ v₂ hv1Z1 hv2Z2 (Or.inr hdv2)
      · have hbM : b.1 ∉ M := by
          intro hbM
          rcases (hMmem b.1).mp hbM with hP | h1 | h2
          · exact b.2 hP
          · exact hb1 (Subtype.ext h1)
          · exact hb2 (Subtype.ext h2)
        have hdbG : G.degree b.1 = 2 := by rwa [hH_other b hb1 hb2] at hdb
        by_cases hy1_ac : a = y₁' ∨ c = y₁'
        · have hdy1' : H.degree y₁' = 2 := by rcases hy1_ac with rfl | rfl; exact hda; exact hdc
          have hZ1_1 : Z₁.card = 1 := by omega
          have hZ2_1 : Z₂.card = 1 := by omega
          have hbZ1 : b.1 ∈ Z₁ := by
            refine Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr ?_, hbM⟩
            rcases hy1_ac with rfl | rfl; exact hba.symm; exact hbc.symm
          obtain ⟨v₂, hv2Z2⟩ := Finset.card_pos.mp (by omega : 0 < Z₂.card)
          exact finish_two_exits hZ1_1 hZ2_1 b.1 v₂ hbZ1 hv2Z2 (Or.inl hdbG)
        · push Not at hy1_ac
          obtain ⟨ha1, hc1⟩ := hy1_ac
          by_cases ha2 : a = y₂'
          · subst ha2
            have hc2 : c ≠ y₂' := hac.symm
            have hZ2_1 : Z₂.card = 1 := by omega
            have hbZ2 : b.1 ∈ Z₂ :=
              Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hba.symm, hbM⟩
            by_cases hZ1_1 : Z₁.card = 1
            · obtain ⟨v₁, hv1Z1⟩ := Finset.card_pos.mp (by omega : 0 < Z₁.card)
              exact finish_two_exits hZ1_1 hZ2_1 v₁ b.1 hv1Z1 hbZ2 (Or.inr hdbG)
            · have hcM : c.1 ∉ M := by
                intro hcM
                rcases (hMmem c.1).mp hcM with hP | h1 | h2
                · exact c.2 hP
                · exact hc1 (Subtype.ext h1)
                · exact hc2 (Subtype.ext h2)
              have hdcG : G.degree c.1 = 2 := by rwa [hH_other c hc1 hc2] at hdc
              exact finish_diamond (by omega) hZ2_1 b.1 c.1 hbM hcM hba.symm hbc hdbG hdcG
          · by_cases hc2 : c = y₂'
            · subst hc2
              have hZ2_1 : Z₂.card = 1 := by omega
              have hbZ2 : b.1 ∈ Z₂ :=
                Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hbc.symm, hbM⟩
              by_cases hZ1_1 : Z₁.card = 1
              · obtain ⟨v₁, hv1Z1⟩ := Finset.card_pos.mp (by omega : 0 < Z₁.card)
                exact finish_two_exits hZ1_1 hZ2_1 v₁ b.1 hv1Z1 hbZ2 (Or.inr hdbG)
              · have haM : a.1 ∉ M := by
                  intro haM
                  rcases (hMmem a.1).mp haM with hP | h1 | h2
                  · exact a.2 hP
                  · exact ha1 (Subtype.ext h1)
                  · exact ha2 (Subtype.ext h2)
                have hdaG : G.degree a.1 = 2 := by rwa [hH_other a ha1 ha2] at hda
                exact finish_diamond (by omega) hZ2_1 b.1 a.1 hbM haM hbc.symm hba hdbG hdaG
            · have hdaG : G.degree a.1 = 2 := by rwa [hH_other a ha1 ha2] at hda
              have hdcG : G.degree c.1 = 2 := by rwa [hH_other c hc1 hc2] at hdc
              exact (hac (Subtype.ext (hLW.2 b.1 hdbG a.1 c.1 hba hbc hdaG hdcG))).elim
  · -- Subcase 4c: ¬ G.Adj y₁ y₂
    refine lam_wei_lemma6_no_adj_y1y2 hLW hno5 hu12 hy12 hPmem hMcard hMmem hy₁P hy₂P hy1y2
      hu1.symm h12 hu2 hx1_noM hx2_noM hPexit hZ2_pos hZle ?_ ?_ ?_
    · intro hLW'
      refine ⟨P, addEdge (delGraph G P) ⟨y₁, hy₁P⟩ ⟨y₂, hy₂P⟩, inferInstance,
        ⟨u₁, (hPmem u₁).mpr (Or.inl rfl)⟩, hLW'.1, hLW'.2, ?_⟩
      have hle := totalDominationNumber_le_of_fourCycleReduction
        (x₁ := u₁) (x₂ := x₁) (x₃ := x₂) (x₄ := u₂)
        (G' := addEdge (delGraph G P) ⟨y₁, hy₁P⟩ ⟨y₂, hy₂P⟩)
        hu1.symm hu2 hu1u2
        (fun a b hab => by
          rw [addEdge_adj] at hab
          rcases hab with hG | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact Or.inl hG
          · exact Or.inr ⟨hy₁_adj, hy₂_adj⟩
          · exact Or.inr ⟨hy₂_adj, hy₁_adj⟩)
        (hasNoIsolated_of_satisfiesLW hLW')
      omega
    · intro z hzM
      obtain ⟨d, hd, hdz⟩ := hdomM_u12 z hzM
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl <;> exact ⟨d, by simp, hdz⟩
    · intro z hzM
      obtain ⟨d, hd, hdz⟩ := hdomM_u12 z hzM
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl <;> exact ⟨d, by simp, hdz⟩

/-- Lemma 6 Case 5: `u₁ ≠ u₂` and `¬ G.Adj u₁ u₂` (so `A = B = {y₁, y₂}` and `¬ G.Adj y₁ y₂`). -/
lemma lam_wei_lemma6_case5 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hLW : SatisfiesLW G) (hnorem : EdgeMinimalLW G) (hno5 : NoLem5P2 G)
    {u₁ x₁ x₂ u₂ : V}
    (h12 : G.Adj x₁ x₂) (hd1 : G.degree x₁ = 2) (hd2 : G.degree x₂ = 2)
    (hu1 : G.Adj x₁ u₁) (hu1ne : u₁ ≠ x₂) (hu2 : G.Adj x₂ u₂) (hu2ne : u₂ ≠ x₁)
    (hu12 : u₁ ≠ u₂) (hnadj_u12 : ¬ G.Adj u₁ u₂) :
    HasLWReduction G := by
  let P : Finset V := {u₁, x₁, x₂, u₂}
  let A : Finset V := (G.neighborFinset u₁) \ P
  let B : Finset V := (G.neighborFinset u₂) \ P
  let S : Finset V := A ∪ B
  have hdu1 : 3 ≤ G.degree u₁ := deg_ge_three_of_adj_p2 hLW h12 hd1 hd2 hu1 hu1ne
  have hdu2 : 3 ≤ G.degree u₂ := deg_ge_three_of_adj_p2 hLW h12.symm hd2 hd1 hu2 hu2ne
  have hx12_ne : x₁ ≠ x₂ := G.ne_of_adj h12
  have hu1x1_ne : u₁ ≠ x₁ := (G.ne_of_adj hu1).symm
  have hu2x2_ne : u₂ ≠ x₂ := (G.ne_of_adj hu2).symm
  have hx1_nbr : ∀ z : V, G.Adj x₁ z ↔ z = x₂ ∨ z = u₁ := adj_iff_of_deg_two hd1 hu1ne.symm h12 hu1
  have hx2_nbr : ∀ z : V, G.Adj x₂ z ↔ z = x₁ ∨ z = u₂ := adj_iff_of_deg_two hd2 hu2ne.symm h12.symm hu2
  have hx1_noM : ∀ z : V, G.Adj x₁ z → z ∈ P := by
    intro z hz; rcases (hx1_nbr z).mp hz with rfl | rfl <;> simp [P]
  have hx2_noM : ∀ z : V, G.Adj x₂ z → z ∈ P := by
    intro z hz; rcases (hx2_nbr z).mp hz with rfl | rfl <;> simp [P]
  have hPmem : ∀ z : V, z ∈ P ↔ z = u₁ ∨ z = x₁ ∨ z = x₂ ∨ z = u₂ := by intro z; simp [P]
  have hPcard : P.card = 4 := by
    simp only [P]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hu2x2_ne.symm]
    · simp [hx12_ne, hu2ne.symm]
    · simp [hu1x1_ne, hu1ne, hu12]
  have hA_eq : A = (G.neighborFinset u₁).erase x₁ := by
    ext z
    simp only [A, Finset.mem_sdiff, Finset.mem_erase, SimpleGraph.mem_neighborFinset, P,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · rintro ⟨h, _, hx1, _, _⟩; exact ⟨hx1, h⟩
    · rintro ⟨hx1, h⟩
      refine ⟨h, (G.ne_of_adj h).symm, hx1, ?_, fun heq => hnadj_u12 (heq ▸ h)⟩
      intro heq; subst heq
      rcases (hx2_nbr u₁).mp h.symm with h1 | h2
      · exact hu1x1_ne h1
      · exact hu12 h2
  have hB_eq : B = (G.neighborFinset u₂).erase x₂ := by
    ext z
    simp only [B, Finset.mem_sdiff, Finset.mem_erase, SimpleGraph.mem_neighborFinset, P,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · rintro ⟨h, _, _, hx2, _⟩; exact ⟨hx2, h⟩
    · rintro ⟨hx2, h⟩
      refine ⟨h, fun heq => hnadj_u12 (heq ▸ h).symm, ?_, hx2, (G.ne_of_adj h).symm⟩
      intro heq; subst heq
      rcases (hx1_nbr u₂).mp h.symm with h1 | h2
      · exact hu2x2_ne h1
      · exact hu12 h2.symm
  have hA_ge2 : 2 ≤ A.card := by
    rw [hA_eq, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr hu1.symm),
      SimpleGraph.card_neighborFinset_eq_degree]; omega
  have hB_ge2 : 2 ≤ B.card := by
    rw [hB_eq, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr hu2.symm),
      SimpleGraph.card_neighborFinset_eq_degree]; omega
  have hS_eq : S = (G.neighborFinset u₁ ∪ G.neighborFinset u₂) \ P := by
    ext z; simp only [S, A, B, Finset.mem_union, Finset.mem_sdiff]; tauto
  have hS_le2 : S.card ≤ 2 := by
    rw [hS_eq]; exact hno5 x₁ x₂ u₁ u₂ h12 hd1 hd2 hu1 hu1ne hu2 hu2ne
  have hAS : A = S := Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
  have hBS : B = S := Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)
  have hScard2 : S.card = 2 := by rw [← hAS]; have := hS_le2; rw [← hAS] at this; omega
  obtain ⟨y₁, y₂, hy12, hSpair⟩ := Finset.card_eq_two.mp hScard2
  have hy₁A : y₁ ∈ A := by rw [hAS, hSpair]; simp
  have hy₂A : y₂ ∈ A := by rw [hAS, hSpair]; simp
  have hy₁B : y₁ ∈ B := by rw [hBS, hSpair]; simp
  have hy₂B : y₂ ∈ B := by rw [hBS, hSpair]; simp
  have hu1y1 : G.Adj u₁ y₁ := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp hy₁A).1
  have hu1y2 : G.Adj u₁ y₂ := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp hy₂A).1
  have hu2y1 : G.Adj u₂ y₁ := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp hy₁B).1
  have hu2y2 : G.Adj u₂ y₂ := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp hy₂B).1
  have hy₁P : y₁ ∉ P := (Finset.mem_sdiff.mp hy₁A).2
  have hy₂P : y₂ ∉ P := (Finset.mem_sdiff.mp hy₂A).2
  -- First prove ¬ G.Adj y₁ y₂ using hnorem_edge_dichotomy!
  have hnadj_y12 : ¬ G.Adj y₁ y₂ := by
    intro hy1y2
    have hsub1 : ({u₁, u₂, y₂} : Finset V) ⊆ G.neighborFinset y₁ := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [SimpleGraph.mem_neighborFinset]
      rcases hz with rfl | rfl | rfl
      · exact hu1y1.symm
      · exact hu2y1.symm
      · exact hy1y2
    have hsub2 : ({u₁, u₂, y₁} : Finset V) ⊆ G.neighborFinset y₂ := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [SimpleGraph.mem_neighborFinset]
      rcases hz with rfl | rfl | rfl
      · exact hu1y2.symm
      · exact hu2y2.symm
      · exact hy1y2.symm
    have hu1_ne_y1 : u₁ ≠ y₁ := fun h => hy₁P (h ▸ (hPmem u₁).mpr (Or.inl rfl))
    have hu2_ne_y1 : u₂ ≠ y₁ := fun h => hy₁P (h ▸ (hPmem u₂).mpr (Or.inr (Or.inr (Or.inr rfl))))
    have hu1_ne_y2 : u₁ ≠ y₂ := fun h => hy₂P (h ▸ (hPmem u₁).mpr (Or.inl rfl))
    have hu2_ne_y2 : u₂ ≠ y₂ := fun h => hy₂P (h ▸ (hPmem u₂).mpr (Or.inr (Or.inr (Or.inr rfl))))
    have h3_1 : ({u₁, u₂, y₂} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hu2_ne_y2]
      simp [hu12, hu1_ne_y2]
    have h3_2 : ({u₁, u₂, y₁} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hu2_ne_y1]
      simp [hu12, hu1_ne_y1]
    have hdy1 : 3 ≤ G.degree y₁ := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← h3_1]; exact Finset.card_le_card hsub1
    have hdy2 : 3 ≤ G.degree y₂ := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← h3_2]; exact Finset.card_le_card hsub2
    have hno_deg2_y1 : G.degree y₁ = 3 → ∀ w : V, w ≠ y₂ → G.Adj y₁ w → G.degree w = 2 → False := by
      intro h3 w hwy2 hy1w hdw
      have heq : G.neighborFinset y₁ = {u₁, u₂, y₂} :=
        (Finset.eq_of_subset_of_card_le hsub1 (by rw [SimpleGraph.card_neighborFinset_eq_degree, h3, h3_1])).symm
      have hwmem : w ∈ ({u₁, u₂, y₂} : Finset V) := heq ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr hy1w
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwmem
      rcases hwmem with rfl | rfl | rfl <;> omega
    have hno_deg2_y2 : G.degree y₂ = 3 → ∀ w : V, w ≠ y₁ → G.Adj y₂ w → G.degree w = 2 → False := by
      intro h3 w hwy1 hy2w hdw
      have heq : G.neighborFinset y₂ = {u₁, u₂, y₁} :=
        (Finset.eq_of_subset_of_card_le hsub2 (by rw [SimpleGraph.card_neighborFinset_eq_degree, h3, h3_2])).symm
      have hwmem : w ∈ ({u₁, u₂, y₁} : Finset V) := heq ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr hy2w
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwmem
      rcases hwmem with rfl | rfl | rfl <;> omega
    rcases hnorem_edge_dichotomy hLW hnorem hy1y2 hdy1 hdy2 with
      ⟨h3, a, _, _, hne, _, ha, _, hda, _⟩ |
      ⟨h3, a, _, _, hne, _, ha, _, hda, _⟩ |
      ⟨h3, _, w, hdw, hwy1, hwy2⟩ |
      ⟨h3, w, _, _, hwy2, _, _, hy1w, _, hdw, _⟩ |
      ⟨h3, w, _, hwy1, _, _, _, hy2w, _, hdw, _⟩
    · exact hno_deg2_y1 h3 a hne ha hda
    · exact hno_deg2_y2 h3 a hne ha hda
    · exact hno_deg2_y1 h3 w (G.ne_of_adj hwy2) hwy1.symm hdw
    · exact hno_deg2_y1 h3 w hwy2 hy1w hdw
    · exact hno_deg2_y2 h3 w hwy1 hy2w hdw
  -- Symmetric helper assuming Z₂.card ≤ Z₁.card
  have solve_ordered : ∀ (a₁ a₂ : V), a₁ ≠ a₂ →
      a₁ ∉ P → a₂ ∉ P → G.Adj u₁ a₁ → G.Adj u₁ a₂ → G.Adj u₂ a₁ → G.Adj u₂ a₂ →
      ¬ G.Adj a₁ a₂ → S = {a₁, a₂} →
      ((G.neighborFinset a₂) \ (P ∪ {a₁, a₂})).card ≤
      ((G.neighborFinset a₁) \ (P ∪ {a₁, a₂})).card →
      HasLWReduction G := by
    intro a₁ a₂ ha12 ha₁P ha₂P hu1a1 hu1a2 hu2a1 hu2a2 hnadj_a12 hSa hZle
    let M : Finset V := P ∪ {a₁, a₂}
    let Z₁ : Finset V := (G.neighborFinset a₁) \ M
    let Z₂ : Finset V := (G.neighborFinset a₂) \ M
    have hMmem : ∀ z : V, z ∈ M ↔ z ∈ P ∨ z = a₁ ∨ z = a₂ := by
      intro z; simp only [M, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    have hMmem6 : ∀ z : V, z ∈ M ↔ z = u₁ ∨ z = x₁ ∨ z = x₂ ∨ z = u₂ ∨ z = a₁ ∨ z = a₂ := by
      intro z; rw [hMmem, hPmem, or_assoc, or_assoc, or_assoc]
    have hMcard : M.card = 6 := by
      have hdisj : Disjoint P {a₁, a₂} := by
        rw [Finset.disjoint_right]
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl; exact ha₁P; exact ha₂P
      rw [Finset.card_union_of_disjoint hdisj, hPcard, Finset.card_pair ha12]
    have hPexit : ∀ z ∈ P, ∀ t : V, t ∉ P → G.Adj z t → t = a₁ ∨ t = a₂ := by
      intro z hzP t htP hzt
      rcases (hPmem z).mp hzP with rfl | rfl | rfl | rfl
      · have htS : t ∈ S := by
          rw [hS_eq]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ ((SimpleGraph.mem_neighborFinset _ _ _).mpr hzt), htP⟩
        rw [hSa] at htS; simpa using htS
      · exact (htP (hx1_noM t hzt)).elim
      · exact (htP (hx2_noM t hzt)).elim
      · have htS : t ∈ S := by
          rw [hS_eq]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ ((SimpleGraph.mem_neighborFinset _ _ _).mpr hzt), htP⟩
        rw [hSa] at htS; simpa using htS
    have hdomM1 : ∀ z ∈ M, ∃ d ∈ ({u₁, u₂, a₁} : Finset V), G.Adj d z := by
      intro z hz
      rcases (hMmem6 z).mp hz with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨a₁, by simp, hu1a1.symm⟩
      · exact ⟨u₁, by simp, hu1.symm⟩
      · exact ⟨u₂, by simp, hu2.symm⟩
      · exact ⟨a₁, by simp, hu2a1.symm⟩
      · exact ⟨u₁, by simp, hu1a1⟩
      · exact ⟨u₁, by simp, hu1a2⟩
    have hdomM2 : ∀ z ∈ M, ∃ d ∈ ({u₁, u₂, a₂} : Finset V), G.Adj d z := by
      intro z hz
      rcases (hMmem6 z).mp hz with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨a₂, by simp, hu1a2.symm⟩
      · exact ⟨u₁, by simp, hu1.symm⟩
      · exact ⟨u₂, by simp, hu2.symm⟩
      · exact ⟨a₂, by simp, hu2a2.symm⟩
      · exact ⟨u₁, by simp, hu1a1⟩
      · exact ⟨u₁, by simp, hu1a2⟩
    have hcardD1 : ({u₁, u₂, a₁} : Finset V).card ≤ 3 := by
      calc ({u₁, u₂, a₁} : Finset V).card ≤ ({u₂, a₁} : Finset V).card + 1 := Finset.card_insert_le _ _
        _ ≤ 3 := by have := Finset.card_le_two (a := u₂) (b := a₁); omega
    change Z₂.card ≤ Z₁.card at hZle
    -- Subcase 5a: Z₁.card = 0 ⇒ M closed, D₀ = {u₁, u₂, a₁}
    by_cases hZ1_0 : Z₁.card = 0
    · have hZ2_0 : Z₂.card = 0 := by omega
      refine reduce_of_closed hLW (Q := M) (D₀ := {u₁, u₂, a₁})
        ⟨u₁, (hMmem6 u₁).mpr (Or.inl rfl)⟩ ?_ hdomM1 (by omega)
      intro z hzM w hzw
      by_contra hwM
      rcases (hMmem z).mp hzM with hzP | rfl | rfl
      · rcases hPexit z hzP w (fun h => hwM ((hMmem w).mpr (Or.inl h))) hzw with rfl | rfl
        · exact hwM ((hMmem w).mpr (Or.inr (Or.inl rfl)))
        · exact hwM ((hMmem w).mpr (Or.inr (Or.inr rfl)))
      · have := Finset.card_pos.mpr ⟨w, Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hzw, hwM⟩⟩
        change 0 < Z₁.card at this; omega
      · have := Finset.card_pos.mpr ⟨w, Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hzw, hwM⟩⟩
        change 0 < Z₂.card at this; omega
    -- Subcase 5b: Z₂.card = 0 ⇒ single port a₁ on M, D₀ = {u₁, u₂, a₁}
    by_cases hZ2_0 : Z₂.card = 0
    · refine reduce_of_port_block hLW hnorem hno5 (Q₀ := M) (D₀ := {u₁, u₂, a₁}) (y := a₁) (u := u₁)
        ((hMmem a₁).mpr (Or.inr (Or.inl rfl))) ((hMmem6 u₁).mpr (Or.inl rfl)) hu1a1.symm ?_ ?_ (by omega)
      · intro z hzM w hwM hzw
        rcases (hMmem z).mp hzM with hzP | rfl | rfl
        · rcases hPexit z hzP w (fun h => hwM ((hMmem w).mpr (Or.inl h))) hzw with rfl | rfl
          · exact (hwM ((hMmem w).mpr (Or.inr (Or.inl rfl)))).elim
          · exact (hwM ((hMmem w).mpr (Or.inr (Or.inr rfl)))).elim
        · rfl
        · have := Finset.card_pos.mpr ⟨w, Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hzw, hwM⟩⟩
          change 0 < Z₂.card at this; omega
      · intro z hz
        rcases hz with hzM | ha1z
        · exact hdomM1 z hzM
        · exact ⟨a₁, by simp, ha1z⟩
    -- Subcase 5c: 1 ≤ Z₂.card ≤ Z₁.card ⇒ shared helper with Lemma 4(i)
    refine lam_wei_lemma6_no_adj_y1y2 hLW hno5 hu12 ha12 hPmem hMcard hMmem ha₁P ha₂P hnadj_a12
      hu1.symm h12 hu2 hx1_noM hx2_noM hPexit (by change 1 ≤ Z₂.card; omega) hZle ?_ hdomM1 hdomM2
    intro hLW'
    refine ⟨P, addEdge (delGraph G P) ⟨a₁, ha₁P⟩ ⟨a₂, ha₂P⟩, inferInstance,
      ⟨u₁, (hPmem u₁).mpr (Or.inl rfl)⟩, hLW'.1, hLW'.2, ?_⟩
    have hle := totalDominationNumber_le_of_fourPathReduction
      (x₁ := u₁) (x₂ := x₁) (x₃ := x₂) (x₄ := u₂)
      (G' := addEdge (delGraph G P) ⟨a₁, ha₁P⟩ ⟨a₂, ha₂P⟩)
      hu1.symm h12 hu2
      (fun a b hab => (addEdge_adj _ _ _ _ _).mpr (Or.inl hab))
      (fun a b hab => by
        rw [addEdge_adj] at hab
        rcases hab with hG | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact Or.inl hG
        · exact Or.inr (Or.inl ⟨hu1a1, hu2a2⟩)
        · exact Or.inr (Or.inr ⟨hu2a2, hu1a1⟩))
      (hasNoIsolated_of_satisfiesLW hLW')
    omega
  by_cases hle : ((G.neighborFinset y₂) \ (P ∪ {y₁, y₂})).card ≤
                 ((G.neighborFinset y₁) \ (P ∪ {y₁, y₂})).card
  · exact solve_ordered y₁ y₂ hy12 hy₁P hy₂P hu1y1 hu1y2 hu2y1 hu2y2 hnadj_y12 hSpair hle
  · have hswap : ({y₁, y₂} : Finset V) = {y₂, y₁} := Finset.pair_comm y₁ y₂
    exact solve_ordered y₂ y₁ hy12.symm hy₂P hy₁P hu1y2 hu1y1 hu2y2 hu2y1
      (fun h => hnadj_y12 h.symm) (hSpair.trans hswap) (by rw [← hswap]; omega)

/-- **Lam–Wei Lemma 6 (`lam_wei_lemma6`):**
Every edge-minimal graph `G` satisfying Condition (1) (`SatisfiesLW`) that contains an adjacent
pair of degree-2 vertices admits a nonempty vertex subset `Q` and a graph `G'` on `{v // v ∉ Q}`
satisfying Condition (1) with `2 * γ_t(G) ≤ 2 * γ_t(G') + |Q|`. -/
theorem lam_wei_lemma6 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : ∀ v : V, 2 ≤ G.degree v)
    (hnoP3 : ∀ v : V, G.degree v = 2 →
      ∀ u w : V, G.Adj v u → G.Adj v w → G.degree u = 2 → G.degree w = 2 → u = w)
    (hnorem : ∀ u v : V, G.Adj u v →
      ¬ ((∀ w : V, 2 ≤ (G.deleteEdges {s(u, v)}).degree w) ∧
         (∀ w : V, (G.deleteEdges {s(u, v)}).degree w = 2 →
           ∀ a b : V, (G.deleteEdges {s(u, v)}).Adj w a → (G.deleteEdges {s(u, v)}).Adj w b →
             (G.deleteEdges {s(u, v)}).degree a = 2 → (G.deleteEdges {s(u, v)}).degree b = 2 → a = b)))
    (hp2 : ∃ x₁ x₂ : V, G.Adj x₁ x₂ ∧ G.degree x₁ = 2 ∧ G.degree x₂ = 2) :
    ∃ (Q : Finset V) (G' : SimpleGraph {v : V // v ∉ Q}) (_ : DecidableRel G'.Adj),
      Q.Nonempty ∧
      (∀ v, 2 ≤ G'.degree v) ∧
      (∀ v, G'.degree v = 2 →
        ∀ u w, G'.Adj v u → G'.Adj v w → G'.degree u = 2 → G'.degree w = 2 → u = w) ∧
      2 * totalDominationNumber G ≤ 2 * totalDominationNumber G' + Q.card := by
  have hLW : SatisfiesLW G := ⟨hmin, hnoP3⟩
  have hEM : EdgeMinimalLW G := hnorem
  -- If any P₂ has |S| ≥ 3, dispatch directly to Lam–Wei Lemma 5!
  by_cases hno5 : NoLem5P2 G
  · obtain ⟨x₁, x₂, h12, hd1, hd2⟩ := hp2
    obtain ⟨u₁, hu1, hu1ne⟩ := exists_other_neighbor_of_deg_ge_two (a := x₂) (by omega : 2 ≤ G.degree x₁)
    obtain ⟨u₂, hu2, hu2ne⟩ := exists_other_neighbor_of_deg_ge_two (a := x₁) (by omega : 2 ≤ G.degree x₂)
    have hdu1 : 3 ≤ G.degree u₁ := deg_ge_three_of_adj_p2 hLW h12 hd1 hd2 hu1 hu1ne
    have hdu2 : 3 ≤ G.degree u₂ := deg_ge_three_of_adj_p2 hLW h12.symm hd2 hd1 hu2 hu2ne
    have hx12_ne : x₁ ≠ x₂ := G.ne_of_adj h12
    have hu1x1_ne : u₁ ≠ x₁ := (G.ne_of_adj hu1).symm
    have hu2x2_ne : u₂ ≠ x₂ := (G.ne_of_adj hu2).symm
    have hx1_nbr : ∀ z : V, G.Adj x₁ z ↔ z = x₂ ∨ z = u₁ := adj_iff_of_deg_two hd1 hu1ne.symm h12 hu1
    have hx2_nbr : ∀ z : V, G.Adj x₂ z ↔ z = x₁ ∨ z = u₂ := adj_iff_of_deg_two hd2 hu2ne.symm h12.symm hu2
    let P : Finset V := {u₁, x₁, x₂, u₂}
    let S : Finset V := (G.neighborFinset u₁ ∪ G.neighborFinset u₂) \ P
    have hS_le2 : S.card ≤ 2 := hno5 x₁ x₂ u₁ u₂ h12 hd1 hd2 hu1 hu1ne hu2 hu2ne
    -- Split on u₁ = u₂ vs u₁ ≠ u₂
    by_cases hu12 : u₁ = u₂
    · subst hu12
      have hP3 : P = {u₁, x₁, x₂} := by
        ext z; simp only [P, Finset.mem_insert, Finset.mem_singleton]; tauto
      have hS_eq : S = ((G.neighborFinset u₁).erase x₁).erase x₂ := by
        ext z
        simp only [S, hP3, Finset.union_idempotent, Finset.mem_sdiff, Finset.mem_erase,
          SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, not_or]
        constructor
        · rintro ⟨h, _, hx1, hx2⟩; exact ⟨hx2, hx1, h⟩
        · rintro ⟨hx2, hx1, h⟩; exact ⟨h, (G.ne_of_adj h).symm, hx1, hx2⟩
      have hS_ge1 : 1 ≤ S.card := by
        have hx1_in : x₁ ∈ G.neighborFinset u₁ := (SimpleGraph.mem_neighborFinset _ _ _).mpr hu1.symm
        have hx2_in : x₂ ∈ (G.neighborFinset u₁).erase x₁ :=
          Finset.mem_erase.mpr ⟨hx12_ne.symm, (SimpleGraph.mem_neighborFinset _ _ _).mpr hu2.symm⟩
        rw [hS_eq, Finset.card_erase_of_mem hx2_in, Finset.card_erase_of_mem hx1_in,
          SimpleGraph.card_neighborFinset_eq_degree]
        omega
      by_cases hS1 : S.card = 1
      · -- Case 1: u₁ = u₂, S = {y} ⇒ reduce_of_port_block on M = {u₁, x₁, x₂, y}
        obtain ⟨y, hSy⟩ := Finset.card_eq_one.mp hS1
        have hyS : y ∈ S := by rw [hSy]; simp
        have hyP3 : y ∉ ({u₁, x₁, x₂} : Finset V) := by
          have := (Finset.mem_sdiff.mp hyS).2; rwa [hP3] at this
        have hu1y : G.Adj u₁ y := by
          have := (Finset.mem_sdiff.mp hyS).1
          simpa [SimpleGraph.mem_neighborFinset] using this
        have hu1_nbr : ∀ z : V, G.Adj u₁ z → z = x₁ ∨ z = x₂ ∨ z = y := by
          intro z hz
          by_cases hzP : z ∈ ({u₁, x₁, x₂} : Finset V)
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hzP
            rcases hzP with rfl | rfl | rfl
            · exact (G.loopless.irrefl z hz).elim
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
          · have hzS : z ∈ S := Finset.mem_sdiff.mpr
              ⟨Finset.mem_union_left _ ((SimpleGraph.mem_neighborFinset _ _ _).mpr hz), by rwa [hP3]⟩
            rw [hSy] at hzS
            exact Or.inr (Or.inr (Finset.mem_singleton.mp hzS))
        let M : Finset V := {u₁, x₁, x₂, y}
        have hM4 : M.card = 4 := by
          have hy_ne : y ≠ u₁ ∧ y ≠ x₁ ∧ y ≠ x₂ := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hyP3; exact hyP3
          simp only [M]
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hy_ne.2.2.symm]
          · simp [hx12_ne, hy_ne.2.1.symm]
          · simp [hu1x1_ne, hu1ne, hy_ne.1.symm]
        refine reduce_of_port_block hLW hEM hno5 (Q₀ := M) (D₀ := {u₁, y}) (y := y) (u := u₁)
          (by simp [M]) (by simp [M]) hu1y.symm ?_ ?_ ?_
        · intro z hzM w hwM hzw
          simp only [M, Finset.mem_insert, Finset.mem_singleton] at hzM
          rcases hzM with rfl | rfl | rfl | rfl
          · rcases hu1_nbr w hzw with rfl | rfl | rfl <;> exact (hwM (by simp [M])).elim
          · rcases (hx1_nbr w).mp hzw with rfl | rfl <;> exact (hwM (by simp [M])).elim
          · rcases (hx2_nbr w).mp hzw with rfl | rfl <;> exact (hwM (by simp [M])).elim
          · rfl
        · intro z hz
          rcases hz with hzM | hyz
          · simp only [M, Finset.mem_insert, Finset.mem_singleton] at hzM
            rcases hzM with rfl | rfl | rfl | rfl
            · exact ⟨y, by simp, hu1y.symm⟩
            · exact ⟨u₁, by simp, hu1.symm⟩
            · exact ⟨u₁, by simp, hu2.symm⟩
            · exact ⟨u₁, by simp, hu1y⟩
          · exact ⟨y, by simp, hyz⟩
        · have := Finset.card_le_two (a := u₁) (b := y); omega
      · -- Case 2: u₁ = u₂, S.card = 2
        have hS2 : S.card = 2 := by omega
        obtain ⟨y₁, y₂, hy12, hSpair⟩ := Finset.card_eq_two.mp hS2
        have hy₁S : y₁ ∈ S := by rw [hSpair]; simp
        have hy₂S : y₂ ∈ S := by rw [hSpair]; simp
        have hy₁P3 : y₁ ∉ ({u₁, x₁, x₂} : Finset V) := by have := (Finset.mem_sdiff.mp hy₁S).2; rwa [hP3] at this
        have hy₂P3 : y₂ ∉ ({u₁, x₁, x₂} : Finset V) := by have := (Finset.mem_sdiff.mp hy₂S).2; rwa [hP3] at this
        have hu1y1 : G.Adj u₁ y₁ := by simpa [SimpleGraph.mem_neighborFinset] using (Finset.mem_sdiff.mp hy₁S).1
        have hu1y2 : G.Adj u₁ y₂ := by simpa [SimpleGraph.mem_neighborFinset] using (Finset.mem_sdiff.mp hy₂S).1
        have hu1_nbr : ∀ z : V, G.Adj u₁ z ↔ z = x₁ ∨ z = x₂ ∨ z = y₁ ∨ z = y₂ := by
          intro z
          constructor
          · intro hz
            by_cases hzP : z ∈ ({u₁, x₁, x₂} : Finset V)
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hzP
              rcases hzP with rfl | rfl | rfl
              · exact (G.loopless.irrefl z hz).elim
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
            · have hzS : z ∈ S := Finset.mem_sdiff.mpr
                ⟨Finset.mem_union_left _ ((SimpleGraph.mem_neighborFinset _ _ _).mpr hz), by rwa [hP3]⟩
              rw [hSpair] at hzS
              simp only [Finset.mem_insert, Finset.mem_singleton] at hzS
              exact Or.inr (Or.inr hzS)
          · rintro (rfl | rfl | rfl | rfl)
            · exact hu1.symm
            · exact hu2.symm
            · exact hu1y1
            · exact hu1y2
        exact lam_wei_lemma6_case2 hLW hEM hno5 h12 hd1 hd2 hu1 hu1ne hu2 hy12 hy₁P3 hy₂P3 hu1_nbr
    · -- Now u₁ ≠ u₂! Split on G.Adj u₁ u₂ vs ¬ G.Adj u₁ u₂
      by_cases hu1u2 : G.Adj u₁ u₂
      · -- Show 1 ≤ S.card since u₁'s only neighbors in P are x₁ and u₂
        have hS_ge1 : 1 ≤ S.card := by
          have hsub : ((G.neighborFinset u₁).erase x₁).erase u₂ ⊆ S := by
            intro z hz
            simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hz
            obtain ⟨hzu2, hzx1, hu1z⟩ := hz
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ ((SimpleGraph.mem_neighborFinset _ _ _).mpr hu1z), ?_⟩
            simp only [P, Finset.mem_insert, Finset.mem_singleton, not_or]
            refine ⟨(G.ne_of_adj hu1z).symm, hzx1, ?_, hzu2⟩
            intro rfl
            rcases (hx2_nbr u₁).mp hu1z.symm with h1 | h2
            · exact hu1x1_ne h1
            · exact hu12 h2
          have h1 : x₁ ∈ G.neighborFinset u₁ := (SimpleGraph.mem_neighborFinset _ _ _).mpr hu1.symm
          have h2 : u₂ ∈ (G.neighborFinset u₁).erase x₁ :=
            Finset.mem_erase.mpr ⟨hu2ne, (SimpleGraph.mem_neighborFinset _ _ _).mpr hu1u2⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1,
            SimpleGraph.card_neighborFinset_eq_degree] at hle
          omega
        by_cases hS1 : S.card = 1
        · -- Case 3: u₁ ≠ u₂, G.Adj u₁ u₂, S = {y} ⇒ reduce_of_single_exit_block on P
          obtain ⟨y, hSy⟩ := Finset.card_eq_one.mp hS1
          have hyS : y ∈ S := by rw [hSy]; simp
          obtain ⟨hyN, hyP⟩ := Finset.mem_sdiff.mp hyS
          have hy_adj : G.Adj u₁ y ∨ G.Adj u₂ y := by
            simpa [Finset.mem_union, SimpleGraph.mem_neighborFinset] using hyN
          have hPcard : P.card = 4 := by
            simp only [P]
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hu2x2_ne.symm]
            · simp [hx12_ne, hu2ne.symm]
            · simp [hu1x1_ne, hu1ne, hu12]
          refine reduce_of_single_exit_block hLW hno5 (Q₀ := P) (D₀ := {u₁, u₂}) (v := y)
            ⟨u₁, by simp [P]⟩ hyP ?_ ?_ ?_ ?_
          · intro z hzP w hwP hzw
            simp only [P, Finset.mem_insert, Finset.mem_singleton] at hzP
            rcases hzP with rfl | rfl | rfl | rfl
            · have hwS : w ∈ S := Finset.mem_sdiff.mpr
                ⟨Finset.mem_union_left _ ((SimpleGraph.mem_neighborFinset _ _ _).mpr hzw), hwP⟩
              rw [hSy] at hwS; exact Finset.mem_singleton.mp hwS
            · rcases (hx1_nbr w).mp hzw with rfl | rfl <;> exact (hwP (by simp [P])).elim
            · rcases (hx2_nbr w).mp hzw with rfl | rfl <;> exact (hwP (by simp [P])).elim
            · have hwS : w ∈ S := Finset.mem_sdiff.mpr
                ⟨Finset.mem_union_right _ ((SimpleGraph.mem_neighborFinset _ _ _).mpr hzw), hwP⟩
              rw [hSy] at hwS; exact Finset.mem_singleton.mp hwS
          · rcases hy_adj with h | h
            · exact ⟨u₁, by simp [P], h.symm⟩
            · exact ⟨u₂, by simp [P], h.symm⟩
          · intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hzP
            · rcases hy_adj with h | h
              · exact ⟨u₁, by simp, h⟩
              · exact ⟨u₂, by simp, h⟩
            · simp only [P, Finset.mem_insert, Finset.mem_singleton] at hzP
              rcases hzP with rfl | rfl | rfl | rfl
              · exact ⟨u₂, by simp, hu1u2.symm⟩
              · exact ⟨u₁, by simp, hu1.symm⟩
              · exact ⟨u₂, by simp, hu2.symm⟩
              · exact ⟨u₁, by simp, hu1u2⟩
          · have := Finset.card_le_two (a := u₁) (b := u₂); omega
        · -- Case 4: u₁ ≠ u₂, G.Adj u₁ u₂, S.card = 2
          have hS2 : S.card = 2 := by omega
          obtain ⟨y₁, y₂, hy12, hSpair⟩ := Finset.card_eq_two.mp hS2
          by_cases hle : ((G.neighborFinset y₂) \ (P ∪ {y₁, y₂})).card ≤
                         ((G.neighborFinset y₁) \ (P ∪ {y₁, y₂})).card
          · exact lam_wei_lemma6_case4 hLW hEM hno5 h12 hd1 hd2 hu1 hu1ne hu2 hu2ne hu12 hu1u2
              hy12 hSpair hle
          · have hswap : ({y₁, y₂} : Finset V) = {y₂, y₁} := Finset.pair_comm y₁ y₂
            dsimp only [P] at hle
            exact lam_wei_lemma6_case4 hLW hEM hno5 h12 hd1 hd2 hu1 hu1ne hu2 hu2ne hu12 hu1u2
              hy12.symm (hSpair.trans hswap) (by rw [← hswap]; omega)
      · -- Case 5: u₁ ≠ u₂, ¬ G.Adj u₁ u₂
        exact lam_wei_lemma6_case5 hLW hEM hno5 h12 hd1 hd2 hu1 hu1ne hu2 hu2ne hu12 hu1u2
  · -- ¬ NoLem5P2 G ⇒ directly apply lam_wei_lemma5!
    unfold NoLem5P2 at hno5
    push Not at hno5
    obtain ⟨x₁, x₂, u₁, u₂, h12, hd1, hd2, hu1, hu1ne, hu2, hu2ne, hS⟩ := hno5
    exact lam_wei_lemma5 hLW h12 hd1 hd2 hu1 hu1ne hu2 hu2ne (by omega)
