import Conjectures.Spec
import Conjectures.TotalDomination
import Conjectures.MaxCut
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic

set_option autoImplicit false

open SimpleGraph

/-!
# Section 4: Connected `H` with a Crossing Leaf (`thm:leaf-branch`)

Formalization of Section 4 (`sec:leaf`) of `paper.tex`:
If `H` is a finite, simple, connected, triangle-free graph of order `4k - 1` (`k ≥ 1`)
with three pairwise nonadjacent degree-2 ports and all other vertices cubic, and some
maximum cut of `H` admits a crossing leaf, then `ι₁(H) ≤ k - 1` (parameterized by
Henning–Yeo Theorem 2).
-/

/-! ## 1. General Helper Lemmas -/

/-- Transfer the Henning–Yeo Theorem 2 hypothesis from `Fin n` to an arbitrary finite type. -/
lemma lb_hy_bound_of_fin
    (hHY : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Connected → (∀ v : Fin n, 2 ≤ G.degree v) → (∃ v : Fin n, 3 ≤ G.degree v) →
      (∀ C₁ C₂ : (lowSubgraph G).ConnectedComponent,
        4 ≤ (lowCompVerts G C₁).card → 4 ≤ (lowCompVerts G C₂).card → C₁ = C₂) →
      2 * totalDominationNumber G ≤ n + hyChargedCount G)
    {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj]
    (hconn : G.Connected)
    (hmin : ∀ v : W, 2 ≤ G.degree v)
    (hhigh : ∃ v : W, 3 ≤ G.degree v)
    (hunique4 : ∀ C₁ C₂ : (lowSubgraph G).ConnectedComponent,
      4 ≤ (lowCompVerts G C₁).card → 4 ≤ (lowCompVerts G C₂).card → C₁ = C₂) :
    2 * totalDominationNumber G ≤ Fintype.card W + hyChargedCount G := by
  let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let G' : SimpleGraph (Fin (Fintype.card W)) :=
    { Adj := fun i j => G.Adj (e.symm i) (e.symm j)
      symm := ⟨fun _ _ h => G.symm.symm _ _ h⟩
      loopless := ⟨fun _ h => G.loopless.irrefl _ h⟩ }
  let _ : DecidableRel G'.Adj := fun i j => inferInstanceAs (Decidable (G.Adj (e.symm i) (e.symm j)))
  let iso : G ≃g G' :=
    { toEquiv := e
      map_rel_iff' := fun {a b} => by
        change G.Adj (e.symm (e a)) (e.symm (e b)) ↔ G.Adj a b
        simp }
  have hconn' : G'.Connected := by
    have : Nonempty (Fin (Fintype.card W)) := ⟨e hconn.nonempty.some⟩
    refine ⟨fun i j => ?_⟩
    obtain ⟨p⟩ := hconn.preconnected (e.symm i) (e.symm j)
    have hp : G'.Reachable (iso (e.symm i)) (iso (e.symm j)) := ⟨p.map iso.toHom⟩
    simpa [iso] using hp
  have hmin' : ∀ i : Fin (Fintype.card W), 2 ≤ G'.degree i := by
    intro i
    have hdeg : G'.degree i = G.degree (e.symm i) := by
      have h := iso.degree_eq (e.symm i)
      have he : iso (e.symm i) = i := e.apply_symm_apply i
      rwa [he] at h
    rw [hdeg]
    exact hmin (e.symm i)
  have hhigh' : ∃ i : Fin (Fintype.card W), 3 ≤ G'.degree i := by
    obtain ⟨v, hv⟩ := hhigh
    refine ⟨e v, ?_⟩
    have hdeg : G'.degree (e v) = G.degree v := by
      have := iso.degree_eq v
      simpa [iso] using this
    rw [hdeg]
    exact hv
  have hunique4' : ∀ C₁ C₂ : (lowSubgraph G').ConnectedComponent,
      4 ≤ (lowCompVerts G' C₁).card → 4 ≤ (lowCompVerts G' C₂).card → C₁ = C₂ := by
    intro C₁ C₂ h1 h2
    let eqv := connectedComponentEquivOfIso (lowSubgraphIso iso)
    have hcard_eq : ∀ C : (lowSubgraph G').ConnectedComponent,
        (lowCompVerts G (eqv.symm C)).card = (lowCompVerts G' C).card := by
      intro C
      have h := lowCompVerts_iso iso (eqv.symm C)
      have heq : connectedComponentEquivOfIso (lowSubgraphIso iso) (eqv.symm C) = C :=
        eqv.apply_symm_apply C
      rw [heq] at h
      rw [h, Finset.card_map]
    exact eqv.symm.injective (hunique4 _ _ (by rw [hcard_eq]; exact h1) (by rw [hcard_eq]; exact h2))
  have hbound := hHY (Fintype.card W) G' hconn' hmin' hhigh' hunique4'
  rw [totalDominationNumber_iso iso, hyChargedCount_iso iso]
  exact hbound

lemma two_mul_k12_le_tds_crossing {V : Type*} [Fintype V] [DecidableEq V]
    {X : SimpleGraph V} [DecidableRel X.Adj] {c : V → Bool}
    (hsub : ∀ x, X.degree x ≤ 3) (hmax : IsMaxCut X c)
    (hiso : HasNoIsolated (crossingGraph X c)) :
    2 * k12IsolationNumber X ≤ totalDominationNumber (crossingGraph X c) := by
  obtain ⟨D, hcard, hD⟩ := exists_totalDominationNumber_card_eq hiso
  rw [← hcard]
  exact two_mul_k12IsolationNumber_le_of_tds hsub hmax hD

lemma two_mul_k12_le_tds_leafDeleted {V : Type*} [Fintype V] [DecidableEq V]
    {X : SimpleGraph V} [DecidableRel X.Adj] {c : V → Bool}
    (hdeg : ∀ x, X.degree x = 2 ∨ X.degree x = 3)
    (hports : ∀ p q, X.degree p = 2 → X.degree q = 2 → ¬ X.Adj p q)
    (hmax : IsMaxCut X c)
    (hiso : HasNoIsolated (leafDeletedCrossingGraph X c)) :
    2 * k12IsolationNumber X ≤ totalDominationNumber (leafDeletedCrossingGraph X c) := by
  obtain ⟨D, hcard, hD⟩ := exists_totalDominationNumber_card_eq hiso
  rw [← hcard]
  exact two_mul_k12IsolationNumber_le_of_leafDeleted_tds hdeg hports hmax hD

lemma neighborFinset_eq_pair {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u a b : V}
    (hdeg : G.degree u = 2) (hab : a ≠ b) (ha : G.Adj u a) (hb : G.Adj u b) :
    G.neighborFinset u = {a, b} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rw [SimpleGraph.mem_neighborFinset]
    rcases hw with rfl | rfl <;> assumption
  · rw [Finset.card_pair hab, SimpleGraph.card_neighborFinset_eq_degree, hdeg]

lemma neighborFinset_eq_triple {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u a b c : V}
    (hdeg : G.degree u = 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : G.Adj u a) (hb : G.Adj u b) (hc : G.Adj u c) :
    G.neighborFinset u = {a, b, c} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rw [SimpleGraph.mem_neighborFinset]
    rcases hw with rfl | rfl | rfl <;> assumption
  · rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc,
      SimpleGraph.card_neighborFinset_eq_degree, hdeg]

lemma exists_other_neighbor_deg_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u a : V}
    (hdeg : G.degree u = 2) (ha : G.Adj u a) :
    ∃ b : V, b ≠ a ∧ G.Adj u b ∧ G.neighborFinset u = {a, b} := by
  have hcard : 1 < (G.neighborFinset u).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg]; omega
  obtain ⟨b, hb_mem, hba⟩ := Finset.exists_mem_ne hcard a
  have hb : G.Adj u b := (SimpleGraph.mem_neighborFinset G u b).mp hb_mem
  exact ⟨b, hba, hb, neighborFinset_eq_pair hdeg hba.symm ha hb⟩

lemma exists_third_neighbor_deg_three {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u a b : V}
    (hdeg : G.degree u = 3) (hab : a ≠ b) (ha : G.Adj u a) (hb : G.Adj u b) :
    ∃ c : V, c ≠ a ∧ c ≠ b ∧ G.Adj u c ∧ G.neighborFinset u = {a, b, c} := by
  have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset u := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rw [SimpleGraph.mem_neighborFinset]
    rcases hw with rfl | rfl <;> assumption
  have hlt : ({a, b} : Finset V).card < (G.neighborFinset u).card := by
    rw [Finset.card_pair hab, SimpleGraph.card_neighborFinset_eq_degree, hdeg]; omega
  obtain ⟨c, hc_mem, hc_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hc : G.Adj u c := (SimpleGraph.mem_neighborFinset G u c).mp hc_mem
  have hca : c ≠ a := fun h => hc_not (by simp [h])
  have hcb : c ≠ b := fun h => hc_not (by simp [h])
  exact ⟨c, hca, hcb, hc, neighborFinset_eq_triple hdeg hab hca.symm hcb.symm ha hb hc⟩

lemma exists_two_other_neighbors_deg_three {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u a : V}
    (hdeg : G.degree u = 3) (ha : G.Adj u a) :
    ∃ b c : V, b ≠ a ∧ c ≠ a ∧ b ≠ c ∧ G.Adj u b ∧ G.Adj u c ∧
      G.neighborFinset u = {a, b, c} := by
  have hcard : 1 < (G.neighborFinset u).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg]; omega
  obtain ⟨b, hb_mem, hba⟩ := Finset.exists_mem_ne hcard a
  have hb : G.Adj u b := (SimpleGraph.mem_neighborFinset G u b).mp hb_mem
  obtain ⟨c, hca, hcb, hc, hN⟩ := exists_third_neighbor_deg_three hdeg hba.symm ha hb
  exact ⟨b, c, hba, hca, hcb.symm, hb, hc, hN⟩

lemma exists_unique_neighbor_deg_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    (hdeg : G.degree u = 1) :
    ∃ a : V, G.Adj u a ∧ G.neighborFinset u = {a} := by
  have hcard : (G.neighborFinset u).card = 1 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg]
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
  have hadj : G.Adj u a := (SimpleGraph.mem_neighborFinset G u a).mp (by rw [ha]; simp)
  exact ⟨a, hadj, ha⟩

lemma lowCompVerts_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {C₁ C₂ : (lowSubgraph G).ConnectedComponent} (hne : C₁ ≠ C₂) :
    Disjoint (lowCompVerts G C₁) (lowCompVerts G C₂) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  obtain ⟨_, hc₁⟩ := (mem_lowCompVerts G C₁ v).mp hv₁
  obtain ⟨_, hc₂⟩ := (mem_lowCompVerts G C₂ v).mp hv₂
  exact hne (hc₁.symm.trans hc₂)

lemma lowCompVerts_eq_of_mem {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {C₁ C₂ : (lowSubgraph G).ConnectedComponent} {v : V}
    (hv₁ : v ∈ lowCompVerts G C₁) (hv₂ : v ∈ lowCompVerts G C₂) :
    C₁ = C₂ := by
  by_contra hne
  exact Finset.disjoint_left.mp (lowCompVerts_disjoint hne) hv₁ hv₂

lemma card_ge_three_of_isChargedLowComp {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {C : (lowSubgraph G).ConnectedComponent} (hC : IsChargedLowComp G C) :
    3 ≤ (lowCompVerts G C).card := by
  have hpos := lowCompVerts_card_pos G C
  unfold IsChargedLowComp at hC
  omega

lemma mem_lowCompVerts_of_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {C : (lowSubgraph G).ConnectedComponent} {u v : V}
    (hu : u ∈ lowCompVerts G C) (huv : G.Adj u v) (hv : G.degree v = 2) :
    v ∈ lowCompVerts G C := by
  obtain ⟨hu_deg, hu_c⟩ := (mem_lowCompVerts G C u).mp hu
  rw [mem_lowCompVerts]
  refine ⟨hv, ?_⟩
  rw [← hu_c]
  exact (SimpleGraph.ConnectedComponent.eq.mpr
    (SimpleGraph.Adj.reachable (show (lowSubgraph G).Adj ⟨u, hu_deg⟩ ⟨v, hv⟩ from huv))).symm

lemma lowCompVerts_subset_of_closed {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {C : (lowSubgraph G).ConnectedComponent} {S : Finset V} {v₀ : V}
    (hv₀ : v₀ ∈ lowCompVerts G C) (hv₀S : v₀ ∈ S)
    (hclosed : ∀ u ∈ S, ∀ w : V, G.Adj u w → G.degree w = 2 → w ∈ S) :
    lowCompVerts G C ⊆ S := by
  intro x hx
  obtain ⟨h0_deg, h0_c⟩ := (mem_lowCompVerts G C v₀).mp hv₀
  obtain ⟨hx_deg, hx_c⟩ := (mem_lowCompVerts G C x).mp hx
  have hreach : (lowSubgraph G).Reachable ⟨v₀, h0_deg⟩ ⟨x, hx_deg⟩ :=
    SimpleGraph.ConnectedComponent.exact (h0_c.trans hx_c.symm)
  obtain ⟨p⟩ := hreach
  suffices h : ∀ {a b : {v : V | G.degree v = 2}} (q : (lowSubgraph G).Walk a b),
      a.1 ∈ S → b.1 ∈ S from h p hv₀S
  intro a b q
  induction q with
  | nil => exact id
  | @cons a' b' _ hadj _ ih => intro ha; exact ih (hclosed a'.1 ha b'.1 hadj b'.2)

lemma lowComp_singleton_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {C : (lowSubgraph G).ConnectedComponent} {x : V}
    (hx : x ∈ lowCompVerts G C)
    (hhi : ∀ w : V, G.Adj x w → G.degree w ≠ 2) :
    lowCompVerts G C = {x} := by
  apply Finset.Subset.antisymm
  · apply lowCompVerts_subset_of_closed hx (Finset.mem_singleton_self x)
    intro u hu w huw hw2
    rw [Finset.mem_singleton.mp hu] at huw
    exact (hhi w huw hw2).elim
  · exact Finset.singleton_subset_iff.mpr hx

lemma lowComp_pair_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {C : (lowSubgraph G).ConnectedComponent} {x y : V}
    (hx : x ∈ lowCompVerts G C) (hxy : G.Adj x y) (hy2 : G.degree y = 2)
    (hx_hi : ∀ w : V, G.Adj x w → w ≠ y → G.degree w ≠ 2)
    (hy_hi : ∀ w : V, G.Adj y w → w ≠ x → G.degree w ≠ 2) :
    lowCompVerts G C = {x, y} := by
  apply Finset.Subset.antisymm
  · apply lowCompVerts_subset_of_closed hx (by simp)
    intro u hu w huw hw2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
    rcases hu with rfl | rfl
    · by_cases hwy : w = y
      · exact Or.inr hwy
      · exact (hx_hi w huw hwy hw2).elim
    · by_cases hwx : w = x
      · exact Or.inl hwx
      · exact (hy_hi w huw hwx hw2).elim
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact hx
    · exact mem_lowCompVerts_of_adj hx hxy hy2

lemma lowComp_four_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {C : (lowSubgraph G).ConnectedComponent} {v₀ v₁ v₂ v₃ u w : V}
    (hv₀ : v₀ ∈ lowCompVerts G C)
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃)
    (hd1 : G.degree v₁ = 2) (hd2 : G.degree v₂ = 2) (hd3 : G.degree v₃ = 2)
    (hN0 : G.neighborFinset v₀ = {u, v₁})
    (hN1 : G.neighborFinset v₁ = {v₀, v₂})
    (hN2 : G.neighborFinset v₂ = {v₁, v₃})
    (hN3 : G.neighborFinset v₃ = {v₂, w})
    (hu : 3 ≤ G.degree u) (hw : 3 ≤ G.degree w) :
    lowCompVerts G C = {v₀, v₁, v₂, v₃} ∧ lowCompExtNeighbors G C = {u, w} := by
  have hverts : lowCompVerts G C = {v₀, v₁, v₂, v₃} := by
    apply Finset.Subset.antisymm
    · apply lowCompVerts_subset_of_closed hv₀ (by simp)
      intro x hx z hxz hz2
      have hzN : z ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset G x z).mpr hxz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · rw [hN0] at hzN; simp only [Finset.mem_insert, Finset.mem_singleton] at hzN
        rcases hzN with hzu | hzv1
        · rw [hzu] at hz2; omega
        · rw [hzv1]; simp
      · rw [hN1] at hzN; simp only [Finset.mem_insert, Finset.mem_singleton] at hzN
        rcases hzN with rfl | rfl <;> simp
      · rw [hN2] at hzN; simp only [Finset.mem_insert, Finset.mem_singleton] at hzN
        rcases hzN with rfl | rfl <;> simp
      · rw [hN3] at hzN; simp only [Finset.mem_insert, Finset.mem_singleton] at hzN
        rcases hzN with hzv2 | hzw
        · rw [hzv2]; simp
        · rw [hzw] at hz2; omega
    · have hv₁ := mem_lowCompVerts_of_adj hv₀ h01 hd1
      have hv₂ := mem_lowCompVerts_of_adj hv₁ h12 hd2
      have hv₃ := mem_lowCompVerts_of_adj hv₂ h23 hd3
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> assumption
  refine ⟨hverts, ?_⟩
  have hd0 : G.degree v₀ = 2 := lowCompVerts_degree_eq_two hv₀
  ext z
  rw [mem_lowCompExtNeighbors, hverts]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hz3, x, hx, hxz⟩
    have hzN : z ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset G x z).mpr hxz
    rcases hx with rfl | rfl | rfl | rfl
    · rw [hN0] at hzN; simp only [Finset.mem_insert, Finset.mem_singleton] at hzN
      rcases hzN with hzu | hzv1
      · exact Or.inl hzu
      · rw [hzv1] at hz3; omega
    · rw [hN1] at hzN; simp only [Finset.mem_insert, Finset.mem_singleton] at hzN
      rcases hzN with h | h <;> rw [h] at hz3 <;> omega
    · rw [hN2] at hzN; simp only [Finset.mem_insert, Finset.mem_singleton] at hzN
      rcases hzN with h | h <;> rw [h] at hz3 <;> omega
    · rw [hN3] at hzN; simp only [Finset.mem_insert, Finset.mem_singleton] at hzN
      rcases hzN with hzv2 | hzw
      · rw [hzv2] at hz3; omega
      · exact Or.inr hzw
  · rintro (hzu | hzw)
    · rw [hzu]
      refine ⟨hu, v₀, Or.inl rfl, (SimpleGraph.mem_neighborFinset G v₀ u).mp (by rw [hN0]; simp)⟩
    · rw [hzw]
      refine ⟨hw, v₃, Or.inr (Or.inr (Or.inr rfl)),
        (SimpleGraph.mem_neighborFinset G v₃ w).mp (by rw [hN3]; simp)⟩

/-- Helper to lower-bound `edgeCountIn G U` by an explicit `Finset (Sym2 V)` of internal edges. -/
lemma card_le_edgeCountIn {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset V} {E : Finset (Sym2 V)}
    (hE : ∀ e ∈ E, e ∈ G.edgeFinset ∧ ∀ v ∈ e, v ∈ U) :
    E.card ≤ edgeCountIn G U := by
  unfold edgeCountIn
  apply Finset.card_le_card
  intro e he
  rw [Finset.mem_filter]
  exact hE e he

/-- Convenience: an edge `s(a, b)` belongs to `G.edgeFinset` and has both endpoints in `U`. -/
lemma mk_mem_edgeCountIn_filter {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset V} {a b : V}
    (hab : G.Adj a b) (ha : a ∈ U) (hb : b ∈ U) :
    s(a, b) ∈ G.edgeFinset ∧ ∀ v ∈ s(a, b), v ∈ U := by
  refine ⟨SimpleGraph.mem_edgeFinset.mpr hab, fun v hv => ?_⟩
  rw [Sym2.mem_iff] at hv
  rcases hv with rfl | rfl <;> assumption

/-- Helper: two colors opposite to a third color are equal. -/
lemma bool_eq_of_ne_of_ne {a b c : Bool} (hab : a ≠ b) (hcb : c ≠ b) : a = c := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- Helper: color inequality under `switchCut`. -/
lemma switchCut_ne_iff {V : Type*} [DecidableEq V] (c : V → Bool) (U : Finset V) (u v : V) :
    switchCut c U u ≠ switchCut c U v ↔
      ((u ∈ U ↔ v ∈ U) ∧ c u ≠ c v) ∨ (¬(u ∈ U ↔ v ∈ U) ∧ c u = c v) := by
  unfold switchCut
  by_cases hu : u ∈ U <;> by_cases hv : v ∈ U <;>
    cases c u <;> cases c v <;> simp [hu, hv]

lemma switchCut_eq_iff {V : Type*} [DecidableEq V] (c : V → Bool) (U : Finset V) (u v : V) :
    switchCut c U u = switchCut c U v ↔
      ((u ∈ U ↔ v ∈ U) ∧ c u = c v) ∨ (¬(u ∈ U ↔ v ∈ U) ∧ c u ≠ c v) := by
  unfold switchCut
  by_cases hu : u ∈ U <;> by_cases hv : v ∈ U <;>
    cases c u <;> cases c v <;> simp [hu, hv]

/-! ## 2. Standing Graph Context and Step 1 -/

/-- Bundled standing hypotheses for `H = G - v` in Theorem `thm:leaf-branch`. -/
structure LeafCtx {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (k : ℕ) where
  hHY : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → (∀ v : Fin n, 2 ≤ G.degree v) → (∃ v : Fin n, 3 ≤ G.degree v) →
    (∀ C₁ C₂ : (lowSubgraph G).ConnectedComponent,
      4 ≤ (lowCompVerts G C₁).card → 4 ≤ (lowCompVerts G C₂).card → C₁ = C₂) →
    2 * totalDominationNumber G ≤ n + hyChargedCount G
  hconn : H.Connected
  htf : H.CliqueFree 3
  hk : 1 ≤ k
  hcard : Fintype.card V = 4 * k - 1
  p₁ : V
  p₂ : V
  p₃ : V
  h12 : p₁ ≠ p₂
  h13 : p₁ ≠ p₃
  h23 : p₂ ≠ p₃
  hp₁ : H.degree p₁ = 2
  hp₂ : H.degree p₂ = 2
  hp₃ : H.degree p₃ = 2
  hports_indep : ¬ H.Adj p₁ p₂ ∧ ¬ H.Adj p₁ p₃ ∧ ¬ H.Adj p₂ p₃
  hcubic : ∀ x : V, x ≠ p₁ → x ≠ p₂ → x ≠ p₃ → H.degree x = 3
  hcontra : k ≤ k12IsolationNumber H

namespace LeafCtx

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ}

lemma ports_card (ctx : LeafCtx H k) : ({ctx.p₁, ctx.p₂, ctx.p₃} : Finset V).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [ctx.h12, ctx.h13]), Finset.card_pair ctx.h23]

lemma deg_two_iff (ctx : LeafCtx H k) (x : V) :
    H.degree x = 2 ↔ x ∈ ({ctx.p₁, ctx.p₂, ctx.p₃} : Finset V) := by
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h2
    by_contra hnot
    push Not at hnot
    have := ctx.hcubic x hnot.1 hnot.2.1 hnot.2.2
    omega
  · rintro (rfl | rfl | rfl)
    · exact ctx.hp₁
    · exact ctx.hp₂
    · exact ctx.hp₃

lemma deg_two_or_three (ctx : LeafCtx H k) (x : V) :
    H.degree x = 2 ∨ H.degree x = 3 := by
  by_cases h : x ∈ ({ctx.p₁, ctx.p₂, ctx.p₃} : Finset V)
  · exact Or.inl ((ctx.deg_two_iff x).mpr h)
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
    exact Or.inr (ctx.hcubic x h.1 h.2.1 h.2.2)

lemma subcubic (ctx : LeafCtx H k) (x : V) : H.degree x ≤ 3 := by
  rcases ctx.deg_two_or_three x with h | h <;> omega

lemma ports_nonadj (ctx : LeafCtx H k) (p q : V)
    (hp : H.degree p = 2) (hq : H.degree q = 2) : ¬ H.Adj p q := by
  rw [ctx.deg_two_iff] at hp hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
  · exact H.loopless.irrefl _
  · exact ctx.hports_indep.1
  · exact ctx.hports_indep.2.1
  · exact fun h => ctx.hports_indep.1 (H.symm.symm _ _ h)
  · exact H.loopless.irrefl _
  · exact ctx.hports_indep.2.2
  · exact fun h => ctx.hports_indep.2.1 (H.symm.symm _ _ h)
  · exact fun h => ctx.hports_indep.2.2 (H.symm.symm _ _ h)
  · exact H.loopless.irrefl _

lemma crossingLeaves_subset_ports (ctx : LeafCtx H k) {c : V → Bool}
    (hmax : IsMaxCut H c) :
    crossingLeaves H c ⊆ {ctx.p₁, ctx.p₂, ctx.p₃} := by
  intro x hx
  exact (ctx.deg_two_iff x).mp (leaf_is_port ctx.deg_two_or_three hmax hx).1

lemma k_ge_two (ctx : LeafCtx H k) : 2 ≤ k := by
  by_contra hlt
  have hk1 : k = 1 := by have := ctx.hk; omega
  have hcard3 : Fintype.card V = 3 := by rw [ctx.hcard, hk1]
  have huniv : ({ctx.p₁, ctx.p₂, ctx.p₃} : Finset V) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [ctx.ports_card, hcard3])
  have hpos : 0 < (H.neighborFinset ctx.p₁).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, ctx.hp₁]; omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
  have hadj : H.Adj ctx.p₁ u := (SimpleGraph.mem_neighborFinset H ctx.p₁ u).mp hu
  have hu2 : H.degree u = 2 := (ctx.deg_two_iff u).mpr (by rw [huniv]; exact Finset.mem_univ u)
  exact ctx.ports_nonadj ctx.p₁ u ctx.hp₁ hu2 hadj

/-- Step 1(a): For any maximum cut `c` of `H` with at least one crossing leaf,
`F' = leafDeletedCrossingGraph H c` is not 2-regular (hence has a vertex of degree `≥ 3`). -/
lemma cycle_six_leaf_impossible (ctx : LeafCtx H k) {c : V → Bool}
    (hmax : IsMaxCut H c)
    (hreg : ∀ v, (leafDeletedCrossingGraph H c).degree v = 2)
    (e : Fin 6 ≃ {x : V // x ∉ crossingLeaves H c})
    (hadj : ∀ i : Fin 6, (leafDeletedCrossingGraph H c).Adj (e i)
      (e ⟨(i.val + 1) % 6, Nat.mod_lt _ (by omega)⟩))
    (hcol_alt : ∀ i : ℕ, (hi : i < 6) →
      c (e ⟨i, hi⟩).1 = if i % 2 = 0 then c (e ⟨0, by omega⟩).1 else !(c (e ⟨0, by omega⟩).1))
    (p : V) (hLp : crossingLeaves H c = {p}) (hp_mem : p ∈ crossingLeaves H c)
    (iq : Fin 6) (hq2 : H.degree (e iq).1 = 2)
    (hport_unique : ∀ i j : Fin 6,
      H.degree (e i).1 = 2 → H.degree (e j).1 = 2 → i ≠ iq → j ≠ iq → i = j)
    (d1 d2 : ℕ)
    (hd1_range : d1 = 1 ∨ d1 = 2 ∨ d1 = 3) (hd2_range : d2 = 1 ∨ d2 = 2 ∨ d2 = 3)
    (hr1 : H.degree (e ⟨(iq.val + d1) % 6, Nat.mod_lt _ (by omega)⟩).1 = 2)
    (hr2 : H.degree (e ⟨(iq.val + 6 - d2) % 6, Nat.mod_lt _ (by omega)⟩).1 = 2)
    (h12_val : (if iq.val + d1 < 6 then iq.val + d1 else iq.val + d1 - 6) =
      if iq.val + (6 - d2) < 6 then iq.val + (6 - d2) else iq.val + (6 - d2) - 6) : False := by
  have hir_eq : (⟨(iq.val + d1) % 6, Nat.mod_lt _ (by omega)⟩ : Fin 6) =
      ⟨(iq.val + 3) % 6, Nat.mod_lt _ (by omega)⟩ := by
    apply Fin.ext; dsimp
    have := iq.isLt
    have hd1_ne1 : d1 ≠ 1 := by
      intro h1
      subst h1
      have hadj_qr : (leafDeletedCrossingGraph H c).Adj (e iq)
          (e ⟨(iq.val + 1) % 6, Nat.mod_lt _ (by omega)⟩) := hadj iq
      exact ctx.ports_nonadj _ _ hq2 hr1 hadj_qr.1
    have hd2_ne1 : d2 ≠ 1 := by
      intro h1
      subst h1
      have hback : (leafDeletedCrossingGraph H c).Adj
          (e ⟨(iq.val + 6 - 1) % 6, Nat.mod_lt _ (by omega)⟩) (e iq) := by
        have h := hadj ⟨(iq.val + 6 - 1) % 6, Nat.mod_lt _ (by omega)⟩
        have hidx : (⟨((iq.val + 6 - 1) % 6 + 1) % 6, Nat.mod_lt _ (by omega)⟩ : Fin 6) = iq :=
          Fin.ext (by dsimp; omega)
        rwa [hidx] at h
      exact ctx.ports_nonadj _ _ hr2 hq2 hback.1
    split_ifs at h12_val <;> omega
  let ir : Fin 6 := ⟨(iq.val + 3) % 6, Nat.mod_lt _ (by omega)⟩
  have hr2_deg : H.degree (e ir).1 = 2 := by
    have : e ⟨(iq.val + d1) % 6, Nat.mod_lt _ (by omega)⟩ = e ir := congrArg e hir_eq
    rw [← this]; exact hr1
  obtain ⟨hpH, hpF, hpN⟩ := leaf_is_port ctx.deg_two_or_three hmax hp_mem
  obtain ⟨a, hpa, hNpa⟩ := exists_unique_neighbor_deg_one hpF
  obtain ⟨b, hpb, hNpb⟩ := exists_unique_neighbor_deg_one hpN
  obtain ⟨haNotL, hbNotL, _, _⟩ :=
    leaf_neighbors_not_leaf_and_deg_two ctx.deg_two_or_three ctx.ports_nonadj hmax hp_mem hpa hpb
  obtain ⟨haH, _, haN0⟩ := leaf_crossing_neighbor_deg ctx.deg_two_or_three ctx.ports_nonadj hmax hp_mem hpa
  obtain ⟨hbH, _, _⟩ := leaf_noncrossing_neighbor_deg ctx.deg_two_or_three ctx.ports_nonadj hmax hp_mem hpb
  let ia : Fin 6 := e.symm ⟨a, haNotL⟩
  let ib : Fin 6 := e.symm ⟨b, hbNotL⟩
  have hia_val : (e ia).1 = a := congrArg Subtype.val (e.apply_symm_apply ⟨a, haNotL⟩)
  have hib_val : (e ib).1 = b := congrArg Subtype.val (e.apply_symm_apply ⟨b, hbNotL⟩)
  have hcab : c a ≠ c b := fun heq => hpa.2 (hpb.2.trans heq.symm)
  have hnot_ab : ¬ H.Adj a b := not_adj_of_cliqueFree_three ctx.htf (H.symm.symm _ _ hpa.1) hpb.1
  have hib_eq : ib.val = (ia.val + 3) % 6 := by
    have hpar : ia.val % 2 ≠ ib.val % 2 := by
      intro hpeq
      have hca := hcol_alt ia.val ia.isLt
      have hcb := hcol_alt ib.val ib.isLt
      rw [hia_val] at hca
      rw [hib_val] at hcb
      rw [hpeq] at hca
      exact hcab (hca.trans hcb.symm)
    have hnot1 : ib.val ≠ (ia.val + 1) % 6 := by
      intro h1
      have hedge := hadj ia
      have heq : (⟨(ia.val + 1) % 6, Nat.mod_lt _ (by omega)⟩ : Fin 6) = ib := Fin.ext h1.symm
      rw [heq] at hedge
      have : H.Adj (e ia).1 (e ib).1 := hedge.1
      rw [hia_val, hib_val] at this
      exact hnot_ab this
    have hnot5 : ia.val ≠ (ib.val + 1) % 6 := by
      intro h5
      have hedge := hadj ib
      have heq : (⟨(ib.val + 1) % 6, Nat.mod_lt _ (by omega)⟩ : Fin 6) = ia := Fin.ext h5.symm
      rw [heq] at hedge
      have : H.Adj (e ib).1 (e ia).1 := hedge.1
      rw [hia_val, hib_val] at this
      exact hnot_ab (H.symm.symm _ _ this)
    have := ia.isLt; have := ib.isLt
    omega
  have hia_ne_iq : ia.val % 3 ≠ iq.val % 3 := by
    intro hmod3
    have := ia.isLt; have := iq.isLt
    have hcases : ia = iq ∨ ia = ir := by
      by_cases h : ia.val = iq.val
      · left; exact Fin.ext h
      · right; apply Fin.ext; dsimp [ir]; omega
    rcases hcases with heq | heq
    · have : (e iq).1 = a := by rw [← heq, hia_val]
      rw [this] at hq2; omega
    · have : (e ir).1 = a := by rw [← heq, hia_val]
      rw [this] at hr2_deg; omega
  have hex_m : ∃ m : Fin 6, m.val % 3 ≠ iq.val % 3 ∧ m.val % 3 ≠ ia.val % 3 := by
    by_cases c0 : 0 ≠ iq.val % 3 ∧ 0 ≠ ia.val % 3
    · exact ⟨⟨0, by omega⟩, c0⟩
    · by_cases c1 : 1 ≠ iq.val % 3 ∧ 1 ≠ ia.val % 3
      · exact ⟨⟨1, by omega⟩, c1⟩
      · refine ⟨⟨2, by omega⟩, ?_⟩
        dsimp; omega
  obtain ⟨im, hm_q, hm_a⟩ := hex_m
  let u := (e im).1
  have hu_ne_p : u ≠ p := fun h => (e im).2 (by change u ∈ crossingLeaves H c; rw [h]; exact hp_mem)
  have hu_ne_a : u ≠ a := by
    intro h
    have : im = ia := e.injective (Subtype.ext (h.trans hia_val.symm))
    exact hm_a (by rw [this])
  have hu_ne_b : u ≠ b := by
    intro h
    have : im = ib := e.injective (Subtype.ext (h.trans hib_val.symm))
    apply hm_a
    rw [this, hib_eq]
    have := ia.isLt; omega
  have hu_deg3 : H.degree u = 3 := by
    rcases ctx.deg_two_or_three u with h2 | h3
    · exfalso
      have hne_q : im ≠ iq := fun h => hm_q (by rw [h])
      have hne_r : im = ir := hport_unique im ir h2 hr2_deg hne_q (by
        intro h; have := congrArg Fin.val h; dsimp [ir] at this; have := iq.isLt; omega)
      apply hm_q
      rw [hne_r]; dsimp [ir]; have := iq.isLt; omega
    · exact h3
  have hu_not_pa : ¬ (crossingGraph H c).Adj p u := by
    intro hpu
    have : u ∈ (crossingGraph H c).neighborFinset p := (SimpleGraph.mem_neighborFinset _ _ _).mpr hpu
    rw [hNpa, Finset.mem_singleton] at this
    exact hu_ne_a this
  have hu_F2 : (crossingGraph H c).degree u = 2 := by
    have hdeg := hreg (e im)
    rw [leafDeleted_degree_eq] at hdeg
    have hsplit := Finset.card_inter_add_card_sdiff ((crossingGraph H c).neighborFinset u) (crossingLeaves H c)
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hsplit
    have hemp : (crossingGraph H c).neighborFinset u ∩ crossingLeaves H c = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hx
      rw [hLp, Finset.mem_singleton] at hx
      exact hu_not_pa (hx.2 ▸ (crossingGraph H c).symm.symm _ _ hx.1)
    rw [hemp, Finset.card_empty] at hsplit
    dsimp [u] at hsplit ⊢
    omega
  have hu_N1 : (noncrossingGraph H c).degree u = 1 := by
    have := degree_crossing_add_noncrossing H c u
    omega
  obtain ⟨w, huw, _⟩ := exists_unique_neighbor_deg_one hu_N1
  have hw_ne_p : w ≠ p := by
    intro hwp
    have : u ∈ (noncrossingGraph H c).neighborFinset p :=
      (SimpleGraph.mem_neighborFinset _ _ _).mpr ((noncrossingGraph H c).symm.symm _ _ (hwp ▸ huw))
    rw [hNpb, Finset.mem_singleton] at this
    exact hu_ne_b this
  have hw_notL : w ∉ crossingLeaves H c := fun h => hw_ne_p (Finset.mem_singleton.mp (hLp ▸ h))
  let iw : Fin 6 := e.symm ⟨w, hw_notL⟩
  have hiw_val : (e iw).1 = w := congrArg Subtype.val (e.apply_symm_apply ⟨w, hw_notL⟩)
  have hw_ne_a : w ≠ a := by
    intro hwa
    have hpos : 0 < (noncrossingGraph H c).degree a := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨u, (SimpleGraph.mem_neighborFinset _ _ _).mpr
        ((noncrossingGraph H c).symm.symm _ _ (hwa ▸ huw))⟩
    omega
  have hw_ne_b : w ≠ b := by
    intro hwb
    have heq := maxCut_noncrossing_matching ctx.subcubic hmax
      ((noncrossingGraph H c).symm.symm _ _ hpb) ((noncrossingGraph H c).symm.symm _ _ (hwb ▸ huw))
    exact hu_ne_p heq.symm
  have hw_deg3 : H.degree w = 3 := by
    rcases ctx.deg_two_or_three w with h2 | h3
    · exfalso
      have hwF_ge2 : 2 ≤ (crossingGraph H c).degree w := by
        have h := hreg ⟨w, hw_notL⟩
        rw [leafDeleted_degree_eq] at h
        have hle : ((crossingGraph H c).neighborFinset w \ crossingLeaves H c).card ≤
            ((crossingGraph H c).neighborFinset w).card := Finset.card_le_card Finset.sdiff_subset
        rw [SimpleGraph.card_neighborFinset_eq_degree] at hle
        dsimp at h
        omega
      have hwN_pos : 1 ≤ (noncrossingGraph H c).degree w := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨u, (SimpleGraph.mem_neighborFinset _ _ _).mpr
          ((noncrossingGraph H c).symm.symm _ _ huw)⟩
      have := degree_crossing_add_noncrossing H c w
      omega
    · exact h3
  have hiw_mod3 : iw.val % 3 = im.val % 3 := by
    have hiw_ne_q : iw.val % 3 ≠ iq.val % 3 := by
      intro hmod
      have := iw.isLt; have := iq.isLt
      have hcases : iw = iq ∨ iw = ir := by
        by_cases h : iw.val = iq.val
        · left; exact Fin.ext h
        · right; apply Fin.ext; dsimp [ir]; omega
      rcases hcases with heq | heq
      · have : (e iq).1 = w := by rw [← heq, hiw_val]
        rw [this] at hq2; omega
      · have : (e ir).1 = w := by rw [← heq, hiw_val]
        rw [this] at hr2_deg; omega
    have hiw_ne_a : iw.val % 3 ≠ ia.val % 3 := by
      intro hmod
      have := iw.isLt; have := ia.isLt
      have hcases : iw = ia ∨ iw = ib := by
        by_cases h : iw.val = ia.val
        · left; exact Fin.ext h
        · right; apply Fin.ext; rw [hib_eq]; omega
      rcases hcases with heq | heq
      · exact hw_ne_a (by rw [← hiw_val, heq, hia_val])
      · exact hw_ne_b (by rw [← hiw_val, heq, hib_val])
    exact (by intros a b c d h1 h2 h3 h4 h5; omega : ∀ a b c d : ℕ, a % 3 ≠ b % 3 → c % 3 ≠ b % 3 → c % 3 ≠ a % 3 → d % 3 ≠ b % 3 → d % 3 ≠ a % 3 → d % 3 = c % 3) ia.val iq.val im.val iw.val hia_ne_iq hm_q hm_a hiw_ne_q hiw_ne_a
  have hiw_ne_im : iw ≠ im := by
    intro h
    have : w = u := hiw_val.symm.trans (by rw [h])
    exact (noncrossingGraph H c).loopless.irrefl u (this ▸ huw)
  have hpar_opp : iw.val % 2 ≠ im.val % 2 := by
    have := iw.isLt; have := im.isLt
    have hval_ne : iw.val ≠ im.val := fun h => hiw_ne_im (Fin.ext h)
    omega
  have hcu := hcol_alt im.val im.isLt
  have hcw := hcol_alt iw.val iw.isLt
  rw [hiw_val] at hcw
  have hcol_eq : c u = c w := huw.2
  rw [hcu, hcw] at hcol_eq
  have hmod_cases : im.val % 2 = 0 ∨ im.val % 2 = 1 := by omega
  rcases hmod_cases with h0 | h1
  · have hw1 : iw.val % 2 = 1 := by omega
    simp only [h0, hw1, ↓reduceIte, one_ne_zero] at hcol_eq
    cases c (e ⟨0, by omega⟩).1 <;> simp at hcol_eq
  · have hw0 : iw.val % 2 = 0 := by omega
    simp only [h1, hw0, ↓reduceIte, one_ne_zero] at hcol_eq
    cases c (e ⟨0, by omega⟩).1 <;> simp at hcol_eq

lemma leafDeleted_exists_deg_ge_three (ctx : LeafCtx H k) {c : V → Bool}
    (hmax : IsMaxCut H c) (hne : (crossingLeaves H c).Nonempty) :
    ∃ v : {x : V // x ∉ crossingLeaves H c}, 3 ≤ (leafDeletedCrossingGraph H c).degree v := by
  have hmin : ∀ v, 2 ≤ (leafDeletedCrossingGraph H c).degree v :=
    leafDeleted_min_degree_two ctx.deg_two_or_three ctx.ports_nonadj hmax
  by_contra hall
  push Not at hall
  have hreg : ∀ v, (leafDeletedCrossingGraph H c).degree v = 2 :=
    fun v => by have := hmin v; have := hall v; omega
  have hconn' : (leafDeletedCrossingGraph H c).Connected :=
    leafDeleted_connected ctx.deg_two_or_three ctx.ports_nonadj hmax ctx.hconn
  obtain ⟨hcard3, e, hadj⟩ := cycle_exists_ordering hconn' hreg
  have hs_add : Fintype.card {x : V // x ∉ crossingLeaves H c} + (crossingLeaves H c).card =
      4 * k - 1 := by
    have h1 : Fintype.card {x : V // x ∉ crossingLeaves H c} =
        (Finset.univ \ crossingLeaves H c).card := by
      rw [Fintype.card_subtype]
      congr 1; ext x; simp
    rw [h1, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ctx.hcard]
    have hle : (crossingLeaves H c).card ≤ 4 * k - 1 := by
      rw [← ctx.hcard, ← Finset.card_univ]
      exact Finset.card_le_card (Finset.subset_univ _)
    omega
  suffices ∀ (s : ℕ) (hcard3 : 3 ≤ s) (e : Fin s ≃ {x : V // x ∉ crossingLeaves H c}),
      (∀ i : Fin s, (leafDeletedCrossingGraph H c).Adj (e i)
        (e ⟨(i.val + 1) % s, Nat.mod_lt _ (by omega)⟩)) →
      s + (crossingLeaves H c).card = 4 * k - 1 → False by
    exact this _ hcard3 e hadj hs_add
  intro s hcard3 e hadj hs_add
  have hmod_add : ∀ a d : ℕ, a < s → d < s →
      (a + d) % s = if a + d < s then a + d else a + d - s := by
    intro a d ha hd
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have hcol_alt : ∀ i : ℕ, (hi : i < s) →
      c (e ⟨i, hi⟩).1 = if i % 2 = 0 then c (e ⟨0, by omega⟩).1 else !(c (e ⟨0, by omega⟩).1) := by
    intro i
    induction i with
    | zero => intro hi; simp
    | succ m ih =>
      intro hm
      have hm_lt : m < s := by omega
      have hih := ih hm_lt
      have hedge : (leafDeletedCrossingGraph H c).Adj (e ⟨m, hm_lt⟩) (e ⟨m + 1, hm⟩) := by
        have h := hadj ⟨m, hm_lt⟩
        have hidx : (⟨(m + 1) % s, Nat.mod_lt _ (by omega)⟩ : Fin s) = ⟨m + 1, hm⟩ :=
          Fin.ext (Nat.mod_eq_of_lt hm)
        rwa [hidx] at h
      have hne_c : c (e ⟨m, hm_lt⟩).1 ≠ c (e ⟨m + 1, hm⟩).1 := hedge.2
      have hmod_cases : m % 2 = 0 ∨ m % 2 = 1 := by omega
      rcases hmod_cases with h0 | h1
      · have hsucc : (m + 1) % 2 = 1 := by omega
        simp only [h0, ↓reduceIte] at hih
        simp only [hsucc, one_ne_zero, ↓reduceIte]
        rw [hih] at hne_c
        cases h0c : c (e ⟨0, by omega⟩).1 <;> cases hsc : c (e ⟨m + 1, hm⟩).1 <;> simp_all
      · have hsucc : (m + 1) % 2 = 0 := by omega
        simp only [h1, one_ne_zero, ↓reduceIte] at hih
        simp only [hsucc, ↓reduceIte]
        rw [hih] at hne_c
        cases h0c : c (e ⟨0, by omega⟩).1 <;> cases hsc : c (e ⟨m + 1, hm⟩).1 <;> simp_all
  have hs_even : s % 2 = 0 := by
    have hwrap : (leafDeletedCrossingGraph H c).Adj (e ⟨s - 1, by omega⟩) (e ⟨0, by omega⟩) := by
      have h := hadj ⟨s - 1, by omega⟩
      have hidx : (⟨(s - 1 + 1) % s, Nat.mod_lt _ (by omega)⟩ : Fin s) = ⟨0, by omega⟩ := by
        apply Fin.ext; dsimp
        have : s - 1 + 1 = s := by omega
        rw [this, Nat.mod_self]
      rwa [hidx] at h
    have hne_c : c (e ⟨s - 1, by omega⟩).1 ≠ c (e ⟨0, by omega⟩).1 := hwrap.2
    have hlast := hcol_alt (s - 1) (by omega)
    by_contra hodd
    have hmod0 : (s - 1) % 2 = 0 := by omega
    simp only [hmod0, ↓reduceIte] at hlast
    exact hne_c hlast
  have hs_ge4 : 4 ≤ s := by omega
  have hL_le3 : (crossingLeaves H c).card ≤ 3 := by
    calc (crossingLeaves H c).card ≤ ({ctx.p₁, ctx.p₂, ctx.p₃} : Finset V).card :=
          Finset.card_le_card (ctx.crossingLeaves_subset_ports hmax)
      _ = 3 := ctx.ports_card
  have hL_pos : 1 ≤ (crossingLeaves H c).card := Finset.card_pos.mpr hne
  have hk_ge1 := ctx.hk
  have hL_odd : (crossingLeaves H c).card % 2 = 1 := by omega
  have htriple_port : ∀ i : ℕ,
      let v0 := e ⟨i % s, Nat.mod_lt _ (by omega)⟩
      let v1 := e ⟨(i + 1) % s, Nat.mod_lt _ (by omega)⟩
      let v2 := e ⟨(i + 2) % s, Nat.mod_lt _ (by omega)⟩
      H.degree v0.1 = 2 ∨ H.degree v1.1 = 2 ∨ H.degree v2.1 = 2 := by
    intro i
    let i0 : Fin s := ⟨i % s, Nat.mod_lt _ (by omega)⟩
    let i1 : Fin s := ⟨(i + 1) % s, Nat.mod_lt _ (by omega)⟩
    let i2 : Fin s := ⟨(i + 2) % s, Nat.mod_lt _ (by omega)⟩
    have h01 : (leafDeletedCrossingGraph H c).Adj (e i0) (e i1) := by
      have h := hadj i0
      have hidx : (⟨(i0.val + 1) % s, Nat.mod_lt _ (by omega)⟩ : Fin s) = i1 := by
        apply Fin.ext; dsimp [i0, i1]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rwa [hidx] at h
    have h12 : (leafDeletedCrossingGraph H c).Adj (e i1) (e i2) := by
      have h := hadj i1
      have hidx : (⟨(i1.val + 1) % s, Nat.mod_lt _ (by omega)⟩ : Fin s) = i2 := by
        apply Fin.ext; dsimp [i1, i2]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      rwa [hidx] at h
    have hne02 : e i0 ≠ e i2 := by
      intro heq
      have hval := congrArg Fin.val (e.injective heq)
      dsimp [i0, i2] at hval
      have h2 : (i + 2) % s = (i % s + 2) % s := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 2 < s)]
      rw [h2, hmod_add (i % s) 2 (Nat.mod_lt _ (by omega)) (by omega)] at hval
      split_ifs at hval <;> omega
    exact leafDeleted_three_path_has_port ctx.htf ctx.deg_two_or_three ctx.ports_nonadj hmax
      hne02 h01 h12 (hreg _) (hreg _) (hreg _)
  have hL1 : (crossingLeaves H c).card = 1 := by
    by_contra hne1
    have hL3 : (crossingLeaves H c).card = 3 := by omega
    have hLeq : crossingLeaves H c = {ctx.p₁, ctx.p₂, ctx.p₃} :=
      Finset.eq_of_subset_of_card_le (ctx.crossingLeaves_subset_ports hmax)
        (by rw [ctx.ports_card, hL3])
    have hmem_of_deg2 : ∀ z : V, H.degree z = 2 → z ∈ crossingLeaves H c := fun z hz => by
      rw [hLeq]; exact (ctx.deg_two_iff z).mp hz
    rcases htriple_port 0 with h | h | h
    · exact (e ⟨0 % s, _⟩).2 (hmem_of_deg2 _ h)
    · exact (e ⟨1 % s, _⟩).2 (hmem_of_deg2 _ h)
    · exact (e ⟨2 % s, _⟩).2 (hmem_of_deg2 _ h)
  obtain ⟨p, hLp⟩ := Finset.card_eq_one.mp hL1
  have hp_mem : p ∈ crossingLeaves H c := by rw [hLp]; exact Finset.mem_singleton_self p
  have hex_port : ∃ iq : Fin s, H.degree (e iq).1 = 2 := by
    rcases htriple_port 0 with h | h | h
    · exact ⟨⟨0 % s, Nat.mod_lt _ (by omega)⟩, h⟩
    · exact ⟨⟨1 % s, Nat.mod_lt _ (by omega)⟩, h⟩
    · exact ⟨⟨2 % s, Nat.mod_lt _ (by omega)⟩, h⟩
  obtain ⟨iq, hq2⟩ := hex_port
  have hport_unique : ∀ i j : Fin s,
      H.degree (e i).1 = 2 → H.degree (e j).1 = 2 →
      i ≠ iq → j ≠ iq → i = j := by
    intro i j hi2 hj2 hiq hjq
    by_contra hij
    have hp_sub : ({p, (e iq).1, (e i).1, (e j).1} : Finset V) ⊆ {ctx.p₁, ctx.p₂, ctx.p₃} := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ctx.crossingLeaves_subset_ports hmax hp_mem
      · exact (ctx.deg_two_iff _).mp hq2
      · exact (ctx.deg_two_iff _).mp hi2
      · exact (ctx.deg_two_iff _).mp hj2
    have hne_p : ∀ x : Fin s, p ≠ (e x).1 := fun x h => (e x).2 (h ▸ hp_mem)
    have hne_qi : (e iq).1 ≠ (e i).1 := fun h => hiq (e.injective (Subtype.ext h)).symm
    have hne_qj : (e iq).1 ≠ (e j).1 := fun h => hjq (e.injective (Subtype.ext h)).symm
    have hne_ij : (e i).1 ≠ (e j).1 := fun h => hij (e.injective (Subtype.ext h))
    have h4 : ({p, (e iq).1, (e i).1, (e j).1} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hne_p]),
        Finset.card_insert_of_notMem (by simp [hne_qi, hne_qj]),
        Finset.card_pair hne_ij]
    have hle := Finset.card_le_card hp_sub
    rw [h4, ctx.ports_card] at hle
    omega
  have hex_r1 : ∃ d1 ∈ ({1, 2, 3} : Finset ℕ),
      H.degree (e ⟨(iq.val + d1) % s, Nat.mod_lt _ (by omega)⟩).1 = 2 := by
    rcases htriple_port (iq.val + 1) with h | h | h
    · exact ⟨1, by simp, h⟩
    · exact ⟨2, by simp, by
        have heq : (⟨(iq.val + 1 + 1) % s, Nat.mod_lt _ (by omega)⟩ : Fin s) =
            ⟨(iq.val + 2) % s, Nat.mod_lt _ (by omega)⟩ := Fin.ext rfl
        rwa [heq] at h⟩
    · exact ⟨3, by simp, by
        have heq : (⟨(iq.val + 1 + 2) % s, Nat.mod_lt _ (by omega)⟩ : Fin s) =
            ⟨(iq.val + 3) % s, Nat.mod_lt _ (by omega)⟩ := Fin.ext rfl
        rwa [heq] at h⟩
  have hex_r2 : ∃ d2 ∈ ({1, 2, 3} : Finset ℕ),
      H.degree (e ⟨(iq.val + s - d2) % s, Nat.mod_lt _ (by omega)⟩).1 = 2 := by
    rcases htriple_port (iq.val + s - 3) with h | h | h
    · exact ⟨3, by simp, h⟩
    · exact ⟨2, by simp, by
        have heq : (⟨(iq.val + s - 3 + 1) % s, Nat.mod_lt _ (by omega)⟩ : Fin s) =
            ⟨(iq.val + s - 2) % s, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by dsimp; congr 1; omega)
        rwa [heq] at h⟩
    · exact ⟨1, by simp, by
        have heq : (⟨(iq.val + s - 3 + 2) % s, Nat.mod_lt _ (by omega)⟩ : Fin s) =
            ⟨(iq.val + s - 1) % s, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by dsimp; congr 1; omega)
        rwa [heq] at h⟩
  obtain ⟨d1, hd1, hr1⟩ := hex_r1
  obtain ⟨d2, hd2, hr2⟩ := hex_r2
  have hd1_range : d1 = 1 ∨ d1 = 2 ∨ d1 = 3 := by simpa using hd1
  have hd2_range : d2 = 1 ∨ d2 = 2 ∨ d2 = 3 := by simpa using hd2
  have hi1_ne : (⟨(iq.val + d1) % s, Nat.mod_lt _ (by omega)⟩ : Fin s) ≠ iq := by
    intro heq
    have hval := congrArg Fin.val heq
    dsimp at hval
    rw [hmod_add iq.val d1 iq.isLt (by omega)] at hval
    have := iq.isLt
    split_ifs at hval <;> omega
  have hi2_ne : (⟨(iq.val + s - d2) % s, Nat.mod_lt _ (by omega)⟩ : Fin s) ≠ iq := by
    intro heq
    have hval := congrArg Fin.val heq
    dsimp at hval
    have hsub : iq.val + s - d2 = iq.val + (s - d2) := by omega
    rw [hsub, hmod_add iq.val (s - d2) iq.isLt (by omega)] at hval
    have := iq.isLt
    split_ifs at hval <;> omega
  have h12_eq := hport_unique _ _ hr1 hr2 hi1_ne hi2_ne
  have h12_val := congrArg Fin.val h12_eq
  dsimp at h12_val
  have hsub2 : iq.val + s - d2 = iq.val + (s - d2) := by omega
  rw [hsub2, hmod_add iq.val d1 iq.isLt (by omega), hmod_add iq.val (s - d2) iq.isLt (by omega)] at h12_val
  have hs_le6 : s ≤ 6 := by
    have := iq.isLt
    split_ifs at h12_val <;> omega
  have hs6 : s = 6 := by omega
  subst hs6
  exact ctx.cycle_six_leaf_impossible hmax hreg e hadj hcol_alt p hLp hp_mem iq hq2
    hport_unique d1 d2 hd1_range hd2_range hr1 hr2 h12_val

lemma leafDeleted_ge_three_has_port (ctx : LeafCtx H k) {c : V → Bool}
    (hmax : IsMaxCut H c) (hne : (crossingLeaves H c).Nonempty)
    (C : (lowSubgraph (leafDeletedCrossingGraph H c)).ConnectedComponent)
    (hge3 : 3 ≤ (lowCompVerts (leafDeletedCrossingGraph H c) C).card) :
    ∃ v ∈ lowCompVerts (leafDeletedCrossingGraph H c) C,
      v.1 ∈ ({ctx.p₁, ctx.p₂, ctx.p₃} : Finset V) \ (crossingLeaves H c) := by
  have hconn' : (leafDeletedCrossingGraph H c).Connected :=
    leafDeleted_connected ctx.deg_two_or_three ctx.ports_nonadj hmax ctx.hconn
  have hmin' : ∀ v, 2 ≤ (leafDeletedCrossingGraph H c).degree v :=
    leafDeleted_min_degree_two ctx.deg_two_or_three ctx.ports_nonadj hmax
  have hhigh' : ∃ v, 3 ≤ (leafDeletedCrossingGraph H c).degree v :=
    ctx.leafDeleted_exists_deg_ge_three hmax hne
  obtain ⟨_, p, _, _, hp_inj, hp_mem, hp_adj, _, _, _, _, _⟩ :=
    lowComp_is_path hconn' hmin' hhigh' C
  let i0 : Fin (lowCompVerts (leafDeletedCrossingGraph H c) C).card := ⟨0, by omega⟩
  let i1 : Fin (lowCompVerts (leafDeletedCrossingGraph H c) C).card := ⟨1, by omega⟩
  let i2 : Fin (lowCompVerts (leafDeletedCrossingGraph H c) C).card := ⟨2, by omega⟩
  have h01 : (leafDeletedCrossingGraph H c).Adj (p i0) (p i1) := (hp_adj i0 i1).mpr (Or.inl rfl)
  have h12 : (leafDeletedCrossingGraph H c).Adj (p i1) (p i2) := (hp_adj i1 i2).mpr (Or.inl rfl)
  have hne02 : p i0 ≠ p i2 := fun h => by
    have := congrArg Fin.val (hp_inj h); dsimp [i0, i2] at this; omega
  have hm0 : p i0 ∈ lowCompVerts (leafDeletedCrossingGraph H c) C := (hp_mem _).mpr ⟨i0, rfl⟩
  have hm1 : p i1 ∈ lowCompVerts (leafDeletedCrossingGraph H c) C := (hp_mem _).mpr ⟨i1, rfl⟩
  have hm2 : p i2 ∈ lowCompVerts (leafDeletedCrossingGraph H c) C := (hp_mem _).mpr ⟨i2, rfl⟩
  have hport := leafDeleted_three_path_has_port ctx.htf ctx.deg_two_or_three ctx.ports_nonadj hmax
    hne02 h01 h12 (lowCompVerts_degree_eq_two hm0) (lowCompVerts_degree_eq_two hm1)
    (lowCompVerts_degree_eq_two hm2)
  rcases hport with h | h | h
  · exact ⟨p i0, hm0, Finset.mem_sdiff.mpr ⟨(ctx.deg_two_iff _).mp h, (p i0).2⟩⟩
  · exact ⟨p i1, hm1, Finset.mem_sdiff.mpr ⟨(ctx.deg_two_iff _).mp h, (p i1).2⟩⟩
  · exact ⟨p i2, hm2, Finset.mem_sdiff.mpr ⟨(ctx.deg_two_iff _).mp h, (p i2).2⟩⟩

/-- Step 1(b): Every charged low component of `F' = F - L` contains a port outside `L`,
so `hyChargedCount F' ≤ 3 - |L|`. -/
lemma leafDeleted_hyChargedCount_le (ctx : LeafCtx H k) {c : V → Bool}
    (hmax : IsMaxCut H c) (hne : (crossingLeaves H c).Nonempty) :
    hyChargedCount (leafDeletedCrossingGraph H c) ≤ 3 - (crossingLeaves H c).card := by
  classical
  have hport_in : ∀ C : (lowSubgraph (leafDeletedCrossingGraph H c)).ConnectedComponent, IsChargedLowComp (leafDeletedCrossingGraph H c) C →
      ∃ v ∈ lowCompVerts (leafDeletedCrossingGraph H c) C, v.1 ∈ ({ctx.p₁, ctx.p₂, ctx.p₃} : Finset V) \ (crossingLeaves H c) :=
    fun C hC => ctx.leafDeleted_ge_three_has_port hmax hne C (card_ge_three_of_isChargedLowComp hC)
  rw [hyChargedCount_eq_card_filter]
  let S := (componentFinset (lowSubgraph (leafDeletedCrossingGraph H c))).filter (IsChargedLowComp (leafDeletedCrossingGraph H c))
  have hinj : S.card ≤ (({ctx.p₁, ctx.p₂, ctx.p₃} : Finset V) \ (crossingLeaves H c)).card := by
    refine Finset.card_le_card_of_injOn
      (fun C => if h : IsChargedLowComp (leafDeletedCrossingGraph H c) C then (hport_in C h).choose.1 else ctx.p₁) ?_ ?_
    · intro C hC
      have hCh : IsChargedLowComp (leafDeletedCrossingGraph H c) C := (Finset.mem_filter.mp hC).2
      simp only [hCh, ↓reduceDIte]
      exact (hport_in C hCh).choose_spec.2
    · intro C₁ hC₁ C₂ hC₂ heq
      have h1 : IsChargedLowComp (leafDeletedCrossingGraph H c) C₁ := (Finset.mem_filter.mp hC₁).2
      have h2 : IsChargedLowComp (leafDeletedCrossingGraph H c) C₂ := (Finset.mem_filter.mp hC₂).2
      simp only [h1, h2, ↓reduceDIte] at heq
      have hv_eq : (hport_in C₁ h1).choose = (hport_in C₂ h2).choose := Subtype.ext heq
      have hm1 := (hport_in C₁ h1).choose_spec.1
      have hm2 := (hport_in C₂ h2).choose_spec.1
      rw [← hv_eq] at hm2
      exact lowCompVerts_eq_of_mem hm1 hm2
  have hsub := ctx.crossingLeaves_subset_ports hmax
  have hsdiff : (({ctx.p₁, ctx.p₂, ctx.p₃} : Finset V) \ (crossingLeaves H c)).card = 3 - (crossingLeaves H c).card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, ctx.ports_card]
  exact hinj.trans (le_of_eq hsdiff)

/-- Step 1(c): Under the contradiction hypothesis `k ≤ ι₁(H)`, every maximum cut of `H`
has at most one crossing leaf. -/
lemma step1_at_most_one_leaf (ctx : LeafCtx H k) {c : V → Bool}
    (hmax : IsMaxCut H c) :
    (crossingLeaves H c).card ≤ 1 := by
  by_contra hgt
  have hge2 : 2 ≤ (crossingLeaves H c).card := by omega
  have hne : (crossingLeaves H c).Nonempty := Finset.card_pos.mp (by omega)
  let F' := leafDeletedCrossingGraph H c
  have hconn' : F'.Connected :=
    leafDeleted_connected ctx.deg_two_or_three ctx.ports_nonadj hmax ctx.hconn
  have hmin' : ∀ v, 2 ≤ F'.degree v :=
    leafDeleted_min_degree_two ctx.deg_two_or_three ctx.ports_nonadj hmax
  have hhigh' : ∃ v, 3 ≤ F'.degree v := ctx.leafDeleted_exists_deg_ge_three hmax hne
  have hunique4' : ∀ C₁ C₂ : (lowSubgraph F').ConnectedComponent,
      4 ≤ (lowCompVerts F' C₁).card → 4 ≤ (lowCompVerts F' C₂).card → C₁ = C₂ := by
    intro C₁ C₂ h1 h2
    dsimp only [F'] at h1 h2
    obtain ⟨v₁, hv₁, hp₁⟩ := ctx.leafDeleted_ge_three_has_port hmax hne C₁ (by omega)
    obtain ⟨v₂, hv₂, hp₂⟩ := ctx.leafDeleted_ge_three_has_port hmax hne C₂ (by omega)
    have hsub := ctx.crossingLeaves_subset_ports hmax
    have hsdiff : (({ctx.p₁, ctx.p₂, ctx.p₃} : Finset V) \ (crossingLeaves H c)).card ≤ 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, ctx.ports_card]; omega
    have hveq : v₁ = v₂ := Subtype.ext (Finset.card_le_one.mp hsdiff v₁.1 hp₁ v₂.1 hp₂)
    exact lowCompVerts_eq_of_mem (hveq ▸ hv₁) hv₂
  have hhy := lb_hy_bound_of_fin ctx.hHY F' hconn' hmin' hhigh' hunique4'
  have hch := ctx.leafDeleted_hyChargedCount_le hmax hne
  have hcard' : Fintype.card {x : V // x ∉ crossingLeaves H c} + (crossingLeaves H c).card =
      4 * k - 1 := by
    have h1 : Fintype.card {x : V // x ∉ crossingLeaves H c} =
        (Finset.univ \ crossingLeaves H c).card := by
      rw [Fintype.card_subtype]; congr 1; ext x; simp
    rw [h1, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ctx.hcard]
    have hle : (crossingLeaves H c).card ≤ 4 * k - 1 := by
      rw [← ctx.hcard, ← Finset.card_univ]
      exact Finset.card_le_card (Finset.subset_univ _)
    omega
  have hiso' : HasNoIsolated F' := hasNoIsolated_of_two_le_degree hmin'
  have hk12 := two_mul_k12_le_tds_leafDeleted ctx.deg_two_or_three ctx.ports_nonadj hmax hiso'
  have hcontra := ctx.hcontra
  dsimp only [F'] at hhy hch hk12
  omega

end LeafCtx

/-! ### One-Leaf Maximum Cut Context, Optimal Restoration, and Path Bounds -/

structure OneLeafCtx {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ} (ctx : LeafCtx H k) where
  c : V → Bool
  hmax : IsMaxCut H c
  p : V
  hleaves : crossingLeaves H c = {p}
  a : V
  b : V
  hpa : (crossingGraph H c).Adj p a
  hpb : (noncrossingGraph H c).Adj p b
  q : V
  r : V
  hports_eq : ({ctx.p₁, ctx.p₂, ctx.p₃} : Finset V) = {p, q, r}
  hpq : p ≠ q
  hpr : p ≠ r
  hqr : q ≠ r

namespace OneLeafCtx

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {k : ℕ} {ctx : LeafCtx H k}

noncomputable def mkOfLeaf (ctx : LeafCtx H k) {c : V → Bool}
    (hmax : IsMaxCut H c) (hne : (crossingLeaves H c).Nonempty) : OneLeafCtx ctx := by
  classical
  have hle1 := ctx.step1_at_most_one_leaf hmax
  have hge1 : 1 ≤ (crossingLeaves H c).card := Finset.card_pos.mpr hne
  have hcard1 : (crossingLeaves H c).card = 1 := by omega
  have hex_p := Finset.card_eq_one.mp hcard1
  let p := hex_p.choose
  have hleaves : crossingLeaves H c = {p} := hex_p.choose_spec
  have hp_mem : p ∈ crossingLeaves H c := hleaves ▸ Finset.mem_singleton_self p
  have hp_info := leaf_is_port ctx.deg_two_or_three hmax hp_mem
  have hex_a := exists_unique_neighbor_deg_one hp_info.2.1
  have hex_b := exists_unique_neighbor_deg_one hp_info.2.2
  have hp_in_ports : p ∈ ({ctx.p₁, ctx.p₂, ctx.p₃} : Finset V) :=
    ctx.crossingLeaves_subset_ports hmax hp_mem
  have hcard_rem : (({ctx.p₁, ctx.p₂, ctx.p₃} : Finset V) \ {p}).card = 2 := by
    rw [Finset.card_sdiff, Finset.singleton_inter_of_mem hp_in_ports, Finset.card_singleton,
      ctx.ports_card]
  have hex_qr := Finset.card_eq_two.mp hcard_rem
  let q := hex_qr.choose
  let r := hex_qr.choose_spec.choose
  have hqr : q ≠ r := hex_qr.choose_spec.choose_spec.1
  have hrem_eq : ({ctx.p₁, ctx.p₂, ctx.p₃} : Finset V) \ {p} = {q, r} :=
    hex_qr.choose_spec.choose_spec.2
  have hq_mem : q ∈ ({ctx.p₁, ctx.p₂, ctx.p₃} : Finset V) \ {p} := hrem_eq ▸ by simp
  have hr_mem : r ∈ ({ctx.p₁, ctx.p₂, ctx.p₃} : Finset V) \ {p} := hrem_eq ▸ by simp
  have hpq : p ≠ q := fun h => (Finset.mem_sdiff.mp hq_mem).2 (Finset.mem_singleton.mpr h.symm)
  have hpr : p ≠ r := fun h => (Finset.mem_sdiff.mp hr_mem).2 (Finset.mem_singleton.mpr h.symm)
  have hports_eq : ({ctx.p₁, ctx.p₂, ctx.p₃} : Finset V) = {p, q, r} := by
    ext x
    by_cases hxp : x = p
    · subst hxp; simp [hp_in_ports]
    · have h1 : x ∈ ({ctx.p₁, ctx.p₂, ctx.p₃} : Finset V) ↔
          x ∈ ({ctx.p₁, ctx.p₂, ctx.p₃} : Finset V) \ {p} := by simp [hxp]
      rw [h1, hrem_eq]
      simp [hxp]
  exact ⟨c, hmax, p, hleaves, hex_a.choose, hex_b.choose, hex_a.choose_spec.1,
    hex_b.choose_spec.1, q, r, hports_eq, hpq, hpr, hqr⟩

lemma p_mem_leaves (ol : OneLeafCtx ctx) : ol.p ∈ crossingLeaves H ol.c :=
  ol.hleaves ▸ Finset.mem_singleton_self ol.p

lemma not_leaf_iff (ol : OneLeafCtx ctx) (v : V) :
    v ∉ crossingLeaves H ol.c ↔ v ≠ ol.p := by
  rw [ol.hleaves, Finset.mem_singleton]

lemma p_deg (ol : OneLeafCtx ctx) :
    H.degree ol.p = 2 ∧ (crossingGraph H ol.c).degree ol.p = 1 ∧
      (noncrossingGraph H ol.c).degree ol.p = 1 :=
  leaf_is_port ctx.deg_two_or_three ol.hmax ol.p_mem_leaves

lemma a_deg (ol : OneLeafCtx ctx) :
    H.degree ol.a = 3 ∧ (crossingGraph H ol.c).degree ol.a = 3 ∧
      (noncrossingGraph H ol.c).degree ol.a = 0 :=
  leaf_crossing_neighbor_deg ctx.deg_two_or_three ctx.ports_nonadj ol.hmax ol.p_mem_leaves ol.hpa

lemma b_deg (ol : OneLeafCtx ctx) :
    H.degree ol.b = 3 ∧ (crossingGraph H ol.c).degree ol.b = 2 ∧
      (noncrossingGraph H ol.c).degree ol.b = 1 :=
  leaf_noncrossing_neighbor_deg ctx.deg_two_or_three ctx.ports_nonadj ol.hmax ol.p_mem_leaves ol.hpb

lemma p_ne_a (ol : OneLeafCtx ctx) : ol.p ≠ ol.a := (crossingGraph H ol.c).ne_of_adj ol.hpa
lemma p_ne_b (ol : OneLeafCtx ctx) : ol.p ≠ ol.b := (noncrossingGraph H ol.c).ne_of_adj ol.hpb
lemma a_ne_b (ol : OneLeafCtx ctx) : ol.a ≠ ol.b := by
  intro h; have ha := ol.a_deg; have hb := ol.b_deg; rw [h] at ha; omega
lemma col_a_ne_b (ol : OneLeafCtx ctx) : ol.c ol.a ≠ ol.c ol.b :=
  fun h => ol.hpa.2 (ol.hpb.2.trans h.symm)
lemma not_adj_a_b (ol : OneLeafCtx ctx) : ¬ H.Adj ol.a ol.b :=
  not_adj_of_cliqueFree_three ctx.htf (H.symm.symm _ _ ol.hpa.1) ol.hpb.1

lemma q_deg_H (ol : OneLeafCtx ctx) : H.degree ol.q = 2 :=
  (ctx.deg_two_iff ol.q).mpr (ol.hports_eq ▸ by simp)

lemma r_deg_H (ol : OneLeafCtx ctx) : H.degree ol.r = 2 :=
  (ctx.deg_two_iff ol.r).mpr (ol.hports_eq ▸ by simp)

lemma a_not_leaf (ol : OneLeafCtx ctx) : ol.a ∉ crossingLeaves H ol.c :=
  (ol.not_leaf_iff ol.a).mpr ol.p_ne_a.symm
lemma b_not_leaf (ol : OneLeafCtx ctx) : ol.b ∉ crossingLeaves H ol.c :=
  (ol.not_leaf_iff ol.b).mpr ol.p_ne_b.symm
lemma q_not_leaf (ol : OneLeafCtx ctx) : ol.q ∉ crossingLeaves H ol.c :=
  (ol.not_leaf_iff ol.q).mpr ol.hpq.symm
lemma r_not_leaf (ol : OneLeafCtx ctx) : ol.r ∉ crossingLeaves H ol.c :=
  (ol.not_leaf_iff ol.r).mpr ol.hpr.symm

lemma deg_two_iff_pqr (ol : OneLeafCtx ctx) (v : V) :
    H.degree v = 2 ↔ v = ol.p ∨ v = ol.q ∨ v = ol.r := by
  rw [ctx.deg_two_iff, ol.hports_eq]
  simp

lemma q_deg_F (ol : OneLeafCtx ctx) :
    (crossingGraph H ol.c).degree ol.q = 2 ∧ (noncrossingGraph H ol.c).degree ol.q = 0 := by
  have h1 : (crossingGraph H ol.c).degree ol.q ≠ 1 := fun h =>
    ol.q_not_leaf (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hbasic := (maxCut_basic_degree ol.hmax ol.q).2.2 ol.q_deg_H
  have hsum := degree_crossing_add_noncrossing H ol.c ol.q
  have hqH := ol.q_deg_H
  simp only [Finset.mem_insert, Finset.mem_singleton] at hbasic
  omega

lemma r_deg_F (ol : OneLeafCtx ctx) :
    (crossingGraph H ol.c).degree ol.r = 2 ∧ (noncrossingGraph H ol.c).degree ol.r = 0 := by
  have h1 : (crossingGraph H ol.c).degree ol.r ≠ 1 := fun h =>
    ol.r_not_leaf (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hbasic := (maxCut_basic_degree ol.hmax ol.r).2.2 ol.r_deg_H
  have hsum := degree_crossing_add_noncrossing H ol.c ol.r
  have hrH := ol.r_deg_H
  simp only [Finset.mem_insert, Finset.mem_singleton] at hbasic
  omega

lemma p_neighborFinset_F (ol : OneLeafCtx ctx) :
    (crossingGraph H ol.c).neighborFinset ol.p = {ol.a} := by
  obtain ⟨u, _, hN⟩ := exists_unique_neighbor_deg_one ol.p_deg.2.1
  have ha : ol.a ∈ (crossingGraph H ol.c).neighborFinset ol.p :=
    (SimpleGraph.mem_neighborFinset _ _ _).mpr ol.hpa
  rw [hN, Finset.mem_singleton] at ha
  rw [ha, hN]

lemma p_neighborFinset_N (ol : OneLeafCtx ctx) :
    (noncrossingGraph H ol.c).neighborFinset ol.p = {ol.b} := by
  obtain ⟨u, _, hN⟩ := exists_unique_neighbor_deg_one ol.p_deg.2.2
  have hb : ol.b ∈ (noncrossingGraph H ol.c).neighborFinset ol.p :=
    (SimpleGraph.mem_neighborFinset _ _ _).mpr ol.hpb
  rw [hN, Finset.mem_singleton] at hb
  rw [hb, hN]

lemma p_neighborFinset_H (ol : OneLeafCtx ctx) :
    H.neighborFinset ol.p = {ol.a, ol.b} :=
  neighborFinset_eq_pair ol.p_deg.1 ol.a_ne_b ol.hpa.1 ol.hpb.1

lemma J_connected (ol : OneLeafCtx ctx) : (leafDeletedCrossingGraph H ol.c).Connected :=
  leafDeleted_connected ctx.deg_two_or_three ctx.ports_nonadj ol.hmax ctx.hconn

lemma J_min_deg (ol : OneLeafCtx ctx) (v : {x : V // x ∉ crossingLeaves H ol.c}) :
    2 ≤ (leafDeletedCrossingGraph H ol.c).degree v :=
  leafDeleted_min_degree_two ctx.deg_two_or_three ctx.ports_nonadj ol.hmax v

lemma J_exists_high (ol : OneLeafCtx ctx) :
    ∃ v : {x : V // x ∉ crossingLeaves H ol.c},
      3 ≤ (leafDeletedCrossingGraph H ol.c).degree v :=
  ctx.leafDeleted_exists_deg_ge_three ol.hmax ⟨ol.p, ol.p_mem_leaves⟩

lemma J_card (ol : OneLeafCtx ctx) :
    Fintype.card {x : V // x ∉ crossingLeaves H ol.c} = 4 * k - 2 := by
  have hk2 := ctx.k_ge_two
  have h1 : Fintype.card {x : V // x ∉ crossingLeaves H ol.c} =
      (Finset.univ \ ({ol.p} : Finset V)).card := by
    rw [Fintype.card_subtype, ol.hleaves]; congr 1; ext x; simp
  rw [h1, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Finset.card_singleton, ctx.hcard]
  omega

lemma J_deg_eq (ol : OneLeafCtx ctx) (v : {x : V // x ∉ crossingLeaves H ol.c}) :
    (leafDeletedCrossingGraph H ol.c).degree v =
      (crossingGraph H ol.c).degree v.1 - if v.1 = ol.a then 1 else 0 := by
  rw [leafDeleted_degree_eq]
  have hdiff : (crossingGraph H ol.c).neighborFinset v.1 \ crossingLeaves H ol.c =
      (crossingGraph H ol.c).neighborFinset v.1 \ {ol.p} := congrArg _ ol.hleaves
  rw [hdiff]
  by_cases hva : v.1 = ol.a
  · rw [if_pos hva]
    have hp_mem : ol.p ∈ (crossingGraph H ol.c).neighborFinset v.1 := by
      rw [hva, SimpleGraph.mem_neighborFinset]; exact (crossingGraph H ol.c).symm.symm _ _ ol.hpa
    rw [Finset.card_sdiff, Finset.singleton_inter_of_mem hp_mem, Finset.card_singleton,
      SimpleGraph.card_neighborFinset_eq_degree]
  · rw [if_neg hva, Nat.sub_zero]
    have hp_not : ol.p ∉ (crossingGraph H ol.c).neighborFinset v.1 := by
      intro hmem
      rw [SimpleGraph.mem_neighborFinset] at hmem
      have hv_mem : v.1 ∈ (crossingGraph H ol.c).neighborFinset ol.p :=
        (SimpleGraph.mem_neighborFinset _ _ _).mpr ((crossingGraph H ol.c).symm.symm _ _ hmem)
      rw [ol.p_neighborFinset_F, Finset.mem_singleton] at hv_mem
      exact hva hv_mem
    rw [Finset.card_sdiff, Finset.singleton_inter_of_notMem hp_not, Finset.card_empty, Nat.sub_zero,
      SimpleGraph.card_neighborFinset_eq_degree]

lemma J_deg_le_three (ol : OneLeafCtx ctx) (v : {x : V // x ∉ crossingLeaves H ol.c}) :
    (leafDeletedCrossingGraph H ol.c).degree v ≤ 3 := by
  rw [ol.J_deg_eq]
  have hsum := degree_crossing_add_noncrossing H ol.c v.1
  have hsub := ctx.subcubic v.1
  omega

lemma J_deg_a (ol : OneLeafCtx ctx) :
    (leafDeletedCrossingGraph H ol.c).degree ⟨ol.a, ol.a_not_leaf⟩ = 2 := by
  rw [ol.J_deg_eq]; simp [ol.a_deg.2.1]

lemma J_deg_b (ol : OneLeafCtx ctx) :
    (leafDeletedCrossingGraph H ol.c).degree ⟨ol.b, ol.b_not_leaf⟩ = 2 := by
  rw [ol.J_deg_eq]; simp [ol.a_ne_b.symm, ol.b_deg.2.1]

lemma J_deg_q (ol : OneLeafCtx ctx) :
    (leafDeletedCrossingGraph H ol.c).degree ⟨ol.q, ol.q_not_leaf⟩ = 2 := by
  have hqa : ol.q ≠ ol.a := fun h => by have := ol.q_deg_H; have := ol.a_deg.1; rw [h] at *; omega
  rw [ol.J_deg_eq]; simp [hqa, ol.q_deg_F.1]

lemma J_deg_r (ol : OneLeafCtx ctx) :
    (leafDeletedCrossingGraph H ol.c).degree ⟨ol.r, ol.r_not_leaf⟩ = 2 := by
  have hra : ol.r ≠ ol.a := fun h => by have := ol.r_deg_H; have := ol.a_deg.1; rw [h] at *; omega
  rw [ol.J_deg_eq]; simp [hra, ol.r_deg_F.1]

lemma J_high_props (ol : OneLeafCtx ctx)
    {v : {x : V // x ∉ crossingLeaves H ol.c}}
    (hv : 3 ≤ (leafDeletedCrossingGraph H ol.c).degree v) :
    (leafDeletedCrossingGraph H ol.c).degree v = 3 ∧
      H.degree v.1 = 3 ∧
      (crossingGraph H ol.c).degree v.1 = 3 ∧
      (noncrossingGraph H ol.c).degree v.1 = 0 ∧
      switchSlack H ol.c v.1 = 3 ∧
      v.1 ≠ ol.p ∧ v.1 ≠ ol.a ∧ v.1 ≠ ol.b ∧ v.1 ≠ ol.q ∧ v.1 ≠ ol.r := by
  have hle := ol.J_deg_le_three v
  have hJ3 : (leafDeletedCrossingGraph H ol.c).degree v = 3 := by omega
  have hvp : v.1 ≠ ol.p := (ol.not_leaf_iff v.1).mp v.2
  have hva : v.1 ≠ ol.a := fun h => by
    have : v = ⟨ol.a, ol.a_not_leaf⟩ := Subtype.ext h
    rw [this, ol.J_deg_a] at hJ3; omega
  have hvb : v.1 ≠ ol.b := fun h => by
    have : v = ⟨ol.b, ol.b_not_leaf⟩ := Subtype.ext h
    rw [this, ol.J_deg_b] at hJ3; omega
  have hvq : v.1 ≠ ol.q := fun h => by
    have : v = ⟨ol.q, ol.q_not_leaf⟩ := Subtype.ext h
    rw [this, ol.J_deg_q] at hJ3; omega
  have hvr : v.1 ≠ ol.r := fun h => by
    have : v = ⟨ol.r, ol.r_not_leaf⟩ := Subtype.ext h
    rw [this, ol.J_deg_r] at hJ3; omega
  have hF3 : (crossingGraph H ol.c).degree v.1 = 3 := by
    have := ol.J_deg_eq v
    simp only [hva, ↓reduceIte, Nat.sub_zero] at this
    omega
  have hH3 : H.degree v.1 = 3 := by
    rcases ctx.deg_two_or_three v.1 with h2 | h3
    · rcases (ol.deg_two_iff_pqr v.1).mp h2 with h | h | h
      · exact (hvp h).elim
      · exact (hvq h).elim
      · exact (hvr h).elim
    · exact h3
  have hsum := degree_crossing_add_noncrossing H ol.c v.1
  have hN0 : (noncrossingGraph H ol.c).degree v.1 = 0 := by omega
  have hsl : switchSlack H ol.c v.1 = 3 := by unfold switchSlack; omega
  exact ⟨hJ3, hH3, hF3, hN0, hsl, hvp, hva, hvb, hvq, hvr⟩

lemma J_ord_low_props (ol : OneLeafCtx ctx)
    {v : {x : V // x ∉ crossingLeaves H ol.c}}
    (hv2 : (leafDeletedCrossingGraph H ol.c).degree v = 2)
    (hva : v.1 ≠ ol.a) (_hvb : v.1 ≠ ol.b) (hvq : v.1 ≠ ol.q) (hvr : v.1 ≠ ol.r) :
    H.degree v.1 = 3 ∧
      (crossingGraph H ol.c).degree v.1 = 2 ∧
      (noncrossingGraph H ol.c).degree v.1 = 1 ∧
      switchSlack H ol.c v.1 = 1 := by
  have hvp : v.1 ≠ ol.p := (ol.not_leaf_iff v.1).mp v.2
  have hH3 : H.degree v.1 = 3 := by
    rcases ctx.deg_two_or_three v.1 with h2 | h3
    · rcases (ol.deg_two_iff_pqr v.1).mp h2 with h | h | h
      · exact (hvp h).elim
      · exact (hvq h).elim
      · exact (hvr h).elim
    · exact h3
  have hF2 : (crossingGraph H ol.c).degree v.1 = 2 := by
    have := ol.J_deg_eq v
    simp only [hva, ↓reduceIte, Nat.sub_zero] at this
    omega
  have hsum := degree_crossing_add_noncrossing H ol.c v.1
  have hN1 : (noncrossingGraph H ol.c).degree v.1 = 1 := by omega
  have hsl : switchSlack H ol.c v.1 = 1 := by unfold switchSlack; omega
  exact ⟨hH3, hF2, hN1, hsl⟩

/-- Effective switch slack in `H - p`: 2 for roots `a, b` and ports `q, r`, 1 for ordinary lows,
3 for high vertices. -/
def effSlack (ol : OneLeafCtx ctx) (v : V) : ℤ :=
  if v = ol.a ∨ v = ol.b then 2 else switchSlack H ol.c v

lemma effSlack_eq_two_of_root (ol : OneLeafCtx ctx) {v : V} (hv : v = ol.a ∨ v = ol.b) :
    ol.effSlack v = 2 := by
  unfold effSlack; rw [if_pos hv]

lemma effSlack_q (ol : OneLeafCtx ctx) : ol.effSlack ol.q = 2 := by
  have hqa : ol.q ≠ ol.a := fun h => by have := ol.q_deg_H; have := ol.a_deg.1; rw [h] at *; omega
  have hqb : ol.q ≠ ol.b := fun h => by have := ol.q_deg_H; have := ol.b_deg.1; rw [h] at *; omega
  unfold effSlack switchSlack
  have := ol.q_deg_F
  simp only [hqa, hqb, or_self, ↓reduceIte]
  omega

lemma effSlack_r (ol : OneLeafCtx ctx) : ol.effSlack ol.r = 2 := by
  have hra : ol.r ≠ ol.a := fun h => by have := ol.r_deg_H; have := ol.a_deg.1; rw [h] at *; omega
  have hrb : ol.r ≠ ol.b := fun h => by have := ol.r_deg_H; have := ol.b_deg.1; rw [h] at *; omega
  unfold effSlack switchSlack
  have := ol.r_deg_F
  simp only [hra, hrb, or_self, ↓reduceIte]
  omega

lemma effSlack_high (ol : OneLeafCtx ctx)
    {v : {x : V // x ∉ crossingLeaves H ol.c}}
    (hv : 3 ≤ (leafDeletedCrossingGraph H ol.c).degree v) :
    ol.effSlack v.1 = 3 := by
  obtain ⟨_, _, _, _, hsl, _, hva, hvb, _, _⟩ := ol.J_high_props hv
  unfold effSlack
  simp [hva, hvb, hsl]

lemma effSlack_ord_low (ol : OneLeafCtx ctx)
    {v : {x : V // x ∉ crossingLeaves H ol.c}}
    (hv2 : (leafDeletedCrossingGraph H ol.c).degree v = 2)
    (hva : v.1 ≠ ol.a) (hvb : v.1 ≠ ol.b) (hvq : v.1 ≠ ol.q) (hvr : v.1 ≠ ol.r) :
    ol.effSlack v.1 = 1 := by
  obtain ⟨_, _, _, hsl⟩ := ol.J_ord_low_props hv2 hva hvb hvq hvr
  unfold effSlack
  simp [hva, hvb, hsl]

/-- Optimal restoration cut when switching `U ⊆ V \ {p}`: also flip `p` iff `a ∈ U` and `b ∉ U`. -/
def optRestoreCut (ol : OneLeafCtx ctx) (U : Finset V) : V → Bool :=
  if ol.a ∈ U ∧ ol.b ∉ U then switchCut ol.c (insert ol.p U) else switchCut ol.c U

/-- Exact switch loss formula for `optRestoreCut` on any `U` avoiding `p`. -/
lemma optRestoreCut_loss (ol : OneLeafCtx ctx) {U : Finset V} (hpU : ol.p ∉ U) :
    (cutSize H ol.c : ℤ) - (cutSize H (ol.optRestoreCut U) : ℤ) =
      (∑ x ∈ U, ol.effSlack x) -
      (if (ol.a ∈ U ∧ ol.b ∉ U) ∨ (ol.b ∈ U ∧ ol.a ∉ U) then (1 : ℤ) else 0) -
      2 * (edgeCountIn (crossingGraph H ol.c) U : ℤ) +
      2 * (edgeCountIn (noncrossingGraph H ol.c) U : ℤ) := by
  have hsl_p : switchSlack H ol.c ol.p = 0 := by unfold switchSlack; have := ol.p_deg; omega
  have hsl_a : switchSlack H ol.c ol.a = 3 := by unfold switchSlack; have := ol.a_deg; omega
  have hsl_b : switchSlack H ol.c ol.b = 1 := by unfold switchSlack; have := ol.b_deg; omega
  have hsum_diff : (∑ x ∈ U, switchSlack H ol.c x) =
      (∑ x ∈ U, ol.effSlack x) + (if ol.a ∈ U then (1 : ℤ) else 0) -
      (if ol.b ∈ U then (1 : ℤ) else 0) := by
    have hpt : ∀ x ∈ U, switchSlack H ol.c x =
        ol.effSlack x + (if x = ol.a then (1 : ℤ) else 0) - (if x = ol.b then (1 : ℤ) else 0) := by
      intro x _
      unfold effSlack
      by_cases hxa : x = ol.a
      · subst hxa; simp [ol.a_ne_b, hsl_a]
      · by_cases hxb : x = ol.b
        · subst hxb; simp [hxa, hsl_b]
        · simp [hxa, hxb]
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have ha_sum : ∑ x ∈ U, (if x = ol.a then (1 : ℤ) else 0) = if ol.a ∈ U then 1 else 0 := by
      simp [Finset.sum_ite_eq']
    have hb_sum : ∑ x ∈ U, (if x = ol.b then (1 : ℤ) else 0) = if ol.b ∈ U then 1 else 0 := by
      simp [Finset.sum_ite_eq']
    rw [ha_sum, hb_sum]
  by_cases hab : ol.a ∈ U ∧ ol.b ∉ U
  · unfold optRestoreCut
    rw [if_pos hab, switchCut_cutSize_loss]
    rw [Finset.sum_insert hpU, hsl_p, zero_add, hsum_diff]
    have hF_ins : edgeCountIn (crossingGraph H ol.c) (insert ol.p U) =
        edgeCountIn (crossingGraph H ol.c) U + 1 := by
      have h2 := two_mul_edgeCountIn (crossingGraph H ol.c) (insert ol.p U)
      have h2' := two_mul_edgeCountIn (crossingGraph H ol.c) U
      rw [Finset.sum_insert hpU] at h2
      have hp_cnt : ((crossingGraph H ol.c).neighborFinset ol.p ∩ insert ol.p U).card = 1 := by
        rw [ol.p_neighborFinset_F]
        have : ({ol.a} : Finset V) ∩ insert ol.p U = {ol.a} := by
          ext z; simp [hab.1]
        rw [this, Finset.card_singleton]
      have hU_cnt : ∑ u ∈ U, ((crossingGraph H ol.c).neighborFinset u ∩ insert ol.p U).card =
          (∑ u ∈ U, ((crossingGraph H ol.c).neighborFinset u ∩ U).card) + 1 := by
        have hstep : ∀ u ∈ U, ((crossingGraph H ol.c).neighborFinset u ∩ insert ol.p U).card =
            ((crossingGraph H ol.c).neighborFinset u ∩ U).card + if u = ol.a then 1 else 0 := by
          intro u _
          by_cases hua : u = ol.a
          · subst hua
            have hp_adj : ol.p ∈ (crossingGraph H ol.c).neighborFinset ol.a :=
              (SimpleGraph.mem_neighborFinset _ _ _).mpr ((crossingGraph H ol.c).symm.symm _ _ ol.hpa)
            have heq : (crossingGraph H ol.c).neighborFinset ol.a ∩ insert ol.p U =
                insert ol.p ((crossingGraph H ol.c).neighborFinset ol.a ∩ U) := by
              ext z; simp only [Finset.mem_inter, Finset.mem_insert]
              constructor
              · rintro ⟨hz, rfl | hzU⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨hz, hzU⟩
              · rintro (rfl | ⟨hz, hzU⟩)
                · exact ⟨hp_adj, Or.inl rfl⟩
                · exact ⟨hz, Or.inr hzU⟩
            rw [heq, Finset.card_insert_of_notMem (by simp [hpU]), if_pos rfl]
          · have hp_not : ol.p ∉ (crossingGraph H ol.c).neighborFinset u := by
              intro hm
              rw [SimpleGraph.mem_neighborFinset] at hm
              have hu_m : u ∈ (crossingGraph H ol.c).neighborFinset ol.p :=
                (SimpleGraph.mem_neighborFinset _ _ _).mpr ((crossingGraph H ol.c).symm.symm _ _ hm)
              rw [ol.p_neighborFinset_F, Finset.mem_singleton] at hu_m
              exact hua hu_m
            have heq : (crossingGraph H ol.c).neighborFinset u ∩ insert ol.p U =
                (crossingGraph H ol.c).neighborFinset u ∩ U := by
              ext z; simp only [Finset.mem_inter, Finset.mem_insert]
              constructor
              · rintro ⟨hz, rfl | hzU⟩
                · exact (hp_not hz).elim
                · exact ⟨hz, hzU⟩
              · rintro ⟨hz, hzU⟩; exact ⟨hz, Or.inr hzU⟩
            rw [heq, if_neg hua, add_zero]
        rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
        simp [Finset.sum_ite_eq', hab.1]
      omega
    have hN_ins : edgeCountIn (noncrossingGraph H ol.c) (insert ol.p U) =
        edgeCountIn (noncrossingGraph H ol.c) U := by
      have h2 := two_mul_edgeCountIn (noncrossingGraph H ol.c) (insert ol.p U)
      have h2' := two_mul_edgeCountIn (noncrossingGraph H ol.c) U
      rw [Finset.sum_insert hpU] at h2
      have hp_cnt : ((noncrossingGraph H ol.c).neighborFinset ol.p ∩ insert ol.p U).card = 0 := by
        rw [ol.p_neighborFinset_N, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro z hz
        simp only [Finset.mem_inter, Finset.mem_singleton, Finset.mem_insert] at hz
        rcases hz with ⟨rfl, hbp | hbU⟩
        · exact ol.p_ne_b hbp.symm
        · exact hab.2 hbU
      have hU_cnt : ∑ u ∈ U, ((noncrossingGraph H ol.c).neighborFinset u ∩ insert ol.p U).card =
          ∑ u ∈ U, ((noncrossingGraph H ol.c).neighborFinset u ∩ U).card := by
        refine Finset.sum_congr rfl fun u hu => ?_
        have hub : u ≠ ol.b := fun h => hab.2 (h ▸ hu)
        have hp_not : ol.p ∉ (noncrossingGraph H ol.c).neighborFinset u := by
          intro hm
          rw [SimpleGraph.mem_neighborFinset] at hm
          have hu_m : u ∈ (noncrossingGraph H ol.c).neighborFinset ol.p :=
            (SimpleGraph.mem_neighborFinset _ _ _).mpr ((noncrossingGraph H ol.c).symm.symm _ _ hm)
          rw [ol.p_neighborFinset_N, Finset.mem_singleton] at hu_m
          exact hub hu_m
        congr 1; ext z; simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨hz, rfl | hzU⟩
          · exact (hp_not hz).elim
          · exact ⟨hz, hzU⟩
        · rintro ⟨hz, hzU⟩; exact ⟨hz, Or.inr hzU⟩
      omega
    rw [hF_ins, hN_ins]
    simp only [hab.1, hab.2, not_false_eq_true, and_self, true_or, ↓reduceIte]
    push_cast
    ring
  · unfold optRestoreCut
    rw [if_neg hab, switchCut_cutSize_loss, hsum_diff]
    by_cases ha : ol.a ∈ U
    · have hb : ol.b ∈ U := by tauto
      simp only [ha, hb, not_true_eq_false, and_false, or_self, ↓reduceIte]; ring
    · by_cases hb : ol.b ∈ U
      · simp only [ha, hb, not_false_eq_true, and_self, or_true, ↓reduceIte]; ring
      · simp only [ha, hb, false_and, or_self, ↓reduceIte]; ring

lemma optRestoreCut_loss_nonneg (ol : OneLeafCtx ctx) {U : Finset V} (hpU : ol.p ∉ U) :
    0 ≤ (∑ x ∈ U, ol.effSlack x) -
      (if (ol.a ∈ U ∧ ol.b ∉ U) ∨ (ol.b ∈ U ∧ ol.a ∉ U) then (1 : ℤ) else 0) -
      2 * (edgeCountIn (crossingGraph H ol.c) U : ℤ) +
      2 * (edgeCountIn (noncrossingGraph H ol.c) U : ℤ) := by
  rw [← ol.optRestoreCut_loss hpU]
  have hle := ol.hmax (ol.optRestoreCut U)
  omega

lemma optRestoreCut_isMaxCut (ol : OneLeafCtx ctx) {U : Finset V} (hpU : ol.p ∉ U)
    (hle : (∑ x ∈ U, ol.effSlack x) -
      (if (ol.a ∈ U ∧ ol.b ∉ U) ∨ (ol.b ∈ U ∧ ol.a ∉ U) then (1 : ℤ) else 0) -
      2 * (edgeCountIn (crossingGraph H ol.c) U : ℤ) +
      2 * (edgeCountIn (noncrossingGraph H ol.c) U : ℤ) ≤ 0) :
    IsMaxCut H (ol.optRestoreCut U) := by
  have hloss := ol.optRestoreCut_loss hpU
  have hmax := ol.hmax (ol.optRestoreCut U)
  have heq : cutSize H (ol.optRestoreCut U) = cutSize H ol.c := by omega
  intro c'
  rw [heq]
  exact ol.hmax c'

/-- Step 1(d): `J = F - p` has `hyChargedCount = 2`, with the two charged low components
being precisely `C_q` (containing `q`) and `C_r` (containing `r`); every other low
component of `J` has order at most 2. -/
def compQ (ol : OneLeafCtx ctx) :
    (lowSubgraph (leafDeletedCrossingGraph H ol.c)).ConnectedComponent :=
  (lowSubgraph (leafDeletedCrossingGraph H ol.c)).connectedComponentMk
    ⟨⟨ol.q, ol.q_not_leaf⟩, ol.J_deg_q⟩

def compR (ol : OneLeafCtx ctx) :
    (lowSubgraph (leafDeletedCrossingGraph H ol.c)).ConnectedComponent :=
  (lowSubgraph (leafDeletedCrossingGraph H ol.c)).connectedComponentMk
    ⟨⟨ol.r, ol.r_not_leaf⟩, ol.J_deg_r⟩

lemma q_mem_compQ (ol : OneLeafCtx ctx) :
    ⟨ol.q, ol.q_not_leaf⟩ ∈ lowCompVerts (leafDeletedCrossingGraph H ol.c) ol.compQ :=
  (mem_lowCompVerts _ _ _).mpr ⟨ol.J_deg_q, rfl⟩

lemma r_mem_compR (ol : OneLeafCtx ctx) :
    ⟨ol.r, ol.r_not_leaf⟩ ∈ lowCompVerts (leafDeletedCrossingGraph H ol.c) ol.compR :=
  (mem_lowCompVerts _ _ _).mpr ⟨ol.J_deg_r, rfl⟩

/-- Step 1(e): Any 4-vertex low path `v₀ - v₁ - v₂ - v₃` in `(leafDeletedCrossingGraph H ol.c) = F - p` must have the two
roots `{a, b}` at its two endpoints `v₀, v₃`. -/
lemma step1_four_path_has_both_roots_of_ne (ol : OneLeafCtx ctx)
    (hQR_ne : ol.compQ ≠ ol.compR)
    {v₀ v₁ v₂ v₃ : {x : V // x ∉ crossingLeaves H ol.c}}
    (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h13 : v₁ ≠ v₃)
    (h01 : (leafDeletedCrossingGraph H ol.c).Adj v₀ v₁)
    (h12 : (leafDeletedCrossingGraph H ol.c).Adj v₁ v₂)
    (h23 : (leafDeletedCrossingGraph H ol.c).Adj v₂ v₃)
    (hd0 : (leafDeletedCrossingGraph H ol.c).degree v₀ = 2)
    (hd1 : (leafDeletedCrossingGraph H ol.c).degree v₁ = 2)
    (hd2 : (leafDeletedCrossingGraph H ol.c).degree v₂ = 2)
    (hd3 : (leafDeletedCrossingGraph H ol.c).degree v₃ = 2) :
    (v₀.1 = ol.a ∧ v₃.1 = ol.b) ∨ (v₀.1 = ol.b ∧ v₃.1 = ol.a) := by
  have h01_ne : v₀ ≠ v₁ := (leafDeletedCrossingGraph H ol.c).ne_of_adj h01
  have h12_ne : v₁ ≠ v₂ := (leafDeletedCrossingGraph H ol.c).ne_of_adj h12
  have h23_ne : v₂ ≠ v₃ := (leafDeletedCrossingGraph H ol.c).ne_of_adj h23
  -- All 4 lie in the same low component, so at most one of `{q, r}` lies in `{v₀, v₁, v₂, v₃}`.
  let C := (lowSubgraph (leafDeletedCrossingGraph H ol.c)).connectedComponentMk ⟨v₀, hd0⟩
  have hm0 : v₀ ∈ lowCompVerts (leafDeletedCrossingGraph H ol.c) C := (mem_lowCompVerts (leafDeletedCrossingGraph H ol.c) C v₀).mpr ⟨hd0, rfl⟩
  have hm1 : v₁ ∈ lowCompVerts (leafDeletedCrossingGraph H ol.c) C := mem_lowCompVerts_of_adj hm0 h01 hd1
  have hm2 : v₂ ∈ lowCompVerts (leafDeletedCrossingGraph H ol.c) C := mem_lowCompVerts_of_adj hm1 h12 hd2
  have hm3 : v₃ ∈ lowCompVerts (leafDeletedCrossingGraph H ol.c) C := mem_lowCompVerts_of_adj hm2 h23 hd3
  have hnot_both_qr : ¬ (ol.q ∈ ({v₀.1, v₁.1, v₂.1, v₃.1} : Finset V) ∧
      ol.r ∈ ({v₀.1, v₁.1, v₂.1, v₃.1} : Finset V)) := by
    rintro ⟨hqm, hrm⟩
    have hqC : ⟨ol.q, ol.q_not_leaf⟩ ∈ lowCompVerts (leafDeletedCrossingGraph H ol.c) C := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
      rcases hqm with h | h | h | h
      · exact (Subtype.ext h.symm : v₀ = ⟨ol.q, ol.q_not_leaf⟩) ▸ hm0
      · exact (Subtype.ext h.symm : v₁ = ⟨ol.q, ol.q_not_leaf⟩) ▸ hm1
      · exact (Subtype.ext h.symm : v₂ = ⟨ol.q, ol.q_not_leaf⟩) ▸ hm2
      · exact (Subtype.ext h.symm : v₃ = ⟨ol.q, ol.q_not_leaf⟩) ▸ hm3
    have hrC : ⟨ol.r, ol.r_not_leaf⟩ ∈ lowCompVerts (leafDeletedCrossingGraph H ol.c) C := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hrm
      rcases hrm with h | h | h | h
      · exact (Subtype.ext h.symm : v₀ = ⟨ol.r, ol.r_not_leaf⟩) ▸ hm0
      · exact (Subtype.ext h.symm : v₁ = ⟨ol.r, ol.r_not_leaf⟩) ▸ hm1
      · exact (Subtype.ext h.symm : v₂ = ⟨ol.r, ol.r_not_leaf⟩) ▸ hm2
      · exact (Subtype.ext h.symm : v₃ = ⟨ol.r, ol.r_not_leaf⟩) ▸ hm3
    exact hQR_ne ((lowCompVerts_eq_of_mem ol.q_mem_compQ hqC).trans
      (lowCompVerts_eq_of_mem hrC ol.r_mem_compR))
  -- Build `U = {v₀.1, v₁.1, v₂.1, v₃.1}` and apply `optRestoreCut_loss_nonneg`.
  let U : Finset V := {v₀.1, v₁.1, v₂.1, v₃.1}
  have hpU : ol.p ∉ U := by
    simp only [U, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨((ol.not_leaf_iff v₀.1).mp v₀.2).symm, ((ol.not_leaf_iff v₁.1).mp v₁.2).symm,
      ((ol.not_leaf_iff v₂.1).mp v₂.2).symm, ((ol.not_leaf_iff v₃.1).mp v₃.2).symm⟩
  have hv01 : v₀.1 ≠ v₁.1 := fun h => h01_ne (Subtype.ext h)
  have hv02 : v₀.1 ≠ v₂.1 := fun h => h02 (Subtype.ext h)
  have hv03 : v₀.1 ≠ v₃.1 := fun h => h03 (Subtype.ext h)
  have hv12 : v₁.1 ≠ v₂.1 := fun h => h12_ne (Subtype.ext h)
  have hv13 : v₁.1 ≠ v₃.1 := fun h => h13 (Subtype.ext h)
  have hv23 : v₂.1 ≠ v₃.1 := fun h => h23_ne (Subtype.ext h)
  have hF_ge3 : 3 ≤ edgeCountIn (crossingGraph H ol.c) U := by
    let E : Finset (Sym2 V) := {s(v₀.1, v₁.1), s(v₁.1, v₂.1), s(v₂.1, v₃.1)}
    have hEcard : E.card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair]
      · intro heq; rw [Sym2.eq_iff] at heq; rcases heq with ⟨h, _⟩ | ⟨_, h⟩ <;> contradiction
      · simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, not_or]
        exact ⟨⟨fun h => hv01 h.1, fun h => hv02 h.1⟩, ⟨fun h => hv02 h.1, fun h => hv03 h.1⟩⟩
    rw [← hEcard]
    apply card_le_edgeCountIn
    intro e he
    simp only [E, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact mk_mem_edgeCountIn_filter h01 (by simp [U]) (by simp [U])
    · exact mk_mem_edgeCountIn_filter h12 (by simp [U]) (by simp [U])
    · exact mk_mem_edgeCountIn_filter h23 (by simp [U]) (by simp [U])
  have hN_zero : edgeCountIn (noncrossingGraph H ol.c) U = 0 := by
    apply edgeCountIn_eq_zero_of_indep
    have hc02 : ol.c v₀.1 = ol.c v₂.1 := bool_eq_of_ne_of_ne h01.2 h12.2.symm
    have hc03 : ol.c v₀.1 ≠ ol.c v₃.1 := hc02 ▸ h23.2
    have hnot02 : ¬ H.Adj v₀.1 v₂.1 := not_adj_of_cliqueFree_three ctx.htf h01.1 h12.1
    have hnot13 : ¬ H.Adj v₁.1 v₃.1 := not_adj_of_cliqueFree_three ctx.htf h12.1 h23.1
    intro x hx y hy hnc
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    · exact (noncrossingGraph H ol.c).loopless.irrefl _ hnc
    · exact h01.2 hnc.2
    · exact hnot02 hnc.1
    · exact hc03 hnc.2
    · exact h01.2 hnc.2.symm
    · exact (noncrossingGraph H ol.c).loopless.irrefl _ hnc
    · exact h12.2 hnc.2
    · exact hnot13 hnc.1
    · exact hnot02 (H.symm.symm _ _ hnc.1)
    · exact h12.2 hnc.2.symm
    · exact (noncrossingGraph H ol.c).loopless.irrefl _ hnc
    · exact h23.2 hnc.2
    · exact hc03 hnc.2.symm
    · exact hnot13 (H.symm.symm _ _ hnc.1)
    · exact h23.2 hnc.2.symm
    · exact (noncrossingGraph H ol.c).loopless.irrefl _ hnc
  -- Bound `∑ x ∈ U, effSlack x`: each vertex has `effSlack = 1 + (1 if x ∈ {a, b, q, r} else 0)`.
  have heff_le : ∀ v ∈ U, ol.effSlack v ≤
      1 + (if v = ol.a then (1 : ℤ) else 0) + (if v = ol.b then 1 else 0) +
      (if v = ol.q then 1 else 0) + (if v = ol.r then 1 else 0) := by
    intro v hv
    have hdeg2 : ∃ hL : v ∉ crossingLeaves H ol.c, (leafDeletedCrossingGraph H ol.c).degree ⟨v, hL⟩ = 2 := by
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact ⟨v₀.2, hd0⟩
      · exact ⟨v₁.2, hd1⟩
      · exact ⟨v₂.2, hd2⟩
      · exact ⟨v₃.2, hd3⟩
    obtain ⟨hL, h2⟩ := hdeg2
    by_cases ha : v = ol.a
    · rw [ol.effSlack_eq_two_of_root (Or.inl ha), if_pos ha]; split_ifs <;> omega
    · by_cases hb : v = ol.b
      · rw [ol.effSlack_eq_two_of_root (Or.inr hb), if_neg ha, if_pos hb]; split_ifs <;> omega
      · by_cases hq : v = ol.q
        · subst hq; rw [ol.effSlack_q, if_neg ha, if_neg hb, if_pos rfl]; split_ifs <;> omega
        · by_cases hr : v = ol.r
          · subst hr; rw [ol.effSlack_r, if_neg ha, if_neg hb, if_neg hq, if_pos rfl]; omega
          · rw [ol.effSlack_ord_low (v := ⟨v, hL⟩) h2 ha hb hq hr]; simp [ha, hb, hq, hr]
  have hUcard : U.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hv01, hv02, hv03]),
      Finset.card_insert_of_notMem (by simp [hv12, hv13]), Finset.card_pair hv23]
  have hsum_le : ∑ v ∈ U, ol.effSlack v ≤
      4 + (if ol.a ∈ U then (1 : ℤ) else 0) + (if ol.b ∈ U then 1 else 0) +
      (if ol.q ∈ U then 1 else 0) + (if ol.r ∈ U then 1 else 0) := by
    calc ∑ v ∈ U, ol.effSlack v
        ≤ ∑ v ∈ U, (1 + (if v = ol.a then (1 : ℤ) else 0) + (if v = ol.b then 1 else 0) +
            (if v = ol.q then 1 else 0) + (if v = ol.r then 1 else 0)) :=
          Finset.sum_le_sum heff_le
      _ = 4 + (if ol.a ∈ U then (1 : ℤ) else 0) + (if ol.b ∈ U then 1 else 0) +
            (if ol.q ∈ U then 1 else 0) + (if ol.r ∈ U then 1 else 0) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, hUcard, nsmul_eq_mul, mul_one,
            Finset.sum_ite_eq']
          norm_num
  have hloss := ol.optRestoreCut_loss_nonneg hpU
  have hqr_le : (if ol.q ∈ U then (1 : ℤ) else 0) + (if ol.r ∈ U then 1 else 0) ≤ 1 := by
    by_cases hq : ol.q ∈ U <;> by_cases hr : ol.r ∈ U
    · exact (hnot_both_qr ⟨hq, hr⟩).elim
    · simp [hq, hr]
    · simp [hq, hr]
    · simp [hq, hr]
  have hab_in : ol.a ∈ U ∧ ol.b ∈ U := by
    by_cases ha : ol.a ∈ U <;> by_cases hb : ol.b ∈ U
    · exact ⟨ha, hb⟩
    · simp only [ha, hb, not_false_eq_true, and_self, true_or, ↓reduceIte] at hloss hsum_le; omega
    · simp only [ha, hb, not_false_eq_true, and_self, or_true, ↓reduceIte] at hloss hsum_le; omega
    · simp only [ha, hb, or_self, ↓reduceIte] at hloss hsum_le; omega
  -- Now `a, b ∈ {v₀.1, v₁.1, v₂.1, v₃.1}`, have opposite colors, and are nonadjacent in `H`.
  have hc02 : ol.c v₀.1 = ol.c v₂.1 := bool_eq_of_ne_of_ne h01.2 h12.2.symm
  have hc13 : ol.c v₁.1 = ol.c v₃.1 := bool_eq_of_ne_of_ne h12.2 h23.2.symm
  have hcol_ab := ol.col_a_ne_b
  have hnot_ab := ol.not_adj_a_b
  obtain ⟨haU, hbU⟩ := hab_in
  simp only [U, Finset.mem_insert, Finset.mem_singleton] at haU hbU
  rcases haU with ha | ha | ha | ha <;> rcases hbU with hb | hb | hb | hb
  · exact (ol.a_ne_b (ha.trans hb.symm)).elim
  · exact (hnot_ab (ha ▸ hb ▸ h01.1)).elim
  · exact (hcol_ab (ha ▸ hb ▸ hc02)).elim
  · exact Or.inl ⟨ha.symm, hb.symm⟩
  · exact (hnot_ab (ha ▸ hb ▸ H.symm.symm _ _ h01.1)).elim
  · exact (ol.a_ne_b (ha.trans hb.symm)).elim
  · exact (hnot_ab (ha ▸ hb ▸ h12.1)).elim
  · exact (hcol_ab (ha ▸ hb ▸ hc13)).elim
  · exact (hcol_ab (ha ▸ hb ▸ hc02.symm)).elim
  · exact (hnot_ab (ha ▸ hb ▸ H.symm.symm _ _ h12.1)).elim
  · exact (ol.a_ne_b (ha.trans hb.symm)).elim
  · exact (hnot_ab (ha ▸ hb ▸ h23.1)).elim
  · exact Or.inr ⟨hb.symm, ha.symm⟩
  · exact (hcol_ab (ha ▸ hb ▸ hc13.symm)).elim
  · exact (hnot_ab (ha ▸ hb ▸ H.symm.symm _ _ h23.1)).elim
  · exact (ol.a_ne_b (ha.trans hb.symm)).elim


lemma step1_two_charged_components (ol : OneLeafCtx ctx) :
    hyChargedCount (leafDeletedCrossingGraph H ol.c) = 2 ∧
    ol.compQ ≠ ol.compR ∧
    IsChargedLowComp (leafDeletedCrossingGraph H ol.c) ol.compQ ∧
    IsChargedLowComp (leafDeletedCrossingGraph H ol.c) ol.compR ∧
    (∀ C, IsChargedLowComp (leafDeletedCrossingGraph H ol.c) C ↔ C = ol.compQ ∨ C = ol.compR) ∧
    (∀ C, C ≠ ol.compQ → C ≠ ol.compR →
      (lowCompVerts (leafDeletedCrossingGraph H ol.c) C).card ≤ 2) := by
  classical
  -- Every component `C` with `|C| ≥ 3` contains `q` or `r`, hence equals `compQ` or `compR`.
  have hge3_eq : ∀ C : (lowSubgraph (leafDeletedCrossingGraph H ol.c)).ConnectedComponent,
      3 ≤ (lowCompVerts (leafDeletedCrossingGraph H ol.c) C).card → C = ol.compQ ∨ C = ol.compR := by
    intro C hge3
    obtain ⟨_, p, _, _, hp_inj, hp_mem, hp_adj, _, _, _, _, _⟩ :=
      lowComp_is_path ol.J_connected ol.J_min_deg ol.J_exists_high C
    let i0 : Fin (lowCompVerts (leafDeletedCrossingGraph H ol.c) C).card := ⟨0, by omega⟩
    let i1 : Fin (lowCompVerts (leafDeletedCrossingGraph H ol.c) C).card := ⟨1, by omega⟩
    let i2 : Fin (lowCompVerts (leafDeletedCrossingGraph H ol.c) C).card := ⟨2, by omega⟩
    have h01 : (leafDeletedCrossingGraph H ol.c).Adj (p i0) (p i1) := (hp_adj i0 i1).mpr (Or.inl rfl)
    have h12 : (leafDeletedCrossingGraph H ol.c).Adj (p i1) (p i2) := (hp_adj i1 i2).mpr (Or.inl rfl)
    have hne02 : p i0 ≠ p i2 := fun h => by
      have := congrArg Fin.val (hp_inj h); dsimp [i0, i2] at this; omega
    have hm0 : p i0 ∈ lowCompVerts (leafDeletedCrossingGraph H ol.c) C := (hp_mem _).mpr ⟨i0, rfl⟩
    have hm1 : p i1 ∈ lowCompVerts (leafDeletedCrossingGraph H ol.c) C := (hp_mem _).mpr ⟨i1, rfl⟩
    have hm2 : p i2 ∈ lowCompVerts (leafDeletedCrossingGraph H ol.c) C := (hp_mem _).mpr ⟨i2, rfl⟩
    have hport := leafDeleted_three_path_has_port ctx.htf ctx.deg_two_or_three ctx.ports_nonadj
      ol.hmax hne02 h01 h12 (lowCompVerts_degree_eq_two hm0) (lowCompVerts_degree_eq_two hm1)
      (lowCompVerts_degree_eq_two hm2)
    have hcase : ∀ v ∈ lowCompVerts (leafDeletedCrossingGraph H ol.c) C, H.degree v.1 = 2 → C = ol.compQ ∨ C = ol.compR := by
      intro v hv hv2
      rcases (ol.deg_two_iff_pqr v.1).mp hv2 with hvp | hvq | hvr
      · exact ((ol.not_leaf_iff v.1).mp v.2 hvp).elim
      · left
        have heq : v = ⟨ol.q, ol.q_not_leaf⟩ := Subtype.ext hvq
        exact lowCompVerts_eq_of_mem (heq ▸ hv) ol.q_mem_compQ
      · right
        have heq : v = ⟨ol.r, ol.r_not_leaf⟩ := Subtype.ext hvr
        exact lowCompVerts_eq_of_mem (heq ▸ hv) ol.r_mem_compR
    rcases hport with h | h | h
    · exact hcase (p i0) hm0 h
    · exact hcase (p i1) hm1 h
    · exact hcase (p i2) hm2 h
  have hunique4 : ∀ C₁ C₂ : (lowSubgraph (leafDeletedCrossingGraph H ol.c)).ConnectedComponent,
      4 ≤ (lowCompVerts (leafDeletedCrossingGraph H ol.c) C₁).card →
      4 ≤ (lowCompVerts (leafDeletedCrossingGraph H ol.c) C₂).card → C₁ = C₂ := by
    by_cases hQR : ol.compQ = ol.compR
    · intro C₁ C₂ h1 h2
      rcases hge3_eq C₁ (by omega) with rfl | rfl <;>
        rcases hge3_eq C₂ (by omega) with rfl | rfl <;>
        first | rfl | exact hQR | exact hQR.symm
    · have hmem_a : ∀ C : (lowSubgraph (leafDeletedCrossingGraph H ol.c)).ConnectedComponent,
          4 ≤ (lowCompVerts (leafDeletedCrossingGraph H ol.c) C).card →
          ⟨ol.a, ol.a_not_leaf⟩ ∈ lowCompVerts (leafDeletedCrossingGraph H ol.c) C := by
        intro C h4
        obtain ⟨_, p, _, _, hp_inj, hp_mem, hp_adj, _, _, _, _, _⟩ :=
          lowComp_is_path ol.J_connected ol.J_min_deg ol.J_exists_high C
        let i0 : Fin (lowCompVerts (leafDeletedCrossingGraph H ol.c) C).card := ⟨0, by omega⟩
        let i1 : Fin (lowCompVerts (leafDeletedCrossingGraph H ol.c) C).card := ⟨1, by omega⟩
        let i2 : Fin (lowCompVerts (leafDeletedCrossingGraph H ol.c) C).card := ⟨2, by omega⟩
        let i3 : Fin (lowCompVerts (leafDeletedCrossingGraph H ol.c) C).card := ⟨3, by omega⟩
        have hne : ∀ u v : Fin (lowCompVerts (leafDeletedCrossingGraph H ol.c) C).card,
            u.val ≠ v.val → p u ≠ p v :=
          fun u v huv heq => huv (congrArg Fin.val (hp_inj heq))
        have hdeg : ∀ i : Fin (lowCompVerts (leafDeletedCrossingGraph H ol.c) C).card,
            (leafDeletedCrossingGraph H ol.c).degree (p i) = 2 :=
          fun i => lowCompVerts_degree_eq_two ((hp_mem _).mpr ⟨i, rfl⟩)
        have hroots := ol.step1_four_path_has_both_roots_of_ne hQR
          (hne i0 i2 (by simp [i0, i2])) (hne i0 i3 (by simp [i0, i3])) (hne i1 i3 (by simp [i1, i3]))
          ((hp_adj i0 i1).mpr (Or.inl rfl)) ((hp_adj i1 i2).mpr (Or.inl rfl))
          ((hp_adj i2 i3).mpr (Or.inl rfl)) (hdeg i0) (hdeg i1) (hdeg i2) (hdeg i3)
        rcases hroots with ⟨h0a, _⟩ | ⟨_, h3a⟩
        · have heq : p i0 = ⟨ol.a, ol.a_not_leaf⟩ := Subtype.ext h0a
          exact heq ▸ (hp_mem _).mpr ⟨i0, rfl⟩
        · have heq : p i3 = ⟨ol.a, ol.a_not_leaf⟩ := Subtype.ext h3a
          exact heq ▸ (hp_mem _).mpr ⟨i3, rfl⟩
      intro C₁ C₂ h1 h2
      exact lowCompVerts_eq_of_mem (hmem_a C₁ h1) (hmem_a C₂ h2)
  have hhy := lb_hy_bound_of_fin ctx.hHY (leafDeletedCrossingGraph H ol.c)
    ol.J_connected ol.J_min_deg ol.J_exists_high hunique4
  have hch_le := ctx.leafDeleted_hyChargedCount_le ol.hmax ⟨ol.p, ol.p_mem_leaves⟩
  have hLcard : (crossingLeaves H ol.c).card = 1 := by rw [ol.hleaves, Finset.card_singleton]
  have hiso : HasNoIsolated (leafDeletedCrossingGraph H ol.c) := hasNoIsolated_of_two_le_degree ol.J_min_deg
  have hk12 := two_mul_k12_le_tds_leafDeleted ctx.deg_two_or_three ctx.ports_nonadj ol.hmax hiso
  have hcard := ol.J_card
  have hcontra := ctx.hcontra
  have hk1 := ctx.hk
  rw [hcard] at hhy
  rw [hLcard] at hch_le
  have hch2 : hyChargedCount (leafDeletedCrossingGraph H ol.c) = 2 := by omega
  let S := (componentFinset (lowSubgraph (leafDeletedCrossingGraph H ol.c))).filter (IsChargedLowComp (leafDeletedCrossingGraph H ol.c))
  have hScard : S.card = 2 := by rw [← hyChargedCount_eq_card_filter]; exact hch2
  have hSsub : S ⊆ {ol.compQ, ol.compR} := by
    intro C hC
    have hCh : IsChargedLowComp (leafDeletedCrossingGraph H ol.c) C := (Finset.mem_filter.mp hC).2
    rcases hge3_eq C (card_ge_three_of_isChargedLowComp hCh) with rfl | rfl <;> simp
  have hQR_ne : ol.compQ ≠ ol.compR := by
    intro heq
    have hle := Finset.card_le_card hSsub
    rw [hScard, heq, Finset.pair_eq_singleton, Finset.card_singleton] at hle
    omega
  have hSeq : S = {ol.compQ, ol.compR} :=
    Finset.eq_of_subset_of_card_le hSsub (by rw [hScard, Finset.card_pair hQR_ne])
  have hQ_ch : IsChargedLowComp (leafDeletedCrossingGraph H ol.c) ol.compQ := by
    have : ol.compQ ∈ S := hSeq ▸ by simp
    exact (Finset.mem_filter.mp this).2
  have hR_ch : IsChargedLowComp (leafDeletedCrossingGraph H ol.c) ol.compR := by
    have : ol.compR ∈ S := hSeq ▸ by simp
    exact (Finset.mem_filter.mp this).2
  have hiff : ∀ C, IsChargedLowComp (leafDeletedCrossingGraph H ol.c) C ↔ C = ol.compQ ∨ C = ol.compR := by
    intro C
    constructor
    · intro hC
      have : C ∈ S := Finset.mem_filter.mpr ⟨mem_componentFinset _ C, hC⟩
      rw [hSeq] at this
      simpa using this
    · rintro (rfl | rfl)
      · exact hQ_ch
      · exact hR_ch
  have hother : ∀ C, C ≠ ol.compQ → C ≠ ol.compR → (lowCompVerts (leafDeletedCrossingGraph H ol.c) C).card ≤ 2 := by
    intro C h1 h2
    by_contra hgt
    rcases hge3_eq C (by omega) with rfl | rfl
    · exact h1 rfl
    · exact h2 rfl
  exact ⟨hch2, hQR_ne, hQ_ch, hR_ch, hiff, hother⟩

lemma k_ge_three (ol : OneLeafCtx ctx) : 3 ≤ k := by
  obtain ⟨_, hne, hQ, hR, _, _⟩ := ol.step1_two_charged_components
  have hQc := card_ge_three_of_isChargedLowComp hQ
  have hRc := card_ge_three_of_isChargedLowComp hR
  obtain ⟨vh, hvh⟩ := ol.J_exists_high
  have hdisj := lowCompVerts_disjoint (G := (leafDeletedCrossingGraph H ol.c)) hne
  have hvh_notQ : vh ∉ lowCompVerts (leafDeletedCrossingGraph H ol.c) ol.compQ := fun h => by
    have := lowCompVerts_degree_eq_two h; omega
  have hvh_notR : vh ∉ lowCompVerts (leafDeletedCrossingGraph H ol.c) ol.compR := fun h => by
    have := lowCompVerts_degree_eq_two h; omega
  have hcard_u : (insert vh (lowCompVerts (leafDeletedCrossingGraph H ol.c) ol.compQ ∪ lowCompVerts (leafDeletedCrossingGraph H ol.c) ol.compR)).card ≤
      Fintype.card {x : V // x ∉ crossingLeaves H ol.c} := Finset.card_le_univ _
  rw [Finset.card_insert_of_notMem (by simp [hvh_notQ, hvh_notR]),
    Finset.card_union_of_disjoint hdisj, ol.J_card] at hcard_u
  omega

/-- Step 1(e): Any 4-vertex low path `v₀ - v₁ - v₂ - v₃` in `(leafDeletedCrossingGraph H ol.c) = F - p` must have the two
roots `{a, b}` at its two endpoints `v₀, v₃`. -/
lemma step1_four_path_has_both_roots (ol : OneLeafCtx ctx)
    {v₀ v₁ v₂ v₃ : {x : V // x ∉ crossingLeaves H ol.c}}
    (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h13 : v₁ ≠ v₃)
    (h01 : (leafDeletedCrossingGraph H ol.c).Adj v₀ v₁)
    (h12 : (leafDeletedCrossingGraph H ol.c).Adj v₁ v₂)
    (h23 : (leafDeletedCrossingGraph H ol.c).Adj v₂ v₃)
    (hd0 : (leafDeletedCrossingGraph H ol.c).degree v₀ = 2)
    (hd1 : (leafDeletedCrossingGraph H ol.c).degree v₁ = 2)
    (hd2 : (leafDeletedCrossingGraph H ol.c).degree v₂ = 2)
    (hd3 : (leafDeletedCrossingGraph H ol.c).degree v₃ = 2) :
    (v₀.1 = ol.a ∧ v₃.1 = ol.b) ∨ (v₀.1 = ol.b ∧ v₃.1 = ol.a) :=
  ol.step1_four_path_has_both_roots_of_ne ol.step1_two_charged_components.2.1
    h02 h03 h13 h01 h12 h23 hd0 hd1 hd2 hd3
/-- Step 1(f): Every low component of `(leafDeletedCrossingGraph H ol.c) = F - p` has order at most 4. -/
lemma step1_lowComp_card_le_four (ol : OneLeafCtx ctx)
    (C : (lowSubgraph (leafDeletedCrossingGraph H ol.c)).ConnectedComponent) :
    (lowCompVerts (leafDeletedCrossingGraph H ol.c) C).card ≤ 4 := by
  by_contra hgt
  have hge5 : 5 ≤ (lowCompVerts (leafDeletedCrossingGraph H ol.c) C).card := by omega
  obtain ⟨_, p, _, _, hp_inj, hp_mem, hp_adj, _, _, _, _, _⟩ :=
    lowComp_is_path ol.J_connected ol.J_min_deg ol.J_exists_high C
  let i0 : Fin (lowCompVerts (leafDeletedCrossingGraph H ol.c) C).card := ⟨0, by omega⟩
  let i1 : Fin (lowCompVerts (leafDeletedCrossingGraph H ol.c) C).card := ⟨1, by omega⟩
  let i2 : Fin (lowCompVerts (leafDeletedCrossingGraph H ol.c) C).card := ⟨2, by omega⟩
  let i3 : Fin (lowCompVerts (leafDeletedCrossingGraph H ol.c) C).card := ⟨3, by omega⟩
  let i4 : Fin (lowCompVerts (leafDeletedCrossingGraph H ol.c) C).card := ⟨4, by omega⟩
  have hne : ∀ a b : Fin (lowCompVerts (leafDeletedCrossingGraph H ol.c) C).card, a.val ≠ b.val → p a ≠ p b :=
    fun a b hab heq => hab (congrArg Fin.val (hp_inj heq))
  have hdeg : ∀ i : Fin (lowCompVerts (leafDeletedCrossingGraph H ol.c) C).card, (leafDeletedCrossingGraph H ol.c).degree (p i) = 2 :=
    fun i => lowCompVerts_degree_eq_two ((hp_mem _).mpr ⟨i, rfl⟩)
  have hfirst := ol.step1_four_path_has_both_roots (hne i0 i2 (by simp [i0, i2])) (hne i0 i3 (by simp [i0, i3]))
    (hne i1 i3 (by simp [i1, i3])) ((hp_adj i0 i1).mpr (Or.inl rfl)) ((hp_adj i1 i2).mpr (Or.inl rfl))
    ((hp_adj i2 i3).mpr (Or.inl rfl)) (hdeg i0) (hdeg i1) (hdeg i2) (hdeg i3)
  have hsecond := ol.step1_four_path_has_both_roots (hne i1 i3 (by simp [i1, i3])) (hne i1 i4 (by simp [i1, i4]))
    (hne i2 i4 (by simp [i2, i4])) ((hp_adj i1 i2).mpr (Or.inl rfl)) ((hp_adj i2 i3).mpr (Or.inl rfl))
    ((hp_adj i3 i4).mpr (Or.inl rfl)) (hdeg i1) (hdeg i2) (hdeg i3) (hdeg i4)
  rcases hfirst with ⟨h0a, h3b⟩ | ⟨h0b, h3a⟩ <;> rcases hsecond with ⟨h1a, h4b⟩ | ⟨h1b, h4a⟩
  · exact hne i0 i1 (by simp [i0, i1]) (Subtype.ext (h0a.trans h1a.symm))
  · exact hne i3 i1 (by simp [i3, i1]) (Subtype.ext (h3b.trans h1b.symm))
  · exact hne i3 i1 (by simp [i3, i1]) (Subtype.ext (h3a.trans h1a.symm))
  · exact hne i0 i1 (by simp [i0, i1]) (Subtype.ext (h0b.trans h1b.symm))

/-- Step 1(g): Any clean charged low component (avoiding both roots `a, b`) has order 3,
with its port in the middle (`x - port - y`). -/
lemma step1_clean_comp_structure (ol : OneLeafCtx ctx)
    {C : (lowSubgraph (leafDeletedCrossingGraph H ol.c)).ConnectedComponent}
    (hCh : IsChargedLowComp (leafDeletedCrossingGraph H ol.c) C)
    (hclean : ⟨ol.a, ol.a_not_leaf⟩ ∉ lowCompVerts (leafDeletedCrossingGraph H ol.c) C ∧
      ⟨ol.b, ol.b_not_leaf⟩ ∉ lowCompVerts (leafDeletedCrossingGraph H ol.c) C) :
    (lowCompVerts (leafDeletedCrossingGraph H ol.c) C).card = 3 ∧
    ∃ (x m y t s : {v : V // v ∉ crossingLeaves H ol.c}),
      x ≠ m ∧ m ≠ y ∧ x ≠ y ∧
      (leafDeletedCrossingGraph H ol.c).Adj x m ∧
      (leafDeletedCrossingGraph H ol.c).Adj m y ∧
      lowCompVerts (leafDeletedCrossingGraph H ol.c) C = {x, m, y} ∧
      H.degree m.1 = 2 ∧
      3 ≤ (leafDeletedCrossingGraph H ol.c).degree t ∧
      3 ≤ (leafDeletedCrossingGraph H ol.c).degree s ∧
      (leafDeletedCrossingGraph H ol.c).neighborFinset x = {t, m} ∧
      (leafDeletedCrossingGraph H ol.c).neighborFinset m = {x, y} ∧
      (leafDeletedCrossingGraph H ol.c).neighborFinset y = {m, s} := by
  have hge3 := card_ge_three_of_isChargedLowComp hCh
  have hle4 := ol.step1_lowComp_card_le_four C
  obtain ⟨_, f, t, s, hf_inj, hf_mem, hf_adj, ht_hi, hs_hi, _, _, hf_nb⟩ :=
    lowComp_is_path ol.J_connected ol.J_min_deg ol.J_exists_high C
  have hcard3 : (lowCompVerts (leafDeletedCrossingGraph H ol.c) C).card = 3 := by
    by_contra hne3
    have h4 : (lowCompVerts (leafDeletedCrossingGraph H ol.c) C).card = 4 := by omega
    let i0 : Fin (lowCompVerts (leafDeletedCrossingGraph H ol.c) C).card := ⟨0, by omega⟩
    let i1 : Fin (lowCompVerts (leafDeletedCrossingGraph H ol.c) C).card := ⟨1, by omega⟩
    let i2 : Fin (lowCompVerts (leafDeletedCrossingGraph H ol.c) C).card := ⟨2, by omega⟩
    let i3 : Fin (lowCompVerts (leafDeletedCrossingGraph H ol.c) C).card := ⟨3, by omega⟩
    have hne : ∀ a b : Fin (lowCompVerts (leafDeletedCrossingGraph H ol.c) C).card, a.val ≠ b.val → f a ≠ f b :=
      fun a b hab heq => hab (congrArg Fin.val (hf_inj heq))
    have hdeg : ∀ i : Fin (lowCompVerts (leafDeletedCrossingGraph H ol.c) C).card, (leafDeletedCrossingGraph H ol.c).degree (f i) = 2 :=
      fun i => lowCompVerts_degree_eq_two ((hf_mem _).mpr ⟨i, rfl⟩)
    have hroots := ol.step1_four_path_has_both_roots (hne i0 i2 (by simp [i0, i2])) (hne i0 i3 (by simp [i0, i3]))
      (hne i1 i3 (by simp [i1, i3])) ((hf_adj i0 i1).mpr (Or.inl rfl)) ((hf_adj i1 i2).mpr (Or.inl rfl))
      ((hf_adj i2 i3).mpr (Or.inl rfl)) (hdeg i0) (hdeg i1) (hdeg i2) (hdeg i3)
    have hm0 : f i0 ∈ lowCompVerts (leafDeletedCrossingGraph H ol.c) C := (hf_mem _).mpr ⟨i0, rfl⟩
    rcases hroots with ⟨ha, _⟩ | ⟨hb, _⟩
    · exact hclean.1 ((Subtype.ext ha : f i0 = ⟨ol.a, ol.a_not_leaf⟩) ▸ hm0)
    · exact hclean.2 ((Subtype.ext hb : f i0 = ⟨ol.b, ol.b_not_leaf⟩) ▸ hm0)
  let i0 : Fin (lowCompVerts (leafDeletedCrossingGraph H ol.c) C).card := ⟨0, by omega⟩
  let i1 : Fin (lowCompVerts (leafDeletedCrossingGraph H ol.c) C).card := ⟨1, by omega⟩
  let i2 : Fin (lowCompVerts (leafDeletedCrossingGraph H ol.c) C).card := ⟨2, by omega⟩
  let x := f i0; let m := f i1; let y := f i2
  have hxm_ne : x ≠ m := fun h => by have := congrArg Fin.val (hf_inj h); dsimp [i0, i1] at this; omega
  have hmy_ne : m ≠ y := fun h => by have := congrArg Fin.val (hf_inj h); dsimp [i1, i2] at this; omega
  have hxy_ne : x ≠ y := fun h => by have := congrArg Fin.val (hf_inj h); dsimp [i0, i2] at this; omega
  have hxm : (leafDeletedCrossingGraph H ol.c).Adj x m := (hf_adj i0 i1).mpr (Or.inl rfl)
  have hmy : (leafDeletedCrossingGraph H ol.c).Adj m y := (hf_adj i1 i2).mpr (Or.inl rfl)
  have hverts : lowCompVerts (leafDeletedCrossingGraph H ol.c) C = {x, m, y} := by
    ext v
    rw [hf_mem]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by have := i.isLt; omega
      rcases hi with h0 | h1 | h2
      · left; exact congrArg f (Fin.ext h0)
      · right; left; exact congrArg f (Fin.ext h1)
      · right; right; exact congrArg f (Fin.ext h2)
    · rintro (rfl | rfl | rfl)
      · exact ⟨i0, rfl⟩
      · exact ⟨i1, rfl⟩
      · exact ⟨i2, rfl⟩
  have hxm_in : x ∈ lowCompVerts (leafDeletedCrossingGraph H ol.c) C := by rw [hverts]; simp
  have hmm_in : m ∈ lowCompVerts (leafDeletedCrossingGraph H ol.c) C := by rw [hverts]; simp
  have hym_in : y ∈ lowCompVerts (leafDeletedCrossingGraph H ol.c) C := by rw [hverts]; simp
  have hdx : (leafDeletedCrossingGraph H ol.c).degree x = 2 := lowCompVerts_degree_eq_two hxm_in
  have hdm : (leafDeletedCrossingGraph H ol.c).degree m = 2 := lowCompVerts_degree_eq_two hmm_in
  have hdy : (leafDeletedCrossingGraph H ol.c).degree y = 2 := lowCompVerts_degree_eq_two hym_in
  -- Show `m` must be a port: neither `x` nor `y` can be a port (else switching the other two gives 2 leaves).
  have hno_endport : ∀ u v w : {z : V // z ∉ crossingLeaves H ol.c},
      u ∈ lowCompVerts (leafDeletedCrossingGraph H ol.c) C → v ∈ lowCompVerts (leafDeletedCrossingGraph H ol.c) C → w ∈ lowCompVerts (leafDeletedCrossingGraph H ol.c) C →
      u ≠ w → (leafDeletedCrossingGraph H ol.c).Adj u v → (leafDeletedCrossingGraph H ol.c).Adj v w → H.degree u.1 = 2 → False := by
    intro u v w hu hv hw huw huv hvw hu2
    have hv3 : H.degree v.1 = 3 := by
      rcases ctx.deg_two_or_three v.1 with h2 | h3
      · exact (ctx.ports_nonadj u.1 v.1 hu2 h2 huv.1).elim
      · exact h3
    have hw3 : H.degree w.1 = 3 := by
      rcases ctx.deg_two_or_three w.1 with h2 | h3
      · exfalso
        have hQR := ol.step1_two_charged_components.2.1
        have hu_mem : u.1 = ol.q ∨ u.1 = ol.r := by
          rcases (ol.deg_two_iff_pqr u.1).mp hu2 with h | h | h
          · exact ((ol.not_leaf_iff u.1).mp u.2 h).elim
          · exact Or.inl h
          · exact Or.inr h
        have hw_mem : w.1 = ol.q ∨ w.1 = ol.r := by
          rcases (ol.deg_two_iff_pqr w.1).mp h2 with h | h | h
          · exact ((ol.not_leaf_iff w.1).mp w.2 h).elim
          · exact Or.inl h
          · exact Or.inr h
        rcases hu_mem with huq | hur <;> rcases hw_mem with hwq | hwr
        · exact huw (Subtype.ext (huq.trans hwq.symm))
        · have hu_eq : u = ⟨ol.q, ol.q_not_leaf⟩ := Subtype.ext huq
          have hw_eq : w = ⟨ol.r, ol.r_not_leaf⟩ := Subtype.ext hwr
          exact hQR ((lowCompVerts_eq_of_mem ol.q_mem_compQ (hu_eq ▸ hu)).trans
            (lowCompVerts_eq_of_mem (hw_eq ▸ hw) ol.r_mem_compR))
        · have hu_eq : u = ⟨ol.r, ol.r_not_leaf⟩ := Subtype.ext hur
          have hw_eq : w = ⟨ol.q, ol.q_not_leaf⟩ := Subtype.ext hwq
          exact hQR.symm ((lowCompVerts_eq_of_mem ol.r_mem_compR (hu_eq ▸ hu)).trans
            (lowCompVerts_eq_of_mem (hw_eq ▸ hw) ol.q_mem_compQ))
        · exact huw (Subtype.ext (hur.trans hwr.symm))
      · exact h3
    have hva : v.1 ≠ ol.a := fun h => hclean.1 ((Subtype.ext h : v = ⟨ol.a, ol.a_not_leaf⟩) ▸ hv)
    have hvb : v.1 ≠ ol.b := fun h => hclean.2 ((Subtype.ext h : v = ⟨ol.b, ol.b_not_leaf⟩) ▸ hv)
    have hwa : w.1 ≠ ol.a := fun h => hclean.1 ((Subtype.ext h : w = ⟨ol.a, ol.a_not_leaf⟩) ▸ hw)
    have hwb : w.1 ≠ ol.b := fun h => hclean.2 ((Subtype.ext h : w = ⟨ol.b, ol.b_not_leaf⟩) ▸ hw)
    have hvq : v.1 ≠ ol.q := fun h => by have := ol.q_deg_H; rw [← h] at this; omega
    have hvr : v.1 ≠ ol.r := fun h => by have := ol.r_deg_H; rw [← h] at this; omega
    have hwq : w.1 ≠ ol.q := fun h => by have := ol.q_deg_H; rw [← h] at this; omega
    have hwr : w.1 ≠ ol.r := fun h => by have := ol.r_deg_H; rw [← h] at this; omega
    have hdv := lowCompVerts_degree_eq_two hv
    have hdw := lowCompVerts_degree_eq_two hw
    have hsl_v := (ol.J_ord_low_props hdv hva hvb hvq hvr).2.2.2
    have hsl_w := (ol.J_ord_low_props hdw hwa hwb hwq hwr).2.2.2
    have hvw_ne : v.1 ≠ w.1 := (crossingGraph H ol.c).ne_of_adj hvw
    have hloss0 : (∑ z ∈ ({v.1, w.1} : Finset V), switchSlack H ol.c z) -
        2 * (edgeCountIn (crossingGraph H ol.c) {v.1, w.1} : ℤ) +
        2 * (edgeCountIn (noncrossingGraph H ol.c) {v.1, w.1} : ℤ) = 0 := by
      rw [Finset.sum_pair hvw_ne, edgeCountIn_pair (crossingGraph H ol.c) hvw_ne,
        edgeCountIn_pair (noncrossingGraph H ol.c) hvw_ne,
        if_pos (show (crossingGraph H ol.c).Adj v.1 w.1 from hvw),
        if_neg (fun h => hvw.2 h.2)]
      omega
    have hmax' : IsMaxCut H (switchCut ol.c {v.1, w.1}) :=
      isMaxCut_switchCut_of_loss_eq_zero ol.hmax hloss0
    have hle1 := ctx.step1_at_most_one_leaf hmax'
    -- Both `p` and `u.1` are crossing leaves in `switchCut ol.c {v.1, w.1}`!
    have hp_not : ol.p ∉ ({v.1, w.1} : Finset V) := by
      simp [((ol.not_leaf_iff v.1).mp v.2).symm, ((ol.not_leaf_iff w.1).mp w.2).symm]
    have ha_not : ol.a ∉ ({v.1, w.1} : Finset V) := by simp [hva.symm, hwa.symm]
    have hb_not : ol.b ∉ ({v.1, w.1} : Finset V) := by simp [hvb.symm, hwb.symm]
    have hp_leaf' : ol.p ∈ crossingLeaves H (switchCut ol.c {v.1, w.1}) := by
      rw [crossingLeaves, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hnb : (crossingGraph H (switchCut ol.c {v.1, w.1})).neighborFinset ol.p = {ol.a} := by
        ext z
        simp only [SimpleGraph.mem_neighborFinset, crossingGraph_adj, Finset.mem_singleton]
        constructor
        · rintro ⟨hpz, hcol⟩
          have hzN : z ∈ H.neighborFinset ol.p := (SimpleGraph.mem_neighborFinset H ol.p z).mpr hpz
          rw [ol.p_neighborFinset_H] at hzN
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzN
          rcases hzN with rfl | rfl
          · rfl
          · exfalso; apply hcol; simp [switchCut, hp_not, hb_not, ol.hpb.2]
        · rintro rfl
          exact ⟨ol.hpa.1, by simp [switchCut, hp_not, ha_not, ol.hpa.2]⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_singleton]
    have hu_not : u.1 ∉ ({v.1, w.1} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => (leafDeletedCrossingGraph H ol.c).ne_of_adj huv (Subtype.ext h),
        fun h => huw (Subtype.ext h)⟩
    have hu_nc' : (noncrossingGraph H (switchCut ol.c {v.1, w.1})).Adj u.1 v.1 := by
      refine ⟨huv.1, ?_⟩
      rw [switchCut_eq_iff]
      exact Or.inr ⟨by simp [hu_not], huv.2⟩
    have hu_leaf' : u.1 ∈ crossingLeaves H (switchCut ol.c {v.1, w.1}) := by
      rw [crossingLeaves, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hNge : 1 ≤ (noncrossingGraph H (switchCut ol.c {v.1, w.1})).degree u.1 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨v.1, (SimpleGraph.mem_neighborFinset _ _ _).mpr hu_nc'⟩
      have hbasic := (maxCut_basic_degree hmax' u.1).2.2 hu2
      have hsum := degree_crossing_add_noncrossing H (switchCut ol.c {v.1, w.1}) u.1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hbasic
      omega
    have hpu_ne : ol.p ≠ u.1 := ((ol.not_leaf_iff u.1).mp u.2).symm
    have hsub2 : ({ol.p, u.1} : Finset V) ⊆ crossingLeaves H (switchCut ol.c {v.1, w.1}) := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have h2le : 2 ≤ (crossingLeaves H (switchCut ol.c {v.1, w.1})).card := by
      calc 2 = ({ol.p, u.1} : Finset V).card := (Finset.card_pair hpu_ne).symm
        _ ≤ _ := Finset.card_le_card hsub2
    omega
  have hm_port : H.degree m.1 = 2 := by
    rcases leafDeleted_three_path_has_port ctx.htf ctx.deg_two_or_three ctx.ports_nonadj ol.hmax
        hxy_ne hxm hmy hdx hdm hdy with hx2 | hm2 | hy2
    · exact (hno_endport x m y hxm_in hmm_in hym_in hxy_ne hxm hmy hx2).elim
    · exact hm2
    · exact (hno_endport y m x hym_in hmm_in hxm_in hxy_ne.symm hmy.symm hxm.symm hy2).elim
  obtain ⟨hN0, hNlast, hNint⟩ := hf_nb (by omega)
  have hNx : (leafDeletedCrossingGraph H ol.c).neighborFinset x = {t, m} := hN0
  have hNm : (leafDeletedCrossingGraph H ol.c).neighborFinset m = {x, y} := hNint 1 (by omega) (by omega)
  have hNy : (leafDeletedCrossingGraph H ol.c).neighborFinset y = {m, s} := by
    have hlast : (⟨(lowCompVerts (leafDeletedCrossingGraph H ol.c) C).card - 1, by omega⟩ :
        Fin (lowCompVerts (leafDeletedCrossingGraph H ol.c) C).card) = i2 :=
      Fin.ext (by dsimp [i2]; omega)
    have hprev : (⟨(lowCompVerts (leafDeletedCrossingGraph H ol.c) C).card - 2, by omega⟩ :
        Fin (lowCompVerts (leafDeletedCrossingGraph H ol.c) C).card) = i1 :=
      Fin.ext (by dsimp [i1]; omega)
    rw [hlast, hprev] at hNlast
    exact hNlast
  exact ⟨hcard3, x, m, y, t, s, hxm_ne, hmy_ne, hxy_ne, hxm, hmy, hverts, hm_port,
    ht_hi, hs_hi, hNx, hNm, hNy⟩

end OneLeafCtx

/-! ### Section 3: Step 2 — Triple Identification and Quotient Lift -/

namespace OneLeafCtx

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {k : ℕ} {ctx : LeafCtx H k}

/-- A charged low component of order 3 (`x - m - y` with exterior high neighbors `t, s`)
in `J = leafDeletedCrossingGraph H ol.c`. -/
structure ChargedTriple (ol : OneLeafCtx ctx) where
  C : (lowSubgraph (leafDeletedCrossingGraph H ol.c)).ConnectedComponent
  hCh : IsChargedLowComp (leafDeletedCrossingGraph H ol.c) C
  x : {v : V // v ∉ crossingLeaves H ol.c}
  m : {v : V // v ∉ crossingLeaves H ol.c}
  y : {v : V // v ∉ crossingLeaves H ol.c}
  t : {v : V // v ∉ crossingLeaves H ol.c}
  s : {v : V // v ∉ crossingLeaves H ol.c}
  hxm_ne : x ≠ m
  hmy_ne : m ≠ y
  hxy_ne : x ≠ y
  hxm : (leafDeletedCrossingGraph H ol.c).Adj x m
  hmy : (leafDeletedCrossingGraph H ol.c).Adj m y
  hverts : lowCompVerts (leafDeletedCrossingGraph H ol.c) C = {x, m, y}
  ht_hi : 3 ≤ (leafDeletedCrossingGraph H ol.c).degree t
  hs_hi : 3 ≤ (leafDeletedCrossingGraph H ol.c).degree s
  hNx : (leafDeletedCrossingGraph H ol.c).neighborFinset x = {t, m}
  hNm : (leafDeletedCrossingGraph H ol.c).neighborFinset m = {x, y}
  hNy : (leafDeletedCrossingGraph H ol.c).neighborFinset y = {m, s}

def ChargedTriple.vertsV {ol : OneLeafCtx ctx} (W : ChargedTriple ol) : Finset V :=
  {W.x.1, W.m.1, W.y.1}

noncomputable def ChargedTriple.otherCharged {ol : OneLeafCtx ctx} (W : ChargedTriple ol) :
    (lowSubgraph (leafDeletedCrossingGraph H ol.c)).ConnectedComponent := by
  classical
  exact if W.C = ol.compQ then ol.compR else ol.compQ

lemma ChargedTriple.C_eq_compQ_or_compR {ol : OneLeafCtx ctx} (W : ChargedTriple ol) :
    W.C = ol.compQ ∨ W.C = ol.compR :=
  (ol.step1_two_charged_components.2.2.2.2.1 W.C).mp W.hCh

lemma ChargedTriple.otherCharged_ne {ol : OneLeafCtx ctx} (W : ChargedTriple ol) :
    W.otherCharged ≠ W.C := by
  have hQR := ol.step1_two_charged_components.2.1
  unfold ChargedTriple.otherCharged
  rcases W.C_eq_compQ_or_compR with hQ | hR
  · rw [if_pos hQ, hQ]; exact hQR.symm
  · have hne : W.C ≠ ol.compQ := by rw [hR]; exact hQR.symm
    rw [if_neg hne, hR]; exact hQR

lemma ChargedTriple.otherCharged_isCharged {ol : OneLeafCtx ctx} (W : ChargedTriple ol) :
    IsChargedLowComp (leafDeletedCrossingGraph H ol.c) W.otherCharged := by
  have hst := ol.step1_two_charged_components
  unfold ChargedTriple.otherCharged
  split_ifs
  · exact hst.2.2.2.1
  · exact hst.2.2.1

lemma ChargedTriple.isCharged_iff {ol : OneLeafCtx ctx} (W : ChargedTriple ol)
    (C' : (lowSubgraph (leafDeletedCrossingGraph H ol.c)).ConnectedComponent) :
    IsChargedLowComp (leafDeletedCrossingGraph H ol.c) C' ↔ C' = W.C ∨ C' = W.otherCharged := by
  rw [ol.step1_two_charged_components.2.2.2.2.1 C']
  unfold ChargedTriple.otherCharged
  rcases W.C_eq_compQ_or_compR with hQ | hR
  · rw [if_pos hQ, hQ]
  · have hQR := ol.step1_two_charged_components.2.1
    have hne : W.C ≠ ol.compQ := by rw [hR]; exact hQR.symm
    rw [if_neg hne, hR, or_comm]

lemma ChargedTriple.other_lowComp_card_le_two {ol : OneLeafCtx ctx} (W : ChargedTriple ol)
    (C' : (lowSubgraph (leafDeletedCrossingGraph H ol.c)).ConnectedComponent)
    (h1 : C' ≠ W.C) (h2 : C' ≠ W.otherCharged) :
    (lowCompVerts (leafDeletedCrossingGraph H ol.c) C').card ≤ 2 := by
  apply ol.step1_two_charged_components.2.2.2.2.2 C'
  · intro hQ
    rcases W.C_eq_compQ_or_compR with hWQ | hWR
    · exact h1 (hQ.trans hWQ.symm)
    · have hQR := ol.step1_two_charged_components.2.1
      have hne : W.C ≠ ol.compQ := by rw [hWR]; exact hQR.symm
      apply h2; unfold ChargedTriple.otherCharged; rw [if_neg hne]; exact hQ
  · intro hR
    rcases W.C_eq_compQ_or_compR with hWQ | hWR
    · apply h2; unfold ChargedTriple.otherCharged; rw [if_pos hWQ]; exact hR
    · exact h1 (hR.trans hWR.symm)

lemma ChargedTriple.hx_mem {ol : OneLeafCtx ctx} (W : ChargedTriple ol) :
    W.x ∈ lowCompVerts (leafDeletedCrossingGraph H ol.c) W.C := by rw [W.hverts]; simp
lemma ChargedTriple.hm_mem {ol : OneLeafCtx ctx} (W : ChargedTriple ol) :
    W.m ∈ lowCompVerts (leafDeletedCrossingGraph H ol.c) W.C := by rw [W.hverts]; simp
lemma ChargedTriple.hy_mem {ol : OneLeafCtx ctx} (W : ChargedTriple ol) :
    W.y ∈ lowCompVerts (leafDeletedCrossingGraph H ol.c) W.C := by rw [W.hverts]; simp

lemma ChargedTriple.hdx {ol : OneLeafCtx ctx} (W : ChargedTriple ol) :
    (leafDeletedCrossingGraph H ol.c).degree W.x = 2 := lowCompVerts_degree_eq_two W.hx_mem
lemma ChargedTriple.hdm {ol : OneLeafCtx ctx} (W : ChargedTriple ol) :
    (leafDeletedCrossingGraph H ol.c).degree W.m = 2 := lowCompVerts_degree_eq_two W.hm_mem
lemma ChargedTriple.hdy {ol : OneLeafCtx ctx} (W : ChargedTriple ol) :
    (leafDeletedCrossingGraph H ol.c).degree W.y = 2 := lowCompVerts_degree_eq_two W.hy_mem

lemma ChargedTriple.hxt {ol : OneLeafCtx ctx} (W : ChargedTriple ol) :
    (leafDeletedCrossingGraph H ol.c).Adj W.x W.t :=
  (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [W.hNx]; simp)

lemma ChargedTriple.hys {ol : OneLeafCtx ctx} (W : ChargedTriple ol) :
    (leafDeletedCrossingGraph H ol.c).Adj W.y W.s :=
  (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [W.hNy]; simp)

lemma ChargedTriple.ht_not_in_W {ol : OneLeafCtx ctx} (W : ChargedTriple ol) :
    W.t ∉ ({W.x, W.m, W.y} : Finset {v : V // v ∉ crossingLeaves H ol.c}) := by
  intro hm
  have h2 := lowCompVerts_degree_eq_two (W.hverts.symm ▸ hm)
  have := W.ht_hi
  omega

lemma ChargedTriple.hs_not_in_W {ol : OneLeafCtx ctx} (W : ChargedTriple ol) :
    W.s ∉ ({W.x, W.m, W.y} : Finset {v : V // v ∉ crossingLeaves H ol.c}) := by
  intro hm
  have h2 := lowCompVerts_degree_eq_two (W.hverts.symm ▸ hm)
  have := W.hs_hi
  omega

lemma ChargedTriple.colors {ol : OneLeafCtx ctx} (W : ChargedTriple ol) :
    ol.c W.x.1 = ol.c W.y.1 ∧ ol.c W.t.1 = ol.c W.m.1 ∧ ol.c W.s.1 = ol.c W.m.1 ∧
      ol.c W.x.1 ≠ ol.c W.m.1 := by
  have h1 : ol.c W.x.1 ≠ ol.c W.m.1 := W.hxm.2
  have h2 : ol.c W.m.1 ≠ ol.c W.y.1 := W.hmy.2
  have h3 : ol.c W.x.1 ≠ ol.c W.t.1 := W.hxt.2
  have h4 : ol.c W.y.1 ≠ ol.c W.s.1 := W.hys.2
  refine ⟨bool_eq_of_ne_of_ne h1 h2.symm, bool_eq_of_ne_of_ne h3.symm h1.symm, ?_, h1⟩
  have hxy := bool_eq_of_ne_of_ne h1 h2.symm
  exact bool_eq_of_ne_of_ne (by rw [hxy]; exact h4.symm) h1.symm

lemma ChargedTriple.not_both_qr {ol : OneLeafCtx ctx} (W : ChargedTriple ol) :
    ¬ (ol.q ∈ W.vertsV ∧ ol.r ∈ W.vertsV) := by
  rintro ⟨hq, hr⟩
  have hqC : ⟨ol.q, ol.q_not_leaf⟩ ∈ lowCompVerts (leafDeletedCrossingGraph H ol.c) W.C := by
    rw [W.hverts]; simp only [ChargedTriple.vertsV, Finset.mem_insert, Finset.mem_singleton] at hq
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hq with h | h | h
    · left; exact Subtype.ext h
    · right; left; exact Subtype.ext h
    · right; right; exact Subtype.ext h
  have hrC : ⟨ol.r, ol.r_not_leaf⟩ ∈ lowCompVerts (leafDeletedCrossingGraph H ol.c) W.C := by
    rw [W.hverts]; simp only [ChargedTriple.vertsV, Finset.mem_insert, Finset.mem_singleton] at hr
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hr with h | h | h
    · left; exact Subtype.ext h
    · right; left; exact Subtype.ext h
    · right; right; exact Subtype.ext h
  exact ol.step1_two_charged_components.2.1
    ((lowCompVerts_eq_of_mem ol.q_mem_compQ hqC).trans (lowCompVerts_eq_of_mem hrC ol.r_mem_compR))

lemma ChargedTriple.effSlack_sum_le {ol : OneLeafCtx ctx} (W : ChargedTriple ol) :
    ∑ v ∈ W.vertsV, ol.effSlack v ≤
      4 + (if ol.a ∈ W.vertsV then (1 : ℤ) else 0) + (if ol.b ∈ W.vertsV then 1 else 0) := by
  have heff : ∀ v ∈ W.vertsV, ol.effSlack v ≤
      1 + (if v = ol.a then (1 : ℤ) else 0) + (if v = ol.b then 1 else 0) +
      (if v = ol.q then 1 else 0) + (if v = ol.r then 1 else 0) := by
    intro v hv
    have hdeg2 : ∃ hL : v ∉ crossingLeaves H ol.c, (leafDeletedCrossingGraph H ol.c).degree ⟨v, hL⟩ = 2 := by
      simp only [ChargedTriple.vertsV, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact ⟨W.x.2, W.hdx⟩
      · exact ⟨W.m.2, W.hdm⟩
      · exact ⟨W.y.2, W.hdy⟩
    obtain ⟨hL, h2⟩ := hdeg2
    by_cases ha : v = ol.a
    · rw [ol.effSlack_eq_two_of_root (Or.inl ha), if_pos ha]; split_ifs <;> omega
    · by_cases hb : v = ol.b
      · rw [ol.effSlack_eq_two_of_root (Or.inr hb), if_neg ha, if_pos hb]; split_ifs <;> omega
      · by_cases hq : v = ol.q
        · subst hq; rw [ol.effSlack_q, if_neg ha, if_neg hb, if_pos rfl]; split_ifs <;> omega
        · by_cases hr : v = ol.r
          · subst hr; rw [ol.effSlack_r, if_neg ha, if_neg hb, if_neg hq, if_pos rfl]; omega
          · rw [ol.effSlack_ord_low (v := ⟨v, hL⟩) h2 ha hb hq hr]; simp [ha, hb, hq, hr]
  have hcard : W.vertsV.card = 3 := by
    have hxm : W.x.1 ≠ W.m.1 := fun h => W.hxm_ne (Subtype.ext h)
    have hxy : W.x.1 ≠ W.y.1 := fun h => W.hxy_ne (Subtype.ext h)
    have hmy : W.m.1 ≠ W.y.1 := fun h => W.hmy_ne (Subtype.ext h)
    unfold ChargedTriple.vertsV
    rw [Finset.card_insert_of_notMem (by simp [hxm, hxy]), Finset.card_pair hmy]
  have hsum : ∑ v ∈ W.vertsV, ol.effSlack v ≤
      3 + (if ol.a ∈ W.vertsV then (1 : ℤ) else 0) + (if ol.b ∈ W.vertsV then 1 else 0) +
      (if ol.q ∈ W.vertsV then 1 else 0) + (if ol.r ∈ W.vertsV then 1 else 0) := by
    calc ∑ v ∈ W.vertsV, ol.effSlack v
        ≤ ∑ v ∈ W.vertsV, (1 + (if v = ol.a then (1 : ℤ) else 0) + (if v = ol.b then 1 else 0) +
            (if v = ol.q then 1 else 0) + (if v = ol.r then 1 else 0)) := Finset.sum_le_sum heff
      _ = 3 + (if ol.a ∈ W.vertsV then (1 : ℤ) else 0) + (if ol.b ∈ W.vertsV then 1 else 0) +
            (if ol.q ∈ W.vertsV then 1 else 0) + (if ol.r ∈ W.vertsV then 1 else 0) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, hcard, nsmul_eq_mul, mul_one,
            Finset.sum_ite_eq']
          norm_num
  have hqr := W.not_both_qr
  by_cases hq : ol.q ∈ W.vertsV <;> by_cases hr : ol.r ∈ W.vertsV
  · exact (hqr ⟨hq, hr⟩).elim
  · simp only [hq, hr, ↓reduceIte] at hsum; omega
  · simp only [hq, hr, ↓reduceIte] at hsum; omega
  · simp only [hq, hr, ↓reduceIte] at hsum; omega

/-- Build a `ChargedTriple` from any charged low component of order 3. -/
noncomputable def chargedTripleOfCardThree (ol : OneLeafCtx ctx)
    {C : (lowSubgraph (leafDeletedCrossingGraph H ol.c)).ConnectedComponent}
    (hCh : IsChargedLowComp (leafDeletedCrossingGraph H ol.c) C)
    (hcard3 : (lowCompVerts (leafDeletedCrossingGraph H ol.c) C).card = 3) :
    ChargedTriple ol := by
  classical
  have hpath := lowComp_is_path ol.J_connected ol.J_min_deg ol.J_exists_high C
  let f := hpath.2.choose
  let t := hpath.2.choose_spec.choose
  let s := hpath.2.choose_spec.choose_spec.choose
  have hspec := hpath.2.choose_spec.choose_spec.choose_spec
  have hf_inj := hspec.1
  have hf_mem := hspec.2.1
  have hf_adj := hspec.2.2.1
  have ht_hi := hspec.2.2.2.1
  have hs_hi := hspec.2.2.2.2.1
  have hf_nb := hspec.2.2.2.2.2.2.2
  let i0 : Fin (lowCompVerts (leafDeletedCrossingGraph H ol.c) C).card := ⟨0, by omega⟩
  let i1 : Fin (lowCompVerts (leafDeletedCrossingGraph H ol.c) C).card := ⟨1, by omega⟩
  let i2 : Fin (lowCompVerts (leafDeletedCrossingGraph H ol.c) C).card := ⟨2, by omega⟩
  have hxm_ne : f i0 ≠ f i1 := fun h => by
    have := congrArg Fin.val (hf_inj h); dsimp [i0, i1] at this; omega
  have hmy_ne : f i1 ≠ f i2 := fun h => by
    have := congrArg Fin.val (hf_inj h); dsimp [i1, i2] at this; omega
  have hxy_ne : f i0 ≠ f i2 := fun h => by
    have := congrArg Fin.val (hf_inj h); dsimp [i0, i2] at this; omega
  have hxm : (leafDeletedCrossingGraph H ol.c).Adj (f i0) (f i1) := (hf_adj i0 i1).mpr (Or.inl rfl)
  have hmy : (leafDeletedCrossingGraph H ol.c).Adj (f i1) (f i2) := (hf_adj i1 i2).mpr (Or.inl rfl)
  have hverts : lowCompVerts (leafDeletedCrossingGraph H ol.c) C = {f i0, f i1, f i2} := by
    ext v
    rw [hf_mem]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by have := i.isLt; omega
      rcases hi with h0 | h1 | h2
      · left; exact congrArg f (Fin.ext h0)
      · right; left; exact congrArg f (Fin.ext h1)
      · right; right; exact congrArg f (Fin.ext h2)
    · rintro (rfl | rfl | rfl)
      · exact ⟨i0, rfl⟩
      · exact ⟨i1, rfl⟩
      · exact ⟨i2, rfl⟩
  have hnb := hf_nb (by omega)
  have hNy : (leafDeletedCrossingGraph H ol.c).neighborFinset (f i2) = {f i1, s} := by
    have hlast : (⟨(lowCompVerts (leafDeletedCrossingGraph H ol.c) C).card - 1, by omega⟩ :
        Fin (lowCompVerts (leafDeletedCrossingGraph H ol.c) C).card) = i2 :=
      Fin.ext (by dsimp [i2]; omega)
    have hprev : (⟨(lowCompVerts (leafDeletedCrossingGraph H ol.c) C).card - 2, by omega⟩ :
        Fin (lowCompVerts (leafDeletedCrossingGraph H ol.c) C).card) = i1 :=
      Fin.ext (by dsimp [i1]; omega)
    have hNlast := hnb.2.1
    rw [hlast, hprev] at hNlast
    exact hNlast
  exact ⟨C, hCh, f i0, f i1, f i2, t, s, hxm_ne, hmy_ne, hxy_ne, hxm, hmy, hverts,
    ht_hi, hs_hi, hnb.1, hnb.2.2 1 (by omega) (by omega), hNy⟩

/-- Root separation condition for Step 2: `W` meets at most one root, and if it meets one root
then the other root lies in `W.otherCharged`. -/
def ChargedTriple.RootSep {ol : OneLeafCtx ctx} (W : ChargedTriple ol) : Prop :=
  (ol.a ∈ W.vertsV → ol.b ∉ W.vertsV ∧
    ⟨ol.b, ol.b_not_leaf⟩ ∈ lowCompVerts (leafDeletedCrossingGraph H ol.c) W.otherCharged) ∧
  (ol.b ∈ W.vertsV → ol.a ∉ W.vertsV ∧
    ⟨ol.a, ol.a_not_leaf⟩ ∈ lowCompVerts (leafDeletedCrossingGraph H ol.c) W.otherCharged)

/-- Step 2(a): The two exterior high neighbors `t, s` of a charged triple meeting at most one
root are distinct (`t ≠ s`). -/
lemma step2_ext_neighbors_ne {ol : OneLeafCtx ctx} (W : ChargedTriple ol)
    (hnot_both : ¬ (ol.a ∈ W.vertsV ∧ ol.b ∈ W.vertsV)) :
    W.t ≠ W.s := by
  intro hts
  let U : Finset V := insert W.t.1 W.vertsV
  have ht_not_W : W.t.1 ∉ W.vertsV := by
    intro hm
    simp only [ChargedTriple.vertsV, Finset.mem_insert, Finset.mem_singleton] at hm
    apply W.ht_not_in_W
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hm with h | h | h
    · left; exact Subtype.ext h
    · right; left; exact Subtype.ext h
    · right; right; exact Subtype.ext h
  have hpU : ol.p ∉ U := by
    simp only [U, ChargedTriple.vertsV, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨((ol.not_leaf_iff _).mp W.t.2).symm, ((ol.not_leaf_iff _).mp W.x.2).symm,
      ((ol.not_leaf_iff _).mp W.m.2).symm, ((ol.not_leaf_iff _).mp W.y.2).symm⟩
  have hxt : (crossingGraph H ol.c).Adj W.x.1 W.t.1 := W.hxt
  have hyt : (crossingGraph H ol.c).Adj W.y.1 W.t.1 := hts ▸ W.hys
  have hxm_ne : W.x.1 ≠ W.m.1 := fun h => W.hxm_ne (Subtype.ext h)
  have hmy_ne : W.m.1 ≠ W.y.1 := fun h => W.hmy_ne (Subtype.ext h)
  have hxy_ne : W.x.1 ≠ W.y.1 := fun h => W.hxy_ne (Subtype.ext h)
  have htx_ne : W.t.1 ≠ W.x.1 := fun h => ht_not_W (by simp [ChargedTriple.vertsV, h])
  have htm_ne : W.t.1 ≠ W.m.1 := fun h => ht_not_W (by simp [ChargedTriple.vertsV, h])
  have hty_ne : W.t.1 ≠ W.y.1 := fun h => ht_not_W (by simp [ChargedTriple.vertsV, h])
  have hF_ge4 : 4 ≤ edgeCountIn (crossingGraph H ol.c) U := by
    let E : Finset (Sym2 V) := {s(W.x.1, W.m.1), s(W.m.1, W.y.1), s(W.y.1, W.t.1), s(W.t.1, W.x.1)}
    have hEcard : E.card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
      · simp [hty_ne.symm, hxy_ne.symm]
      · simp [hmy_ne, htm_ne.symm, hxm_ne.symm]
      · simp [hxm_ne, hxy_ne, htx_ne.symm, htm_ne.symm]
    rw [← hEcard]
    apply card_le_edgeCountIn
    intro e he
    simp only [E, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact mk_mem_edgeCountIn_filter W.hxm (by simp [U, ChargedTriple.vertsV]) (by simp [U, ChargedTriple.vertsV])
    · exact mk_mem_edgeCountIn_filter W.hmy (by simp [U, ChargedTriple.vertsV]) (by simp [U, ChargedTriple.vertsV])
    · exact mk_mem_edgeCountIn_filter hyt (by simp [U, ChargedTriple.vertsV]) (by simp [U, ChargedTriple.vertsV])
    · exact mk_mem_edgeCountIn_filter ((crossingGraph H ol.c).symm.symm _ _ hxt)
        (by simp [U, ChargedTriple.vertsV]) (by simp [U, ChargedTriple.vertsV])
  have hN_zero : edgeCountIn (noncrossingGraph H ol.c) U = 0 := by
    apply edgeCountIn_eq_zero_of_indep
    have htN0 : (noncrossingGraph H ol.c).degree W.t.1 = 0 := (ol.J_high_props W.ht_hi).2.2.2.1
    have ht_no_nc : ∀ z, ¬ (noncrossingGraph H ol.c).Adj W.t.1 z := fun z hz => by
      have hpos : 0 < (noncrossingGraph H ol.c).degree W.t.1 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨z, (SimpleGraph.mem_neighborFinset _ _ _).mpr hz⟩
      omega
    have hnot_xy : ¬ H.Adj W.x.1 W.y.1 := not_adj_of_cliqueFree_three ctx.htf W.hxm.1 W.hmy.1
    obtain ⟨_, _, _, hcxm⟩ := W.colors
    intro u hu v hv hnc
    simp only [U, ChargedTriple.vertsV, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl | rfl
    · exact ht_no_nc v hnc
    · rcases hv with rfl | rfl | rfl | rfl
      · exact ht_no_nc _ ((noncrossingGraph H ol.c).symm.symm _ _ hnc)
      · exact (noncrossingGraph H ol.c).loopless.irrefl _ hnc
      · exact hcxm hnc.2
      · exact hnot_xy hnc.1
    · rcases hv with rfl | rfl | rfl | rfl
      · exact ht_no_nc _ ((noncrossingGraph H ol.c).symm.symm _ _ hnc)
      · exact hcxm hnc.2.symm
      · exact (noncrossingGraph H ol.c).loopless.irrefl _ hnc
      · exact W.hmy.2 hnc.2
    · rcases hv with rfl | rfl | rfl | rfl
      · exact ht_no_nc _ ((noncrossingGraph H ol.c).symm.symm _ _ hnc)
      · exact hnot_xy (H.symm.symm _ _ hnc.1)
      · exact W.hmy.2 hnc.2.symm
      · exact (noncrossingGraph H ol.c).loopless.irrefl _ hnc
  have ht_not_a : W.t.1 ≠ ol.a := (ol.J_high_props W.ht_hi).2.2.2.2.2.2.1
  have ht_not_b : W.t.1 ≠ ol.b := (ol.J_high_props W.ht_hi).2.2.2.2.2.2.2.1
  have haU : ol.a ∈ U ↔ ol.a ∈ W.vertsV := by simp [U, ht_not_a.symm]
  have hbU : ol.b ∈ U ↔ ol.b ∈ W.vertsV := by simp [U, ht_not_b.symm]
  have hsum : ∑ v ∈ U, ol.effSlack v ≤
      7 + (if ol.a ∈ W.vertsV then (1 : ℤ) else 0) + (if ol.b ∈ W.vertsV then 1 else 0) := by
    rw [Finset.sum_insert ht_not_W, ol.effSlack_high W.ht_hi]
    have := W.effSlack_sum_le
    omega
  have hloss := ol.optRestoreCut_loss_nonneg hpU
  simp only [haU, hbU] at hloss
  by_cases ha : ol.a ∈ W.vertsV <;> by_cases hb : ol.b ∈ W.vertsV
  · exact hnot_both ⟨ha, hb⟩
  · simp only [ha, hb, not_false_eq_true, and_self, true_or, ↓reduceIte] at hloss hsum; omega
  · simp only [ha, hb, not_false_eq_true, and_self, or_true, ↓reduceIte] at hloss hsum; omega
  · simp only [ha, hb, or_self, ↓reduceIte] at hloss hsum; omega

/-- Step 2(b): Every common `J`-neighbor `u` of `t, s` outside `W` is high (`J.degree u ≥ 3`). -/
lemma step2_common_neighbor_high {ol : OneLeafCtx ctx} (W : ChargedTriple ol)
    (hsep : W.RootSep) (hts : W.t ≠ W.s)
    {u : {v : V // v ∉ crossingLeaves H ol.c}}
    (huW : u ∉ ({W.x, W.m, W.y} : Finset {v : V // v ∉ crossingLeaves H ol.c}))
    (htu : (leafDeletedCrossingGraph H ol.c).Adj W.t u)
    (hsu : (leafDeletedCrossingGraph H ol.c).Adj W.s u) :
    3 ≤ (leafDeletedCrossingGraph H ol.c).degree u := by
  by_contra hlt
  have hu2 : (leafDeletedCrossingGraph H ol.c).degree u = 2 := by
    have := ol.J_min_deg u; omega
  have hNu : (leafDeletedCrossingGraph H ol.c).neighborFinset u = {W.t, W.s} :=
    neighborFinset_eq_pair hu2 hts ((leafDeletedCrossingGraph H ol.c).symm.symm _ _ htu)
      ((leafDeletedCrossingGraph H ol.c).symm.symm _ _ hsu)
  let Cu := (lowSubgraph (leafDeletedCrossingGraph H ol.c)).connectedComponentMk ⟨u, hu2⟩
  have huCu : u ∈ lowCompVerts (leafDeletedCrossingGraph H ol.c) Cu :=
    (mem_lowCompVerts _ _ _).mpr ⟨hu2, rfl⟩
  have hCu_eq : lowCompVerts (leafDeletedCrossingGraph H ol.c) Cu = {u} := by
    apply lowComp_singleton_eq huCu
    intro w huw
    have hwN : w ∈ (leafDeletedCrossingGraph H ol.c).neighborFinset u :=
      (SimpleGraph.mem_neighborFinset _ _ _).mpr huw
    rw [hNu, Finset.mem_insert, Finset.mem_singleton] at hwN
    rcases hwN with rfl | rfl
    · have := W.ht_hi; omega
    · have := W.hs_hi; omega
  have hu_ne_q : u.1 ≠ ol.q := by
    intro hq
    have huq : u = ⟨ol.q, ol.q_not_leaf⟩ := Subtype.ext hq
    have hCe : Cu = ol.compQ := lowCompVerts_eq_of_mem (huq ▸ huCu) ol.q_mem_compQ
    have hge3 := card_ge_three_of_isChargedLowComp ol.step1_two_charged_components.2.2.1
    rw [← hCe, hCu_eq, Finset.card_singleton] at hge3; omega
  have hu_ne_r : u.1 ≠ ol.r := by
    intro hr
    have hur : u = ⟨ol.r, ol.r_not_leaf⟩ := Subtype.ext hr
    have hCe : Cu = ol.compR := lowCompVerts_eq_of_mem (hur ▸ huCu) ol.r_mem_compR
    have hge3 := card_ge_three_of_isChargedLowComp ol.step1_two_charged_components.2.2.2.1
    rw [← hCe, hCu_eq, Finset.card_singleton] at hge3; omega
  have hu_not_other : u ∉ lowCompVerts (leafDeletedCrossingGraph H ol.c) W.otherCharged := by
    intro hm
    have hCe : Cu = W.otherCharged := lowCompVerts_eq_of_mem huCu hm
    have hge3 := card_ge_three_of_isChargedLowComp W.otherCharged_isCharged
    rw [← hCe, hCu_eq, Finset.card_singleton] at hge3; omega
  -- Construct `U = {W.t.1, W.s.1, u.1} ∪ W.vertsV` (6 vertices, hexagon of crossing edges, 0 nc edges).
  have ht_not_W : W.t.1 ∉ W.vertsV := fun hm => by
    apply W.ht_not_in_W
    simp only [ChargedTriple.vertsV, Finset.mem_insert, Finset.mem_singleton] at hm ⊢
    rcases hm with h | h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr (Subtype.ext h))
  have hs_not_W : W.s.1 ∉ W.vertsV := fun hm => by
    apply W.hs_not_in_W
    simp only [ChargedTriple.vertsV, Finset.mem_insert, Finset.mem_singleton] at hm ⊢
    rcases hm with h | h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr (Subtype.ext h))
  have hu_not_W : u.1 ∉ W.vertsV := fun hm => by
    apply huW
    simp only [ChargedTriple.vertsV, Finset.mem_insert, Finset.mem_singleton] at hm ⊢
    rcases hm with h | h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr (Subtype.ext h))
  have hts_v : W.t.1 ≠ W.s.1 := fun h => hts (Subtype.ext h)
  have htu_v : W.t.1 ≠ u.1 := (crossingGraph H ol.c).ne_of_adj htu
  have hsu_v : W.s.1 ≠ u.1 := (crossingGraph H ol.c).ne_of_adj hsu
  have hxm_v : W.x.1 ≠ W.m.1 := fun h => W.hxm_ne (Subtype.ext h)
  have hmy_v : W.m.1 ≠ W.y.1 := fun h => W.hmy_ne (Subtype.ext h)
  have hxy_v : W.x.1 ≠ W.y.1 := fun h => W.hxy_ne (Subtype.ext h)
  have htx_v : W.t.1 ≠ W.x.1 := fun h => ht_not_W (by simp [ChargedTriple.vertsV, h])
  have htm_v : W.t.1 ≠ W.m.1 := fun h => ht_not_W (by simp [ChargedTriple.vertsV, h])
  have hty_v : W.t.1 ≠ W.y.1 := fun h => ht_not_W (by simp [ChargedTriple.vertsV, h])
  have hsx_v : W.s.1 ≠ W.x.1 := fun h => hs_not_W (by simp [ChargedTriple.vertsV, h])
  have hsm_v : W.s.1 ≠ W.m.1 := fun h => hs_not_W (by simp [ChargedTriple.vertsV, h])
  have hsy_v : W.s.1 ≠ W.y.1 := fun h => hs_not_W (by simp [ChargedTriple.vertsV, h])
  have hux_v : u.1 ≠ W.x.1 := fun h => hu_not_W (by simp [ChargedTriple.vertsV, h])
  have hum_v : u.1 ≠ W.m.1 := fun h => hu_not_W (by simp [ChargedTriple.vertsV, h])
  have huy_v : u.1 ≠ W.y.1 := fun h => hu_not_W (by simp [ChargedTriple.vertsV, h])
  let U : Finset V := insert W.t.1 (insert W.s.1 (insert u.1 W.vertsV))
  have hpU : ol.p ∉ U := by
    simp only [U, ChargedTriple.vertsV, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨((ol.not_leaf_iff _).mp W.t.2).symm, ((ol.not_leaf_iff _).mp W.s.2).symm,
      ((ol.not_leaf_iff _).mp u.2).symm, ((ol.not_leaf_iff _).mp W.x.2).symm,
      ((ol.not_leaf_iff _).mp W.m.2).symm, ((ol.not_leaf_iff _).mp W.y.2).symm⟩
  have hF_ge6 : 6 ≤ edgeCountIn (crossingGraph H ol.c) U := by
    let E : Finset (Sym2 V) :=
      {s(W.x.1, W.m.1), s(W.m.1, W.y.1), s(W.y.1, W.s.1),
       s(W.s.1, u.1), s(u.1, W.t.1), s(W.t.1, W.x.1)}
    have hEcard : E.card = 6 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
      · simp [htu_v.symm, hux_v]
      · simp [hsu_v, hts_v.symm, hsx_v]
      · simp [hsy_v.symm, huy_v.symm, hty_v.symm, hxy_v.symm]
      · simp [hmy_v, hsm_v.symm, hum_v.symm, htm_v.symm, hxm_v.symm]
      · simp [hxm_v, hxy_v, hsx_v.symm, hux_v.symm, htx_v.symm, htm_v.symm]
    rw [← hEcard]
    apply card_le_edgeCountIn
    intro e he
    simp only [E, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact mk_mem_edgeCountIn_filter W.hxm (by simp [U, ChargedTriple.vertsV]) (by simp [U, ChargedTriple.vertsV])
    · exact mk_mem_edgeCountIn_filter W.hmy (by simp [U, ChargedTriple.vertsV]) (by simp [U, ChargedTriple.vertsV])
    · exact mk_mem_edgeCountIn_filter W.hys (by simp [U, ChargedTriple.vertsV]) (by simp [U, ChargedTriple.vertsV])
    · exact mk_mem_edgeCountIn_filter hsu (by simp [U, ChargedTriple.vertsV]) (by simp [U, ChargedTriple.vertsV])
    · exact mk_mem_edgeCountIn_filter ((crossingGraph H ol.c).symm.symm _ _ htu)
        (by simp [U, ChargedTriple.vertsV]) (by simp [U, ChargedTriple.vertsV])
    · exact mk_mem_edgeCountIn_filter ((crossingGraph H ol.c).symm.symm _ _ W.hxt)
        (by simp [U, ChargedTriple.vertsV]) (by simp [U, ChargedTriple.vertsV])
  have hN_zero : edgeCountIn (noncrossingGraph H ol.c) U = 0 := by
    apply edgeCountIn_eq_zero_of_indep
    have htN0 : (noncrossingGraph H ol.c).degree W.t.1 = 0 := (ol.J_high_props W.ht_hi).2.2.2.1
    have hsN0 : (noncrossingGraph H ol.c).degree W.s.1 = 0 := (ol.J_high_props W.hs_hi).2.2.2.1
    have ht_no_nc : ∀ z, ¬ (noncrossingGraph H ol.c).Adj W.t.1 z := fun z hz => by
      have hpos : 0 < (noncrossingGraph H ol.c).degree W.t.1 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨z, (SimpleGraph.mem_neighborFinset _ _ _).mpr hz⟩
      omega
    have hs_no_nc : ∀ z, ¬ (noncrossingGraph H ol.c).Adj W.s.1 z := fun z hz => by
      have hpos : 0 < (noncrossingGraph H ol.c).degree W.s.1 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨z, (SimpleGraph.mem_neighborFinset _ _ _).mpr hz⟩
      omega
    have hnot_xy : ¬ H.Adj W.x.1 W.y.1 := not_adj_of_cliqueFree_three ctx.htf W.hxm.1 W.hmy.1
    have hnot_xu : ¬ H.Adj W.x.1 u.1 := not_adj_of_cliqueFree_three ctx.htf W.hxt.1 htu.1
    have hnot_yu : ¬ H.Adj W.y.1 u.1 := not_adj_of_cliqueFree_three ctx.htf W.hys.1 hsu.1
    obtain ⟨hcxy, hctm, _, hcxm⟩ := W.colors
    have hcum : ol.c u.1 ≠ ol.c W.m.1 := by rw [← hctm]; exact htu.2.symm
    intro v₁ hv₁ v₂ hv₂ hnc
    simp only [U, ChargedTriple.vertsV, Finset.mem_insert, Finset.mem_singleton] at hv₁ hv₂
    rcases hv₁ with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ht_no_nc v₂ hnc
    · exact hs_no_nc v₂ hnc
    · rcases hv₂ with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ht_no_nc _ ((noncrossingGraph H ol.c).symm.symm _ _ hnc)
      · exact hs_no_nc _ ((noncrossingGraph H ol.c).symm.symm _ _ hnc)
      · exact (noncrossingGraph H ol.c).loopless.irrefl _ hnc
      · exact hnot_xu (H.symm.symm _ _ hnc.1)
      · exact hcum hnc.2
      · exact hnot_yu (H.symm.symm _ _ hnc.1)
    · rcases hv₂ with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ht_no_nc _ ((noncrossingGraph H ol.c).symm.symm _ _ hnc)
      · exact hs_no_nc _ ((noncrossingGraph H ol.c).symm.symm _ _ hnc)
      · exact hnot_xu hnc.1
      · exact (noncrossingGraph H ol.c).loopless.irrefl _ hnc
      · exact hcxm hnc.2
      · exact hnot_xy hnc.1
    · rcases hv₂ with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ht_no_nc _ ((noncrossingGraph H ol.c).symm.symm _ _ hnc)
      · exact hs_no_nc _ ((noncrossingGraph H ol.c).symm.symm _ _ hnc)
      · exact hcum hnc.2.symm
      · exact hcxm hnc.2.symm
      · exact (noncrossingGraph H ol.c).loopless.irrefl _ hnc
      · exact W.hmy.2 hnc.2
    · rcases hv₂ with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ht_no_nc _ ((noncrossingGraph H ol.c).symm.symm _ _ hnc)
      · exact hs_no_nc _ ((noncrossingGraph H ol.c).symm.symm _ _ hnc)
      · exact hnot_yu hnc.1
      · exact hnot_xy (H.symm.symm _ _ hnc.1)
      · exact W.hmy.2 hnc.2.symm
      · exact (noncrossingGraph H ol.c).loopless.irrefl _ hnc
  have ht_ne_a : W.t.1 ≠ ol.a := (ol.J_high_props W.ht_hi).2.2.2.2.2.2.1
  have ht_ne_b : W.t.1 ≠ ol.b := (ol.J_high_props W.ht_hi).2.2.2.2.2.2.2.1
  have hs_ne_a : W.s.1 ≠ ol.a := (ol.J_high_props W.hs_hi).2.2.2.2.2.2.1
  have hs_ne_b : W.s.1 ≠ ol.b := (ol.J_high_props W.hs_hi).2.2.2.2.2.2.2.1
  -- Show `U` meets at most one root `{a, b}`:
  have hnot_both_ab : ¬ (ol.a ∈ U ∧ ol.b ∈ U) := by
    rintro ⟨haU, hbU⟩
    have ha' : ol.a = u.1 ∨ ol.a ∈ W.vertsV := by
      simp only [U, Finset.mem_insert] at haU
      rcases haU with h | h | h | h
      · exact (ht_ne_a h.symm).elim
      · exact (hs_ne_a h.symm).elim
      · exact Or.inl h
      · exact Or.inr h
    have hb' : ol.b = u.1 ∨ ol.b ∈ W.vertsV := by
      simp only [U, Finset.mem_insert] at hbU
      rcases hbU with h | h | h | h
      · exact (ht_ne_b h.symm).elim
      · exact (hs_ne_b h.symm).elim
      · exact Or.inl h
      · exact Or.inr h
    rcases ha' with hau | haW <;> rcases hb' with hbu | hbW
    · exact ol.a_ne_b (hau.trans hbu.symm)
    · have haO := (hsep.2 hbW).2
      exact hu_not_other ((Subtype.ext hau : ⟨ol.a, ol.a_not_leaf⟩ = u) ▸ haO)
    · have hbO := (hsep.1 haW).2
      exact hu_not_other ((Subtype.ext hbu : ⟨ol.b, ol.b_not_leaf⟩ = u) ▸ hbO)
    · exact (hsep.1 haW).1 hbW
  have hu_eff : ol.effSlack u.1 = if u.1 = ol.a ∨ u.1 = ol.b then 2 else 1 := by
    by_cases hab : u.1 = ol.a ∨ u.1 = ol.b
    · rw [if_pos hab, ol.effSlack_eq_two_of_root hab]
    · rw [if_neg hab]
      push Not at hab
      exact ol.effSlack_ord_low hu2 hab.1 hab.2 hu_ne_q hu_ne_r
  have hsum : ∑ v ∈ U, ol.effSlack v ≤
      11 + (if ol.a ∈ U then (1 : ℤ) else 0) + (if ol.b ∈ U then 1 else 0) := by
    have ht_not1 : W.t.1 ∉ insert W.s.1 (insert u.1 W.vertsV) := by
      simp [hts_v, htu_v, ht_not_W]
    have hs_not1 : W.s.1 ∉ insert u.1 W.vertsV := by
      simp [hsu_v, hs_not_W]
    rw [Finset.sum_insert ht_not1, Finset.sum_insert hs_not1, Finset.sum_insert hu_not_W,
      ol.effSlack_high W.ht_hi, ol.effSlack_high W.hs_hi, hu_eff]
    have hW := W.effSlack_sum_le
    have haU_iff : ol.a ∈ U ↔ u.1 = ol.a ∨ ol.a ∈ W.vertsV := by
      simp [U, ht_ne_a.symm, hs_ne_a.symm, eq_comm]
    have hbU_iff : ol.b ∈ U ↔ u.1 = ol.b ∨ ol.b ∈ W.vertsV := by
      simp [U, ht_ne_b.symm, hs_ne_b.symm, eq_comm]
    simp only [haU_iff, hbU_iff]
    by_cases hua : u.1 = ol.a
    · have haW : ol.a ∉ W.vertsV := fun h => hu_not_W (hua ▸ h)
      have hub : u.1 ≠ ol.b := fun h => ol.a_ne_b (hua.symm.trans h)
      rw [if_pos (Or.inl hua), if_pos (Or.inl hua)]
      rw [if_neg haW] at hW
      by_cases hbW : ol.b ∈ W.vertsV
      · rw [if_pos (Or.inr hbW)]; rw [if_pos hbW] at hW; omega
      · rw [if_neg (not_or.mpr ⟨hub, hbW⟩)]; rw [if_neg hbW] at hW; omega
    · by_cases hub : u.1 = ol.b
      · have hbW : ol.b ∉ W.vertsV := fun h => hu_not_W (hub ▸ h)
        rw [if_pos (Or.inr hub), if_pos (Or.inl hub)]
        rw [if_neg hbW] at hW
        by_cases haW : ol.a ∈ W.vertsV
        · rw [if_pos (Or.inr haW)]; rw [if_pos haW] at hW; omega
        · rw [if_neg (not_or.mpr ⟨hua, haW⟩)]; rw [if_neg haW] at hW; omega
      · rw [if_neg (not_or.mpr ⟨hua, hub⟩)]
        by_cases haW : ol.a ∈ W.vertsV <;> by_cases hbW : ol.b ∈ W.vertsV
        · rw [if_pos (Or.inr haW), if_pos (Or.inr hbW)]; rw [if_pos haW, if_pos hbW] at hW; omega
        · rw [if_pos (Or.inr haW), if_neg (not_or.mpr ⟨hub, hbW⟩)]; rw [if_pos haW, if_neg hbW] at hW; omega
        · rw [if_neg (not_or.mpr ⟨hua, haW⟩), if_pos (Or.inr hbW)]; rw [if_neg haW, if_pos hbW] at hW; omega
        · rw [if_neg (not_or.mpr ⟨hua, haW⟩), if_neg (not_or.mpr ⟨hub, hbW⟩)]; rw [if_neg haW, if_neg hbW] at hW; omega
  have hloss := ol.optRestoreCut_loss_nonneg hpU
  by_cases ha : ol.a ∈ U <;> by_cases hb : ol.b ∈ U
  · exact hnot_both_ab ⟨ha, hb⟩
  · simp only [ha, hb, not_false_eq_true, and_self, true_or, ↓reduceIte] at hloss hsum; omega
  · simp only [ha, hb, not_false_eq_true, and_self, or_true, ↓reduceIte] at hloss hsum; omega
  · simp only [ha, hb, or_self, ↓reduceIte] at hloss hsum; omega

/-- Step 2(c): The triple quotient `L = tripleQuotientGraph J x m y t s` cannot simultaneously
satisfy `δ(L) ≥ 2`, `Δ(L) ≥ 3`, and `hyChargedCount L ≤ 1`. -/
lemma step2_quotient_no_lift {ol : OneLeafCtx ctx} (W : ChargedTriple ol)
    (hts : W.t ≠ W.s) :
    ¬ ((∀ v, 2 ≤ (tripleQuotientGraph (leafDeletedCrossingGraph H ol.c) W.x W.m W.y W.t W.s).degree v) ∧
      (∃ v, 3 ≤ (tripleQuotientGraph (leafDeletedCrossingGraph H ol.c) W.x W.m W.y W.t W.s).degree v) ∧
      (∀ C₁ C₂ : (lowSubgraph (tripleQuotientGraph (leafDeletedCrossingGraph H ol.c) W.x W.m W.y W.t W.s)).ConnectedComponent,
        4 ≤ (lowCompVerts (tripleQuotientGraph (leafDeletedCrossingGraph H ol.c) W.x W.m W.y W.t W.s) C₁).card →
        4 ≤ (lowCompVerts (tripleQuotientGraph (leafDeletedCrossingGraph H ol.c) W.x W.m W.y W.t W.s) C₂).card →
        C₁ = C₂) ∧
      hyChargedCount (tripleQuotientGraph (leafDeletedCrossingGraph H ol.c) W.x W.m W.y W.t W.s) ≤ 1) := by
  rintro ⟨hmin, hhigh, hunique4, hch⟩
  have hbip : ∀ u v : {v : V // v ∉ crossingLeaves H ol.c},
      (leafDeletedCrossingGraph H ol.c).Adj u v → ol.c u.1 ≠ ol.c v.1 := fun _ _ h => h.2
  have htm : W.t ≠ W.m := fun h => W.ht_not_in_W (by simp [h])
  have hsm : W.s ≠ W.m := fun h => W.hs_not_in_W (by simp [h])
  have hLconn : (tripleQuotientGraph (leafDeletedCrossingGraph H ol.c) W.x W.m W.y W.t W.s).Connected :=
    tripleQuotientGraph_connected hbip ol.J_connected W.hxm W.hmy W.hxy_ne W.hdx W.hdm W.hdy
      W.hxt W.hys htm hsm hts
  have hLcard_add := tripleQuotientGraph_card hbip W.hxm W.hmy W.hxy_ne W.hxt W.hys htm hsm hts
  have hJcard := ol.J_card
  have hk3 := ol.k_ge_three
  have hLcard : Fintype.card {v : {v : V // v ∉ crossingLeaves H ol.c} //
      v ∉ ({W.x, W.m, W.y, W.s} : Finset {v : V // v ∉ crossingLeaves H ol.c})} = 4 * k - 6 := by
    omega
  have hhy := lb_hy_bound_of_fin ctx.hHY
    (tripleQuotientGraph (leafDeletedCrossingGraph H ol.c) W.x W.m W.y W.t W.s)
    hLconn hmin hhigh hunique4
  rw [hLcard] at hhy
  have htdsL : totalDominationNumber
      (tripleQuotientGraph (leafDeletedCrossingGraph H ol.c) W.x W.m W.y W.t W.s) ≤ 2 * k - 3 := by
    omega
  obtain ⟨D_L, hDL_card, hDL_tds⟩ :=
    exists_totalDominationNumber_card_eq (hasNoIsolated_of_two_le_degree hmin)
  obtain ⟨D_J, hDJ_tds, hDJ_card, _, _⟩ :=
    bipartite_triple_quotient_lift hbip W.hxm W.hmy W.hxt W.hys htm hts hDL_tds
  have hk12 := two_mul_k12IsolationNumber_le_of_leafDeleted_tds
    ctx.deg_two_or_three ctx.ports_nonadj ol.hmax hDJ_tds
  have hcontra := ctx.hcontra
  omega

/-- Abstract degree characterization of `tripleQuotientGraph J x m y t s` for any finite graph `J`. -/
lemma abstract_tripleQuotientGraph_degrees
    {α : Type*} [Fintype α] [DecidableEq α]
    (J : SimpleGraph α) [DecidableRel J.Adj]
    {x m y t s : α}
    (hNx : J.neighborFinset x = {t, m})
    (hNm : J.neighborFinset m = {x, y})
    (hNy : J.neighborFinset y = {m, s})
    (ht_deg3 : J.degree t = 3)
    (hs_deg3 : J.degree s = 3)
    (ht_not_W : t ∉ ({x, m, y} : Finset α))
    (hs_not_W : s ∉ ({x, m, y} : Finset α))
    (hts : t ≠ s)
    (hnot_ts : ¬ J.Adj t s)
    (ht_not_del : t ∉ ({x, m, y, s} : Finset α)) :
    let Nt := J.neighborFinset t \ {x}
    let Ns := J.neighborFinset s \ {y}
    let I := Nt ∩ Ns
    let z : {v : α // v ∉ ({x, m, y, s} : Finset α)} := ⟨t, ht_not_del⟩
    (tripleQuotientGraph J x m y t s).degree z = 4 - I.card ∧
    ∀ v : {v : α // v ∉ ({x, m, y, s} : Finset α)},
      v ≠ z →
      (tripleQuotientGraph J x m y t s).degree v = J.degree v.1 - if v.1 ∈ I then 1 else 0 := by
  classical
  intro Nt Ns I z
  have htm : t ≠ m := fun h => ht_not_W (by simp [h])
  have hsm : s ≠ m := fun h => hs_not_W (by simp [h])
  have hxt : J.Adj x t := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hNx]; simp)
  have hys : J.Adj y s := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hNy]; simp)
  have htx_in : x ∈ J.neighborFinset t :=
    (SimpleGraph.mem_neighborFinset _ _ _).mpr (J.symm.symm _ _ hxt)
  have hsy_in : y ∈ J.neighborFinset s :=
    (SimpleGraph.mem_neighborFinset _ _ _).mpr (J.symm.symm _ _ hys)
  have hNt_card : Nt.card = 2 := by
    rw [Finset.card_sdiff, Finset.singleton_inter_of_mem htx_in, Finset.card_singleton,
      SimpleGraph.card_neighborFinset_eq_degree, ht_deg3]
  have hNs_card : Ns.card = 2 := by
    rw [Finset.card_sdiff, Finset.singleton_inter_of_mem hsy_in, Finset.card_singleton,
      SimpleGraph.card_neighborFinset_eq_degree, hs_deg3]
  have hNt_disj : ∀ w ∈ Nt, w ∉ ({x, m, y, t, s} : Finset α) := by
    intro w hw
    rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_singleton] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨hw.2, ?_, ?_, (J.ne_of_adj hw.1).symm, ?_⟩
    · intro hm
      have hmt : t ∈ J.neighborFinset m :=
        (SimpleGraph.mem_neighborFinset _ _ _).mpr (J.symm.symm _ _ (hm ▸ hw.1))
      rw [hNm, Finset.mem_insert, Finset.mem_singleton] at hmt
      rcases hmt with h | h <;> exact ht_not_W (by simp [h])
    · intro hy
      have hyt : t ∈ J.neighborFinset y :=
        (SimpleGraph.mem_neighborFinset _ _ _).mpr (J.symm.symm _ _ (hy ▸ hw.1))
      rw [hNy, Finset.mem_insert, Finset.mem_singleton] at hyt
      rcases hyt with h | h
      · exact htm h
      · exact hts h
    · intro hs; exact hnot_ts (hs ▸ hw.1)
  have hNs_disj : ∀ w ∈ Ns, w ∉ ({x, m, y, t, s} : Finset α) := by
    intro w hw
    rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_singleton] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_, hw.2, ?_, (J.ne_of_adj hw.1).symm⟩
    · intro hx
      have hxs : s ∈ J.neighborFinset x :=
        (SimpleGraph.mem_neighborFinset _ _ _).mpr (J.symm.symm _ _ (hx ▸ hw.1))
      rw [hNx, Finset.mem_insert, Finset.mem_singleton] at hxs
      rcases hxs with h | h
      · exact hts h.symm
      · exact hsm h
    · intro hm
      have hms : s ∈ J.neighborFinset m :=
        (SimpleGraph.mem_neighborFinset _ _ _).mpr (J.symm.symm _ _ (hm ▸ hw.1))
      rw [hNm, Finset.mem_insert, Finset.mem_singleton] at hms
      rcases hms with h | h <;> exact hs_not_W (by simp [h])
    · intro ht; exact hnot_ts (J.symm.symm _ _ (ht ▸ hw.1))
  have hLz_nb : ((tripleQuotientGraph J x m y t s).neighborFinset z).image Subtype.val = Nt ∪ Ns := by
    ext w
    simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset, Finset.mem_union]
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨_, hadj⟩ := hv
      rw [if_pos rfl] at hadj
      have hvw : v.1 ∉ ({x, m, y, s} : Finset α) := v.2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hvw
      rcases hadj with ht | hs
      · left; exact Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr ht,
          Finset.notMem_singleton.mpr hvw.1⟩
      · right; exact Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hs,
          Finset.notMem_singleton.mpr hvw.2.2.1⟩
    · intro hw
      have hw_not : w ∉ ({x, m, y, s} : Finset α) := by
        rcases hw with ht | hs
        · have := hNt_disj w ht; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this ⊢; tauto
        · have := hNs_disj w hs; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this ⊢; tauto
      have hwt : w ≠ t := by
        rcases hw with ht | hs
        · have := hNt_disj w ht; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this; exact this.2.2.2.1
        · have := hNs_disj w hs; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this; exact this.2.2.2.1
      refine ⟨⟨w, hw_not⟩, ⟨fun h => hwt (congrArg Subtype.val h).symm, ?_⟩, rfl⟩
      rw [if_pos rfl]
      rcases hw with ht | hs
      · exact Or.inl ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp ht).1)
      · exact Or.inr ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp hs).1)
  have hLz_deg : (tripleQuotientGraph J x m y t s).degree z = 4 - I.card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree,
      ← Finset.card_image_of_injective _ Subtype.val_injective, hLz_nb]
    have hu := Finset.card_union_add_card_inter Nt Ns
    change (Nt ∪ Ns).card + I.card = Nt.card + Ns.card at hu
    omega
  have hLv_deg : ∀ v : {v : α // v ∉ ({x, m, y, s} : Finset α)}, v ≠ z →
      (tripleQuotientGraph J x m y t s).degree v = J.degree v.1 - if v.1 ∈ I then 1 else 0 := by
    intro v hvz
    have hvt : v.1 ≠ t := fun h => hvz (Subtype.ext h)
    have hv_not : v.1 ∉ ({x, m, y, s} : Finset α) := v.2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv_not
    have hnoW : ∀ w, J.Adj v.1 w → w ∉ ({x, m, y} : Finset α) := by
      intro w hvw hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with hw | hw | hw
      · have : v.1 ∈ J.neighborFinset x :=
          (SimpleGraph.mem_neighborFinset _ _ _).mpr (J.symm.symm _ _ (hw ▸ hvw))
        rw [hNx, Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h | h
        · exact hvt h
        · exact hv_not.2.1 h
      · have : v.1 ∈ J.neighborFinset m :=
          (SimpleGraph.mem_neighborFinset _ _ _).mpr (J.symm.symm _ _ (hw ▸ hvw))
        rw [hNm, Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h | h
        · exact hv_not.1 h
        · exact hv_not.2.2.1 h
      · have : v.1 ∈ J.neighborFinset y :=
          (SimpleGraph.mem_neighborFinset _ _ _).mpr (J.symm.symm _ _ (hw ▸ hvw))
        rw [hNy, Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h | h
        · exact hv_not.2.1 h
        · exact hv_not.2.2.2 h
    let f : {w // w ∈ J.neighborFinset v.1} → {u : α // u ∉ ({x, m, y, s} : Finset α)} :=
      fun p => if hws : p.1 = s then z
        else ⟨p.1, by
          have hvw := (SimpleGraph.mem_neighborFinset _ _ _).mp p.2
          have hnotW := hnoW p.1 hvw
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnotW ⊢
          exact ⟨hnotW.1, hnotW.2.1, hnotW.2.2, hws⟩⟩
    have hsurj : (tripleQuotientGraph J x m y t s).neighborFinset v =
        (J.neighborFinset v.1).attach.image f := by
      ext u
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image, Finset.mem_attach, true_and]
      constructor
      · rintro ⟨_, hadj⟩
        rw [if_neg hvt] at hadj
        by_cases huz : u.1 = t
        · rw [if_pos huz] at hadj
          have huz_eq : u = z := Subtype.ext huz
          rcases hadj with ht | hs
          · refine ⟨⟨t, (SimpleGraph.mem_neighborFinset _ _ _).mpr ht⟩, ?_⟩
            dsimp [f]; rw [dif_neg hts]; exact huz_eq.symm
          · refine ⟨⟨s, (SimpleGraph.mem_neighborFinset _ _ _).mpr hs⟩, ?_⟩
            dsimp [f]; rw [dif_pos rfl]; exact huz_eq.symm
        · rw [if_neg huz] at hadj
          refine ⟨⟨u.1, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj⟩, ?_⟩
          have hus : u.1 ≠ s := fun h => u.2 (by simp [h])
          dsimp [f]; rw [dif_neg hus]
      · rintro ⟨⟨w, hw⟩, rfl⟩
        have hvw := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
        dsimp [f]
        by_cases hws : w = s
        · rw [dif_pos hws]
          refine ⟨hvz, ?_⟩
          rw [if_neg hvt, if_pos rfl]
          exact Or.inr (hws ▸ hvw)
        · rw [dif_neg hws]
          have hvw_ne : v.1 ≠ w := J.ne_of_adj hvw
          refine ⟨fun h => hvw_ne (congrArg Subtype.val h), ?_⟩
          rw [if_neg hvt]
          by_cases hwt : w = t
          · rw [if_pos hwt]; exact Or.inl (hwt ▸ hvw)
          · rw [if_neg hwt]; exact hvw
    have hvI_iff : v.1 ∈ I ↔ J.Adj v.1 t ∧ J.Adj v.1 s := by
      simp only [I, Nt, Ns, Finset.mem_inter, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset,
        Finset.mem_singleton]
      exact ⟨fun ⟨⟨ht, _⟩, ⟨hs, _⟩⟩ => ⟨J.symm.symm _ _ ht, J.symm.symm _ _ hs⟩,
        fun ⟨ht, hs⟩ => ⟨⟨J.symm.symm _ _ ht, hv_not.1⟩, ⟨J.symm.symm _ _ hs, hv_not.2.2.1⟩⟩⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hsurj]
    by_cases hvI : v.1 ∈ I
    · rw [if_pos hvI]
      obtain ⟨hvt_adj, hvs_adj⟩ := hvI_iff.mp hvI
      have hts_mem : t ∈ J.neighborFinset v.1 ∧ s ∈ J.neighborFinset v.1 :=
        ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hvt_adj,
         (SimpleGraph.mem_neighborFinset _ _ _).mpr hvs_adj⟩
      let S' := (J.neighborFinset v.1).attach.filter (fun p => p.1 ≠ s)
      have himg_eq : (J.neighborFinset v.1).attach.image f = S'.image f := by
        ext u; simp only [Finset.mem_image, S', Finset.mem_filter, Finset.mem_attach, true_and]
        constructor
        · rintro ⟨⟨w, hw⟩, rfl⟩
          by_cases hws : w = s
          · refine ⟨⟨t, hts_mem.1⟩, hts, ?_⟩
            dsimp [f]; rw [dif_pos hws, dif_neg hts]
          · exact ⟨⟨w, hw⟩, hws, rfl⟩
        · rintro ⟨p, _, rfl⟩; exact ⟨p, rfl⟩
      have hinj : Set.InjOn f S' := by
        intro p₁ hp₁ p₂ hp₂ heq
        have h1s : p₁.1 ≠ s := (Finset.mem_filter.mp hp₁).2
        have h2s : p₂.1 ≠ s := (Finset.mem_filter.mp hp₂).2
        dsimp [f] at heq
        rw [dif_neg h1s, dif_neg h2s] at heq
        exact Subtype.ext (Subtype.mk.inj heq)
      rw [himg_eq, Finset.card_image_of_injOn hinj]
      have hScard : S'.card = (J.neighborFinset v.1 \ {s}).card := by
        refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
        · intro p hp; exact Finset.mem_sdiff.mpr ⟨p.2, Finset.notMem_singleton.mpr (Finset.mem_filter.mp hp).2⟩
        · intro _ _ _ _ h; exact Subtype.ext h
        · intro w hw
          obtain ⟨hwN, hws⟩ := Finset.mem_sdiff.mp hw
          exact ⟨⟨w, hwN⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, Finset.notMem_singleton.mp hws⟩, rfl⟩
      rw [hScard, Finset.card_sdiff, Finset.singleton_inter_of_mem hts_mem.2, Finset.card_singleton,
        SimpleGraph.card_neighborFinset_eq_degree]
    · rw [if_neg hvI, Nat.sub_zero]
      have hinj : Set.InjOn f (J.neighborFinset v.1).attach := by
        intro p₁ _ p₂ _ heq
        dsimp [f] at heq
        by_cases h1 : p₁.1 = s <;> by_cases h2 : p₂.1 = s
        · exact Subtype.ext (h1.trans h2.symm)
        · rw [dif_pos h1, dif_neg h2] at heq
          have h2t : p₂.1 = t := (Subtype.mk.inj heq).symm
          have ht_mem : t ∈ J.neighborFinset v.1 := by simpa [h2t] using p₂.2
          have hs_mem : s ∈ J.neighborFinset v.1 := by simpa [h1] using p₁.2
          exact (hvI (hvI_iff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mp ht_mem,
            (SimpleGraph.mem_neighborFinset _ _ _).mp hs_mem⟩)).elim
        · rw [dif_neg h1, dif_pos h2] at heq
          have h1t : p₁.1 = t := Subtype.mk.inj heq
          have ht_mem : t ∈ J.neighborFinset v.1 := by simpa [h1t] using p₁.2
          have hs_mem : s ∈ J.neighborFinset v.1 := by simpa [h2] using p₂.2
          exact (hvI (hvI_iff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mp ht_mem,
            (SimpleGraph.mem_neighborFinset _ _ _).mp hs_mem⟩)).elim
        · rw [dif_neg h1, dif_neg h2] at heq
          exact Subtype.ext (Subtype.mk.inj heq)
      rw [Finset.card_image_of_injOn hinj, Finset.card_attach,
        SimpleGraph.card_neighborFinset_eq_degree]
  exact ⟨hLz_deg, hLv_deg⟩

/-- Helper: low-component walk transport between `J` and `tripleQuotientGraph J x m y t s`. -/
lemma abstract_tripleQuotientGraph_avoid_I_other
    {α : Type*} [Fintype α] [DecidableEq α]
    (J : SimpleGraph α) [DecidableRel J.Adj]
    {x m y t s : α}
    {C_W C_other : (lowSubgraph J).ConnectedComponent}
    (hCW : lowCompVerts J C_W = {x, m, y})
    (hother_le2 : ∀ C, C ≠ C_W → C ≠ C_other → (lowCompVerts J C).card ≤ 2)
    (ht_not_del : t ∉ ({x, m, y, s} : Finset α))
    (hLz_deg : 3 ≤ (tripleQuotientGraph J x m y t s).degree ⟨t, ht_not_del⟩)
    (hLv_deg : ∀ v : {v : α // v ∉ ({x, m, y, s} : Finset α)}, v ≠ ⟨t, ht_not_del⟩ →
      (tripleQuotientGraph J x m y t s).degree v =
        J.degree v.1 - if v.1 ∈ (J.neighborFinset t \ {x}) ∩ (J.neighborFinset s \ {y}) then 1 else 0)
    (C_L : (lowSubgraph (tripleQuotientGraph J x m y t s)).ConnectedComponent)
    (hge3_L : 3 ≤ (lowCompVerts (tripleQuotientGraph J x m y t s) C_L).card)
    (hnoI : ∀ v ∈ lowCompVerts (tripleQuotientGraph J x m y t s) C_L,
      v.1 ∉ (J.neighborFinset t \ {x}) ∩ (J.neighborFinset s \ {y})) :
    ∀ v ∈ lowCompVerts (tripleQuotientGraph J x m y t s) C_L, v.1 ∈ lowCompVerts J C_other := by
  intro v hv
  have hvz : v ≠ ⟨t, ht_not_del⟩ := fun h => by
    have := lowCompVerts_degree_eq_two hv; rw [h] at this; omega
  have hvJ2 : J.degree v.1 = 2 := by
    have h1 := lowCompVerts_degree_eq_two hv
    rw [hLv_deg v hvz, if_neg (hnoI v hv), Nat.sub_zero] at h1; exact h1
  let C_J := (lowSubgraph J).connectedComponentMk ⟨v.1, hvJ2⟩
  have hvCJ : v.1 ∈ lowCompVerts J C_J := (mem_lowCompVerts _ _ _).mpr ⟨hvJ2, rfl⟩
  have hsub : (lowCompVerts (tripleQuotientGraph J x m y t s) C_L).image Subtype.val ⊆
      lowCompVerts J C_J := by
    intro w0 hw0
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hw0
    obtain ⟨hv2, hvc⟩ := (mem_lowCompVerts _ C_L v).mp hv
    obtain ⟨hw2, hwc⟩ := (mem_lowCompVerts _ C_L w).mp hw
    obtain ⟨walk⟩ := SimpleGraph.ConnectedComponent.exact (hvc.trans hwc.symm)
    suffices h : ∀ {a b : {u // (tripleQuotientGraph J x m y t s).degree u = 2}}
        (p : (lowSubgraph (tripleQuotientGraph J x m y t s)).Walk a b),
        a.1 ∈ lowCompVerts (tripleQuotientGraph J x m y t s) C_L →
        a.1.1 ∈ lowCompVerts J C_J → b.1.1 ∈ lowCompVerts J C_J from h walk hv hvCJ
    intro a b p
    induction p with
    | nil => exact fun _ ha => ha
    | @cons a' b' _ hadj _ ih =>
      intro haL haJ
      have hbL := mem_lowCompVerts_of_adj haL hadj b'.2
      have ha_ne_z : a'.1 ≠ ⟨t, ht_not_del⟩ := fun h => by have := a'.2; rw [h] at this; omega
      have hb_ne_z : b'.1 ≠ ⟨t, ht_not_del⟩ := fun h => by have := b'.2; rw [h] at this; omega
      have hat : a'.1.1 ≠ t := fun h => ha_ne_z (Subtype.ext h)
      have hbt : b'.1.1 ≠ t := fun h => hb_ne_z (Subtype.ext h)
      have hadjJ : J.Adj a'.1.1 b'.1.1 := by
        have h' : (tripleQuotientGraph J x m y t s).Adj a'.1 b'.1 := hadj
        have h'' := h'.2
        rw [if_neg hat, if_neg hbt] at h''; exact h''
      have hbJ2 : J.degree b'.1.1 = 2 := by
        have := b'.2; rw [hLv_deg b'.1 hb_ne_z, if_neg (hnoI b'.1 hbL), Nat.sub_zero] at this; exact this
      exact ih hbL (mem_lowCompVerts_of_adj haJ hadjJ hbJ2)
  have hge3_J : 3 ≤ (lowCompVerts J C_J).card := by
    calc 3 ≤ (lowCompVerts (tripleQuotientGraph J x m y t s) C_L).card := hge3_L
      _ = ((lowCompVerts (tripleQuotientGraph J x m y t s) C_L).image Subtype.val).card :=
          (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ (lowCompVerts J C_J).card := Finset.card_le_card hsub
  have hCJ_ne_W : C_J ≠ C_W := fun heq => by
    rw [heq, hCW] at hvCJ
    exact v.2 (by simp only [Finset.mem_insert, Finset.mem_singleton] at hvCJ ⊢; tauto)
  have hCJ_eq : C_J = C_other := by
    by_contra hne; have := hother_le2 C_J hCJ_ne_W hne; omega
  rwa [← hCJ_eq]

/-- Helper: walks in `lowSubgraph J` inside a safe low component lift to `lowSubgraph L`. -/
lemma abstract_tripleQuotientGraph_lift_low_walk
    {α : Type*} [Fintype α] [DecidableEq α]
    (J : SimpleGraph α) [DecidableRel J.Adj]
    {x m y t s : α}
    {C_other : (lowSubgraph J).ConnectedComponent}
    (ht_not_del : t ∉ ({x, m, y, s} : Finset α))
    (hLv_deg : ∀ v : {v : α // v ∉ ({x, m, y, s} : Finset α)}, v ≠ ⟨t, ht_not_del⟩ →
      (tripleQuotientGraph J x m y t s).degree v =
        J.degree v.1 - if v.1 ∈ (J.neighborFinset t \ {x}) ∩ (J.neighborFinset s \ {y}) then 1 else 0)
    (hother_safe : ∀ w ∈ lowCompVerts J C_other,
      w ∉ ({x, m, y, s} : Finset α) ∧ w ≠ t ∧
      w ∉ (J.neighborFinset t \ {x}) ∩ (J.neighborFinset s \ {y}))
    (C_L : (lowSubgraph (tripleQuotientGraph J x m y t s)).ConnectedComponent)
    {a b : {w // J.degree w = 2}} (p : (lowSubgraph J).Walk a b)
    (haM : a.1 ∈ lowCompVerts J C_other)
    (haL : ⟨a.1, (hother_safe a.1 haM).1⟩ ∈ lowCompVerts (tripleQuotientGraph J x m y t s) C_L)
    (hbM : b.1 ∈ lowCompVerts J C_other) :
    ⟨b.1, (hother_safe b.1 hbM).1⟩ ∈ lowCompVerts (tripleQuotientGraph J x m y t s) C_L := by
  induction p with
  | nil => exact haL
  | @cons a' b' _ hadj _ ih =>
    have hb'M := mem_lowCompVerts_of_adj haM hadj b'.2
    have ha'P := hother_safe a'.1 haM
    have hb'P := hother_safe b'.1 hb'M
    have hadjL : (tripleQuotientGraph J x m y t s).Adj ⟨a'.1, ha'P.1⟩ ⟨b'.1, hb'P.1⟩ := by
      refine ⟨fun h => J.ne_of_adj hadj (Subtype.mk.inj h), ?_⟩
      rw [if_neg ha'P.2.1, if_neg hb'P.2.1]; exact hadj
    have hb'L2 : (tripleQuotientGraph J x m y t s).degree ⟨b'.1, hb'P.1⟩ = 2 := by
      rw [hLv_deg _ (fun h => hb'P.2.1 (congrArg Subtype.val h)), if_neg hb'P.2.2, Nat.sub_zero]
      exact b'.2
    exact ih hb'M (mem_lowCompVerts_of_adj haL hadjL hb'L2) hbM

/-- If `2 ≤ hyChargedCount G`, there exist two distinct charged low components of `G`. -/
lemma exists_two_charged_of_two_le_hyChargedCount
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : 2 ≤ hyChargedCount G) :
    ∃ C₁ C₂ : (lowSubgraph G).ConnectedComponent,
      C₁ ≠ C₂ ∧ IsChargedLowComp G C₁ ∧ IsChargedLowComp G C₂ := by
  classical
  rw [hyChargedCount_eq_card_filter] at h
  obtain ⟨C₁, hC₁m, C₂, hC₂m, hne⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le (by decide : 1 < 2) h)
  exact ⟨C₁, C₂, hne, (Finset.mem_filter.mp hC₁m).2, (Finset.mem_filter.mp hC₂m).2⟩

/-- Step 2(d-i): Abstract version over any graph `L` on `{v : α // v ∉ {x, m, y, s}}`
satisfying the degree and low-component transport properties of `tripleQuotientGraph J x m y t s`. -/
lemma abstract_tripleQuotientGraph_find_u
    {α : Type*} [Fintype α] [DecidableEq α]
    (J : SimpleGraph α) [DecidableRel J.Adj]
    {x m y t s : α}
    (L : SimpleGraph {v : α // v ∉ ({x, m, y, s} : Finset α)}) [DecidableRel L.Adj]
    (hJmin : ∀ v, 2 ≤ J.degree v)
    (hJmax : ∀ v, J.degree v ≤ 3)
    (hNm : J.neighborFinset m = {x, y})
    (hNy : J.neighborFinset y = {m, s})
    (ht_not_W : t ∉ ({x, m, y} : Finset α))
    (hts : t ≠ s)
    (hnot_ts : ¬ J.Adj t s)
    (hall_hi : ∀ u, u ∉ ({x, m, y} : Finset α) → J.Adj t u → J.Adj s u → 3 ≤ J.degree u)
    (hI_le1 : ((J.neighborFinset t \ {x}) ∩ (J.neighborFinset s \ {y})).card ≤ 1)
    (hno_lift : ¬ ((∀ v, 2 ≤ L.degree v) ∧ (∃ v, 3 ≤ L.degree v) ∧ hyChargedCount L ≤ 1))
    (ht_not_del : t ∉ ({x, m, y, s} : Finset α))
    (hLz_deg : L.degree ⟨t, ht_not_del⟩ = 4 - ((J.neighborFinset t \ {x}) ∩ (J.neighborFinset s \ {y})).card)
    (hLv_deg : ∀ v : {v : α // v ∉ ({x, m, y, s} : Finset α)}, v ≠ ⟨t, ht_not_del⟩ →
      L.degree v = J.degree v.1 - if v.1 ∈ (J.neighborFinset t \ {x}) ∩ (J.neighborFinset s \ {y}) then 1 else 0)
    (htwo_not_both_avoid : ∀ C₁ C₂ : (lowSubgraph L).ConnectedComponent,
      IsChargedLowComp L C₁ → IsChargedLowComp L C₂ →
      (∀ v ∈ lowCompVerts L C₁, v.1 ∉ (J.neighborFinset t \ {x}) ∩ (J.neighborFinset s \ {y})) →
      (∀ v ∈ lowCompVerts L C₂, v.1 ∉ (J.neighborFinset t \ {x}) ∩ (J.neighborFinset s \ {y})) →
      C₁ = C₂) :
    ∃ (u : α) (hu_not_del : u ∉ ({x, m, y, s} : Finset α))
      (huL_deg2 : L.degree ⟨u, hu_not_del⟩ = 2),
      ((J.neighborFinset t \ {x}) ∩ (J.neighborFinset s \ {y})) = {u} ∧
      u ∉ ({x, m, y, t, s} : Finset α) ∧
      J.degree u = 3 ∧
      J.Adj t u ∧
      J.Adj s u ∧
      IsChargedLowComp L ((lowSubgraph L).connectedComponentMk ⟨⟨u, hu_not_del⟩, huL_deg2⟩) ∧
      ∃ C', IsChargedLowComp L C' ∧
        C' ≠ (lowSubgraph L).connectedComponentMk ⟨⟨u, hu_not_del⟩, huL_deg2⟩ := by
  have htm : t ≠ m := fun h => ht_not_W (by simp [h])
  have hNt_disj : ∀ w ∈ J.neighborFinset t \ {x}, w ∉ ({x, m, y, t, s} : Finset α) := by
    intro w hw
    rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_singleton] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨hw.2, ?_, ?_, (J.ne_of_adj hw.1).symm, ?_⟩
    · intro hm
      have hmt : t ∈ J.neighborFinset m := (SimpleGraph.mem_neighborFinset _ _ _).mpr (J.symm.symm _ _ (hm ▸ hw.1))
      rw [hNm, Finset.mem_insert, Finset.mem_singleton] at hmt
      rcases hmt with h | h <;> exact ht_not_W (by simp [h])
    · intro hy
      have hyt : t ∈ J.neighborFinset y := (SimpleGraph.mem_neighborFinset _ _ _).mpr (J.symm.symm _ _ (hy ▸ hw.1))
      rw [hNy, Finset.mem_insert, Finset.mem_singleton] at hyt
      rcases hyt with h | h
      · exact htm h
      · exact hts h
    · intro hs; exact hnot_ts (hs ▸ hw.1)
  have hLmin : ∀ v, 2 ≤ L.degree v := by
    intro v
    by_cases hvz : v = ⟨t, ht_not_del⟩
    · rw [hvz, hLz_deg]; omega
    · rw [hLv_deg v hvz]
      by_cases hvI : v.1 ∈ (J.neighborFinset t \ {x}) ∩ (J.neighborFinset s \ {y})
      · rw [if_pos hvI]
        have hvt : J.Adj t v.1 := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hvI).1).1
        have hvs : J.Adj s v.1 := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hvI).2).1
        have hvW : v.1 ∉ ({x, m, y} : Finset α) := fun hm =>
          hNt_disj v.1 (Finset.mem_inter.mp hvI).1 (by simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; tauto)
        have hhi := hall_hi v.1 hvW hvt hvs; omega
      · rw [if_neg hvI, Nat.sub_zero]; exact hJmin v.1
  have hLz_ge3 : 3 ≤ L.degree ⟨t, ht_not_del⟩ := by rw [hLz_deg]; omega
  have hLch_ge2 : 2 ≤ hyChargedCount L := by
    by_contra hlt; exact hno_lift ⟨hLmin, ⟨⟨t, ht_not_del⟩, hLz_ge3⟩, by omega⟩
  obtain ⟨C₁, C₂, hC12_ne, hC₁, hC₂⟩ := exists_two_charged_of_two_le_hyChargedCount L hLch_ge2
  have hI_card1 : ((J.neighborFinset t \ {x}) ∩ (J.neighborFinset s \ {y})).card = 1 := by
    by_contra hne1
    have hIemp : (J.neighborFinset t \ {x}) ∩ (J.neighborFinset s \ {y}) = ∅ :=
      Finset.card_eq_zero.mp (by omega)
    exact hC12_ne (htwo_not_both_avoid C₁ C₂ hC₁ hC₂
      (fun v _ => by rw [hIemp]; exact Finset.notMem_empty _)
      (fun v _ => by rw [hIemp]; exact Finset.notMem_empty _))
  obtain ⟨u, hI_eq⟩ := Finset.card_eq_one.mp hI_card1
  have huI : u ∈ (J.neighborFinset t \ {x}) ∩ (J.neighborFinset s \ {y}) :=
    hI_eq ▸ Finset.mem_singleton_self u
  have hu_t : J.Adj t u := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp huI).1).1
  have hu_s : J.Adj s u := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp huI).2).1
  have hu_disj := hNt_disj u (Finset.mem_inter.mp huI).1
  have huW : u ∉ ({x, m, y} : Finset α) := fun hm =>
    hu_disj (by simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; tauto)
  have hu_not_del : u ∉ ({x, m, y, s} : Finset α) := fun hm =>
    hu_disj (by simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; tauto)
  have hu_deg3 : J.degree u = 3 := le_antisymm (hJmax u) (hall_hi u huW hu_t hu_s)
  have huL_ne_z : (⟨u, hu_not_del⟩ : {v : α // v ∉ ({x, m, y, s} : Finset α)}) ≠ ⟨t, ht_not_del⟩ :=
    fun heq => hu_disj (by have : u = t := Subtype.mk.inj heq; simp [this])
  have huL_deg2 : L.degree ⟨u, hu_not_del⟩ = 2 := by
    rw [hLv_deg ⟨u, hu_not_del⟩ huL_ne_z, if_pos huI, hu_deg3]
  have huL_mem : (⟨u, hu_not_del⟩ : {v : α // v ∉ ({x, m, y, s} : Finset α)}) ∈
      lowCompVerts L ((lowSubgraph L).connectedComponentMk ⟨⟨u, hu_not_del⟩, huL_deg2⟩) :=
    (mem_lowCompVerts _ _ _).mpr ⟨huL_deg2, rfl⟩
  have hCuL_ch : IsChargedLowComp L ((lowSubgraph L).connectedComponentMk ⟨⟨u, hu_not_del⟩, huL_deg2⟩) := by
    by_cases h1 : C₁ = (lowSubgraph L).connectedComponentMk ⟨⟨u, hu_not_del⟩, huL_deg2⟩
    · exact h1 ▸ hC₁
    · by_cases h2 : C₂ = (lowSubgraph L).connectedComponentMk ⟨⟨u, hu_not_del⟩, huL_deg2⟩
      · exact h2 ▸ hC₂
      · exfalso
        apply hC12_ne
        apply htwo_not_both_avoid C₁ C₂ hC₁ hC₂
        · intro v hv hvI
          rw [hI_eq, Finset.mem_singleton] at hvI
          have hv_eq : v = ⟨u, hu_not_del⟩ := Subtype.ext hvI
          rw [hv_eq] at hv
          exact h1 (lowCompVerts_eq_of_mem hv huL_mem)
        · intro v hv hvI
          rw [hI_eq, Finset.mem_singleton] at hvI
          have hv_eq : v = ⟨u, hu_not_del⟩ := Subtype.ext hvI
          rw [hv_eq] at hv
          exact h2 (lowCompVerts_eq_of_mem hv huL_mem)
  have hother_ch_L : ∃ C', IsChargedLowComp L C' ∧
      C' ≠ (lowSubgraph L).connectedComponentMk ⟨⟨u, hu_not_del⟩, huL_deg2⟩ := by
    by_cases h1 : C₁ = (lowSubgraph L).connectedComponentMk ⟨⟨u, hu_not_del⟩, huL_deg2⟩
    · exact ⟨C₂, hC₂, fun h => hC12_ne (h1.trans h.symm)⟩
    · exact ⟨C₁, hC₁, h1⟩
  exact ⟨u, hu_not_del, huL_deg2, hI_eq, hu_disj, hu_deg3, hu_t, hu_s, hCuL_ch, hother_ch_L⟩

/-- Helper: When `|(N(t) \ {x}) ∩ (N(s) \ {y})| ≤ 1`, `tripleQuotientGraph J x m y t s` has at
most one low component of order `≥ 4`. -/
lemma abstract_tripleQuotientGraph_unique_ge_four
    {α : Type*} [Fintype α] [DecidableEq α]
    (J : SimpleGraph α) [DecidableRel J.Adj]
    {x m y t s : α}
    {C_W C_other : (lowSubgraph J).ConnectedComponent}
    (hJmax : ∀ v, J.degree v ≤ 3)
    (hCW : lowCompVerts J C_W = {x, m, y})
    (hother_le2 : ∀ C, C ≠ C_W → C ≠ C_other → (lowCompVerts J C).card ≤ 2)
    (hNx : J.neighborFinset x = {t, m})
    (hNm : J.neighborFinset m = {x, y})
    (hNy : J.neighborFinset y = {m, s})
    (ht_deg3 : J.degree t = 3)
    (ht_not_W : t ∉ ({x, m, y} : Finset α))
    (hts : t ≠ s)
    (hall_hi : ∀ u, u ∉ ({x, m, y} : Finset α) → J.Adj t u → J.Adj s u → 3 ≤ J.degree u)
    (hI_le1 : ((J.neighborFinset t \ {x}) ∩ (J.neighborFinset s \ {y})).card ≤ 1)
    (ht_not_del : t ∉ ({x, m, y, s} : Finset α))
    (hLz_ge3_0 : 3 ≤ (tripleQuotientGraph J x m y t s).degree ⟨t, ht_not_del⟩)
    (hLv_deg : ∀ v : {v : α // v ∉ ({x, m, y, s} : Finset α)}, v ≠ ⟨t, ht_not_del⟩ →
      (tripleQuotientGraph J x m y t s).degree v =
        J.degree v.1 - if v.1 ∈ (J.neighborFinset t \ {x}) ∩ (J.neighborFinset s \ {y}) then 1 else 0)
    (hother_safe0 : ∀ w ∈ lowCompVerts J C_other,
      w ∉ ({x, m, y, s} : Finset α) ∧ w ≠ t ∧
      w ∉ (J.neighborFinset t \ {x}) ∩ (J.neighborFinset s \ {y}))
    (htwo_not_both_avoid_ge3 : ∀ C₁ C₂ : (lowSubgraph (tripleQuotientGraph J x m y t s)).ConnectedComponent,
      3 ≤ (lowCompVerts (tripleQuotientGraph J x m y t s) C₁).card →
      3 ≤ (lowCompVerts (tripleQuotientGraph J x m y t s) C₂).card →
      (∀ v ∈ lowCompVerts (tripleQuotientGraph J x m y t s) C₁,
        v.1 ∉ (J.neighborFinset t \ {x}) ∩ (J.neighborFinset s \ {y})) →
      (∀ v ∈ lowCompVerts (tripleQuotientGraph J x m y t s) C₂,
        v.1 ∉ (J.neighborFinset t \ {x}) ∩ (J.neighborFinset s \ {y})) →
      C₁ = C₂) :
    ∀ C₁ C₂ : (lowSubgraph (tripleQuotientGraph J x m y t s)).ConnectedComponent,
      4 ≤ (lowCompVerts (tripleQuotientGraph J x m y t s) C₁).card →
      4 ≤ (lowCompVerts (tripleQuotientGraph J x m y t s) C₂).card →
      C₁ = C₂ := by
  by_cases hI0 : ((J.neighborFinset t \ {x}) ∩ (J.neighborFinset s \ {y})).card = 0
  · intro C₁ C₂ h1 h2
    have hIemp : (J.neighborFinset t \ {x}) ∩ (J.neighborFinset s \ {y}) = ∅ :=
      Finset.card_eq_zero.mp hI0
    exact htwo_not_both_avoid_ge3 C₁ C₂ (by omega) (by omega)
      (fun _ _ => by rw [hIemp]; exact Finset.notMem_empty _)
      (fun _ _ => by rw [hIemp]; exact Finset.notMem_empty _)
  · have hI1 : ((J.neighborFinset t \ {x}) ∩ (J.neighborFinset s \ {y})).card = 1 := by omega
    obtain ⟨u0, hI0_eq⟩ := Finset.card_eq_one.mp hI1
    have hu0I : u0 ∈ (J.neighborFinset t \ {x}) ∩ (J.neighborFinset s \ {y}) :=
      hI0_eq ▸ Finset.mem_singleton_self u0
    have hu0t : J.Adj t u0 :=
      (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hu0I).1).1
    have hu0s : J.Adj s u0 :=
      (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hu0I).2).1
    have hu0_disj : u0 ∉ ({x, m, y, t, s} : Finset α) := by
      have hx0 : u0 ≠ x := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hu0I).1).2
      have hy0 : u0 ≠ y := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hu0I).2).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨hx0, ?_, hy0, (J.ne_of_adj hu0t).symm, (J.ne_of_adj hu0s).symm⟩
      intro hm0
      have hmt : t ∈ J.neighborFinset m :=
        (SimpleGraph.mem_neighborFinset _ _ _).mpr (J.symm.symm _ _ (hm0 ▸ hu0t))
      rw [hNm, Finset.mem_insert, Finset.mem_singleton] at hmt
      rcases hmt with h | h <;> exact ht_not_W (by simp [h])
    have hu0W : u0 ∉ ({x, m, y} : Finset α) := fun hm =>
      hu0_disj (by simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; tauto)
    have hu0_not_del : u0 ∉ ({x, m, y, s} : Finset α) := fun hm =>
      hu0_disj (by simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; tauto)
    have hu0_deg3 : J.degree u0 = 3 := le_antisymm (hJmax u0) (hall_hi u0 hu0W hu0t hu0s)
    let z0 : {v : α // v ∉ ({x, m, y, s} : Finset α)} := ⟨t, ht_not_del⟩
    have hLz0_ge3 : 3 ≤ (tripleQuotientGraph J x m y t s).degree z0 := hLz_ge3_0
    let u0L : {v : α // v ∉ ({x, m, y, s} : Finset α)} := ⟨u0, hu0_not_del⟩
    have hu0L_ne_z : u0L ≠ z0 := fun he => hu0_disj (by have : u0 = t := Subtype.mk.inj he; simp [this])
    have hu0L_deg2 : (tripleQuotientGraph J x m y t s).degree u0L = 2 := by
      rw [hLv_deg u0L hu0L_ne_z, if_pos hu0I, hu0_deg3]
    let Cu0L := (lowSubgraph (tripleQuotientGraph J x m y t s)).connectedComponentMk ⟨u0L, hu0L_deg2⟩
    have hu0L_mem : u0L ∈ lowCompVerts (tripleQuotientGraph J x m y t s) Cu0L :=
      (mem_lowCompVerts _ _ _).mpr ⟨hu0L_deg2, rfl⟩
    have hCu0_forces_eq : ∀ C' : (lowSubgraph (tripleQuotientGraph J x m y t s)).ConnectedComponent,
        4 ≤ (lowCompVerts (tripleQuotientGraph J x m y t s) Cu0L).card →
        3 ≤ (lowCompVerts (tripleQuotientGraph J x m y t s) C').card →
        C' = Cu0L := by
      intro C' hCu4 hC'3
      by_contra hne
      have hC'_noI : ∀ v ∈ lowCompVerts (tripleQuotientGraph J x m y t s) C',
          v.1 ∉ (J.neighborFinset t \ {x}) ∩ (J.neighborFinset s \ {y}) := by
        intro v hv hvI
        rw [hI0_eq, Finset.mem_singleton] at hvI
        exact hne (lowCompVerts_eq_of_mem ((Subtype.ext hvI : v = u0L) ▸ hv) hu0L_mem)
      obtain ⟨h0, h0t, h0s, hu0h0, _⟩ := exists_third_neighbor_deg_three hu0_deg3 hts
        (J.symm.symm _ _ hu0t) (J.symm.symm _ _ hu0s)
      have hh0_not_W : h0 ∉ ({x, m, y} : Finset α) := by
        intro hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with he | he | he
        · have : u0 ∈ J.neighborFinset x := (SimpleGraph.mem_neighborFinset _ _ _).mpr (J.symm.symm _ _ (he ▸ hu0h0))
          rw [hNx] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with hu1 | hu1 <;> exact hu0_disj (by simp [hu1])
        · have : u0 ∈ J.neighborFinset m := (SimpleGraph.mem_neighborFinset _ _ _).mpr (J.symm.symm _ _ (he ▸ hu0h0))
          rw [hNm] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with hu1 | hu1 <;> exact hu0_disj (by simp [hu1])
        · have : u0 ∈ J.neighborFinset y := (SimpleGraph.mem_neighborFinset _ _ _).mpr (J.symm.symm _ _ (he ▸ hu0h0))
          rw [hNy] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with hu1 | hu1 <;> exact hu0_disj (by simp [hu1])
      have hh0_not_del : h0 ∉ ({x, m, y, s} : Finset α) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hh0_not_W ⊢
        exact ⟨hh0_not_W.1, hh0_not_W.2.1, hh0_not_W.2.2, h0s⟩
      let h0L : {v : α // v ∉ ({x, m, y, s} : Finset α)} := ⟨h0, hh0_not_del⟩
      have hh0L_ne_z : h0L ≠ z0 := fun he => h0t (Subtype.mk.inj he)
      have hh0L_ne_u0L : h0L ≠ u0L := fun he => J.ne_of_adj hu0h0 (Subtype.mk.inj he).symm
      have hu0L_adj_z : (tripleQuotientGraph J x m y t s).Adj u0L z0 := by
        refine ⟨hu0L_ne_z, ?_⟩
        rw [if_neg (fun h => hu0L_ne_z (Subtype.ext h)), if_pos rfl]
        exact Or.inl (J.symm.symm _ _ hu0t)
      have hu0L_adj_h0L : (tripleQuotientGraph J x m y t s).Adj u0L h0L := by
        refine ⟨hh0L_ne_u0L.symm, ?_⟩
        rw [if_neg (fun h => hu0L_ne_z (Subtype.ext h)), if_neg h0t]
        exact hu0h0
      have hu0L_nb : (tripleQuotientGraph J x m y t s).neighborFinset u0L = {z0, h0L} :=
        neighborFinset_eq_pair hu0L_deg2 hh0L_ne_z.symm hu0L_adj_z hu0L_adj_h0L
      have hh0_not_I : h0 ∉ (J.neighborFinset t \ {x}) ∩ (J.neighborFinset s \ {y}) := fun hm => by
        rw [hI0_eq, Finset.mem_singleton] at hm; exact J.loopless.irrefl u0 (hm ▸ hu0h0)
      have hh0_deg2 : J.degree h0 = 2 := by
        by_contra hne2
        have hh0L_ne2 : (tripleQuotientGraph J x m y t s).degree h0L ≠ 2 := by
          rw [hLv_deg h0L hh0L_ne_z, if_neg hh0_not_I, Nat.sub_zero]; exact hne2
        have hCu1 : lowCompVerts (tripleQuotientGraph J x m y t s) Cu0L = {u0L} := by
          apply lowComp_singleton_eq hu0L_mem
          intro w hw
          have hwN : w ∈ (tripleQuotientGraph J x m y t s).neighborFinset u0L :=
            (SimpleGraph.mem_neighborFinset _ _ _).mpr hw
          rw [hu0L_nb, Finset.mem_insert, Finset.mem_singleton] at hwN
          rcases hwN with rfl | rfl
          · omega
          · exact hh0L_ne2
        rw [hCu1, Finset.card_singleton] at hCu4; omega
      have hh0L_deg2 : (tripleQuotientGraph J x m y t s).degree h0L = 2 := by
        rw [hLv_deg h0L hh0L_ne_z, if_neg hh0_not_I, Nat.sub_zero]; exact hh0_deg2
      let C_h0 := (lowSubgraph J).connectedComponentMk ⟨h0, hh0_deg2⟩
      have hh0_mem_Ch0 : h0 ∈ lowCompVerts J C_h0 := (mem_lowCompVerts _ _ _).mpr ⟨hh0_deg2, rfl⟩
      have hCh0_ne_W : C_h0 ≠ C_W := fun heq => hh0_not_W (hCW ▸ heq ▸ hh0_mem_Ch0)
      have hCu0_sub : (lowCompVerts (tripleQuotientGraph J x m y t s) Cu0L).image Subtype.val ⊆
          insert u0 (lowCompVerts J C_h0) := by
        have hclosed : lowCompVerts (tripleQuotientGraph J x m y t s) Cu0L ⊆
            Finset.univ.filter (fun v => v = u0L ∨ v.1 ∈ lowCompVerts J C_h0) := by
          apply lowCompVerts_subset_of_closed hu0L_mem (by simp)
          intro v hv w hvw hw2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          by_cases hwu : w = u0L
          · exact Or.inl hwu
          · right
            rcases hv with rfl | hvCh
            · have hwN : w ∈ (tripleQuotientGraph J x m y t s).neighborFinset u0L :=
                (SimpleGraph.mem_neighborFinset _ _ _).mpr hvw
              rw [hu0L_nb, Finset.mem_insert, Finset.mem_singleton] at hwN
              rcases hwN with rfl | rfl
              · omega
              · exact hh0_mem_Ch0
            · have hvz : v ≠ z0 := fun he => by
                have h1 := lowCompVerts_degree_eq_two hvCh
                have h2 : v.1 = t := congrArg Subtype.val he
                rw [h2] at h1; omega
              have hwz : w ≠ z0 := fun he => by rw [he] at hw2; omega
              have hvt : v.1 ≠ t := fun he => hvz (Subtype.ext he)
              have hwt : w.1 ≠ t := fun he => hwz (Subtype.ext he)
              have hadjJ : J.Adj v.1 w.1 := by
                have h' := hvw.2; rw [if_neg hvt, if_neg hwt] at h'; exact h'
              have hwI : w.1 ∉ (J.neighborFinset t \ {x}) ∩ (J.neighborFinset s \ {y}) := fun hm => by
                rw [hI0_eq, Finset.mem_singleton] at hm; exact hwu (Subtype.ext hm)
              have hwJ2 : J.degree w.1 = 2 := by
                rw [hLv_deg w hwz, if_neg hwI, Nat.sub_zero] at hw2; exact hw2
              exact mem_lowCompVerts_of_adj hvCh hadjJ hwJ2
        intro a ha
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
        have hfv := Finset.mem_filter.mp (hclosed hv)
        simp only [Finset.mem_insert]
        rcases hfv.2 with rfl | hCh
        · exact Or.inl rfl
        · exact Or.inr hCh
      have hCh0_eq_other : C_h0 = C_other := by
        by_contra hne_o
        have hle2 := hother_le2 C_h0 hCh0_ne_W hne_o
        have hle := Finset.card_le_card hCu0_sub
        rw [Finset.card_image_of_injective _ Subtype.val_injective] at hle
        have hins := Finset.card_insert_le u0 (lowCompVerts J C_h0)
        omega
      obtain ⟨v', hv'⟩ := lowCompVerts_nonempty _ C'
      have hv'O := abstract_tripleQuotientGraph_avoid_I_other J hCW hother_le2 ht_not_del hLz_ge3_0 hLv_deg C' hC'3 hC'_noI v' hv'
      have hh0L_in_Cu0L := mem_lowCompVerts_of_adj hu0L_mem hu0L_adj_h0L hh0L_deg2
      have hh0O : h0 ∈ lowCompVerts J C_other := hCh0_eq_other ▸ hh0_mem_Ch0
      obtain ⟨_, hc1⟩ := (mem_lowCompVerts _ C_other h0).mp hh0O
      obtain ⟨_, hc2⟩ := (mem_lowCompVerts _ C_other v'.1).mp hv'O
      obtain ⟨walkJ⟩ := SimpleGraph.ConnectedComponent.exact (hc1.trans hc2.symm)
      exact hne (lowCompVerts_eq_of_mem hv'
        (abstract_tripleQuotientGraph_lift_low_walk J ht_not_del hLv_deg hother_safe0 Cu0L walkJ hh0O hh0L_in_Cu0L hv'O))
    intro C₁ C₂ h1 h2
    by_cases hC1 : C₁ = Cu0L
    · exact hC1.trans (hCu0_forces_eq C₂ (hC1 ▸ h1) (by omega)).symm
    · by_cases hC2 : C₂ = Cu0L
      · exact (hCu0_forces_eq C₁ (hC2 ▸ h2) (by omega)).trans hC2.symm
      · exact htwo_not_both_avoid_ge3 C₁ C₂ (by omega) (by omega)
          (fun v hv hvI => by
            rw [hI0_eq, Finset.mem_singleton] at hvI
            exact hC1 (lowCompVerts_eq_of_mem ((Subtype.ext hvI : v = u0L) ▸ hv) hu0L_mem))
          (fun v hv hvI => by
            rw [hI0_eq, Finset.mem_singleton] at hvI
            exact hC2 (lowCompVerts_eq_of_mem ((Subtype.ext hvI : v = u0L) ▸ hv) hu0L_mem))

/-- Abstract Step 2(d) quotient analysis over any finite graph `J`. -/
lemma abstract_tripleQuotientGraph_unique_tail
    {α : Type*} [Fintype α] [DecidableEq α]
    (J : SimpleGraph α) [DecidableRel J.Adj]
    {x m y t s : α}
    {C_W C_other : (lowSubgraph J).ConnectedComponent}
    (hJmin : ∀ v, 2 ≤ J.degree v)
    (hJmax : ∀ v, J.degree v ≤ 3)
    (hCW : lowCompVerts J C_W = {x, m, y})
    (hother_ne : C_other ≠ C_W)
    (hother_le2 : ∀ C, C ≠ C_W → C ≠ C_other → (lowCompVerts J C).card ≤ 2)
    (hNx : J.neighborFinset x = {t, m})
    (hNm : J.neighborFinset m = {x, y})
    (hNy : J.neighborFinset y = {m, s})
    (ht_deg3 : J.degree t = 3)
    (hs_deg3 : J.degree s = 3)
    (ht_not_W : t ∉ ({x, m, y} : Finset α))
    (hs_not_W : s ∉ ({x, m, y} : Finset α))
    (hts : t ≠ s)
    (hnot_ts : ¬ J.Adj t s)
    (hall_hi : ∀ u, u ∉ ({x, m, y} : Finset α) → J.Adj t u → J.Adj s u → 3 ≤ J.degree u)
    (hI_le1 : ((J.neighborFinset t \ {x}) ∩ (J.neighborFinset s \ {y})).card ≤ 1)
    (hno_lift : ¬ ((∀ v, 2 ≤ (tripleQuotientGraph J x m y t s).degree v) ∧
      (∃ v, 3 ≤ (tripleQuotientGraph J x m y t s).degree v) ∧
      (∀ C₁ C₂ : (lowSubgraph (tripleQuotientGraph J x m y t s)).ConnectedComponent,
        4 ≤ (lowCompVerts (tripleQuotientGraph J x m y t s) C₁).card →
        4 ≤ (lowCompVerts (tripleQuotientGraph J x m y t s) C₂).card →
        C₁ = C₂) ∧
      hyChargedCount (tripleQuotientGraph J x m y t s) ≤ 1)) :
    ∃ u h j g : α,
      u ∉ ({x, m, y} : Finset α) ∧
      3 ≤ J.degree u ∧
      J.Adj t u ∧
      J.Adj s u ∧
      (∀ w, w ∉ ({x, m, y} : Finset α) → J.Adj t w → J.Adj s w → w = u) ∧
      J.neighborFinset u = {t, s, h} ∧
      h ≠ j ∧
      J.Adj h j ∧
      J.degree h = 2 ∧
      J.degree j = 2 ∧
      J.neighborFinset h = {u, j} ∧
      (∃ C_h, lowCompVerts J C_h = {h, j} ∧ C_h ≠ C_W ∧ C_h ≠ C_other) ∧
      g ≠ h ∧ J.Adj j g ∧ J.neighborFinset j = {h, g} ∧ 3 ≤ J.degree g := by
  have ht_not_del : t ∉ ({x, m, y, s} : Finset α) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht_not_W ⊢
    exact ⟨ht_not_W.1, ht_not_W.2.1, ht_not_W.2.2, hts⟩
  obtain ⟨hLz_deg, hLv_deg⟩ := abstract_tripleQuotientGraph_degrees J hNx hNm hNy ht_deg3 hs_deg3
    ht_not_W hs_not_W hts hnot_ts ht_not_del
  have hLz_ge3_0 : 3 ≤ (tripleQuotientGraph J x m y t s).degree ⟨t, ht_not_del⟩ := by rw [hLz_deg]; omega
  have hother_safe0 : ∀ w ∈ lowCompVerts J C_other,
      w ∉ ({x, m, y, s} : Finset α) ∧ w ≠ t ∧
      w ∉ (J.neighborFinset t \ {x}) ∩ (J.neighborFinset s \ {y}) := by
    intro w hw
    have hw2 := lowCompVerts_degree_eq_two hw
    have hwW : w ∉ ({x, m, y} : Finset α) := fun hm =>
      hother_ne (lowCompVerts_eq_of_mem hw (hCW.symm ▸ hm))
    have hws : w ≠ s := fun h => by rw [h] at hw2; omega
    have hwt : w ≠ t := fun h => by rw [h] at hw2; omega
    have hwI : w ∉ (J.neighborFinset t \ {x}) ∩ (J.neighborFinset s \ {y}) := fun hm => by
      have ht := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hm).1).1
      have hs := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hm).2).1
      have := hall_hi w hwW ht hs; omega
    refine ⟨?_, hwt, hwI⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwW ⊢
    exact ⟨hwW.1, hwW.2.1, hwW.2.2, hws⟩
  have htwo_not_both_avoid_ge3 : ∀ C₁ C₂ : (lowSubgraph (tripleQuotientGraph J x m y t s)).ConnectedComponent,
      3 ≤ (lowCompVerts (tripleQuotientGraph J x m y t s) C₁).card →
      3 ≤ (lowCompVerts (tripleQuotientGraph J x m y t s) C₂).card →
      (∀ v ∈ lowCompVerts (tripleQuotientGraph J x m y t s) C₁,
        v.1 ∉ (J.neighborFinset t \ {x}) ∩ (J.neighborFinset s \ {y})) →
      (∀ v ∈ lowCompVerts (tripleQuotientGraph J x m y t s) C₂,
        v.1 ∉ (J.neighborFinset t \ {x}) ∩ (J.neighborFinset s \ {y})) →
      C₁ = C₂ := by
    intro C₁ C₂ hC₁ hC₂ h1 h2
    obtain ⟨v₁, hv₁⟩ := lowCompVerts_nonempty _ C₁
    obtain ⟨v₂, hv₂⟩ := lowCompVerts_nonempty _ C₂
    have hm1 := abstract_tripleQuotientGraph_avoid_I_other J hCW hother_le2 ht_not_del hLz_ge3_0 hLv_deg C₁ hC₁ h1 v₁ hv₁
    have hm2 := abstract_tripleQuotientGraph_avoid_I_other J hCW hother_le2 ht_not_del hLz_ge3_0 hLv_deg C₂ hC₂ h2 v₂ hv₂
    obtain ⟨_, h1c⟩ := (mem_lowCompVerts _ C_other v₁.1).mp hm1
    obtain ⟨_, h2c⟩ := (mem_lowCompVerts _ C_other v₂.1).mp hm2
    obtain ⟨walkJ⟩ := SimpleGraph.ConnectedComponent.exact (h1c.trans h2c.symm)
    exact lowCompVerts_eq_of_mem
      (abstract_tripleQuotientGraph_lift_low_walk J ht_not_del hLv_deg hother_safe0 C₁ walkJ hm1 hv₁ hm2) hv₂
  have hunique4_L := abstract_tripleQuotientGraph_unique_ge_four J hJmax hCW hother_le2
    hNx hNm hNy ht_deg3 ht_not_W hts hall_hi hI_le1 ht_not_del hLz_ge3_0 hLv_deg hother_safe0
    htwo_not_both_avoid_ge3
  have htwo_not_both_avoid : ∀ C₁ C₂ : (lowSubgraph (tripleQuotientGraph J x m y t s)).ConnectedComponent,
      IsChargedLowComp (tripleQuotientGraph J x m y t s) C₁ →
      IsChargedLowComp (tripleQuotientGraph J x m y t s) C₂ →
      (∀ v ∈ lowCompVerts (tripleQuotientGraph J x m y t s) C₁,
        v.1 ∉ (J.neighborFinset t \ {x}) ∩ (J.neighborFinset s \ {y})) →
      (∀ v ∈ lowCompVerts (tripleQuotientGraph J x m y t s) C₂,
        v.1 ∉ (J.neighborFinset t \ {x}) ∩ (J.neighborFinset s \ {y})) →
      C₁ = C₂ :=
    fun C₁ C₂ hC₁ hC₂ =>
      htwo_not_both_avoid_ge3 C₁ C₂ (card_ge_three_of_isChargedLowComp hC₁)
        (card_ge_three_of_isChargedLowComp hC₂)
  obtain ⟨u, hu_not_del, huL_deg2, hI_eq, hu_disj, hu_deg3, hu_t, hu_s, hCuL_ch, hother_ch_L⟩ :=
    abstract_tripleQuotientGraph_find_u J (tripleQuotientGraph J x m y t s)
      hJmin hJmax hNm hNy ht_not_W hts hnot_ts hall_hi hI_le1
      (fun h => hno_lift ⟨h.1, h.2.1, hunique4_L, h.2.2⟩)
      ht_not_del hLz_deg hLv_deg htwo_not_both_avoid
  let z : {v : α // v ∉ ({x, m, y, s} : Finset α)} := ⟨t, ht_not_del⟩
  let uL : {v : α // v ∉ ({x, m, y, s} : Finset α)} := ⟨u, hu_not_del⟩
  let CuL := (lowSubgraph (tripleQuotientGraph J x m y t s)).connectedComponentMk ⟨uL, huL_deg2⟩
  change IsChargedLowComp (tripleQuotientGraph J x m y t s) CuL at hCuL_ch
  have hLz_ge3 : 3 ≤ (tripleQuotientGraph J x m y t s).degree z := by rw [hLz_deg, hI_eq]; simp
  have huL_mem : uL ∈ lowCompVerts (tripleQuotientGraph J x m y t s) CuL :=
    (mem_lowCompVerts _ _ _).mpr ⟨huL_deg2, rfl⟩
  have huW : u ∉ ({x, m, y} : Finset α) := fun hm =>
    hu_disj (by simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; tauto)
  have hu_uniq : ∀ w, w ∉ ({x, m, y} : Finset α) → J.Adj t w → J.Adj s w → w = u := by
    intro w hwW hwt hws
    have hwI : w ∈ (J.neighborFinset t \ {x}) ∩ (J.neighborFinset s \ {y}) := Finset.mem_inter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hwt,
        Finset.notMem_singleton.mpr (fun h => hwW (by simp [h]))⟩,
       Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hws,
        Finset.notMem_singleton.mpr (fun h => hwW (by simp [h]))⟩⟩
    rw [hI_eq, Finset.mem_singleton] at hwI; exact hwI
  obtain ⟨h, hht, hhs, huh, hNu⟩ := exists_third_neighbor_deg_three hu_deg3 hts
    (J.symm.symm _ _ hu_t) (J.symm.symm _ _ hu_s)
  have hh_not_W : h ∉ ({x, m, y} : Finset α) := by
    intro hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with he | he | he
    · have : u ∈ J.neighborFinset x := (SimpleGraph.mem_neighborFinset _ _ _).mpr (J.symm.symm _ _ (he ▸ huh))
      rw [hNx] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with hu1 | hu1 <;> exact hu_disj (by simp [hu1])
    · have : u ∈ J.neighborFinset m := (SimpleGraph.mem_neighborFinset _ _ _).mpr (J.symm.symm _ _ (he ▸ huh))
      rw [hNm] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with hu1 | hu1 <;> exact hu_disj (by simp [hu1])
    · have : u ∈ J.neighborFinset y := (SimpleGraph.mem_neighborFinset _ _ _).mpr (J.symm.symm _ _ (he ▸ huh))
      rw [hNy] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with hu1 | hu1 <;> exact hu_disj (by simp [hu1])
  have hh_not_del : h ∉ ({x, m, y, s} : Finset α) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hh_not_W ⊢
    exact ⟨hh_not_W.1, hh_not_W.2.1, hh_not_W.2.2, hhs⟩
  let hL : {v : α // v ∉ ({x, m, y, s} : Finset α)} := ⟨h, hh_not_del⟩
  have huL_ne_z : uL ≠ z := fun heq => hu_disj (by have : u = t := Subtype.mk.inj heq; simp [this])
  have hhL_ne_z : hL ≠ z := fun heq => hht (Subtype.mk.inj heq)
  have hhL_ne_uL : hL ≠ uL := fun heq => J.ne_of_adj huh (Subtype.mk.inj heq).symm
  have huL_adj_z : (tripleQuotientGraph J x m y t s).Adj uL z := by
    refine ⟨huL_ne_z, ?_⟩
    rw [if_neg (fun h => huL_ne_z (Subtype.ext h)), if_pos rfl]
    exact Or.inl (J.symm.symm _ _ hu_t)
  have huL_adj_hL : (tripleQuotientGraph J x m y t s).Adj uL hL := by
    refine ⟨hhL_ne_uL.symm, ?_⟩
    rw [if_neg (fun h => huL_ne_z (Subtype.ext h)), if_neg hht]
    exact huh
  have huL_nb : (tripleQuotientGraph J x m y t s).neighborFinset uL = {z, hL} :=
    neighborFinset_eq_pair huL_deg2 hhL_ne_z.symm huL_adj_z huL_adj_hL
  have hh_not_I : h ∉ (J.neighborFinset t \ {x}) ∩ (J.neighborFinset s \ {y}) := fun hm => by
    rw [hI_eq, Finset.mem_singleton] at hm; exact J.loopless.irrefl u (hm ▸ huh)
  have hh_deg2 : J.degree h = 2 := by
    by_contra hne2
    have hhL_ne2 : (tripleQuotientGraph J x m y t s).degree hL ≠ 2 := by
      rw [hLv_deg hL hhL_ne_z, if_neg hh_not_I, Nat.sub_zero]; exact hne2
    have hCu1 : lowCompVerts (tripleQuotientGraph J x m y t s) CuL = {uL} := by
      apply lowComp_singleton_eq huL_mem
      intro w hw
      have hwN : w ∈ (tripleQuotientGraph J x m y t s).neighborFinset uL :=
        (SimpleGraph.mem_neighborFinset _ _ _).mpr hw
      rw [huL_nb, Finset.mem_insert, Finset.mem_singleton] at hwN
      rcases hwN with rfl | rfl
      · omega
      · exact hhL_ne2
    have hge3 := card_ge_three_of_isChargedLowComp hCuL_ch
    rw [hCu1, Finset.card_singleton] at hge3; omega
  have hhL_deg2 : (tripleQuotientGraph J x m y t s).degree hL = 2 := by
    rw [hLv_deg hL hhL_ne_z, if_neg hh_not_I, Nat.sub_zero]; exact hh_deg2
  let C_h := (lowSubgraph J).connectedComponentMk ⟨h, hh_deg2⟩
  have hh_mem_Ch : h ∈ lowCompVerts J C_h := (mem_lowCompVerts _ _ _).mpr ⟨hh_deg2, rfl⟩
  have hCh_ne_W : C_h ≠ C_W := fun heq => hh_not_W (hCW ▸ heq ▸ hh_mem_Ch)
  have hother_safe : ∀ w ∈ lowCompVerts J C_other,
      w ∉ ({x, m, y, s} : Finset α) ∧ w ≠ t ∧
      w ∉ (J.neighborFinset t \ {x}) ∩ (J.neighborFinset s \ {y}) := by
    intro w hw
    have hw2 := lowCompVerts_degree_eq_two hw
    have hwW : w ∉ ({x, m, y} : Finset α) := fun hm =>
      hother_ne (lowCompVerts_eq_of_mem hw (hCW.symm ▸ hm))
    have hws : w ≠ s := fun h => by rw [h] at hw2; omega
    have hwt : w ≠ t := fun h => by rw [h] at hw2; omega
    have hwI : w ∉ (J.neighborFinset t \ {x}) ∩ (J.neighborFinset s \ {y}) := fun hm => by
      rw [hI_eq, Finset.mem_singleton] at hm; rw [hm] at hw2; omega
    refine ⟨?_, hwt, hwI⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwW ⊢
    exact ⟨hwW.1, hwW.2.1, hwW.2.2, hws⟩
  have hCh_ne_other : C_h ≠ C_other := by
    intro heq
    obtain ⟨C', hC'_ch, hC'_ne⟩ := hother_ch_L
    have hC'_noI : ∀ v ∈ lowCompVerts (tripleQuotientGraph J x m y t s) C',
        v.1 ∉ (J.neighborFinset t \ {x}) ∩ (J.neighborFinset s \ {y}) := by
      intro v hv hvI
      rw [hI_eq, Finset.mem_singleton] at hvI
      have hv_eq : v = uL := Subtype.ext hvI
      rw [hv_eq] at hv
      exact hC'_ne (lowCompVerts_eq_of_mem hv huL_mem)
    obtain ⟨v', hv'⟩ := lowCompVerts_nonempty _ C'
    have hv'O := abstract_tripleQuotientGraph_avoid_I_other J hCW hother_le2 ht_not_del hLz_ge3 hLv_deg C' (card_ge_three_of_isChargedLowComp hC'_ch) hC'_noI v' hv'
    have hhL_in_CuL := mem_lowCompVerts_of_adj huL_mem huL_adj_hL hhL_deg2
    have hhO : h ∈ lowCompVerts J C_other := heq ▸ hh_mem_Ch
    obtain ⟨_, hc1⟩ := (mem_lowCompVerts _ C_other h).mp hhO
    obtain ⟨_, hc2⟩ := (mem_lowCompVerts _ C_other v'.1).mp hv'O
    obtain ⟨walkJ⟩ := SimpleGraph.ConnectedComponent.exact (hc1.trans hc2.symm)
    exact hC'_ne (lowCompVerts_eq_of_mem hv'
      (abstract_tripleQuotientGraph_lift_low_walk J ht_not_del hLv_deg hother_safe CuL walkJ hhO hhL_in_CuL hv'O))
  have hCh_le2 : (lowCompVerts J C_h).card ≤ 2 := hother_le2 C_h hCh_ne_W hCh_ne_other
  have hCuL_sub : (lowCompVerts (tripleQuotientGraph J x m y t s) CuL).image Subtype.val ⊆
      insert u (lowCompVerts J C_h) := by
    have hclosed : lowCompVerts (tripleQuotientGraph J x m y t s) CuL ⊆
        Finset.univ.filter (fun v => v = uL ∨ v.1 ∈ lowCompVerts J C_h) := by
      apply lowCompVerts_subset_of_closed huL_mem (by simp)
      intro v hv w hvw hw2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      by_cases hwu : w = uL
      · exact Or.inl hwu
      · right
        rcases hv with rfl | hvCh
        · have hwN : w ∈ (tripleQuotientGraph J x m y t s).neighborFinset uL :=
            (SimpleGraph.mem_neighborFinset _ _ _).mpr hvw
          rw [huL_nb, Finset.mem_insert, Finset.mem_singleton] at hwN
          rcases hwN with rfl | rfl
          · omega
          · exact hh_mem_Ch
        · have hvz : v ≠ z := fun he => by
            have h1 := lowCompVerts_degree_eq_two hvCh
            have h2 : v.1 = t := congrArg Subtype.val he
            rw [h2] at h1; omega
          have hwz : w ≠ z := fun he => by rw [he] at hw2; omega
          have hvt : v.1 ≠ t := fun he => hvz (Subtype.ext he)
          have hwt : w.1 ≠ t := fun he => hwz (Subtype.ext he)
          have hadjJ : J.Adj v.1 w.1 := by
            have h' := hvw.2; rw [if_neg hvt, if_neg hwt] at h'; exact h'
          have hwI : w.1 ∉ (J.neighborFinset t \ {x}) ∩ (J.neighborFinset s \ {y}) := fun hm => by
            rw [hI_eq, Finset.mem_singleton] at hm; exact hwu (Subtype.ext hm)
          have hwJ2 : J.degree w.1 = 2 := by
            rw [hLv_deg w hwz, if_neg hwI, Nat.sub_zero] at hw2; exact hw2
          exact mem_lowCompVerts_of_adj hvCh hadjJ hwJ2
    intro a ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
    have hfv := Finset.mem_filter.mp (hclosed hv)
    simp only [Finset.mem_insert]
    rcases hfv.2 with rfl | hCh
    · exact Or.inl rfl
    · exact Or.inr hCh
  have hCh_card2 : (lowCompVerts J C_h).card = 2 := by
    have hge3 := card_ge_three_of_isChargedLowComp hCuL_ch
    have hle := Finset.card_le_card hCuL_sub
    rw [Finset.card_image_of_injective _ Subtype.val_injective] at hle
    have hins := Finset.card_insert_le u (lowCompVerts J C_h)
    omega
  obtain ⟨j, hhj_ne, hCh_eq⟩ : ∃ j, h ≠ j ∧ lowCompVerts J C_h = {h, j} := by
    obtain ⟨a₁, a₂, h12, hpair⟩ := Finset.card_eq_two.mp hCh_card2
    have hh_in : h ∈ ({a₁, a₂} : Finset α) := hpair ▸ hh_mem_Ch
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh_in
    rcases hh_in with he | he
    · exact ⟨a₂, he ▸ h12, he ▸ hpair⟩
    · exact ⟨a₁, he ▸ h12.symm, by rw [← he] at hpair; rw [hpair, Finset.pair_comm]⟩
  have hj_mem_Ch : j ∈ lowCompVerts J C_h := by rw [hCh_eq]; simp
  have hj_deg2 : J.degree j = 2 := lowCompVerts_degree_eq_two hj_mem_Ch
  obtain ⟨j', _, hhj', hNh⟩ := exists_other_neighbor_deg_two hh_deg2 (J.symm.symm _ _ huh)
  have hj'_eq_j : j' = j := by
    have hlow : J.degree j' = 2 := by
      by_contra hne2
      have hsing := lowComp_singleton_eq hh_mem_Ch (fun w hw => by
        have hwN : w ∈ J.neighborFinset h := (SimpleGraph.mem_neighborFinset _ _ _).mpr hw
        rw [hNh, Finset.mem_insert, Finset.mem_singleton] at hwN
        rcases hwN with he | he
        · rw [he]; omega
        · rw [he]; exact hne2)
      rw [hCh_eq] at hsing
      have hj_in : j ∈ ({h} : Finset α) := hsing ▸ by simp
      exact hhj_ne (Finset.mem_singleton.mp hj_in).symm
    have hm : j' ∈ lowCompVerts J C_h := mem_lowCompVerts_of_adj hh_mem_Ch hhj' hlow
    rw [hCh_eq, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with he | he
    · exact (J.loopless.irrefl h (he ▸ hhj')).elim
    · exact he
  rw [hj'_eq_j] at hhj' hNh
  obtain ⟨g, hgh, hjg, hNj⟩ := exists_other_neighbor_deg_two hj_deg2 (J.symm.symm _ _ hhj')
  have hg_hi : 3 ≤ J.degree g := by
    by_contra hlt
    have hg2 : J.degree g = 2 := by have := hJmin g; omega
    have hgm : g ∈ lowCompVerts J C_h := mem_lowCompVerts_of_adj hj_mem_Ch hjg hg2
    rw [hCh_eq, Finset.mem_insert, Finset.mem_singleton] at hgm
    rcases hgm with he | he
    · exact hgh he
    · exact J.loopless.irrefl j (he ▸ hjg)
  exact ⟨u, h, j, g, huW, by omega, hu_t, hu_s, hu_uniq, hNu, hhj_ne, hhj', hh_deg2, hj_deg2,
    hNh, ⟨C_h, hCh_eq, hCh_ne_W, hCh_ne_other⟩, hgh, hjg, hNj, hg_hi⟩

/-- Step 2(d): Main dichotomy for any charged triple `W = x - m - y` satisfying `W.RootSep`:
`t ≠ s`, every common `J`-neighbor of `t, s` outside `W` is high, and either `t, s` have two
distinct common high `J`-neighbors outside `W`, or they have a unique common high `J`-neighbor
`u` whose third `J`-neighbor `h` lies in a 2-vertex low component `{h, j}` of `J` disjoint
from `W` and `W.otherCharged`. -/
lemma step2_common_high_dichotomy {ol : OneLeafCtx ctx} (W : ChargedTriple ol)
    (hsep : W.RootSep) :
    W.t ≠ W.s ∧
    (∀ u, u ∉ ({W.x, W.m, W.y} : Finset {v : V // v ∉ crossingLeaves H ol.c}) →
      (leafDeletedCrossingGraph H ol.c).Adj W.t u →
      (leafDeletedCrossingGraph H ol.c).Adj W.s u →
      3 ≤ (leafDeletedCrossingGraph H ol.c).degree u) ∧
    ((∃ u₁ u₂ : {v : V // v ∉ crossingLeaves H ol.c},
        u₁ ≠ u₂ ∧
        u₁ ∉ ({W.x, W.m, W.y} : Finset {v : V // v ∉ crossingLeaves H ol.c}) ∧
        u₂ ∉ ({W.x, W.m, W.y} : Finset {v : V // v ∉ crossingLeaves H ol.c}) ∧
        3 ≤ (leafDeletedCrossingGraph H ol.c).degree u₁ ∧
        3 ≤ (leafDeletedCrossingGraph H ol.c).degree u₂ ∧
        (leafDeletedCrossingGraph H ol.c).Adj W.t u₁ ∧
        (leafDeletedCrossingGraph H ol.c).Adj W.s u₁ ∧
        (leafDeletedCrossingGraph H ol.c).Adj W.t u₂ ∧
        (leafDeletedCrossingGraph H ol.c).Adj W.s u₂) ∨
     (∃ u h j g : {v : V // v ∉ crossingLeaves H ol.c},
        u ∉ ({W.x, W.m, W.y} : Finset {v : V // v ∉ crossingLeaves H ol.c}) ∧
        3 ≤ (leafDeletedCrossingGraph H ol.c).degree u ∧
        (leafDeletedCrossingGraph H ol.c).Adj W.t u ∧
        (leafDeletedCrossingGraph H ol.c).Adj W.s u ∧
        (∀ w, w ∉ ({W.x, W.m, W.y} : Finset {v : V // v ∉ crossingLeaves H ol.c}) →
          (leafDeletedCrossingGraph H ol.c).Adj W.t w →
          (leafDeletedCrossingGraph H ol.c).Adj W.s w → w = u) ∧
        (leafDeletedCrossingGraph H ol.c).neighborFinset u = {W.t, W.s, h} ∧
        h ≠ j ∧
        (leafDeletedCrossingGraph H ol.c).Adj h j ∧
        (leafDeletedCrossingGraph H ol.c).degree h = 2 ∧
        (leafDeletedCrossingGraph H ol.c).degree j = 2 ∧
        (leafDeletedCrossingGraph H ol.c).neighborFinset h = {u, j} ∧
        (∃ C_h, lowCompVerts (leafDeletedCrossingGraph H ol.c) C_h = {h, j} ∧
          C_h ≠ W.C ∧ C_h ≠ W.otherCharged) ∧
        g ≠ h ∧ (leafDeletedCrossingGraph H ol.c).Adj j g ∧
        (leafDeletedCrossingGraph H ol.c).neighborFinset j = {h, g} ∧
        3 ≤ (leafDeletedCrossingGraph H ol.c).degree g)) := by
  classical
  have hnot_both : ¬ (ol.a ∈ W.vertsV ∧ ol.b ∈ W.vertsV) := fun ⟨ha, hb⟩ => (hsep.1 ha).1 hb
  have hts : W.t ≠ W.s := step2_ext_neighbors_ne W hnot_both
  have hall_hi : ∀ u, u ∉ ({W.x, W.m, W.y} : Finset {v : V // v ∉ crossingLeaves H ol.c}) →
      (leafDeletedCrossingGraph H ol.c).Adj W.t u →
      (leafDeletedCrossingGraph H ol.c).Adj W.s u →
      3 ≤ (leafDeletedCrossingGraph H ol.c).degree u :=
    fun u huW htu hsu => step2_common_neighbor_high W hsep hts huW htu hsu
  refine ⟨hts, hall_hi, ?_⟩
  have hnot_ts : ¬ (leafDeletedCrossingGraph H ol.c).Adj W.t W.s := by
    intro h; obtain ⟨_, hctm, hcsm, _⟩ := W.colors; exact h.2 (hctm.trans hcsm.symm)
  have ht_deg3 : (leafDeletedCrossingGraph H ol.c).degree W.t = 3 := (ol.J_high_props W.ht_hi).1
  have hs_deg3 : (leafDeletedCrossingGraph H ol.c).degree W.s = 3 := (ol.J_high_props W.hs_hi).1
  have htx_in : W.x ∈ (leafDeletedCrossingGraph H ol.c).neighborFinset W.t :=
    (SimpleGraph.mem_neighborFinset _ _ _).mpr ((leafDeletedCrossingGraph H ol.c).symm.symm _ _ W.hxt)
  let Nt := (leafDeletedCrossingGraph H ol.c).neighborFinset W.t \ {W.x}
  let Ns := (leafDeletedCrossingGraph H ol.c).neighborFinset W.s \ {W.y}
  let I := Nt ∩ Ns
  have hNt_card : Nt.card = 2 := by
    rw [Finset.card_sdiff, Finset.singleton_inter_of_mem htx_in, Finset.card_singleton,
      SimpleGraph.card_neighborFinset_eq_degree, ht_deg3]
  have hI_le : I.card ≤ 2 := (Finset.card_le_card Finset.inter_subset_left).trans (le_of_eq hNt_card)
  by_cases hI2 : I.card = 2
  · left
    obtain ⟨u₁, u₂, hu12, hIeq⟩ := Finset.card_eq_two.mp hI2
    have h1 : u₁ ∈ I := hIeq ▸ by simp
    have h2 : u₂ ∈ I := hIeq ▸ by simp
    have h1t : (leafDeletedCrossingGraph H ol.c).Adj W.t u₁ :=
      (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).1).1
    have h1s : (leafDeletedCrossingGraph H ol.c).Adj W.s u₁ :=
      (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).1
    have h2t : (leafDeletedCrossingGraph H ol.c).Adj W.t u₂ :=
      (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).1).1
    have h2s : (leafDeletedCrossingGraph H ol.c).Adj W.s u₂ :=
      (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).1
    have hnot_in_W : ∀ w ∈ I, w ∉ ({W.x, W.m, W.y} : Finset _) := by
      intro w hw hm
      have hwx : w ≠ W.x := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hw).1).2
      have hwy : w ≠ W.y := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hw).2).2
      have htw : (leafDeletedCrossingGraph H ol.c).Adj W.t w :=
        (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hw).1).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · exact hwx rfl
      · have : W.t ∈ (leafDeletedCrossingGraph H ol.c).neighborFinset W.m :=
          (SimpleGraph.mem_neighborFinset _ _ _).mpr ((leafDeletedCrossingGraph H ol.c).symm.symm _ _ htw)
        rw [W.hNm, Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h | h <;> exact W.ht_not_in_W (by simp [h])
      · exact hwy rfl
    have h1W := hnot_in_W u₁ h1
    have h2W := hnot_in_W u₂ h2
    exact ⟨u₁, u₂, hu12, h1W, h2W, hall_hi u₁ h1W h1t h1s, hall_hi u₂ h2W h2t h2s,
      h1t, h1s, h2t, h2s⟩
  · right
    exact abstract_tripleQuotientGraph_unique_tail (leafDeletedCrossingGraph H ol.c)
      ol.J_min_deg ol.J_deg_le_three W.hverts W.otherCharged_ne W.other_lowComp_card_le_two
      W.hNx W.hNm W.hNy ht_deg3 hs_deg3 W.ht_not_in_W W.hs_not_in_W hts hnot_ts hall_hi
      (show I.card ≤ 1 by omega) (step2_quotient_no_lift W hts)

end OneLeafCtx
