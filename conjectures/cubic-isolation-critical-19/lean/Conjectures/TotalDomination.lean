import Conjectures.Spec
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Finset.Card
import Mathlib.Order.Lattice.Nat
import Mathlib.SetTheory.Cardinal.Finite

set_option autoImplicit false

open SimpleGraph

/-!
# Total Domination Foundations, Charged Low Path Components, and Reduction Lemmas

This module provides:
1. Core definitions and properties of total dominating sets (`IsTotalDominatingSet`,
   `HasNoIsolated`, `totalDominationNumber`), isomorphism invariance, monotonicity,
   componentwise additivity, and exact upper bounds for cycles.
2. Low/high vertices (`IsLow`, `IsHigh`, `lowSubgraph`), path structure of low
   components in connected graphs with `δ ≥ 2, Δ ≥ 3`, and Henning–Yeo charged
   path counts (`IsChargedLowComp`, `hyChargedCount`).
3. Key reduction lemmas:
   - Lam–Wei Lemma 4 (universal 4-path reduction),
   - Henning–Yeo Lemma 1 (4-subdivision upper bound),
   - Henning–Yeo gadgets `X` (triangle `K₃`, Observation 1) and `Z` (diamond `K₄ - e`,
     Observation 3), both as explicit graph constructors and abstract subgraph normalizers.
-/

/-! ## 1. Core Total Domination Definitions & Properties -/

/-- `D` is a total dominating set (TDS) of `G` if every vertex `v` has a neighbor in `D`. -/
def IsTotalDominatingSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ v : V, ∃ u ∈ D, G.Adj u v

instance instDecidableIsTotalDominatingSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) :
    Decidable (IsTotalDominatingSet G D) := by
  unfold IsTotalDominatingSet
  infer_instance

/-- `G` has no isolated vertices if every vertex has at least one neighbor. -/
def HasNoIsolated {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ v : V, ∃ u : V, G.Adj v u

lemma hasNoIsolated_of_one_le_degree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 1 ≤ G.degree v) : HasNoIsolated G := by
  intro v
  have hpos : 0 < (G.neighborFinset v).card := by
    have := hdeg v
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
  exact ⟨u, (SimpleGraph.mem_neighborFinset G v u).mp hu⟩

lemma hasNoIsolated_of_two_le_degree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 2 ≤ G.degree v) : HasNoIsolated G :=
  hasNoIsolated_of_one_le_degree fun v => by have := hdeg v; omega

lemma hasNoIsolated_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : HasNoIsolated G ↔ HasNoIsolated H := by
  constructor
  · intro h w
    obtain ⟨u, hu⟩ := h (e.symm w)
    refine ⟨e u, ?_⟩
    have := (e.map_rel_iff).2 hu
    simpa using this
  · intro h v
    obtain ⟨u, hu⟩ := h (e v)
    refine ⟨e.symm u, ?_⟩
    have := (e.symm.map_rel_iff).2 hu
    simpa using this

lemma hasNoIsolated_mono {V : Type*} {G H : SimpleGraph V}
    (hle : G ≤ H) (hG : HasNoIsolated G) : HasNoIsolated H := by
  intro v
  obtain ⟨u, hu⟩ := hG v
  exact ⟨u, hle hu⟩

lemma hasNoIsolated_of_connected {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    HasNoIsolated G := by
  intro v
  have hlt : 1 < Fintype.card V := by omega
  obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card hlt v
  obtain ⟨p⟩ := hconn v w
  cases p with
  | nil => exact (hw rfl).elim
  | cons hadj _ => exact ⟨_, hadj⟩

/-- The total domination number `γ_t(G)`: minimum cardinality of a total dominating set. -/
noncomputable def totalDominationNumber {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : ℕ :=
  sInf {n : ℕ | ∃ D : Finset V, D.card = n ∧ IsTotalDominatingSet G D}

lemma isTotalDominatingSet_univ {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hiso : HasNoIsolated G) :
    IsTotalDominatingSet G Finset.univ := by
  intro v
  obtain ⟨u, hu⟩ := hiso v
  exact ⟨u, Finset.mem_univ u, hu.symm⟩

lemma totalDominationNumber_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hiso : HasNoIsolated G) :
    {n : ℕ | ∃ D : Finset V, D.card = n ∧ IsTotalDominatingSet G D}.Nonempty :=
  ⟨Fintype.card V, Finset.univ, Finset.card_univ, isTotalDominatingSet_univ hiso⟩

lemma totalDominationNumber_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {D : Finset V} (hD : IsTotalDominatingSet G D) :
    totalDominationNumber G ≤ D.card :=
  Nat.sInf_le ⟨D, rfl, hD⟩

lemma exists_totalDominationNumber_card_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hiso : HasNoIsolated G) :
    ∃ D : Finset V, D.card = totalDominationNumber G ∧ IsTotalDominatingSet G D :=
  Nat.sInf_mem (totalDominationNumber_nonempty hiso)

lemma le_totalDominationNumber {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (hiso : HasNoIsolated G)
    (h : ∀ D : Finset V, IsTotalDominatingSet G D → k ≤ D.card) :
    k ≤ totalDominationNumber G := by
  obtain ⟨D, hcard, hD⟩ := exists_totalDominationNumber_card_eq hiso
  rw [← hcard]
  exact h D hD

lemma isTotalDominatingSet_mono {V : Type*} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} (hle : G ≤ H) {D : Finset V}
    (hD : IsTotalDominatingSet G D) : IsTotalDominatingSet H D := by
  intro v
  obtain ⟨u, hu, hadj⟩ := hD v
  exact ⟨u, hu, hle hadj⟩

lemma isTotalDominatingSet_superset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {D D' : Finset V} (hsub : D ⊆ D')
    (hD : IsTotalDominatingSet G D) : IsTotalDominatingSet G D' := by
  intro v
  obtain ⟨u, hu, hadj⟩ := hD v
  exact ⟨u, hsub hu, hadj⟩

lemma isTotalDominatingSet_iso {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (D : Finset V) :
    IsTotalDominatingSet G D ↔ IsTotalDominatingSet H (D.map e.toEquiv.toEmbedding) := by
  constructor
  · intro hD w
    obtain ⟨u, hu, hadj⟩ := hD (e.symm w)
    refine ⟨e u, Finset.mem_map.mpr ⟨u, hu, rfl⟩, ?_⟩
    have := (e.map_rel_iff).2 hadj
    simpa using this
  · intro hD v
    obtain ⟨w, hw, hadj⟩ := hD (e v)
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hw
    exact ⟨u, hu, (e.map_rel_iff).1 hadj⟩

lemma totalDominationNumber_iso {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    totalDominationNumber G = totalDominationNumber H := by
  unfold totalDominationNumber
  congr 1
  ext n
  constructor
  · rintro ⟨D, rfl, hD⟩
    exact ⟨D.map e.toEquiv.toEmbedding, Finset.card_map _, (isTotalDominatingSet_iso e D).1 hD⟩
  · rintro ⟨D', rfl, hD'⟩
    exact ⟨D'.map e.symm.toEquiv.toEmbedding, Finset.card_map _,
      (isTotalDominatingSet_iso e.symm D').1 hD'⟩

lemma totalDominationNumber_anti {V : Type*} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} (hle : G ≤ H) (hiso : HasNoIsolated G) :
    totalDominationNumber H ≤ totalDominationNumber G := by
  obtain ⟨D, hcard, hD⟩ := exists_totalDominationNumber_card_eq hiso
  rw [← hcard]
  exact totalDominationNumber_le (isTotalDominatingSet_mono hle hD)

/-! ## 2. Connected Components and Componentwise Total Domination -/

/-- The finite set of all connected components of a finite graph `G`. -/
noncomputable def componentFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) : Finset G.ConnectedComponent := by
  classical
  exact Finset.univ.image G.connectedComponentMk

lemma mem_componentFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) (c : G.ConnectedComponent) :
    c ∈ componentFinset G := by
  classical
  unfold componentFinset
  obtain ⟨v, hv⟩ := c.nonempty_supp
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hv
  exact Finset.mem_image.mpr ⟨v, Finset.mem_univ v, hv⟩

/-- The `Finset` of vertices belonging to connected component `c`. -/
noncomputable def compVerts {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (c : G.ConnectedComponent) : Finset V := by
  classical
  exact Finset.univ.filter fun v => G.connectedComponentMk v = c

lemma mem_compVerts {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (c : G.ConnectedComponent) (v : V) :
    v ∈ compVerts G c ↔ G.connectedComponentMk v = c := by
  classical
  simp [compVerts]

lemma mem_compVerts_iff_mem_supp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (c : G.ConnectedComponent) (v : V) :
    v ∈ compVerts G c ↔ v ∈ c.supp := by
  rw [mem_compVerts, SimpleGraph.ConnectedComponent.mem_supp_iff]

lemma card_compVerts_eq_card_supp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (c : G.ConnectedComponent) [Fintype c.supp] :
    (compVerts G c).card = Fintype.card c.supp := by
  classical
  rw [Fintype.card_of_subtype (compVerts G c) (mem_compVerts_iff_mem_supp G c)]

lemma sum_card_compVerts {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    ∑ c ∈ componentFinset G, (compVerts G c).card = Fintype.card V := by
  classical
  have hbi : (componentFinset G).biUnion (compVerts G) = Finset.univ := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
    exact ⟨G.connectedComponentMk v, mem_componentFinset G _, (mem_compVerts G _ v).mpr rfl⟩
  have hdisj : Set.PairwiseDisjoint (↑(componentFinset G) : Set G.ConnectedComponent)
      (compVerts G) := by
    intro c₁ _ c₂ _ hne
    exact Finset.disjoint_left.mpr fun v hv₁ hv₂ => by
      rw [mem_compVerts] at hv₁ hv₂
      exact hne (hv₁.symm.trans hv₂)
  rw [← Finset.card_biUnion hdisj, hbi, Finset.card_univ]

lemma hasNoIsolated_induce_component {V : Type*} {G : SimpleGraph V}
    (hiso : HasNoIsolated G) (c : G.ConnectedComponent) :
    HasNoIsolated (G.induce c.supp) := by
  intro ⟨v, hv⟩
  obtain ⟨u, hadj⟩ := hiso v
  have hu : u ∈ c.supp := by
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hv ⊢
    rw [← hv]
    exact (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).symm
  exact ⟨⟨u, hu⟩, hadj⟩

/-- Combining total dominating sets from each connected component yields a total
dominating set of `G` whose cardinality is the sum of their cardinalities. -/
lemma isTotalDominatingSet_of_components {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [∀ c : G.ConnectedComponent, Fintype c.supp]
    (D : (c : G.ConnectedComponent) → Finset c.supp)
    (hD : ∀ c : G.ConnectedComponent, IsTotalDominatingSet (G.induce c.supp) (D c)) :
    let Dtot : Finset V :=
      (componentFinset G).biUnion fun c => (D c).map ⟨Subtype.val, Subtype.val_injective⟩
    IsTotalDominatingSet G Dtot ∧
      Dtot.card = ∑ c ∈ componentFinset G, (D c).card := by
  intro Dtot
  constructor
  · intro v
    let c := G.connectedComponentMk v
    have hv : v ∈ c.supp := (SimpleGraph.ConnectedComponent.mem_supp_iff c v).mpr rfl
    obtain ⟨u, hu, hadj⟩ := hD c ⟨v, hv⟩
    refine ⟨u.1, ?_, hadj⟩
    rw [Finset.mem_biUnion]
    exact ⟨c, mem_componentFinset G c, Finset.mem_map.mpr ⟨u, hu, rfl⟩⟩
  · have hdisj : Set.PairwiseDisjoint (↑(componentFinset G) : Set G.ConnectedComponent)
        (fun c => (D c).map ⟨Subtype.val, Subtype.val_injective⟩) := by
      intro c₁ _ c₂ _ hne
      exact Finset.disjoint_left.mpr fun v hv₁ hv₂ => by
        obtain ⟨u₁, _, rfl⟩ := Finset.mem_map.mp hv₁
        obtain ⟨u₂, _, heq⟩ := Finset.mem_map.mp hv₂
        have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff c₁ u₁.1).mp u₁.2
        have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff c₂ u₂.1).mp u₂.2
        dsimp at heq
        rw [heq] at h2
        exact hne (h1.symm.trans h2)
    rw [Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun c _ => ?_
    exact Finset.card_map _

lemma totalDominationNumber_le_sum_components {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hiso : HasNoIsolated G)
    [∀ c : G.ConnectedComponent, Fintype c.supp] :
    totalDominationNumber G ≤
      ∑ c ∈ componentFinset G, totalDominationNumber (G.induce c.supp) := by
  have hex : ∀ c : G.ConnectedComponent,
      ∃ Dc : Finset c.supp, Dc.card = totalDominationNumber (G.induce c.supp) ∧
        IsTotalDominatingSet (G.induce c.supp) Dc :=
    fun c => exists_totalDominationNumber_card_eq (hasNoIsolated_induce_component hiso c)
  choose D hcard hD using hex
  obtain ⟨hDtot, hcardtot⟩ := isTotalDominatingSet_of_components D hD
  calc totalDominationNumber G
      ≤ ((componentFinset G).biUnion fun c =>
          (D c).map ⟨Subtype.val, Subtype.val_injective⟩).card :=
        totalDominationNumber_le hDtot
    _ = ∑ c ∈ componentFinset G, (D c).card := hcardtot
    _ = ∑ c ∈ componentFinset G, totalDominationNumber (G.induce c.supp) :=
        Finset.sum_congr rfl fun c _ => hcard c

lemma totalDominationNumber_eq_sum_components {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hiso : HasNoIsolated G)
    [∀ c : G.ConnectedComponent, Fintype c.supp] :
    totalDominationNumber G =
      ∑ c ∈ componentFinset G, totalDominationNumber (G.induce c.supp) := by
  apply le_antisymm (totalDominationNumber_le_sum_components hiso)
  apply le_totalDominationNumber hiso
  intro D hD
  classical
  let Dc : (c : G.ConnectedComponent) → Finset c.supp := fun c =>
    Finset.univ.filter fun u : c.supp => u.1 ∈ D
  have hDc : ∀ c : G.ConnectedComponent, IsTotalDominatingSet (G.induce c.supp) (Dc c) := by
    intro c ⟨v, hv⟩
    obtain ⟨u, huD, hadj⟩ := hD v
    have hu : u ∈ c.supp := by
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hv ⊢
      rw [← hv]
      exact (SimpleGraph.ConnectedComponent.eq.mpr hadj.symm.reachable).symm
    exact ⟨⟨u, hu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huD⟩, hadj⟩
  have hle : ∀ c : G.ConnectedComponent,
      totalDominationNumber (G.induce c.supp) ≤ (Dc c).card :=
    fun c => totalDominationNumber_le (hDc c)
  have hmap : ∀ c : G.ConnectedComponent,
      ((Dc c).map ⟨Subtype.val, Subtype.val_injective⟩) = D ∩ compVerts G c := by
    intro c
    ext v
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, Finset.mem_inter, mem_compVerts_iff_mem_supp, Dc]
    constructor
    · rintro ⟨⟨x, hx⟩, hxD, rfl⟩
      exact ⟨hxD, hx⟩
    · rintro ⟨hvD, hv⟩
      exact ⟨⟨v, hv⟩, hvD, rfl⟩
  have hcard_sum : ∑ c ∈ componentFinset G, (Dc c).card = D.card := by
    have hdisj : Set.PairwiseDisjoint (↑(componentFinset G) : Set G.ConnectedComponent)
        (fun c => D ∩ compVerts G c) := by
      intro c₁ _ c₂ _ hne
      exact Finset.disjoint_left.mpr fun v hv₁ hv₂ => by
        have h1 := (mem_compVerts G c₁ v).mp (Finset.mem_inter.mp hv₁).2
        have h2 := (mem_compVerts G c₂ v).mp (Finset.mem_inter.mp hv₂).2
        exact hne (h1.symm.trans h2)
    have hbi : (componentFinset G).biUnion (fun c => D ∩ compVerts G c) = D := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_inter]
      constructor
      · rintro ⟨_, _, hvD, _⟩; exact hvD
      · intro hvD
        exact ⟨G.connectedComponentMk v, mem_componentFinset G _, hvD,
          (mem_compVerts G _ v).mpr rfl⟩
    calc ∑ c ∈ componentFinset G, (Dc c).card
        = ∑ c ∈ componentFinset G, ((Dc c).map ⟨Subtype.val, Subtype.val_injective⟩).card :=
          Finset.sum_congr rfl fun c _ => (Finset.card_map _).symm
      _ = ∑ c ∈ componentFinset G, (D ∩ compVerts G c).card :=
          Finset.sum_congr rfl fun c _ => by rw [hmap c]
      _ = ((componentFinset G).biUnion (fun c => D ∩ compVerts G c)).card :=
          (Finset.card_biUnion hdisj).symm
      _ = D.card := by rw [hbi]
  calc ∑ c ∈ componentFinset G, totalDominationNumber (G.induce c.supp)
      ≤ ∑ c ∈ componentFinset G, (Dc c).card := Finset.sum_le_sum fun c _ => hle c
    _ = D.card := hcard_sum

/-- Componentwise linear bound lifting for `2 * γ_t(G)`. -/
lemma totalDominationNumber_sum_components {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hiso : HasNoIsolated G)
    [∀ c : G.ConnectedComponent, Fintype c.supp]
    (f : G.ConnectedComponent → ℕ)
    (hbound : ∀ c : G.ConnectedComponent,
      2 * totalDominationNumber (G.induce c.supp) ≤ Fintype.card c.supp + f c) :
    2 * totalDominationNumber G ≤ Fintype.card V + ∑ c ∈ componentFinset G, f c := by
  have hle := totalDominationNumber_le_sum_components hiso
  have hmul : 2 * totalDominationNumber G ≤
      ∑ c ∈ componentFinset G, (2 * totalDominationNumber (G.induce c.supp)) := by
    rw [← Finset.mul_sum]
    exact Nat.mul_le_mul_left 2 hle
  calc 2 * totalDominationNumber G
      ≤ ∑ c ∈ componentFinset G, (2 * totalDominationNumber (G.induce c.supp)) := hmul
    _ ≤ ∑ c ∈ componentFinset G, (Fintype.card c.supp + f c) :=
        Finset.sum_le_sum fun c _ => hbound c
    _ = (∑ c ∈ componentFinset G, Fintype.card c.supp) + ∑ c ∈ componentFinset G, f c :=
        Finset.sum_add_distrib
    _ = (∑ c ∈ componentFinset G, (compVerts G c).card) + ∑ c ∈ componentFinset G, f c := by
        congr 1
        exact Finset.sum_congr rfl fun c _ => (card_compVerts_eq_card_supp G c).symm
    _ = Fintype.card V + ∑ c ∈ componentFinset G, f c := by
        rw [sum_card_compVerts]

/-- Combining sets that cover each part of a finite cover of `V` yields a TDS of `G`. -/
lemma isTotalDominatingSet_of_cover {V ι : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (I : Finset ι) (S D : ι → Finset V)
    (hcover : ∀ v : V, ∃ i ∈ I, v ∈ S i)
    (hdom : ∀ i ∈ I, ∀ v ∈ S i, ∃ u ∈ D i, G.Adj u v) :
    IsTotalDominatingSet G (I.biUnion D) := by
  intro v
  obtain ⟨i, hi, hv⟩ := hcover v
  obtain ⟨u, hu, hadj⟩ := hdom i hi v hv
  exact ⟨u, Finset.mem_biUnion.mpr ⟨i, hi, hu⟩, hadj⟩

/-! ## 3. Max-Degree-2 Path/Cycle Structure and Cycle Total Domination Bounds -/

section MaxDegTwo

private lemma chain_getElem_adj {V : Type*} {G : SimpleGraph V}
    {L : List V} (hchain : L.IsChain G.Adj)
    {i : ℕ} (hi : i + 1 < L.length) :
    G.Adj L[i] L[i + 1] := by
  rw [List.isChain_iff_getElem] at hchain
  exact hchain i hi

private lemma exists_maximal_simple_path {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (L₀ : List V)
    (hne₀ : L₀ ≠ []) (hnodup₀ : L₀.Nodup) (hchain₀ : L₀.IsChain G.Adj) :
    ∃ L : List V, ∃ hne : L ≠ [],
      L.Nodup ∧ L.IsChain G.Adj ∧ L₀ <+: L ∧
      ∀ w : V, G.Adj (L.getLast hne) w → w ∈ L := by
  suffices h : ∀ k : ℕ, ∀ L : List V, (hne : L ≠ []) →
      L.Nodup → L.IsChain G.Adj → Fintype.card V - L.length ≤ k →
      ∃ L' : List V, ∃ hne' : L' ≠ [],
        L'.Nodup ∧ L'.IsChain G.Adj ∧ L <+: L' ∧
        ∀ w : V, G.Adj (L'.getLast hne') w → w ∈ L' by
    exact h (Fintype.card V - L₀.length) L₀ hne₀ hnodup₀ hchain₀ le_rfl
  intro k
  induction k with
  | zero =>
    intro L hne hnodup hchain hlen
    refine ⟨L, hne, hnodup, hchain, List.prefix_refl L, ?_⟩
    intro w _
    have hcard : L.toFinset.card = Fintype.card V := by
      have hle : L.length ≤ Fintype.card V := by
        rw [← List.toFinset_card_of_nodup hnodup]
        exact Finset.card_le_univ _
      rw [List.toFinset_card_of_nodup hnodup]
      omega
    have huniv : L.toFinset = Finset.univ := Finset.eq_univ_of_card _ hcard
    have : w ∈ L.toFinset := by rw [huniv]; exact Finset.mem_univ w
    exact List.mem_toFinset.mp this
  | succ k ih =>
    intro L hne hnodup hchain hlen
    by_cases hext : ∃ w : V, G.Adj (L.getLast hne) w ∧ w ∉ L
    · obtain ⟨w, hadj, hw⟩ := hext
      let L₁ := L ++ [w]
      have hne₁ : L₁ ≠ [] := List.append_ne_nil_of_right_ne_nil L (List.cons_ne_nil w [])
      have hnodup₁ : L₁.Nodup := by
        rw [List.nodup_append]
        refine ⟨hnodup, List.nodup_singleton w, ?_⟩
        intro a ha b hb hab
        simp only [List.mem_singleton] at hb
        subst hb
        subst hab
        exact hw ha
      have hchain₁ : L₁.IsChain G.Adj := by
        rw [List.isChain_iff_getElem]
        intro i hi
        simp only [L₁, List.length_append, List.length_singleton] at hi
        by_cases hlt : i + 1 < L.length
        · simp only [L₁, List.getElem_append_left (by omega : i < L.length),
            List.getElem_append_left hlt]
          exact chain_getElem_adj hchain hlt
        · have hi_eq : i = L.length - 1 := by omega
          have hi_lt : i < L.length := by omega
          have h1 : L₁[i] = L.getLast hne := by
            dsimp [L₁]
            rw [List.getElem_append_left hi_lt, List.getLast_eq_getElem]
            congr 1
          have h2 : L₁[i + 1] = w := by
            have hge : L.length ≤ i + 1 := by omega
            dsimp [L₁]
            rw [List.getElem_append_right hge]
            have hz : i + 1 - L.length = 0 := by omega
            simp [hz]
          rw [h1, h2]
          exact hadj
      have hlen₁ : Fintype.card V - L₁.length ≤ k := by
        have : L₁.length = L.length + 1 := by simp [L₁]
        omega
      obtain ⟨L', hne', hnd', hch', hpref', hmax'⟩ := ih L₁ hne₁ hnodup₁ hchain₁ hlen₁
      exact ⟨L', hne', hnd', hch', (List.prefix_append L [w]).trans hpref', hmax'⟩
    · push Not at hext
      exact ⟨L, hne, hnodup, hchain, List.prefix_refl L, fun w hw => hext w hw⟩

private lemma list_closed_all_mem {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {L : List V} (hne : L ≠ [])
    (hclosed : ∀ u ∈ L, ∀ w : V, G.Adj u w → w ∈ L) :
    ∀ v : V, v ∈ L := by
  intro v
  have hhead : L.head hne ∈ L := List.head_mem hne
  obtain ⟨p⟩ := hconn (L.head hne) v
  suffices h : ∀ {a b : V} (q : G.Walk a b), a ∈ L → b ∈ L from h p hhead
  intro a b q
  induction q with
  | nil => intro ha; exact ha
  | cons hadj _ ih => intro ha; exact ih (hclosed _ ha _ hadj)

private lemma mem_pair_of_degree_le_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u a b w : V} (hdeg : G.degree u ≤ 2) (hab : a ≠ b)
    (ha : G.Adj u a) (hb : G.Adj u b) (hw : G.Adj u w) :
    w = a ∨ w = b := by
  have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset u := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [SimpleGraph.mem_neighborFinset]
    rcases hx with rfl | rfl <;> assumption
  have hcard : ({a, b} : Finset V).card = 2 := Finset.card_pair hab
  have heq : ({a, b} : Finset V) = G.neighborFinset u := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree, hcard]
    exact hdeg
  have hmem : w ∈ ({a, b} : Finset V) := by
    rw [heq, SimpleGraph.mem_neighborFinset]
    exact hw
  simpa using hmem

private lemma eq_of_degree_le_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u a w : V} (hdeg : G.degree u ≤ 1)
    (ha : G.Adj u a) (hw : G.Adj u w) :
    w = a := by
  have hsub : ({a} : Finset V) ⊆ G.neighborFinset u := by
    intro x hx
    rw [Finset.mem_singleton] at hx
    rw [hx, SimpleGraph.mem_neighborFinset]
    exact ha
  have heq : ({a} : Finset V) = G.neighborFinset u := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_singleton]
    exact hdeg
  have hmem : w ∈ ({a} : Finset V) := by
    rw [heq, SimpleGraph.mem_neighborFinset]
    exact hw
  simpa using hmem

/-- Every connected graph with maximum degree `≤ 2` and at least one vertex of degree `≤ 1`
is an induced path: there is a bijection `e : Fin |V| ≃ V` such that `e i ~ e j` iff
`|i - j| = 1`. -/
lemma path_exists_ordering {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hmax : ∀ v : V, G.degree v ≤ 2)
    (hend : ∃ v₀ : V, G.degree v₀ ≤ 1) :
    ∃ e : Fin (Fintype.card V) ≃ V,
      ∀ i j : Fin (Fintype.card V), G.Adj (e i) (e j) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val := by
  obtain ⟨v₀, hv₀⟩ := hend
  obtain ⟨L, hne, hnodup, hchain, hpref, hmaxL⟩ :=
    exists_maximal_simple_path G [v₀] (List.cons_ne_nil v₀ []) (List.nodup_singleton v₀)
      (List.isChain_singleton v₀)
  have hL0 : L[0]'(List.length_pos_of_ne_nil hne) = v₀ := by
    obtain ⟨t, ht⟩ := hpref
    subst ht
    rfl
  have hclosed : ∀ u ∈ L, ∀ w : V, G.Adj u w → w ∈ L := by
    intro u hu w hadj
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    by_cases hlast : i + 1 = L.length
    · have hget : L[i] = L.getLast hne := by
        rw [List.getLast_eq_getElem]
        congr 1; omega
      rw [hget] at hadj
      exact hmaxL w hadj
    · have hi1 : i + 1 < L.length := by omega
      by_cases hi0 : i = 0
      · subst hi0
        have hw : w = L[1] := by
          apply eq_of_degree_le_one (hL0 ▸ hv₀)
          · exact chain_getElem_adj hchain hi1
          · exact hadj
        rw [hw]
        exact List.getElem_mem hi1
      · have hip : i - 1 < L.length := by omega
        have hprev_adj : G.Adj L[i] L[i - 1] := by
          have := chain_getElem_adj hchain (show (i - 1) + 1 < L.length by omega)
          have heq : i - 1 + 1 = i := by omega
          simp only [heq] at this
          exact this.symm
        have hnext_adj : G.Adj L[i] L[i + 1] := chain_getElem_adj hchain hi1
        have hne_pn : L[i - 1] ≠ L[i + 1] := by
          intro heq
          have := (List.Nodup.getElem_inj_iff hnodup).mp heq
          omega
        rcases mem_pair_of_degree_le_two (hmax L[i]) hne_pn hprev_adj hnext_adj hadj with rfl | rfl
        · exact List.getElem_mem hip
        · exact List.getElem_mem hi1
  have hall : ∀ v : V, v ∈ L := list_closed_all_mem hconn hne hclosed
  have hlen : L.length = Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hnodup]
    have huniv : L.toFinset = Finset.univ := by
      ext v; simp [hall v]
    rw [huniv, Finset.card_univ]
  let f : Fin (Fintype.card V) → V := fun i => L[i.val]'(by omega)
  have hf_inj : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    exact (List.Nodup.getElem_inj_iff hnodup).mp hij
  let e : Fin (Fintype.card V) ≃ V := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp⟩)
  refine ⟨e, ?_⟩
  intro i j
  constructor
  · intro hadj
    change G.Adj L[i.val] L[j.val] at hadj
    by_cases hi0 : i.val = 0
    · by_cases hlen1 : L.length = 1
      · exfalso
        have hij : i.val = j.val := by omega
        have : L[i.val] = L[j.val] := by congr 1
        rw [this] at hadj
        exact G.loopless.irrefl _ hadj
      · have h1 : 0 + 1 < L.length := by omega
        have hadj0 : G.Adj L[i.val] L[1] := by
          have := chain_getElem_adj hchain h1
          simpa [hi0] using this
        have hdeg0 : G.degree L[i.val] ≤ 1 := by
          have : L[i.val] = v₀ := by simp [hi0, hL0]
          rw [this]; exact hv₀
        have hj1 : L[j.val] = L[1] := eq_of_degree_le_one hdeg0 hadj0 hadj
        have : j.val = 1 := (List.Nodup.getElem_inj_iff hnodup).mp hj1
        left; omega
    · by_cases hilast : i.val + 1 < L.length
      · have hprev_adj : G.Adj L[i.val] L[i.val - 1] := by
          have := chain_getElem_adj hchain (show (i.val - 1) + 1 < L.length by omega)
          have heq : i.val - 1 + 1 = i.val := by omega
          simp only [heq] at this
          exact this.symm
        have hnext_adj : G.Adj L[i.val] L[i.val + 1] := chain_getElem_adj hchain hilast
        have hne_pn : L[i.val - 1] ≠ L[i.val + 1] := by
          intro heq
          have := (List.Nodup.getElem_inj_iff hnodup).mp heq
          omega
        rcases mem_pair_of_degree_le_two (hmax L[i.val]) hne_pn hprev_adj hnext_adj hadj with h | h
        · have := (List.Nodup.getElem_inj_iff hnodup).mp h
          right; omega
        · have := (List.Nodup.getElem_inj_iff hnodup).mp h
          left; omega
      · have hjne : j.val ≠ i.val := by
          intro heq
          have : L[i.val] = L[j.val] := by congr 1; exact heq.symm
          rw [this] at hadj
          exact G.loopless.irrefl _ hadj
        have hjlt : j.val + 1 < L.length := by omega
        by_cases hj0 : j.val = 0
        · have h1 : 0 + 1 < L.length := by omega
          have hadj0 : G.Adj L[j.val] L[1] := by
            have := chain_getElem_adj hchain h1
            simpa [hj0] using this
          have hdeg0 : G.degree L[j.val] ≤ 1 := by
            have : L[j.val] = v₀ := by simp [hj0, hL0]
            rw [this]; exact hv₀
          have hi1 : L[i.val] = L[1] := eq_of_degree_le_one hdeg0 hadj0 hadj.symm
          have : i.val = 1 := (List.Nodup.getElem_inj_iff hnodup).mp hi1
          right; omega
        · have hprev_adj : G.Adj L[j.val] L[j.val - 1] := by
            have := chain_getElem_adj hchain (show (j.val - 1) + 1 < L.length by omega)
            have heq : j.val - 1 + 1 = j.val := by omega
            simp only [heq] at this
            exact this.symm
          have hnext_adj : G.Adj L[j.val] L[j.val + 1] := chain_getElem_adj hchain hjlt
          have hne_pn : L[j.val - 1] ≠ L[j.val + 1] := by
            intro heq
            have := (List.Nodup.getElem_inj_iff hnodup).mp heq
            omega
          rcases mem_pair_of_degree_le_two (hmax L[j.val]) hne_pn hprev_adj hnext_adj hadj.symm
            with h | h
          · have := (List.Nodup.getElem_inj_iff hnodup).mp h
            omega
          · have := (List.Nodup.getElem_inj_iff hnodup).mp h
            right; omega
  · rintro (h | h)
    · have hi1 : i.val + 1 < L.length := by omega
      have := chain_getElem_adj hchain hi1
      simpa [e, f, h] using this
    · have hj1 : j.val + 1 < L.length := by omega
      have := (chain_getElem_adj hchain hj1).symm
      simpa [e, f, h] using this

/-- Every finite connected 2-regular graph is a cycle of order `n ≥ 3`. -/
lemma cycle_exists_ordering {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hreg : ∀ v : V, G.degree v = 2) :
    ∃ h3 : 3 ≤ Fintype.card V,
      ∃ e : Fin (Fintype.card V) ≃ V,
        ∀ i : Fin (Fintype.card V),
          G.Adj (e i) (e ⟨(i.val + 1) % Fintype.card V, Nat.mod_lt _ (by omega)⟩) := by
  obtain ⟨v₀⟩ := hconn.nonempty
  obtain ⟨v₁, hv₁⟩ := hasNoIsolated_of_two_le_degree (fun v => (hreg v).ge) v₀
  have hv01 : v₀ ≠ v₁ := G.ne_of_adj hv₁
  obtain ⟨L, hne, hnodup, hchain, hpref, hmaxL⟩ :=
    exists_maximal_simple_path G [v₀, v₁] (List.cons_ne_nil v₀ [v₁])
      (by simp [hv01]) (by simp [hv₁])
  have hlen_ge2 : 2 ≤ L.length := by
    have := List.IsPrefix.length_le hpref
    simpa using this
  have hgt1 : 1 < (G.neighborFinset (L.getLast hne)).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hreg]
    omega
  obtain ⟨w, hw_mem, hw_ne⟩ :=
    Finset.exists_mem_ne hgt1 L[L.length - 2]
  have hw_adj : G.Adj (L.getLast hne) w := (SimpleGraph.mem_neighborFinset G _ w).mp hw_mem
  have hw_in_L : w ∈ L := hmaxL w hw_adj
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw_in_L
  have hj_ne_last : j ≠ L.length - 1 := by
    intro heq
    have : L.getLast hne = L[j] := by rw [List.getLast_eq_getElem]; congr 1; exact heq.symm
    rw [this] at hw_adj
    exact G.loopless.irrefl _ hw_adj
  have hj_ne_prev : j ≠ L.length - 2 := by
    intro heq
    apply hw_ne
    congr 1
  have hj0 : j = 0 := by
    by_contra hjpos
    have hjlt : j + 1 < L.length := by omega
    have hprev_j : G.Adj L[j] L[j - 1] := by
      have := chain_getElem_adj hchain (show (j - 1) + 1 < L.length by omega)
      have heq : j - 1 + 1 = j := by omega
      simpa [heq] using this.symm
    have hnext_j : G.Adj L[j] L[j + 1] := chain_getElem_adj hchain hjlt
    have hne_pn : L[j - 1] ≠ L[j + 1] := by
      intro heq
      have := (List.Nodup.getElem_inj_iff hnodup).mp heq
      omega
    rcases mem_pair_of_degree_le_two (hreg L[j]).le hne_pn hprev_j hnext_j hw_adj.symm with h | h
    · rw [List.getLast_eq_getElem] at h
      have := (List.Nodup.getElem_inj_iff hnodup).mp h
      omega
    · rw [List.getLast_eq_getElem] at h
      have := (List.Nodup.getElem_inj_iff hnodup).mp h
      omega
  have hlen_ge3 : 3 ≤ L.length := by omega
  have hwrap : G.Adj L[L.length - 1] L[0] := by
    rw [← List.getLast_eq_getElem hne]
    simpa [hj0] using hw_adj
  have hclosed : ∀ u ∈ L, ∀ x : V, G.Adj u x → x ∈ L := by
    intro u hu x hadj
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    by_cases hlast : i = L.length - 1
    · have : L[i] = L.getLast hne := by rw [List.getLast_eq_getElem]; congr 1
      rw [this] at hadj
      exact hmaxL x hadj
    · by_cases hi0 : i = 0
      · subst hi0
        have h1 : G.Adj L[0] L[1] := chain_getElem_adj hchain (by omega)
        have h2 : G.Adj L[0] L[L.length - 1] := hwrap.symm
        have hne12 : L[1] ≠ L[L.length - 1] := by
          intro heq
          have := (List.Nodup.getElem_inj_iff hnodup).mp heq
          omega
        rcases mem_pair_of_degree_le_two (hreg L[0]).le hne12 h1 h2 hadj with rfl | rfl
        · exact List.getElem_mem (by omega)
        · exact List.getElem_mem (by omega)
      · have hi1 : i + 1 < L.length := by omega
        have hprev : G.Adj L[i] L[i - 1] := by
          have := chain_getElem_adj hchain (show (i - 1) + 1 < L.length by omega)
          have heq : i - 1 + 1 = i := by omega
          simpa [heq] using this.symm
        have hnext : G.Adj L[i] L[i + 1] := chain_getElem_adj hchain hi1
        have hne_pn : L[i - 1] ≠ L[i + 1] := by
          intro heq
          have := (List.Nodup.getElem_inj_iff hnodup).mp heq
          omega
        rcases mem_pair_of_degree_le_two (hreg L[i]).le hne_pn hprev hnext hadj with rfl | rfl
        · exact List.getElem_mem (by omega)
        · exact List.getElem_mem hi1
  have hall : ∀ v : V, v ∈ L := list_closed_all_mem hconn hne hclosed
  have hlen : L.length = Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hnodup]
    have huniv : L.toFinset = Finset.univ := by
      ext v; simp [hall v]
    rw [huniv, Finset.card_univ]
  have hcard3 : 3 ≤ Fintype.card V := by omega
  let f : Fin (Fintype.card V) → V := fun i => L[i.val]'(by omega)
  have hf_inj : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    exact (List.Nodup.getElem_inj_iff hnodup).mp hij
  let e : Fin (Fintype.card V) ≃ V := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp⟩)
  refine ⟨hcard3, e, ?_⟩
  intro i
  have hiL : i.val < L.length := by omega
  have hidx : (i.val + 1) % Fintype.card V < L.length := by
    rw [hlen]; exact Nat.mod_lt _ (by omega)
  change G.Adj (L[i.val]'hiL) (L[(i.val + 1) % Fintype.card V]'hidx)
  by_cases hlt : i.val + 1 < Fintype.card V
  · have hmod : (i.val + 1) % Fintype.card V = i.val + 1 := Nat.mod_eq_of_lt hlt
    have := chain_getElem_adj hchain (show i.val + 1 < L.length by omega)
    simpa [hmod] using this
  · have hi_last : i.val = L.length - 1 := by omega
    have hmod : (i.val + 1) % Fintype.card V = 0 := by
      have : i.val + 1 = Fintype.card V := by omega
      rw [this, Nat.mod_self]
    have h1 : L[i.val]'hiL = L[L.length - 1] := by congr 1
    have h2 : L[(i.val + 1) % Fintype.card V]'hidx = L[0] := by congr 1
    rw [h1, h2]
    exact hwrap

private lemma card_fin_mod4_le_one (n : ℕ) :
    (Finset.univ.filter fun i : Fin n => i.val % 4 = 0 ∨ i.val % 4 = 1).card =
      2 * (n / 4) + min (n % 4) 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : (Finset.univ.filter fun i : Fin (n + 1) => i.val % 4 = 0 ∨ i.val % 4 = 1).card =
        (Finset.univ.filter fun i : Fin n => i.val % 4 = 0 ∨ i.val % 4 = 1).card +
          if n % 4 = 0 ∨ n % 4 = 1 then 1 else 0 := by
      have hcast :
          (Finset.univ.filter fun i : Fin (n + 1) => i.val % 4 = 0 ∨ i.val % 4 = 1) =
          ((Finset.univ.filter fun i : Fin n => i.val % 4 = 0 ∨ i.val % 4 = 1).map
            Fin.castSuccEmb) ∪
          (if n % 4 = 0 ∨ n % 4 = 1 then {Fin.last n} else ∅) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_map, Fin.castSuccEmb_apply]
        by_cases hlast : i = Fin.last n
        · subst hlast
          constructor
          · intro h
            right; simp only [Fin.val_last] at h; simp [h]
          · rintro (⟨j, _, hj⟩ | h)
            · exfalso
              have := congrArg Fin.val hj
              simp at this
              omega
            · split_ifs at h with hp
              · simpa [Fin.val_last] using hp
              · simp at h
        · have hilt : i.val < n := by
            have := i.isLt
            have hne : i.val ≠ n := fun h => hlast (Fin.ext h)
            omega
          constructor
          · intro h
            left
            exact ⟨⟨i.val, hilt⟩, h, Fin.ext rfl⟩
          · rintro (⟨j, hj, rfl⟩ | h)
            · exact hj
            · exfalso
              split_ifs at h with hp
              · exact hlast (Finset.mem_singleton.mp h)
              · simp at h
      have hdisj : Disjoint
          ((Finset.univ.filter fun i : Fin n => i.val % 4 = 0 ∨ i.val % 4 = 1).map
            Fin.castSuccEmb)
          (if n % 4 = 0 ∨ n % 4 = 1 then ({Fin.last n} : Finset (Fin (n + 1))) else ∅) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hx1
        split_ifs at hx2 with hp
        · have := congrArg Fin.val (Finset.mem_singleton.mp hx2)
          simp at this; omega
        · simp at hx2
      rw [hcast, Finset.card_union_of_disjoint hdisj, Finset.card_map]
      split_ifs <;> simp
    rw [hsplit, ih]
    have hcases : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases hcases with h | h | h | h <;> simp [h] <;> omega

/-- Exact upper bound on the total domination number of any cycle `C_n` (`n ≥ 3`):
`γ_t(C_n) ≤ 2 * (n / 4) + min (n % 4) 2`. -/
lemma totalDominationNumber_cycle_exact_upper {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hreg : ∀ v : V, G.degree v = 2) :
    totalDominationNumber G ≤
      2 * (Fintype.card V / 4) + min (Fintype.card V % 4) 2 := by
  obtain ⟨hcard3, e, hadj⟩ := cycle_exists_ordering hconn hreg
  let n := Fintype.card V
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.val % 4 = 0 ∨ i.val % 4 = 1
  let D : Finset V := S.map e.toEmbedding
  have hD : IsTotalDominatingSet G D := by
    intro v
    let j : Fin n := e.symm v
    have hfj : e j = v := e.apply_symm_apply v
    by_cases h03 : j.val % 4 = 0 ∨ j.val % 4 = 3
    · let jnext : Fin n := ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩
      refine ⟨e jnext, Finset.mem_map.mpr ⟨jnext, ?_, rfl⟩, hfj ▸ (hadj j).symm⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp [jnext]
      by_cases hlt : j.val + 1 < n
      · rw [Nat.mod_eq_of_lt hlt]
        omega
      · have heq : j.val + 1 = n := by omega
        rw [heq, Nat.mod_self]
        left; rfl
    · have h12 : j.val % 4 = 1 ∨ j.val % 4 = 2 := by omega
      have hjpos : 1 ≤ j.val := by omega
      let jprev : Fin n := ⟨j.val - 1, by omega⟩
      have hprev_succ : (⟨(jprev.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = j := by
        apply Fin.ext
        have hlt : jprev.val + 1 < n := by dsimp [jprev]; omega
        dsimp only
        rw [Nat.mod_eq_of_lt hlt]
        dsimp [jprev]
        omega
      refine ⟨e jprev, Finset.mem_map.mpr ⟨jprev, ?_, rfl⟩, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        dsimp [jprev]
        omega
      · have := hadj jprev
        rw [hprev_succ, hfj] at this
        exact this
  calc totalDominationNumber G ≤ D.card := totalDominationNumber_le hD
    _ = S.card := Finset.card_map _
    _ = 2 * (n / 4) + min (n % 4) 2 := card_fin_mod4_le_one n

lemma totalDominationNumber_cycle_le_div_two_add_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hreg : ∀ v : V, G.degree v = 2) :
    totalDominationNumber G ≤ Fintype.card V / 2 + 1 := by
  have h := totalDominationNumber_cycle_exact_upper hconn hreg
  omega

lemma two_mul_totalDominationNumber_cycle_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hreg : ∀ v : V, G.degree v = 2) :
    2 * totalDominationNumber G ≤ Fintype.card V + 2 := by
  have h := totalDominationNumber_cycle_exact_upper hconn hreg
  omega

lemma two_mul_totalDominationNumber_cycle_le_of_dvd {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hreg : ∀ v : V, G.degree v = 2)
    (hdvd : 4 ∣ Fintype.card V) :
    2 * totalDominationNumber G ≤ Fintype.card V := by
  have h := totalDominationNumber_cycle_exact_upper hconn hreg
  have hmod : Fintype.card V % 4 = 0 := Nat.mod_eq_zero_of_dvd hdvd
  omega

lemma two_mul_totalDominationNumber_cycle_le_of_mod_four_eq_zero
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hreg : ∀ v : V, G.degree v = 2)
    (hmod : Fintype.card V % 4 = 0) :
    2 * totalDominationNumber G ≤ Fintype.card V :=
  two_mul_totalDominationNumber_cycle_le_of_dvd hconn hreg (Nat.dvd_of_mod_eq_zero hmod)

end MaxDegTwo

/-! ## 4. Low/High Vertices and Henning–Yeo Charged Path Components -/

/-- A vertex is low (small) if its degree in `G` is 2. -/
def IsLow {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Prop :=
  G.degree v = 2

/-- A vertex is high (large) if its degree in `G` is at least 3. -/
def IsHigh {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Prop :=
  3 ≤ G.degree v

/-- The subgraph of `G` induced by all low (degree-2) vertices. -/
def lowSubgraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    SimpleGraph {v : V | G.degree v = 2} :=
  G.induce {v : V | G.degree v = 2}

instance instDecidableRelLowSubgraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (lowSubgraph G).Adj := fun u v =>
  inferInstanceAs (Decidable (G.Adj u.1 v.1))

/-- The `Finset` of vertices of `G` belonging to a connected component `C` of `lowSubgraph G`. -/
noncomputable def lowCompVerts {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : (lowSubgraph G).ConnectedComponent) : Finset V := by
  classical
  exact Finset.univ.filter fun v =>
    ∃ h : G.degree v = 2, (lowSubgraph G).connectedComponentMk ⟨v, h⟩ = C

lemma mem_lowCompVerts {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : (lowSubgraph G).ConnectedComponent) (v : V) :
    v ∈ lowCompVerts G C ↔
      ∃ h : G.degree v = 2, (lowSubgraph G).connectedComponentMk ⟨v, h⟩ = C := by
  classical
  simp [lowCompVerts]

lemma lowCompVerts_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : (lowSubgraph G).ConnectedComponent) :
    (lowCompVerts G C).Nonempty := by
  obtain ⟨⟨v, hv⟩, hmem⟩ := C.nonempty_supp
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hmem
  exact ⟨v, (mem_lowCompVerts G C v).mpr ⟨hv, hmem⟩⟩

lemma lowCompVerts_card_pos {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : (lowSubgraph G).ConnectedComponent) :
    1 ≤ (lowCompVerts G C).card :=
  Finset.card_pos.mpr (lowCompVerts_nonempty G C)

lemma lowCompVerts_degree_eq_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {C : (lowSubgraph G).ConnectedComponent} {v : V}
    (hv : v ∈ lowCompVerts G C) : G.degree v = 2 :=
  ((mem_lowCompVerts G C v).mp hv).1

lemma lowCompVerts_card_eq_card_supp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : (lowSubgraph G).ConnectedComponent) [Fintype C.supp] :
    (lowCompVerts G C).card = Fintype.card C.supp := by
  classical
  let e : C.supp ≃ {v : V // v ∈ lowCompVerts G C} :=
    { toFun := fun x => ⟨x.1.1, (mem_lowCompVerts G C x.1.1).mpr
        ⟨x.1.2, (SimpleGraph.ConnectedComponent.mem_supp_iff C x.1).mp x.2⟩⟩
      invFun := fun y =>
        ⟨⟨y.1, ((mem_lowCompVerts G C y.1).mp y.2).1⟩,
          (SimpleGraph.ConnectedComponent.mem_supp_iff C _).mpr
            ((mem_lowCompVerts G C y.1).mp y.2).2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [Fintype.card_congr e, Fintype.card_coe]

/-- The `Finset` of exterior high neighbors of a connected component `C` of `lowSubgraph G`. -/
noncomputable def lowCompExtNeighbors {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : (lowSubgraph G).ConnectedComponent) : Finset V := by
  classical
  exact Finset.univ.filter fun w => 3 ≤ G.degree w ∧ ∃ v ∈ lowCompVerts G C, G.Adj v w

lemma mem_lowCompExtNeighbors {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : (lowSubgraph G).ConnectedComponent) (w : V) :
    w ∈ lowCompExtNeighbors G C ↔
      3 ≤ G.degree w ∧ ∃ v ∈ lowCompVerts G C, G.Adj v w := by
  classical
  simp [lowCompExtNeighbors]

/-- Henning–Yeo charged low path component predicate:
- (i) `|C| ≡ 3 (mod 4)` (a 3-path), or
- (ii) `|C| ≡ 0 (mod 4)` and its two exterior high neighbors coincide or are adjacent (a 0-path), or
- (iii) `|C| ≥ 5`, `|C| ≡ 1 (mod 4)`, and its two exterior high neighbors coincide (a 1-path). -/
def IsChargedLowComp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : (lowSubgraph G).ConnectedComponent) : Prop :=
  (lowCompVerts G C).card % 4 = 3 ∨
  ((lowCompVerts G C).card % 4 = 0 ∧
    ((lowCompExtNeighbors G C).card = 1 ∨
      ∃ u ∈ lowCompExtNeighbors G C, ∃ v ∈ lowCompExtNeighbors G C, G.Adj u v)) ∨
  (5 ≤ (lowCompVerts G C).card ∧ (lowCompVerts G C).card % 4 = 1 ∧
    (lowCompExtNeighbors G C).card = 1)

/-- The number `p = p₀ + p₁ + p₃` of charged low path components of `G` in Henning–Yeo Theorem 2. -/
noncomputable def hyChargedCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  Nat.card {C : (lowSubgraph G).ConnectedComponent // IsChargedLowComp G C}

lemma hyChargedCount_eq_card_filter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    hyChargedCount G =
      by
        classical
        exact ((componentFinset (lowSubgraph G)).filter (IsChargedLowComp G)).card := by
  classical
  unfold hyChargedCount
  let _ : Fintype (lowSubgraph G).ConnectedComponent := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext C
  simp [mem_componentFinset]

/-- Every connected component `C` of `lowSubgraph G` in a connected graph `G` with `δ ≥ 2` and
`Δ ≥ 3` is an induced path `p 0 - p 1 - ... - p (k-1)` with a well-defined pair of exterior
high neighbors `u, v` (distinct when `k = 1`, possibly equal when `k ≥ 2`). -/
lemma lowComp_is_path {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hmin : ∀ v : V, 2 ≤ G.degree v)
    (hhigh : ∃ v : V, 3 ≤ G.degree v)
    (C : (lowSubgraph G).ConnectedComponent) :
    let k := (lowCompVerts G C).card
    1 ≤ k ∧
    ∃ (p : Fin k → V) (u v : V),
      Function.Injective p ∧
      (∀ x : V, x ∈ lowCompVerts G C ↔ ∃ i : Fin k, p i = x) ∧
      (∀ i j : Fin k, G.Adj (p i) (p j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
      IsHigh G u ∧ IsHigh G v ∧
      lowCompExtNeighbors G C = {u, v} ∧
      (∀ hk1 : k = 1,
        G.neighborFinset (p ⟨0, by omega⟩) = {u, v} ∧ u ≠ v) ∧
      (∀ hk2 : 2 ≤ k,
        G.neighborFinset (p ⟨0, by omega⟩) = {u, p ⟨1, by omega⟩} ∧
        G.neighborFinset (p ⟨k - 1, by omega⟩) = {p ⟨k - 2, by omega⟩, v} ∧
        ∀ (i : ℕ) (hi0 : 0 < i) (hi1 : i + 1 < k),
          G.neighborFinset (p ⟨i, by omega⟩) = {p ⟨i - 1, by omega⟩, p ⟨i + 1, by omega⟩}) := by
  classical
  intro k
  have hkpos : 1 ≤ k := lowCompVerts_card_pos G C
  let H := C.toSimpleGraph
  have hHconn : H.Connected := C.connected_toSimpleGraph
  have hHmax : ∀ x : C.supp, H.degree x ≤ 2 := by
    intro x
    have hinj : (H.neighborFinset x).map ⟨fun y : C.supp => y.1.1,
        fun a b hab => Subtype.ext (Subtype.ext hab)⟩ ⊆ G.neighborFinset x.1.1 := by
      intro w hw
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hw
      rw [SimpleGraph.mem_neighborFinset] at hy ⊢
      exact hy
    calc H.degree x = (H.neighborFinset x).card := (SimpleGraph.card_neighborFinset_eq_degree _ _).symm
      _ = ((H.neighborFinset x).map ⟨fun y : C.supp => y.1.1,
            fun a b hab => Subtype.ext (Subtype.ext hab)⟩).card := (Finset.card_map _).symm
      _ ≤ (G.neighborFinset x.1.1).card := Finset.card_le_card hinj
      _ = G.degree x.1.1 := SimpleGraph.card_neighborFinset_eq_degree _ _
      _ = 2 := x.1.2
  have hHend : ∃ x₀ : C.supp, H.degree x₀ ≤ 1 := by
    by_contra hall2
    push Not at hall2
    have hdeg2 : ∀ x : C.supp, H.degree x = 2 := fun x => le_antisymm (hHmax x) (hall2 x)
    have hclosed : ∀ a ∈ lowCompVerts G C, ∀ b : V, G.Adj a b → b ∈ lowCompVerts G C := by
      intro a ha b hadj
      obtain ⟨ha_deg, ha_comp⟩ := (mem_lowCompVerts G C a).mp ha
      let x : C.supp := ⟨⟨a, ha_deg⟩, (SimpleGraph.ConnectedComponent.mem_supp_iff C _).mpr ha_comp⟩
      let S := (H.neighborFinset x).map ⟨fun y : C.supp => y.1.1,
        fun u v huv => Subtype.ext (Subtype.ext huv)⟩
      have hsub : S ⊆ G.neighborFinset a := by
        intro w hw
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hw
        rw [SimpleGraph.mem_neighborFinset] at hy ⊢
        exact hy
      have heq : S = G.neighborFinset a := by
        apply Finset.eq_of_subset_of_card_le hsub
        rw [SimpleGraph.card_neighborFinset_eq_degree, ha_deg]
        dsimp [S]
        rw [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree, hdeg2 x]
      have hbS : b ∈ S := by
        rw [heq, SimpleGraph.mem_neighborFinset]; exact hadj
      obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hbS
      exact (mem_lowCompVerts G C y.1.1).mpr
        ⟨y.1.2, (SimpleGraph.ConnectedComponent.mem_supp_iff C _).mp y.2⟩
    obtain ⟨v_hi, hv_hi⟩ := hhigh
    obtain ⟨a₀, ha₀⟩ := lowCompVerts_nonempty G C
    obtain ⟨q⟩ := hconn a₀ v_hi
    have hv_in : v_hi ∈ lowCompVerts G C := by
      suffices h : ∀ {x y : V} (w : G.Walk x y), x ∈ lowCompVerts G C → y ∈ lowCompVerts G C from
        h q ha₀
      intro x y w
      induction w with
      | nil => exact id
      | cons hadj _ ih => intro hx; exact ih (hclosed _ hx _ hadj)
    have hdeg_hi : G.degree v_hi = 2 := lowCompVerts_degree_eq_two hv_in
    omega
  obtain ⟨e₀, he₀⟩ := path_exists_ordering hHconn hHmax hHend
  have hcard_eq : Fintype.card C.supp = k := (lowCompVerts_card_eq_card_supp G C).symm
  let e : Fin k ≃ C.supp := (finCongr hcard_eq.symm).trans e₀
  let p : Fin k → V := fun i => (e i).1.1
  have hp_inj : Function.Injective p := fun i j hij =>
    e.injective (Subtype.ext (Subtype.ext hij))
  have hp_mem : ∀ x : V, x ∈ lowCompVerts G C ↔ ∃ i : Fin k, p i = x := by
    intro x
    constructor
    · intro hx
      obtain ⟨hdeg, hcomp⟩ := (mem_lowCompVerts G C x).mp hx
      let y : C.supp := ⟨⟨x, hdeg⟩, (SimpleGraph.ConnectedComponent.mem_supp_iff C _).mpr hcomp⟩
      refine ⟨e.symm y, ?_⟩
      change (e (e.symm y)).1.1 = x
      rw [e.apply_symm_apply]
    · rintro ⟨i, rfl⟩
      exact (mem_lowCompVerts G C _).mpr
        ⟨(e i).1.2, (SimpleGraph.ConnectedComponent.mem_supp_iff C _).mp (e i).2⟩
  have hp_adj : ∀ i j : Fin k, G.Adj (p i) (p j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := by
    intro i j
    have := he₀ (finCongr hcard_eq.symm i) (finCongr hcard_eq.symm j)
    exact this
  have hext_high : ∀ (i : Fin k) (w : V), G.Adj (p i) w → w ∉ lowCompVerts G C → IsHigh G w := by
    intro i w hadj hnot
    have hge2 := hmin w
    by_contra hlt
    have hdeg2 : G.degree w = 2 := by unfold IsHigh at hlt; omega
    apply hnot
    rw [mem_lowCompVerts]
    refine ⟨hdeg2, ?_⟩
    have hcomp_pi : (lowSubgraph G).connectedComponentMk (e i).1 = C :=
      (SimpleGraph.ConnectedComponent.mem_supp_iff C _).mp (e i).2
    rw [← hcomp_pi]
    exact (SimpleGraph.ConnectedComponent.eq.mpr
      (Adj.reachable (show (lowSubgraph G).Adj (e i).1 ⟨w, hdeg2⟩ from hadj))).symm
  by_cases hk1 : k = 1
  · let x0 := p ⟨0, by omega⟩
    have hdeg0 : (G.neighborFinset x0).card = 2 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      exact (e ⟨0, by omega⟩).1.2
    obtain ⟨u, v, huv, hN0⟩ := Finset.card_eq_two.mp hdeg0
    have hxu : G.Adj x0 u := (SimpleGraph.mem_neighborFinset G x0 u).mp (by rw [hN0]; simp)
    have hxv : G.Adj x0 v := (SimpleGraph.mem_neighborFinset G x0 v).mp (by rw [hN0]; simp)
    have hu_not : u ∉ lowCompVerts G C := by
      intro hu
      obtain ⟨j, hj⟩ := (hp_mem u).mp hu
      have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by omega)
      rw [hj0] at hj
      exact G.ne_of_adj hxu hj
    have hv_not : v ∉ lowCompVerts G C := by
      intro hv
      obtain ⟨j, hj⟩ := (hp_mem v).mp hv
      have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by omega)
      rw [hj0] at hj
      exact G.ne_of_adj hxv hj
    have hu_hi : IsHigh G u := hext_high ⟨0, by omega⟩ u hxu hu_not
    have hv_hi : IsHigh G v := hext_high ⟨0, by omega⟩ v hxv hv_not
    have hext_eq : lowCompExtNeighbors G C = {u, v} := by
      ext w
      rw [mem_lowCompExtNeighbors]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, z, hz, hzw⟩
        obtain ⟨j, rfl⟩ := (hp_mem z).mp hz
        have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by omega)
        subst hj0
        have hwN : w ∈ G.neighborFinset x0 := (SimpleGraph.mem_neighborFinset G x0 w).mpr hzw
        rw [hN0] at hwN
        simpa using hwN
      · rintro (rfl | rfl)
        · exact ⟨hu_hi, x0, (hp_mem x0).mpr ⟨⟨0, by omega⟩, rfl⟩, hxu⟩
        · exact ⟨hv_hi, x0, (hp_mem x0).mpr ⟨⟨0, by omega⟩, rfl⟩, hxv⟩
    refine ⟨hkpos, p, u, v, hp_inj, hp_mem, hp_adj, hu_hi, hv_hi, hext_eq, ?_, ?_⟩
    · intro _; exact ⟨hN0, huv⟩
    · intro hk2; omega
  · have hk2 : 2 ≤ k := by omega
    let i0 : Fin k := ⟨0, by omega⟩
    let i1 : Fin k := ⟨1, by omega⟩
    let ilast : Fin k := ⟨k - 1, by omega⟩
    let iprev : Fin k := ⟨k - 2, by omega⟩
    have hdeg_p : ∀ i : Fin k, (G.neighborFinset (p i)).card = 2 := fun i => by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact (e i).1.2
    have hgt1_0 : 1 < (G.neighborFinset (p i0)).card := by rw [hdeg_p i0]; omega
    obtain ⟨u, hu_mem, hu_ne⟩ := Finset.exists_mem_ne hgt1_0 (p i1)
    have h01 : G.Adj (p i0) (p i1) := (hp_adj i0 i1).mpr (by left; rfl)
    have h0u : G.Adj (p i0) u := (SimpleGraph.mem_neighborFinset G _ _).mp hu_mem
    have hN0 : G.neighborFinset (p i0) = {u, p i1} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rw [SimpleGraph.mem_neighborFinset]
        rcases hw with rfl | rfl
        · exact h0u
        · exact h01
      · rw [hdeg_p i0, Finset.card_pair hu_ne]
    have hu_not : u ∉ lowCompVerts G C := by
      intro hu
      obtain ⟨j, hj⟩ := (hp_mem u).mp hu
      have := (hp_adj i0 j).mp (hj ▸ h0u)
      have hj1 : j = i1 := Fin.ext (by dsimp [i0, i1] at this ⊢; omega)
      rw [hj1] at hj
      exact hu_ne hj.symm
    have hu_hi : IsHigh G u := hext_high i0 u h0u hu_not
    have hgt1_last : 1 < (G.neighborFinset (p ilast)).card := by rw [hdeg_p ilast]; omega
    obtain ⟨v, hv_mem, hv_ne⟩ := Finset.exists_mem_ne hgt1_last (p iprev)
    have hlast_prev : G.Adj (p ilast) (p iprev) :=
      (hp_adj ilast iprev).mpr (by right; dsimp [ilast, iprev]; omega)
    have hlast_v : G.Adj (p ilast) v := (SimpleGraph.mem_neighborFinset G _ _).mp hv_mem
    have hNlast : G.neighborFinset (p ilast) = {p iprev, v} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rw [SimpleGraph.mem_neighborFinset]
        rcases hw with rfl | rfl
        · exact hlast_prev
        · exact hlast_v
      · rw [hdeg_p ilast, Finset.card_pair hv_ne.symm]
    have hv_not : v ∉ lowCompVerts G C := by
      intro hv
      obtain ⟨j, hj⟩ := (hp_mem v).mp hv
      have := (hp_adj ilast j).mp (hj ▸ hlast_v)
      have hjp : j = iprev := Fin.ext (by dsimp [ilast, iprev] at this ⊢; omega)
      rw [hjp] at hj
      exact hv_ne hj.symm
    have hv_hi : IsHigh G v := hext_high ilast v hlast_v hv_not
    have hNint : ∀ (i : ℕ) (hi0 : 0 < i) (hi1 : i + 1 < k),
        G.neighborFinset (p ⟨i, by omega⟩) = {p ⟨i - 1, by omega⟩, p ⟨i + 1, by omega⟩} := by
      intro i hi0 hi1
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rw [SimpleGraph.mem_neighborFinset]
        rcases hw with rfl | rfl
        · exact (hp_adj _ _).mpr (by right; simp; omega)
        · exact (hp_adj _ _).mpr (by left; simp)
      · rw [hdeg_p ⟨i, by omega⟩]
        have hne : p ⟨i - 1, by omega⟩ ≠ p ⟨i + 1, by omega⟩ := by
          intro heq
          have := congrArg Fin.val (hp_inj heq)
          dsimp at this
          omega
        rw [Finset.card_pair hne]
    have hext_eq : lowCompExtNeighbors G C = {u, v} := by
      ext w
      rw [mem_lowCompExtNeighbors]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hw_hi, z, hz, hzw⟩
        obtain ⟨j, rfl⟩ := (hp_mem z).mp hz
        have hwN : w ∈ G.neighborFinset (p j) := (SimpleGraph.mem_neighborFinset G _ _).mpr hzw
        by_cases hj0 : j.val = 0
        · have hj_eq : j = i0 := Fin.ext hj0
          rw [hj_eq, hN0] at hwN
          rcases Finset.mem_insert.mp hwN with hwu | hw1
          · left; exact hwu
          · exfalso
            rw [Finset.mem_singleton.mp hw1] at hw_hi
            have : G.degree (p i1) = 2 := (e i1).1.2
            omega
        · by_cases hjlast : j.val + 1 = k
          · have hj_eq : j = ilast := Fin.ext (by dsimp [ilast]; omega)
            rw [hj_eq, hNlast] at hwN
            rcases Finset.mem_insert.mp hwN with hwp | hwv
            · exfalso
              rw [hwp] at hw_hi
              have : G.degree (p iprev) = 2 := (e iprev).1.2
              omega
            · right; exact Finset.mem_singleton.mp hwv
          · have hj_lt : j.val + 1 < k := by omega
            have hNj := hNint j.val (by omega) hj_lt
            rw [hNj] at hwN
            exfalso
            rcases Finset.mem_insert.mp hwN with hw1 | hw2
            · rw [hw1] at hw_hi
              have : G.degree (p ⟨j.val - 1, by omega⟩) = 2 := (e _).1.2
              omega
            · rw [Finset.mem_singleton.mp hw2] at hw_hi
              have : G.degree (p ⟨j.val + 1, by omega⟩) = 2 := (e _).1.2
              omega
      · rintro (rfl | rfl)
        · exact ⟨hu_hi, p i0, (hp_mem _).mpr ⟨i0, rfl⟩, h0u⟩
        · exact ⟨hv_hi, p ilast, (hp_mem _).mpr ⟨ilast, rfl⟩, hlast_v⟩
    refine ⟨hkpos, p, u, v, hp_inj, hp_mem, hp_adj, hu_hi, hv_hi, hext_eq, ?_, ?_⟩
    · intro h; omega
    · intro _; exact ⟨hN0, hNlast, hNint⟩

/-- Characterization of `IsChargedLowComp` in terms of the two exterior high neighbors `u, v`. -/
lemma isChargedLowComp_iff_of_extNeighbors {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {C : (lowSubgraph G).ConnectedComponent} {u v : V}
    (hext : lowCompExtNeighbors G C = {u, v}) :
    IsChargedLowComp G C ↔
      (lowCompVerts G C).card % 4 = 3 ∨
      ((lowCompVerts G C).card % 4 = 0 ∧ (u = v ∨ G.Adj u v)) ∨
      (5 ≤ (lowCompVerts G C).card ∧ (lowCompVerts G C).card % 4 = 1 ∧ u = v) := by
  unfold IsChargedLowComp
  rw [hext]
  have hcard1 : ({u, v} : Finset V).card = 1 ↔ u = v := by
    by_cases h : u = v
    · subst h; simp
    · simp [h, Finset.card_pair h]
  have hadj_iff :
      (({u, v} : Finset V).card = 1 ∨
        ∃ a ∈ ({u, v} : Finset V), ∃ b ∈ ({u, v} : Finset V), G.Adj a b) ↔
      (u = v ∨ G.Adj u v) := by
    rw [hcard1]
    constructor
    · rintro (h | ⟨a, ha, b, hb, hab⟩)
      · exact Or.inl h
      · simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact (G.loopless.irrefl _ hab).elim
        · exact Or.inr hab
        · exact Or.inr hab.symm
        · exact (G.loopless.irrefl _ hab).elim
    · rintro (h | hab)
      · exact Or.inl h
      · exact Or.inr ⟨u, by simp, v, by simp, hab⟩
  rw [hadj_iff, hcard1]

/-- Graph isomorphisms induce an isomorphism on `lowSubgraph`. -/
def lowSubgraphIso {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (e : G ≃g H) : lowSubgraph G ≃g lowSubgraph H where
  toFun := fun x => ⟨e x.1, by change H.degree (e x.1) = 2; rw [e.degree_eq x.1]; exact x.2⟩
  invFun := fun y => ⟨e.symm y.1, by change G.degree (e.symm y.1) = 2; rw [e.symm.degree_eq y.1]; exact y.2⟩
  left_inv := fun ⟨x, _⟩ => Subtype.ext (e.symm_apply_apply x)
  right_inv := fun ⟨y, _⟩ => Subtype.ext (e.apply_symm_apply y)
  map_rel_iff' := fun {a b} => e.map_rel_iff

/-- Bijection between connected components induced by a graph isomorphism. -/
def connectedComponentEquivOfIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.ConnectedComponent ≃ H.ConnectedComponent where
  toFun := ConnectedComponent.map e.toHom
  invFun := ConnectedComponent.map e.symm.toHom
  left_inv := fun c => by
    induction c using ConnectedComponent.ind with
    | h v => simp
  right_inv := fun c => by
    induction c using ConnectedComponent.ind with
    | h w => simp

lemma lowCompVerts_iso {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (e : G ≃g H) (C : (lowSubgraph G).ConnectedComponent) :
    lowCompVerts H (connectedComponentEquivOfIso (lowSubgraphIso e) C) =
      (lowCompVerts G C).map e.toEquiv.toEmbedding := by
  ext w
  rw [mem_lowCompVerts, Finset.mem_map]
  constructor
  · rintro ⟨hw_deg, hw_comp⟩
    have hv_deg : G.degree (e.symm w) = 2 := by
      have := e.symm.degree_eq w
      omega
    refine ⟨e.symm w, (mem_lowCompVerts G C (e.symm w)).mpr ⟨hv_deg, ?_⟩, e.apply_symm_apply w⟩
    apply (connectedComponentEquivOfIso (lowSubgraphIso e)).injective
    have hmap : connectedComponentEquivOfIso (lowSubgraphIso e)
        ((lowSubgraph G).connectedComponentMk ⟨e.symm w, hv_deg⟩) =
        (lowSubgraph H).connectedComponentMk ⟨w, hw_deg⟩ := by
      dsimp only [connectedComponentEquivOfIso, Equiv.coe_fn_mk]
      rw [ConnectedComponent.map_mk]
      congr 1
      apply Subtype.ext
      exact e.apply_symm_apply w
    rw [hmap, hw_comp]
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨hv_deg, hv_comp⟩ := (mem_lowCompVerts G C v).mp hv
    have hw_deg : H.degree (e v) = 2 := by rw [e.degree_eq v]; exact hv_deg
    refine ⟨hw_deg, ?_⟩
    rw [← hv_comp]
    dsimp only [connectedComponentEquivOfIso, Equiv.coe_fn_mk]
    rw [ConnectedComponent.map_mk]
    rfl

lemma lowCompExtNeighbors_iso {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (e : G ≃g H) (C : (lowSubgraph G).ConnectedComponent) :
    lowCompExtNeighbors H (connectedComponentEquivOfIso (lowSubgraphIso e) C) =
      (lowCompExtNeighbors G C).map e.toEquiv.toEmbedding := by
  ext w
  rw [mem_lowCompExtNeighbors, Finset.mem_map, lowCompVerts_iso e C]
  constructor
  · rintro ⟨hw_hi, z, hz, hzw⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hz
    refine ⟨e.symm w, (mem_lowCompExtNeighbors G C (e.symm w)).mpr ?_, e.apply_symm_apply w⟩
    refine ⟨by have := e.symm.degree_eq w; omega, v, hv, ?_⟩
    have := (e.symm.map_rel_iff).2 hzw
    simpa using this
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨hu_hi, v, hv, huv⟩ := (mem_lowCompExtNeighbors G C u).mp hu
    have hw_hi : 3 ≤ H.degree (e u) := by rw [e.degree_eq u]; exact hu_hi
    exact ⟨hw_hi, e v, Finset.mem_map.mpr ⟨v, hv, rfl⟩, (e.map_rel_iff).2 huv⟩

lemma isChargedLowComp_iso {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (e : G ≃g H) (C : (lowSubgraph G).ConnectedComponent) :
    IsChargedLowComp G C ↔
      IsChargedLowComp H (connectedComponentEquivOfIso (lowSubgraphIso e) C) := by
  unfold IsChargedLowComp
  rw [lowCompVerts_iso e C, lowCompExtNeighbors_iso e C, Finset.card_map, Finset.card_map]
  have hadj : (∃ u ∈ lowCompExtNeighbors G C, ∃ v ∈ lowCompExtNeighbors G C, G.Adj u v) ↔
      (∃ u ∈ (lowCompExtNeighbors G C).map e.toEquiv.toEmbedding,
        ∃ v ∈ (lowCompExtNeighbors G C).map e.toEquiv.toEmbedding, H.Adj u v) := by
    constructor
    · rintro ⟨u, hu, v, hv, huv⟩
      exact ⟨e u, Finset.mem_map.mpr ⟨u, hu, rfl⟩, e v, Finset.mem_map.mpr ⟨v, hv, rfl⟩,
        (e.map_rel_iff).2 huv⟩
    · rintro ⟨u', hu', v', hv', huv⟩
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hu'
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hv'
      exact ⟨u, hu, v, hv, (e.map_rel_iff).1 huv⟩
  rw [hadj]

/-- Isomorphism invariance of `hyChargedCount`. -/
lemma hyChargedCount_iso {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (e : G ≃g H) :
    hyChargedCount G = hyChargedCount H := by
  unfold hyChargedCount
  apply Nat.card_congr
  exact Equiv.subtypeEquiv (connectedComponentEquivOfIso (lowSubgraphIso e))
    (fun C => isChargedLowComp_iso e C)

/-- If every low component has order at most 2, then no low component is charged (`hyChargedCount = 0`). -/
lemma hyChargedCount_eq_zero_of_card_le_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hle : ∀ C : (lowSubgraph G).ConnectedComponent, (lowCompVerts G C).card ≤ 2) :
    hyChargedCount G = 0 := by
  unfold hyChargedCount
  have hempty : IsEmpty {C : (lowSubgraph G).ConnectedComponent // IsChargedLowComp G C} := by
    refine ⟨fun ⟨C, hC⟩ => ?_⟩
    have h1 := lowCompVerts_card_pos G C
    have h2 := hle C
    unfold IsChargedLowComp at hC
    omega
  exact Nat.card_eq_zero.mpr (Or.inl hempty)

/-- If no degree-2 vertex has two distinct degree-2 neighbors, every low component has size ≤ 2. -/
lemma lowCompVerts_card_le_two_of_no_low_triple {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hno : ∀ v : V, G.degree v = 2 →
      ∀ u w : V, G.Adj v u → G.Adj v w → G.degree u = 2 → G.degree w = 2 → u = w)
    (C : (lowSubgraph G).ConnectedComponent) :
    (lowCompVerts G C).card ≤ 2 := by
  obtain ⟨v₀, hv₀⟩ := lowCompVerts_nonempty G C
  by_cases hnbr : ∃ v₁ ∈ lowCompVerts G C, G.Adj v₀ v₁
  · obtain ⟨v₁, hv₁, hadj01⟩ := hnbr
    have hsub : lowCompVerts G C ⊆ {v₀, v₁} := by
      intro x hx
      obtain ⟨h0_deg, h0_c⟩ := (mem_lowCompVerts G C v₀).mp hv₀
      obtain ⟨hx_deg, hx_c⟩ := (mem_lowCompVerts G C x).mp hx
      have hreach : (lowSubgraph G).Reachable ⟨v₀, h0_deg⟩ ⟨x, hx_deg⟩ :=
        SimpleGraph.ConnectedComponent.exact (h0_c.trans hx_c.symm)
      obtain ⟨w⟩ := hreach
      suffices h : ∀ {a b : {v : V | G.degree v = 2}} (q : (lowSubgraph G).Walk a b),
          (a.1 = v₀ ∨ a.1 = v₁) → (b.1 = v₀ ∨ b.1 = v₁) by
        rcases h w (Or.inl rfl) with rfl | rfl <;> simp
      intro a b q
      induction q with
      | nil => exact id
      | @cons a' b' c' hadj _ ih =>
        intro ha
        apply ih
        rcases ha with ha0 | ha1
        · right
          have hb_deg : G.degree b'.1 = 2 := b'.2
          have hv1_deg : G.degree v₁ = 2 := lowCompVerts_degree_eq_two hv₁
          have hadj' : G.Adj v₀ b'.1 := ha0 ▸ hadj
          exact hno v₀ h0_deg b'.1 v₁ hadj' hadj01 hb_deg hv1_deg
        · left
          have hb_deg : G.degree b'.1 = 2 := b'.2
          have hv1_deg : G.degree v₁ = 2 := lowCompVerts_degree_eq_two hv₁
          have hadj' : G.Adj v₁ b'.1 := ha1 ▸ hadj
          exact hno v₁ hv1_deg b'.1 v₀ hadj' hadj01.symm hb_deg h0_deg
    calc (lowCompVerts G C).card ≤ ({v₀, v₁} : Finset V).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  · push Not at hnbr
    have hsub : lowCompVerts G C ⊆ {v₀} := by
      intro x hx
      obtain ⟨h0_deg, h0_c⟩ := (mem_lowCompVerts G C v₀).mp hv₀
      obtain ⟨hx_deg, hx_c⟩ := (mem_lowCompVerts G C x).mp hx
      have hreach : (lowSubgraph G).Reachable ⟨v₀, h0_deg⟩ ⟨x, hx_deg⟩ :=
        SimpleGraph.ConnectedComponent.exact (h0_c.trans hx_c.symm)
      obtain ⟨w⟩ := hreach
      cases w with
      | nil => simp
      | @cons _ b _ hadj _ =>
        exfalso
        have hb_mem : b.1 ∈ lowCompVerts G C := by
          rw [mem_lowCompVerts]
          refine ⟨b.2, ?_⟩
          rw [← h0_c]
          exact (SimpleGraph.ConnectedComponent.eq.mpr (Adj.reachable hadj)).symm
        exact hnbr b.1 hb_mem hadj
    calc (lowCompVerts G C).card ≤ ({v₀} : Finset V).card := Finset.card_le_card hsub
      _ ≤ 2 := by simp

lemma hyChargedCount_eq_zero_of_no_low_triple {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hno : ∀ v : V, G.degree v = 2 →
      ∀ u w : V, G.Adj v u → G.Adj v w → G.degree u = 2 → G.degree w = 2 → u = w) :
    hyChargedCount G = 0 :=
  hyChargedCount_eq_zero_of_card_le_two (lowCompVerts_card_le_two_of_no_low_triple hno)

/-! ## 5. Key Reduction Lemmas -/

/-! ### 5A. Lam–Wei Lemma 4 (Universal 4-Path Reduction Lemma) -/

/-- **Lam–Wei Lemma 4 (TDS lifting form):**
Given a 4-vertex path `x₁ - x₂ - x₃ - x₄` in `G` (with `P = {x₁, x₂, x₃, x₄}`) and any graph
`G'` on `{v : V // v ∉ P}` keeping all edges of `G - P` and only adding edges between
`N_{G-P}(x₁)` and `N_{G-P}(x₄)`, every TDS `D'` of `G'` lifts to a TDS `D` of `G` with
`D.card ≤ D'.card + 2`. -/
lemma exists_tds_of_fourPathReduction {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {x₁ x₂ x₃ x₄ : V}
    (h12 : G.Adj x₁ x₂) (h23 : G.Adj x₂ x₃) (h34 : G.Adj x₃ x₄)
    {G' : SimpleGraph {v : V // v ∉ ({x₁, x₂, x₃, x₄} : Finset V)}}
    (_hkeep : ∀ a b, G.Adj a.1 b.1 → G'.Adj a b)
    (hnew : ∀ a b, G'.Adj a b →
      G.Adj a.1 b.1 ∨ (G.Adj x₁ a.1 ∧ G.Adj x₄ b.1) ∨ (G.Adj x₄ a.1 ∧ G.Adj x₁ b.1))
    {D' : Finset {v : V // v ∉ ({x₁, x₂, x₃, x₄} : Finset V)}}
    (hD' : IsTotalDominatingSet G' D') :
    ∃ D : Finset V, IsTotalDominatingSet G D ∧ D.card ≤ D'.card + 2 := by
  let P : Finset V := {x₁, x₂, x₃, x₄}
  let D₀ : Finset V := D'.map ⟨Subtype.val, Subtype.val_injective⟩
  have hcard0 : D₀.card = D'.card := Finset.card_map _
  have hcard_add2 : ∀ a b : V, (D₀ ∪ {a, b}).card ≤ D'.card + 2 := by
    intro a b
    calc (D₀ ∪ {a, b}).card ≤ D₀.card + ({a, b} : Finset V).card := Finset.card_union_le _ _
      _ ≤ D'.card + 2 := by rw [hcard0]; exact Nat.add_le_add_left Finset.card_le_two _
  have hout : ∀ (v : V), v ∉ P →
      (∃ u ∈ D₀, G.Adj u v) ∨
      ((∃ u ∈ D₀, G.Adj u x₁) ∧ G.Adj x₄ v) ∨
      ((∃ u ∈ D₀, G.Adj u x₄) ∧ G.Adj x₁ v) := by
    intro v hv
    obtain ⟨u', hu', hadj'⟩ := hD' ⟨v, hv⟩
    have hu0 : u'.1 ∈ D₀ := Finset.mem_map.mpr ⟨u', hu', rfl⟩
    rcases hnew u' ⟨v, hv⟩ hadj' with hG | ⟨h1, h4⟩ | ⟨h4, h1⟩
    · exact Or.inl ⟨u'.1, hu0, hG⟩
    · exact Or.inr (Or.inl ⟨⟨u'.1, hu0, h1.symm⟩, h4⟩)
    · exact Or.inr (Or.inr ⟨⟨u'.1, hu0, h4.symm⟩, h1⟩)
  by_cases hdom1 : ∃ u ∈ D₀, G.Adj u x₁
  · by_cases hdom4 : ∃ u ∈ D₀, G.Adj u x₄
    · refine ⟨D₀ ∪ {x₁, x₄}, ?_, hcard_add2 x₁ x₄⟩
      intro v
      by_cases hv : v ∈ P
      · simp only [P, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · obtain ⟨u, hu, h⟩ := hdom1; exact ⟨u, Finset.mem_union_left _ hu, h⟩
        · exact ⟨x₁, Finset.mem_union_right _ (by simp), h12⟩
        · exact ⟨x₄, Finset.mem_union_right _ (by simp), h34.symm⟩
        · obtain ⟨u, hu, h⟩ := hdom4; exact ⟨u, Finset.mem_union_left _ hu, h⟩
      · rcases hout v hv with ⟨u, hu, h⟩ | ⟨_, h4⟩ | ⟨_, h1⟩
        · exact ⟨u, Finset.mem_union_left _ hu, h⟩
        · exact ⟨x₄, Finset.mem_union_right _ (by simp), h4⟩
        · exact ⟨x₁, Finset.mem_union_right _ (by simp), h1⟩
    · refine ⟨D₀ ∪ {x₃, x₄}, ?_, hcard_add2 x₃ x₄⟩
      intro v
      by_cases hv : v ∈ P
      · simp only [P, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · obtain ⟨u, hu, h⟩ := hdom1; exact ⟨u, Finset.mem_union_left _ hu, h⟩
        · exact ⟨x₃, Finset.mem_union_right _ (by simp), h23.symm⟩
        · exact ⟨x₄, Finset.mem_union_right _ (by simp), h34.symm⟩
        · exact ⟨x₃, Finset.mem_union_right _ (by simp), h34⟩
      · rcases hout v hv with ⟨u, hu, h⟩ | ⟨_, h4⟩ | ⟨h4', _⟩
        · exact ⟨u, Finset.mem_union_left _ hu, h⟩
        · exact ⟨x₄, Finset.mem_union_right _ (by simp), h4⟩
        · exact (hdom4 h4').elim
  · by_cases hdom4 : ∃ u ∈ D₀, G.Adj u x₄
    · refine ⟨D₀ ∪ {x₁, x₂}, ?_, hcard_add2 x₁ x₂⟩
      intro v
      by_cases hv : v ∈ P
      · simp only [P, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨x₂, Finset.mem_union_right _ (by simp), h12.symm⟩
        · exact ⟨x₁, Finset.mem_union_right _ (by simp), h12⟩
        · exact ⟨x₂, Finset.mem_union_right _ (by simp), h23⟩
        · obtain ⟨u, hu, h⟩ := hdom4; exact ⟨u, Finset.mem_union_left _ hu, h⟩
      · rcases hout v hv with ⟨u, hu, h⟩ | ⟨h1', _⟩ | ⟨_, h1⟩
        · exact ⟨u, Finset.mem_union_left _ hu, h⟩
        · exact (hdom1 h1').elim
        · exact ⟨x₁, Finset.mem_union_right _ (by simp), h1⟩
    · refine ⟨D₀ ∪ {x₂, x₃}, ?_, hcard_add2 x₂ x₃⟩
      intro v
      by_cases hv : v ∈ P
      · simp only [P, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨x₂, Finset.mem_union_right _ (by simp), h12.symm⟩
        · exact ⟨x₃, Finset.mem_union_right _ (by simp), h23.symm⟩
        · exact ⟨x₂, Finset.mem_union_right _ (by simp), h23⟩
        · exact ⟨x₃, Finset.mem_union_right _ (by simp), h34⟩
      · rcases hout v hv with ⟨u, hu, h⟩ | ⟨h1', _⟩ | ⟨h4', _⟩
        · exact ⟨u, Finset.mem_union_left _ hu, h⟩
        · exact (hdom1 h1').elim
        · exact (hdom4 h4').elim

/-- **Lam–Wei Lemma 4 (`totalDominationNumber` form):**
`totalDominationNumber G ≤ totalDominationNumber G' + 2`. -/
lemma totalDominationNumber_le_of_fourPathReduction {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {x₁ x₂ x₃ x₄ : V}
    (h12 : G.Adj x₁ x₂) (h23 : G.Adj x₂ x₃) (h34 : G.Adj x₃ x₄)
    {G' : SimpleGraph {v : V // v ∉ ({x₁, x₂, x₃, x₄} : Finset V)}}
    (hkeep : ∀ a b, G.Adj a.1 b.1 → G'.Adj a b)
    (hnew : ∀ a b, G'.Adj a b →
      G.Adj a.1 b.1 ∨ (G.Adj x₁ a.1 ∧ G.Adj x₄ b.1) ∨ (G.Adj x₄ a.1 ∧ G.Adj x₁ b.1))
    (hiso' : HasNoIsolated G') :
    totalDominationNumber G ≤ totalDominationNumber G' + 2 := by
  obtain ⟨D', hcard', hD'⟩ := exists_totalDominationNumber_card_eq hiso'
  obtain ⟨D, hD, hcard⟩ := exists_tds_of_fourPathReduction h12 h23 h34 hkeep hnew hD'
  calc totalDominationNumber G ≤ D.card := totalDominationNumber_le hD
    _ ≤ D'.card + 2 := hcard
    _ = totalDominationNumber G' + 2 := by rw [hcard']

/-! ### 5B. Henning–Yeo Lemma 1 (Elementary 4-Subdivision Upper Bound) -/

/-- Replace edge `u v` in `G` by a path `u - w₀ - w₁ - w₂ - w₃ - v` of four new degree-2 vertices
(`Sum.inr 0`, `Sum.inr 1`, `Sum.inr 2`, `Sum.inr 3`). -/
def subdivide4 {V : Type*} (G : SimpleGraph V) (u v : V) : SimpleGraph (V ⊕ Fin 4) where
  Adj x y :=
    match x, y with
    | Sum.inl a, Sum.inl b => G.Adj a b ∧ ¬((a = u ∧ b = v) ∨ (a = v ∧ b = u))
    | Sum.inl a, Sum.inr i => (a = u ∧ i = 0) ∨ (a = v ∧ i = 3)
    | Sum.inr i, Sum.inl a => (a = u ∧ i = 0) ∨ (a = v ∧ i = 3)
    | Sum.inr i, Sum.inr j =>
        (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
        (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
        (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)
  symm := ⟨fun x y h => by
    cases x <;> cases y <;> dsimp at h ⊢
    · exact ⟨h.1.symm, fun hc => h.2 (by tauto)⟩
    · exact h
    · exact h
    · tauto⟩
  loopless := ⟨fun x h => by
    cases x with
    | inl a => exact G.loopless.irrefl a h.1
    | inr i => fin_cases i <;> simp at h⟩

instance instDecidableRelSubdivide4 {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    DecidableRel (subdivide4 G u v).Adj := fun x y => by
  cases x <;> cases y <;> unfold subdivide4 <;> dsimp <;> infer_instance

lemma hasNoIsolated_subdivide4 {V : Type*} {G : SimpleGraph V} {u v : V}
    (hiso : HasNoIsolated G) :
    HasNoIsolated (subdivide4 G u v) := by
  intro x
  cases x with
  | inl a =>
    by_cases hau : a = u
    · exact ⟨Sum.inr 0, Or.inl ⟨hau, rfl⟩⟩
    · by_cases hav : a = v
      · exact ⟨Sum.inr 3, Or.inr ⟨hav, rfl⟩⟩
      · obtain ⟨b, hb⟩ := hiso a
        exact ⟨Sum.inl b, hb, by tauto⟩
  | inr i =>
    fin_cases i
    · exact ⟨Sum.inr 1, by simp [subdivide4]⟩
    · exact ⟨Sum.inr 0, by simp [subdivide4]⟩
    · exact ⟨Sum.inr 1, by simp [subdivide4]⟩
    · exact ⟨Sum.inr 2, by simp [subdivide4]⟩

/-- **Henning–Yeo Lemma 1 (TDS form):**
Replacing edge `u v` by a 4-path `u - w₀ - w₁ - w₂ - w₃ - v` increases `γ_t` by at most 2. -/
lemma exists_tds_subdivide4 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u v : V} {D : Finset V}
    (hD : IsTotalDominatingSet G D) :
    ∃ D' : Finset (V ⊕ Fin 4),
      IsTotalDominatingSet (subdivide4 G u v) D' ∧ D'.card ≤ D.card + 2 := by
  let D₀ : Finset (V ⊕ Fin 4) := D.map ⟨Sum.inl, Sum.inl_injective⟩
  have hcard_add2 : ∀ a b : Fin 4, (D₀ ∪ {Sum.inr a, Sum.inr b}).card ≤ D.card + 2 := by
    intro a b
    calc (D₀ ∪ {Sum.inr a, Sum.inr b}).card
        ≤ D₀.card + ({Sum.inr a, Sum.inr b} : Finset (V ⊕ Fin 4)).card := Finset.card_union_le _ _
      _ ≤ D.card + 2 := by
        rw [Finset.card_map]
        exact Nat.add_le_add_left Finset.card_le_two _
  have hdom_other : ∀ x : V, x ≠ u → x ≠ v →
      ∃ y ∈ D₀, (subdivide4 G u v).Adj y (Sum.inl x) := by
    intro x hxu hxv
    obtain ⟨w, hw, hadj⟩ := hD x
    exact ⟨Sum.inl w, Finset.mem_map.mpr ⟨w, hw, rfl⟩, hadj, by tauto⟩
  by_cases hu : u ∈ D
  · by_cases hv : v ∈ D
    · refine ⟨D₀ ∪ {Sum.inr 0, Sum.inr 3}, ?_, hcard_add2 0 3⟩
      intro x
      cases x with
      | inl a =>
        by_cases hau : a = u
        · exact ⟨Sum.inr 0, Finset.mem_union_right _ (by simp), Or.inl ⟨hau, rfl⟩⟩
        · by_cases hav : a = v
          · exact ⟨Sum.inr 3, Finset.mem_union_right _ (by simp), Or.inr ⟨hav, rfl⟩⟩
          · obtain ⟨y, hy, hadj⟩ := hdom_other a hau hav
            exact ⟨y, Finset.mem_union_left _ hy, hadj⟩
      | inr i =>
        fin_cases i
        · exact ⟨Sum.inl u, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨u, hu, rfl⟩),
            Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨Sum.inr 0, Finset.mem_union_right _ (by simp), by simp [subdivide4]⟩
        · exact ⟨Sum.inr 3, Finset.mem_union_right _ (by simp), by simp [subdivide4]⟩
        · exact ⟨Sum.inl v, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨v, hv, rfl⟩),
            Or.inr ⟨rfl, rfl⟩⟩
    · refine ⟨D₀ ∪ {Sum.inr 2, Sum.inr 3}, ?_, hcard_add2 2 3⟩
      intro x
      cases x with
      | inl a =>
        by_cases hau : a = u
        · subst hau
          obtain ⟨w, hw, hadj⟩ := hD a
          have hwv : w ≠ v := fun h => hv (h ▸ hw)
          have hwa : w ≠ a := G.ne_of_adj hadj
          exact ⟨Sum.inl w, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨w, hw, rfl⟩),
            hadj, by tauto⟩
        · by_cases hav : a = v
          · exact ⟨Sum.inr 3, Finset.mem_union_right _ (by simp), Or.inr ⟨hav, rfl⟩⟩
          · obtain ⟨y, hy, hadj⟩ := hdom_other a hau hav
            exact ⟨y, Finset.mem_union_left _ hy, hadj⟩
      | inr i =>
        fin_cases i
        · exact ⟨Sum.inl u, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨u, hu, rfl⟩),
            Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨Sum.inr 2, Finset.mem_union_right _ (by simp), by simp [subdivide4]⟩
        · exact ⟨Sum.inr 3, Finset.mem_union_right _ (by simp), by simp [subdivide4]⟩
        · exact ⟨Sum.inr 2, Finset.mem_union_right _ (by simp), by simp [subdivide4]⟩
  · by_cases hv : v ∈ D
    · refine ⟨D₀ ∪ {Sum.inr 0, Sum.inr 1}, ?_, hcard_add2 0 1⟩
      intro x
      cases x with
      | inl a =>
        by_cases hau : a = u
        · exact ⟨Sum.inr 0, Finset.mem_union_right _ (by simp), Or.inl ⟨hau, rfl⟩⟩
        · by_cases hav : a = v
          · subst hav
            obtain ⟨w, hw, hadj⟩ := hD a
            have hwu : w ≠ u := fun h => hu (h ▸ hw)
            have hwa : w ≠ a := G.ne_of_adj hadj
            exact ⟨Sum.inl w, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨w, hw, rfl⟩),
              hadj, by tauto⟩
          · obtain ⟨y, hy, hadj⟩ := hdom_other a hau hav
            exact ⟨y, Finset.mem_union_left _ hy, hadj⟩
      | inr i =>
        fin_cases i
        · exact ⟨Sum.inr 1, Finset.mem_union_right _ (by simp), by simp [subdivide4]⟩
        · exact ⟨Sum.inr 0, Finset.mem_union_right _ (by simp), by simp [subdivide4]⟩
        · exact ⟨Sum.inr 1, Finset.mem_union_right _ (by simp), by simp [subdivide4]⟩
        · exact ⟨Sum.inl v, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨v, hv, rfl⟩),
            Or.inr ⟨rfl, rfl⟩⟩
    · refine ⟨D₀ ∪ {Sum.inr 1, Sum.inr 2}, ?_, hcard_add2 1 2⟩
      intro x
      cases x with
      | inl a =>
        by_cases hau : a = u
        · subst hau
          obtain ⟨w, hw, hadj⟩ := hD a
          have hwv : w ≠ v := fun h => hv (h ▸ hw)
          have hwa : w ≠ a := G.ne_of_adj hadj
          exact ⟨Sum.inl w, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨w, hw, rfl⟩),
            hadj, by tauto⟩
        · by_cases hav : a = v
          · subst hav
            obtain ⟨w, hw, hadj⟩ := hD a
            have hwu : w ≠ u := fun h => hu (h ▸ hw)
            have hwa : w ≠ a := G.ne_of_adj hadj
            exact ⟨Sum.inl w, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨w, hw, rfl⟩),
              hadj, by tauto⟩
          · obtain ⟨y, hy, hadj⟩ := hdom_other a hau hav
            exact ⟨y, Finset.mem_union_left _ hy, hadj⟩
      | inr i =>
        fin_cases i
        · exact ⟨Sum.inr 1, Finset.mem_union_right _ (by simp), by simp [subdivide4]⟩
        · exact ⟨Sum.inr 2, Finset.mem_union_right _ (by simp), by simp [subdivide4]⟩
        · exact ⟨Sum.inr 1, Finset.mem_union_right _ (by simp), by simp [subdivide4]⟩
        · exact ⟨Sum.inr 2, Finset.mem_union_right _ (by simp), by simp [subdivide4]⟩

/-- **Henning–Yeo Lemma 1 (`totalDominationNumber` upper bound):**
`totalDominationNumber (subdivide4 G u v) ≤ totalDominationNumber G + 2`. -/
lemma totalDominationNumber_subdivide4_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u v : V} (hiso : HasNoIsolated G) :
    totalDominationNumber (subdivide4 G u v) ≤ totalDominationNumber G + 2 := by
  obtain ⟨D, hcard, hD⟩ := exists_totalDominationNumber_card_eq hiso
  obtain ⟨D', hD', hcard'⟩ := exists_tds_subdivide4 (u := u) (v := v) hD
  calc totalDominationNumber (subdivide4 G u v) ≤ D'.card := totalDominationNumber_le hD'
    _ ≤ D.card + 2 := hcard'
    _ = totalDominationNumber G + 2 := by rw [hcard]

/-! ### 5C. Henning–Yeo Gadgets `X` (Triangle `K₃`) and `Z` (Diamond `K₄ - e`) -/

/-- Abstract triangle gadget (`X = K₃`) TDS normalization (Henning–Yeo Observation 1):
If `x₀, x₁, x₂` form a triangle in `H` such that `x₁, x₂` have no neighbors outside `{x₀, x₁, x₂}`
and `x₀` has at least one neighbor `a₀ ∉ {x₀, x₁, x₂}`, then any TDS `D` of `H` can be replaced
by a TDS `D'` with `D'.card ≤ D.card`, `D' ∩ {x₀, x₁, x₂} = {x₀}`, `∃ a ∉ {x₀, x₁, x₂}, H.Adj x₀ a ∧ a ∈ D'`,
and `D \ {x₀, x₁, x₂} ⊆ D'`. -/
lemma normalize_tds_triangle_gadget {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {x₀ x₁ x₂ a₀ : V}
    (h01 : H.Adj x₀ x₁) (h02 : H.Adj x₀ x₂) (h12 : H.Adj x₁ x₂)
    (hx₁ : ∀ w : V, H.Adj x₁ w → w = x₀ ∨ w = x₂)
    (hx₂ : ∀ w : V, H.Adj x₂ w → w = x₀ ∨ w = x₁)
    (ha₀_not : a₀ ∉ ({x₀, x₁, x₂} : Finset V)) (ha₀_adj : H.Adj x₀ a₀)
    {D : Finset V} (hD : IsTotalDominatingSet H D) :
    ∃ D' : Finset V,
      IsTotalDominatingSet H D' ∧
      D'.card ≤ D.card ∧
      x₀ ∈ D' ∧ x₁ ∉ D' ∧ x₂ ∉ D' ∧
      (∃ a : V, a ∉ ({x₀, x₁, x₂} : Finset V) ∧ H.Adj x₀ a ∧ a ∈ D') ∧
      (∀ v : V, v ∉ ({x₀, x₁, x₂} : Finset V) → v ∈ D → v ∈ D') := by
  let X : Finset V := {x₀, x₁, x₂}
  have hne01 : x₀ ≠ x₁ := H.ne_of_adj h01
  have hne02 : x₀ ≠ x₂ := H.ne_of_adj h02
  have hne12 : x₁ ≠ x₂ := H.ne_of_adj h12
  by_cases hge2 : 2 ≤ (D ∩ X).card
  · let D' : Finset V := (D \ X) ∪ {x₀, a₀}
    have hD'_card : D'.card ≤ D.card := by
      have hpart : (D \ X).card + (D ∩ X).card = D.card := Finset.card_sdiff_add_card_inter D X
      calc D'.card ≤ (D \ X).card + ({x₀, a₀} : Finset V).card := Finset.card_union_le _ _
        _ ≤ (D \ X).card + 2 := Nat.add_le_add_left Finset.card_le_two _
        _ ≤ (D \ X).card + (D ∩ X).card := Nat.add_le_add_left hge2 _
        _ = D.card := hpart
    have hD'_tds : IsTotalDominatingSet H D' := by
      intro v
      by_cases hv : v ∈ X
      · simp only [X, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with h | h | h
        · rw [h]; exact ⟨a₀, Finset.mem_union_right _ (by simp), ha₀_adj.symm⟩
        · rw [h]; exact ⟨x₀, Finset.mem_union_right _ (by simp), h01⟩
        · rw [h]; exact ⟨x₀, Finset.mem_union_right _ (by simp), h02⟩
      · obtain ⟨u, huD, hadj⟩ := hD v
        by_cases huX : u ∈ X
        · simp only [X, Finset.mem_insert, Finset.mem_singleton] at huX
          rcases huX with h | h | h
          · rw [h] at hadj; exact ⟨x₀, Finset.mem_union_right _ (by simp), hadj⟩
          · rw [h] at hadj
            rcases hx₁ v hadj with hv' | hv'
            · exact (hv (by rw [hv']; simp [X])).elim
            · exact (hv (by rw [hv']; simp [X])).elim
          · rw [h] at hadj
            rcases hx₂ v hadj with hv' | hv'
            · exact (hv (by rw [hv']; simp [X])).elim
            · exact (hv (by rw [hv']; simp [X])).elim
        · exact ⟨u, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨huD, huX⟩), hadj⟩
    refine ⟨D', hD'_tds, hD'_card,
      Finset.mem_union_right _ (by simp),
      ?_, ?_,
      ⟨a₀, ha₀_not, ha₀_adj, Finset.mem_union_right _ (by simp)⟩,
      fun v hv hvD => Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hvD, hv⟩)⟩
    · intro hmem
      rcases Finset.mem_union.mp hmem with h | h
      · exact (Finset.mem_sdiff.mp h).2 (by simp [X])
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h1 | h1
        · exact hne01 h1.symm
        · exact ha₀_not (h1 ▸ (by simp))
    · intro hmem
      rcases Finset.mem_union.mp hmem with h | h
      · exact (Finset.mem_sdiff.mp h).2 (by simp [X])
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h2 | h2
        · exact hne02 h2.symm
        · exact ha₀_not (h2 ▸ (by simp))
  · have hle1 : (D ∩ X).card ≤ 1 := by omega
    obtain ⟨u₁, hu₁D, hu₁adj⟩ := hD x₁
    have hu₁_cases : u₁ = x₀ ∨ u₁ = x₂ := hx₁ u₁ hu₁adj.symm
    have hu₁X : u₁ ∈ D ∩ X := Finset.mem_inter.mpr ⟨hu₁D, by
      rcases hu₁_cases with h | h <;> rw [h] <;> simp [X]⟩
    have hDX_eq : D ∩ X = {u₁} := by
      symm
      apply Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hu₁X)
      simpa using hle1
    have hu₁_eq_x0 : u₁ = x₀ := by
      rcases hu₁_cases with h | h
      · exact h
      · exfalso
        rw [h] at hDX_eq
        obtain ⟨u₂, hu₂D, hu₂adj⟩ := hD x₂
        rcases hx₂ u₂ hu₂adj.symm with h2 | h2
        · rw [h2] at hu₂D
          have : x₀ ∈ ({x₂} : Finset V) := hDX_eq ▸ Finset.mem_inter.mpr ⟨hu₂D, by simp [X]⟩
          exact hne02 (Finset.mem_singleton.mp this)
        · rw [h2] at hu₂D
          have : x₁ ∈ ({x₂} : Finset V) := hDX_eq ▸ Finset.mem_inter.mpr ⟨hu₂D, by simp [X]⟩
          exact hne12 (Finset.mem_singleton.mp this)
    rw [hu₁_eq_x0] at hu₁D hDX_eq
    have hx0_in : x₀ ∈ D := hu₁D
    have hx1_not : x₁ ∉ D := by
      intro h
      have : x₁ ∈ ({x₀} : Finset V) := hDX_eq ▸ Finset.mem_inter.mpr ⟨h, by simp [X]⟩
      exact hne01 (Finset.mem_singleton.mp this).symm
    have hx2_not : x₂ ∉ D := by
      intro h
      have : x₂ ∈ ({x₀} : Finset V) := hDX_eq ▸ Finset.mem_inter.mpr ⟨h, by simp [X]⟩
      exact hne02 (Finset.mem_singleton.mp this).symm
    obtain ⟨a, haD, ha_adj⟩ := hD x₀
    have ha_not : a ∉ X := by
      intro haX
      have : a ∈ ({x₀} : Finset V) := hDX_eq ▸ Finset.mem_inter.mpr ⟨haD, haX⟩
      have ha0 : a = x₀ := Finset.mem_singleton.mp this
      exact H.loopless.irrefl x₀ (ha0 ▸ ha_adj)
    exact ⟨D, hD, le_rfl, hx0_in, hx1_not, hx2_not, ⟨a, ha_not, ha_adj.symm, haD⟩,
      fun _ _ h => h⟩

/-- Abstract diamond gadget (`Z = K₄ - e`) TDS lower bound & normalization (Henning–Yeo Observation 3):
If `z₀, z₁, z₂, z₃` form `K₄ - z₀ z₃` in `H` such that `z₁, z₂, z₃` have no neighbors outside
`{z₀, z₁, z₂, z₃}`, then every TDS `D` of `H` satisfies `2 ≤ (D ∩ {z₀, z₁, z₂, z₃}).card`,
and replacing `D ∩ {z₀, z₁, z₂, z₃}` with `{z₀, z₁}` yields a TDS `D'` with `D'.card ≤ D.card`
leaving `D \ {z₀, z₁, z₂, z₃}` completely unchanged. -/
lemma normalize_tds_diamond_gadget {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {z₀ z₁ z₂ z₃ : V}
    (h01 : H.Adj z₀ z₁) (h02 : H.Adj z₀ z₂) (h12 : H.Adj z₁ z₂)
    (h13 : H.Adj z₁ z₃) (h23 : H.Adj z₂ z₃) (hn03 : ¬ H.Adj z₀ z₃)
    (hz₁ : ∀ w : V, H.Adj z₁ w → w ∈ ({z₀, z₁, z₂, z₃} : Finset V))
    (hz₂ : ∀ w : V, H.Adj z₂ w → w ∈ ({z₀, z₁, z₂, z₃} : Finset V))
    (hz₃ : ∀ w : V, H.Adj z₃ w → w = z₁ ∨ w = z₂)
    {D : Finset V} (hD : IsTotalDominatingSet H D) :
    2 ≤ (D ∩ ({z₀, z₁, z₂, z₃} : Finset V)).card ∧
    ∃ D' : Finset V,
      IsTotalDominatingSet H D' ∧
      D'.card ≤ D.card ∧
      D' ∩ ({z₀, z₁, z₂, z₃} : Finset V) = {z₀, z₁} ∧
      (∀ v : V, v ∉ ({z₀, z₁, z₂, z₃} : Finset V) → (v ∈ D' ↔ v ∈ D)) := by
  let Z : Finset V := {z₀, z₁, z₂, z₃}
  have hge2 : 2 ≤ (D ∩ Z).card := by
    obtain ⟨u, huD, hu_adj⟩ := hD z₃
    rcases hz₃ u hu_adj.symm with hu1 | hu2
    · rw [hu1] at huD
      obtain ⟨w, hwD, hw_adj⟩ := hD z₁
      have hwZ : w ∈ Z := hz₁ w hw_adj.symm
      have hwu : w ≠ z₁ := H.ne_of_adj hw_adj
      have hsub : ({w, z₁} : Finset V) ⊆ D ∩ Z := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hwD, hwZ⟩
        · exact Finset.mem_inter.mpr ⟨huD, by simp [Z]⟩
      calc 2 = ({w, z₁} : Finset V).card := (Finset.card_pair hwu).symm
        _ ≤ (D ∩ Z).card := Finset.card_le_card hsub
    · rw [hu2] at huD
      obtain ⟨w, hwD, hw_adj⟩ := hD z₂
      have hwZ : w ∈ Z := hz₂ w hw_adj.symm
      have hwu : w ≠ z₂ := H.ne_of_adj hw_adj
      have hsub : ({w, z₂} : Finset V) ⊆ D ∩ Z := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hwD, hwZ⟩
        · exact Finset.mem_inter.mpr ⟨huD, by simp [Z]⟩
      calc 2 = ({w, z₂} : Finset V).card := (Finset.card_pair hwu).symm
        _ ≤ (D ∩ Z).card := Finset.card_le_card hsub
  let D' : Finset V := (D \ Z) ∪ {z₀, z₁}
  have hcard' : D'.card ≤ D.card := by
    have hpart : (D \ Z).card + (D ∩ Z).card = D.card := Finset.card_sdiff_add_card_inter D Z
    calc D'.card ≤ (D \ Z).card + ({z₀, z₁} : Finset V).card := Finset.card_union_le _ _
      _ ≤ (D \ Z).card + 2 := Nat.add_le_add_left Finset.card_le_two _
      _ ≤ (D \ Z).card + (D ∩ Z).card := Nat.add_le_add_left hge2 _
      _ = D.card := hpart
  have htds' : IsTotalDominatingSet H D' := by
    intro v
    by_cases hv : v ∈ Z
    · simp only [Z, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with h | h | h | h
      · rw [h]; exact ⟨z₁, Finset.mem_union_right _ (by simp), h01.symm⟩
      · rw [h]; exact ⟨z₀, Finset.mem_union_right _ (by simp), h01⟩
      · rw [h]; exact ⟨z₀, Finset.mem_union_right _ (by simp), h02⟩
      · rw [h]; exact ⟨z₁, Finset.mem_union_right _ (by simp), h13⟩
    · obtain ⟨u, huD, hadj⟩ := hD v
      by_cases huZ : u ∈ Z
      · simp only [Z, Finset.mem_insert, Finset.mem_singleton] at huZ
        rcases huZ with h | h | h | h
        · rw [h] at hadj; exact ⟨z₀, Finset.mem_union_right _ (by simp), hadj⟩
        · rw [h] at hadj; exact (hv (hz₁ v hadj)).elim
        · rw [h] at hadj; exact (hv (hz₂ v hadj)).elim
        · rw [h] at hadj
          rcases hz₃ v hadj with hv' | hv'
          · exact (hv (by rw [hv']; simp [Z])).elim
          · exact (hv (by rw [hv']; simp [Z])).elim
      · exact ⟨u, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨huD, huZ⟩), hadj⟩
  have hinter : D' ∩ Z = {z₀, z₁} := by
    ext x
    simp only [D', Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_, hnot⟩ | h01x, hxZ⟩
      · exact (hnot hxZ).elim
      · exact h01x
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), by simp [Z]⟩
      · exact ⟨Or.inr (Or.inr rfl), by simp [Z]⟩
  have hout : ∀ v : V, v ∉ Z → (v ∈ D' ↔ v ∈ D) := by
    intro v hv
    simp only [D', Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (⟨hvD, _⟩ | (rfl | rfl))
      · exact hvD
      · exact (hv (by simp [Z])).elim
      · exact (hv (by simp [Z])).elim
    · intro hvD
      exact Or.inl ⟨hvD, hv⟩
  have _ := h12; have _ := h23; have _ := hn03
  exact ⟨hge2, D', htds', hcard', hinter, hout⟩

/-- Attach a copy of the triangle gadget `X = K₃` (link vertex `Sum.inr 0`, degree-2 vertices
`Sum.inr 1, Sum.inr 2`) to every vertex in `A : Finset V`. -/
def attachX {V : Type*} (G : SimpleGraph V) (A : Finset V) : SimpleGraph (V ⊕ Fin 3) where
  Adj x y :=
    match x, y with
    | Sum.inl u, Sum.inl v => G.Adj u v
    | Sum.inl u, Sum.inr i => u ∈ A ∧ i = 0
    | Sum.inr i, Sum.inl u => u ∈ A ∧ i = 0
    | Sum.inr i, Sum.inr j => i ≠ j
  symm := ⟨fun x y h => by
    cases x <;> cases y <;> dsimp at h ⊢
    · exact h.symm
    · exact h
    · exact h
    · exact Ne.symm h⟩
  loopless := ⟨fun x h => by
    cases x with
    | inl u => exact G.loopless.irrefl u h
    | inr i => exact h rfl⟩

instance instDecidableRelAttachX {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    DecidableRel (attachX G A).Adj := fun x y => by
  cases x <;> cases y <;> unfold attachX <;> dsimp <;> infer_instance

lemma hasNoIsolated_attachX {V : Type*} {G : SimpleGraph V} {A : Finset V}
    (hG : ∀ v : V, (∃ u : V, G.Adj v u) ∨ v ∈ A) :
    HasNoIsolated (attachX G A) := by
  intro x
  cases x with
  | inl v =>
    rcases hG v with ⟨u, hu⟩ | hvA
    · exact ⟨Sum.inl u, hu⟩
    · exact ⟨Sum.inr 0, hvA, rfl⟩
  | inr i =>
    fin_cases i
    · exact ⟨Sum.inr 1, by simp [attachX]⟩
    · exact ⟨Sum.inr 0, by simp [attachX]⟩
    · exact ⟨Sum.inr 0, by simp [attachX]⟩

lemma attachX_degree_inl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (u : V) :
    (attachX G A).degree (Sum.inl u) = G.degree u + if u ∈ A then 1 else 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hsplit : (attachX G A).neighborFinset (Sum.inl u) =
      (G.neighborFinset u).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
      (if u ∈ A then {Sum.inr 0} else ∅) := by
    ext x
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_map]
    cases x with
    | inl v =>
      simp only [attachX, Function.Embedding.coeFn_mk, Sum.inl.injEq, exists_eq_right,
        SimpleGraph.mem_neighborFinset]
      split_ifs <;> simp
    | inr i =>
      simp only [attachX, Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false,
        false_or]
      split_ifs with h <;> simp [h]
  have hdisj : Disjoint ((G.neighborFinset u).map ⟨Sum.inl, Sum.inl_injective⟩)
      (if u ∈ A then ({Sum.inr 0} : Finset (V ⊕ Fin 3)) else ∅) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hx1
    split_ifs at hx2 with h <;> simp at hx2
  rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_map]
  split_ifs <;> simp

lemma attachX_degree_inr_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    (attachX G A).degree (Sum.inr 0) = A.card + 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have heq : (attachX G A).neighborFinset (Sum.inr 0) =
      A.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ {Sum.inr 1, Sum.inr 2} := by
    ext x
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_map]
    cases x with
    | inl v => simp [attachX]
    | inr i => fin_cases i <;> simp [attachX]
  have hdisj : Disjoint (A.map ⟨Sum.inl, Sum.inl_injective⟩)
      ({Sum.inr 1, Sum.inr 2} : Finset (V ⊕ Fin 3)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hx1
    simp at hx2
  rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_map,
    Finset.card_pair (by simp)]

lemma attachX_degree_inr_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    (attachX G A).degree (Sum.inr 1) = 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have heq : (attachX G A).neighborFinset (Sum.inr 1) = {Sum.inr 0, Sum.inr 2} := by
    ext x
    rw [SimpleGraph.mem_neighborFinset]
    cases x with
    | inl v => simp [attachX]
    | inr i => fin_cases i <;> simp [attachX]
  rw [heq, Finset.card_pair (by simp)]

lemma attachX_degree_inr_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    (attachX G A).degree (Sum.inr 2) = 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have heq : (attachX G A).neighborFinset (Sum.inr 2) = {Sum.inr 0, Sum.inr 1} := by
    ext x
    rw [SimpleGraph.mem_neighborFinset]
    cases x with
    | inl v => simp [attachX]
    | inr i => fin_cases i <;> simp [attachX]
  rw [heq, Finset.card_pair (by simp)]

lemma attachX_tds_right_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A : Finset V} {D : Finset (V ⊕ Fin 3)}
    (hD : IsTotalDominatingSet (attachX G A) D) :
    1 ≤ (D.filter fun x => x.isRight = true).card := by
  obtain ⟨u, huD, hadj⟩ := hD (Sum.inr 1)
  cases u with
  | inl v => simp [attachX] at hadj
  | inr i =>
    exact Finset.card_pos.mpr ⟨Sum.inr i, Finset.mem_filter.mpr ⟨huD, rfl⟩⟩

lemma attachX_tds_right_card_ge_two_of_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A : Finset V} {D : Finset (V ⊕ Fin 3)}
    (hD : IsTotalDominatingSet (attachX G A) D)
    (hdisj : ∀ a ∈ A, Sum.inl a ∉ D) :
    2 ≤ (D.filter fun x => x.isRight = true).card := by
  obtain ⟨u, huD, hadj⟩ := hD (Sum.inr 1)
  cases u with
  | inl v => simp [attachX] at hadj
  | inr i =>
    obtain ⟨w, hwD, hwadj⟩ := hD (Sum.inr i)
    cases w with
    | inl v =>
      rcases hwadj with ⟨hvA, _⟩
      exact (hdisj v hvA hwD).elim
    | inr j =>
      have hne : (Sum.inr i : V ⊕ Fin 3) ≠ Sum.inr j :=
        fun h => (attachX G A).loopless.irrefl _ (h ▸ hwadj)
      have hsub : ({Sum.inr i, Sum.inr j} : Finset (V ⊕ Fin 3)) ⊆
          D.filter fun x => x.isRight = true := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨huD, rfl⟩
        · exact Finset.mem_filter.mpr ⟨hwD, rfl⟩
      calc 2 = ({Sum.inr i, Sum.inr j} : Finset (V ⊕ Fin 3)).card := (Finset.card_pair hne).symm
        _ ≤ (D.filter fun x => x.isRight = true).card := Finset.card_le_card hsub

/-- **Henning–Yeo Observation 1 (general nonempty `A`, TDS normalization form):**
Any TDS `D` of `attachX G A` (`A.Nonempty`) normalizes to a TDS `D'` with `D'.card ≤ D.card`,
`D' ∩ X = {Sum.inr 0}`, `∃ a ∈ A, Sum.inl a ∈ D'`, and `∀ v, Sum.inl v ∈ D → Sum.inl v ∈ D'`. -/
lemma attachX_normalize_tds {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A : Finset V} (hA : A.Nonempty)
    {D : Finset (V ⊕ Fin 3)} (hD : IsTotalDominatingSet (attachX G A) D) :
    ∃ D' : Finset (V ⊕ Fin 3),
      IsTotalDominatingSet (attachX G A) D' ∧
      D'.card ≤ D.card ∧
      (∀ i : Fin 3, Sum.inr i ∈ D' ↔ i = 0) ∧
      (∃ a ∈ A, Sum.inl a ∈ D') ∧
      (∀ v : V, Sum.inl v ∈ D → Sum.inl v ∈ D') := by
  obtain ⟨a₀, ha₀⟩ := hA
  obtain ⟨D', htds', hcard', h0, h1, h2, ⟨a, ha_not, ha_adj, haD'⟩, hpres⟩ :=
    normalize_tds_triangle_gadget
      (H := attachX G A) (x₀ := Sum.inr 0) (x₁ := Sum.inr 1) (x₂ := Sum.inr 2)
      (a₀ := Sum.inl a₀)
      (by simp [attachX]) (by simp [attachX]) (by simp [attachX])
      (fun w hw => by cases w with | inl _ => simp [attachX] at hw | inr j => fin_cases j <;> simp [attachX] at hw ⊢)
      (fun w hw => by cases w with | inl _ => simp [attachX] at hw | inr j => fin_cases j <;> simp [attachX] at hw ⊢)
      (by simp) ⟨ha₀, rfl⟩ hD
  refine ⟨D', htds', hcard', ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · simp [h0]
    · simp [h1]
    · simp [h2]
  · cases a with
    | inl u => exact ⟨u, ha_adj.1, haD'⟩
    | inr i =>
      exfalso
      apply ha_not
      fin_cases i <;> simp
  · intro v hv
    exact hpres (Sum.inl v) (by simp) hv

/-- **Henning–Yeo Observation 1 (minimum TDS for general nonempty `A`):** -/
lemma attachX_exists_min_tds {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A : Finset V} (hA : A.Nonempty)
    (hiso : HasNoIsolated (attachX G A)) :
    ∃ D : Finset (V ⊕ Fin 3),
      D.card = totalDominationNumber (attachX G A) ∧
      IsTotalDominatingSet (attachX G A) D ∧
      (∀ i : Fin 3, Sum.inr i ∈ D ↔ i = 0) ∧
      (∃ a ∈ A, Sum.inl a ∈ D) := by
  obtain ⟨D₀, hcard₀, hD₀⟩ := exists_totalDominationNumber_card_eq hiso
  obtain ⟨D, hD, hcard, hright, hA_mem, _⟩ := attachX_normalize_tds hA hD₀
  have hge : totalDominationNumber (attachX G A) ≤ D.card := totalDominationNumber_le hD
  exact ⟨D, by omega, hD, hright, hA_mem⟩

/-- **Henning–Yeo Observation 1 (single-vertex attachment `A = {v}`):**
There exists a `γ_t(G + X)`-set `D` such that `D ∩ (V(X) ∪ {v}) = {Sum.inr 0, Sum.inl v}`. -/
lemma attachX_singleton_exists_min_tds {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (v : V) (hiso : HasNoIsolated (attachX G {v})) :
    ∃ D : Finset (V ⊕ Fin 3),
      D.card = totalDominationNumber (attachX G {v}) ∧
      IsTotalDominatingSet (attachX G {v}) D ∧
      (∀ i : Fin 3, Sum.inr i ∈ D ↔ i = 0) ∧
      Sum.inl v ∈ D := by
  obtain ⟨D, hcard, hD, hright, ⟨a, ha, haD⟩⟩ :=
    attachX_exists_min_tds (Finset.singleton_nonempty v) hiso
  rw [Finset.mem_singleton.mp ha] at haD
  exact ⟨D, hcard, hD, hright, haD⟩

/-- Attach a copy of the diamond gadget `Z = K₄ - e` on `Fin 4` (link vertex `Sum.inr 0`,
degree-3 vertices `Sum.inr 1, Sum.inr 2`, degree-2 vertex `Sum.inr 3`, missing edge `0-3`)
to every vertex in `A : Finset V`. -/
def attachZ {V : Type*} (G : SimpleGraph V) (A : Finset V) : SimpleGraph (V ⊕ Fin 4) where
  Adj x y :=
    match x, y with
    | Sum.inl u, Sum.inl v => G.Adj u v
    | Sum.inl u, Sum.inr i => u ∈ A ∧ i = 0
    | Sum.inr i, Sum.inl u => u ∈ A ∧ i = 0
    | Sum.inr i, Sum.inr j => i ≠ j ∧ ¬((i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0))
  symm := ⟨fun x y h => by
    cases x <;> cases y <;> dsimp at h ⊢
    · exact h.symm
    · exact h
    · exact h
    · exact ⟨Ne.symm h.1, fun hc => h.2 (by tauto)⟩⟩
  loopless := ⟨fun x h => by
    cases x with
    | inl u => exact G.loopless.irrefl u h
    | inr i => exact h.1 rfl⟩

instance instDecidableRelAttachZ {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    DecidableRel (attachZ G A).Adj := fun x y => by
  cases x <;> cases y <;> unfold attachZ <;> dsimp <;> infer_instance

lemma hasNoIsolated_attachZ {V : Type*} {G : SimpleGraph V} {A : Finset V}
    (hG : ∀ v : V, (∃ u : V, G.Adj v u) ∨ v ∈ A) :
    HasNoIsolated (attachZ G A) := by
  intro x
  cases x with
  | inl v =>
    rcases hG v with ⟨u, hu⟩ | hvA
    · exact ⟨Sum.inl u, hu⟩
    · exact ⟨Sum.inr 0, hvA, rfl⟩
  | inr i =>
    fin_cases i
    · exact ⟨Sum.inr 1, by simp [attachZ]⟩
    · exact ⟨Sum.inr 0, by simp [attachZ]⟩
    · exact ⟨Sum.inr 0, by simp [attachZ]⟩
    · exact ⟨Sum.inr 1, by simp [attachZ]⟩

lemma attachZ_degree_inl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (u : V) :
    (attachZ G A).degree (Sum.inl u) = G.degree u + if u ∈ A then 1 else 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hsplit : (attachZ G A).neighborFinset (Sum.inl u) =
      (G.neighborFinset u).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
      (if u ∈ A then {Sum.inr 0} else ∅) := by
    ext x
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_map]
    cases x with
    | inl v =>
      simp only [attachZ, Function.Embedding.coeFn_mk, Sum.inl.injEq, exists_eq_right,
        SimpleGraph.mem_neighborFinset]
      split_ifs <;> simp
    | inr i =>
      simp only [attachZ, Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false,
        false_or]
      split_ifs with h <;> simp [h]
  have hdisj : Disjoint ((G.neighborFinset u).map ⟨Sum.inl, Sum.inl_injective⟩)
      (if u ∈ A then ({Sum.inr 0} : Finset (V ⊕ Fin 4)) else ∅) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hx1
    split_ifs at hx2 with h <;> simp at hx2
  rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_map]
  split_ifs <;> simp

lemma attachZ_degree_inr_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    (attachZ G A).degree (Sum.inr 0) = A.card + 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have heq : (attachZ G A).neighborFinset (Sum.inr 0) =
      A.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ {Sum.inr 1, Sum.inr 2} := by
    ext x
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_map]
    cases x with
    | inl v => simp [attachZ]
    | inr i => fin_cases i <;> simp [attachZ]
  have hdisj : Disjoint (A.map ⟨Sum.inl, Sum.inl_injective⟩)
      ({Sum.inr 1, Sum.inr 2} : Finset (V ⊕ Fin 4)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hx1
    simp at hx2
  rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_map,
    Finset.card_pair (by simp)]

lemma attachZ_degree_inr_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    (attachZ G A).degree (Sum.inr 1) = 3 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have heq : (attachZ G A).neighborFinset (Sum.inr 1) = {Sum.inr 0, Sum.inr 2, Sum.inr 3} := by
    ext x
    rw [SimpleGraph.mem_neighborFinset]
    cases x with
    | inl v => simp [attachZ]
    | inr i => fin_cases i <;> simp [attachZ]
  rw [heq]
  simp

lemma attachZ_degree_inr_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    (attachZ G A).degree (Sum.inr 2) = 3 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have heq : (attachZ G A).neighborFinset (Sum.inr 2) = {Sum.inr 0, Sum.inr 1, Sum.inr 3} := by
    ext x
    rw [SimpleGraph.mem_neighborFinset]
    cases x with
    | inl v => simp [attachZ]
    | inr i => fin_cases i <;> simp [attachZ]
  rw [heq]
  simp

lemma attachZ_degree_inr_three {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    (attachZ G A).degree (Sum.inr 3) = 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have heq : (attachZ G A).neighborFinset (Sum.inr 3) = {Sum.inr 1, Sum.inr 2} := by
    ext x
    rw [SimpleGraph.mem_neighborFinset]
    cases x with
    | inl v => simp [attachZ]
    | inr i => fin_cases i <;> simp [attachZ]
  rw [heq, Finset.card_pair (by simp)]

/-- Every TDS of `attachZ G A` contains at least 2 vertices of `Z`. -/
lemma attachZ_tds_right_card_ge_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A : Finset V} {D : Finset (V ⊕ Fin 4)}
    (hD : IsTotalDominatingSet (attachZ G A) D) :
    2 ≤ (D.filter fun x => x.isRight = true).card := by
  have ⟨hge2, _⟩ := normalize_tds_diamond_gadget
    (H := attachZ G A)
    (z₀ := Sum.inr 0) (z₁ := Sum.inr 1) (z₂ := Sum.inr 2) (z₃ := Sum.inr 3)
    (by simp [attachZ]) (by simp [attachZ]) (by simp [attachZ])
    (by simp [attachZ]) (by simp [attachZ]) (by simp [attachZ])
    (fun w hw => by cases w with | inl _ => simp [attachZ] at hw | inr j => fin_cases j <;> simp)
    (fun w hw => by cases w with | inl _ => simp [attachZ] at hw | inr j => fin_cases j <;> simp)
    (fun w hw => by cases w with | inl _ => simp [attachZ] at hw | inr j => fin_cases j <;> simp [attachZ] at hw ⊢)
    hD
  have heq : D ∩ ({Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3} : Finset (V ⊕ Fin 4)) =
      D.filter fun x => x.isRight = true := by
    ext x
    cases x with
    | inl v => simp
    | inr i => fin_cases i <;> simp
  rwa [heq] at hge2

/-- **Henning–Yeo Observation 3 (TDS normalization form):**
Any TDS `D` of `attachZ G A` normalizes to a TDS `D'` with `D'.card ≤ D.card`,
`D' ∩ Z = {Sum.inr 0, Sum.inr 1}` (so `Sum.inr 0` totally dominates every `a ∈ A`),
and `D' ∩ V = D ∩ V` unchanged. -/
lemma attachZ_normalize_tds {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A : Finset V} {D : Finset (V ⊕ Fin 4)}
    (hD : IsTotalDominatingSet (attachZ G A) D) :
    ∃ D' : Finset (V ⊕ Fin 4),
      IsTotalDominatingSet (attachZ G A) D' ∧
      D'.card ≤ D.card ∧
      (∀ i : Fin 4, Sum.inr i ∈ D' ↔ i = 0 ∨ i = 1) ∧
      (∀ v : V, Sum.inl v ∈ D' ↔ Sum.inl v ∈ D) := by
  obtain ⟨_, D', htds', hcard', hinter, hout⟩ := normalize_tds_diamond_gadget
    (H := attachZ G A)
    (z₀ := Sum.inr 0) (z₁ := Sum.inr 1) (z₂ := Sum.inr 2) (z₃ := Sum.inr 3)
    (by simp [attachZ]) (by simp [attachZ]) (by simp [attachZ])
    (by simp [attachZ]) (by simp [attachZ]) (by simp [attachZ])
    (fun w hw => by cases w with | inl _ => simp [attachZ] at hw | inr j => fin_cases j <;> simp)
    (fun w hw => by cases w with | inl _ => simp [attachZ] at hw | inr j => fin_cases j <;> simp)
    (fun w hw => by cases w with | inl _ => simp [attachZ] at hw | inr j => fin_cases j <;> simp [attachZ] at hw ⊢)
    hD
  refine ⟨D', htds', hcard', ?_, ?_⟩
  · intro i
    have hiZ : (Sum.inr i : V ⊕ Fin 4) ∈
        ({Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3} : Finset (V ⊕ Fin 4)) := by
      fin_cases i <;> simp
    have hmem : Sum.inr i ∈ D' ↔
        Sum.inr i ∈ D' ∩ ({Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3} : Finset (V ⊕ Fin 4)) := by
      simp [hiZ]
    rw [hmem, hinter]
    fin_cases i <;> simp
  · intro v
    exact hout (Sum.inl v) (by simp)

/-- **Henning–Yeo Observation 3 (minimum TDS form):**
There exists a `γ_t(G + Z)`-set `D` containing `{Sum.inr 0, Sum.inr 1}` and no other vertices of `Z`
(so `Sum.inr 0` totally dominates every `a ∈ A`). -/
lemma attachZ_exists_min_tds {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A : Finset V}
    (hiso : HasNoIsolated (attachZ G A)) :
    ∃ D : Finset (V ⊕ Fin 4),
      D.card = totalDominationNumber (attachZ G A) ∧
      IsTotalDominatingSet (attachZ G A) D ∧
      (∀ i : Fin 4, Sum.inr i ∈ D ↔ i = 0 ∨ i = 1) := by
  obtain ⟨D₀, hcard₀, hD₀⟩ := exists_totalDominationNumber_card_eq hiso
  obtain ⟨D, hD, hcard, hright, _⟩ := attachZ_normalize_tds hD₀
  have hge : totalDominationNumber (attachZ G A) ≤ D.card := totalDominationNumber_le hD
  exact ⟨D, by omega, hD, hright⟩
