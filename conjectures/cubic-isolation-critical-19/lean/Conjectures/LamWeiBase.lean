import Conjectures.TotalDomination
import Conjectures.HypergraphTransversal
import Mathlib.Order.Lattice.Nat

set_option autoImplicit false

open SimpleGraph

/-!
# Lam–Wei (2007) Theorem 3 — Core Infrastructure, Claims 1–3, and Reduction Engine
-/

/-! ## 1. Core Predicates and Basic Degree / Graph-Surgery Helpers -/

/-- Lam–Wei Condition (1): minimum degree ≥ 2 and no vertex of degree 2 has two
distinct neighbors of degree 2. -/
def IsLamWei {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  (∀ v : V, 2 ≤ G.degree v) ∧
  (∀ v : V, G.degree v = 2 →
    ∀ u w : V, G.Adj v u → G.Adj v w → G.degree u = 2 → G.degree w = 2 → u = w)

/-- Edge-minimality under `IsLamWei`: deleting any single edge breaks `IsLamWei`. -/
def IsEdgeMinimal {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ u v : V, G.Adj u v → ¬ IsLamWei (G.deleteEdges {s(u, v)})

/-- `S₂(G)` is an independent set: no two degree-2 vertices are adjacent. -/
def IsIndepS2 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ u v : V, G.Adj u v → G.degree u = 2 → G.degree v ≠ 2

/-- Statement of Lam–Wei Lemma 6 (passed as hypothesis to `lam_wei_of_lemma6`). -/
abbrev LWLemma6 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (∀ v : Fin n, 2 ≤ G.degree v) →
    (∀ v : Fin n, G.degree v = 2 →
      ∀ u w : Fin n, G.Adj v u → G.Adj v w → G.degree u = 2 → G.degree w = 2 → u = w) →
    (∀ u v : Fin n, G.Adj u v →
      ¬ ((∀ w : Fin n, 2 ≤ (G.deleteEdges {s(u, v)}).degree w) ∧
         (∀ w : Fin n, (G.deleteEdges {s(u, v)}).degree w = 2 →
           ∀ a b : Fin n, (G.deleteEdges {s(u, v)}).Adj w a → (G.deleteEdges {s(u, v)}).Adj w b →
             (G.deleteEdges {s(u, v)}).degree a = 2 → (G.deleteEdges {s(u, v)}).degree b = 2 → a = b))) →
    (∃ x₁ x₂ : Fin n, G.Adj x₁ x₂ ∧ G.degree x₁ = 2 ∧ G.degree x₂ = 2) →
    ∃ (Q : Finset (Fin n)) (G' : SimpleGraph {v : Fin n // v ∉ Q}) (_ : DecidableRel G'.Adj),
      Q.Nonempty ∧
      (∀ v, 2 ≤ G'.degree v) ∧
      (∀ v, G'.degree v = 2 →
        ∀ u w, G'.Adj v u → G'.Adj v w → G'.degree u = 2 → G'.degree w = 2 → u = w) ∧
      2 * totalDominationNumber G ≤ 2 * totalDominationNumber G' + Q.card

/-- Strong induction hypothesis on `n`: every Lam–Wei graph on `Fin m` (`m < n`)
satisfies `2 * γ_t(H) ≤ m`. -/
abbrev LWIndHyp (n : ℕ) : Prop :=
  ∀ m : ℕ, m < n → ∀ (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
    IsLamWei H → 2 * totalDominationNumber H ≤ m

lemma isLamWei_iso {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (e : G ≃g H) (hG : IsLamWei G) : IsLamWei H := by
  have hdeg : ∀ v : V, H.degree (e v) = G.degree v := fun v => e.degree_eq v
  refine ⟨fun w => ?_, fun w hw u v hwu hwv hu hv => ?_⟩
  · have := hG.1 (e.symm w)
    rw [← hdeg (e.symm w), e.apply_symm_apply] at this
    exact this
  · have hw' : G.degree (e.symm w) = 2 := by
      have := hdeg (e.symm w); rw [e.apply_symm_apply] at this; omega
    have hu' : G.degree (e.symm u) = 2 := by
      have := hdeg (e.symm u); rw [e.apply_symm_apply] at this; omega
    have hv' : G.degree (e.symm v) = 2 := by
      have := hdeg (e.symm v); rw [e.apply_symm_apply] at this; omega
    have hwu' : G.Adj (e.symm w) (e.symm u) := e.symm.map_rel_iff.mpr hwu
    have hwv' : G.Adj (e.symm w) (e.symm v) := e.symm.map_rel_iff.mpr hwv
    have heq := hG.2 (e.symm w) hw' (e.symm u) (e.symm v) hwu' hwv' hu' hv'
    exact e.symm.injective heq

/-- Transfer `LWIndHyp n` to any finite type `W` with `Fintype.card W < n`. -/
lemma lw_of_indHyp_type {n : ℕ} (ih : LWIndHyp n)
    {W : Type*} [Fintype W] [DecidableEq W]
    (G' : SimpleGraph W) [DecidableRel G'.Adj]
    (hlt : Fintype.card W < n) (hLW : IsLamWei G') :
    2 * totalDominationNumber G' ≤ Fintype.card W := by
  let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let H : SimpleGraph (Fin (Fintype.card W)) := G'.map e.toEmbedding
  let _ : DecidableRel H.Adj := fun a b =>
    decidable_of_iff (G'.Adj (e.symm a) (e.symm b)) (by
      simp only [H, SimpleGraph.map_adj, Equiv.toEmbedding_apply]
      constructor
      · intro h; exact ⟨e.symm a, e.symm b, h, e.apply_symm_apply a, e.apply_symm_apply b⟩
      · rintro ⟨x, y, hxy, rfl, rfl⟩; simpa using hxy)
  let iso : G' ≃g H :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        simp only [H, SimpleGraph.map_adj, Equiv.toEmbedding_apply]
        constructor
        · rintro ⟨x, y, hxy, hx, hy⟩
          rw [← e.injective hx, ← e.injective hy]; exact hxy
        · intro h; exact ⟨a, b, h, rfl, rfl⟩ }
  have hLW_H : IsLamWei H := isLamWei_iso iso hLW
  have htd : totalDominationNumber G' = totalDominationNumber H :=
    totalDominationNumber_iso iso
  rw [htd]
  exact ih (Fintype.card W) hlt H hLW_H

/-- Degree helper: if `G.degree v = 2` and `G.Adj v u`, there is a unique other neighbor `w`. -/
lemma exists_other_neighbor_of_deg2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v u : V}
    (hd : G.degree v = 2) (hvu : G.Adj v u) :
    ∃ w : V, w ≠ u ∧ G.Adj v w ∧ ∀ x : V, G.Adj v x ↔ x = u ∨ x = w := by
  have hu : u ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v u).mpr hvu
  have hcard : (G.neighborFinset v).card = 2 := by
    rwa [SimpleGraph.card_neighborFinset_eq_degree]
  have hcard' : ((G.neighborFinset v).erase u).card = 1 := by
    rw [Finset.card_erase_of_mem hu, hcard]
  obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hcard'
  have hw_mem : w ∈ (G.neighborFinset v).erase u := by rw [hw_eq]; exact Finset.mem_singleton_self w
  have hwu : w ≠ u := (Finset.mem_erase.mp hw_mem).1
  have hvw : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).mp (Finset.mem_erase.mp hw_mem).2
  refine ⟨w, hwu, hvw, fun x => ?_⟩
  constructor
  · intro hvx
    by_cases hxu : x = u
    · exact Or.inl hxu
    · right
      have hx_er : x ∈ (G.neighborFinset v).erase u :=
        Finset.mem_erase.mpr ⟨hxu, (SimpleGraph.mem_neighborFinset G v x).mpr hvx⟩
      rw [hw_eq, Finset.mem_singleton] at hx_er
      exact hx_er
  · rintro (rfl | rfl)
    · exact hvu
    · exact hvw

/-- Degree helper: if `G.degree v = 2`, there exist distinct `u, w` forming its exact neighborhood. -/
lemma exists_two_neighbors_of_deg2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} (hd : G.degree v = 2) :
    ∃ u w : V, u ≠ w ∧ G.Adj v u ∧ G.Adj v w ∧ ∀ x : V, G.Adj v x ↔ x = u ∨ x = w := by
  have hpos : 0 < (G.neighborFinset v).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
  have hvu : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).mp hu
  obtain ⟨w, hwu, hvw, hiff⟩ := exists_other_neighbor_of_deg2 hd hvu
  exact ⟨u, w, hwu.symm, hvu, hvw, hiff⟩

/-- Degree helper: if `G.degree v = 3`, `G.Adj v u`, `G.Adj v w`, `u ≠ w`, there is a unique
third neighbor `z`. -/
lemma exists_third_neighbor_of_deg3 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v u w : V}
    (hd : G.degree v = 3) (hvu : G.Adj v u) (hvw : G.Adj v w) (huw : u ≠ w) :
    ∃ z : V, z ≠ u ∧ z ≠ w ∧ G.Adj v z ∧
      ∀ x : V, G.Adj v x ↔ x = u ∨ x = w ∨ x = z := by
  have hu : u ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v u).mpr hvu
  have hw : w ∈ (G.neighborFinset v).erase u :=
    Finset.mem_erase.mpr ⟨huw.symm, (SimpleGraph.mem_neighborFinset G v w).mpr hvw⟩
  have hcard : (G.neighborFinset v).card = 3 := by
    rwa [SimpleGraph.card_neighborFinset_eq_degree]
  have hcard1 : ((G.neighborFinset v).erase u).card = 2 := by
    rw [Finset.card_erase_of_mem hu, hcard]
  have hcard2 : (((G.neighborFinset v).erase u).erase w).card = 1 := by
    rw [Finset.card_erase_of_mem hw, hcard1]
  obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hcard2
  have hz_mem : z ∈ ((G.neighborFinset v).erase u).erase w := by
    rw [hz_eq]; exact Finset.mem_singleton_self z
  have hzw : z ≠ w := (Finset.mem_erase.mp hz_mem).1
  have hzu : z ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hz_mem).2).1
  have hvz : G.Adj v z :=
    (SimpleGraph.mem_neighborFinset G v z).mp (Finset.mem_erase.mp (Finset.mem_erase.mp hz_mem).2).2
  refine ⟨z, hzu, hzw, hvz, fun x => ?_⟩
  constructor
  · intro hvx
    by_cases hxu : x = u
    · exact Or.inl hxu
    · by_cases hxw : x = w
      · exact Or.inr (Or.inl hxw)
      · right; right
        have hx2 : x ∈ ((G.neighborFinset v).erase u).erase w :=
          Finset.mem_erase.mpr ⟨hxw, Finset.mem_erase.mpr
            ⟨hxu, (SimpleGraph.mem_neighborFinset G v x).mpr hvx⟩⟩
        rw [hz_eq, Finset.mem_singleton] at hx2
        exact hx2
  · rintro (rfl | rfl | rfl)
    · exact hvu
    · exact hvw
    · exact hvz

/-- Degree helper: if `G.degree v = 3` and `G.Adj v u`, there exist two distinct other neighbors. -/
lemma exists_two_other_of_deg3 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v u : V}
    (hd : G.degree v = 3) (hvu : G.Adj v u) :
    ∃ a b : V, a ≠ b ∧ a ≠ u ∧ b ≠ u ∧ G.Adj v a ∧ G.Adj v b ∧
      ∀ x : V, G.Adj v x ↔ x = u ∨ x = a ∨ x = b := by
  have hu : u ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v u).mpr hvu
  have hcard : ((G.neighborFinset v).erase u).card = 2 := by
    rw [Finset.card_erase_of_mem hu, SimpleGraph.card_neighborFinset_eq_degree, hd]
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < ((G.neighborFinset v).erase u).card)
  have hau : a ≠ u := (Finset.mem_erase.mp ha).1
  have hva : G.Adj v a := (SimpleGraph.mem_neighborFinset G v a).mp (Finset.mem_erase.mp ha).2
  obtain ⟨b, hbu, hba, hvb, hiff⟩ := exists_third_neighbor_of_deg3 hd hvu hva hau.symm
  exact ⟨a, b, hba.symm, hau, hbu, hva, hvb, hiff⟩

/-- Degree helper: if `G.degree v = 4`, `G.Adj v u`, `G.Adj v w`, `u ≠ w`, there exist
two distinct outside neighbors `a, b`. -/
lemma exists_two_outside_of_deg4 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v u w : V}
    (hd : G.degree v = 4) (hvu : G.Adj v u) (hvw : G.Adj v w) (huw : u ≠ w) :
    ∃ a b : V, a ≠ b ∧ a ≠ u ∧ a ≠ w ∧ b ≠ u ∧ b ≠ w ∧ G.Adj v a ∧ G.Adj v b ∧
      ∀ x : V, G.Adj v x ↔ x = u ∨ x = w ∨ x = a ∨ x = b := by
  have hu : u ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v u).mpr hvu
  have hw : w ∈ (G.neighborFinset v).erase u :=
    Finset.mem_erase.mpr ⟨huw.symm, (SimpleGraph.mem_neighborFinset G v w).mpr hvw⟩
  have hcard2 : (((G.neighborFinset v).erase u).erase w).card = 2 := by
    rw [Finset.card_erase_of_mem hw, Finset.card_erase_of_mem hu,
      SimpleGraph.card_neighborFinset_eq_degree, hd]
  obtain ⟨a, ha⟩ := Finset.card_pos.mp
    (by omega : 0 < (((G.neighborFinset v).erase u).erase w).card)
  have haw : a ≠ w := (Finset.mem_erase.mp ha).1
  have hau : a ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
  have hva : G.Adj v a :=
    (SimpleGraph.mem_neighborFinset G v a).mp (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).2
  have hcard3 : ((((G.neighborFinset v).erase u).erase w).erase a).card = 1 := by
    rw [Finset.card_erase_of_mem ha, hcard2]
  obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hcard3
  have hb : b ∈ (((G.neighborFinset v).erase u).erase w).erase a := by
    rw [hb_eq]; exact Finset.mem_singleton_self b
  have hba : b ≠ a := (Finset.mem_erase.mp hb).1
  have hbw : b ≠ w := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
  have hbu : b ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).2).1
  have hvb : G.Adj v b :=
    (SimpleGraph.mem_neighborFinset G v b).mp
      (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).2).2
  refine ⟨a, b, hba.symm, hau, haw, hbu, hbw, hva, hvb, fun x => ?_⟩
  constructor
  · intro hvx
    by_cases hxu : x = u; · exact Or.inl hxu
    by_cases hxw : x = w; · exact Or.inr (Or.inl hxw)
    by_cases hxa : x = a; · exact Or.inr (Or.inr (Or.inl hxa))
    right; right; right
    have hx3 : x ∈ (((G.neighborFinset v).erase u).erase w).erase a :=
      Finset.mem_erase.mpr ⟨hxa, Finset.mem_erase.mpr ⟨hxw, Finset.mem_erase.mpr
        ⟨hxu, (SimpleGraph.mem_neighborFinset G v x).mpr hvx⟩⟩⟩
    rw [hb_eq, Finset.mem_singleton] at hx3
    exact hx3
  · rintro (rfl | rfl | rfl | rfl) <;> assumption

/-- Degree of any vertex after deleting a single edge `s(u, v)`. -/
lemma degree_deleteEdges_singleton {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) (w : V) :
    (G.deleteEdges {s(u, v)}).degree w =
      if w = u ∨ w = v then G.degree w - 1 else G.degree w := by
  have hne : u ≠ v := huv.ne
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases hw : w = u ∨ w = v
  · rw [if_pos hw]
    rcases hw with rfl | rfl
    · have hnf : (G.deleteEdges {s(w, v)}).neighborFinset w = (G.neighborFinset w).erase v := by
        ext x
        simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj,
          Set.mem_singleton_iff, Finset.mem_erase, Sym2.eq_iff]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨fun hxv => h2 (by simp [hxv]), h1⟩
        · rintro ⟨hxv, h1⟩
          refine ⟨h1, ?_⟩
          rintro (⟨_, h⟩ | ⟨h, _⟩)
          · exact hxv h
          · exact hne h
      rw [hnf, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G w v).mpr huv)]
    · have hnf : (G.deleteEdges {s(u, w)}).neighborFinset w = (G.neighborFinset w).erase u := by
        ext x
        simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj,
          Set.mem_singleton_iff, Finset.mem_erase, Sym2.eq_iff]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨fun hxu => h2 (by simp [hxu]), h1⟩
        · rintro ⟨hxu, h1⟩
          refine ⟨h1, ?_⟩
          rintro (⟨h, _⟩ | ⟨_, h⟩)
          · exact hne h.symm
          · exact hxu h
      rw [hnf, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G w u).mpr huv.symm)]
  · rw [if_neg hw]
    push Not at hw
    have hnf : (G.deleteEdges {s(u, v)}).neighborFinset w = G.neighborFinset w := by
      ext x
      simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj,
        Set.mem_singleton_iff, Sym2.eq_iff]
      constructor
      · exact fun h => h.1
      · intro h
        refine ⟨h, ?_⟩
        rintro (⟨h1, _⟩ | ⟨h2, _⟩)
        · exact hw.1 h1
        · exact hw.2 h2
    rw [hnf]

/-- Helper: `deleteEdges {s(u, v)}` strictly decreases `edgeFinset.card` when `G.Adj u v`. -/
lemma card_edgeFinset_deleteEdges_lt {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) :
    (G.deleteEdges {s(u, v)}).edgeFinset.card < G.edgeFinset.card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  constructor
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he ⊢
    exact SimpleGraph.edgeSet_mono (SimpleGraph.deleteEdges_le _) he
  · intro heq
    have hmem : s(u, v) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr huv
    rw [← heq, SimpleGraph.mem_edgeFinset] at hmem
    simp [SimpleGraph.deleteEdges] at hmem

/-- Helper: compute `G'.degree v` by comparing `G'.neighborFinset v` with an explicit finset. -/
lemma degree_eq_card_of_adj_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} {S : Finset V}
    (h : ∀ x : V, G.Adj v x ↔ x ∈ S) : G.degree v = S.card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext x
  rw [SimpleGraph.mem_neighborFinset, h]

/-! ## 2. Core Reduction Engine (Lemma 2(iv), Block / DomBlock / AttachX / AttachZ, `P₂` Closure) -/

/-- **Lam–Wei Lemma 2(iv):** If `v₁ ≠ v₂` have `N_{G₁}(v₁) = N_{G₁}(v₂) = {w}` and `G' = G₁ + v₁v₂`,
then `totalDominationNumber G₁ ≤ totalDominationNumber G'`. -/
lemma lamWei_lemma2_iv {V : Type*} [Fintype V] [DecidableEq V]
    {G₁ G' : SimpleGraph V}
    {v₁ v₂ w : V} (hne : v₁ ≠ v₂)
    (hN1 : ∀ x : V, G₁.Adj v₁ x ↔ x = w)
    (hN2 : ∀ x : V, G₁.Adj v₂ x ↔ x = w)
    (hG'_adj : ∀ a b : V, G'.Adj a b ↔ G₁.Adj a b ∨ (a = v₁ ∧ b = v₂) ∨ (a = v₂ ∧ b = v₁))
    (hiso' : HasNoIsolated G') :
    totalDominationNumber G₁ ≤ totalDominationNumber G' := by
  obtain ⟨T, hTcard, hT⟩ := exists_totalDominationNumber_card_eq hiso'
  have h1w : G₁.Adj v₁ w := (hN1 w).mpr rfl
  have h2w : G₁.Adj v₂ w := (hN2 w).mpr rfl
  have hvw1 : v₁ ≠ w := h1w.ne
  have hvw2 : v₂ ≠ w := h2w.ne
  -- Case split on whether w ∈ T
  by_cases hwT : w ∈ T
  · -- T itself is a TDS of G₁!
    have hT1 : IsTotalDominatingSet G₁ T := by
      intro x
      by_cases hx1 : x = v₁
      · subst hx1; exact ⟨w, hwT, h1w.symm⟩
      by_cases hx2 : x = v₂
      · subst hx2; exact ⟨w, hwT, h2w.symm⟩
      obtain ⟨t, htT, htx⟩ := hT x
      rcases (hG'_adj t x).mp htx with h1 | ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact ⟨t, htT, h1⟩
      · exact (hx2 rfl).elim
      · exact (hx1 rfl).elim
    calc totalDominationNumber G₁ ≤ T.card := totalDominationNumber_le hT1
      _ = totalDominationNumber G' := hTcard
  · -- w ∉ T: since v₁ is dominated in G' by T and N_{G'}(v₁) = {w, v₂}, we must have v₂ ∈ T,
    -- and similarly v₁ ∈ T! Replace v₂ by w!
    have hv2T : v₂ ∈ T := by
      obtain ⟨t, htT, ht1⟩ := hT v₁
      rcases (hG'_adj t v₁).mp ht1 with h1 | ⟨_, h⟩ | ⟨rfl, _⟩
      · have htw : t = w := (hN1 t).mp h1.symm
        subst htw; exact (hwT htT).elim
      · exact (hne h).elim
      · exact htT
    have hv1T : v₁ ∈ T := by
      obtain ⟨t, htT, ht2⟩ := hT v₂
      rcases (hG'_adj t v₂).mp ht2 with h1 | ⟨rfl, _⟩ | ⟨_, h⟩
      · have htw : t = w := (hN2 t).mp h1.symm
        subst htw; exact (hwT htT).elim
      · exact htT
      · exact (hne h.symm).elim
    let T₁ : Finset V := insert w (T.erase v₂)
    have hT1_card : T₁.card ≤ T.card := by
      have hpos : 1 ≤ T.card := Finset.one_le_card.mpr ⟨v₂, hv2T⟩
      calc T₁.card ≤ (T.erase v₂).card + 1 := Finset.card_insert_le _ _
        _ = T.card := by rw [Finset.card_erase_of_mem hv2T]; omega
    have hwT₁ : w ∈ T₁ := Finset.mem_insert_self w _
    have hv1T₁ : v₁ ∈ T₁ := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hv1T⟩)
    have hT1 : IsTotalDominatingSet G₁ T₁ := by
      intro x
      by_cases hx1 : x = v₁
      · subst hx1; exact ⟨w, hwT₁, h1w.symm⟩
      by_cases hx2 : x = v₂
      · subst hx2; exact ⟨w, hwT₁, h2w.symm⟩
      by_cases hxw : x = w
      · subst hxw; exact ⟨v₁, hv1T₁, h1w⟩
      obtain ⟨t, htT, htx⟩ := hT x
      rcases (hG'_adj t x).mp htx with h1 | ⟨_, rfl⟩ | ⟨_, rfl⟩
      · have htv2 : t ≠ v₂ := by
          intro h; subst h; exact hxw ((hN2 x).mp h1)
        exact ⟨t, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨htv2, htT⟩), h1⟩
      · exact (hx2 rfl).elim
      · exact (hx1 rfl).elim
    calc totalDominationNumber G₁ ≤ T₁.card := totalDominationNumber_le hT1
      _ ≤ T.card := hT1_card
      _ = totalDominationNumber G' := hTcard

/-- **General block reduction:** if every TDS `T'` of `G'` on `{v // v ∉ Q}` extends to a TDS
of `G` by adding at most `k` vertices, then `γ_t(G) ≤ γ_t(G') + k`. -/
lemma totalDominationNumber_le_of_blockReduction {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {Q : Finset V} {k : ℕ}
    {G' : SimpleGraph {v : V // v ∉ Q}} (hiso' : HasNoIsolated G')
    (hext : ∀ T' : Finset {v : V // v ∉ Q}, IsTotalDominatingSet G' T' →
      ∃ D₀ : Finset V, D₀.card ≤ k ∧
        IsTotalDominatingSet G (T'.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ D₀)) :
    totalDominationNumber G ≤ totalDominationNumber G' + k := by
  obtain ⟨T', hT'card, hT'⟩ := exists_totalDominationNumber_card_eq hiso'
  obtain ⟨D₀, hD₀card, htds⟩ := hext T' hT'
  calc totalDominationNumber G
      ≤ (T'.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ D₀).card := totalDominationNumber_le htds
    _ ≤ (T'.map ⟨Subtype.val, Subtype.val_injective⟩).card + D₀.card := Finset.card_union_le _ _
    _ ≤ T'.card + k := by rw [Finset.card_map]; exact Nat.add_le_add_left hD₀card _
    _ = totalDominationNumber G' + k := by rw [hT'card]

/-- **DomBlock reduction:** if `D₀` of size `≤ k` dominates every `q ∈ Q` and both endpoints
of every new edge of `G'` (not in `G`), then `γ_t(G) ≤ γ_t(G') + k`. -/
lemma totalDominationNumber_le_of_domBlock {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {Q D₀ : Finset V} {k : ℕ}
    {G' : SimpleGraph {v : V // v ∉ Q}} (hiso' : HasNoIsolated G')
    (hD₀card : D₀.card ≤ k)
    (hdomQ : ∀ q ∈ Q, ∃ d ∈ D₀, G.Adj d q)
    (hnew : ∀ a b : {v : V // v ∉ Q}, G'.Adj a b →
      G.Adj a.1 b.1 ∨ ∃ d ∈ D₀, G.Adj d b.1) :
    totalDominationNumber G ≤ totalDominationNumber G' + k := by
  apply totalDominationNumber_le_of_blockReduction hiso'
  intro T' hT'
  refine ⟨D₀, hD₀card, fun v => ?_⟩
  by_cases hv : v ∈ Q
  · obtain ⟨d, hd, hadj⟩ := hdomQ v hv
    exact ⟨d, Finset.mem_union_right _ hd, hadj⟩
  · obtain ⟨u, hu, hadj'⟩ := hT' ⟨v, hv⟩
    rcases hnew u ⟨v, hv⟩ hadj' with hG | ⟨d, hd, hadj⟩
    · exact ⟨u.1, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨u, hu, rfl⟩), hG⟩
    · exact ⟨d, Finset.mem_union_right _ hd, hadj⟩

/-- **`attachZ` reduction:** given `Q`, `A : Finset {v // v ∉ Q}`, and `D₀` of size `≤ k`
dominating every `q ∈ Q` and every `a ∈ A`, and `H = attachZ G_sub A` (where `G_sub` has
only edges of `G` or edges whose second endpoint is dominated by `D₀`),
`γ_t(G) ≤ γ_t(H) - 2 + k`, i.e., `totalDominationNumber G + 2 ≤ totalDominationNumber H + k`. -/
lemma totalDominationNumber_le_of_attachZ {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {Q D₀ : Finset V} {k : ℕ}
    {G_sub : SimpleGraph {v : V // v ∉ Q}} {A : Finset {v : V // v ∉ Q}}
    (hisoH : HasNoIsolated (attachZ G_sub A))
    (hD₀card : D₀.card ≤ k)
    (hdomQ : ∀ q ∈ Q, ∃ d ∈ D₀, G.Adj d q)
    (hdomA : ∀ a ∈ A, ∃ d ∈ D₀, G.Adj d a.1)
    (hsub : ∀ a b : {v : V // v ∉ Q}, G_sub.Adj a b →
      G.Adj a.1 b.1 ∨ ∃ d ∈ D₀, G.Adj d b.1) :
    totalDominationNumber G + 2 ≤ totalDominationNumber (attachZ G_sub A) + k := by
  obtain ⟨D, hDcard, hD, hright⟩ := attachZ_exists_min_tds hisoH
  let D_L : Finset {v : V // v ∉ Q} :=
    Finset.univ.filter (fun x => Sum.inl x ∈ D)
  have hD_split : D_L.card + 2 ≤ D.card := by
    have hmap_sub : D_L.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ {Sum.inr 0, Sum.inr 1} ⊆ D := by
      intro x hx
      rcases Finset.mem_union.mp hx with h1 | h2
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp h1
        exact (Finset.mem_filter.mp hu).2
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
        rcases h2 with rfl | rfl
        · exact (hright 0).mpr (Or.inl rfl)
        · exact (hright 1).mpr (Or.inr rfl)
    have hdisj : Disjoint (D_L.map ⟨Sum.inl, Sum.inl_injective⟩)
        ({Sum.inr 0, Sum.inr 1} : Finset ({v : V // v ∉ Q} ⊕ Fin 4)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hx1
      simp at hx2
    have hle := Finset.card_le_card hmap_sub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map,
      Finset.card_pair (by simp)] at hle
    exact hle
  let T : Finset V := D_L.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ D₀
  have hT_tds : IsTotalDominatingSet G T := by
    intro v
    by_cases hv : v ∈ Q
    · obtain ⟨d, hd, hadj⟩ := hdomQ v hv
      exact ⟨d, Finset.mem_union_right _ hd, hadj⟩
    · obtain ⟨w, hwD, hwadj⟩ := hD (Sum.inl ⟨v, hv⟩)
      cases w with
      | inl u =>
        have huL : u ∈ D_L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwD⟩
        rcases hsub u ⟨v, hv⟩ hwadj with hG | ⟨d, hd, hadj⟩
        · exact ⟨u.1, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨u, huL, rfl⟩), hG⟩
        · exact ⟨d, Finset.mem_union_right _ hd, hadj⟩
      | inr i =>
        have hvA : ⟨v, hv⟩ ∈ A := hwadj.1
        obtain ⟨d, hd, hadj⟩ := hdomA ⟨v, hv⟩ hvA
        exact ⟨d, Finset.mem_union_right _ hd, hadj⟩
  have hT_card : T.card ≤ D_L.card + k := by
    calc T.card ≤ (D_L.map ⟨Subtype.val, Subtype.val_injective⟩).card + D₀.card :=
          Finset.card_union_le _ _
      _ ≤ D_L.card + k := by rw [Finset.card_map]; exact Nat.add_le_add_left hD₀card _
  have htd := totalDominationNumber_le hT_tds
  omega

/-- **`attachX` reduction:** given `Q`, nonempty `A : Finset {v // v ∉ Q}`, and for each `a ∈ A`
a set `D₀` of size `≤ k` such that `D₀ ∪ {a.1}` dominates every `q ∈ Q` and `D₀` dominates every
`a' ∈ A` (and second endpoints of any new edges in `G_sub`), we have
`totalDominationNumber G + 1 ≤ totalDominationNumber (attachX G_sub A) + k`. -/
lemma totalDominationNumber_le_of_attachX {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {Q : Finset V} {k : ℕ}
    {G_sub : SimpleGraph {v : V // v ∉ Q}} {A : Finset {v : V // v ∉ Q}}
    (hA : A.Nonempty) (hisoH : HasNoIsolated (attachX G_sub A))
    (hext : ∀ a ∈ A, ∃ D₀ : Finset V, D₀.card ≤ k ∧
      (∀ q ∈ Q, G.Adj a.1 q ∨ ∃ d ∈ D₀, G.Adj d q) ∧
      (∀ a' ∈ A, ∃ d ∈ D₀, G.Adj d a'.1) ∧
      (∀ x y : {v : V // v ∉ Q}, G_sub.Adj x y →
        G.Adj x.1 y.1 ∨ ∃ d ∈ D₀, G.Adj d y.1)) :
    totalDominationNumber G + 1 ≤ totalDominationNumber (attachX G_sub A) + k := by
  obtain ⟨D, hDcard, hD, hright, ⟨a, haA, haD⟩⟩ := attachX_exists_min_tds hA hisoH
  obtain ⟨D₀, hD₀card, hdomQ, hdomA, hsub⟩ := hext a haA
  let D_L : Finset {v : V // v ∉ Q} :=
    Finset.univ.filter (fun x => Sum.inl x ∈ D)
  have haL : a ∈ D_L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, haD⟩
  have hD_split : D_L.card + 1 ≤ D.card := by
    have hmap_sub : D_L.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ {Sum.inr 0} ⊆ D := by
      intro x hx
      rcases Finset.mem_union.mp hx with h1 | h2
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp h1
        exact (Finset.mem_filter.mp hu).2
      · rw [Finset.mem_singleton] at h2; subst h2
        exact (hright 0).mpr rfl
    have hdisj : Disjoint (D_L.map ⟨Sum.inl, Sum.inl_injective⟩)
        ({Sum.inr 0} : Finset ({v : V // v ∉ Q} ⊕ Fin 3)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hx1
      simp at hx2
    have hle := Finset.card_le_card hmap_sub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_singleton] at hle
    exact hle
  let T : Finset V := D_L.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ D₀
  have hT_tds : IsTotalDominatingSet G T := by
    intro v
    by_cases hv : v ∈ Q
    · rcases hdomQ v hv with haq | ⟨d, hd, hadj⟩
      · exact ⟨a.1, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨a, haL, rfl⟩), haq⟩
      · exact ⟨d, Finset.mem_union_right _ hd, hadj⟩
    · obtain ⟨w, hwD, hwadj⟩ := hD (Sum.inl ⟨v, hv⟩)
      cases w with
      | inl u =>
        have huL : u ∈ D_L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwD⟩
        rcases hsub u ⟨v, hv⟩ hwadj with hG | ⟨d, hd, hadj⟩
        · exact ⟨u.1, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨u, huL, rfl⟩), hG⟩
        · exact ⟨d, Finset.mem_union_right _ hd, hadj⟩
      | inr i =>
        have hvA : ⟨v, hv⟩ ∈ A := hwadj.1
        obtain ⟨d, hd, hadj⟩ := hdomA ⟨v, hv⟩ hvA
        exact ⟨d, Finset.mem_union_right _ hd, hadj⟩
  have hT_card : T.card ≤ D_L.card + k := by
    calc T.card ≤ (D_L.map ⟨Subtype.val, Subtype.val_injective⟩).card + D₀.card :=
          Finset.card_union_le _ _
      _ ≤ D_L.card + k := by rw [Finset.card_map]; exact Nat.add_le_add_left hD₀card _
  have htd := totalDominationNumber_le hT_tds
  omega

/-- **Closure when `H` on `Fin n` has a `P₂` in `S₂(H)`:** inner induction on `edgeFinset.card`
combined with `hL6` and `LWIndHyp n`. -/
lemma theorem_of_has_P2 (hL6 : LWLemma6) {n : ℕ} (ih : LWIndHyp n)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hLW : IsLamWei H)
    (hP2 : ∃ x₁ x₂ : Fin n, H.Adj x₁ x₂ ∧ H.degree x₁ = 2 ∧ H.degree x₂ = 2) :
    2 * totalDominationNumber H ≤ n := by
  suffices h : ∀ m : ℕ, ∀ (K : SimpleGraph (Fin n)) [DecidableRel K.Adj],
      K.edgeFinset.card = m → IsLamWei K →
      (∃ x₁ x₂ : Fin n, K.Adj x₁ x₂ ∧ K.degree x₁ = 2 ∧ K.degree x₂ = 2) →
      2 * totalDominationNumber K ≤ n by
    exact h H.edgeFinset.card H rfl hLW hP2
  intro m
  induction m using Nat.strong_induction_on with
  | h m ihm =>
    intro K _ hcard hLWK ⟨x₁, x₂, hx12, hdx1, hdx2⟩
    by_cases hminK : IsEdgeMinimal K
    · -- Edge-minimal: apply hL6!
      obtain ⟨Q, K', hdec', hQne, hmin', hnoP3', htd⟩ :=
        hL6 n K hLWK.1 hLWK.2 hminK ⟨x₁, x₂, hx12, hdx1, hdx2⟩
      have hcard_sub : Fintype.card {v : Fin n // v ∉ Q} = n - Q.card := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
      have hlt : Fintype.card {v : Fin n // v ∉ Q} < n := by
        have hpos : 0 < Q.card := Finset.card_pos.mpr hQne
        have hle : Q.card ≤ n := by
          simpa using Finset.card_le_univ Q
        omega
      have hIH := lw_of_indHyp_type ih K' hlt ⟨hmin', hnoP3'⟩
      have hleQ : Q.card ≤ n := by simpa using Finset.card_le_univ Q
      omega
    · -- Removable edge e = s(u, v) exists!
      unfold IsEdgeMinimal at hminK
      push Not at hminK
      obtain ⟨u, v, huv, hLW_del⟩ := hminK
      let K₁ := K.deleteEdges {s(u, v)}
      have hlt : K₁.edgeFinset.card < m := by
        rw [← hcard]; exact card_edgeFinset_deleteEdges_lt huv
      -- Neither u nor v can be x₁ or x₂ because deleting an incident edge would drop degree to 1!
      have hne1 : x₁ ≠ u ∧ x₁ ≠ v := by
        constructor <;> intro h
        · have hd1 := degree_deleteEdges_singleton huv x₁
          rw [if_pos (Or.inl h), hdx1] at hd1
          have := hLW_del.1 x₁; omega
        · have hd1 := degree_deleteEdges_singleton huv x₁
          rw [if_pos (Or.inr h), hdx1] at hd1
          have := hLW_del.1 x₁; omega
      have hne2 : x₂ ≠ u ∧ x₂ ≠ v := by
        constructor <;> intro h
        · have hd2 := degree_deleteEdges_singleton huv x₂
          rw [if_pos (Or.inl h), hdx2] at hd2
          have := hLW_del.1 x₂; omega
        · have hd2 := degree_deleteEdges_singleton huv x₂
          rw [if_pos (Or.inr h), hdx2] at hd2
          have := hLW_del.1 x₂; omega
      have hx12' : K₁.Adj x₁ x₂ := by
        simp only [K₁, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
        refine ⟨hx12, ?_⟩
        rintro (⟨h, _⟩ | ⟨h, _⟩)
        · exact hne1.1 h
        · exact hne1.2 h
      have hdx1' : K₁.degree x₁ = 2 := by
        have := degree_deleteEdges_singleton huv x₁
        rw [if_neg (by tauto), hdx1] at this; exact this
      have hdx2' : K₁.degree x₂ = 2 := by
        have := degree_deleteEdges_singleton huv x₂
        rw [if_neg (by tauto), hdx2] at this; exact this
      have hanti : totalDominationNumber K ≤ totalDominationNumber K₁ :=
        totalDominationNumber_anti (SimpleGraph.deleteEdges_le _)
          (hasNoIsolated_of_two_le_degree hLW_del.1)
      have hrec := ihm K₁.edgeFinset.card hlt K₁ rfl hLW_del ⟨x₁, x₂, hx12', hdx1', hdx2'⟩
      omega

/-- Close by `blockReduction` + `LWIndHyp n`. -/
lemma close_by_block {n : ℕ} (ih : LWIndHyp n)
    {G : SimpleGraph (Fin n)} {Q : Finset (Fin n)} {k : ℕ}
    (G' : SimpleGraph {v : Fin n // v ∉ Q}) [DecidableRel G'.Adj]
    (hQne : Q.Nonempty) (hLW' : IsLamWei G')
    (h2k : 2 * k ≤ Q.card)
    (htd : totalDominationNumber G ≤ totalDominationNumber G' + k) :
    2 * totalDominationNumber G ≤ n := by
  have hcard_sub : Fintype.card {v : Fin n // v ∉ Q} = n - Q.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  have hleQ : Q.card ≤ n := by simpa using Finset.card_le_univ Q
  have hlt : Fintype.card {v : Fin n // v ∉ Q} < n := by
    have hpos : 0 < Q.card := Finset.card_pos.mpr hQne; omega
  have hIH := lw_of_indHyp_type ih G' hlt hLW'
  omega

/-- Close by `attachZ` + `LWIndHyp n` (requires `5 ≤ Q.card` and `2 * k ≤ Q.card`). -/
lemma close_by_attachZ {n : ℕ} (ih : LWIndHyp n)
    {G : SimpleGraph (Fin n)} {Q D₀ : Finset (Fin n)} {k : ℕ}
    (G_sub : SimpleGraph {v : Fin n // v ∉ Q}) [DecidableRel G_sub.Adj]
    (A : Finset {v : Fin n // v ∉ Q})
    (hQ5 : 5 ≤ Q.card) (h2k : 2 * k ≤ Q.card)
    (hLW' : IsLamWei (attachZ G_sub A))
    (hD₀card : D₀.card ≤ k)
    (hdomQ : ∀ q ∈ Q, ∃ d ∈ D₀, G.Adj d q)
    (hdomA : ∀ a ∈ A, ∃ d ∈ D₀, G.Adj d a.1)
    (hsub : ∀ a b : {v : Fin n // v ∉ Q}, G_sub.Adj a b →
      G.Adj a.1 b.1 ∨ ∃ d ∈ D₀, G.Adj d b.1) :
    2 * totalDominationNumber G ≤ n := by
  have hcardH : Fintype.card ({v : Fin n // v ∉ Q} ⊕ Fin 4) = n - Q.card + 4 := by
    rw [Fintype.card_sum, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe]
  have hleQ : Q.card ≤ n := by simpa using Finset.card_le_univ Q
  have hlt : Fintype.card ({v : Fin n // v ∉ Q} ⊕ Fin 4) < n := by omega
  have hIH := lw_of_indHyp_type ih (attachZ G_sub A) hlt hLW'
  have htd := totalDominationNumber_le_of_attachZ
    (hasNoIsolated_of_two_le_degree hLW'.1) hD₀card hdomQ hdomA hsub
  omega

/-- Close by `attachX` + `LWIndHyp n` (requires `4 ≤ Q.card` and `2 * k + 1 ≤ Q.card`). -/
lemma close_by_attachX {n : ℕ} (ih : LWIndHyp n)
    {G : SimpleGraph (Fin n)} {Q : Finset (Fin n)} {k : ℕ}
    (G_sub : SimpleGraph {v : Fin n // v ∉ Q}) [DecidableRel G_sub.Adj]
    (A : Finset {v : Fin n // v ∉ Q})
    (hA : A.Nonempty) (hQ4 : 4 ≤ Q.card) (h2k : 2 * k + 1 ≤ Q.card)
    (hLW' : IsLamWei (attachX G_sub A))
    (hext : ∀ a ∈ A, ∃ D₀ : Finset (Fin n), D₀.card ≤ k ∧
      (∀ q ∈ Q, G.Adj a.1 q ∨ ∃ d ∈ D₀, G.Adj d q) ∧
      (∀ a' ∈ A, ∃ d ∈ D₀, G.Adj d a'.1) ∧
      (∀ x y : {v : Fin n // v ∉ Q}, G_sub.Adj x y →
        G.Adj x.1 y.1 ∨ ∃ d ∈ D₀, G.Adj d y.1)) :
    2 * totalDominationNumber G ≤ n := by
  have hcardH : Fintype.card ({v : Fin n // v ∉ Q} ⊕ Fin 3) = n - Q.card + 3 := by
    rw [Fintype.card_sum, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe]
  have hleQ : Q.card ≤ n := by simpa using Finset.card_le_univ Q
  have hlt : Fintype.card ({v : Fin n // v ∉ Q} ⊕ Fin 3) < n := by omega
  have hIH := lw_of_indHyp_type ih (attachX G_sub A) hlt hLW'
  have htd := totalDominationNumber_le_of_attachX hA
    (hasNoIsolated_of_two_le_degree hLW'.1) hext
  omega

/-- Instant `IsLamWei` checker for `attachZ G_sub A`: since `inr 0` has degree `|A| + 2`,
`inr 1, 2` have degree 3, and `inr 3` has degree 2 with neighbors `inr 1, 2`, it suffices
to verify `IsLamWei` on the `Sum.inl` side (with `inr 0` having degree ≥ 3 when `A.Nonempty`). -/
lemma isLamWei_attachZ_of_inl {W : Type*} [Fintype W] [DecidableEq W]
    {G_sub : SimpleGraph W} [DecidableRel G_sub.Adj] {A : Finset W} (hA : A.Nonempty)
    (hmin_inl : ∀ v : W, 2 ≤ G_sub.degree v + if v ∈ A then 1 else 0)
    (hnoP3_inl : ∀ v : W, G_sub.degree v + (if v ∈ A then 1 else 0) = 2 →
      ∀ u w : W, G_sub.Adj v u → G_sub.Adj v w →
        G_sub.degree u + (if u ∈ A then 1 else 0) = 2 →
        G_sub.degree w + (if w ∈ A then 1 else 0) = 2 → u = w) :
    IsLamWei (attachZ G_sub A) := by
  have hApos : 1 ≤ A.card := Finset.card_pos.mpr hA
  have hdeg0 : (attachZ G_sub A).degree (Sum.inr 0) = A.card + 2 := attachZ_degree_inr_zero G_sub A
  have hdeg1 : (attachZ G_sub A).degree (Sum.inr 1) = 3 := attachZ_degree_inr_one G_sub A
  have hdeg2 : (attachZ G_sub A).degree (Sum.inr 2) = 3 := attachZ_degree_inr_two G_sub A
  have hdeg3 : (attachZ G_sub A).degree (Sum.inr 3) = 2 := attachZ_degree_inr_three G_sub A
  refine ⟨fun x => ?_, fun x hx u w hxu hxw hu hw => ?_⟩
  · cases x with
    | inl v => rw [attachZ_degree_inl]; exact hmin_inl v
    | inr i => fin_cases i <;> simp [hdeg0, hdeg1, hdeg2, hdeg3]
  · cases x with
    | inl v =>
      rw [attachZ_degree_inl] at hx
      cases u with
      | inr i =>
        have hi0 : i = 0 := hxu.2
        subst hi0; omega
      | inl u =>
        cases w with
        | inr j =>
          have hj0 : j = 0 := hxw.2
          subst hj0; omega
        | inl w =>
          rw [attachZ_degree_inl] at hu hw
          exact congrArg Sum.inl (hnoP3_inl v hx u w hxu hxw hu hw)
    | inr i =>
      fin_cases i
      · change (attachZ G_sub A).degree (Sum.inr 0) = 2 at hx; omega
      · change (attachZ G_sub A).degree (Sum.inr 1) = 2 at hx; omega
      · change (attachZ G_sub A).degree (Sum.inr 2) = 2 at hx; omega
      · cases u with
        | inl _ => simp [attachZ] at hxu
        | inr j =>
          fin_cases j
          · simp [attachZ] at hxu
          · change (attachZ G_sub A).degree (Sum.inr 1) = 2 at hu; omega
          · change (attachZ G_sub A).degree (Sum.inr 2) = 2 at hu; omega
          · simp [attachZ] at hxu

/-- Instant `IsLamWei` checker for `attachX G_sub A` (`A.Nonempty`). -/
lemma isLamWei_attachX_of_inl {W : Type*} [Fintype W] [DecidableEq W]
    {G_sub : SimpleGraph W} [DecidableRel G_sub.Adj] {A : Finset W} (hA : A.Nonempty)
    (hmin_inl : ∀ v : W, 2 ≤ G_sub.degree v + if v ∈ A then 1 else 0)
    (hnoP3_inl : ∀ v : W, G_sub.degree v + (if v ∈ A then 1 else 0) = 2 →
      ∀ u w : W, G_sub.Adj v u → G_sub.Adj v w →
        G_sub.degree u + (if u ∈ A then 1 else 0) = 2 →
        G_sub.degree w + (if w ∈ A then 1 else 0) = 2 → u = w) :
    IsLamWei (attachX G_sub A) := by
  have hApos : 1 ≤ A.card := Finset.card_pos.mpr hA
  have hdeg0 : (attachX G_sub A).degree (Sum.inr 0) = A.card + 2 := attachX_degree_inr_zero G_sub A
  have hdeg1 : (attachX G_sub A).degree (Sum.inr 1) = 2 := attachX_degree_inr_one G_sub A
  have hdeg2 : (attachX G_sub A).degree (Sum.inr 2) = 2 := attachX_degree_inr_two G_sub A
  refine ⟨fun x => ?_, fun x hx u w hxu hxw hu hw => ?_⟩
  · cases x with
    | inl v => rw [attachX_degree_inl]; exact hmin_inl v
    | inr i => fin_cases i <;> simp [hdeg0, hdeg1, hdeg2]
  · cases x with
    | inl v =>
      rw [attachX_degree_inl] at hx
      cases u with
      | inr i =>
        have hi0 : i = 0 := hxu.2
        subst hi0; omega
      | inl u =>
        cases w with
        | inr j =>
          have hj0 : j = 0 := hxw.2
          subst hj0; omega
        | inl w =>
          rw [attachX_degree_inl] at hu hw
          exact congrArg Sum.inl (hnoP3_inl v hx u w hxu hxw hu hw)
    | inr i =>
      fin_cases i
      · change (attachX G_sub A).degree (Sum.inr 0) = 2 at hx; omega
      · cases u with
        | inl _ => simp [attachX] at hxu
        | inr j =>
          cases w with
          | inl _ => simp [attachX] at hxw
          | inr k =>
            fin_cases j
            · change (attachX G_sub A).degree (Sum.inr 0) = 2 at hu; omega
            · simp [attachX] at hxu
            · fin_cases k
              · change (attachX G_sub A).degree (Sum.inr 0) = 2 at hw; omega
              · simp [attachX] at hxw
              · rfl
      · cases u with
        | inl _ => simp [attachX] at hxu
        | inr j =>
          cases w with
          | inl _ => simp [attachX] at hxw
          | inr k =>
            fin_cases j
            · change (attachX G_sub A).degree (Sum.inr 0) = 2 at hu; omega
            · fin_cases k
              · change (attachX G_sub A).degree (Sum.inr 0) = 2 at hw; omega
              · rfl
              · simp [attachX] at hxw
            · simp [attachX] at hxu

/-- **Fast `IsLamWei` checker for local surgery:**
Given `G` with `δ(G) ≥ 2` and `IsIndepS2 G`, and a graph `G'` on `W = {v : V // v ∉ Q}`
such that outside a finite set `S : Finset W`, degrees match `G` and adjacencies to vertices
outside `S` are old edges of `G`. Then to prove `IsLamWei G'`, it suffices to check:
1. Every `v ∈ S` has `2 ≤ G'.degree v` and at most one degree-2 neighbor in `G'`.
2. No `v ∉ S` with `G.degree v.1 = 2` has two distinct degree-2 neighbors in `S`. -/
lemma isLamWei_of_preserved_outside {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hminG : ∀ v : V, 2 ≤ G.degree v) (hindG : IsIndepS2 G)
    {Q : Finset V} {G' : SimpleGraph {v : V // v ∉ Q}} [DecidableRel G'.Adj]
    (S : Finset {v : V // v ∉ Q})
    (hdeg_out : ∀ v : {v : V // v ∉ Q}, v ∉ S → G'.degree v = G.degree v.1)
    (hadj_out : ∀ v u : {v : V // v ∉ Q}, v ∉ S → u ∉ S → G'.Adj v u → G.Adj v.1 u.1)
    (hminS : ∀ v ∈ S, 2 ≤ G'.degree v)
    (hnoP3_S : ∀ v ∈ S, G'.degree v = 2 →
      ∀ u w, G'.Adj v u → G'.Adj v w → G'.degree u = 2 → G'.degree w = 2 → u = w)
    (hnoP3_out : ∀ v : {v : V // v ∉ Q}, v ∉ S → G.degree v.1 = 2 →
      ∀ u ∈ S, ∀ w ∈ S, G'.Adj v u → G'.Adj v w →
        G'.degree u = 2 → G'.degree w = 2 → u = w) :
    IsLamWei G' := by
  refine ⟨fun v => ?_, fun v hv u w hvu hvw hu hw => ?_⟩
  · by_cases hvS : v ∈ S
    · exact hminS v hvS
    · rw [hdeg_out v hvS]; exact hminG v.1
  · by_cases hvS : v ∈ S
    · exact hnoP3_S v hvS hv u w hvu hvw hu hw
    · have hvG : G.degree v.1 = 2 := by rw [← hdeg_out v hvS]; exact hv
      have huS : u ∈ S := by
        by_contra huS
        have huG : G.degree u.1 = 2 := by rw [← hdeg_out u huS]; exact hu
        exact hindG v.1 u.1 (hadj_out v u hvS huS hvu) hvG huG
      have hwS : w ∈ S := by
        by_contra hwS
        have hwG : G.degree w.1 = 2 := by rw [← hdeg_out w hwS]; exact hw
        exact hindG v.1 w.1 (hadj_out v w hvS hwS hvw) hvG hwG
      exact hnoP3_out v hvS hvG u huS w hwS hvu hvw hu hw

/-! ## 3. Reductions to Connected, Edge-Minimal, `S₂ ≠ ∅`, `S₂` Independent -/

/-- If `∀ v, 3 ≤ G.degree v`, then `2 * γ_t(G) ≤ Fintype.card V` via Thomassé–Yeo. -/
lemma close_of_minDegree_ge_three {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (h3 : ∀ v : V, 3 ≤ G.degree v) :
    2 * totalDominationNumber G ≤ Fintype.card V := by
  obtain ⟨T, hT, hcard⟩ := exists_tds_card_le_half_of_minDegree_ge_three G h3
  have hle : totalDominationNumber G ≤ T.card := totalDominationNumber_le hT
  omega

/-- If `G` on `Fin n` is disconnected (and `n > 0`), apply `LWIndHyp n` to each component. -/
lemma close_of_disconnected {n : ℕ} (ih : LWIndHyp n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hLW : IsLamWei G) (hdisc : ¬ G.Connected) (hn : 0 < n) :
    2 * totalDominationNumber G ≤ n := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hnot_pre : ¬ G.Preconnected := fun hp => hdisc ⟨hp⟩
  have hlt_comp : ∀ c : G.ConnectedComponent, Fintype.card c.supp < n := by
    intro c
    have hne : ∃ v : Fin n, G.connectedComponentMk v ≠ c := by
      by_contra hall
      push Not at hall
      apply hnot_pre
      intro u v
      exact SimpleGraph.ConnectedComponent.exact ((hall u).trans (hall v).symm)
    obtain ⟨v₀, hv₀⟩ := hne
    have hlt_card : (compVerts G c).card < (Finset.univ : Finset (Fin n)).card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.subset_univ _, fun heq => ?_⟩
      have : v₀ ∈ compVerts G c := by rw [heq]; exact Finset.mem_univ v₀
      exact hv₀ ((mem_compVerts G c v₀).mp this)
    rw [← card_compVerts_eq_card_supp G c]
    simpa [Fintype.card_fin] using hlt_card
  have hdeg_comp : ∀ (c : G.ConnectedComponent) (v : c.supp),
      (G.induce c.supp).degree v = G.degree v.1 := by
    intro c v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hmap : ((G.induce c.supp).neighborFinset v).map ⟨Subtype.val, Subtype.val_injective⟩ =
        G.neighborFinset v.1 := by
      ext x
      simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨u, hu, rfl⟩; exact hu
      · intro hvx
        have hxc : x ∈ c.supp := by
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
          have hv2 : G.connectedComponentMk v.1 = c :=
            (SimpleGraph.ConnectedComponent.mem_supp_iff c v.1).mp v.2
          rw [← hv2]
          exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Reachable.symm hvx.reachable)
        exact ⟨⟨x, hxc⟩, hvx, rfl⟩
    rw [← hmap, Finset.card_map]
  have hLW_comp : ∀ c : G.ConnectedComponent, IsLamWei (G.induce c.supp) := by
    intro c
    refine ⟨fun v => ?_, fun v hv u w hvu hvw hu hw => ?_⟩
    · rw [hdeg_comp c v]; exact hLW.1 v.1
    · rw [hdeg_comp c v] at hv
      rw [hdeg_comp c u] at hu
      rw [hdeg_comp c w] at hw
      exact Subtype.ext (hLW.2 v.1 hv u.1 w.1 hvu hvw hu hw)
  have hres := totalDominationNumber_sum_components (hasNoIsolated_of_two_le_degree hLW.1)
    (fun _ => 0) (fun c => by
      simpa using lw_of_indHyp_type ih (G.induce c.supp) (hlt_comp c) (hLW_comp c))
  simpa [Fintype.card_fin] using hres

/-! ## 4. Claim 1 (Edge-Minimality) and Claim 3 (Lemma 2(iv) Bridge) -/

/-- **Lam–Wei Claim 1:** In an edge-minimal Lam–Wei graph with `S₂` independent, for every
edge `u v` with `d(u) ≥ 3` and `d(v) ≥ 3`, one of the following holds:
1. `d(u) = 3` and `∀ w, G.Adj u w → w ≠ v → G.degree w = 2`;
2. `d(v) = 3` and `∀ w, G.Adj v w → w ≠ u → G.degree w = 2`;
3. `d(u) = 3 ∧ d(v) = 3 ∧ ∃ w, G.Adj u w ∧ G.Adj v w ∧ G.degree w = 2`. -/
lemma claim1 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hLW : IsLamWei G) (hmin : IsEdgeMinimal G) (hind : IsIndepS2 G)
    {u v : V} (huv : G.Adj u v) (hdu : 3 ≤ G.degree u) (hdv : 3 ≤ G.degree v) :
    (G.degree u = 3 ∧ ∀ w, G.Adj u w → w ≠ v → G.degree w = 2) ∨
    (G.degree v = 3 ∧ ∀ w, G.Adj v w → w ≠ u → G.degree w = 2) ∨
    (G.degree u = 3 ∧ G.degree v = 3 ∧ ∃ w, G.Adj u w ∧ G.Adj v w ∧ G.degree w = 2) := by
  by_contra hfail
  push Not at hfail
  obtain ⟨h1, h2, h3⟩ := hfail
  let G' := G.deleteEdges {s(u, v)}
  apply hmin u v huv
  have hdeg : ∀ x, G'.degree x = if x = u ∨ x = v then G.degree x - 1 else G.degree x :=
    degree_deleteEdges_singleton huv
  have hne : u ≠ v := huv.ne
  have hnot_adj_uv : ¬ G'.Adj u v := by
    simp [G', SimpleGraph.deleteEdges_adj]
  refine ⟨fun x => ?_, fun x hx a b hxa hxb ha hb => ?_⟩
  · rw [hdeg x]; split_ifs with h
    · rcases h with rfl | rfl <;> omega
    · exact hLW.1 x
  · have hxaG : G.Adj x a := hxa.1
    have hxbG : G.Adj x b := hxb.1
    -- Any vertex of degree 2 in G' is either u (if d(u)=3), v (if d(v)=3), or in S₂(G)
    have hdeg2_iff : ∀ y, G'.degree y = 2 →
        (y = u ∧ G.degree u = 3) ∨ (y = v ∧ G.degree v = 3) ∨ (y ≠ u ∧ y ≠ v ∧ G.degree y = 2) := by
      intro y hy
      rw [hdeg y] at hy
      split_ifs at hy with h
      · rcases h with hyu | hyv
        · rw [hyu] at hy; exact Or.inl ⟨hyu, by omega⟩
        · rw [hyv] at hy; exact Or.inr (Or.inl ⟨hyv, by omega⟩)
      · push Not at h
        exact Or.inr (Or.inr ⟨h.1, h.2, hy⟩)
    rcases hdeg2_iff x hx with ⟨hxu, hdu3⟩ | ⟨hxv, hdv3⟩ | ⟨hxu, hxv, hdx2⟩
    · subst x
      have hav : a ≠ v := fun h => hnot_adj_uv (h ▸ hxa)
      have hbv : b ≠ v := fun h => hnot_adj_uv (h ▸ hxb)
      have hau : a ≠ u := hxaG.ne.symm
      have hbu : b ≠ u := hxbG.ne.symm
      have ha2 : G.degree a = 2 := by
        rcases hdeg2_iff a ha with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, h⟩
        · exact (hau h).elim
        · exact (hav h).elim
        · exact h
      have hb2 : G.degree b = 2 := by
        rcases hdeg2_iff b hb with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, h⟩
        · exact (hbu h).elim
        · exact (hbv h).elim
        · exact h
      by_contra hab
      obtain ⟨w, hwu, hwv, hnot2⟩ := h1 hdu3
      obtain ⟨z, _, _, _, hiff⟩ := exists_third_neighbor_of_deg3 hdu3 huv hxaG hav.symm
      have hbz : b = z := by
        rcases (hiff b).mp hxbG with rfl | rfl | rfl
        · exact (hbv rfl).elim
        · exact (hab rfl).elim
        · rfl
      subst hbz
      rcases (hiff w).mp hwu with rfl | rfl | rfl
      · exact hwv rfl
      · exact hnot2 ha2
      · exact hnot2 hb2
    · subst x
      have hau : a ≠ u := fun h => hnot_adj_uv (h ▸ hxa).symm
      have hbu : b ≠ u := fun h => hnot_adj_uv (h ▸ hxb).symm
      have hav : a ≠ v := hxaG.ne.symm
      have hbv : b ≠ v := hxbG.ne.symm
      have ha2 : G.degree a = 2 := by
        rcases hdeg2_iff a ha with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, h⟩
        · exact (hau h).elim
        · exact (hav h).elim
        · exact h
      have hb2 : G.degree b = 2 := by
        rcases hdeg2_iff b hb with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, h⟩
        · exact (hbu h).elim
        · exact (hbv h).elim
        · exact h
      by_contra hab
      obtain ⟨w, hwv, hwu, hnot2⟩ := h2 hdv3
      obtain ⟨z, _, _, _, hiff⟩ := exists_third_neighbor_of_deg3 hdv3 huv.symm hxaG hau.symm
      have hbz : b = z := by
        rcases (hiff b).mp hxbG with rfl | rfl | rfl
        · exact (hbu rfl).elim
        · exact (hab rfl).elim
        · rfl
      subst hbz
      rcases (hiff w).mp hwv with rfl | rfl | rfl
      · exact hwu rfl
      · exact hnot2 ha2
      · exact hnot2 hb2
    · -- x ∈ S₂(G): by IsIndepS2 G, any neighbor of x in S₂(G') must be u or v!
      have ha_uv : (a = u ∧ G.degree u = 3) ∨ (a = v ∧ G.degree v = 3) := by
        rcases hdeg2_iff a ha with h | h | ⟨_, _, ha2⟩
        · exact Or.inl h
        · exact Or.inr h
        · exact (hind x a hxaG hdx2 ha2).elim
      have hb_uv : (b = u ∧ G.degree u = 3) ∨ (b = v ∧ G.degree v = 3) := by
        rcases hdeg2_iff b hb with h | h | ⟨_, _, hb2⟩
        · exact Or.inl h
        · exact Or.inr h
        · exact (hind x b hxbG hdx2 hb2).elim
      rcases ha_uv with ⟨hau, hdu3⟩ | ⟨hav, hdv3⟩ <;> rcases hb_uv with ⟨hbu, hdu3'⟩ | ⟨hbv, hdv3'⟩
      · exact hau.trans hbu.symm
      · subst hau; subst hbv; exact (h3 hdu3 hdv3' x hxaG.symm hxbG.symm hdx2).elim
      · subst hav; subst hbu; exact (h3 hdu3' hdv3 x hxbG.symm hxaG.symm hdx2).elim
      · exact hav.trans hbv.symm

/-- Corollary of Claim 1 when `d(u) ≥ 4` and `d(v) ≥ 3`: `d(v) = 3` and `N(v) \ {u} ⊆ S₂`. -/
lemma claim1_of_deg_ge4 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hLW : IsLamWei G) (hmin : IsEdgeMinimal G) (hind : IsIndepS2 G)
    {u v : V} (huv : G.Adj u v) (hdu : 4 ≤ G.degree u) (hdv : 3 ≤ G.degree v) :
    G.degree v = 3 ∧ ∀ w, G.Adj v w → w ≠ u → G.degree w = 2 := by
  rcases claim1 hLW hmin hind huv (by omega) hdv with ⟨h, _⟩ | h | ⟨h, _, _⟩
  · omega
  · exact h
  · omega

/-- Corollary of Claim 1 when `G` is triangle-free (or `N(u) ∩ N(v) ∩ S₂ = ∅`). -/
lemma claim1_no_common_S2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hLW : IsLamWei G) (hmin : IsEdgeMinimal G) (hind : IsIndepS2 G)
    {u v : V} (huv : G.Adj u v) (hdu : 3 ≤ G.degree u) (hdv : 3 ≤ G.degree v)
    (hno : ∀ w, G.Adj u w → G.Adj v w → G.degree w ≠ 2) :
    (G.degree u = 3 ∧ ∀ w, G.Adj u w → w ≠ v → G.degree w = 2) ∨
    (G.degree v = 3 ∧ ∀ w, G.Adj v w → w ≠ u → G.degree w = 2) := by
  rcases claim1 hLW hmin hind huv hdu hdv with h | h | ⟨_, _, w, huw, hvw, hw2⟩
  · exact Or.inl h
  · exact Or.inr h
  · exact (hno w huw hvw hw2).elim

/-- Graph surgery for Claim 3: `G' = (G - {v₁y₁, v₂y₂}) + v₁v₂`. -/
def claim3Graph {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (v₁ v₂ y₁ y₂ : V) : SimpleGraph V :=
  (G.deleteEdges {s(v₁, y₁), s(v₂, y₂)}) ⊔ SimpleGraph.fromEdgeSet {s(v₁, v₂)}

instance instDecidableRelClaim3Graph {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v₁ v₂ y₁ y₂ : V) :
    DecidableRel (claim3Graph G v₁ v₂ y₁ y₂).Adj := by
  intro a b
  unfold claim3Graph
  simp only [SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj, SimpleGraph.fromEdgeSet_adj,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  infer_instance

/-- **Lam–Wei Claim 3 (general form, `y₁ ≠ y₂`):**
Let `v₁ ≠ v₂ ∈ S₂(G)` share neighbor `w`, with other neighbors `y₁ ≠ y₂`.
Then EITHER `2 * totalDominationNumber G ≤ n` (via Lemma 2(iv) + `theorem_of_has_P2`),
OR `claim3Graph G v₁ v₂ y₁ y₂` fails `IsLamWei`, which forces one of:
1. `d(y₁) = 3 ∧ ∀ z, G.Adj y₁ z → z ≠ v₁ → G.degree z = 2`;
2. `d(y₂) = 3 ∧ ∀ z, G.Adj y₂ z → z ≠ v₂ → G.degree z = 2`;
3. `d(y₁) = 3 ∧ d(y₂) = 3 ∧ ∃ z, G.Adj y₁ z ∧ G.Adj y₂ z ∧ G.degree z = 2`;
4. `d(y₁) = 3 ∧ d(y₂) = 3 ∧ G.Adj y₁ y₂ ∧
   ((∃ z, G.Adj y₁ z ∧ z ≠ v₁ ∧ G.degree z = 2) ∨ (∃ z, G.Adj y₂ z ∧ z ≠ v₂ ∧ G.degree z = 2))`. -/
lemma claim3 (hL6 : LWLemma6) {n : ℕ} (ih : LWIndHyp n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hLW : IsLamWei G) (hind : IsIndepS2 G)
    {v₁ v₂ w y₁ y₂ : Fin n}
    (hv12 : v₁ ≠ v₂) (hy12 : y₁ ≠ y₂)
    (hd1 : G.degree v₁ = 2) (hd2 : G.degree v₂ = 2)
    (hN1 : ∀ x, G.Adj v₁ x ↔ x = w ∨ x = y₁)
    (hN2 : ∀ x, G.Adj v₂ x ↔ x = w ∨ x = y₂) :
    2 * totalDominationNumber G ≤ n ∨
    (G.degree y₁ = 3 ∧ ∀ z, G.Adj y₁ z → z ≠ v₁ → G.degree z = 2) ∨
    (G.degree y₂ = 3 ∧ ∀ z, G.Adj y₂ z → z ≠ v₂ → G.degree z = 2) ∨
    (G.degree y₁ = 3 ∧ G.degree y₂ = 3 ∧ ∃ z, G.Adj y₁ z ∧ G.Adj y₂ z ∧ G.degree z = 2) ∨
    (G.degree y₁ = 3 ∧ G.degree y₂ = 3 ∧ G.Adj y₁ y₂ ∧
      ((∃ z, G.Adj y₁ z ∧ z ≠ v₁ ∧ G.degree z = 2) ∨
       (∃ z, G.Adj y₂ z ∧ z ≠ v₂ ∧ G.degree z = 2))) := by
  have hv1w : G.Adj v₁ w := (hN1 w).mpr (Or.inl rfl)
  have hv1y1 : G.Adj v₁ y₁ := (hN1 y₁).mpr (Or.inr rfl)
  have hv2w : G.Adj v₂ w := (hN2 w).mpr (Or.inl rfl)
  have hv2y2 : G.Adj v₂ y₂ := (hN2 y₂).mpr (Or.inr rfl)
  have hwy1 : w ≠ y₁ := by
    intro h; subst h
    have hnf : G.neighborFinset v₁ = {w} := by
      ext x; rw [SimpleGraph.mem_neighborFinset, hN1, Finset.mem_singleton]; tauto
    have := SimpleGraph.card_neighborFinset_eq_degree G v₁
    rw [hnf, Finset.card_singleton, hd1] at this; omega
  have hwy2 : w ≠ y₂ := by
    intro h; subst h
    have hnf : G.neighborFinset v₂ = {w} := by
      ext x; rw [SimpleGraph.mem_neighborFinset, hN2, Finset.mem_singleton]; tauto
    have := SimpleGraph.card_neighborFinset_eq_degree G v₂
    rw [hnf, Finset.card_singleton, hd2] at this; omega
  have hdy1_ge3 : 3 ≤ G.degree y₁ := by
    have := hLW.1 y₁; have := hind v₁ y₁ hv1y1 hd1; omega
  have hdy2_ge3 : 3 ≤ G.degree y₂ := by
    have := hLW.1 y₂; have := hind v₂ y₂ hv2y2 hd2; omega
  have hdw_ge3 : 3 ≤ G.degree w := by
    have := hLW.1 w; have := hind v₁ w hv1w hd1; omega
  have hv1_ne_y1 : v₁ ≠ y₁ := hv1y1.ne
  have hv2_ne_y2 : v₂ ≠ y₂ := hv2y2.ne
  have hv1_ne_y2 : v₁ ≠ y₂ := fun h => by subst h; omega
  have hv2_ne_y1 : v₂ ≠ y₁ := fun h => by subst h; omega
  let G₁ := G.deleteEdges {s(v₁, y₁), s(v₂, y₂)}
  let G' := claim3Graph G v₁ v₂ y₁ y₂
  -- Exact adjacency in G₁ and G'
  have hN1_G1 : ∀ x, G₁.Adj v₁ x ↔ x = w := by
    intro x
    simp only [G₁, SimpleGraph.deleteEdges_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
      Sym2.eq_iff, hN1]
    constructor
    · rintro ⟨rfl | rfl, hnot⟩
      · rfl
      · exact (hnot (by simp)).elim
    · rintro rfl
      refine ⟨Or.inl rfl, ?_⟩
      rintro ((⟨_, h⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩))
      · exact hwy1 h
      · exact hv1_ne_y1 h
      · exact hv12 h
      · exact hv1_ne_y2 h
  have hN2_G1 : ∀ x, G₁.Adj v₂ x ↔ x = w := by
    intro x
    simp only [G₁, SimpleGraph.deleteEdges_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
      Sym2.eq_iff, hN2]
    constructor
    · rintro ⟨rfl | rfl, hnot⟩
      · rfl
      · exact (hnot (by simp)).elim
    · rintro rfl
      refine ⟨Or.inl rfl, ?_⟩
      rintro ((⟨h, _⟩ | ⟨h, _⟩) | (⟨_, h⟩ | ⟨h, _⟩))
      · exact hv12.symm h
      · exact hv2_ne_y1 h
      · exact hwy2 h
      · exact hv2_ne_y2 h
  have hG'_adj : ∀ a b, G'.Adj a b ↔ G₁.Adj a b ∨ (a = v₁ ∧ b = v₂) ∨ (a = v₂ ∧ b = v₁) := by
    intro a b
    simp only [G', claim3Graph, G₁, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj,
      Set.mem_singleton_iff, Sym2.eq_iff]
    constructor
    · rintro (h | ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), _⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hv12⟩
      · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hv12.symm⟩
  -- Compute exact degrees in G'
  have hdeg_v1' : G'.degree v₁ = 2 := by
    have hcard : ({w, v₂} : Finset (Fin n)).card = 2 :=
      Finset.card_pair hv2w.ne.symm
    rw [← hcard]
    exact degree_eq_card_of_adj_iff (fun x => by
      rw [hG'_adj, hN1_G1, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | ⟨_, rfl⟩ | ⟨h, _⟩)
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (hv12 h).elim
      · rintro (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hdeg_v2' : G'.degree v₂ = 2 := by
    have hcard : ({w, v₁} : Finset (Fin n)).card = 2 :=
      Finset.card_pair hv1w.ne.symm
    rw [← hcard]
    exact degree_eq_card_of_adj_iff (fun x => by
      rw [hG'_adj, hN2_G1, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | ⟨h, _⟩ | ⟨_, rfl⟩)
        · exact Or.inl rfl
        · exact (hv12.symm h).elim
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩))
  have hdeg_y1' : G'.degree y₁ = G.degree y₁ - 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hnf : G'.neighborFinset y₁ = (G.neighborFinset y₁).erase v₁ := by
      ext x
      rw [SimpleGraph.mem_neighborFinset, hG'_adj, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      simp only [G₁, SimpleGraph.deleteEdges_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
        Sym2.eq_iff]
      constructor
      · rintro (⟨h1, hnot⟩ | ⟨h, _⟩ | ⟨h, _⟩)
        · exact ⟨fun hxv => hnot (by simp [hxv]), h1⟩
        · exact (hv1_ne_y1 h.symm).elim
        · exact (hv2_ne_y1 h.symm).elim
      · rintro ⟨hxv, h1⟩
        left
        refine ⟨h1, ?_⟩
        rintro ((⟨h, _⟩ | ⟨_, h⟩) | (⟨h, _⟩ | ⟨h, _⟩))
        · exact hv1_ne_y1 h.symm
        · exact hxv h
        · exact hv2_ne_y1 h.symm
        · exact hy12 h
    rw [hnf, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G y₁ v₁).mpr hv1y1.symm)]
  have hdeg_y2' : G'.degree y₂ = G.degree y₂ - 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hnf : G'.neighborFinset y₂ = (G.neighborFinset y₂).erase v₂ := by
      ext x
      rw [SimpleGraph.mem_neighborFinset, hG'_adj, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      simp only [G₁, SimpleGraph.deleteEdges_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
        Sym2.eq_iff]
      constructor
      · rintro (⟨h1, hnot⟩ | ⟨h, _⟩ | ⟨h, _⟩)
        · exact ⟨fun hxv => hnot (by simp [hxv]), h1⟩
        · exact (hv1_ne_y2 h.symm).elim
        · exact (hv2_ne_y2 h.symm).elim
      · rintro ⟨hxv, h1⟩
        left
        refine ⟨h1, ?_⟩
        rintro ((⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨_, h⟩))
        · exact hv1_ne_y2 h.symm
        · exact hy12.symm h
        · exact hv2_ne_y2 h.symm
        · exact hxv h
    rw [hnf, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G y₂ v₂).mpr hv2y2.symm)]
  have hdeg_other : ∀ x, x ≠ v₁ → x ≠ v₂ → x ≠ y₁ → x ≠ y₂ → G'.degree x = G.degree x := by
    intro x hx1 hx2 hxy1 hxy2
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext z
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset, hG'_adj]
    simp only [G₁, SimpleGraph.deleteEdges_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
      Sym2.eq_iff]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
      · exact h
      · exact (hx1 h).elim
      · exact (hx2 h).elim
    · intro h
      left
      refine ⟨h, ?_⟩
      rintro ((⟨h', _⟩ | ⟨h', _⟩) | (⟨h', _⟩ | ⟨h', _⟩))
      · exact hx1 h'
      · exact hxy1 h'
      · exact hx2 h'
      · exact hxy2 h'
  -- Now check if G' satisfies IsLamWei!
  by_cases hLW' : IsLamWei G'
  · left
    have htd1 : totalDominationNumber G ≤ totalDominationNumber G₁ :=
      totalDominationNumber_anti (SimpleGraph.deleteEdges_le _) (fun x => by
        by_cases hx1 : x = v₁
        · subst hx1; exact ⟨w, (hN1_G1 w).mpr rfl⟩
        by_cases hx2 : x = v₂
        · subst hx2; exact ⟨w, (hN2_G1 w).mpr rfl⟩
        obtain ⟨z, hz⟩ := hasNoIsolated_of_two_le_degree hLW'.1 x
        rcases (hG'_adj x z).mp hz with h | ⟨h, _⟩ | ⟨h, _⟩
        · exact ⟨z, h⟩
        · exact (hx1 h).elim
        · exact (hx2 h).elim)
    have htd2 : totalDominationNumber G₁ ≤ totalDominationNumber G' :=
      lamWei_lemma2_iv hv12 hN1_G1 hN2_G1 hG'_adj (hasNoIsolated_of_two_le_degree hLW'.1)
    have hP2 : ∃ a b : Fin n, G'.Adj a b ∧ G'.degree a = 2 ∧ G'.degree b = 2 :=
      ⟨v₁, v₂, (hG'_adj v₁ v₂).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)), hdeg_v1', hdeg_v2'⟩
    have hbound := theorem_of_has_P2 hL6 ih G' hLW' hP2
    omega
  · -- G' fails IsLamWei! First note δ(G') ≥ 2 ALWAYS holds.
    right
    have hmin' : ∀ x, 2 ≤ G'.degree x := by
      intro x
      by_cases hx1 : x = v₁; · rw [hx1, hdeg_v1']
      by_cases hx2 : x = v₂; · rw [hx2, hdeg_v2']
      by_cases hxy1 : x = y₁; · rw [hxy1, hdeg_y1']; omega
      by_cases hxy2 : x = y₂; · rw [hxy2, hdeg_y2']; omega
      rw [hdeg_other x hx1 hx2 hxy1 hxy2]; exact hLW.1 x
    have hfail : ¬ (∀ x, G'.degree x = 2 →
        ∀ a b, G'.Adj x a → G'.Adj x b → G'.degree a = 2 → G'.degree b = 2 → a = b) :=
      fun h => hLW' ⟨hmin', h⟩
    push Not at hfail
    obtain ⟨x, hx2, a, b, hxa, hxb, ha2, hb2, hab⟩ := hfail
    -- Characterize degree-2 vertices of G'
    have hdeg2_char : ∀ z, G'.degree z = 2 →
        z = v₁ ∨ z = v₂ ∨ (z = y₁ ∧ G.degree y₁ = 3) ∨ (z = y₂ ∧ G.degree y₂ = 3) ∨
        (z ≠ v₁ ∧ z ≠ v₂ ∧ z ≠ y₁ ∧ z ≠ y₂ ∧ G.degree z = 2) := by
      intro z hz
      by_cases h1 : z = v₁; · exact Or.inl h1
      by_cases h2 : z = v₂; · exact Or.inr (Or.inl h2)
      by_cases h3 : z = y₁
      · subst h3; rw [hdeg_y1'] at hz; exact Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))
      by_cases h4 : z = y₂
      · subst h4; rw [hdeg_y2'] at hz; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩)))
      rw [hdeg_other z h1 h2 h3 h4] at hz
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, h4, hz⟩)))
    have hdeg_w' : G'.degree w = G.degree w := by
      exact hdeg_other w hv1w.ne.symm hv2w.ne.symm hwy1 hwy2
    -- Helper: if z ∉ {v₁, v₂} and G'.Adj z t then G.Adj z t and t ∉ {v₁, v₂} (unless z = w)
    have hadj_to_G : ∀ z t, z ≠ v₁ → z ≠ v₂ → G'.Adj z t → G.Adj z t := by
      intro z t hz1 hz2 hzt
      rcases (hG'_adj z t).mp hzt with h | ⟨h, _⟩ | ⟨h, _⟩
      · exact h.1
      · exact (hz1 h).elim
      · exact (hz2 h).elim
    rcases hdeg2_char x hx2 with hxv1 | hxv2 | ⟨hxy1, hdy1⟩ | ⟨hxy2, hdy2⟩ | ⟨hx1, hx2', hxy1, hxy2, hdxG⟩
    · rw [hxv1] at hxa hxb
      have ha_eq : a = v₂ := by
        rcases (hG'_adj v₁ a).mp hxa with h | ⟨_, rfl⟩ | ⟨h, _⟩
        · have haw : a = w := (hN1_G1 a).mp h; rw [haw] at ha2; rw [hdeg_w'] at ha2; omega
        · rfl
        · exact (hv12 h).elim
      have hb_eq : b = v₂ := by
        rcases (hG'_adj v₁ b).mp hxb with h | ⟨_, rfl⟩ | ⟨h, _⟩
        · have hbw : b = w := (hN1_G1 b).mp h; rw [hbw] at hb2; rw [hdeg_w'] at hb2; omega
        · rfl
        · exact (hv12 h).elim
      exact (hab (ha_eq.trans hb_eq.symm)).elim
    · rw [hxv2] at hxa hxb
      have ha_eq : a = v₁ := by
        rcases (hG'_adj v₂ a).mp hxa with h | ⟨h, _⟩ | ⟨_, rfl⟩
        · have haw : a = w := (hN2_G1 a).mp h; rw [haw] at ha2; rw [hdeg_w'] at ha2; omega
        · exact (hv12.symm h).elim
        · rfl
      have hb_eq : b = v₁ := by
        rcases (hG'_adj v₂ b).mp hxb with h | ⟨h, _⟩ | ⟨_, rfl⟩
        · have hbw : b = w := (hN2_G1 b).mp h; rw [hbw] at hb2; rw [hdeg_w'] at hb2; omega
        · exact (hv12.symm h).elim
        · rfl
      exact (hab (ha_eq.trans hb_eq.symm)).elim
    · rw [hxy1] at hxa hxb
      have ha_ne1 : a ≠ v₁ := by
        intro h; rw [h] at hxa
        rcases (hG'_adj y₁ v₁).mp hxa with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hwy1 ((hN1_G1 y₁).mp h1.symm).symm
        · exact hv1_ne_y1 h1.symm
        · exact hv2_ne_y1 h1.symm
      have hb_ne1 : b ≠ v₁ := by
        intro h; rw [h] at hxb
        rcases (hG'_adj y₁ v₁).mp hxb with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hwy1 ((hN1_G1 y₁).mp h1.symm).symm
        · exact hv1_ne_y1 h1.symm
        · exact hv2_ne_y1 h1.symm
      have ha_ne2 : a ≠ v₂ := by
        intro h; rw [h] at hxa
        rcases (hG'_adj y₁ v₂).mp hxa with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hwy1 ((hN2_G1 y₁).mp h1.symm).symm
        · exact hv1_ne_y1 h1.symm
        · exact hv2_ne_y1 h1.symm
      have hb_ne2 : b ≠ v₂ := by
        intro h; rw [h] at hxb
        rcases (hG'_adj y₁ v₂).mp hxb with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hwy1 ((hN2_G1 y₁).mp h1.symm).symm
        · exact hv1_ne_y1 h1.symm
        · exact hv2_ne_y1 h1.symm
      have hxaG : G.Adj y₁ a := hadj_to_G y₁ a hv1_ne_y1.symm hv2_ne_y1.symm hxa
      have hxbG : G.Adj y₁ b := hadj_to_G y₁ b hv1_ne_y1.symm hv2_ne_y1.symm hxb
      have ha_opt : (a = y₂ ∧ G.degree y₂ = 3) ∨ G.degree a = 2 := by
        rcases hdeg2_char a ha2 with h | h | ⟨h, _⟩ | h | ⟨_, _, _, _, h⟩
        · exact (ha_ne1 h).elim
        · exact (ha_ne2 h).elim
        · exact (hxaG.ne h.symm).elim
        · exact Or.inl h
        · exact Or.inr h
      have hb_opt : (b = y₂ ∧ G.degree y₂ = 3) ∨ G.degree b = 2 := by
        rcases hdeg2_char b hb2 with h | h | ⟨h, _⟩ | h | ⟨_, _, _, _, h⟩
        · exact (hb_ne1 h).elim
        · exact (hb_ne2 h).elim
        · exact (hxbG.ne h.symm).elim
        · exact Or.inl h
        · exact Or.inr h
      rcases ha_opt with ⟨hay2, hdy2⟩ | haG2 <;> rcases hb_opt with ⟨hby2, hdy2'⟩ | hbG2
      · exact (hab (hay2.trans hby2.symm)).elim
      · rw [hay2] at hxaG; exact Or.inr (Or.inr (Or.inr ⟨hdy1, hdy2, hxaG, Or.inl ⟨b, hxbG, hb_ne1, hbG2⟩⟩))
      · rw [hby2] at hxbG; exact Or.inr (Or.inr (Or.inr ⟨hdy1, hdy2', hxbG, Or.inl ⟨a, hxaG, ha_ne1, haG2⟩⟩))
      · left
        refine ⟨hdy1, fun z hz hzv => ?_⟩
        obtain ⟨c, _, _, _, hiff⟩ := exists_third_neighbor_of_deg3 hdy1 hv1y1.symm hxaG ha_ne1.symm
        have hbc : b = c := by
          rcases (hiff b).mp hxbG with rfl | rfl | rfl
          · exact (hb_ne1 rfl).elim
          · exact (hab rfl).elim
          · rfl
        subst hbc
        rcases (hiff z).mp hz with rfl | rfl | rfl
        · exact (hzv rfl).elim
        · exact haG2
        · exact hbG2
    · rw [hxy2] at hxa hxb
      have ha_ne2 : a ≠ v₂ := by
        intro h; rw [h] at hxa
        rcases (hG'_adj y₂ v₂).mp hxa with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hwy2 ((hN2_G1 y₂).mp h1.symm).symm
        · exact hv1_ne_y2 h1.symm
        · exact hv2_ne_y2 h1.symm
      have hb_ne2 : b ≠ v₂ := by
        intro h; rw [h] at hxb
        rcases (hG'_adj y₂ v₂).mp hxb with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hwy2 ((hN2_G1 y₂).mp h1.symm).symm
        · exact hv1_ne_y2 h1.symm
        · exact hv2_ne_y2 h1.symm
      have ha_ne1 : a ≠ v₁ := by
        intro h; rw [h] at hxa
        rcases (hG'_adj y₂ v₁).mp hxa with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hwy2 ((hN1_G1 y₂).mp h1.symm).symm
        · exact hv1_ne_y2 h1.symm
        · exact hv2_ne_y2 h1.symm
      have hb_ne1 : b ≠ v₁ := by
        intro h; rw [h] at hxb
        rcases (hG'_adj y₂ v₁).mp hxb with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hwy2 ((hN1_G1 y₂).mp h1.symm).symm
        · exact hv1_ne_y2 h1.symm
        · exact hv2_ne_y2 h1.symm
      have hxaG : G.Adj y₂ a := hadj_to_G y₂ a hv1_ne_y2.symm hv2_ne_y2.symm hxa
      have hxbG : G.Adj y₂ b := hadj_to_G y₂ b hv1_ne_y2.symm hv2_ne_y2.symm hxb
      have ha_opt : (a = y₁ ∧ G.degree y₁ = 3) ∨ G.degree a = 2 := by
        rcases hdeg2_char a ha2 with h | h | h | ⟨h, _⟩ | ⟨_, _, _, _, h⟩
        · exact (ha_ne1 h).elim
        · exact (ha_ne2 h).elim
        · exact Or.inl h
        · exact (hxaG.ne h.symm).elim
        · exact Or.inr h
      have hb_opt : (b = y₁ ∧ G.degree y₁ = 3) ∨ G.degree b = 2 := by
        rcases hdeg2_char b hb2 with h | h | h | ⟨h, _⟩ | ⟨_, _, _, _, h⟩
        · exact (hb_ne1 h).elim
        · exact (hb_ne2 h).elim
        · exact Or.inl h
        · exact (hxbG.ne h.symm).elim
        · exact Or.inr h
      rcases ha_opt with ⟨hay1, hdy1⟩ | haG2 <;> rcases hb_opt with ⟨hby1, hdy1'⟩ | hbG2
      · exact (hab (hay1.trans hby1.symm)).elim
      · rw [hay1] at hxaG; exact Or.inr (Or.inr (Or.inr ⟨hdy1, hdy2, hxaG.symm, Or.inr ⟨b, hxbG, hb_ne2, hbG2⟩⟩))
      · rw [hby1] at hxbG; exact Or.inr (Or.inr (Or.inr ⟨hdy1', hdy2, hxbG.symm, Or.inr ⟨a, hxaG, ha_ne2, haG2⟩⟩))
      · right; left
        refine ⟨hdy2, fun z hz hzv => ?_⟩
        obtain ⟨c, _, _, _, hiff⟩ := exists_third_neighbor_of_deg3 hdy2 hv2y2.symm hxaG ha_ne2.symm
        have hbc : b = c := by
          rcases (hiff b).mp hxbG with rfl | rfl | rfl
          · exact (hb_ne2 rfl).elim
          · exact (hab rfl).elim
          · rfl
        subst hbc
        rcases (hiff z).mp hz with rfl | rfl | rfl
        · exact (hzv rfl).elim
        · exact haG2
        · exact hbG2
    · -- x ∉ {v₁, v₂, y₁, y₂}, d_G(x) = 2: since S₂ is independent in G, {a, b} = {y₁, y₂}!
      have hxaG : G.Adj x a := hadj_to_G x a hx1 hx2' hxa
      have hxbG : G.Adj x b := hadj_to_G x b hx1 hx2' hxb
      have ha_y : (a = y₁ ∧ G.degree y₁ = 3) ∨ (a = y₂ ∧ G.degree y₂ = 3) := by
        rcases hdeg2_char a ha2 with ha1 | ha2' | h | h | ⟨_, _, _, _, haG2⟩
        · rw [ha1] at hxaG; exact (hind x v₁ hxaG hdxG hd1).elim
        · rw [ha2'] at hxaG; exact (hind x v₂ hxaG hdxG hd2).elim
        · exact Or.inl h
        · exact Or.inr h
        · exact (hind x a hxaG hdxG haG2).elim
      have hb_y : (b = y₁ ∧ G.degree y₁ = 3) ∨ (b = y₂ ∧ G.degree y₂ = 3) := by
        rcases hdeg2_char b hb2 with hb1 | hb2' | h | h | ⟨_, _, _, _, hbG2⟩
        · rw [hb1] at hxbG; exact (hind x v₁ hxbG hdxG hd1).elim
        · rw [hb2'] at hxbG; exact (hind x v₂ hxbG hdxG hd2).elim
        · exact Or.inl h
        · exact Or.inr h
        · exact (hind x b hxbG hdxG hbG2).elim
      rcases ha_y with ⟨hay1, hdy1⟩ | ⟨hay2, hdy2⟩ <;> rcases hb_y with ⟨hby1, hdy1'⟩ | ⟨hby2, hdy2'⟩
      · exact (hab (hay1.trans hby1.symm)).elim
      · rw [hay1] at hxaG; rw [hby2] at hxbG
        exact Or.inr (Or.inr (Or.inl ⟨hdy1, hdy2', x, hxaG.symm, hxbG.symm, hdxG⟩))
      · rw [hay2] at hxaG; rw [hby1] at hxbG
        exact Or.inr (Or.inr (Or.inl ⟨hdy1', hdy2, x, hxbG.symm, hxaG.symm, hdxG⟩))
      · exact (hab (hay2.trans hby2.symm)).elim

/-! ## 5. Shortest Cycle Existence and Claim 2 -/

/-- A simple cycle of length `t ≥ 3` in `G`: an injective map `c : Fin t → V` such that
consecutive vertices (mod `t`) are adjacent. -/
def IsSimpleCycle {V : Type*} (G : SimpleGraph V) (t : ℕ) (c : Fin t → V) : Prop :=
  3 ≤ t ∧ Function.Injective c ∧
    ∀ i : Fin t, G.Adj (c i) (c ⟨(i.1 + 1) % t, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)⟩)

/-- Helper: cyclic shift by `k` on `Fin t`. -/
def cycShift {t : ℕ} (ht : 0 < t) (i : Fin t) (k : ℕ) : Fin t :=
  ⟨(i.1 + k) % t, Nat.mod_lt _ ht⟩

/-- Any graph with `δ(G) ≥ 2` on a nonempty finite vertex set contains a simple cycle. -/
lemma exists_simpleCycle_of_minDegree_ge_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hne : Nonempty V) (hmin : ∀ v : V, 2 ≤ G.degree v) :
    ∃ (t : ℕ) (c : Fin t → V), IsSimpleCycle G t c := by
  classical
  let IsPath (L : List V) : Prop :=
    L ≠ [] ∧ L.Nodup ∧ L.IsChain G.Adj
  have hlen_le : ∀ L : List V, L.Nodup → L.length ≤ Fintype.card V := fun L hnd => by
    simpa [List.toFinset_card_of_nodup hnd] using Finset.card_le_univ L.toFinset
  have hex_path : ∃ L : List V, IsPath L := by
    obtain ⟨v₀⟩ := hne
    exact ⟨[v₀], by simp, List.nodup_singleton v₀, List.isChain_singleton v₀⟩
  let S : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter (fun k => ∃ L, IsPath L ∧ L.length = k)
  have hSne : S.Nonempty := by
    obtain ⟨L, hL⟩ := hex_path
    refine ⟨L.length, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, L, hL, rfl⟩⟩
    exact Nat.lt_succ_of_le (hlen_le L hL.2.1)
  let kmax := S.max' hSne
  have hkmax_mem : kmax ∈ S := Finset.max'_mem S hSne
  obtain ⟨L, ⟨hLne, hLnd, hLch⟩, hLlen⟩ := (Finset.mem_filter.mp hkmax_mem).2
  let v₀ := L.head hLne
  have hv₀_all : ∀ u : V, G.Adj v₀ u → u ∈ L := by
    intro u hu
    by_contra huL
    have hL' : IsPath (u :: L) := by
      refine ⟨by simp, List.nodup_cons.mpr ⟨huL, hLnd⟩, ?_⟩
      cases L with
      | nil => exact (hLne rfl).elim
      | cons a tl =>
        exact List.isChain_cons_cons.mpr ⟨hu.symm, hLch⟩
    have hmem' : (u :: L).length ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, u :: L, hL', rfl⟩
      exact Nat.lt_succ_of_le (hlen_le _ hL'.2.1)
    have hle := Finset.le_max' S _ hmem'
    simp [kmax, hLlen] at hle
  have hdeg2 : 2 ≤ (G.neighborFinset v₀).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hmin v₀
  obtain ⟨u₁, hu1, u₂, hu2, hu12⟩ := Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset v₀).card)
  have hadj1 : G.Adj v₀ u₁ := (SimpleGraph.mem_neighborFinset G v₀ u₁).mp hu1
  have hadj2 : G.Adj v₀ u₂ := (SimpleGraph.mem_neighborFinset G v₀ u₂).mp hu2
  obtain ⟨i₁, hi₁_lt, hi₁_eq⟩ := List.getElem_of_mem (hv₀_all u₁ hadj1)
  obtain ⟨i₂, hi₂_lt, hi₂_eq⟩ := List.getElem_of_mem (hv₀_all u₂ hadj2)
  have hi1_pos : 0 < i₁ := by
    by_contra h; push Not at h
    have hi0 : i₁ = 0 := by omega
    subst hi0
    have : L[0] = v₀ := (List.head_eq_getElem hLne).symm
    rw [hi₁_eq] at this
    exact hadj1.ne this.symm
  have hi2_pos : 0 < i₂ := by
    by_contra h; push Not at h
    have hi0 : i₂ = 0 := by omega
    subst hi0
    have : L[0] = v₀ := (List.head_eq_getElem hLne).symm
    rw [hi₂_eq] at this
    exact hadj2.ne this.symm
  have hi12 : i₁ ≠ i₂ := by
    intro h; apply hu12; rw [← hi₁_eq, ← hi₂_eq]; congr 1
  have hex_idx : ∃ idx : ℕ, 2 ≤ idx ∧ ∃ hlt : idx < L.length, G.Adj v₀ L[idx] := by
    by_cases h1 : 2 ≤ i₁
    · exact ⟨i₁, h1, hi₁_lt, hi₁_eq.symm ▸ hadj1⟩
    · exact ⟨i₂, by omega, hi₂_lt, hi₂_eq.symm ▸ hadj2⟩
  obtain ⟨idx, hidx2, hidx_lt, hadj_idx⟩ := hex_idx
  let t := idx + 1
  let c : Fin t → V := fun i => L[i.1]'(by omega)
  refine ⟨t, c, by omega, ?_, ?_⟩
  · intro a b hab
    exact Fin.ext ((List.Nodup.getElem_inj_iff hLnd).mp hab)
  · intro i
    by_cases hlast : i.1 = idx
    · have hmod : (i.1 + 1) % t = 0 := by
        rw [hlast]; exact Nat.mod_self t
      have hc0 : c ⟨(i.1 + 1) % t, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)⟩ = v₀ := by
        simp only [c, hmod]; exact (List.head_eq_getElem hLne).symm
      have hci : c i = L[idx]'hidx_lt := by
        simp only [c, hlast]
      rw [hc0, hci]
      exact hadj_idx.symm
    · have hlt_next : i.1 + 1 < t := by omega
      have hmod : (i.1 + 1) % t = i.1 + 1 := Nat.mod_eq_of_lt hlt_next
      simp only [c, hmod]
      exact List.isChain_iff_getElem.mp hLch i.1 (by omega)

/-- Existence of a **shortest** simple cycle maximizing `|{i : Fin t | G.degree (c i) = 2}|`. -/
lemma exists_optimal_shortest_cycle {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hne : Nonempty V) (hmin : ∀ v : V, 2 ≤ G.degree v) :
    ∃ (t : ℕ) (c : Fin t → V),
      IsSimpleCycle G t c ∧
      (∀ t' (c' : Fin t' → V), IsSimpleCycle G t' c' → t ≤ t') ∧
      (∀ c' : Fin t → V, IsSimpleCycle G t c' →
        (Finset.univ.filter (fun i : Fin t => G.degree (c' i) = 2)).card ≤
        (Finset.univ.filter (fun i : Fin t => G.degree (c i) = 2)).card) := by
  classical
  have hex := exists_simpleCycle_of_minDegree_ge_two hne hmin
  let t := Nat.find (p := fun k => ∃ c : Fin k → V, IsSimpleCycle G k c) hex
  have ht_spec : ∃ c : Fin t → V, IsSimpleCycle G t c := Nat.find_spec hex
  have ht_min : ∀ t' (c' : Fin t' → V), IsSimpleCycle G t' c' → t ≤ t' := by
    intro t' c' hc'
    exact Nat.find_min' hex ⟨c', hc'⟩
  let S : Finset ℕ := (Finset.range (t + 1)).filter (fun k =>
    ∃ c : Fin t → V, IsSimpleCycle G t c ∧
      (Finset.univ.filter (fun i : Fin t => G.degree (c i) = 2)).card = k)
  have hSne : S.Nonempty := by
    obtain ⟨c₀, hc₀⟩ := ht_spec
    let k₀ := (Finset.univ.filter (fun i : Fin t => G.degree (c₀ i) = 2)).card
    refine ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, c₀, hc₀, rfl⟩⟩
    have hle : k₀ ≤ t := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (Finset.univ.filter (fun i : Fin t => G.degree (c₀ i) = 2))
    omega
  obtain ⟨c, hc, hck⟩ := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
  refine ⟨t, c, hc, ht_min, fun c' hc' => ?_⟩
  rw [hck]
  apply Finset.le_max' S
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, c', hc', rfl⟩
  have hle : (Finset.univ.filter (fun i : Fin t => G.degree (c' i) = 2)).card ≤ t := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (Finset.univ.filter (fun i : Fin t => G.degree (c' i) = 2))
  omega

/-- A shortest cycle has no chords: non-consecutive vertices on `c` are non-adjacent. -/
lemma shortest_cycle_no_chord {V : Type*} {G : SimpleGraph V}
    {t : ℕ} {c : Fin t → V}
    (hc : IsSimpleCycle G t c)
    (hmin : ∀ t' (c' : Fin t' → V), IsSimpleCycle G t' c' → t ≤ t')
    {i j : Fin t} (hadj : G.Adj (c i) (c j)) :
    (i.1 + 1) % t = j.1 ∨ (j.1 + 1) % t = i.1 := by
  by_contra hno
  push Not at hno
  have ht3 : 3 ≤ t := hc.1
  have hij : i ≠ j := fun h => hadj.ne (congrArg c h)
  -- Clockwise distance d ∈ {2, ..., t - 2}
  let d : ℕ := if i.1 ≤ j.1 then j.1 - i.1 else j.1 + t - i.1
  have hd_eq : (i.1 + d) % t = j.1 := by
    dsimp only [d]; split_ifs with h
    · have : i.1 + (j.1 - i.1) = j.1 := by omega
      rw [this, Nat.mod_eq_of_lt j.2]
    · have : i.1 + (j.1 + t - i.1) = j.1 + t := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
  have hd_ge2 : 2 ≤ d := by
    dsimp only [d]; split_ifs with h
    · by_contra hlt; push Not at hlt
      have h01 : j.1 = i.1 ∨ j.1 = i.1 + 1 := by omega
      rcases h01 with h0 | h1
      · exact hij (Fin.ext h0.symm)
      · apply hno.1; rw [← h1, Nat.mod_eq_of_lt j.2]
    · by_contra hlt; push Not at hlt
      have h1 : j.1 = 0 ∧ i.1 = t - 1 := by omega
      apply hno.1; rw [h1.1, h1.2]; have : t - 1 + 1 = t := by omega
      rw [this, Nat.mod_self]
  have hd_le : d ≤ t - 2 := by
    dsimp only [d]; split_ifs with h
    · by_contra hgt; push Not at hgt
      have h1 : i.1 = 0 ∧ j.1 = t - 1 := by omega
      apply hno.2; rw [h1.1, h1.2]; have : t - 1 + 1 = t := by omega
      rw [this, Nat.mod_self]
    · by_contra hgt; push Not at hgt
      have h1 : i.1 = j.1 + 1 := by omega
      apply hno.2; rw [← h1, Nat.mod_eq_of_lt i.2]
  let t' := d + 1
  have ht'3 : 3 ≤ t' := by omega
  have ht'lt : t' < t := by omega
  let c' : Fin t' → V := fun k => c ⟨(i.1 + k.1) % t, Nat.mod_lt _ (by omega)⟩
  have hc' : IsSimpleCycle G t' c' := by
    refine ⟨ht'3, ?_, ?_⟩
    · intro a b hab
      have hmod := congrArg Fin.val (hc.2.1 hab)
      dsimp only at hmod
      have hlt_a : a.1 < t := by omega
      have hlt_b : b.1 < t := by omega
      -- Since 0 ≤ a.1, b.1 < t and (i + a) % t = (i + b) % t, we have a = b
      have hadd_eq : ∀ x : ℕ, x < t → (i.1 + x) % t = if i.1 + x < t then i.1 + x else i.1 + x - t := by
        intro x hx
        split_ifs with h
        · exact Nat.mod_eq_of_lt h
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hadd_eq a.1 hlt_a, hadd_eq b.1 hlt_b] at hmod
      split_ifs at hmod <;> exact Fin.ext (by omega)
    · intro k
      by_cases hlast : k.1 = d
      · have hmod : (k.1 + 1) % t' = 0 := by rw [hlast]; exact Nat.mod_self t'
        have hci : c' ⟨(k.1 + 1) % t', Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k.2)⟩ = c i := by
          simp only [c', hmod, Nat.add_zero]
          congr 1; exact Fin.ext (Nat.mod_eq_of_lt i.2)
        have hcj : c' k = c j := by
          simp only [c', hlast]
          congr 1; exact Fin.ext hd_eq
        rw [hci, hcj]
        exact hadj.symm
      · have hmod : (k.1 + 1) % t' = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [c', hmod]
        have hstep := hc.2.2 ⟨(i.1 + k.1) % t, Nat.mod_lt _ (by omega)⟩
        convert hstep using 2
        exact Fin.ext (by simp [Nat.add_assoc])
  have hle := hmin t' c' hc'
  omega

lemma no_triangle_of_girth_ge4 {V : Type*} {G : SimpleGraph V}
    {t : ℕ} (ht : 4 ≤ t) (hmin : ∀ t' (c' : Fin t' → V), IsSimpleCycle G t' c' → t ≤ t')
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) : False := by
  let L : List V := [a, b, c]
  have hnd : L.Nodup := by
    simp [L, hab.ne, hbc.ne, hca.ne.symm]
  let f : Fin 3 → V := fun i => L[i.1]'(by simp [L])
  have hf : IsSimpleCycle G 3 f := by
    refine ⟨le_rfl, fun i j hij => Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij), ?_⟩
    intro i; fin_cases i
    · exact hab
    · exact hbc
    · exact hca
  have := hmin 3 f hf; omega

lemma no_fourCycle_of_girth_ge5 {V : Type*} {G : SimpleGraph V}
    {t : ℕ} (ht : 5 ≤ t) (hmin : ∀ t' (c' : Fin t' → V), IsSimpleCycle G t' c' → t ≤ t')
    {a b c d : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) : False := by
  let L : List V := [a, b, c, d]
  have hnd : L.Nodup := by
    simp [L, hab.ne, hbc.ne, hcd.ne, hda.ne.symm, hac, hbd]
  let f : Fin 4 → V := fun i => L[i.1]'(by simp [L])
  have hf : IsSimpleCycle G 4 f := by
    refine ⟨by omega, fun i j hij => Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij), ?_⟩
    intro i; fin_cases i
    · exact hab
    · exact hbc
    · exact hcd
    · exact hda
  have := hmin 4 f hf; omega

lemma no_fiveCycle_of_girth_ge6 {V : Type*} {G : SimpleGraph V}
    {t : ℕ} (ht : 6 ≤ t) (hmin : ∀ t' (c' : Fin t' → V), IsSimpleCycle G t' c' → t ≤ t')
    {a b c d e : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hde : G.Adj d e) (hea : G.Adj e a)
    (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d) (hbe : b ≠ e) (hce : c ≠ e) : False := by
  let L : List V := [a, b, c, d, e]
  have hnd : L.Nodup := by
    simp [L, hab.ne, hbc.ne, hcd.ne, hde.ne, hea.ne.symm, hac, had, hbd, hbe, hce]
  let f : Fin 5 → V := fun i => L[i.1]'(by simp [L])
  have hf : IsSimpleCycle G 5 f := by
    refine ⟨by omega, fun i j hij => Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij), ?_⟩
    intro i; fin_cases i
    · exact hab
    · exact hbc
    · exact hcd
    · exact hde
    · exact hea
  have := hmin 5 f hf; omega

lemma no_sixCycle_of_girth_ge7 {V : Type*} {G : SimpleGraph V}
    {t : ℕ} (ht : 7 ≤ t) (hmin : ∀ t' (c' : Fin t' → V), IsSimpleCycle G t' c' → t ≤ t')
    {v0 v1 v2 v3 v4 v5 : V}
    (h01 : G.Adj v0 v1) (h12 : G.Adj v1 v2) (h23 : G.Adj v2 v3)
    (h34 : G.Adj v3 v4) (h45 : G.Adj v4 v5) (h50 : G.Adj v5 v0)
    (hnd : ([v0, v1, v2, v3, v4, v5] : List V).Nodup) : False := by
  let L : List V := [v0, v1, v2, v3, v4, v5]
  let f : Fin 6 → V := fun i => L[i.1]'(by simp [L])
  have hf : IsSimpleCycle G 6 f := by
    refine ⟨by omega, fun i j hij => Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij), ?_⟩
    intro i; fin_cases i
    · exact h01
    · exact h12
    · exact h23
    · exact h34
    · exact h45
    · exact h50
  have := hmin 6 f hf; omega

/-- **Lam–Wei Claim 2:** On any shortest cycle `c : Fin t → V` of an edge-minimal Lam–Wei
graph with `S₂` independent:
(i) `∃ i : Fin t, G.degree (c i) = 2`;
(ii) if `4 ≤ t`, no 4 consecutive vertices all have degree `≥ 3`. -/
lemma claim2_four_consec {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hLW : IsLamWei G) (hmin : IsEdgeMinimal G) (hind : IsIndepS2 G)
    {t : ℕ} {c : Fin t → V} (hc : IsSimpleCycle G t c)
    (hshort : ∀ t' (c' : Fin t' → V), IsSimpleCycle G t' c' → t ≤ t')
    (ht4 : 4 ≤ t) (i : Fin t) :
    let ht0 : 0 < t := by omega
    G.degree (c i) = 2 ∨
    G.degree (c (cycShift ht0 i 1)) = 2 ∨
    G.degree (c (cycShift ht0 i 2)) = 2 ∨
    G.degree (c (cycShift ht0 i 3)) = 2 := by
  intro ht0
  by_contra hall
  push Not at hall
  obtain ⟨hd0, hd1, hd2, hd3⟩ := hall
  let x0 := c i
  let x1 := c (cycShift ht0 i 1)
  let x2 := c (cycShift ht0 i 2)
  let x3 := c (cycShift ht0 i 3)
  have h01 : G.Adj x0 x1 := hc.2.2 i
  have h12 : G.Adj x1 x2 := by
    have := hc.2.2 (cycShift ht0 i 1)
    convert this using 2
    exact Fin.ext (by simp [cycShift, Nat.add_assoc])
  have h23 : G.Adj x2 x3 := by
    have := hc.2.2 (cycShift ht0 i 2)
    convert this using 2
    exact Fin.ext (by simp [cycShift, Nat.add_assoc])
  have hdx1 : 3 ≤ G.degree x1 := by have := hLW.1 x1; dsimp only [x1] at *; omega
  have hdx2 : 3 ≤ G.degree x2 := by have := hLW.1 x2; dsimp only [x2] at *; omega
  have h0_ne_2 : x0 ≠ x2 := fun h => by
    have hmod := congrArg Fin.val (hc.2.1 h)
    dsimp [cycShift] at hmod
    have h1 : (i.1 + 2) % t = if i.1 + 2 < t then i.1 + 2 else i.1 + 2 - t := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h1] at hmod
    split_ifs at hmod <;> omega
  have h1_ne_3 : x1 ≠ x3 := fun h => by
    have hmod := congrArg Fin.val (hc.2.1 h)
    dsimp [cycShift] at hmod
    have h1 : (i.1 + 1) % t = if i.1 + 1 < t then i.1 + 1 else i.1 + 1 - t := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have h3 : (i.1 + 3) % t = if i.1 + 3 < t then i.1 + 3 else i.1 + 3 - t := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h1, h3] at hmod
    split_ifs at hmod <;> omega
  have hno_tri : ∀ w, G.Adj x1 w → G.Adj x2 w → G.degree w ≠ 2 := fun w h1w h2w _ =>
    no_triangle_of_girth_ge4 ht4 hshort h12 h2w h1w.symm
  rcases claim1_no_common_S2 hLW hmin hind h12 hdx1 hdx2 hno_tri with ⟨_, hall1⟩ | ⟨_, hall2⟩
  · exact hd0 (hall1 x0 h01.symm h0_ne_2)
  · exact hd3 (hall2 x3 h23 h1_ne_3.symm)

lemma claim2_meets_S2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hLW : IsLamWei G) (hmin : IsEdgeMinimal G) (hind : IsIndepS2 G)
    {t : ℕ} {c : Fin t → V} (hc : IsSimpleCycle G t c)
    (hshort : ∀ t' (c' : Fin t' → V), IsSimpleCycle G t' c' → t ≤ t') :
    ∃ i : Fin t, G.degree (c i) = 2 := by
  have ht3 : 3 ≤ t := hc.1
  by_cases ht4 : 4 ≤ t
  · rcases claim2_four_consec hLW hmin hind hc hshort ht4 ⟨0, by omega⟩ with h | h | h | h
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩
  · have ht_eq : t = 3 := by omega
    subst ht_eq
    by_contra hall
    push Not at hall
    have h01 : G.Adj (c 0) (c 1) := hc.2.2 0
    have h12 : G.Adj (c 1) (c 2) := hc.2.2 1
    have h20 : G.Adj (c 2) (c 0) := hc.2.2 2
    have hd0 : 3 ≤ G.degree (c 0) := by have := hLW.1 (c 0); have := hall 0; omega
    have hd1 : 3 ≤ G.degree (c 1) := by have := hLW.1 (c 1); have := hall 1; omega
    have hd2 : 3 ≤ G.degree (c 2) := by have := hLW.1 (c 2); have := hall 2; omega
    have h01ne : c 0 ≠ c 1 := h01.ne
    have h12ne : c 1 ≠ c 2 := h12.ne
    have h20ne : c 2 ≠ c 0 := h20.ne
    rcases claim1 hLW hmin hind h01 hd0 hd1 with ⟨_, hA⟩ | ⟨_, hB⟩ | ⟨h0_3, h1_3, w, h0w, h1w, hw2⟩
    · exact hall 2 (hA (c 2) h20.symm h12ne.symm)
    · exact hall 2 (hB (c 2) h12 h20ne)
    · rcases claim1 hLW hmin hind h20.symm hd0 hd2 with ⟨_, hA⟩ | ⟨_, hB⟩ | ⟨_, _, z, h0z, h2z, hz2⟩
      · exact hall 1 (hA (c 1) h01 h12ne)
      · exact hall 1 (hB (c 1) h12.symm h01ne.symm)
      · obtain ⟨u, _, _, _, hiff⟩ := exists_third_neighbor_of_deg3 h0_3 h01 h20.symm h12ne
        have hwu : w = u := by
          rcases (hiff w).mp h0w with rfl | rfl | rfl
          · exact (hall 1 hw2).elim
          · exact (hall 2 hw2).elim
          · rfl
        have hzu : z = u := by
          rcases (hiff z).mp h0z with rfl | rfl | rfl
          · exact (hall 1 hz2).elim
          · exact (hall 2 hz2).elim
          · rfl
        subst w; subst z
        have hsub : ({c 0, c 1, c 2} : Finset V) ⊆ G.neighborFinset u := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [SimpleGraph.mem_neighborFinset]
          rcases hx with rfl | rfl | rfl
          · exact h0w.symm
          · exact h1w.symm
          · exact h2z.symm
        have h3le : 3 ≤ (G.neighborFinset u).card := by
          calc 3 = ({c 0, c 1, c 2} : Finset V).card := by
                rw [Finset.card_insert_of_notMem (by simp [h01ne, h20ne.symm]),
                  Finset.card_pair h12ne]
            _ ≤ (G.neighborFinset u).card := Finset.card_le_card hsub
        rw [SimpleGraph.card_neighborFinset_eq_degree] at h3le
        omega

/-! ## 5.5. Reusable Graph-Surgery, Cycle-Symmetry, and Closed-Component Helpers -/

/-- If `G` is connected and `S` is a nonempty subset closed under adjacency, then `S = Finset.univ`. -/
lemma finset_eq_univ_of_closed {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected)
    {S : Finset V} (hSne : S.Nonempty)
    (hclosed : ∀ u ∈ S, ∀ v : V, G.Adj u v → v ∈ S) :
    S = Finset.univ := by
  ext v
  simp only [Finset.mem_univ, iff_true]
  obtain ⟨u, hu⟩ := hSne
  have hreach : G.Reachable u v := hconn u v
  obtain ⟨w⟩ := hreach
  induction w with
  | nil => exact hu
  | @cons a b c hab _ ih =>
    exact ih (hclosed a hu b hab)

/-- Close by exhibiting an explicit TDS `D` of a connected closed finite set `S`. -/
lemma close_of_closed_tds {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hconn : G.Connected) {S D : Finset (Fin n)}
    (hSne : S.Nonempty)
    (hclosed : ∀ u ∈ S, ∀ v : Fin n, G.Adj u v → v ∈ S)
    (hdom : ∀ v ∈ S, ∃ d ∈ D, G.Adj d v)
    (h2D : 2 * D.card ≤ S.card) :
    2 * totalDominationNumber G ≤ n := by
  have hSu : S = Finset.univ := finset_eq_univ_of_closed hconn hSne hclosed
  have hS_card : S.card = n := by rw [hSu, Finset.card_univ, Fintype.card_fin]
  have hTDS : IsTotalDominatingSet G D := fun v => hdom v (hSu ▸ Finset.mem_univ v)
  have hle : totalDominationNumber G ≤ D.card := totalDominationNumber_le hTDS
  omega

/-- Induced subgraph on `{v : V // v ∉ Q}` plus extra undirected edges `E : Finset (Sym2 V)`. -/
def induceAddEdges {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (Q : Finset V) (E : Finset (Sym2 V)) :
    SimpleGraph {v : V // v ∉ Q} where
  Adj a b := G.Adj a.1 b.1 ∨ (a ≠ b ∧ s(a.1, b.1) ∈ E)
  symm := ⟨fun a b h => by
    rcases h with hG | ⟨hne, hE⟩
    · exact Or.inl hG.symm
    · exact Or.inr ⟨hne.symm, by rw [Sym2.eq_swap]; exact hE⟩⟩
  loopless := ⟨fun a h => by
    rcases h with hG | ⟨hne, _⟩
    · exact G.loopless.irrefl a.1 hG
    · exact hne rfl⟩

instance instDecidableRelInduceAddEdges {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V) (E : Finset (Sym2 V)) :
    DecidableRel (induceAddEdges G Q E).Adj := fun a b => by
  unfold induceAddEdges; dsimp; infer_instance

/-- Induced subgraph on `{v : V // v ∉ Q}` (special case `E = ∅`). -/
abbrev induceGraph {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (Q : Finset V) : SimpleGraph {v : V // v ∉ Q} :=
  induceAddEdges G Q ∅

lemma induceGraph_adj {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (Q : Finset V) (a b : {v : V // v ∉ Q}) :
    (induceGraph G Q).Adj a b ↔ G.Adj a.1 b.1 := by
  simp [induceGraph, induceAddEdges]

/-- Degree of `v` in `induceAddEdges G Q E` as the cardinality of a `Finset V`. -/
lemma induceAddEdges_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V) (E : Finset (Sym2 V))
    (v : {v : V // v ∉ Q}) :
    (induceAddEdges G Q E).degree v =
      ((G.neighborFinset v.1 \ Q) ∪
        Finset.univ.filter (fun u : V => u ∉ Q ∧ u ≠ v.1 ∧ s(v.1, u) ∈ E)).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun (u : {x : V // x ∉ Q}) _ => u.1) ?_ ?_ ?_
  · intro u hu
    rw [SimpleGraph.mem_neighborFinset] at hu
    rw [Finset.mem_union, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_filter]
    rcases hu with hG | ⟨hne, hE⟩
    · exact Or.inl ⟨hG, u.2⟩
    · exact Or.inr ⟨Finset.mem_univ _, u.2, fun h => hne (Subtype.ext h.symm), hE⟩
  · intro u₁ _ u₂ _ h; exact Subtype.ext h
  · intro u hu
    rw [Finset.mem_union, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_filter] at hu
    rcases hu with ⟨hG, huQ⟩ | ⟨_, huQ, hne, hE⟩
    · exact ⟨⟨u, huQ⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr (Or.inl hG), rfl⟩
    · exact ⟨⟨u, huQ⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr
        (Or.inr ⟨fun h => hne (congrArg Subtype.val h).symm, hE⟩), rfl⟩

/-- Degree of `v` in `induceGraph G Q` is `(G.neighborFinset v.1 \ Q).card`. -/
lemma induceGraph_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V) (v : {v : V // v ∉ Q}) :
    (induceGraph G Q).degree v = (G.neighborFinset v.1 \ Q).card := by
  dsimp only [induceGraph]; rw [induceAddEdges_degree]
  have hemp : Finset.univ.filter (fun u : V => u ∉ Q ∧ u ≠ v.1 ∧ s(v.1, u) ∈ (∅ : Finset (Sym2 V))) = ∅ := by
    ext u; simp
  rw [hemp, Finset.union_empty]

/-- If `v` has no neighbor in `Q` and does not belong to any edge in `E`, its degree is unchanged. -/
lemma induceAddEdges_degree_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V) (E : Finset (Sym2 V))
    (v : {v : V // v ∉ Q})
    (hQ : ∀ q ∈ Q, ¬G.Adj v.1 q)
    (hE : ∀ e ∈ E, v.1 ∉ e) :
    (induceAddEdges G Q E).degree v = G.degree v.1 := by
  rw [induceAddEdges_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hsdiff : G.neighborFinset v.1 \ Q = G.neighborFinset v.1 := by
    ext u; simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, and_iff_left_iff_imp]
    intro hG huQ; exact hQ u huQ hG
  have hemp : Finset.univ.filter (fun u : V => u ∉ Q ∧ u ≠ v.1 ∧ s(v.1, u) ∈ E) = ∅ := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rintro ⟨_, _, hmem⟩
    exact hE s(v.1, u) hmem (Sym2.mem_mk_left v.1 u)
  rw [hsdiff, hemp, Finset.union_empty]

/-- Fast `IsLamWei` checker for `induceAddEdges G Q E` when only vertices in `S_raw` are affected. -/
lemma isLamWei_induceAddEdges {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hminG : ∀ v : V, 2 ≤ G.degree v) (hindG : IsIndepS2 G)
    (Q : Finset V) (E : Finset (Sym2 V)) (S_raw : Finset V)
    (hQ_in_S : ∀ v : V, v ∉ Q → (∃ q ∈ Q, G.Adj v q) → v ∈ S_raw)
    (hE_in_S : ∀ e ∈ E, ∀ v ∈ e, v ∉ Q → v ∈ S_raw)
    (hminS : ∀ v : {x : V // x ∉ Q}, v.1 ∈ S_raw → 2 ≤ (induceAddEdges G Q E).degree v)
    (hnoP3_S : ∀ v : {x : V // x ∉ Q}, v.1 ∈ S_raw → (induceAddEdges G Q E).degree v = 2 →
      ∀ u w, (induceAddEdges G Q E).Adj v u → (induceAddEdges G Q E).Adj v w →
        (induceAddEdges G Q E).degree u = 2 → (induceAddEdges G Q E).degree w = 2 → u = w)
    (hnoP3_out : ∀ v : {x : V // x ∉ Q}, v.1 ∉ S_raw → G.degree v.1 = 2 →
      ∀ u : {x : V // x ∉ Q}, u.1 ∈ S_raw → ∀ w : {x : V // x ∉ Q}, w.1 ∈ S_raw →
        G.Adj v.1 u.1 → G.Adj v.1 w.1 →
        (induceAddEdges G Q E).degree u = 2 → (induceAddEdges G Q E).degree w = 2 → u = w) :
    IsLamWei (induceAddEdges G Q E) := by
  let S : Finset {x : V // x ∉ Q} := Finset.univ.filter (fun x => x.1 ∈ S_raw)
  have hmemS : ∀ x : {x : V // x ∉ Q}, x ∈ S ↔ x.1 ∈ S_raw := by simp [S]
  apply isLamWei_of_preserved_outside hminG hindG S
  · intro v hvS
    have hv' : v.1 ∉ S_raw := by simpa [hmemS] using hvS
    exact induceAddEdges_degree_eq G Q E v
      (fun q hq hadj => hv' (hQ_in_S v.1 v.2 ⟨q, hq, hadj⟩))
      (fun e he hv_in => hv' (hE_in_S e he v.1 hv_in v.2))
  · intro v u hvS _ hvu
    have hv' : v.1 ∉ S_raw := by simpa [hmemS] using hvS
    rcases hvu with hG | ⟨_, hE⟩
    · exact hG
    · exact (hv' (hE_in_S _ hE v.1 (Sym2.mem_mk_left v.1 u.1) v.2)).elim
  · intro v hvS; exact hminS v ((hmemS v).mp hvS)
  · intro v hvS; exact hnoP3_S v ((hmemS v).mp hvS)
  · intro v hvS hvG u huS w hwS hvu hvw hu2 hw2
    have hv' : v.1 ∉ S_raw := by simpa [hmemS] using hvS
    have hvuG : G.Adj v.1 u.1 := by
      rcases hvu with hG | ⟨_, hE⟩
      · exact hG
      · exact (hv' (hE_in_S _ hE v.1 (Sym2.mem_mk_left v.1 u.1) v.2)).elim
    have hvwG : G.Adj v.1 w.1 := by
      rcases hvw with hG | ⟨_, hE⟩
      · exact hG
      · exact (hv' (hE_in_S _ hE v.1 (Sym2.mem_mk_left v.1 w.1) v.2)).elim
    exact hnoP3_out v hv' hvG u ((hmemS u).mp huS) w ((hmemS w).mp hwS) hvuG hvwG hu2 hw2

/-- Close by 4-path reduction (Lam–Wei Lemma 4(i)) using `induceAddEdges`. -/
lemma close_by_fourPath {n : ℕ} (ih : LWIndHyp n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {x₁ x₂ x₃ x₄ : Fin n}
    (h12 : G.Adj x₁ x₂) (h23 : G.Adj x₂ x₃) (h34 : G.Adj x₃ x₄)
    (hcard4 : ({x₁, x₂, x₃, x₄} : Finset (Fin n)).card = 4)
    (E : Finset (Sym2 (Fin n)))
    (hE_valid : ∀ a b : {v : Fin n // v ∉ ({x₁, x₂, x₃, x₄} : Finset (Fin n))},
      a ≠ b → s(a.1, b.1) ∈ E →
      (G.Adj x₁ a.1 ∧ G.Adj x₄ b.1) ∨ (G.Adj x₄ a.1 ∧ G.Adj x₁ b.1))
    (hLW' : IsLamWei (induceAddEdges G {x₁, x₂, x₃, x₄} E)) :
    2 * totalDominationNumber G ≤ n := by
  let P : Finset (Fin n) := {x₁, x₂, x₃, x₄}
  let G' := induceAddEdges G P E
  refine close_by_block ih G' ⟨x₁, by simp [P]⟩ hLW' (k := 2) (by dsimp only [P]; omega) ?_
  exact totalDominationNumber_le_of_fourPathReduction h12 h23 h34
    (fun a b hab => Or.inl hab)
    (fun a b hab => by
      rcases hab with hG | ⟨hne, hE⟩
      · exact Or.inl hG
      · exact Or.inr (hE_valid a b hne hE))
    (hasNoIsolated_of_two_le_degree hLW'.1)

/-- Close by `domBlock` using `induceAddEdges`. -/
lemma close_by_domBlock {n : ℕ} (ih : LWIndHyp n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {Q D₀ : Finset (Fin n)} {k : ℕ} (E : Finset (Sym2 (Fin n)))
    (hQne : Q.Nonempty) (h2k : 2 * k ≤ Q.card) (hD0card : D₀.card ≤ k)
    (hdomQ : ∀ q ∈ Q, ∃ d ∈ D₀, G.Adj d q)
    (hE_dom : ∀ a b : {v : Fin n // v ∉ Q}, a ≠ b → s(a.1, b.1) ∈ E → ∃ d ∈ D₀, G.Adj d b.1)
    (hLW' : IsLamWei (induceAddEdges G Q E)) :
    2 * totalDominationNumber G ≤ n := by
  refine close_by_block ih (induceAddEdges G Q E) hQne hLW' h2k ?_
  exact totalDominationNumber_le_of_domBlock
    (hasNoIsolated_of_two_le_degree hLW'.1) hD0card hdomQ
    (fun a b hab => by
      rcases hab with hG | ⟨hne, hE⟩
      · exact Or.inl hG
      · exact Or.inr (hE_dom a b hne hE))

/-- Close by `attachZ (induceGraph G Q) A` with automatic preserved-outside `IsLamWei` check. -/
lemma close_by_induce_attachZ {n : ℕ} (ih : LWIndHyp n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hminG : ∀ v : Fin n, 2 ≤ G.degree v) (hindG : IsIndepS2 G)
    {Q A_raw D₀ S_raw : Finset (Fin n)} {k : ℕ}
    (hA_ne : A_raw.Nonempty) (hAQ : Disjoint A_raw Q)
    (hQ5 : 5 ≤ Q.card) (h2k : 2 * k ≤ Q.card) (hD0card : D₀.card ≤ k)
    (hdomQ : ∀ q ∈ Q, ∃ d ∈ D₀, G.Adj d q)
    (hdomA : ∀ a ∈ A_raw, ∃ d ∈ D₀, G.Adj d a)
    (hQ_in_S : ∀ v : Fin n, v ∉ Q → (∃ q ∈ Q, G.Adj v q) → v ∈ S_raw)
    (hA_in_S : ∀ a ∈ A_raw, a ∈ S_raw)
    (hminS : ∀ v : Fin n, v ∉ Q → v ∈ S_raw →
      2 ≤ (G.neighborFinset v \ Q).card + if v ∈ A_raw then 1 else 0)
    (hnoP3_S : ∀ v : Fin n, v ∉ Q → v ∈ S_raw →
      (G.neighborFinset v \ Q).card + (if v ∈ A_raw then 1 else 0) = 2 →
      ∀ u w : Fin n, u ∉ Q → w ∉ Q → G.Adj v u → G.Adj v w →
        (G.neighborFinset u \ Q).card + (if u ∈ A_raw then 1 else 0) = 2 →
        (G.neighborFinset w \ Q).card + (if w ∈ A_raw then 1 else 0) = 2 → u = w)
    (hnoP3_out : ∀ v : Fin n, v ∉ Q → v ∉ S_raw → G.degree v = 2 →
      ∀ u w : Fin n, u ∉ Q → u ∈ S_raw → w ∉ Q → w ∈ S_raw →
        G.Adj v u → G.Adj v w →
        (G.neighborFinset u \ Q).card + (if u ∈ A_raw then 1 else 0) = 2 →
        (G.neighborFinset w \ Q).card + (if w ∈ A_raw then 1 else 0) = 2 → u = w) :
    2 * totalDominationNumber G ≤ n := by
  let A : Finset {v : Fin n // v ∉ Q} := Finset.univ.filter (fun x => x.1 ∈ A_raw)
  have hmemA : ∀ x : {v : Fin n // v ∉ Q}, x ∈ A ↔ x.1 ∈ A_raw := by simp [A]
  have hA : A.Nonempty := by
    obtain ⟨a, ha⟩ := hA_ne
    exact ⟨⟨a, Finset.disjoint_left.mp hAQ ha⟩, (hmemA _).mpr ha⟩
  have hdeg_eq : ∀ x : {v : Fin n // v ∉ Q},
      (induceGraph G Q).degree x + (if x ∈ A then 1 else 0) =
      (G.neighborFinset x.1 \ Q).card + (if x.1 ∈ A_raw then 1 else 0) := by
    intro x; rw [induceGraph_degree]; simp [hmemA]
  have hdeg_out : ∀ x : {v : Fin n // v ∉ Q}, x.1 ∉ S_raw →
      (induceGraph G Q).degree x + (if x ∈ A then 1 else 0) = G.degree x.1 := by
    intro x hxS
    rw [hdeg_eq]
    have hxA : x.1 ∉ A_raw := fun h => hxS (hA_in_S x.1 h)
    rw [if_neg hxA, Nat.add_zero]
    have hsdiff : G.neighborFinset x.1 \ Q = G.neighborFinset x.1 := by
      ext u; simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, and_iff_left_iff_imp]
      intro hG huQ; exact hxS (hQ_in_S x.1 x.2 ⟨u, huQ, hG⟩)
    rw [hsdiff, SimpleGraph.card_neighborFinset_eq_degree]
  have hLW' : IsLamWei (attachZ (induceGraph G Q) A) := by
    apply isLamWei_attachZ_of_inl hA
    · intro v
      by_cases hvS : v.1 ∈ S_raw
      · rw [hdeg_eq]; exact hminS v.1 v.2 hvS
      · rw [hdeg_out v hvS]; exact hminG v.1
    · intro v hv u w hvu hvw hu hw
      rw [induceGraph_adj] at hvu hvw
      by_cases hvS : v.1 ∈ S_raw
      · rw [hdeg_eq] at hv hu hw
        exact Subtype.ext (hnoP3_S v.1 v.2 hvS hv u.1 w.1 u.2 w.2 hvu hvw hu hw)
      · have hvG : G.degree v.1 = 2 := by rw [← hdeg_out v hvS]; exact hv
        have huS : u.1 ∈ S_raw := by
          by_contra huS
          have huG : G.degree u.1 = 2 := by rw [← hdeg_out u huS]; exact hu
          exact hindG v.1 u.1 hvu hvG huG
        have hwS : w.1 ∈ S_raw := by
          by_contra hwS
          have hwG : G.degree w.1 = 2 := by rw [← hdeg_out w hwS]; exact hw
          exact hindG v.1 w.1 hvw hvG hwG
        rw [hdeg_eq] at hu hw
        exact Subtype.ext (hnoP3_out v.1 v.2 hvS hvG u.1 w.1 u.2 huS w.2 hwS hvu hvw hu hw)
  exact close_by_attachZ ih (induceGraph G Q) A hQ5 h2k hLW' hD0card hdomQ
    (fun a ha => hdomA a.1 ((hmemA a).mp ha))
    (fun a b hab => Or.inl ((induceGraph_adj G Q a b).mp hab))

/-- Close by `attachX (induceGraph G Q) A` with automatic preserved-outside `IsLamWei` check. -/
lemma close_by_induce_attachX {n : ℕ} (ih : LWIndHyp n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hminG : ∀ v : Fin n, 2 ≤ G.degree v) (hindG : IsIndepS2 G)
    {Q A_raw S_raw : Finset (Fin n)} {k : ℕ}
    (hA_ne : A_raw.Nonempty) (hAQ : Disjoint A_raw Q)
    (hQ4 : 4 ≤ Q.card) (h2k : 2 * k + 1 ≤ Q.card)
    (hext : ∀ a ∈ A_raw, ∃ D₀ : Finset (Fin n), D₀.card ≤ k ∧
      (∀ q ∈ Q, G.Adj a q ∨ ∃ d ∈ D₀, G.Adj d q) ∧
      (∀ a' ∈ A_raw, ∃ d ∈ D₀, G.Adj d a'))
    (hQ_in_S : ∀ v : Fin n, v ∉ Q → (∃ q ∈ Q, G.Adj v q) → v ∈ S_raw)
    (hA_in_S : ∀ a ∈ A_raw, a ∈ S_raw)
    (hminS : ∀ v : Fin n, v ∉ Q → v ∈ S_raw →
      2 ≤ (G.neighborFinset v \ Q).card + if v ∈ A_raw then 1 else 0)
    (hnoP3_S : ∀ v : Fin n, v ∉ Q → v ∈ S_raw →
      (G.neighborFinset v \ Q).card + (if v ∈ A_raw then 1 else 0) = 2 →
      ∀ u w : Fin n, u ∉ Q → w ∉ Q → G.Adj v u → G.Adj v w →
        (G.neighborFinset u \ Q).card + (if u ∈ A_raw then 1 else 0) = 2 →
        (G.neighborFinset w \ Q).card + (if w ∈ A_raw then 1 else 0) = 2 → u = w)
    (hnoP3_out : ∀ v : Fin n, v ∉ Q → v ∉ S_raw → G.degree v = 2 →
      ∀ u w : Fin n, u ∉ Q → u ∈ S_raw → w ∉ Q → w ∈ S_raw →
        G.Adj v u → G.Adj v w →
        (G.neighborFinset u \ Q).card + (if u ∈ A_raw then 1 else 0) = 2 →
        (G.neighborFinset w \ Q).card + (if w ∈ A_raw then 1 else 0) = 2 → u = w) :
    2 * totalDominationNumber G ≤ n := by
  let A : Finset {v : Fin n // v ∉ Q} := Finset.univ.filter (fun x => x.1 ∈ A_raw)
  have hmemA : ∀ x : {v : Fin n // v ∉ Q}, x ∈ A ↔ x.1 ∈ A_raw := by simp [A]
  have hA : A.Nonempty := by
    obtain ⟨a, ha⟩ := hA_ne
    exact ⟨⟨a, Finset.disjoint_left.mp hAQ ha⟩, (hmemA _).mpr ha⟩
  have hdeg_eq : ∀ x : {v : Fin n // v ∉ Q},
      (induceGraph G Q).degree x + (if x ∈ A then 1 else 0) =
      (G.neighborFinset x.1 \ Q).card + (if x.1 ∈ A_raw then 1 else 0) := by
    intro x; rw [induceGraph_degree]; simp [hmemA]
  have hdeg_out : ∀ x : {v : Fin n // v ∉ Q}, x.1 ∉ S_raw →
      (induceGraph G Q).degree x + (if x ∈ A then 1 else 0) = G.degree x.1 := by
    intro x hxS
    rw [hdeg_eq]
    have hxA : x.1 ∉ A_raw := fun h => hxS (hA_in_S x.1 h)
    rw [if_neg hxA, Nat.add_zero]
    have hsdiff : G.neighborFinset x.1 \ Q = G.neighborFinset x.1 := by
      ext u; simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, and_iff_left_iff_imp]
      intro hG huQ; exact hxS (hQ_in_S x.1 x.2 ⟨u, huQ, hG⟩)
    rw [hsdiff, SimpleGraph.card_neighborFinset_eq_degree]
  have hLW' : IsLamWei (attachX (induceGraph G Q) A) := by
    apply isLamWei_attachX_of_inl hA
    · intro v
      by_cases hvS : v.1 ∈ S_raw
      · rw [hdeg_eq]; exact hminS v.1 v.2 hvS
      · rw [hdeg_out v hvS]; exact hminG v.1
    · intro v hv u w hvu hvw hu hw
      rw [induceGraph_adj] at hvu hvw
      by_cases hvS : v.1 ∈ S_raw
      · rw [hdeg_eq] at hv hu hw
        exact Subtype.ext (hnoP3_S v.1 v.2 hvS hv u.1 w.1 u.2 w.2 hvu hvw hu hw)
      · have hvG : G.degree v.1 = 2 := by rw [← hdeg_out v hvS]; exact hv
        have huS : u.1 ∈ S_raw := by
          by_contra huS
          have huG : G.degree u.1 = 2 := by rw [← hdeg_out u huS]; exact hu
          exact hindG v.1 u.1 hvu hvG huG
        have hwS : w.1 ∈ S_raw := by
          by_contra hwS
          have hwG : G.degree w.1 = 2 := by rw [← hdeg_out w hwS]; exact hw
          exact hindG v.1 w.1 hvw hvG hwG
        rw [hdeg_eq] at hu hw
        exact Subtype.ext (hnoP3_out v.1 v.2 hvS hvG u.1 w.1 u.2 huS w.2 hwS hvu hvw hu hw)
  exact close_by_attachX ih (induceGraph G Q) A hA hQ4 h2k hLW' (fun a ha => by
    obtain ⟨D₀, hD0, hdomQ, hdomA⟩ := hext a.1 ((hmemA a).mp ha)
    exact ⟨D₀, hD0, hdomQ, fun a' ha' => hdomA a'.1 ((hmemA a').mp ha'),
      fun x y hxy => Or.inl ((induceGraph_adj G Q x y).mp hxy)⟩)

/-- Rotate a simple cycle `c : Fin t → V` by `k : Fin t`, preserving `IsSimpleCycle` and
`|{i | G.degree (c i) = 2}|`. -/
lemma cycle_rotate {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {t : ℕ} {c : Fin t → V} (hc : IsSimpleCycle G t c) (k : Fin t) :
    let ht0 : 0 < t := by have := hc.1; omega
    let c' : Fin t → V := fun i => c (cycShift ht0 i k.1)
    IsSimpleCycle G t c' ∧
      (Finset.univ.filter (fun i : Fin t => G.degree (c' i) = 2)).card =
      (Finset.univ.filter (fun i : Fin t => G.degree (c i) = 2)).card := by
  intro ht0 c'
  have hshift_inj : Function.Injective (fun i : Fin t => cycShift ht0 i k.1) := by
    intro a b hab
    have hval := congrArg Fin.val hab
    dsimp [cycShift] at hval
    have ha : (a.1 + k.1) % t = if a.1 + k.1 < t then a.1 + k.1 else a.1 + k.1 - t := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hb : (b.1 + k.1) % t = if b.1 + k.1 < t then b.1 + k.1 else b.1 + k.1 - t := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [ha, hb] at hval
    split_ifs at hval <;> exact Fin.ext (by omega)
  refine ⟨⟨hc.1, hc.2.1.comp hshift_inj, fun i => ?_⟩, ?_⟩
  · have hstep := hc.2.2 (cycShift ht0 i k.1)
    convert hstep using 2
    exact Fin.ext (by
      dsimp [cycShift]
      rw [Nat.mod_add_mod, Nat.mod_add_mod]
      congr 1; omega)
  · refine Finset.card_bij (fun i _ => cycShift ht0 i k.1) ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
    · intro a _ b _ hab; exact hshift_inj hab
    · intro j hj
      let i : Fin t := ⟨(j.1 + (t - k.1)) % t, Nat.mod_lt _ ht0⟩
      have hi_eq : cycShift ht0 i k.1 = j := by
        apply Fin.ext
        dsimp [cycShift, i]
        rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (dvd_refl t), ← Nat.add_mod]
        have : j.1 + (t - k.1) + k.1 = j.1 + t := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
      refine ⟨i, ?_, hi_eq⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have : c' i = c j := congrArg c hi_eq; rw [← SimpleGraph.card_neighborFinset_eq_degree] at hj ⊢; rw [this]; exact hj

/-- Reverse a simple cycle `c : Fin t → V` (fixing `c 0` and mapping `i ↦ (t - i) % t`),
preserving `IsSimpleCycle` and `|{i | G.degree (c i) = 2}|`. -/
lemma cycle_reverse {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {t : ℕ} {c : Fin t → V} (hc : IsSimpleCycle G t c) :
    let ht0 : 0 < t := by have := hc.1; omega
    let rev : Fin t → Fin t := fun i => ⟨(t - i.1) % t, Nat.mod_lt _ ht0⟩
    let c' : Fin t → V := fun i => c (rev i)
    IsSimpleCycle G t c' ∧
      (Finset.univ.filter (fun i : Fin t => G.degree (c' i) = 2)).card =
      (Finset.univ.filter (fun i : Fin t => G.degree (c i) = 2)).card := by
  intro ht0 rev c'
  have hrev_inv : ∀ i : Fin t, rev (rev i) = i := by
    intro i; apply Fin.ext; dsimp [rev]
    by_cases h0 : i.1 = 0
    · simp [h0]
    · rw [Nat.mod_eq_of_lt (by omega : t - i.1 < t)]
      have : t - (t - i.1) = i.1 := by omega
      rw [this, Nat.mod_eq_of_lt i.2]
  have hrev_inj : Function.Injective rev := Function.LeftInverse.injective hrev_inv
  refine ⟨⟨hc.1, hc.2.1.comp hrev_inj, fun i => ?_⟩, ?_⟩
  · have hstep := (hc.2.2 (rev ⟨(i.1 + 1) % t, Nat.mod_lt _ ht0⟩)).symm
    convert hstep using 2
    apply Fin.ext; dsimp [rev]
    by_cases h0 : i.1 = 0
    · have ht3 := hc.1
      have h1 : (0 + 1) % t = 1 := Nat.mod_eq_of_lt (by omega)
      have htm1 : (t - 1) % t = t - 1 := Nat.mod_eq_of_lt (by omega)
      rw [h0, Nat.sub_zero, Nat.mod_self, h1, htm1]
      have : t - 1 + 1 = t := by omega
      rw [this, Nat.mod_self]
    · by_cases hlast : i.1 + 1 = t
      · have ht3 := hc.1
        rw [hlast, Nat.mod_self, Nat.sub_zero, Nat.mod_self, Nat.zero_add]
        have : t - i.1 = 1 := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
      · have hlt1 : i.1 + 1 < t := by omega
        rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt (by omega : t - (i.1 + 1) < t),
          Nat.mod_eq_of_lt (by omega : t - i.1 < t)]
        have : t - (i.1 + 1) + 1 = t - i.1 := by omega
        rw [this, Nat.mod_eq_of_lt (by omega : t - i.1 < t)]
  · refine Finset.card_bij (fun i _ => rev i) ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
    · intro a _ b _ hab; exact hrev_inj hab
    · intro j hj
      refine ⟨rev j, ?_, hrev_inv j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have : c' (rev j) = c j := congrArg c (hrev_inv j); rw [← SimpleGraph.card_neighborFinset_eq_degree] at hj ⊢; rw [this]; exact hj

/-- Cardinality of `G.neighborFinset v \ Q` when `G.neighborFinset v ∩ Q = R`. -/
lemma card_neighborFinset_sdiff_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (Q R : Finset V)
    (hinter : ∀ u : V, (G.Adj v u ∧ u ∈ Q) ↔ u ∈ R) :
    (G.neighborFinset v \ Q).card = G.degree v - R.card := by
  have h1 := Finset.card_sdiff_add_card_inter (G.neighborFinset v) Q
  have h2 : G.neighborFinset v ∩ Q = R := by
    ext u; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset]; exact hinter u
  rw [h2, SimpleGraph.card_neighborFinset_eq_degree] at h1
  omega

/-- Degree of `v` in `induceAddEdges G Q E` when `v` loses `R` neighbors in `Q` and gains `M`
non-adjacent neighbors via `E`. -/
lemma induceAddEdges_degree_sub_add {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V) (E : Finset (Sym2 V))
    (v : {v : V // v ∉ Q}) (R M : Finset V)
    (hR : ∀ u : V, (G.Adj v.1 u ∧ u ∈ Q) ↔ u ∈ R)
    (hM : ∀ u : V, (u ∉ Q ∧ u ≠ v.1 ∧ s(v.1, u) ∈ E) ↔ u ∈ M)
    (hdisj : ∀ u ∈ M, ¬G.Adj v.1 u) :
    (induceAddEdges G Q E).degree v = G.degree v.1 - R.card + M.card := by
  rw [induceAddEdges_degree]
  have hfilt : Finset.univ.filter (fun u : V => u ∉ Q ∧ u ≠ v.1 ∧ s(v.1, u) ∈ E) = M := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hM u
  rw [hfilt, Finset.card_union_of_disjoint]
  · rw [card_neighborFinset_sdiff_eq G v.1 Q R hR]
  · rw [Finset.disjoint_left]
    intro u hu1 hu2
    exact hdisj u hu2 ((SimpleGraph.mem_neighborFinset G v.1 u).mp (Finset.mem_sdiff.mp hu1).1)


/-!
### Section 6.5: High-Leverage Reusable Reduction Shortcuts (for Claims 5–7 and `t ≥ 7`)
-/

/-- Exact degree formula in `induceAddEdges G Q {s(a, b)}` at `a` when `a, b ∉ Q`, `a ≠ b`, `¬G.Adj a b`. -/
lemma induceAddEdges_deg_pair_left {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V)
    {a b : V} (haQ : a ∉ Q) (hbQ : b ∉ Q) (hab : a ≠ b) (hnadj : ¬G.Adj a b) :
    (induceAddEdges G Q {s(a, b)}).degree ⟨a, haQ⟩ = (G.neighborFinset a \ Q).card + 1 := by
  rw [induceAddEdges_degree]
  have hf : Finset.univ.filter (fun u : V => u ∉ Q ∧ u ≠ a ∧ s(a, u) ∈ ({s(a, b)} : Finset (Sym2 V))) = {b} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]
    constructor
    · rintro ⟨_, _, ⟨_, rfl⟩ | ⟨h1, _⟩⟩
      · rfl
      · exact (hab h1).elim
    · rintro rfl
      exact ⟨hbQ, hab.symm, Or.inl rfl⟩
  rw [hf, Finset.card_union_of_disjoint]
  · simp
  · rw [Finset.disjoint_right]
    intro u hu
    rw [Finset.mem_singleton.mp hu, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset]
    exact fun h => hnadj h.1

/-- Exact degree formula in `induceAddEdges G Q {s(a, b)}` at `b`. -/
lemma induceAddEdges_deg_pair_right {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V)
    {a b : V} (haQ : a ∉ Q) (hbQ : b ∉ Q) (hab : a ≠ b) (hnadj : ¬G.Adj a b) :
    (induceAddEdges G Q {s(a, b)}).degree ⟨b, hbQ⟩ = (G.neighborFinset b \ Q).card + 1 := by
  have heq : ({s(a, b)} : Finset (Sym2 V)) = {s(b, a)} := by
    ext e; simp [Sym2.eq_swap]
  rw [heq]
  exact induceAddEdges_deg_pair_left G Q hbQ haQ hab.symm (fun h => hnadj h.symm)

/-- Degree formula in `induceAddEdges G Q {s(a, b)}` at `v ∉ {a, b}`. -/
lemma induceAddEdges_deg_pair_other {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V)
    {a b : V} (v : {x : V // x ∉ Q}) (hva : v.1 ≠ a) (hvb : v.1 ≠ b) :
    (induceAddEdges G Q {s(a, b)}).degree v = (G.neighborFinset v.1 \ Q).card := by
  rw [induceAddEdges_degree]
  have hf : Finset.univ.filter (fun u : V => u ∉ Q ∧ u ≠ v.1 ∧ s(v.1, u) ∈ ({s(a, b)} : Finset (Sym2 V))) = ∅ := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      Finset.mem_singleton, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]
    rintro ⟨_, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩
    · exact hva h1
    · exact hvb h1
  rw [hf, Finset.union_empty]

/-- Exact degree formula in `induceAddEdges G Q {s(a, c), s(b, c)}` at `a`. -/
lemma induceAddEdges_deg_star2_left {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V)
    {a b c : V} (haQ : a ∉ Q) (hcQ : c ∉ Q) (hab : a ≠ b) (hac : a ≠ c) (hnac : ¬G.Adj a c) :
    (induceAddEdges G Q {s(a, c), s(b, c)}).degree ⟨a, haQ⟩ = (G.neighborFinset a \ Q).card + 1 := by
  rw [induceAddEdges_degree]
  have hf : Finset.univ.filter (fun u : V => u ∉ Q ∧ u ≠ a ∧ s(a, u) ∈ ({s(a, c), s(b, c)} : Finset (Sym2 V))) = {c} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
      Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]
    constructor
    · rintro ⟨_, _, (⟨_, rfl⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨h1, _⟩)⟩
      · rfl
      · exact (hac h1).elim
      · exact (hab h1).elim
      · exact (hac h1).elim
    · rintro rfl
      exact ⟨hcQ, hac.symm, Or.inl (Or.inl rfl)⟩
  rw [hf, Finset.card_union_of_disjoint]
  · simp
  · rw [Finset.disjoint_right]
    intro u hu
    rw [Finset.mem_singleton.mp hu, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset]
    exact fun h => hnac h.1

/-- Exact degree formula in `induceAddEdges G Q {s(a, c), s(b, c)}` at `b`. -/
lemma induceAddEdges_deg_star2_right {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V)
    {a b c : V} (hbQ : b ∉ Q) (hcQ : c ∉ Q) (hab : a ≠ b) (hbc : b ≠ c) (hnbc : ¬G.Adj b c) :
    (induceAddEdges G Q {s(a, c), s(b, c)}).degree ⟨b, hbQ⟩ = (G.neighborFinset b \ Q).card + 1 := by
  have heq : ({s(a, c), s(b, c)} : Finset (Sym2 V)) = {s(b, c), s(a, c)} := Finset.pair_comm _ _
  rw [heq]
  exact induceAddEdges_deg_star2_left G Q hbQ hcQ hab.symm hbc hnbc

/-- Exact degree formula in `induceAddEdges G Q {s(a, c), s(b, c)}` at center `c`. -/
lemma induceAddEdges_deg_star2_center {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V)
    {a b c : V} (haQ : a ∉ Q) (hbQ : b ∉ Q) (hcQ : c ∉ Q)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hnac : ¬G.Adj a c) (hnbc : ¬G.Adj b c) :
    (induceAddEdges G Q {s(a, c), s(b, c)}).degree ⟨c, hcQ⟩ = (G.neighborFinset c \ Q).card + 2 := by
  rw [induceAddEdges_degree]
  have hf : Finset.univ.filter (fun u : V => u ∉ Q ∧ u ≠ c ∧ s(c, u) ∈ ({s(a, c), s(b, c)} : Finset (Sym2 V))) = {a, b} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
      Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]
    constructor
    · rintro ⟨_, _, (⟨h1, _⟩ | ⟨_, rfl⟩) | (⟨h1, _⟩ | ⟨_, rfl⟩)⟩
      · exact (hac.symm h1).elim
      · exact Or.inl rfl
      · exact (hbc.symm h1).elim
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨haQ, hac, Or.inl (Or.inr rfl)⟩
      · exact ⟨hbQ, hbc, Or.inr (Or.inr rfl)⟩
  rw [hf, Finset.card_union_of_disjoint, Finset.card_pair hab]
  rw [Finset.disjoint_right]
  intro u hu
  rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset]
  rcases Finset.mem_insert.mp hu with rfl | hu'
  · exact fun h => hnac h.1.symm
  · rw [Finset.mem_singleton.mp hu']; exact fun h => hnbc h.1.symm

/-- Degree formula in `induceAddEdges G Q {s(a, c), s(b, c)}` at `v ∉ {a, b, c}`. -/
lemma induceAddEdges_deg_star2_other {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V)
    {a b c : V} (v : {x : V // x ∉ Q}) (hva : v.1 ≠ a) (hvb : v.1 ≠ b) (hvc : v.1 ≠ c) :
    (induceAddEdges G Q {s(a, c), s(b, c)}).degree v = (G.neighborFinset v.1 \ Q).card := by
  rw [induceAddEdges_degree]
  have hf : Finset.univ.filter (fun u : V => u ∉ Q ∧ u ≠ v.1 ∧ s(v.1, u) ∈ ({s(a, c), s(b, c)} : Finset (Sym2 V))) = ∅ := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      Finset.mem_insert, Finset.mem_singleton, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]
    rintro ⟨_, _, (⟨h1, _⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨h1, _⟩)⟩
    · exact hva h1
    · exact hvc h1
    · exact hvb h1
    · exact hvc h1
  rw [hf, Finset.union_empty]

lemma induceAddEdges_empty_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V) (v : {x : V // x ∉ Q}) :
    (induceAddEdges G Q ∅).degree v = (G.neighborFinset v.1 \ Q).card := by
  rw [induceAddEdges_degree]
  have hf : Finset.univ.filter (fun u : V => u ∉ Q ∧ u ≠ v.1 ∧ s(v.1, u) ∈ (∅ : Finset (Sym2 V))) = ∅ := by
    ext u; simp
  rw [hf, Finset.union_empty]

lemma induceAddEdges_empty_adj {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (Q : Finset V) (a b : {x : V // x ∉ Q}) :
    (induceAddEdges G Q ∅).Adj a b ↔ G.Adj a.1 b.1 := by
  simp [induceAddEdges]

/-- Automatic `IsLamWei` for `induceAddEdges G Q {s(a, b)}` when every vertex `v ∉ Q` has
`G'.degree v = G.degree v.1` (adding one single edge to independent `S₂` can create at most a `P₂`). -/
lemma isLamWei_induceAddEdges_degEq_pair {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hminG : ∀ v : V, 2 ≤ G.degree v) (hindG : IsIndepS2 G)
    (Q : Finset V) {a b : V}
    (hdeg_all : ∀ v : {x : V // x ∉ Q}, (induceAddEdges G Q {s(a, b)}).degree v = G.degree v.1) :
    IsLamWei (induceAddEdges G Q {s(a, b)}) := by
  refine ⟨fun v => by rw [hdeg_all]; exact hminG v.1, fun v hv u w hvu hvw hu hw => ?_⟩
  rw [hdeg_all] at hv hu hw
  have hvuE : s(v.1, u.1) = s(a, b) := by
    rcases hvu with hG | ⟨_, hE⟩
    · exact (hindG v.1 u.1 hG hv hu).elim
    · exact Finset.mem_singleton.mp hE
  have hvwE : s(v.1, w.1) = s(a, b) := by
    rcases hvw with hG | ⟨_, hE⟩
    · exact (hindG v.1 w.1 hG hv hw).elim
    · exact Finset.mem_singleton.mp hE
  have hpair := hvuE.trans hvwE.symm
  simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hpair
  rcases hpair with ⟨_, huw⟩ | ⟨hvw', huv'⟩
  · exact Subtype.ext huw
  · exact Subtype.ext (huv'.trans hvw')

/-- Automatic `IsLamWei` for `induceAddEdges G Q E` when every vertex of degree 2 in `G'` had degree 2
in `G`, and every edge in `E` has at least one endpoint of degree `≥ 3` in `G` (so `S₂(G')` stays independent!). -/
lemma isLamWei_induceAddEdges_of_noS2Edge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hindG : IsIndepS2 G) (Q : Finset V) (E : Finset (Sym2 V))
    (hmin' : ∀ v : {x : V // x ∉ Q}, 2 ≤ (induceAddEdges G Q E).degree v)
    (hdeg2_imp : ∀ v : {x : V // x ∉ Q}, (induceAddEdges G Q E).degree v = 2 → G.degree v.1 = 2)
    (hnoS2 : ∀ u w : {x : V // x ∉ Q}, s(u.1, w.1) ∈ E → G.degree u.1 = 2 → G.degree w.1 = 2 → False) :
    IsLamWei (induceAddEdges G Q E) := by
  refine ⟨hmin', fun v hv u _ hvu _ hu _ => ?_⟩
  have hvG := hdeg2_imp v hv
  have huG := hdeg2_imp u hu
  rcases hvu with hG | ⟨_, hE⟩
  · exact (hindG v.1 u.1 hG hvG huG).elim
  · exact (hnoS2 v u hE hvG huG).elim

/-- One-liner `attachZ` closer when `A_raw = S_raw = {a}` (a single vertex absorbs all edges from `Q`)
and `a` has at least 1 neighbor outside `Q`. `IsLamWei` is 100% automatic! -/
lemma close_by_induce_attachZ_single {n : ℕ} (ih : LWIndHyp n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hminG : ∀ v : Fin n, 2 ≤ G.degree v) (hindG : IsIndepS2 G)
    {Q D₀ : Finset (Fin n)} {a : Fin n} {k : ℕ}
    (haQ : a ∉ Q) (hQ5 : 5 ≤ Q.card) (h2k : 2 * k ≤ Q.card) (hD0card : D₀.card ≤ k)
    (hdomQ : ∀ q ∈ Q, ∃ d ∈ D₀, G.Adj d q)
    (hdomA : ∃ d ∈ D₀, G.Adj d a)
    (hQ_to_a : ∀ v : Fin n, v ∉ Q → (∃ q ∈ Q, G.Adj v q) → v = a)
    (ha_out : 1 ≤ (G.neighborFinset a \ Q).card) :
    2 * totalDominationNumber G ≤ n := by
  refine close_by_induce_attachZ ih hminG hindG (Q := Q) (A_raw := {a}) (D₀ := D₀) (S_raw := {a}) (k := k)
    ⟨a, by simp⟩ (by simp [haQ]) hQ5 h2k hD0card hdomQ
    (fun a' ha' => by rw [Finset.mem_singleton.mp ha']; exact hdomA)
    (fun v hvQ h => by simp [hQ_to_a v hvQ h]) (by simp) ?_ ?_ ?_
  · intro v _ hvS; rw [Finset.mem_singleton.mp hvS]; simp only [Finset.mem_singleton, ↓reduceIte]; omega
  · intro v _ hvS hv2 u w huQ hwQ hvu hvw _ _
    rw [Finset.mem_singleton.mp hvS] at hv2 hvu hvw
    simp only [Finset.mem_singleton, ↓reduceIte] at hv2
    have hcard1 : (G.neighborFinset a \ Q).card = 1 := by omega
    obtain ⟨t, ht⟩ := Finset.card_eq_one.mp hcard1
    have hu_m : u ∈ G.neighborFinset a \ Q := Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hvu, huQ⟩
    have hw_m : w ∈ G.neighborFinset a \ Q := Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hvw, hwQ⟩
    rw [ht, Finset.mem_singleton] at hu_m hw_m
    exact hu_m.trans hw_m.symm
  · intro _ _ _ _ u w _ huS _ hwS _ _ _ _
    rw [Finset.mem_singleton.mp huS, Finset.mem_singleton.mp hwS]

/-- One-liner `attachX` closer when `A_raw = S_raw = {a}` and `a` has at least 1 neighbor outside `Q`. -/
lemma close_by_induce_attachX_single {n : ℕ} (ih : LWIndHyp n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hminG : ∀ v : Fin n, 2 ≤ G.degree v) (hindG : IsIndepS2 G)
    {Q : Finset (Fin n)} {a : Fin n} {k : ℕ}
    (haQ : a ∉ Q) (hQ4 : 4 ≤ Q.card) (h2k : 2 * k + 1 ≤ Q.card)
    (hext : ∃ D₀ : Finset (Fin n), D₀.card ≤ k ∧
      (∀ q ∈ Q, G.Adj a q ∨ ∃ d ∈ D₀, G.Adj d q) ∧ (∃ d ∈ D₀, G.Adj d a))
    (hQ_to_a : ∀ v : Fin n, v ∉ Q → (∃ q ∈ Q, G.Adj v q) → v = a)
    (ha_out : 1 ≤ (G.neighborFinset a \ Q).card) :
    2 * totalDominationNumber G ≤ n := by
  refine close_by_induce_attachX ih hminG hindG (Q := Q) (A_raw := {a}) (S_raw := {a}) (k := k)
    ⟨a, by simp⟩ (by simp [haQ]) hQ4 h2k
    (fun a' ha' => by
      rw [Finset.mem_singleton.mp ha']
      obtain ⟨D₀, hD0, hq, ha⟩ := hext
      exact ⟨D₀, hD0, hq, fun x hx => by rw [Finset.mem_singleton.mp hx]; exact ha⟩)
    (fun v hvQ h => by simp [hQ_to_a v hvQ h]) (by simp) ?_ ?_ ?_
  · intro v _ hvS; rw [Finset.mem_singleton.mp hvS]; simp only [Finset.mem_singleton, ↓reduceIte]; omega
  · intro v _ hvS hv2 u w huQ hwQ hvu hvw _ _
    rw [Finset.mem_singleton.mp hvS] at hv2 hvu hvw
    simp only [Finset.mem_singleton, ↓reduceIte] at hv2
    have hcard1 : (G.neighborFinset a \ Q).card = 1 := by omega
    obtain ⟨t, ht⟩ := Finset.card_eq_one.mp hcard1
    have hu_m : u ∈ G.neighborFinset a \ Q := Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hvu, huQ⟩
    have hw_m : w ∈ G.neighborFinset a \ Q := Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hvw, hwQ⟩
    rw [ht, Finset.mem_singleton] at hu_m hw_m
    exact hu_m.trans hw_m.symm
  · intro _ _ _ _ u w _ huS _ hwS _ _ _ _
    rw [Finset.mem_singleton.mp huS, Finset.mem_singleton.mp hwS]

/-- One-liner `attachZ` closer when `A_raw = S_raw` and every `v ∈ A_raw` preserves its exact degree
(loses 1 neighbor in `Q`, gains 1 from `z`). `IsLamWei` is 100% automatic from `hindG`! -/
lemma close_by_induce_attachZ_degEq {n : ℕ} (ih : LWIndHyp n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hminG : ∀ v : Fin n, 2 ≤ G.degree v) (hindG : IsIndepS2 G)
    {Q A_raw D₀ : Finset (Fin n)} {k : ℕ}
    (hA_ne : A_raw.Nonempty) (hAQ : Disjoint A_raw Q)
    (hQ5 : 5 ≤ Q.card) (h2k : 2 * k ≤ Q.card) (hD0card : D₀.card ≤ k)
    (hdomQ : ∀ q ∈ Q, ∃ d ∈ D₀, G.Adj d q)
    (hdomA : ∀ a ∈ A_raw, ∃ d ∈ D₀, G.Adj d a)
    (hQ_in_A : ∀ v : Fin n, v ∉ Q → (∃ q ∈ Q, G.Adj v q) → v ∈ A_raw)
    (hdeg_A : ∀ a ∈ A_raw, (G.neighborFinset a \ Q).card + 1 = G.degree a) :
    2 * totalDominationNumber G ≤ n := by
  have hdeg_all : ∀ v : Fin n, v ∉ Q →
      (G.neighborFinset v \ Q).card + (if v ∈ A_raw then 1 else 0) = G.degree v := by
    intro v hvQ
    by_cases hvA : v ∈ A_raw
    · rw [if_pos hvA]; exact hdeg_A v hvA
    · rw [if_neg hvA, Nat.add_zero]
      have : G.neighborFinset v \ Q = G.neighborFinset v := by
        ext u; simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, and_iff_left_iff_imp]
        intro hG huQ; exact hvA (hQ_in_A v hvQ ⟨u, huQ, hG⟩)
      rw [this, SimpleGraph.card_neighborFinset_eq_degree]
  refine close_by_induce_attachZ ih hminG hindG hA_ne hAQ hQ5 h2k hD0card hdomQ hdomA
    hQ_in_A (fun _ h => h)
    (fun v hvQ _ => by rw [hdeg_all v hvQ]; exact hminG v)
    (fun v hvQ _ hv2 u _ huQ _ hvu _ hu2 _ => by
      rw [hdeg_all v hvQ] at hv2; rw [hdeg_all u huQ] at hu2
      exact (hindG v u hvu hv2 hu2).elim)
    (fun v _ _ hvG u _ huQ _ _ _ hvu _ hu2 _ => by
      rw [hdeg_all u huQ] at hu2
      exact (hindG v u hvu hvG hu2).elim)

/-- One-liner `attachX` closer when `A_raw = S_raw` and every `v ∈ A_raw` preserves its exact degree. -/
lemma close_by_induce_attachX_degEq {n : ℕ} (ih : LWIndHyp n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hminG : ∀ v : Fin n, 2 ≤ G.degree v) (hindG : IsIndepS2 G)
    {Q A_raw : Finset (Fin n)} {k : ℕ}
    (hA_ne : A_raw.Nonempty) (hAQ : Disjoint A_raw Q)
    (hQ4 : 4 ≤ Q.card) (h2k : 2 * k + 1 ≤ Q.card)
    (hext : ∀ a ∈ A_raw, ∃ D₀ : Finset (Fin n), D₀.card ≤ k ∧
      (∀ q ∈ Q, G.Adj a q ∨ ∃ d ∈ D₀, G.Adj d q) ∧
      (∀ a' ∈ A_raw, ∃ d ∈ D₀, G.Adj d a'))
    (hQ_in_A : ∀ v : Fin n, v ∉ Q → (∃ q ∈ Q, G.Adj v q) → v ∈ A_raw)
    (hdeg_A : ∀ a ∈ A_raw, (G.neighborFinset a \ Q).card + 1 = G.degree a) :
    2 * totalDominationNumber G ≤ n := by
  have hdeg_all : ∀ v : Fin n, v ∉ Q →
      (G.neighborFinset v \ Q).card + (if v ∈ A_raw then 1 else 0) = G.degree v := by
    intro v hvQ
    by_cases hvA : v ∈ A_raw
    · rw [if_pos hvA]; exact hdeg_A v hvA
    · rw [if_neg hvA, Nat.add_zero]
      have : G.neighborFinset v \ Q = G.neighborFinset v := by
        ext u; simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, and_iff_left_iff_imp]
        intro hG huQ; exact hvA (hQ_in_A v hvQ ⟨u, huQ, hG⟩)
      rw [this, SimpleGraph.card_neighborFinset_eq_degree]
  refine close_by_induce_attachX ih hminG hindG hA_ne hAQ hQ4 h2k hext
    hQ_in_A (fun _ h => h)
    (fun v hvQ _ => by rw [hdeg_all v hvQ]; exact hminG v)
    (fun v hvQ _ hv2 u _ huQ _ hvu _ hu2 _ => by
      rw [hdeg_all v hvQ] at hv2; rw [hdeg_all u huQ] at hu2
      exact (hindG v u hvu hv2 hu2).elim)
    (fun v _ _ hvG u _ huQ _ _ _ hvu _ hu2 _ => by
      rw [hdeg_all u huQ] at hu2
      exact (hindG v u hvu hvG hu2).elim)

/-- One-liner `blockReduction` closer for `G' = induceAddEdges G Q {s(a, b)}`!
Requires three small dominating blocks `D_a, D_b, D_none` (each of size `≤ k`, with `2 * k ≤ Q.card`):
- `D_a` dominates `Q` (with `a` already in `D'`), plus `a` and `b` (or `b` alone if `a` is already dominated? We require `D_a` dominates `a` and `b` for simplicity, or `a` only needs domination from `D_a` if `b` was its only `D'`-neighbor!).
Actually: if `a ∈ D'`, then `b` might have relied on `s(a, b)` to be dominated, and `a` might have relied on `s(b, a)` if `b ∈ D'` too — so `D_a` dominating `{a, b}` and `Q \ N(a)` handles BOTH `a ∈ D', b ∉ D'` AND `a ∈ D', b ∈ D'`! -/
lemma close_by_block_pair {n : ℕ} (ih : LWIndHyp n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {Q : Finset (Fin n)} {a b : Fin n} {k : ℕ}
    (haQ : a ∉ Q) (hbQ : b ∉ Q) (hQne : Q.Nonempty) (h2k : 2 * k ≤ Q.card)
    (hLW' : IsLamWei (induceAddEdges G Q {s(a, b)}))
    {Dab Da Db D0 : Finset (Fin n)}
    (hDab_card : Dab.card ≤ k) (hDa_card : Da.card ≤ k) (hDb_card : Db.card ≤ k) (hD0_card : D0.card ≤ k)
    (hDab_Q : ∀ q ∈ Q, G.Adj a q ∨ G.Adj b q ∨ ∃ d ∈ Dab, G.Adj d q)
    (hDab_ab : (∃ d ∈ Dab, G.Adj d a) ∧ (∃ d ∈ Dab, G.Adj d b))
    (hDa_Q : ∀ q ∈ Q, G.Adj a q ∨ ∃ d ∈ Da, G.Adj d q)
    (hDa_b : ∃ d ∈ Da, G.Adj d b)
    (hDb_Q : ∀ q ∈ Q, G.Adj b q ∨ ∃ d ∈ Db, G.Adj d q)
    (hDb_a : ∃ d ∈ Db, G.Adj d a)
    (hD0_Q : ∀ q ∈ Q, ∃ d ∈ D0, G.Adj d q) :
    2 * totalDominationNumber G ≤ n := by
  let E : Finset (Sym2 (Fin n)) := {s(a, b)}
  let G' := induceAddEdges G Q E
  refine close_by_block ih G' hQne hLW' h2k ?_
  refine totalDominationNumber_le_of_blockReduction (hasNoIsolated_of_two_le_degree hLW'.1)
    (fun D' hD' => ?_)
  by_cases haD : ⟨a, haQ⟩ ∈ D'
  · by_cases hbD : ⟨b, hbQ⟩ ∈ D'
    · refine ⟨Dab, hDab_card, fun v => ?_⟩
      by_cases hvQ : v ∈ Q
      · rcases hDab_Q v hvQ with haq | hbq | ⟨d, hd, hdv⟩
        · exact ⟨a, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨⟨a, haQ⟩, haD, rfl⟩), haq⟩
        · exact ⟨b, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨⟨b, hbQ⟩, hbD, rfl⟩), hbq⟩
        · exact ⟨d, Finset.mem_union_right _ hd, hdv⟩
      · by_cases hva : v = a
        · subst hva; obtain ⟨d, hd, hda⟩ := hDab_ab.1; exact ⟨d, Finset.mem_union_right _ hd, hda⟩
        · by_cases hvb : v = b
          · subst hvb; obtain ⟨d, hd, hdb⟩ := hDab_ab.2; exact ⟨d, Finset.mem_union_right _ hd, hdb⟩
          · obtain ⟨d', hd', hd'v⟩ := hD' ⟨v, hvQ⟩
            rcases hd'v with hG | ⟨_, hE⟩
            · exact ⟨d'.1, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨d', hd', rfl⟩), hG⟩
            · simp only [E, Finset.mem_singleton, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hE
              rcases hE with ⟨_, h⟩ | ⟨_, h⟩
              · exact (hvb h).elim
              · exact (hva h).elim
    · refine ⟨Da, hDa_card, fun v => ?_⟩
      by_cases hvQ : v ∈ Q
      · rcases hDa_Q v hvQ with haq | ⟨d, hd, hdv⟩
        · exact ⟨a, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨⟨a, haQ⟩, haD, rfl⟩), haq⟩
        · exact ⟨d, Finset.mem_union_right _ hd, hdv⟩
      · by_cases hvb : v = b
        · subst hvb; obtain ⟨d, hd, hdb⟩ := hDa_b; exact ⟨d, Finset.mem_union_right _ hd, hdb⟩
        · obtain ⟨d', hd', hd'v⟩ := hD' ⟨v, hvQ⟩
          rcases hd'v with hG | ⟨_, hE⟩
          · exact ⟨d'.1, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨d', hd', rfl⟩), hG⟩
          · simp only [E, Finset.mem_singleton, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hE
            rcases hE with ⟨_, h⟩ | ⟨h1, _⟩
            · exact (hvb h).elim
            · exact (hbD ((Subtype.ext h1 : d' = ⟨b, hbQ⟩) ▸ hd')).elim
  · by_cases hbD : ⟨b, hbQ⟩ ∈ D'
    · refine ⟨Db, hDb_card, fun v => ?_⟩
      by_cases hvQ : v ∈ Q
      · rcases hDb_Q v hvQ with hbq | ⟨d, hd, hdv⟩
        · exact ⟨b, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨⟨b, hbQ⟩, hbD, rfl⟩), hbq⟩
        · exact ⟨d, Finset.mem_union_right _ hd, hdv⟩
      · by_cases hva : v = a
        · subst hva; obtain ⟨d, hd, hda⟩ := hDb_a; exact ⟨d, Finset.mem_union_right _ hd, hda⟩
        · obtain ⟨d', hd', hd'v⟩ := hD' ⟨v, hvQ⟩
          rcases hd'v with hG | ⟨_, hE⟩
          · exact ⟨d'.1, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨d', hd', rfl⟩), hG⟩
          · simp only [E, Finset.mem_singleton, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hE
            rcases hE with ⟨h1, _⟩ | ⟨_, h⟩
            · exact (haD ((Subtype.ext h1 : d' = ⟨a, haQ⟩) ▸ hd')).elim
            · exact (hva h).elim
    · refine ⟨D0, hD0_card, fun v => ?_⟩
      by_cases hvQ : v ∈ Q
      · obtain ⟨d, hd, hdv⟩ := hD0_Q v hvQ
        exact ⟨d, Finset.mem_union_right _ hd, hdv⟩
      · obtain ⟨d', hd', hd'v⟩ := hD' ⟨v, hvQ⟩
        rcases hd'v with hG | ⟨_, hE⟩
        · exact ⟨d'.1, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨d', hd', rfl⟩), hG⟩
        · simp only [E, Finset.mem_singleton, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hE
          rcases hE with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact (haD ((Subtype.ext h1 : d' = ⟨a, haQ⟩) ▸ hd')).elim
          · exact (hbD ((Subtype.ext h1 : d' = ⟨b, hbQ⟩) ▸ hd')).elim

/-- One-liner `blockReduction` closer for `G' = induceAddEdges G Q {s(a, c), s(b, c)}`! -/
lemma close_by_block_star2 {n : ℕ} (ih : LWIndHyp n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {Q : Finset (Fin n)} {a b c : Fin n} {k : ℕ}
    (haQ : a ∉ Q) (hbQ : b ∉ Q) (hcQ : c ∉ Q) (hQne : Q.Nonempty) (h2k : 2 * k ≤ Q.card)
    (hLW' : IsLamWei (induceAddEdges G Q {s(a, c), s(b, c)}))
    {Dboth Dc Dab D0 : Finset (Fin n)}
    (hDboth_card : Dboth.card ≤ k) (hDc_card : Dc.card ≤ k)
    (hDab_card : Dab.card ≤ k) (hD0_card : D0.card ≤ k)
    (hDboth_Q : ∀ q ∈ Q, G.Adj c q ∨ (G.Adj a q ∧ G.Adj b q) ∨ ∃ d ∈ Dboth, G.Adj d q)
    (hDboth_abc : (∃ d ∈ Dboth, G.Adj d a) ∧ (∃ d ∈ Dboth, G.Adj d b) ∧ (∃ d ∈ Dboth, G.Adj d c))
    (hDc_Q : ∀ q ∈ Q, G.Adj c q ∨ ∃ d ∈ Dc, G.Adj d q)
    (hDc_ab : (∃ d ∈ Dc, G.Adj d a) ∧ (∃ d ∈ Dc, G.Adj d b))
    (hDab_Q : ∀ q ∈ Q, (G.Adj a q ∧ G.Adj b q) ∨ ∃ d ∈ Dab, G.Adj d q)
    (hDab_c : ∃ d ∈ Dab, G.Adj d c)
    (hD0_Q : ∀ q ∈ Q, ∃ d ∈ D0, G.Adj d q) :
    2 * totalDominationNumber G ≤ n := by
  let E : Finset (Sym2 (Fin n)) := {s(a, c), s(b, c)}
  let G' := induceAddEdges G Q E
  refine close_by_block ih G' hQne hLW' h2k ?_
  refine totalDominationNumber_le_of_blockReduction (hasNoIsolated_of_two_le_degree hLW'.1)
    (fun D' hD' => ?_)
  by_cases hcD : ⟨c, hcQ⟩ ∈ D'
  · by_cases habD : ⟨a, haQ⟩ ∈ D' ∨ ⟨b, hbQ⟩ ∈ D'
    · refine ⟨Dboth, hDboth_card, fun v => ?_⟩
      by_cases hvQ : v ∈ Q
      · rcases hDboth_Q v hvQ with hcq | ⟨haq, hbq⟩ | ⟨d, hd, hdv⟩
        · exact ⟨c, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨⟨c, hcQ⟩, hcD, rfl⟩), hcq⟩
        · rcases habD with haD | hbD
          · exact ⟨a, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨⟨a, haQ⟩, haD, rfl⟩), haq⟩
          · exact ⟨b, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨⟨b, hbQ⟩, hbD, rfl⟩), hbq⟩
        · exact ⟨d, Finset.mem_union_right _ hd, hdv⟩
      · by_cases hva : v = a
        · subst hva; obtain ⟨d, hd, hda⟩ := hDboth_abc.1; exact ⟨d, Finset.mem_union_right _ hd, hda⟩
        · by_cases hvb : v = b
          · subst hvb; obtain ⟨d, hd, hdb⟩ := hDboth_abc.2.1; exact ⟨d, Finset.mem_union_right _ hd, hdb⟩
          · by_cases hvc : v = c
            · subst hvc; obtain ⟨d, hd, hdc⟩ := hDboth_abc.2.2; exact ⟨d, Finset.mem_union_right _ hd, hdc⟩
            · obtain ⟨d', hd', hd'v⟩ := hD' ⟨v, hvQ⟩
              rcases hd'v with hG | ⟨_, hE⟩
              · exact ⟨d'.1, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨d', hd', rfl⟩), hG⟩
              · simp only [E, Finset.mem_insert, Finset.mem_singleton, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hE
                rcases hE with (⟨_, h⟩ | ⟨_, h⟩) | (⟨_, h⟩ | ⟨_, h⟩)
                · exact (hvc h).elim
                · exact (hva h).elim
                · exact (hvc h).elim
                · exact (hvb h).elim
    · push Not at habD
      refine ⟨Dc, hDc_card, fun v => ?_⟩
      by_cases hvQ : v ∈ Q
      · rcases hDc_Q v hvQ with hcq | ⟨d, hd, hdv⟩
        · exact ⟨c, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨⟨c, hcQ⟩, hcD, rfl⟩), hcq⟩
        · exact ⟨d, Finset.mem_union_right _ hd, hdv⟩
      · by_cases hva : v = a
        · subst hva; obtain ⟨d, hd, hda⟩ := hDc_ab.1; exact ⟨d, Finset.mem_union_right _ hd, hda⟩
        · by_cases hvb : v = b
          · subst hvb; obtain ⟨d, hd, hdb⟩ := hDc_ab.2; exact ⟨d, Finset.mem_union_right _ hd, hdb⟩
          · obtain ⟨d', hd', hd'v⟩ := hD' ⟨v, hvQ⟩
            rcases hd'v with hG | ⟨_, hE⟩
            · exact ⟨d'.1, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨d', hd', rfl⟩), hG⟩
            · simp only [E, Finset.mem_insert, Finset.mem_singleton, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hE
              rcases hE with (⟨h1, _⟩ | ⟨_, h⟩) | (⟨h1, _⟩ | ⟨_, h⟩)
              · exact (habD.1 ((Subtype.ext h1 : d' = ⟨a, haQ⟩) ▸ hd')).elim
              · exact (hva h).elim
              · exact (habD.2 ((Subtype.ext h1 : d' = ⟨b, hbQ⟩) ▸ hd')).elim
              · exact (hvb h).elim
  · by_cases habD : ⟨a, haQ⟩ ∈ D' ∨ ⟨b, hbQ⟩ ∈ D'
    · refine ⟨Dab, hDab_card, fun v => ?_⟩
      by_cases hvQ : v ∈ Q
      · rcases hDab_Q v hvQ with ⟨haq, hbq⟩ | ⟨d, hd, hdv⟩
        · rcases habD with haD | hbD
          · exact ⟨a, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨⟨a, haQ⟩, haD, rfl⟩), haq⟩
          · exact ⟨b, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨⟨b, hbQ⟩, hbD, rfl⟩), hbq⟩
        · exact ⟨d, Finset.mem_union_right _ hd, hdv⟩
      · by_cases hvc : v = c
        · subst hvc; obtain ⟨d, hd, hdc⟩ := hDab_c; exact ⟨d, Finset.mem_union_right _ hd, hdc⟩
        · obtain ⟨d', hd', hd'v⟩ := hD' ⟨v, hvQ⟩
          rcases hd'v with hG | ⟨_, hE⟩
          · exact ⟨d'.1, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨d', hd', rfl⟩), hG⟩
          · simp only [E, Finset.mem_insert, Finset.mem_singleton, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hE
            rcases hE with (⟨_, h⟩ | ⟨h1, _⟩) | (⟨_, h⟩ | ⟨h1, _⟩)
            · exact (hvc h).elim
            · exact (hcD ((Subtype.ext h1 : d' = ⟨c, hcQ⟩) ▸ hd')).elim
            · exact (hvc h).elim
            · exact (hcD ((Subtype.ext h1 : d' = ⟨c, hcQ⟩) ▸ hd')).elim
    · push Not at habD
      refine ⟨D0, hD0_card, fun v => ?_⟩
      by_cases hvQ : v ∈ Q
      · obtain ⟨d, hd, hdv⟩ := hD0_Q v hvQ; exact ⟨d, Finset.mem_union_right _ hd, hdv⟩
      · obtain ⟨d', hd', hd'v⟩ := hD' ⟨v, hvQ⟩
        rcases hd'v with hG | ⟨_, hE⟩
        · exact ⟨d'.1, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨d', hd', rfl⟩), hG⟩
        · simp only [E, Finset.mem_insert, Finset.mem_singleton, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hE
          rcases hE with (⟨h1, _⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨h1, _⟩)
          · exact (habD.1 ((Subtype.ext h1 : d' = ⟨a, haQ⟩) ▸ hd')).elim
          · exact (hcD ((Subtype.ext h1 : d' = ⟨c, hcQ⟩) ▸ hd')).elim
          · exact (habD.2 ((Subtype.ext h1 : d' = ⟨b, hbQ⟩) ▸ hd')).elim
          · exact (hcD ((Subtype.ext h1 : d' = ⟨c, hcQ⟩) ▸ hd')).elim


/-! ## 7.5. Additional Reusable Reduction & Degree Helpers for Claims 6, 7, and Girth ≥ 7 -/

/-- Vertices with different degrees are distinct. -/
lemma ne_of_deg_ne {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (h : G.degree u ≠ G.degree v) : u ≠ v :=
  fun heq => h (congrArg (fun x => G.degree x) heq)

/-- Exact adjacency characterization of `claim3Graph G v₁ v₂ y₁ y₂`. -/
lemma claim3Graph_adj_iff {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {v₁ v₂ y₁ y₂ : V} (hv12 : v₁ ≠ v₂) (a b : V) :
    (claim3Graph G v₁ v₂ y₁ y₂).Adj a b ↔
      (G.Adj a b ∧ s(a, b) ≠ s(v₁, y₁) ∧ s(a, b) ≠ s(v₂, y₂)) ∨
      (a = v₁ ∧ b = v₂) ∨ (a = v₂ ∧ b = v₁) := by
  unfold claim3Graph
  simp only [SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj, SimpleGraph.fromEdgeSet_adj,
    Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  constructor
  · rintro (h | ⟨h1, _⟩)
    · exact Or.inl h
    · rw [Sym2.eq_iff] at h1
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨by rw [Sym2.eq_iff]; exact Or.inl ⟨rfl, rfl⟩, hv12⟩
    · exact Or.inr ⟨by rw [Sym2.eq_iff]; exact Or.inr ⟨rfl, rfl⟩, hv12.symm⟩

/-- `claim3Graph` preserves or increases `totalDominationNumber` (Lam–Wei Lemma 1 + Lemma 2(iv))
and has exact degrees & neighborhoods, WITHOUT requiring `claim3Graph` itself to satisfy `IsLamWei`. -/
lemma claim3Graph_spec {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hLW : IsLamWei G) (hind : IsIndepS2 G)
    {v₁ v₂ w y₁ y₂ : V}
    (hv12 : v₁ ≠ v₂) (hy12 : y₁ ≠ y₂)
    (hd1 : G.degree v₁ = 2) (hd2 : G.degree v₂ = 2)
    (hN1 : ∀ x, G.Adj v₁ x ↔ x = w ∨ x = y₁)
    (hN2 : ∀ x, G.Adj v₂ x ↔ x = w ∨ x = y₂) :
    let G₀ := claim3Graph G v₁ v₂ y₁ y₂
    totalDominationNumber G ≤ totalDominationNumber G₀ ∧
    (∀ x, G₀.Adj v₁ x ↔ x = w ∨ x = v₂) ∧
    (∀ x, G₀.Adj v₂ x ↔ x = w ∨ x = v₁) ∧
    G₀.degree v₁ = 2 ∧
    G₀.degree v₂ = 2 ∧
    G₀.neighborFinset y₁ = (G.neighborFinset y₁).erase v₁ ∧
    G₀.degree y₁ = G.degree y₁ - 1 ∧
    G₀.neighborFinset y₂ = (G.neighborFinset y₂).erase v₂ ∧
    G₀.degree y₂ = G.degree y₂ - 1 ∧
    (∀ x, x ≠ v₁ → x ≠ v₂ → x ≠ y₁ → x ≠ y₂ →
      G₀.neighborFinset x = G.neighborFinset x ∧ G₀.degree x = G.degree x) := by
  intro G₀
  have hv1w : G.Adj v₁ w := (hN1 w).mpr (Or.inl rfl)
  have hv1y1 : G.Adj v₁ y₁ := (hN1 y₁).mpr (Or.inr rfl)
  have hv2w : G.Adj v₂ w := (hN2 w).mpr (Or.inl rfl)
  have hv2y2 : G.Adj v₂ y₂ := (hN2 y₂).mpr (Or.inr rfl)
  have hwy1 : w ≠ y₁ := by
    intro h; subst h
    have hnf : G.neighborFinset v₁ = {w} := by
      ext x; rw [SimpleGraph.mem_neighborFinset, hN1, Finset.mem_singleton]; tauto
    have := SimpleGraph.card_neighborFinset_eq_degree G v₁
    rw [hnf, Finset.card_singleton, hd1] at this; omega
  have hwy2 : w ≠ y₂ := by
    intro h; subst h
    have hnf : G.neighborFinset v₂ = {w} := by
      ext x; rw [SimpleGraph.mem_neighborFinset, hN2, Finset.mem_singleton]; tauto
    have := SimpleGraph.card_neighborFinset_eq_degree G v₂
    rw [hnf, Finset.card_singleton, hd2] at this; omega
  have hdy1_ge3 : 3 ≤ G.degree y₁ := by
    have := hLW.1 y₁; have := hind v₁ y₁ hv1y1 hd1; omega
  have hdy2_ge3 : 3 ≤ G.degree y₂ := by
    have := hLW.1 y₂; have := hind v₂ y₂ hv2y2 hd2; omega
  have hv1_ne_y1 : v₁ ≠ y₁ := hv1y1.ne
  have hv2_ne_y2 : v₂ ≠ y₂ := hv2y2.ne
  have hv1_ne_y2 : v₁ ≠ y₂ := ne_of_deg_ne G (by omega)
  have hv2_ne_y1 : v₂ ≠ y₁ := ne_of_deg_ne G (by omega)
  let G₁ := G.deleteEdges {s(v₁, y₁), s(v₂, y₂)}
  have hN1_G1 : ∀ x, G₁.Adj v₁ x ↔ x = w := by
    intro x
    simp only [G₁, SimpleGraph.deleteEdges_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
      Sym2.eq_iff, hN1]
    constructor
    · rintro ⟨rfl | rfl, hnot⟩
      · rfl
      · exact (hnot (by simp)).elim
    · rintro rfl
      refine ⟨Or.inl rfl, ?_⟩
      rintro ((⟨_, h⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩))
      · exact hwy1 h
      · exact hv1_ne_y1 h
      · exact hv12 h
      · exact hv1_ne_y2 h
  have hN2_G1 : ∀ x, G₁.Adj v₂ x ↔ x = w := by
    intro x
    simp only [G₁, SimpleGraph.deleteEdges_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
      Sym2.eq_iff, hN2]
    constructor
    · rintro ⟨rfl | rfl, hnot⟩
      · rfl
      · exact (hnot (by simp)).elim
    · rintro rfl
      refine ⟨Or.inl rfl, ?_⟩
      rintro ((⟨h, _⟩ | ⟨h, _⟩) | (⟨_, h⟩ | ⟨h, _⟩))
      · exact hv12.symm h
      · exact hv2_ne_y1 h
      · exact hwy2 h
      · exact hv2_ne_y2 h
  have hG0_adj : ∀ a b, G₀.Adj a b ↔ G₁.Adj a b ∨ (a = v₁ ∧ b = v₂) ∨ (a = v₂ ∧ b = v₁) := by
    intro a b
    simp only [G₀, claim3Graph, G₁, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj,
      Set.mem_singleton_iff, Sym2.eq_iff]
    constructor
    · rintro (h | ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), _⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hv12⟩
      · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hv12.symm⟩
  have hN1_G0 : ∀ x, G₀.Adj v₁ x ↔ x = w ∨ x = v₂ := by
    intro x; rw [hG0_adj, hN1_G1]
    constructor
    · rintro (rfl | ⟨_, rfl⟩ | ⟨h, _⟩); exact Or.inl rfl; exact Or.inr rfl; exact (hv12 h).elim
    · rintro (rfl | rfl); exact Or.inl rfl; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  have hN2_G0 : ∀ x, G₀.Adj v₂ x ↔ x = w ∨ x = v₁ := by
    intro x; rw [hG0_adj, hN2_G1]
    constructor
    · rintro (rfl | ⟨h, _⟩ | ⟨_, rfl⟩); exact Or.inl rfl; exact (hv12.symm h).elim; exact Or.inr rfl
    · rintro (rfl | rfl); exact Or.inl rfl; exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  have hdeg_v1 : G₀.degree v₁ = 2 := by
    have hcard : ({w, v₂} : Finset V).card = 2 := Finset.card_pair hv2w.ne.symm
    rw [← hcard]; exact degree_eq_card_of_adj_iff (fun x => by rw [hN1_G0, Finset.mem_insert, Finset.mem_singleton])
  have hdeg_v2 : G₀.degree v₂ = 2 := by
    have hcard : ({w, v₁} : Finset V).card = 2 := Finset.card_pair hv1w.ne.symm
    rw [← hcard]; exact degree_eq_card_of_adj_iff (fun x => by rw [hN2_G0, Finset.mem_insert, Finset.mem_singleton])
  have hnf_y1 : G₀.neighborFinset y₁ = (G.neighborFinset y₁).erase v₁ := by
    ext x
    rw [SimpleGraph.mem_neighborFinset, hG0_adj, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
    simp only [G₁, SimpleGraph.deleteEdges_adj, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff]
    constructor
    · rintro (⟨h1, hnot⟩ | ⟨h, _⟩ | ⟨h, _⟩)
      · exact ⟨fun hxv => hnot (by simp [hxv]), h1⟩
      · exact (hv1_ne_y1 h.symm).elim
      · exact (hv2_ne_y1 h.symm).elim
    · rintro ⟨hxv, h1⟩
      left; refine ⟨h1, ?_⟩
      rintro ((⟨h, _⟩ | ⟨_, h⟩) | (⟨h, _⟩ | ⟨h, _⟩))
      · exact hv1_ne_y1 h.symm
      · exact hxv h
      · exact hv2_ne_y1 h.symm
      · exact hy12 h
  have hdeg_y1 : G₀.degree y₁ = G.degree y₁ - 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
      hnf_y1, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G y₁ v₁).mpr hv1y1.symm)]
  have hnf_y2 : G₀.neighborFinset y₂ = (G.neighborFinset y₂).erase v₂ := by
    ext x
    rw [SimpleGraph.mem_neighborFinset, hG0_adj, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
    simp only [G₁, SimpleGraph.deleteEdges_adj, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff]
    constructor
    · rintro (⟨h1, hnot⟩ | ⟨h, _⟩ | ⟨h, _⟩)
      · exact ⟨fun hxv => hnot (by simp [hxv]), h1⟩
      · exact (hv1_ne_y2 h.symm).elim
      · exact (hv2_ne_y2 h.symm).elim
    · rintro ⟨hxv, h1⟩
      left; refine ⟨h1, ?_⟩
      rintro ((⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨_, h⟩))
      · exact hv1_ne_y2 h.symm
      · exact hy12.symm h
      · exact hv2_ne_y2 h.symm
      · exact hxv h
  have hdeg_y2 : G₀.degree y₂ = G.degree y₂ - 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
      hnf_y2, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G y₂ v₂).mpr hv2y2.symm)]
  have hother : ∀ x, x ≠ v₁ → x ≠ v₂ → x ≠ y₁ → x ≠ y₂ →
      G₀.neighborFinset x = G.neighborFinset x ∧ G₀.degree x = G.degree x := by
    intro x hx1 hx2 hxy1 hxy2
    have hnf : G₀.neighborFinset x = G.neighborFinset x := by
      ext z
      rw [SimpleGraph.mem_neighborFinset, hG0_adj, SimpleGraph.mem_neighborFinset]
      simp only [G₁, SimpleGraph.deleteEdges_adj, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff]
      constructor
      · rintro (⟨h1, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
        · exact h1
        · exact (hx1 h).elim
        · exact (hx2 h).elim
      · intro h1; left; refine ⟨h1, ?_⟩
        rintro ((⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩))
        · exact hx1 h
        · exact hxy1 h
        · exact hx2 h
        · exact hxy2 h
    refine ⟨hnf, ?_⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree, hnf]
  have hmin0 : ∀ x, 2 ≤ G₀.degree x := by
    intro x
    by_cases h1 : x = v₁; · rw [h1, hdeg_v1]
    by_cases h2 : x = v₂; · rw [h2, hdeg_v2]
    by_cases h3 : x = y₁; · rw [h3, hdeg_y1]; omega
    by_cases h4 : x = y₂; · rw [h4, hdeg_y2]; omega
    rw [(hother x h1 h2 h3 h4).2]; exact hLW.1 x
  have hiso0 : HasNoIsolated G₀ := hasNoIsolated_of_two_le_degree hmin0
  have hiso1 : HasNoIsolated G₁ := by
    intro x
    by_cases hx1 : x = v₁
    · subst hx1; exact ⟨w, (hN1_G1 w).mpr rfl⟩
    by_cases hx2 : x = v₂
    · subst hx2; exact ⟨w, (hN2_G1 w).mpr rfl⟩
    obtain ⟨z, hz⟩ := hiso0 x
    rcases (hG0_adj x z).mp hz with h | ⟨h, _⟩ | ⟨h, _⟩
    · exact ⟨z, h⟩
    · exact (hx1 h).elim
    · exact (hx2 h).elim
  have hle : totalDominationNumber G ≤ totalDominationNumber G₀ := by
    have h1 : totalDominationNumber G ≤ totalDominationNumber G₁ :=
      totalDominationNumber_anti (SimpleGraph.deleteEdges_le _) hiso1
    have h2 : totalDominationNumber G₁ ≤ totalDominationNumber G₀ :=
      lamWei_lemma2_iv hv12 hN1_G1 hN2_G1 hG0_adj hiso0
    omega
  exact ⟨hle, hN1_G0, hN2_G0, hdeg_v1, hdeg_v2, hnf_y1, hdeg_y1, hnf_y2, hdeg_y2, hother⟩

/-- **Double 4-path reduction**: given two vertex-disjoint 4-paths `a₁-b₁-c₁-d₁` and
`a₂-b₂-c₂-d₂` in `G₀` (`Q` of size 8), and edge set `E` whose edges each join `N(a₁)` to `N(d₁)`
or `N(a₂)` to `N(d₂)`, if `induceAddEdges G₀ Q E` is Lam–Wei then `2 * γ_t(G₀) ≤ n`. -/
lemma close_by_double_fourPath {n : ℕ} (ih : LWIndHyp n)
    {G₀ : SimpleGraph (Fin n)} [DecidableRel G₀.Adj]
    {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : Fin n}
    (h1ab : G₀.Adj a₁ b₁) (h1bc : G₀.Adj b₁ c₁) (h1cd : G₀.Adj c₁ d₁)
    (h2ab : G₀.Adj a₂ b₂) (h2bc : G₀.Adj b₂ c₂) (h2cd : G₀.Adj c₂ d₂)
    (hcard8 : ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂} : Finset (Fin n)).card = 8)
    (E : Finset (Sym2 (Fin n)))
    (hE_valid : ∀ u v : {x : Fin n // x ∉ ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂} : Finset (Fin n))},
      u ≠ v → s(u.1, v.1) ∈ E →
      (G₀.Adj a₁ u.1 ∧ G₀.Adj d₁ v.1) ∨ (G₀.Adj d₁ u.1 ∧ G₀.Adj a₁ v.1) ∨
      (G₀.Adj a₂ u.1 ∧ G₀.Adj d₂ v.1) ∨ (G₀.Adj d₂ u.1 ∧ G₀.Adj a₂ v.1))
    (hLW' : IsLamWei (induceAddEdges G₀ {a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂} E)) :
    2 * totalDominationNumber G₀ ≤ n := by
  let Q : Finset (Fin n) := {a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂}
  let G' := induceAddEdges G₀ Q E
  refine close_by_block ih G' ⟨a₁, by simp [Q]⟩ hLW' (k := 4) (by dsimp only [Q]; omega) ?_
  refine totalDominationNumber_le_of_blockReduction (hasNoIsolated_of_two_le_degree hLW'.1)
    (fun T' hT' => ?_)
  let T : Finset (Fin n) := T'.map ⟨Subtype.val, Subtype.val_injective⟩
  have pick : ∀ {a b c d : Fin n}, G₀.Adj a b → G₀.Adj b c → G₀.Adj c d →
      ∃ D : Finset (Fin n), D.card ≤ 2 ∧
        (∀ x ∈ ({a, b, c, d} : Finset (Fin n)), ∃ t ∈ T ∪ D, G₀.Adj t x) ∧
        ((∃ t ∈ T, G₀.Adj a t) → d ∈ D) ∧
        ((∃ t ∈ T, G₀.Adj d t) → a ∈ D) := by
    intro a b c d hab hbc hcd
    by_cases ha : ∃ t ∈ T, G₀.Adj a t
    · by_cases hd : ∃ t ∈ T, G₀.Adj d t
      · refine ⟨{a, d}, Finset.card_le_two, fun x hx => ?_, fun _ => by simp, fun _ => by simp⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · obtain ⟨t, ht, hat⟩ := ha; exact ⟨t, Finset.mem_union_left _ ht, hat.symm⟩
        · exact ⟨a, Finset.mem_union_right _ (by simp), hab⟩
        · exact ⟨d, Finset.mem_union_right _ (by simp), hcd.symm⟩
        · obtain ⟨t, ht, hdt⟩ := hd; exact ⟨t, Finset.mem_union_left _ ht, hdt.symm⟩
      · refine ⟨{c, d}, Finset.card_le_two, fun x hx => ?_, fun _ => by simp, fun h => (hd h).elim⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · obtain ⟨t, ht, hat⟩ := ha; exact ⟨t, Finset.mem_union_left _ ht, hat.symm⟩
        · exact ⟨c, Finset.mem_union_right _ (by simp), hbc.symm⟩
        · exact ⟨d, Finset.mem_union_right _ (by simp), hcd.symm⟩
        · exact ⟨c, Finset.mem_union_right _ (by simp), hcd⟩
    · by_cases hd : ∃ t ∈ T, G₀.Adj d t
      · refine ⟨{a, b}, Finset.card_le_two, fun x hx => ?_, fun h => (ha h).elim, fun _ => by simp⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact ⟨b, Finset.mem_union_right _ (by simp), hab.symm⟩
        · exact ⟨a, Finset.mem_union_right _ (by simp), hab⟩
        · exact ⟨b, Finset.mem_union_right _ (by simp), hbc⟩
        · obtain ⟨t, ht, hdt⟩ := hd; exact ⟨t, Finset.mem_union_left _ ht, hdt.symm⟩
      · refine ⟨{b, c}, Finset.card_le_two, fun x hx => ?_, fun h => (ha h).elim, fun h => (hd h).elim⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact ⟨b, Finset.mem_union_right _ (by simp), hab.symm⟩
        · exact ⟨c, Finset.mem_union_right _ (by simp), hbc.symm⟩
        · exact ⟨b, Finset.mem_union_right _ (by simp), hbc⟩
        · exact ⟨c, Finset.mem_union_right _ (by simp), hcd⟩
  obtain ⟨D₁, hD1c, hD1dom, hD1a, hD1d⟩ := pick h1ab h1bc h1cd
  obtain ⟨D₂, hD2c, hD2dom, hD2a, hD2d⟩ := pick h2ab h2bc h2cd
  refine ⟨D₁ ∪ D₂, (Finset.card_union_le D₁ D₂).trans (by omega), fun v => ?_⟩
  by_cases hvQ : v ∈ Q
  · have hv12 : v ∈ ({a₁, b₁, c₁, d₁} : Finset (Fin n)) ∨ v ∈ ({a₂, b₂, c₂, d₂} : Finset (Fin n)) := by
      simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hvQ
      rcases hvQ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl (by simp)
      · exact Or.inl (by simp)
      · exact Or.inl (by simp)
      · exact Or.inl (by simp)
      · exact Or.inr (by simp)
      · exact Or.inr (by simp)
      · exact Or.inr (by simp)
      · exact Or.inr (by simp)
    rcases hv12 with hv1 | hv2
    · obtain ⟨t, ht, htv⟩ := hD1dom v hv1
      rcases Finset.mem_union.mp ht with htT | htD
      · exact ⟨t, Finset.mem_union_left _ htT, htv⟩
      · exact ⟨t, Finset.mem_union_right _ (Finset.mem_union_left _ htD), htv⟩
    · obtain ⟨t, ht, htv⟩ := hD2dom v hv2
      rcases Finset.mem_union.mp ht with htT | htD
      · exact ⟨t, Finset.mem_union_left _ htT, htv⟩
      · exact ⟨t, Finset.mem_union_right _ (Finset.mem_union_right _ htD), htv⟩
  · obtain ⟨u, huT', huv⟩ := hT' ⟨v, hvQ⟩
    have huT : u.1 ∈ T := Finset.mem_map.mpr ⟨u, huT', rfl⟩
    rcases huv with hG | ⟨hne, hE⟩
    · exact ⟨u.1, Finset.mem_union_left _ huT, hG⟩
    · rcases hE_valid u ⟨v, hvQ⟩ hne hE with ⟨ha1, hd1⟩ | ⟨hd1, ha1⟩ | ⟨ha2, hd2⟩ | ⟨hd2, ha2⟩
      · exact ⟨d₁, Finset.mem_union_right _ (Finset.mem_union_left _ (hD1a ⟨u.1, huT, ha1⟩)), hd1⟩
      · exact ⟨a₁, Finset.mem_union_right _ (Finset.mem_union_left _ (hD1d ⟨u.1, huT, hd1⟩)), ha1⟩
      · exact ⟨d₂, Finset.mem_union_right _ (Finset.mem_union_right _ (hD2a ⟨u.1, huT, ha2⟩)), hd2⟩
      · exact ⟨a₂, Finset.mem_union_right _ (Finset.mem_union_right _ (hD2d ⟨u.1, huT, hd2⟩)), ha2⟩

/-- **Triangle `P₂` swap reduction**: removes `Q` (`2 * k ≤ |Q|`) and adds a single edge `s(a, c)`
closing a triangle `a-b-c` where `a` has exact `G'`-neighborhood `{b, c}`,
and `D₀` (`|D₀| ≤ k`) dominates `Q ∪ {a}`. -/
lemma close_by_triangle_p2_swap {n : ℕ} (ih : LWIndHyp n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {Q D₀ : Finset (Fin n)} {a b c : Fin n} {k : ℕ}
    (haQ : a ∉ Q) (hbQ : b ∉ Q) (hcQ : c ∉ Q)
    (hac : a ≠ c)
    (hQne : Q.Nonempty) (h2k : 2 * k ≤ Q.card) (hD0_card : D₀.card ≤ k)
    (hG_ab : G.Adj a b) (hG_bc : G.Adj b c)
    (hdomQ : ∀ q ∈ Q, ∃ d ∈ D₀, G.Adj d q)
    (hdom_a : ∃ d ∈ D₀, G.Adj d a)
    (hN_a' : ∀ x : {v : Fin n // v ∉ Q},
      (induceAddEdges G Q {s(a, c)}).Adj ⟨a, haQ⟩ x ↔ x.1 = b ∨ x.1 = c)
    (hLW' : IsLamWei (induceAddEdges G Q {s(a, c)})) :
    2 * totalDominationNumber G ≤ n := by
  let G' := induceAddEdges G Q {s(a, c)}
  refine close_by_block ih G' hQne hLW' h2k ?_
  obtain ⟨T', hT'card, hT'⟩ := exists_totalDominationNumber_card_eq (hasNoIsolated_of_two_le_degree hLW'.1)
  let T : Finset (Fin n) := T'.map ⟨Subtype.val, Subtype.val_injective⟩
  have hTcard : T.card = T'.card := Finset.card_map _
  by_cases haT : ⟨a, haQ⟩ ∈ T'
  · by_cases hcT : ⟨c, hcQ⟩ ∈ T'
    · let D : Finset (Fin n) := (T.erase a) ∪ insert b D₀
      have ha_in_T : a ∈ T := Finset.mem_map.mpr ⟨⟨a, haQ⟩, haT, rfl⟩
      have hD_card : D.card ≤ T'.card + k := by
        have h1 : (T.erase a).card + 1 = T.card := by
          rw [Finset.card_erase_of_mem ha_in_T]
          have := Finset.one_le_card.mpr ⟨a, ha_in_T⟩; omega
        have h2 : (insert b D₀).card ≤ D₀.card + 1 := Finset.card_insert_le b D₀
        have h3 : D.card ≤ (T.erase a).card + (insert b D₀).card := Finset.card_union_le _ _
        omega
      have hTDS : IsTotalDominatingSet G D := by
        intro v
        by_cases hvQ : v ∈ Q
        · obtain ⟨d, hd, hdv⟩ := hdomQ v hvQ
          exact ⟨d, Finset.mem_union_right _ (Finset.mem_insert_of_mem hd), hdv⟩
        by_cases hva : v = a
        · subst hva; exact ⟨b, Finset.mem_union_right _ (Finset.mem_insert_self b D₀), hG_ab.symm⟩
        by_cases hvc : v = c
        · subst hvc; exact ⟨b, Finset.mem_union_right _ (Finset.mem_insert_self b D₀), hG_bc⟩
        by_cases hvb : v = b
        · subst hvb
          have hc_in_T : c ∈ T := Finset.mem_map.mpr ⟨⟨c, hcQ⟩, hcT, rfl⟩
          exact ⟨c, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hac.symm, hc_in_T⟩), hG_bc.symm⟩
        obtain ⟨u, huT', huv⟩ := hT' ⟨v, hvQ⟩
        have hu_nea : u.1 ≠ a := by
          intro hua
          have hueq : u = ⟨a, haQ⟩ := Subtype.ext hua
          rw [hueq] at huv
          rcases (hN_a' ⟨v, hvQ⟩).mp huv with rfl | rfl
          · exact hvb rfl
          · exact hvc rfl
        have huvG : G.Adj u.1 v := by
          rcases huv with hG | ⟨_, hE⟩
          · exact hG
          · rw [Finset.mem_singleton, Sym2.eq_iff] at hE
            rcases hE with ⟨_, h⟩ | ⟨_, h⟩
            · exact (hvc h).elim
            · exact (hva h).elim
        exact ⟨u.1, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hu_nea, Finset.mem_map.mpr ⟨u, huT', rfl⟩⟩), huvG⟩
      calc totalDominationNumber G ≤ D.card := totalDominationNumber_le hTDS
        _ ≤ T'.card + k := hD_card
        _ = totalDominationNumber G' + k := by rw [hT'card]
    · have hbT : ⟨b, hbQ⟩ ∈ T' := by
        obtain ⟨u, huT', hua⟩ := hT' ⟨a, haQ⟩
        rcases (hN_a' u).mp hua.symm with h | h
        · exact (Subtype.ext h : u = ⟨b, hbQ⟩) ▸ huT'
        · exact (hcT ((Subtype.ext h : u = ⟨c, hcQ⟩) ▸ huT')).elim
      let D : Finset (Fin n) := T ∪ D₀
      have hD_card : D.card ≤ T'.card + k := by
        have h3 : D.card ≤ T.card + D₀.card := Finset.card_union_le T D₀; omega
      have hTDS : IsTotalDominatingSet G D := by
        intro v
        by_cases hvQ : v ∈ Q
        · obtain ⟨d, hd, hdv⟩ := hdomQ v hvQ; exact ⟨d, Finset.mem_union_right _ hd, hdv⟩
        by_cases hva : v = a
        · subst hva; obtain ⟨d, hd, hda⟩ := hdom_a; exact ⟨d, Finset.mem_union_right _ hd, hda⟩
        by_cases hvc : v = c
        · subst hvc; exact ⟨b, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨⟨b, hbQ⟩, hbT, rfl⟩), hG_bc⟩
        obtain ⟨u, huT', huv⟩ := hT' ⟨v, hvQ⟩
        rcases huv with hG | ⟨_, hE⟩
        · exact ⟨u.1, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨u, huT', rfl⟩), hG⟩
        · rw [Finset.mem_singleton, Sym2.eq_iff] at hE
          rcases hE with ⟨_, h⟩ | ⟨_, h⟩
          · exact (hvc h).elim
          · exact (hva h).elim
      calc totalDominationNumber G ≤ D.card := totalDominationNumber_le hTDS
        _ ≤ T'.card + k := hD_card
        _ = totalDominationNumber G' + k := by rw [hT'card]
  · let D : Finset (Fin n) := T ∪ D₀
    have hD_card : D.card ≤ T'.card + k := by
      have h3 : D.card ≤ T.card + D₀.card := Finset.card_union_le T D₀; omega
    have hTDS : IsTotalDominatingSet G D := by
      intro v
      by_cases hvQ : v ∈ Q
      · obtain ⟨d, hd, hdv⟩ := hdomQ v hvQ; exact ⟨d, Finset.mem_union_right _ hd, hdv⟩
      by_cases hva : v = a
      · subst hva; obtain ⟨d, hd, hda⟩ := hdom_a; exact ⟨d, Finset.mem_union_right _ hd, hda⟩
      obtain ⟨u, huT', huv⟩ := hT' ⟨v, hvQ⟩
      rcases huv with hG | ⟨_, hE⟩
      · exact ⟨u.1, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨u, huT', rfl⟩), hG⟩
      · rw [Finset.mem_singleton, Sym2.eq_iff] at hE
        rcases hE with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact (haT ((Subtype.ext h1 : u = ⟨a, haQ⟩) ▸ huT')).elim
        · exact (hva h2).elim
    calc totalDominationNumber G ≤ D.card := totalDominationNumber_le hTDS
      _ ≤ T'.card + k := hD_card
      _ = totalDominationNumber G' + k := by rw [hT'card]

/-- `IsLamWei` when at most one special vertex `q` can touch `S₂` (and has ≤ 1 `S₂`-neighbor),
while all other `S₂`-vertices are independent. -/
lemma isLamWei_of_one_special {W : Type*} [Fintype W] [DecidableEq W]
    {G' : SimpleGraph W} [DecidableRel G'.Adj] (q : W)
    (hmin' : ∀ v : W, 2 ≤ G'.degree v)
    (hq : ∀ u w : W, G'.Adj q u → G'.Adj q w → G'.degree u = 2 → G'.degree w = 2 → u = w)
    (hind' : ∀ u v : W, u ≠ q → v ≠ q → G'.Adj u v → G'.degree u = 2 → G'.degree v ≠ 2) :
    IsLamWei G' := by
  refine ⟨hmin', fun v hv u w hvu hvw hu hw => ?_⟩
  by_cases hvq : v = q
  · subst hvq; exact hq u w hvu hvw hu hw
  · have huq : u = q := by
      by_contra h; exact hind' v u hvq h hvu hv hu
    have hwq : w = q := by
      by_contra h; exact hind' v w hvq h hvw hv hw
    exact huq.trans hwq.symm

/-- `IsLamWei` when `{p₁, p₂}` is an isolated `P₂` in `S₂`, plus at most one extra vertex `q`
with ≤ 1 `S₂`-neighbor, while all remaining `S₂`-vertices are independent. -/
lemma isLamWei_of_two_P2 {W : Type*} [Fintype W] [DecidableEq W]
    {G' : SimpleGraph W} [DecidableRel G'.Adj] (p₁ p₂ q : W)
    (hmin' : ∀ v : W, 2 ≤ G'.degree v)
    (hp1 : ∀ x : W, G'.Adj p₁ x → G'.degree x = 2 → x = p₂)
    (hp2 : ∀ x : W, G'.Adj p₂ x → G'.degree x = 2 → x = p₁)
    (hq : ∀ u w : W, G'.Adj q u → G'.Adj q w → G'.degree u = 2 → G'.degree w = 2 → u = w)
    (hind' : ∀ u v : W, u ≠ p₁ → u ≠ p₂ → u ≠ q → v ≠ p₁ → v ≠ p₂ → v ≠ q →
      G'.Adj u v → G'.degree u = 2 → G'.degree v ≠ 2) :
    IsLamWei G' := by
  refine ⟨hmin', fun v hv u w hvu hvw hu hw => ?_⟩
  by_cases hv1 : v = p₁
  · subst hv1; exact (hp1 u hvu hu).trans (hp1 w hvw hw).symm
  by_cases hv2 : v = p₂
  · subst hv2; exact (hp2 u hvu hu).trans (hp2 w hvw hw).symm
  by_cases hvq : v = q
  · subst hvq; exact hq u w hvu hvw hu hw
  have hu1 : u ≠ p₁ := fun h => hv2 (hp1 v (h ▸ hvu.symm) hv)
  have hu2 : u ≠ p₂ := fun h => hv1 (hp2 v (h ▸ hvu.symm) hv)
  have hw1 : w ≠ p₁ := fun h => hv2 (hp1 v (h ▸ hvw.symm) hv)
  have hw2 : w ≠ p₂ := fun h => hv1 (hp2 v (h ▸ hvw.symm) hv)
  have huq : u = q := by
    by_contra h; exact hind' v u hv1 hv2 hvq hu1 hu2 h hvu hv hu
  have hwq : w = q := by
    by_contra h; exact hind' v w hv1 hv2 hvq hw1 hw2 h hvw hv hw
  exact huq.trans hwq.symm

/-- Degree formulas for a star of new edges `E = S.image (fun y => s(c, y))`. -/
lemma induceAddEdges_deg_star_center {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Q S : Finset V) (c : V)
    (hcQ : c ∉ Q) (hcS : c ∉ S)
    (hS : ∀ y ∈ S, y ∉ Q ∧ ¬G.Adj c y) :
    (induceAddEdges G Q (S.image (fun y => s(c, y)))).degree ⟨c, hcQ⟩ =
      (G.neighborFinset c \ Q).card + S.card := by
  rw [induceAddEdges_degree]
  have hfilt : Finset.univ.filter (fun u : V => u ∉ Q ∧ u ≠ c ∧
      s(c, u) ∈ S.image (fun y => s(c, y))) = S := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨_, huc, y, hyS, heq⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · exact hyS
      · exact (huc rfl).elim
    · intro huS
      exact ⟨(hS u huS).1, fun h => hcS (h ▸ huS), u, huS, rfl⟩
  rw [hfilt, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro y hy1 hy2
  exact (hS y hy2).2 ((SimpleGraph.mem_neighborFinset G c y).mp (Finset.mem_sdiff.mp hy1).1)

lemma induceAddEdges_deg_star_leaf {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Q S : Finset V) (c y : V)
    (hcQ : c ∉ Q) (hcS : c ∉ S) (hyQ : y ∉ Q) (hyS : y ∈ S) (hnc : ¬G.Adj c y) :
    (induceAddEdges G Q (S.image (fun z => s(c, z)))).degree ⟨y, hyQ⟩ =
      (G.neighborFinset y \ Q).card + 1 := by
  rw [induceAddEdges_degree]
  have hyc : y ≠ c := fun h => hcS (h ▸ hyS)
  have hfilt : Finset.univ.filter (fun u : V => u ∉ Q ∧ u ≠ y ∧
      s(y, u) ∈ S.image (fun z => s(c, z))) = {c} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨_, huy, z, hzS, heq⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact (hyc h1.symm).elim
      · exact h1.symm
    · rintro rfl
      exact ⟨hcQ, hyc.symm, y, hyS, Sym2.eq_swap⟩
  rw [hfilt, Finset.card_union_of_disjoint]
  · simp
  · rw [Finset.disjoint_singleton_right, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset]
    intro h; exact hnc h.1.symm

lemma induceAddEdges_deg_star_other {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Q S : Finset V) (c v : V)
    (hvQ : v ∉ Q) (hvc : v ≠ c) (hvS : v ∉ S) :
    (induceAddEdges G Q (S.image (fun z => s(c, z)))).degree ⟨v, hvQ⟩ =
      (G.neighborFinset v \ Q).card := by
  rw [induceAddEdges_degree]
  have hfilt : Finset.univ.filter (fun u : V => u ∉ Q ∧ u ≠ v ∧
      s(v, u) ∈ S.image (fun z => s(c, z))) = ∅ := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.notMem_empty, iff_false]
    rintro ⟨_, _, z, hzS, heq⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hvc h1.symm
    · exact hvS (h2 ▸ hzS)
  rw [hfilt, Finset.union_empty]

/-- Degree formulas for a two-star edge set
`E = S₁.image (fun y => s(c₁, y)) ∪ S₂.image (fun y => s(c₂, y))` with `c₁ ≠ c₂`. -/
lemma induceAddEdges_deg_twostar_c1 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Q S₁ S₂ : Finset V) (c₁ c₂ : V)
    (hc1Q : c₁ ∉ Q) (hc12 : c₁ ≠ c₂) (hc1S1 : c₁ ∉ S₁) (hc1S2 : c₁ ∉ S₂)
    (hS1 : ∀ y ∈ S₁, y ∉ Q ∧ ¬G.Adj c₁ y) :
    (induceAddEdges G Q (S₁.image (fun y => s(c₁, y)) ∪ S₂.image (fun y => s(c₂, y)))).degree ⟨c₁, hc1Q⟩ =
      (G.neighborFinset c₁ \ Q).card + S₁.card := by
  rw [induceAddEdges_degree]
  have hfilt : Finset.univ.filter (fun u : V => u ∉ Q ∧ u ≠ c₁ ∧
      s(c₁, u) ∈ S₁.image (fun y => s(c₁, y)) ∪ S₂.image (fun y => s(c₂, y))) = S₁ := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨_, huc, (⟨y, hy, heq⟩ | ⟨y, hy, heq⟩)⟩
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact hy
        · exact (huc rfl).elim
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h, _⟩ | ⟨_, h⟩
        · exact (hc12 h.symm).elim
        · exact (hc1S2 (h ▸ hy)).elim
    · intro hu; exact ⟨(hS1 u hu).1, fun h => hc1S1 (h ▸ hu), Or.inl ⟨u, hu, rfl⟩⟩
  rw [hfilt, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro y hy1 hy2
  exact (hS1 y hy2).2 ((SimpleGraph.mem_neighborFinset G c₁ y).mp (Finset.mem_sdiff.mp hy1).1)

lemma induceAddEdges_deg_twostar_other {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Q S₁ S₂ : Finset V) (c₁ c₂ v : V)
    (hc1Q : c₁ ∉ Q) (hc2Q : c₂ ∉ Q) (hc12 : c₁ ≠ c₂)
    (hvQ : v ∉ Q) (hvc1 : v ≠ c₁) (hvc2 : v ≠ c₂)
    (h1 : v ∈ S₁ → ¬G.Adj c₁ v) (h2 : v ∈ S₂ → ¬G.Adj c₂ v) :
    (induceAddEdges G Q (S₁.image (fun y => s(c₁, y)) ∪ S₂.image (fun y => s(c₂, y)))).degree ⟨v, hvQ⟩ =
      (G.neighborFinset v \ Q).card + (if v ∈ S₁ then 1 else 0) + (if v ∈ S₂ then 1 else 0) := by
  rw [induceAddEdges_degree]
  let F : Finset V := (if v ∈ S₁ then {c₁} else ∅) ∪ (if v ∈ S₂ then {c₂} else ∅)
  have hfilt : Finset.univ.filter (fun u : V => u ∉ Q ∧ u ≠ v ∧
      s(v, u) ∈ S₁.image (fun y => s(c₁, y)) ∪ S₂.image (fun y => s(c₂, y))) = F := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_image, F]
    constructor
    · rintro ⟨_, _, (⟨y, hy, heq⟩ | ⟨y, hy, heq⟩)⟩
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h, _⟩ | ⟨h1, h2⟩
        · exact (hvc1 h.symm).elim
        · left; rw [if_pos (h2 ▸ hy), Finset.mem_singleton]; exact h1.symm
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h, _⟩ | ⟨h1, h2⟩
        · exact (hvc2 h.symm).elim
        · right; rw [if_pos (h2 ▸ hy), Finset.mem_singleton]; exact h1.symm
    · rintro (hu1 | hu2)
      · split_ifs at hu1 with hv1
        · rw [Finset.mem_singleton.mp hu1]
          exact ⟨hc1Q, hvc1.symm, Or.inl ⟨v, hv1, Sym2.eq_swap⟩⟩
        · simp at hu1
      · split_ifs at hu2 with hv2
        · rw [Finset.mem_singleton.mp hu2]
          exact ⟨hc2Q, hvc2.symm, Or.inr ⟨v, hv2, Sym2.eq_swap⟩⟩
        · simp at hu2
  rw [hfilt, Finset.card_union_of_disjoint]
  · have hFcard : F.card = (if v ∈ S₁ then 1 else 0) + (if v ∈ S₂ then 1 else 0) := by
      dsimp only [F]
      split_ifs with hv1 hv2
      · rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton.mpr hc12)]; simp
      · simp
      · simp
      · simp
    rw [hFcard, Nat.add_assoc]
  · rw [Finset.disjoint_left]
    intro u hu1 hu2
    have hvu : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).mp (Finset.mem_sdiff.mp hu1).1
    dsimp only [F] at hu2
    rcases Finset.mem_union.mp hu2 with h | h
    · split_ifs at h with hv1
      · rw [Finset.mem_singleton.mp h] at hvu; exact h1 hv1 hvu.symm
      · simp at h
    · split_ifs at h with hv2
      · rw [Finset.mem_singleton.mp h] at hvu; exact h2 hv2 hvu.symm
      · simp at h

lemma no_sevenCycle_of_girth_ge8 {V : Type*} {G : SimpleGraph V}
    {t : ℕ} (ht : 8 ≤ t) (hmin : ∀ t' (c' : Fin t' → V), IsSimpleCycle G t' c' → t ≤ t')
    {v0 v1 v2 v3 v4 v5 v6 : V}
    (h01 : G.Adj v0 v1) (h12 : G.Adj v1 v2) (h23 : G.Adj v2 v3)
    (h34 : G.Adj v3 v4) (h45 : G.Adj v4 v5) (h56 : G.Adj v5 v6) (h60 : G.Adj v6 v0)
    (hnd : ([v0, v1, v2, v3, v4, v5, v6] : List V).Nodup) : False := by
  let L : List V := [v0, v1, v2, v3, v4, v5, v6]
  let f : Fin 7 → V := fun i => L[i.1]'(by simp [L])
  have hf : IsSimpleCycle G 7 f := by
    refine ⟨by omega, fun i j hij => Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij), ?_⟩
    intro i; fin_cases i
    · exact h01
    · exact h12
    · exact h23
    · exact h34
    · exact h45
    · exact h56
    · exact h60
  have := hmin 7 f hf; omega


lemma isLamWei_of_one_special_deg2 {W : Type*} [Fintype W] [DecidableEq W]
    {G' : SimpleGraph W} [DecidableRel G'.Adj] (q : W)
    (hmin' : ∀ v : W, 2 ≤ G'.degree v)
    (hq : G'.degree q = 2 →
      ∀ u w : W, G'.Adj q u → G'.Adj q w → G'.degree u = 2 → G'.degree w = 2 → u = w)
    (hind' : ∀ u v : W, u ≠ q → v ≠ q → G'.Adj u v → G'.degree u = 2 → G'.degree v ≠ 2) :
    IsLamWei G' := by
  refine ⟨hmin', fun v hv u w hvu hvw hu hw => ?_⟩
  by_cases hvq : v = q
  · subst hvq; exact hq hv u w hvu hvw hu hw
  · have huq : u = q := by by_contra h; exact hind' v u hvq h hvu hv hu
    have hwq : w = q := by by_contra h; exact hind' v w hvq h hvw hv hw
    exact huq.trans hwq.symm

/-- `IsLamWei` when `{p₁, p₂}` is an isolated `P₂` in `S₂`, plus at most one extra vertex `q`
that (if `d'(q) = 2`) has ≤ 1 `S₂`-neighbor, while all remaining `S₂`-vertices are independent. -/
lemma isLamWei_of_two_P2_deg2 {W : Type*} [Fintype W] [DecidableEq W]
    {G' : SimpleGraph W} [DecidableRel G'.Adj] (p₁ p₂ q : W)
    (hmin' : ∀ v : W, 2 ≤ G'.degree v)
    (hp1 : ∀ x : W, G'.Adj p₁ x → G'.degree x = 2 → x = p₂)
    (hp2 : ∀ x : W, G'.Adj p₂ x → G'.degree x = 2 → x = p₁)
    (hq : G'.degree q = 2 →
      ∀ u w : W, G'.Adj q u → G'.Adj q w → G'.degree u = 2 → G'.degree w = 2 → u = w)
    (hind' : ∀ u v : W, u ≠ p₁ → u ≠ p₂ → u ≠ q → v ≠ p₁ → v ≠ p₂ → v ≠ q →
      G'.Adj u v → G'.degree u = 2 → G'.degree v ≠ 2) :
    IsLamWei G' := by
  refine ⟨hmin', fun v hv u w hvu hvw hu hw => ?_⟩
  by_cases hv1 : v = p₁
  · subst hv1; exact (hp1 u hvu hu).trans (hp1 w hvw hw).symm
  by_cases hv2 : v = p₂
  · subst hv2; exact (hp2 u hvu hu).trans (hp2 w hvw hw).symm
  by_cases hvq : v = q
  · subst hvq; exact hq hv u w hvu hvw hu hw
  have hu1 : u ≠ p₁ := fun h => hv2 (hp1 v (h ▸ hvu.symm) hv)
  have hu2 : u ≠ p₂ := fun h => hv1 (hp2 v (h ▸ hvu.symm) hv)
  have hw1 : w ≠ p₁ := fun h => hv2 (hp1 v (h ▸ hvw.symm) hv)
  have hw2 : w ≠ p₂ := fun h => hv1 (hp2 v (h ▸ hvw.symm) hv)
  have huq : u = q := by by_contra h; exact hind' v u hv1 hv2 hvq hu1 hu2 h hvu hv hu
  have hwq : w = q := by by_contra h; exact hind' v w hv1 hv2 hvq hw1 hw2 h hvw hv hw
  exact huq.trans hwq.symm

lemma no_fiveCycle_nodup {V : Type*} {G : SimpleGraph V}
    {t : ℕ} (ht : 6 ≤ t) (hmin : ∀ t' (c' : Fin t' → V), IsSimpleCycle G t' c' → t ≤ t')
    {a b c d e : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hde : G.Adj d e) (hea : G.Adj e a)
    (hnd : ([a, b, c, d, e] : List V).Nodup) : False := by
  let L : List V := [a, b, c, d, e]
  let f : Fin 5 → V := fun i => L[i.1]'(by simp [L])
  have hf : IsSimpleCycle G 5 f := by
    refine ⟨by omega, fun i j hij => Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij), ?_⟩
    intro i; fin_cases i
    · exact hab
    · exact hbc
    · exact hcd
    · exact hde
    · exact hea
  have := hmin 5 f hf; omega

