import Conjectures.Spec
import Conjectures.TotalDomination
import Conjectures.MaxCut
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Finset.Card
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic

set_option autoImplicit false

open SimpleGraph

/-!
# Section 3: One-Pole and Two-Port Bounds, and Disconnected `H`

Formalization of Section 3 (`sec:aux`) of `paper.tex`, parameterized by the
Henning–Yeo Theorem 2 hypothesis `hHY`:
1. `cubic_isolation_bound`: for any triangle-free cubic graph `B`, `ι₁(B) ≤ |V(B)| / 4`.
2. `one_pole_bound` (Theorem 3.1 / `thm:one-pole`): for any connected triangle-free one-pole `A`,
   `ι₁(A) ≤ |V(A)| / 4`.
3. `disconnected_H_critical` (Corollary 3.2 / `cor:disconnected`): if `G` is connected,
   triangle-free, cubic with `4 * ι₁(G) = |V(G)|` and `G - v` is disconnected, then
   `ι₁(G - v) = ι₁(G) - 1`.
4. `two_port_4m_bound` (Lemma 3.3 / `lem:two-port`): for any triangle-free two-port graph `B` of
   order `4m` (`m ≥ 1`), `ι₁(B) ≤ m`.
-/

/-! ## 1. Boolean Utilities, Henning–Yeo Lifting, Componentwise Helpers, and Cubic Bound -/

private lemma bool_eq_of_ne_ne {a b c : Bool} (h1 : a ≠ b) (h2 : a ≠ c) : b = c := by
  revert h1 h2; cases a <;> cases b <;> cases c <;> decide

private lemma bool_not_eq_of_ne {a b : Bool} (h : a ≠ b) : (!a) = b := by
  revert h; cases a <;> cases b <;> decide

private lemma bool_eq_not_of_ne {a b : Bool} (h : a ≠ b) : a = (!b) := by
  revert h; cases a <;> cases b <;> decide

private lemma bool_false_of_three_ne {a b c : Bool}
    (h1 : a ≠ b) (h2 : b ≠ c) (h3 : a ≠ c) : False := by
  revert h1 h2 h3; cases a <;> cases b <;> cases c <;> decide

/-- Lift the Henning–Yeo Theorem 2 hypothesis from `Fin n` to an arbitrary finite vertex type. -/
private lemma hy_of_fin
    (hHY : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      H.Connected → (∀ v : Fin n, 2 ≤ H.degree v) → (∃ v : Fin n, 3 ≤ H.degree v) →
      (∀ C₁ C₂ : (lowSubgraph H).ConnectedComponent,
        4 ≤ (lowCompVerts H C₁).card → 4 ≤ (lowCompVerts H C₂).card → C₁ = C₂) →
      2 * totalDominationNumber H ≤ n + hyChargedCount H)
    {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj]
    (hconn : G.Connected) (hmin : ∀ v : W, 2 ≤ G.degree v) (hmax : ∃ v : W, 3 ≤ G.degree v)
    (hatMostOne : ∀ C₁ C₂ : (lowSubgraph G).ConnectedComponent,
      4 ≤ (lowCompVerts G C₁).card → 4 ≤ (lowCompVerts G C₂).card → C₁ = C₂) :
    2 * totalDominationNumber G ≤ Fintype.card W + hyChargedCount G := by
  let eW : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let H : SimpleGraph (Fin (Fintype.card W)) := SimpleGraph.comap eW.symm G
  classical
  let iso : G ≃g H :=
    { toEquiv := eW
      map_rel_iff' := by
        intro a b
        simp [H] }
  have hHconn : H.Connected := iso.connected_iff.mp hconn
  have hHmin : ∀ v : Fin (Fintype.card W), 2 ≤ H.degree v := by
    intro v
    rw [← iso.symm.degree_eq v]
    exact hmin (iso.symm v)
  have hHmax : ∃ v : Fin (Fintype.card W), 3 ≤ H.degree v := by
    obtain ⟨v, hv⟩ := hmax
    refine ⟨iso v, ?_⟩
    rw [iso.degree_eq v]
    exact hv
  have hHatMostOne : ∀ C₁ C₂ : (lowSubgraph H).ConnectedComponent,
      4 ≤ (lowCompVerts H C₁).card → 4 ≤ (lowCompVerts H C₂).card → C₁ = C₂ := by
    intro C₁ C₂ h1 h2
    let eqC := connectedComponentEquivOfIso (lowSubgraphIso iso)
    have hcard : ∀ C : (lowSubgraph H).ConnectedComponent,
        (lowCompVerts G (eqC.symm C)).card = (lowCompVerts H C).card := by
      intro C
      have h := lowCompVerts_iso iso (eqC.symm C)
      change lowCompVerts H (eqC (eqC.symm C)) = (lowCompVerts G (eqC.symm C)).map iso.toEquiv.toEmbedding at h
      rw [Equiv.apply_symm_apply] at h
      rw [h, Finset.card_map]
    exact eqC.symm.injective (hatMostOne (eqC.symm C₁) (eqC.symm C₂)
      (by rw [hcard]; exact h1) (by rw [hcard]; exact h2))
  have hbound := hHY (Fintype.card W) H hHconn hHmin hHmax hHatMostOne
  rw [totalDominationNumber_iso iso, hyChargedCount_iso iso]
  exact hbound

/-- Degree of a vertex in the induced subgraph of its connected component equals its degree in `G`. -/
private lemma induce_component_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.ConnectedComponent) [Fintype c.supp]
    (u : c.supp) :
    (G.induce c.supp).degree u = G.degree u.1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw ⊢
    exact hw
  · intro w₁ _ w₂ _ h
    exact Subtype.ext h
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    have hw_mem : w ∈ c.supp := by
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
      have hu_mem := (SimpleGraph.ConnectedComponent.mem_supp_iff c u.1).mp u.2
      rw [← hu_mem]
      exact (SimpleGraph.ConnectedComponent.eq.mpr hw.reachable).symm
    refine ⟨⟨w, hw_mem⟩, ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset]
    exact hw

/-- A bipartite 2-regular finite graph has even vertex cardinality. -/
private lemma even_card_of_bipartite_two_regular {W : Type*} [Fintype W] [DecidableEq W]
    (F : SimpleGraph W) [DecidableRel F.Adj] (col : W → Bool)
    (hbip : ∀ u v, F.Adj u v → col u ≠ col v)
    (hreg : ∀ v : W, F.degree v = 2) :
    Fintype.card W % 2 = 0 := by
  let B : Finset W := Finset.univ.filter fun v => col v = true
  let Wh : Finset W := Finset.univ.filter fun v => col v = false
  have h1 : ∀ u ∈ B, F.degree u = ∑ v ∈ Wh, if F.Adj u v then 1 else 0 := by
    intro u hu
    have hcu : col u = true := (Finset.mem_filter.mp hu).2
    rw [Finset.sum_boole, Nat.cast_id, ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and, Wh]
    constructor
    · intro huv
      have hne := hbip u v huv
      exact ⟨by cases hcv : col v <;> simp_all, huv⟩
    · rintro ⟨_, huv⟩; exact huv
  have h2 : ∀ v ∈ Wh, F.degree v = ∑ u ∈ B, if F.Adj u v then 1 else 0 := by
    intro v hv
    have hcv : col v = false := (Finset.mem_filter.mp hv).2
    rw [Finset.sum_boole, Nat.cast_id, ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext u
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and, B]
    constructor
    · intro hvu
      have hne := hbip v u hvu
      exact ⟨by cases hcu : col u <;> simp_all, hvu.symm⟩
    · rintro ⟨_, huv⟩; exact huv.symm
  have hsumB : ∑ u ∈ B, F.degree u = ∑ v ∈ Wh, F.degree v := by
    calc ∑ u ∈ B, F.degree u
        = ∑ u ∈ B, ∑ v ∈ Wh, if F.Adj u v then 1 else 0 := Finset.sum_congr rfl h1
      _ = ∑ v ∈ Wh, ∑ u ∈ B, if F.Adj u v then 1 else 0 := Finset.sum_comm
      _ = ∑ v ∈ Wh, F.degree v := Finset.sum_congr rfl fun v hv => (h2 v hv).symm
  have hB2 : ∑ u ∈ B, F.degree u = 2 * B.card := by
    rw [Finset.sum_congr rfl fun u _ => hreg u, Finset.sum_const, smul_eq_mul, mul_comm]
  have hW2 : ∑ v ∈ Wh, F.degree v = 2 * Wh.card := by
    rw [Finset.sum_congr rfl fun v _ => hreg v, Finset.sum_const, smul_eq_mul, mul_comm]
  have hdisj : Disjoint B Wh := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have c1 := (Finset.mem_filter.mp hx1).2
    have c2 := (Finset.mem_filter.mp hx2).2
    simp [c1] at c2
  have hunion : B ∪ Wh = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, B, Wh]
    cases col x <;> simp
  have htot : B.card + Wh.card = Fintype.card W := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  omega

/-- A nonempty graph with `δ ≥ 2` and no low triple has a vertex of degree `≥ 3`. -/
private lemma exists_deg_ge_three_of_no_low_triple {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj]
    (hne : Nonempty W)
    (hmin : ∀ v : W, 2 ≤ G.degree v)
    (hno : ∀ v : W, G.degree v = 2 →
      ∀ u w : W, G.Adj v u → G.Adj v w → G.degree u = 2 → G.degree w = 2 → u = w) :
    ∃ v : W, 3 ≤ G.degree v := by
  by_contra hlt
  push Not at hlt
  have hreg : ∀ v : W, G.degree v = 2 := fun v => by have := hmin v; have := hlt v; omega
  obtain ⟨v₀⟩ := hne
  have hcard : (G.neighborFinset v₀).card = 2 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hreg v₀
  obtain ⟨u, w, huw, hN⟩ := Finset.card_eq_two.mp hcard
  have hvu : G.Adj v₀ u := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hN]; simp)
  have hvw : G.Adj v₀ w := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hN]; simp)
  exact huw (hno v₀ (hreg v₀) u w hvu hvw (hreg u) (hreg w))

/-- Componentwise Henning–Yeo bound when `δ(G) ≥ 2` and `G` has no low triple:
`2 * γ_t(G) ≤ |V(G)|`. -/
private lemma two_mul_tds_le_card_of_no_low_triple
    (hHY : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      H.Connected → (∀ v : Fin n, 2 ≤ H.degree v) → (∃ v : Fin n, 3 ≤ H.degree v) →
      (∀ C₁ C₂ : (lowSubgraph H).ConnectedComponent,
        4 ≤ (lowCompVerts H C₁).card → 4 ≤ (lowCompVerts H C₂).card → C₁ = C₂) →
      2 * totalDominationNumber H ≤ n + hyChargedCount H)
    {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj]
    (hmin : ∀ v : W, 2 ≤ G.degree v)
    (hno : ∀ v : W, G.degree v = 2 →
      ∀ u w : W, G.Adj v u → G.Adj v w → G.degree u = 2 → G.degree w = 2 → u = w) :
    2 * totalDominationNumber G ≤ Fintype.card W := by
  classical
  have hiso : HasNoIsolated G := hasNoIsolated_of_two_le_degree hmin
  have hsum := totalDominationNumber_sum_components hiso (fun _ => 0) (fun c => by
    have hconn : (G.induce c.supp).Connected := c.connected_toSimpleGraph
    have hmin_c : ∀ v : c.supp, 2 ≤ (G.induce c.supp).degree v := fun v => by
      rw [induce_component_degree G c v]; exact hmin v.1
    have hno_c : ∀ v : c.supp, (G.induce c.supp).degree v = 2 →
        ∀ u w : c.supp, (G.induce c.supp).Adj v u → (G.induce c.supp).Adj v w →
        (G.induce c.supp).degree u = 2 → (G.induce c.supp).degree w = 2 → u = w := by
      intro v hv u w hvu hvw hu hw
      rw [induce_component_degree G c] at hv hu hw
      exact Subtype.ext (hno v.1 hv u.1 w.1 hvu hvw hu hw)
    have hmax_c : ∃ v : c.supp, 3 ≤ (G.induce c.supp).degree v :=
      exists_deg_ge_three_of_no_low_triple hconn.nonempty hmin_c hno_c
    have hzero : hyChargedCount (G.induce c.supp) = 0 :=
      hyChargedCount_eq_zero_of_no_low_triple hno_c
    have hhy := hy_of_fin hHY (G.induce c.supp) hconn hmin_c hmax_c
      (fun C₁ _ h1 _ => by have := lowCompVerts_card_le_two_of_no_low_triple hno_c C₁; omega)
    omega)
  simpa using hsum

/-- If every low triple in a connected graph `G` (`δ ≥ 2, Δ ≥ 3`) contains a vertex of `P`,
then `hyChargedCount G ≤ P.card`. -/
private lemma hyChargedCount_le_card_hitting {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj]
    (hconn : G.Connected) (hmin : ∀ v : W, 2 ≤ G.degree v) (hmax : ∃ v : W, 3 ≤ G.degree v)
    (P : Finset W)
    (hhit : ∀ x y z : W, x ≠ z → G.Adj x y → G.Adj y z →
      G.degree x = 2 → G.degree y = 2 → G.degree z = 2 →
      x ∈ P ∨ y ∈ P ∨ z ∈ P) :
    hyChargedCount G ≤ P.card := by
  classical
  rw [hyChargedCount_eq_card_filter]
  have hex : ∀ C ∈ (componentFinset (lowSubgraph G)).filter (IsChargedLowComp G),
      ∃ v ∈ P, v ∈ lowCompVerts G C := by
    intro C hC
    have hch : IsChargedLowComp G C := (Finset.mem_filter.mp hC).2
    have hge3 : 3 ≤ (lowCompVerts G C).card := by
      have hpos := lowCompVerts_card_pos G C
      unfold IsChargedLowComp at hch
      omega
    obtain ⟨_, p, _, _, hp_inj, hp_mem, hp_adj, _, _, _, _, _⟩ := lowComp_is_path hconn hmin hmax C
    let i0 : Fin (lowCompVerts G C).card := ⟨0, by omega⟩
    let i1 : Fin (lowCompVerts G C).card := ⟨1, by omega⟩
    let i2 : Fin (lowCompVerts G C).card := ⟨2, by omega⟩
    have h02 : p i0 ≠ p i2 := fun h => by
      have := congrArg Fin.val (hp_inj h); dsimp [i0, i2] at this; omega
    have h01 : G.Adj (p i0) (p i1) := (hp_adj i0 i1).mpr (by left; rfl)
    have h12 : G.Adj (p i1) (p i2) := (hp_adj i1 i2).mpr (by left; rfl)
    have hm0 : p i0 ∈ lowCompVerts G C := (hp_mem _).mpr ⟨i0, rfl⟩
    have hm1 : p i1 ∈ lowCompVerts G C := (hp_mem _).mpr ⟨i1, rfl⟩
    have hm2 : p i2 ∈ lowCompVerts G C := (hp_mem _).mpr ⟨i2, rfl⟩
    have hd0 := lowCompVerts_degree_eq_two hm0
    have hd1 := lowCompVerts_degree_eq_two hm1
    have hd2 := lowCompVerts_degree_eq_two hm2
    rcases hhit (p i0) (p i1) (p i2) h02 h01 h12 hd0 hd1 hd2 with h | h | h
    · exact ⟨p i0, h, hm0⟩
    · exact ⟨p i1, h, hm1⟩
    · exact ⟨p i2, h, hm2⟩
  refine Finset.card_le_card_of_injOn
    (fun C => if h : C ∈ (componentFinset (lowSubgraph G)).filter (IsChargedLowComp G)
      then (hex C h).choose else Classical.choice hconn.nonempty) ?_ ?_
  · intro C hC
    have hC' : C ∈ (componentFinset (lowSubgraph G)).filter (IsChargedLowComp G) :=
      Finset.mem_coe.mp hC
    dsimp only
    rw [Finset.mem_coe, dif_pos hC']
    exact (hex C hC').choose_spec.1
  · intro C₁ hC₁ C₂ hC₂ heq
    have hC₁' : C₁ ∈ (componentFinset (lowSubgraph G)).filter (IsChargedLowComp G) :=
      Finset.mem_coe.mp hC₁
    have hC₂' : C₂ ∈ (componentFinset (lowSubgraph G)).filter (IsChargedLowComp G) :=
      Finset.mem_coe.mp hC₂
    dsimp only at heq
    rw [dif_pos hC₁', dif_pos hC₂'] at heq
    have hm1 := (hex C₁ hC₁').choose_spec.2
    have hm2 := (hex C₂ hC₂').choose_spec.2
    rw [heq] at hm1
    obtain ⟨_, hc1⟩ := (mem_lowCompVerts G C₁ _).mp hm1
    obtain ⟨_, hc2⟩ := (mem_lowCompVerts G C₂ _).mp hm2
    exact hc1.symm.trans hc2

/-- If every low triple in a connected graph `G` (`δ ≥ 2, Δ ≥ 3`) contains a vertex of a set `P`
of size `≤ 1`, then `G` has at most one low component of order `≥ 4` (in fact `≥ 3`). -/
private lemma atMostOne_lowComp_ge4_of_card_hitting_le_one {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj]
    (hconn : G.Connected) (hmin : ∀ v : W, 2 ≤ G.degree v) (hmax : ∃ v : W, 3 ≤ G.degree v)
    (P : Finset W) (hPcard : P.card ≤ 1)
    (hhit : ∀ x y z : W, x ≠ z → G.Adj x y → G.Adj y z →
      G.degree x = 2 → G.degree y = 2 → G.degree z = 2 →
      x ∈ P ∨ y ∈ P ∨ z ∈ P) :
    ∀ C₁ C₂ : (lowSubgraph G).ConnectedComponent,
      4 ≤ (lowCompVerts G C₁).card → 4 ≤ (lowCompVerts G C₂).card → C₁ = C₂ := by
  have hex : ∀ C : (lowSubgraph G).ConnectedComponent,
      3 ≤ (lowCompVerts G C).card → ∃ v ∈ P, v ∈ lowCompVerts G C := by
    intro C hge3
    obtain ⟨_, p, _, _, hp_inj, hp_mem, hp_adj, _, _, _, _, _⟩ := lowComp_is_path hconn hmin hmax C
    let i0 : Fin (lowCompVerts G C).card := ⟨0, by omega⟩
    let i1 : Fin (lowCompVerts G C).card := ⟨1, by omega⟩
    let i2 : Fin (lowCompVerts G C).card := ⟨2, by omega⟩
    have h02 : p i0 ≠ p i2 := fun h => by
      have := congrArg Fin.val (hp_inj h); dsimp [i0, i2] at this; omega
    have h01 : G.Adj (p i0) (p i1) := (hp_adj i0 i1).mpr (by left; rfl)
    have h12 : G.Adj (p i1) (p i2) := (hp_adj i1 i2).mpr (by left; rfl)
    have hm0 : p i0 ∈ lowCompVerts G C := (hp_mem _).mpr ⟨i0, rfl⟩
    have hm1 : p i1 ∈ lowCompVerts G C := (hp_mem _).mpr ⟨i1, rfl⟩
    have hm2 : p i2 ∈ lowCompVerts G C := (hp_mem _).mpr ⟨i2, rfl⟩
    rcases hhit (p i0) (p i1) (p i2) h02 h01 h12
      (lowCompVerts_degree_eq_two hm0) (lowCompVerts_degree_eq_two hm1)
      (lowCompVerts_degree_eq_two hm2) with h | h | h
    · exact ⟨p i0, h, hm0⟩
    · exact ⟨p i1, h, hm1⟩
    · exact ⟨p i2, h, hm2⟩
  intro C₁ C₂ h1 h2
  obtain ⟨v₁, hv₁P, hv₁C⟩ := hex C₁ (by omega)
  obtain ⟨v₂, hv₂P, hv₂C⟩ := hex C₂ (by omega)
  have hv12 : v₁ = v₂ := Finset.card_le_one.mp hPcard v₁ hv₁P v₂ hv₂P
  rw [hv12] at hv₁C
  obtain ⟨_, hc1⟩ := (mem_lowCompVerts G C₁ v₂).mp hv₁C
  obtain ⟨_, hc2⟩ := (mem_lowCompVerts G C₂ v₂).mp hv₂C
  exact hc1.symm.trans hc2

/-- Componentwise upper bound on `k12IsolationNumber`:
`ι₁(G) ≤ ∑ c, ι₁(G[c])`. -/
private lemma k12IsolationNumber_le_sum_components {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [∀ c : G.ConnectedComponent, Fintype c.supp] :
    k12IsolationNumber G ≤
      ∑ c ∈ componentFinset G, k12IsolationNumber (G.induce c.supp) := by
  have hex : ∀ c : G.ConnectedComponent,
      ∃ Sc : Finset c.supp, Sc.card = k12IsolationNumber (G.induce c.supp) ∧
        IsK12IsolatingSet (G.induce c.supp) Sc :=
    fun c => exists_k12IsolatingSet_card_eq (G.induce c.supp)
  choose S hcard hS using hex
  classical
  let Stot : Finset V :=
    (componentFinset G).biUnion fun c => (S c).map ⟨Subtype.val, Subtype.val_injective⟩
  have hStot : IsK12IsolatingSet G Stot := by
    intro u hu x y hx hy hux huy
    let c := G.connectedComponentMk u
    have hu_c : u ∈ c.supp := (SimpleGraph.ConnectedComponent.mem_supp_iff c u).mpr rfl
    have hx_c : x ∈ c.supp := by
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
      exact (SimpleGraph.ConnectedComponent.eq.mpr hux.reachable).symm
    have hy_c : y ∈ c.supp := by
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
      exact (SimpleGraph.ConnectedComponent.eq.mpr huy.reachable).symm
    have hnot : ∀ (z : V) (hz : z ∈ c.supp),
        (z ∉ Stot ∧ ∀ s ∈ Stot, ¬ G.Adj s z) →
        (⟨z, hz⟩ : c.supp) ∉ S c ∧ ∀ s ∈ S c, ¬ (G.induce c.supp).Adj s ⟨z, hz⟩ := by
      intro z hz ⟨hz1, hz2⟩
      refine ⟨?_, ?_⟩
      · intro hmem
        apply hz1
        rw [Finset.mem_biUnion]
        exact ⟨c, mem_componentFinset G c, Finset.mem_map.mpr ⟨⟨z, hz⟩, hmem, rfl⟩⟩
      · intro s hs hadj
        apply hz2 s.1
        · rw [Finset.mem_biUnion]
          exact ⟨c, mem_componentFinset G c, Finset.mem_map.mpr ⟨s, hs, rfl⟩⟩
        · exact hadj
    exact congrArg Subtype.val
      (hS c ⟨u, hu_c⟩ (hnot u hu_c hu) ⟨x, hx_c⟩ ⟨y, hy_c⟩ (hnot x hx_c hx) (hnot y hy_c hy) hux huy)
  have hdisj : Set.PairwiseDisjoint (↑(componentFinset G) : Set G.ConnectedComponent)
      (fun c => (S c).map ⟨Subtype.val, Subtype.val_injective⟩) := by
    intro c₁ _ c₂ _ hne
    exact Finset.disjoint_left.mpr fun v hv₁ hv₂ => by
      obtain ⟨u₁, _, rfl⟩ := Finset.mem_map.mp hv₁
      obtain ⟨u₂, _, heq⟩ := Finset.mem_map.mp hv₂
      have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff c₁ u₁.1).mp u₁.2
      have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff c₂ u₂.1).mp u₂.2
      dsimp at heq
      rw [heq] at h2
      exact hne (h1.symm.trans h2)
  calc k12IsolationNumber G ≤ Stot.card := k12IsolationNumber_le hStot
    _ = ∑ c ∈ componentFinset G, ((S c).map ⟨Subtype.val, Subtype.val_injective⟩).card :=
        Finset.card_biUnion hdisj
    _ = ∑ c ∈ componentFinset G, (S c).card :=
        Finset.sum_congr rfl fun c _ => Finset.card_map _
    _ = ∑ c ∈ componentFinset G, k12IsolationNumber (G.induce c.supp) :=
        Finset.sum_congr rfl fun c _ => hcard c

/-- Arithmetic helper: `∑ i ∈ s, f i / 4 ≤ (∑ i ∈ s, f i) / 4`. -/
private lemma sum_div_four_le {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∑ i ∈ s, f i / 4 ≤ (∑ i ∈ s, f i) / 4 := by
  have hmul : 4 * (∑ i ∈ s, f i / 4) ≤ ∑ i ∈ s, f i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    omega
  omega

/-- In any maximum cut of a triangle-free subcubic graph `X`, no 3-vertex path of degree-2
vertices in `crossingGraph X c` consists solely of degree-3 vertices of `X`. -/
private lemma maxCut_no_all_cubic_low_triple {V : Type*} [Fintype V] [DecidableEq V]
    {X : SimpleGraph V} [DecidableRel X.Adj] {c : V → Bool}
    (htf : X.CliqueFree 3) (hmax : IsMaxCut X c)
    {x y z : V} (hxz : x ≠ z)
    (hxy : (crossingGraph X c).Adj x y) (hyz : (crossingGraph X c).Adj y z)
    (hdx : (crossingGraph X c).degree x = 2)
    (hdy : (crossingGraph X c).degree y = 2)
    (hdz : (crossingGraph X c).degree z = 2)
    (hx3 : X.degree x = 3) (hy3 : X.degree y = 3) (hz3 : X.degree z = 3) :
    False := by
  let F := crossingGraph X c
  let N := noncrossingGraph X c
  have hxy_ne : x ≠ y := F.ne_of_adj hxy
  have hyz_ne : y ≠ z := F.ne_of_adj hyz
  have hnotxz : ¬ X.Adj x z := not_adj_of_cliqueFree_three htf hxy.1 hyz.1
  let U : Finset V := {x, y, z}
  have hmx : x ∉ ({y, z} : Finset V) := by simp [hxy_ne, hxz]
  have hsum_sl : ∑ v ∈ U, switchSlack X c v = 3 := by
    rw [Finset.sum_insert hmx, Finset.sum_pair hyz_ne]
    have hsx := degree_crossing_add_noncrossing X c x
    have hsy := degree_crossing_add_noncrossing X c y
    have hsz := degree_crossing_add_noncrossing X c z
    unfold switchSlack
    omega
  have hF_edges : edgeCountIn F U = 2 := by
    have h2e := two_mul_edgeCountIn F U
    rw [Finset.sum_insert hmx, Finset.sum_pair hyz_ne] at h2e
    have hcx : (F.neighborFinset x ∩ U).card = 1 := by
      have heq : F.neighborFinset x ∩ U = {y} := by
        ext v
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, U, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hv, rfl | rfl | rfl⟩
          · exact (F.loopless.irrefl _ hv).elim
          · rfl
          · exact (hnotxz hv.1).elim
        · rintro rfl
          exact ⟨hxy, Or.inr (Or.inl rfl)⟩
      rw [heq, Finset.card_singleton]
    have hcy : (F.neighborFinset y ∩ U).card = 2 := by
      have heq : F.neighborFinset y ∩ U = {x, z} := by
        ext v
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, U, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hv, rfl | rfl | rfl⟩
          · exact Or.inl rfl
          · exact (F.loopless.irrefl _ hv).elim
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨F.symm.symm _ _ hxy, Or.inl rfl⟩
          · exact ⟨hyz, Or.inr (Or.inr rfl)⟩
      rw [heq, Finset.card_pair hxz]
    have hcz : (F.neighborFinset z ∩ U).card = 1 := by
      have heq : F.neighborFinset z ∩ U = {y} := by
        ext v
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, U, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hv, rfl | rfl | rfl⟩
          · exact (hnotxz (X.symm.symm _ _ hv.1)).elim
          · rfl
          · exact (F.loopless.irrefl _ hv).elim
        · rintro rfl
          exact ⟨F.symm.symm _ _ hyz, Or.inr (Or.inl rfl)⟩
      rw [heq, Finset.card_singleton]
    omega
  have hN_edges : edgeCountIn N U = 0 := by
    apply edgeCountIn_eq_zero_of_indep
    intro u hu v hv hnc
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact N.loopless.irrefl _ hnc
    · exact hxy.2 hnc.2
    · exact hnotxz hnc.1
    · exact hxy.2 hnc.2.symm
    · exact N.loopless.irrefl _ hnc
    · exact hyz.2 hnc.2
    · exact hnotxz (X.symm.symm _ _ hnc.1)
    · exact hyz.2 hnc.2.symm
    · exact N.loopless.irrefl _ hnc
  have hloss := isMaxCut_switchLoss_nonneg hmax U
  rw [hsum_sl, hF_edges, hN_edges] at hloss
  omega

/-- Helper: for any (connected or disconnected) triangle-free cubic graph `B`,
`ι₁(B) ≤ |V(B)| / 4`. -/
theorem cubic_isolation_bound
    (hHY : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      H.Connected → (∀ v : Fin n, 2 ≤ H.degree v) → (∃ v : Fin n, 3 ≤ H.degree v) →
      (∀ C₁ C₂ : (lowSubgraph H).ConnectedComponent,
        4 ≤ (lowCompVerts H C₁).card → 4 ≤ (lowCompVerts H C₂).card → C₁ = C₂) →
      2 * totalDominationNumber H ≤ n + hyChargedCount H)
    {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj]
    (htf : B.CliqueFree 3)
    (hcubic : B.IsRegularOfDegree 3) :
    k12IsolationNumber B ≤ Fintype.card V / 4 := by
  obtain ⟨c, hmax⟩ := exists_isMaxCut B
  let F := crossingGraph B c
  have hmin : ∀ v : V, 2 ≤ F.degree v := by
    intro v
    have hb := (maxCut_basic_degree hmax v).2.1 (hcubic v)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    dsimp only [F]
    rcases hb.1 with h | h <;> omega
  have hno : ∀ v : V, F.degree v = 2 →
      ∀ u w : V, F.Adj v u → F.Adj v w → F.degree u = 2 → F.degree w = 2 → u = w := by
    intro v hv u w hvu hvw hu hw
    by_contra huw
    exact maxCut_no_all_cubic_low_triple htf hmax huw (F.symm.symm _ _ hvu) hvw hu hv hw
      (hcubic u) (hcubic v) (hcubic w)
  have htds := two_mul_tds_le_card_of_no_low_triple hHY F hmin hno
  obtain ⟨D, hDcard, hD⟩ := exists_totalDominationNumber_card_eq (hasNoIsolated_of_two_le_degree hmin)
  have hiso := two_mul_k12IsolationNumber_le_of_tds (fun x => (hcubic x).le) hmax hD
  omega

/-! ## 2. Theorem 3.1 (`thm:one-pole`): One-Pole Bound -/

/-- A one-pole graph (one degree-2 vertex, all others degree 3) has odd vertex count. -/
private lemma one_pole_card_odd {V : Type*} [Fintype V] [DecidableEq V]
    (A : SimpleGraph V) [DecidableRel A.Adj]
    (r : V) (hr : A.degree r = 2) (hcubic : ∀ x : V, x ≠ r → A.degree x = 3) :
    Fintype.card V % 2 = 1 := by
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges A
  have hsplit := Finset.add_sum_erase Finset.univ (fun x : V => A.degree x) (Finset.mem_univ r)
  have herase : ∑ x ∈ Finset.univ.erase r, A.degree x = 3 * (Fintype.card V - 1) := by
    have hcongr : ∑ x ∈ Finset.univ.erase r, A.degree x =
        ∑ _x ∈ Finset.univ.erase r, 3 :=
      Finset.sum_congr rfl fun x hx => hcubic x (Finset.mem_erase.mp hx).1
    rw [hcongr, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ r),
      Finset.card_univ, mul_comm]
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  omega

/-- Helper: in `one_pole_bound`, the exact 6-edge cut-size decomposition when deleting `{x, r, y}`. -/
private lemma cutSize_delete_triple {V : Type*} [Fintype V] [DecidableEq V]
    (A : SimpleGraph V) [DecidableRel A.Adj]
    {x r y a b c d : V}
    (hxr : x ≠ r) (hxy : x ≠ y) (hry : r ≠ y)
    (hxa : x ≠ a) (hxc : x ≠ c) (hxb : x ≠ b) (hxd : x ≠ d)
    (hra : r ≠ a) (hrc : r ≠ c) (hrb : r ≠ b) (hrd : r ≠ d)
    (hya : y ≠ a) (hyc : y ≠ c) (hyb : y ≠ b) (hyd : y ≠ d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hNr : A.neighborFinset r = {x, y})
    (hNx : A.neighborFinset x = {r, a, c})
    (hNy : A.neighborFinset y = {r, b, d})
    (col' : V → Bool) :
    cutSize A col' =
      cutSize (A.induce {v : V | v ∉ ({x, r, y} : Finset V)}) (fun v => col' v.1) +
      (if col' x ≠ col' r then 1 else 0) +
      (if col' r ≠ col' y then 1 else 0) +
      (if col' x ≠ col' a then 1 else 0) +
      (if col' x ≠ col' c then 1 else 0) +
      (if col' y ≠ col' b then 1 else 0) +
      (if col' y ≠ col' d then 1 else 0) := by
  let T : Finset V := {x, r, y}
  let K := A.induce {v : V | v ∉ T}
  let F' := crossingGraph A col'
  let FK := crossingGraph K (fun v => col' v.1)
  have h2A := two_mul_cutSize A col'
  have h2K := two_mul_cutSize K (fun v => col' v.1)
  have hdeg_eq : ∀ v : V, F'.degree v = ∑ w ∈ A.neighborFinset v, if col' v ≠ col' w then 1 else 0 := by
    intro v
    rw [Finset.sum_boole, Nat.cast_id, ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp [F', SimpleGraph.mem_neighborFinset]
  have hdeg_r : F'.degree r = (if col' x ≠ col' r then 1 else 0) + (if col' r ≠ col' y then 1 else 0) := by
    rw [hdeg_eq r, hNr, Finset.sum_pair hxy]
    have : (col' r ≠ col' x) ↔ (col' x ≠ col' r) := ne_comm
    simp [this]
  have hdeg_x : F'.degree x = (if col' x ≠ col' r then 1 else 0) +
      (if col' x ≠ col' a then 1 else 0) + (if col' x ≠ col' c then 1 else 0) := by
    rw [hdeg_eq x, hNx, Finset.sum_insert (by simp [hra, hrc]), Finset.sum_pair hac]
    omega
  have hdeg_y : F'.degree y = (if col' r ≠ col' y then 1 else 0) +
      (if col' y ≠ col' b then 1 else 0) + (if col' y ≠ col' d then 1 else 0) := by
    rw [hdeg_eq y, hNy, Finset.sum_insert (by simp [hrb, hrd]), Finset.sum_pair hbd]
    have : (col' y ≠ col' r) ↔ (col' r ≠ col' y) := ne_comm
    simp only [this]
    omega
  have hadj_T : ∀ v : V, v ∉ T →
      (A.neighborFinset v ∩ T) =
        (if v = a ∨ v = c then {x} else ∅) ∪ (if v = b ∨ v = d then {y} else ∅) := by
    intro v hv
    ext w
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_union, T,
      Finset.mem_insert, Finset.mem_singleton]
    have hvr : ¬ A.Adj v r := by
      intro h
      have hw : v ∈ A.neighborFinset r := (SimpleGraph.mem_neighborFinset _ _ _).mpr h.symm
      rw [hNr] at hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      apply hv
      rcases hw with rfl | rfl <;> simp [T]
    have hvx : A.Adj v x ↔ v = a ∨ v = c := by
      rw [← SimpleGraph.adj_comm, ← SimpleGraph.mem_neighborFinset, hNx]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | h | h)
        · exact (hv (by simp [T])).elim
        · exact Or.inl h
        · exact Or.inr h
      · rintro (rfl | rfl) <;> simp
    have hvy : A.Adj v y ↔ v = b ∨ v = d := by
      rw [← SimpleGraph.adj_comm, ← SimpleGraph.mem_neighborFinset, hNy]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | h | h)
        · exact (hv (by simp [T])).elim
        · exact Or.inl h
        · exact Or.inr h
      · rintro (rfl | rfl) <;> simp
    constructor
    · rintro ⟨hvw, rfl | rfl | rfl⟩
      · left; simp [hvx.mp hvw]
      · exact (hvr hvw).elim
      · right; simp [hvy.mp hvw]
    · rintro (h | h)
      · split_ifs at h with hp
        · rw [Finset.mem_singleton.mp h]; exact ⟨hvx.mpr hp, Or.inl rfl⟩
        · simp at h
      · split_ifs at h with hp
        · rw [Finset.mem_singleton.mp h]; exact ⟨hvy.mpr hp, Or.inr (Or.inr rfl)⟩
        · simp at h
  have hfilt_sing : ∀ (u w : V),
      (({w} : Finset V).filter (fun z => col' u ≠ col' z)).card =
        if col' w ≠ col' u then 1 else 0 := by
    intro u w
    by_cases hc : col' w ≠ col' u
    · have hc' : col' u ≠ col' w := hc.symm
      rw [Finset.filter_singleton, if_pos hc', Finset.card_singleton, if_pos hc]
    · have hc' : ¬ (col' u ≠ col' w) := fun h => hc h.symm
      rw [Finset.filter_singleton, if_neg hc', Finset.card_empty, if_neg hc]
  have hdeg_out : ∀ v : {u : V // u ∉ T},
      F'.degree v.1 = FK.degree v +
        (if v.1 = a then if col' x ≠ col' a then 1 else 0 else 0) +
        (if v.1 = c then if col' x ≠ col' c then 1 else 0 else 0) +
        (if v.1 = b then if col' y ≠ col' b then 1 else 0 else 0) +
        (if v.1 = d then if col' y ≠ col' d then 1 else 0 else 0) := by
    intro v
    have hKdeg : FK.degree v = ((F'.neighborFinset v.1) \ T).card := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
      · intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset]
        exact ⟨hw, w.2⟩
      · intro w₁ _ w₂ _ h; exact Subtype.ext h
      · intro w hw
        rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hw
        refine ⟨⟨w, hw.2⟩, ?_, rfl⟩
        rw [SimpleGraph.mem_neighborFinset]
        exact hw.1
    have hsplit := Finset.card_inter_add_card_sdiff (F'.neighborFinset v.1) T
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hsplit
    have hinter : (F'.neighborFinset v.1 ∩ T).card =
        (if v.1 = a then if col' x ≠ col' a then 1 else 0 else 0) +
        (if v.1 = c then if col' x ≠ col' c then 1 else 0 else 0) +
        (if v.1 = b then if col' y ≠ col' b then 1 else 0 else 0) +
        (if v.1 = d then if col' y ≠ col' d then 1 else 0 else 0) := by
      have hfilt : F'.neighborFinset v.1 ∩ T =
          (A.neighborFinset v.1 ∩ T).filter (fun w => col' v.1 ≠ col' w) := by
        ext w
        simp only [Finset.mem_inter, Finset.mem_filter, SimpleGraph.mem_neighborFinset, F',
          crossingGraph_adj]
        tauto
      rw [hfilt, hadj_T v.1 v.2]
      by_cases hva : v.1 = a
      · rw [hva]
        have h1 : ¬ (a = b ∨ a = d) := by simp [hab, had]
        rw [if_pos (Or.inl rfl), if_neg h1, Finset.union_empty, hfilt_sing,
          if_pos rfl, if_neg hac, if_neg hab, if_neg had]
        omega
      · by_cases hvc : v.1 = c
        · rw [hvc]
          have h1 : ¬ (c = b ∨ c = d) := by simp [hbc.symm, hcd]
          rw [if_pos (Or.inr rfl), if_neg h1, Finset.union_empty, hfilt_sing,
            if_neg hac.symm, if_pos rfl, if_neg hbc.symm, if_neg hcd]
          omega
        · by_cases hvb : v.1 = b
          · rw [hvb]
            have h1 : ¬ (b = a ∨ b = c) := by simp [hab.symm, hbc]
            rw [if_neg h1, if_pos (Or.inl rfl), Finset.empty_union, hfilt_sing,
              if_neg hab.symm, if_neg hbc, if_pos rfl, if_neg hbd]
            omega
          · by_cases hvd : v.1 = d
            · rw [hvd]
              have h1 : ¬ (d = a ∨ d = c) := by simp [had.symm, hcd.symm]
              rw [if_neg h1, if_pos (Or.inr rfl), Finset.empty_union, hfilt_sing,
                if_neg had.symm, if_neg hcd.symm, if_neg hbd.symm, if_pos rfl]
              omega
            · simp [hva, hvc, hvb, hvd]
    omega
  have hsum_all : ∑ v : V, F'.degree v =
      (∑ v ∈ T, F'.degree v) + ∑ v ∈ Finset.univ \ T, F'.degree v := by
    rw [← Finset.sum_union Finset.disjoint_sdiff]
    congr 1
    ext v; simp
  have hsum_T : ∑ v ∈ T, F'.degree v = F'.degree x + F'.degree r + F'.degree y := by
    dsimp only [T]
    rw [Finset.sum_insert (by simp [hxr, hxy]), Finset.sum_pair hry]
    omega
  have hsum_out : ∑ v ∈ Finset.univ \ T, F'.degree v =
      (∑ v : {u : V // u ∉ T}, FK.degree v) +
      (if col' x ≠ col' a then 1 else 0) +
      (if col' x ≠ col' c then 1 else 0) +
      (if col' y ≠ col' b then 1 else 0) +
      (if col' y ≠ col' d then 1 else 0) := by
    have hbij : ∑ v ∈ Finset.univ \ T, F'.degree v =
        ∑ v : {u : V // u ∉ T}, F'.degree v.1 := by
      refine Finset.sum_bij (fun v hv => ⟨v, (Finset.mem_sdiff.mp hv).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · intro v _; exact ⟨v.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, v.2⟩, rfl⟩
      · intro _ _; rfl
    rw [hbij]
    have hcongr := Finset.sum_congr rfl fun v (_ : v ∈ Finset.univ) => hdeg_out v
    rw [hcongr]
    simp only [Finset.sum_add_distrib]
    have haT : a ∉ T := by simp [T, hxa.symm, hra.symm, hya.symm]
    have hcT : c ∉ T := by simp [T, hxc.symm, hrc.symm, hyc.symm]
    have hbT : b ∉ T := by simp [T, hxb.symm, hrb.symm, hyb.symm]
    have hdT : d ∉ T := by simp [T, hxd.symm, hrd.symm, hyd.symm]
    have hsum_ind : ∀ (w : V) (hw : w ∉ T) (val : ℕ),
        (∑ v : {u : V // u ∉ T}, if v.1 = w then val else 0) = val := by
      intro w hw val
      have heq : (∑ v : {u : V // u ∉ T}, if v.1 = w then val else 0) =
          ∑ v : {u : V // u ∉ T}, if ⟨w, hw⟩ = v then val else 0 := by
        refine Finset.sum_congr rfl fun v _ => ?_
        have : v.1 = w ↔ (⟨w, hw⟩ : {u : V // u ∉ T}) = v :=
          ⟨fun h => Subtype.ext h.symm, fun h => (congrArg Subtype.val h).symm⟩
        simp [this]
      rw [heq, Finset.sum_ite_eq Finset.univ (⟨w, hw⟩ : {u : V // u ∉ T}) (fun _ => val), if_pos (Finset.mem_univ _)]
    rw [hsum_ind a haT, hsum_ind c hcT, hsum_ind b hbT, hsum_ind d hdT]
  change 2 * cutSize A col' = ∑ v : V, F'.degree v at h2A
  change 2 * cutSize (A.induce {v : V | v ∉ ({x, r, y} : Finset V)}) (fun v => col' v.1) = ∑ v : {u : V // u ∉ T}, FK.degree v at h2K
  omega

/-- Helper 1 for `one_pole_bound`: in the leaf-free counterexample regime, `|V| ≡ 3 (mod 4)` and
every maximum cut forces both neighbors of `r` to have crossing degree 2. -/
private lemma one_pole_noleaf_forced
    (hHY : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      H.Connected → (∀ v : Fin n, 2 ≤ H.degree v) → (∃ v : Fin n, 3 ≤ H.degree v) →
      (∀ C₁ C₂ : (lowSubgraph H).ConnectedComponent,
        4 ≤ (lowCompVerts H C₁).card → 4 ≤ (lowCompVerts H C₂).card → C₁ = C₂) →
      2 * totalDominationNumber H ≤ n + hyChargedCount H)
    {V : Type*} [Fintype V] [DecidableEq V]
    (A : SimpleGraph V) [DecidableRel A.Adj]
    (hconn : A.Connected) (htf : A.CliqueFree 3)
    (r : V) (hr : A.degree r = 2) (hcubic : ∀ x : V, x ≠ r → A.degree x = 3)
    (hnoleaf : ∀ col : V → Bool, IsMaxCut A col → ∀ x : V, 2 ≤ (crossingGraph A col).degree x)
    (hgt : Fintype.card V / 4 < k12IsolationNumber A) :
    Fintype.card V % 4 = 3 ∧
      ∀ col : V → Bool, IsMaxCut A col →
        ∀ z : V, A.Adj r z → (crossingGraph A col).degree z = 2 := by
  have hdeg : ∀ x : V, A.degree x = 2 ∨ A.degree x = 3 := fun x =>
    if h : x = r then Or.inl (h ▸ hr) else Or.inr (hcubic x h)
  have hsub : ∀ x : V, A.degree x ≤ 3 := fun x => by rcases hdeg x with h | h <;> omega
  have huniq_port : ∀ x : V, A.degree x = 2 → x = r := fun x hx => by
    by_contra hne; have := hcubic x hne; omega
  have hports : ∀ p q : V, A.degree p = 2 → A.degree q = 2 → ¬ A.Adj p q := by
    intro p q hp hq hadj
    rw [huniq_port p hp, huniq_port q hq] at hadj
    exact A.loopless.irrefl r hadj
  have hodd : Fintype.card V % 2 = 1 := one_pole_card_odd A r hr hcubic
  have hstep : ∀ col : V → Bool, IsMaxCut A col →
      Fintype.card V % 4 = 3 ∧ ∀ z : V, A.Adj r z → (crossingGraph A col).degree z = 2 := by
    intro col hmax
    let F := crossingGraph A col
    have hFconn : F.Connected := (maxCut_connected_iff hmax).mp hconn
    have hFmin : ∀ x : V, 2 ≤ F.degree x := hnoleaf col hmax
    have hFmax : ∃ x : V, 3 ≤ F.degree x := by
      by_contra hlt
      push Not at hlt
      have hreg : ∀ x : V, F.degree x = 2 := fun x => by have := hFmin x; have := hlt x; omega
      have heven := even_card_of_bipartite_two_regular F col (fun _ _ h => crossingGraph_bipartite A col h) hreg
      omega
    have hFhit : ∀ u v w : V, u ≠ w → F.Adj u v → F.Adj v w →
        F.degree u = 2 → F.degree v = 2 → F.degree w = 2 →
        u ∈ ({r} : Finset V) ∨ v ∈ ({r} : Finset V) ∨ w ∈ ({r} : Finset V) := by
      intro u v w huw huv hvw du dv dw
      rcases maxCut_noleaf_triple_type htf hdeg hports hnoleaf hmax huw huv hvw du dv dw
        with ⟨_, hv2, _⟩ | ⟨hu2, _, hw2⟩
      · exact Or.inr (Or.inl (Finset.mem_singleton.mpr (huniq_port v hv2)))
      · exact (huw ((huniq_port u hu2).trans (huniq_port w hw2).symm)).elim
    have hhy_le1 : hyChargedCount F ≤ 1 := by
      simpa using hyChargedCount_le_card_hitting hFconn hFmin hFmax {r} hFhit
    have hhy := hy_of_fin hHY F hFconn hFmin hFmax
      (atMostOne_lowComp_ge4_of_card_hitting_le_one hFconn hFmin hFmax {r} (by simp) hFhit)
    obtain ⟨D, hDcard, hD⟩ :=
      exists_totalDominationNumber_card_eq (hasNoIsolated_of_two_le_degree hFmin)
    have hiso := two_mul_k12IsolationNumber_le_of_tds hsub hmax hD
    have hmod4 : Fintype.card V % 4 = 3 := by omega
    have hhy_pos : 1 ≤ hyChargedCount F := by omega
    refine ⟨hmod4, ?_⟩
    classical
    rw [hyChargedCount_eq_card_filter] at hhy_pos
    obtain ⟨C, hC⟩ := Finset.card_pos.mp hhy_pos
    have hCch : IsChargedLowComp F C := (Finset.mem_filter.mp hC).2
    have hCge3 : 3 ≤ (lowCompVerts F C).card := by
      have hpos := lowCompVerts_card_pos F C
      unfold IsChargedLowComp at hCch
      omega
    obtain ⟨_, p, _, _, hp_inj, hp_mem, hp_adj, _, _, _, _, _⟩ :=
      lowComp_is_path hFconn hFmin hFmax C
    let i0 : Fin (lowCompVerts F C).card := ⟨0, by omega⟩
    let i1 : Fin (lowCompVerts F C).card := ⟨1, by omega⟩
    let i2 : Fin (lowCompVerts F C).card := ⟨2, by omega⟩
    have h02 : p i0 ≠ p i2 := fun h => by
      have := congrArg Fin.val (hp_inj h); dsimp [i0, i2] at this; omega
    have h01 : F.Adj (p i0) (p i1) := (hp_adj i0 i1).mpr (by left; rfl)
    have h12 : F.Adj (p i1) (p i2) := (hp_adj i1 i2).mpr (by left; rfl)
    have hd0 := lowCompVerts_degree_eq_two ((hp_mem _).mpr ⟨i0, rfl⟩)
    have hd1 := lowCompVerts_degree_eq_two ((hp_mem _).mpr ⟨i1, rfl⟩)
    have hd2 := lowCompVerts_degree_eq_two ((hp_mem _).mpr ⟨i2, rfl⟩)
    have hp1_eq : p i1 = r := by
      rcases maxCut_noleaf_triple_type htf hdeg hports hnoleaf hmax h02 h01 h12 hd0 hd1 hd2
        with ⟨_, h1, _⟩ | ⟨h0, _, h2⟩
      · exact huniq_port _ h1
      · exact (h02 ((huniq_port _ h0).trans (huniq_port _ h2).symm)).elim
    have hNr : A.neighborFinset r = {p i0, p i2} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rw [SimpleGraph.mem_neighborFinset]
        rcases hw with rfl | rfl
        · exact (hp1_eq ▸ h01.symm).1
        · exact (hp1_eq ▸ h12).1
      · rw [Finset.card_pair h02, SimpleGraph.card_neighborFinset_eq_degree, hr]
    intro z hrz
    have hzmem : z ∈ ({p i0, p i2} : Finset V) :=
      hNr ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr hrz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzmem
    rcases hzmem with rfl | rfl
    · exact hd0
    · exact hd2
  obtain ⟨col₀, hmax₀⟩ := exists_isMaxCut A
  exact ⟨(hstep col₀ hmax₀).1, fun col hmax => (hstep col hmax).2⟩

/-- Helper 2 for `one_pole_bound`: cut-size bounds on `K = A - {x, r, y}` from extending to `A`. -/
private lemma one_pole_K_bounds {V : Type*} [Fintype V] [DecidableEq V]
    {A : SimpleGraph V} [DecidableRel A.Adj] {col : V → Bool}
    (hmax : IsMaxCut A col)
    {x r y a b c d : V}
    (hxr : x ≠ r) (hxy : x ≠ y) (hry : r ≠ y)
    (hxa : x ≠ a) (hxc : x ≠ c) (hxb : x ≠ b) (hxd : x ≠ d)
    (har : a ≠ r) (hrc : r ≠ c) (hbr : b ≠ r) (hrd : r ≠ d)
    (hya : y ≠ a) (hyc : y ≠ c) (hyb : y ≠ b) (hyd : y ≠ d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hNr_A : A.neighborFinset r = {x, y})
    (hNx_A : A.neighborFinset x = {r, a, c})
    (hNy_A : A.neighborFinset y = {r, b, d})
    (hrxA : A.Adj r x) (hxaA : A.Adj x a) (hxcA : A.Adj x c)
    (hcol_rx : col r ≠ col x) (hcol_xy : col x = col y)
    (hcol_ar : col a = col r) (hcol_br : col b = col r)
    (hcol_cx : col c = col x) (hcol_dx : col d = col x)
    (hnoleaf : ∀ col' : V → Bool, IsMaxCut A col' → ∀ v : V, 2 ≤ (crossingGraph A col').degree v)
    (hforced : ∀ col' : V → Bool, IsMaxCut A col' → ∀ z : V, A.Adj r z → (crossingGraph A col').degree z = 2) :
    let T : Finset V := {x, r, y}
    let K := A.induce {v : V | v ∉ T}
    let colK₀ : {v : V // v ∉ T} → Bool := fun v => col v.1
    let aK : {v : V // v ∉ T} := ⟨a, by simp [T, hxa.symm, har, hya.symm]⟩
    let bK : {v : V // v ∉ T} := ⟨b, by simp [T, hxb.symm, hbr, hyb.symm]⟩
    let cK : {v : V // v ∉ T} := ⟨c, by simp [T, hxc.symm, hrc.symm, hyc.symm]⟩
    let dK : {v : V // v ∉ T} := ⟨d, by simp [T, hxd.symm, hrd.symm, hyd.symm]⟩
    IsMaxCut K colK₀ ∧
    (∀ colK, colK aK = colK cK ∨ colK bK = colK dK → cutSize K colK + 1 ≤ cutSize K colK₀) ∧
    (∀ colK, colK aK = colK cK → colK bK = colK dK → colK aK ≠ colK bK →
      cutSize K colK + 2 ≤ cutSize K colK₀) ∧
    (∀ colK, colK aK = colK cK → colK bK = colK dK → colK aK = colK bK →
      cutSize K colK + 3 ≤ cutSize K colK₀) := by
  intro T K colK₀ aK bK cK dK
  have haT : a ∉ T := aK.2
  have hbT : b ∉ T := bK.2
  have hcT : c ∉ T := cK.2
  have hdT : d ∉ T := dK.2
  have hcut_decomp : ∀ col' : V → Bool,
      cutSize A col' =
        cutSize K (fun v => col' v.1) +
        (if col' x ≠ col' r then 1 else 0) +
        (if col' r ≠ col' y then 1 else 0) +
        (if col' x ≠ col' a then 1 else 0) +
        (if col' x ≠ col' c then 1 else 0) +
        (if col' y ≠ col' b then 1 else 0) +
        (if col' y ≠ col' d then 1 else 0) := fun col' =>
    cutSize_delete_triple A hxr hxy hry hxa hxc hxb hxd har.symm hrc hbr.symm hrd hya hyc hyb hyd
      hab hac had hbc hbd hcd hNr_A hNx_A hNy_A col'
  have hcutA_col : cutSize A col = cutSize K colK₀ + 4 := by
    have h := hcut_decomp col
    have h1 : col x ≠ col r := hcol_rx.symm
    have h2 : col r ≠ col y := fun heq => hcol_rx (heq.trans hcol_xy.symm)
    have h3 : col x ≠ col a := fun heq => hcol_rx (hcol_ar.symm.trans heq.symm)
    have h4 : ¬ (col x ≠ col c) := not_not.mpr hcol_cx.symm
    have h5 : col y ≠ col b := fun heq => hcol_rx ((hcol_br.symm.trans heq.symm).trans hcol_xy.symm)
    have h6 : ¬ (col y ≠ col d) := not_not.mpr (hcol_xy.symm.trans hcol_dx.symm)
    rw [if_pos h1, if_pos h2, if_pos h3, if_neg h4, if_pos h5, if_neg h6] at h
    exact h
  let extCut : ({v : V // v ∉ T} → Bool) → Bool → Bool → Bool → (V → Bool) :=
    fun colK bx br by_ v =>
      if h : v ∉ T then colK ⟨v, h⟩
      else if v = x then bx else if v = r then br else by_
  have hext_eq : ∀ colK bx br by_,
      (fun v : {v : V // v ∉ T} => extCut colK bx br by_ v.1) = colK ∧
      extCut colK bx br by_ x = bx ∧
      extCut colK bx br by_ r = br ∧
      extCut colK bx br by_ y = by_ ∧
      extCut colK bx br by_ a = colK aK ∧
      extCut colK bx br by_ b = colK bK ∧
      extCut colK bx br by_ c = colK cK ∧
      extCut colK bx br by_ d = colK dK := by
    intro colK bx br by_
    refine ⟨funext fun v => by simp [extCut, v.2], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [extCut, T]
    · simp [extCut, T, hxr.symm]
    · simp [extCut, T, hxy.symm, hry.symm]
    · simp [extCut, haT, aK]
    · simp [extCut, hbT, bK]
    · simp [extCut, hcT, cK]
    · simp [extCut, hdT, dK]
  have hext_cut : ∀ colK bx br by_,
      cutSize A (extCut colK bx br by_) =
        cutSize K colK +
        (if bx ≠ br then 1 else 0) +
        (if br ≠ by_ then 1 else 0) +
        (if bx ≠ colK aK then 1 else 0) +
        (if bx ≠ colK cK then 1 else 0) +
        (if by_ ≠ colK bK then 1 else 0) +
        (if by_ ≠ colK dK then 1 else 0) := by
    intro colK bx br by_
    obtain ⟨hres, hx', hr', hy', ha', hb', hc', hd'⟩ := hext_eq colK bx br by_
    have hd := hcut_decomp (extCut colK bx br by_)
    have hKeq : cutSize K (fun v => extCut colK bx br by_ v.1) = cutSize K colK :=
      congrArg (cutSize K) hres
    rw [hKeq, hx', hr', hy', ha', hb', hc', hd'] at hd
    exact hd
  have hbonus_ge4_ne : ∀ (ba bb bc bd : Bool), bb ≠ bd →
      4 ≤ (if (!ba) ≠ ba then 1 else 0) + (if ba ≠ (!ba) then 1 else 0) +
          (if (!ba) ≠ ba then 1 else 0) + (if (!ba) ≠ bc then 1 else 0) +
          (if (!ba) ≠ bb then 1 else 0) + (if (!ba) ≠ bd then 1 else 0) := by
    intro ba bb bc bd h; revert h; cases ba <;> cases bb <;> cases bc <;> cases bd <;> decide
  have hbonus_ge5_same_ac : ∀ (ba bb bc bd : Bool), ba = bc → (bb ≠ bd ∨ ba = bb) →
      5 ≤ (if (!ba) ≠ ba then 1 else 0) + (if ba ≠ (!ba) then 1 else 0) +
          (if (!ba) ≠ ba then 1 else 0) + (if (!ba) ≠ bc then 1 else 0) +
          (if (!ba) ≠ bb then 1 else 0) + (if (!ba) ≠ bd then 1 else 0) := by
    intro ba bb bc bd h1 h2; revert h1 h2; cases ba <;> cases bb <;> cases bc <;> cases bd <;> decide
  have hbonus_ge5_same_bd : ∀ (ba bb bc bd : Bool), bb = bd → (ba ≠ bc ∨ bb = ba) →
      5 ≤ (if (!bb) ≠ bb then 1 else 0) + (if bb ≠ (!bb) then 1 else 0) +
          (if (!bb) ≠ ba then 1 else 0) + (if (!bb) ≠ bc then 1 else 0) +
          (if (!bb) ≠ bb then 1 else 0) + (if (!bb) ≠ bd then 1 else 0) := by
    intro ba bb bc bd h1 h2; revert h1 h2; cases ba <;> cases bb <;> cases bc <;> cases bd <;> decide
  have hbonus_eq5_opp : ∀ (ba bb bc bd : Bool), ba = bc → bb = bd → ba ≠ bb →
      (if (!ba) ≠ ba then 1 else 0) + (if ba ≠ (!bb) then 1 else 0) +
      (if (!ba) ≠ ba then 1 else 0) + (if (!ba) ≠ bc then 1 else 0) +
      (if (!bb) ≠ bb then 1 else 0) + (if (!bb) ≠ bd then 1 else 0) = 5 := by
    intro ba bb bc bd h1 h2 h3; revert h1 h2 h3; cases ba <;> cases bb <;> cases bc <;> cases bd <;> decide
  have hbonus_eq6_same : ∀ (ba bb bc bd : Bool), ba = bc → bb = bd → ba = bb →
      (if (!ba) ≠ ba then 1 else 0) + (if ba ≠ (!ba) then 1 else 0) +
      (if (!ba) ≠ ba then 1 else 0) + (if (!ba) ≠ bc then 1 else 0) +
      (if (!ba) ≠ bb then 1 else 0) + (if (!ba) ≠ bd then 1 else 0) = 6 := by
    intro ba bb bc bd h1 h2 h3; revert h1 h2 h3; cases ba <;> cases bb <;> cases bc <;> cases bd <;> decide
  have hK_break : ∀ colK : {v : V // v ∉ T} → Bool,
      colK aK = colK cK ∨ colK bK = colK dK → cutSize K colK + 1 ≤ cutSize K colK₀ := by
    intro colK hbr_case
    rcases hbr_case with hac_eq | hbd_eq
    · by_cases hcase : colK bK ≠ colK dK ∨ colK aK = colK bK
      · have hd := hext_cut colK (!colK aK) (colK aK) (!colK aK)
        have hle := hmax (extCut colK (!colK aK) (colK aK) (!colK aK))
        have hb := hbonus_ge5_same_ac (colK aK) (colK bK) (colK cK) (colK dK) hac_eq hcase
        omega
      · push Not at hcase
        have hd := hext_cut colK (!colK aK) (colK aK) (!colK bK)
        have hle := hmax (extCut colK (!colK aK) (colK aK) (!colK bK))
        have hb := hbonus_eq5_opp (colK aK) (colK bK) (colK cK) (colK dK) hac_eq hcase.1 hcase.2
        omega
    · by_cases hcase : colK aK ≠ colK cK ∨ colK bK = colK aK
      · have hd := hext_cut colK (!colK bK) (colK bK) (!colK bK)
        have hle := hmax (extCut colK (!colK bK) (colK bK) (!colK bK))
        have hb := hbonus_ge5_same_bd (colK aK) (colK bK) (colK cK) (colK dK) hbd_eq hcase
        omega
      · push Not at hcase
        have hd := hext_cut colK (!colK aK) (colK aK) (!colK bK)
        have hle := hmax (extCut colK (!colK aK) (colK aK) (!colK bK))
        have hb := hbonus_eq5_opp (colK aK) (colK bK) (colK cK) (colK dK) hcase.1 hbd_eq hcase.2.symm
        omega
  refine ⟨?_, hK_break, ?_, ?_⟩
  · -- `IsMaxCut K colK₀`
    intro colK
    by_cases hbd_eq : colK bK = colK dK
    · have := hK_break colK (Or.inr hbd_eq); omega
    · have hd := hext_cut colK (!colK aK) (colK aK) (!colK aK)
      have hle := hmax (extCut colK (!colK aK) (colK aK) (!colK aK))
      have hb := hbonus_ge4_ne (colK aK) (colK bK) (colK cK) (colK dK) hbd_eq
      omega
  · -- `hK_both_opp`
    intro colK hac_eq hbd_eq hab_ne
    let col' := extCut colK (!colK aK) (colK aK) (!colK bK)
    obtain ⟨_, hx', hr', hy', _, _, _, _⟩ := hext_eq colK (!colK aK) (colK aK) (!colK bK)
    have hd := hext_cut colK (!colK aK) (colK aK) (!colK bK)
    have hb := hbonus_eq5_opp (colK aK) (colK bK) (colK cK) (colK dK) hac_eq hbd_eq hab_ne
    have hcut5 : cutSize A col' = cutSize K colK + 5 := by dsimp only [col']; omega
    have hle := hmax col'
    by_contra hlt
    have heqM : cutSize A col' = cutSize A col := by omega
    have hmax' : IsMaxCut A col' := fun c' => heqM ▸ hmax c'
    have hdeg_r : (crossingGraph A col').degree r = 1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have heq_nb : (crossingGraph A col').neighborFinset r = {x} := by
        ext w
        simp only [SimpleGraph.mem_neighborFinset, crossingGraph_adj, Finset.mem_singleton]
        constructor
        · rintro ⟨hrw, hcolw⟩
          have hw : w ∈ ({x, y} : Finset V) := hNr_A ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr hrw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · rfl
          · exact (hcolw (by dsimp only [col']; rw [hr', hy']; exact bool_eq_not_of_ne hab_ne)).elim
        · rintro rfl
          exact ⟨hrxA, by dsimp only [col']; rw [hr', hx']; cases colK aK <;> decide⟩
      rw [heq_nb, Finset.card_singleton]
    have h2 := hnoleaf col' hmax' r
    omega
  · -- `hK_both_same`
    intro colK hac_eq hbd_eq hab_eq
    let col' := extCut colK (!colK aK) (colK aK) (!colK aK)
    obtain ⟨_, hx', hr', _, ha', _, hc', _⟩ := hext_eq colK (!colK aK) (colK aK) (!colK aK)
    have hd := hext_cut colK (!colK aK) (colK aK) (!colK aK)
    have hb := hbonus_eq6_same (colK aK) (colK bK) (colK cK) (colK dK) hac_eq hbd_eq hab_eq
    have hcut6 : cutSize A col' = cutSize K colK + 6 := by dsimp only [col']; omega
    have hle := hmax col'
    by_contra hlt
    have heqM : cutSize A col' = cutSize A col := by omega
    have hmax' : IsMaxCut A col' := fun c' => heqM ▸ hmax c'
    have hdeg_x : (crossingGraph A col').degree x = 3 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have heq_nb : (crossingGraph A col').neighborFinset x = {r, a, c} := by
        ext w
        simp only [SimpleGraph.mem_neighborFinset, crossingGraph_adj, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hxw, _⟩
          have hw := hNx_A ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr hxw
          simpa using hw
        · rintro (rfl | rfl | rfl)
          · exact ⟨hrxA.symm, by dsimp only [col']; rw [hx', hr']; cases colK aK <;> decide⟩
          · exact ⟨hxaA, by dsimp only [col']; rw [hx', ha']; cases colK aK <;> decide⟩
          · exact ⟨hxcA, by dsimp only [col']; rw [hx', hc', ← hac_eq]; cases colK aK <;> decide⟩
      rw [heq_nb, Finset.card_insert_of_notMem (by simp [har.symm, hrc]), Finset.card_pair hac]
    have h2 := hforced col' hmax' x hrxA
    omega

/-- Helper 3a for `one_pole_bound`: ports of `K` have `J`-degree 2 (`NK`-degree 0),
`δ(J) ≥ 2`, and `J` has no low triple. -/
private lemma one_pole_J_no_triple {W : Type*} [Fintype W] [DecidableEq W]
    {K : SimpleGraph W} [DecidableRel K.Adj] {colK₀ : W → Bool}
    (hK_tf : K.CliqueFree 3)
    {aK bK cK dK : W}
    (hab : aK ≠ bK) (hac : aK ≠ cK) (had : aK ≠ dK)
    (hbc : bK ≠ cK) (hbd : bK ≠ dK) (hcd : cK ≠ dK)
    (hnot_ac : ¬ K.Adj aK cK) (hnot_bd : ¬ K.Adj bK dK)
    (hcol_ab : colK₀ aK = colK₀ bK) (hcol_ac : colK₀ aK ≠ colK₀ cK) (hcol_cd : colK₀ cK = colK₀ dK)
    (hK_deg : ∀ v : W, K.degree v = if v ∈ ({aK, bK, cK, dK} : Finset W) then 2 else 3)
    (hKmax : IsMaxCut K colK₀)
    (hK_break : ∀ colK, colK aK = colK cK ∨ colK bK = colK dK → cutSize K colK + 1 ≤ cutSize K colK₀)
    (hK_both_opp : ∀ colK, colK aK = colK cK → colK bK = colK dK → colK aK ≠ colK bK →
      cutSize K colK + 2 ≤ cutSize K colK₀)
    (hK_both_same : ∀ colK, colK aK = colK cK → colK bK = colK dK → colK aK = colK bK →
      cutSize K colK + 3 ≤ cutSize K colK₀) :
    let J := crossingGraph K colK₀
    let NK := noncrossingGraph K colK₀
    (∀ v ∈ ({aK, bK, cK, dK} : Finset W), J.degree v = 2 ∧ NK.degree v = 0) ∧
    (∀ v : W, 2 ≤ J.degree v) ∧
    (∀ v : W, J.degree v = 2 → ∀ u w : W, J.Adj v u → J.Adj v w → J.degree u = 2 → J.degree w = 2 → u = w) := by
  intro J NK
  let portsK : Finset W := {aK, bK, cK, dK}
  have hcol_bd : colK₀ bK ≠ colK₀ dK := by rw [← hcol_ab, ← hcol_cd]; exact hcol_ac
  have hJ_port_deg : ∀ v ∈ portsK, J.degree v = 2 ∧ NK.degree v = 0 := by
    intro v hv
    have hvK2 : K.degree v = 2 := by rw [hK_deg v, if_pos hv]
    have hb := (maxCut_basic_degree hKmax v).2.2 hvK2
    have hsum := degree_crossing_add_noncrossing K colK₀ v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb.1 with h1 | h2
    · exfalso
      have hsl0 : switchSlack K colK₀ v = 0 := by unfold switchSlack; omega
      have hloss0 : (cutSize K colK₀ : ℤ) - (cutSize K (switchCut colK₀ {v}) : ℤ) = 0 := by
        rw [switchCut_cutSize_loss, Finset.sum_singleton, edgeCountIn_singleton,
          edgeCountIn_singleton, hsl0]
        norm_num
      have hbr_sw : switchCut colK₀ {v} aK = switchCut colK₀ {v} cK ∨
          switchCut colK₀ {v} bK = switchCut colK₀ {v} dK := by
        simp only [portsK, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · left; simp only [switchCut, Finset.mem_singleton, ↓reduceIte, hac.symm]
          exact bool_not_eq_of_ne hcol_ac
        · right; simp only [switchCut, Finset.mem_singleton, ↓reduceIte, hbd.symm]
          exact bool_not_eq_of_ne hcol_bd
        · left; simp only [switchCut, Finset.mem_singleton, ↓reduceIte, hac]
          exact bool_eq_not_of_ne hcol_ac
        · right; simp only [switchCut, Finset.mem_singleton, ↓reduceIte, hbd]
          exact bool_eq_not_of_ne hcol_bd
      have := hK_break (switchCut colK₀ {v}) hbr_sw
      omega
    · exact ⟨h2, by dsimp only [J, NK] at *; omega⟩
  have hJ_min : ∀ v : W, 2 ≤ J.degree v := by
    intro v
    by_cases hv : v ∈ portsK
    · exact (hJ_port_deg v hv).1.ge
    · have hv3 : K.degree v = 3 := by rw [hK_deg v, if_neg hv]
      have hb := (maxCut_basic_degree hKmax v).2.1 hv3
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      dsimp only [J]
      rcases hb.1 with h | h <;> omega
  refine ⟨hJ_port_deg, hJ_min, ?_⟩
  intro v hv u w hvu hvw hu hw
  by_contra huw
  have huv : J.Adj u v := J.symm.symm _ _ hvu
  have huv_ne : u ≠ v := J.ne_of_adj huv
  have hvw_ne : v ≠ w := J.ne_of_adj hvw
  have hnotuw : ¬ K.Adj u w := not_adj_of_cliqueFree_three hK_tf huv.1 hvw.1
  let Y : Finset W := {u, v, w}
  have hmu : u ∉ ({v, w} : Finset W) := by simp [huv_ne, huw]
  have hpair_Y : ∀ (p₁ p₂ : W), colK₀ p₁ ≠ colK₀ p₂ → ¬ K.Adj p₁ p₂ → ¬ (p₁ ∈ Y ∧ p₂ ∈ Y) := by
    intro p₁ p₂ hcol12 hnot12 ⟨hp1, hp2⟩
    have hcuw : colK₀ u = colK₀ w := bool_eq_of_ne_ne hvu.2 hvw.2
    simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
    rcases hp1 with rfl | rfl | rfl <;> rcases hp2 with rfl | rfl | rfl
    · exact hcol12 rfl
    · exact hnot12 huv.1
    · exact hcol12 hcuw
    · exact hnot12 huv.1.symm
    · exact hcol12 rfl
    · exact hnot12 hvw.1
    · exact hcol12 hcuw.symm
    · exact hnot12 hvw.1.symm
    · exact hcol12 rfl
  have hnot_ac_Y : ¬ (aK ∈ Y ∧ cK ∈ Y) := hpair_Y aK cK hcol_ac hnot_ac
  have hnot_bd_Y : ¬ (bK ∈ Y ∧ dK ∈ Y) := hpair_Y bK dK hcol_bd hnot_bd
  let YP := Y ∩ portsK
  have hsl_Y : ∑ z ∈ Y, switchSlack K colK₀ z = 3 + (YP.card : ℤ) := by
    have h1 : ∀ z ∈ Y, switchSlack K colK₀ z = 1 + if z ∈ portsK then 1 else 0 := by
      intro z hz
      have hJz : J.degree z = 2 := by
        simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      have hsum := degree_crossing_add_noncrossing K colK₀ z
      by_cases hzP : z ∈ portsK
      · rw [if_pos hzP]
        have hKz := hK_deg z; rw [if_pos hzP] at hKz
        unfold switchSlack; dsimp only [J] at hJz; omega
      · rw [if_neg hzP]
        have hKz := hK_deg z; rw [if_neg hzP] at hKz
        unfold switchSlack; dsimp only [J] at hJz; omega
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_ite_mem]
    have hYcard : Y.card = 3 := by
      rw [Finset.card_insert_of_notMem hmu, Finset.card_pair hvw_ne]
    rw [hYcard]; simp [YP]
  have hF_Y : edgeCountIn J Y = 2 := by
    have h2e := two_mul_edgeCountIn J Y
    rw [Finset.sum_insert hmu, Finset.sum_pair hvw_ne] at h2e
    have hcu : (J.neighborFinset u ∩ Y).card = 1 := by
      have heq : J.neighborFinset u ∩ Y = {v} := by
        ext z; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Y,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hz, rfl | rfl | rfl⟩
          · exact (J.loopless.irrefl _ hz).elim
          · rfl
          · exact (hnotuw hz.1).elim
        · rintro rfl; exact ⟨huv, Or.inr (Or.inl rfl)⟩
      rw [heq, Finset.card_singleton]
    have hcv : (J.neighborFinset v ∩ Y).card = 2 := by
      have heq : J.neighborFinset v ∩ Y = {u, w} := by
        ext z; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Y,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hz, rfl | rfl | rfl⟩
          · exact Or.inl rfl
          · exact (J.loopless.irrefl _ hz).elim
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨hvu, Or.inl rfl⟩
          · exact ⟨hvw, Or.inr (Or.inr rfl)⟩
      rw [heq, Finset.card_pair huw]
    have hcw : (J.neighborFinset w ∩ Y).card = 1 := by
      have heq : J.neighborFinset w ∩ Y = {v} := by
        ext z; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Y,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hz, rfl | rfl | rfl⟩
          · exact (hnotuw hz.1.symm).elim
          · rfl
          · exact (J.loopless.irrefl _ hz).elim
        · rintro rfl; exact ⟨hvw.symm, Or.inr (Or.inl rfl)⟩
      rw [heq, Finset.card_singleton]
    omega
  have hN_Y : edgeCountIn NK Y = 0 := by
    apply edgeCountIn_eq_zero_of_indep
    intro z₁ hz₁ z₂ hz₂ hnc
    simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hz₁ hz₂
    rcases hz₁ with rfl | rfl | rfl <;> rcases hz₂ with rfl | rfl | rfl
    · exact NK.loopless.irrefl _ hnc
    · exact huv.2 hnc.2
    · exact hnotuw hnc.1
    · exact huv.2 hnc.2.symm
    · exact NK.loopless.irrefl _ hnc
    · exact hvw.2 hnc.2
    · exact hnotuw hnc.1.symm
    · exact hvw.2 hnc.2.symm
    · exact NK.loopless.irrefl _ hnc
  have hloss := switchCut_cutSize_loss K colK₀ Y
  dsimp only [J, NK] at hF_Y hN_Y
  rw [hsl_Y, hF_Y, hN_Y] at hloss
  let colK' := switchCut colK₀ Y
  have hpair_card : ∀ (p₁ p₂ : W), ¬ (p₁ ∈ Y ∧ p₂ ∈ Y) →
      (Y ∩ ({p₁, p₂} : Finset W)).card = if p₁ ∈ Y ∨ p₂ ∈ Y then 1 else 0 := by
    intro p₁ p₂ hnot
    by_cases h1 : p₁ ∈ Y
    · have h2 : p₂ ∉ Y := fun hp2 => hnot ⟨h1, hp2⟩
      have heq : Y ∩ ({p₁, p₂} : Finset W) = {p₁} := by
        ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hz, rfl | rfl⟩; rfl; exact (h2 hz).elim
        · rintro rfl; exact ⟨h1, Or.inl rfl⟩
      rw [heq, Finset.card_singleton, if_pos (Or.inl h1)]
    · by_cases h2 : p₂ ∈ Y
      · have heq : Y ∩ ({p₁, p₂} : Finset W) = {p₂} := by
          ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hz, rfl | rfl⟩; exact (h1 hz).elim; rfl
          · rintro rfl; exact ⟨h2, Or.inr rfl⟩
        rw [heq, Finset.card_singleton, if_pos (Or.inr h2)]
      · have heq : Y ∩ ({p₁, p₂} : Finset W) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro z hz; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz.2 with rfl | rfl <;> [exact h1 hz.1; exact h2 hz.1]
        rw [heq, Finset.card_empty, if_neg (by tauto)]
  have hYP_card : YP.card = (if aK ∈ Y ∨ cK ∈ Y then 1 else 0) + (if bK ∈ Y ∨ dK ∈ Y then 1 else 0) := by
    have hsplitP : YP = (Y ∩ ({aK, cK} : Finset W)) ∪ (Y ∩ ({bK, dK} : Finset W)) := by
      ext z
      simp only [YP, portsK, Finset.mem_inter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hz, rfl | rfl | rfl | rfl⟩
        · exact Or.inl ⟨hz, Or.inl rfl⟩
        · exact Or.inr ⟨hz, Or.inl rfl⟩
        · exact Or.inl ⟨hz, Or.inr rfl⟩
        · exact Or.inr ⟨hz, Or.inr rfl⟩
      · rintro (⟨hz, rfl | rfl⟩ | ⟨hz, rfl | rfl⟩)
        · exact ⟨hz, Or.inl rfl⟩
        · exact ⟨hz, Or.inr (Or.inr (Or.inl rfl))⟩
        · exact ⟨hz, Or.inr (Or.inl rfl)⟩
        · exact ⟨hz, Or.inr (Or.inr (Or.inr rfl))⟩
    have hdisjP : Disjoint (Y ∩ ({aK, cK} : Finset W)) (Y ∩ ({bK, dK} : Finset W)) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
      rcases hz1.2 with rfl | rfl <;> rcases hz2.2 with h | h
      · exact hab h
      · exact had h
      · exact hbc h.symm
      · exact hcd h
    rw [hsplitP, Finset.card_union_of_disjoint hdisjP,
      hpair_card aK cK hnot_ac_Y, hpair_card bK dK hnot_bd_Y]
  have hmono_ac : (aK ∈ Y ∨ cK ∈ Y) → colK' aK = colK' cK := by
    rintro (haY | hcY)
    · have hcY : cK ∉ Y := fun hc => hnot_ac_Y ⟨haY, hc⟩
      simp only [colK', switchCut, haY, hcY, ↓reduceIte]
      exact bool_not_eq_of_ne hcol_ac
    · have haY : aK ∉ Y := fun ha => hnot_ac_Y ⟨ha, hcY⟩
      simp only [colK', switchCut, haY, hcY, ↓reduceIte]
      exact bool_eq_not_of_ne hcol_ac
  have hmono_bd : (bK ∈ Y ∨ dK ∈ Y) → colK' bK = colK' dK := by
    rintro (hbY | hdY)
    · have hdY : dK ∉ Y := fun hd => hnot_bd_Y ⟨hbY, hd⟩
      simp only [colK', switchCut, hbY, hdY, ↓reduceIte]
      exact bool_not_eq_of_ne hcol_bd
    · have hbY : bK ∉ Y := fun hb => hnot_bd_Y ⟨hb, hdY⟩
      simp only [colK', switchCut, hbY, hdY, ↓reduceIte]
      exact bool_eq_not_of_ne hcol_bd
  by_cases h1 : aK ∈ Y ∨ cK ∈ Y
  · by_cases h2 : bK ∈ Y ∨ dK ∈ Y
    · have hYP2 : YP.card = 2 := by rw [hYP_card, if_pos h1, if_pos h2]
      by_cases hsame : colK' aK = colK' bK
      · have := hK_both_same colK' (hmono_ac h1) (hmono_bd h2) hsame
        dsimp only [colK'] at *; omega
      · have := hK_both_opp colK' (hmono_ac h1) (hmono_bd h2) hsame
        dsimp only [colK'] at *; omega
    · have hYP1 : YP.card = 1 := by rw [hYP_card, if_pos h1, if_neg h2]
      have := hK_break colK' (Or.inl (hmono_ac h1))
      dsimp only [colK'] at *; omega
  · by_cases h2 : bK ∈ Y ∨ dK ∈ Y
    · have hYP1 : YP.card = 1 := by rw [hYP_card, if_neg h1, if_pos h2]
      have := hK_break colK' (Or.inr (hmono_bd h2))
      dsimp only [colK'] at *; omega
    · have hYP0 : YP.card = 0 := by rw [hYP_card, if_neg h1, if_neg h2]
      have := hKmax colK'
      dsimp only [colK'] at *; omega

/-- Helper 3b for `one_pole_bound`: common `J`-neighbors of `aK, bK` are high, unique, and
have a high third `J`-neighbor. -/
private lemma one_pole_J_common {W : Type*} [Fintype W] [DecidableEq W]
    {K : SimpleGraph W} [DecidableRel K.Adj] {colK₀ : W → Bool}
    {aK bK cK dK : W}
    (hab : aK ≠ bK) (hac : aK ≠ cK) (had : aK ≠ dK)
    (hbc : bK ≠ cK) (hbd : bK ≠ dK)
    (hcol_ab : colK₀ aK = colK₀ bK) (hcol_ac : colK₀ aK ≠ colK₀ cK) (hcol_cd : colK₀ cK = colK₀ dK)
    (hK_deg : ∀ v : W, K.degree v = if v ∈ ({aK, bK, cK, dK} : Finset W) then 2 else 3)
    (hJ_port_deg : ∀ v ∈ ({aK, bK, cK, dK} : Finset W),
      (crossingGraph K colK₀).degree v = 2 ∧ (noncrossingGraph K colK₀).degree v = 0)
    (hJ_min : ∀ v : W, 2 ≤ (crossingGraph K colK₀).degree v)
    (hJ_no_triple : ∀ v : W, (crossingGraph K colK₀).degree v = 2 →
      ∀ u w : W, (crossingGraph K colK₀).Adj v u → (crossingGraph K colK₀).Adj v w →
        (crossingGraph K colK₀).degree u = 2 → (crossingGraph K colK₀).degree w = 2 → u = w)
    (hK_both_same : ∀ colK, colK aK = colK cK → colK bK = colK dK → colK aK = colK bK →
      cutSize K colK + 3 ≤ cutSize K colK₀) :
    let J := crossingGraph K colK₀
    (∀ u : W, J.Adj aK u → J.Adj bK u → J.degree u = 3) ∧
    (∀ u w : W, J.Adj aK u → J.Adj bK u → J.Adj aK w → J.Adj bK w → u = w) ∧
    (∀ u w : W, J.Adj aK u → J.Adj bK u → J.Adj u w → w ≠ aK → w ≠ bK → J.degree w = 3) := by
  intro J
  let NK := noncrossingGraph K colK₀
  let portsK : Finset W := {aK, bK, cK, dK}
  have hcol_bd : colK₀ bK ≠ colK₀ dK := by rw [← hcol_ab, ← hcol_cd]; exact hcol_ac
  have hcommon_high : ∀ u : W, J.Adj aK u → J.Adj bK u →
      J.degree u = 3 ∧ NK.degree u = 0 ∧ u ∉ portsK := by
    intro u hau hbu
    have ha2 : J.degree aK = 2 := (hJ_port_deg aK (by simp)).1
    have hb2 : J.degree bK = 2 := (hJ_port_deg bK (by simp)).1
    have hu_ne2 : J.degree u ≠ 2 := fun hu2 =>
      hab (hJ_no_triple u hu2 aK bK hau.symm hbu.symm ha2 hb2)
    have hu_ge2 := hJ_min u
    have hu_notP : u ∉ portsK := fun hP => hu_ne2 (hJ_port_deg u hP).1
    have huK3 : K.degree u = 3 := by rw [hK_deg u, if_neg hu_notP]
    have hsum := degree_crossing_add_noncrossing K colK₀ u
    exact ⟨by dsimp only [J] at *; omega, by dsimp only [J, NK] at *; omega, hu_notP⟩
  have haJ2 : J.degree aK = 2 := (hJ_port_deg aK (by simp)).1
  have hbJ2 : J.degree bK = 2 := (hJ_port_deg bK (by simp)).1
  have haN0 : NK.degree aK = 0 := (hJ_port_deg aK (by simp)).2
  have hbN0 : NK.degree bK = 0 := (hJ_port_deg bK (by simp)).2
  refine ⟨fun u ha hb => (hcommon_high u ha hb).1, ?_, ?_⟩
  · intro u w hau hbu haw hbw
    by_contra huw
    obtain ⟨huJ3, huN0, huNotP⟩ := hcommon_high u hau hbu
    obtain ⟨hwJ3, hwN0, hwNotP⟩ := hcommon_high w haw hbw
    have hcu_eq_cw : colK₀ u = colK₀ w := bool_eq_of_ne_ne hau.2 haw.2
    have hau_ne : aK ≠ u := J.ne_of_adj hau
    have haw_ne : aK ≠ w := J.ne_of_adj haw
    have hbu_ne : bK ≠ u := J.ne_of_adj hbu
    have hbw_ne : bK ≠ w := J.ne_of_adj hbw
    let U : Finset W := {aK, bK, u, w}
    have hsum_sl : ∑ z ∈ U, switchSlack K colK₀ z = 10 := by
      rw [Finset.sum_insert (by simp [hab, hau_ne, haw_ne]),
        Finset.sum_insert (by simp [hbu_ne, hbw_ne]), Finset.sum_pair huw]
      unfold switchSlack; dsimp only [J, NK] at *; omega
    have hF_U : edgeCountIn J U = 4 := by
      have h2e := two_mul_edgeCountIn J U
      rw [Finset.sum_insert (by simp [hab, hau_ne, haw_ne]),
        Finset.sum_insert (by simp [hbu_ne, hbw_ne]), Finset.sum_pair huw] at h2e
      have hca : (J.neighborFinset aK ∩ U).card = 2 := by
        have heq : J.neighborFinset aK ∩ U = {u, w} := by
          ext z; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, U,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hz, rfl | rfl | rfl | rfl⟩
            · exact (J.loopless.irrefl _ hz).elim
            · exact (hz.2 hcol_ab).elim
            · exact Or.inl rfl
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨hau, Or.inr (Or.inr (Or.inl rfl))⟩
            · exact ⟨haw, Or.inr (Or.inr (Or.inr rfl))⟩
        rw [heq, Finset.card_pair huw]
      have hcb : (J.neighborFinset bK ∩ U).card = 2 := by
        have heq : J.neighborFinset bK ∩ U = {u, w} := by
          ext z; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, U,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hz, rfl | rfl | rfl | rfl⟩
            · exact (hz.2 hcol_ab.symm).elim
            · exact (J.loopless.irrefl _ hz).elim
            · exact Or.inl rfl
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨hbu, Or.inr (Or.inr (Or.inl rfl))⟩
            · exact ⟨hbw, Or.inr (Or.inr (Or.inr rfl))⟩
        rw [heq, Finset.card_pair huw]
      have hcu : (J.neighborFinset u ∩ U).card = 2 := by
        have heq : J.neighborFinset u ∩ U = {aK, bK} := by
          ext z; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, U,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hz, rfl | rfl | rfl | rfl⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact (J.loopless.irrefl _ hz).elim
            · exact (hz.2 hcu_eq_cw).elim
          · rintro (rfl | rfl)
            · exact ⟨hau.symm, Or.inl rfl⟩
            · exact ⟨hbu.symm, Or.inr (Or.inl rfl)⟩
        rw [heq, Finset.card_pair hab]
      have hcw : (J.neighborFinset w ∩ U).card = 2 := by
        have heq : J.neighborFinset w ∩ U = {aK, bK} := by
          ext z; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, U,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hz, rfl | rfl | rfl | rfl⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact (hz.2 hcu_eq_cw.symm).elim
            · exact (J.loopless.irrefl _ hz).elim
          · rintro (rfl | rfl)
            · exact ⟨haw.symm, Or.inl rfl⟩
            · exact ⟨hbw.symm, Or.inr (Or.inl rfl)⟩
        rw [heq, Finset.card_pair hab]
      omega
    have hN_U : edgeCountIn NK U = 0 := by
      apply edgeCountIn_eq_zero_of_indep
      intro z₁ hz₁ z₂ _ hnc
      have hpos : 0 < NK.degree z₁ := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨z₂, (SimpleGraph.mem_neighborFinset _ _ _).mpr hnc⟩
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at hz₁
      rcases hz₁ with rfl | rfl | rfl | rfl <;> omega
    have hloss := switchCut_cutSize_loss K colK₀ U
    dsimp only [J, NK] at hF_U hN_U
    rw [hsum_sl, hF_U, hN_U] at hloss
    let colK' := switchCut colK₀ U
    have hc_notU : cK ∉ U := by
      simp only [U, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hac.symm, hbc.symm, fun h => huNotP (by simp [portsK, h]),
        fun h => hwNotP (by simp [portsK, h])⟩
    have hd_notU : dK ∉ U := by
      simp only [U, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨had.symm, hbd.symm, fun h => huNotP (by simp [portsK, h]),
        fun h => hwNotP (by simp [portsK, h])⟩
    have hac' : colK' aK = colK' cK := by
      simp only [colK', switchCut, show aK ∈ U by simp [U], hc_notU, ↓reduceIte]
      exact bool_not_eq_of_ne hcol_ac
    have hbd' : colK' bK = colK' dK := by
      simp only [colK', switchCut, show bK ∈ U by simp [U], hd_notU, ↓reduceIte]
      exact bool_not_eq_of_ne hcol_bd
    have hab' : colK' aK = colK' bK := by
      simp only [colK', switchCut, show aK ∈ U by simp [U], show bK ∈ U by simp [U], ↓reduceIte]
      rw [hcol_ab]
    have := hK_both_same colK' hac' hbd' hab'
    dsimp only [colK'] at *; omega
  · intro u w hau hbu huw hwa hwb
    obtain ⟨huJ3, huN0, huNotP⟩ := hcommon_high u hau hbu
    have hcw_eq_ca : colK₀ w = colK₀ aK := bool_eq_of_ne_ne huw.2 hau.2.symm
    have hw_notP : w ∉ portsK := by
      simp only [portsK, Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨hwa, hwb, ?_, ?_⟩
      · intro h; rw [h] at hcw_eq_ca; exact hcol_ac hcw_eq_ca.symm
      · intro h; rw [h] at hcw_eq_ca; exact hcol_ac (hcw_eq_ca.symm.trans hcol_cd.symm)
    have hwK3 : K.degree w = 3 := by rw [hK_deg w, if_neg hw_notP]
    have hwJ_ge2 := hJ_min w
    have hsum_w := degree_crossing_add_noncrossing K colK₀ w
    by_contra hwne3
    have hwJ2 : J.degree w = 2 := by dsimp only [J] at *; omega
    have hwN1 : NK.degree w = 1 := by dsimp only [J, NK] at *; omega
    have hau_ne : aK ≠ u := J.ne_of_adj hau
    have hbu_ne : bK ≠ u := J.ne_of_adj hbu
    have huw_ne : u ≠ w := J.ne_of_adj huw
    let U : Finset W := {aK, bK, u, w}
    have hsum_sl : ∑ z ∈ U, switchSlack K colK₀ z = 8 := by
      rw [Finset.sum_insert (by simp [hab, hau_ne, hwa.symm]),
        Finset.sum_insert (by simp [hbu_ne, hwb.symm]), Finset.sum_pair huw_ne]
      unfold switchSlack; dsimp only [J, NK] at *; omega
    have hF_U : edgeCountIn J U = 3 := by
      have h2e := two_mul_edgeCountIn J U
      rw [Finset.sum_insert (by simp [hab, hau_ne, hwa.symm]),
        Finset.sum_insert (by simp [hbu_ne, hwb.symm]), Finset.sum_pair huw_ne] at h2e
      have hca : (J.neighborFinset aK ∩ U).card = 1 := by
        have heq : J.neighborFinset aK ∩ U = {u} := by
          ext z; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, U,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hz, rfl | rfl | rfl | rfl⟩
            · exact (J.loopless.irrefl _ hz).elim
            · exact (hz.2 hcol_ab).elim
            · rfl
            · exact (hz.2 hcw_eq_ca.symm).elim
          · rintro rfl; exact ⟨hau, Or.inr (Or.inr (Or.inl rfl))⟩
        rw [heq, Finset.card_singleton]
      have hcb : (J.neighborFinset bK ∩ U).card = 1 := by
        have heq : J.neighborFinset bK ∩ U = {u} := by
          ext z; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, U,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hz, rfl | rfl | rfl | rfl⟩
            · exact (hz.2 hcol_ab.symm).elim
            · exact (J.loopless.irrefl _ hz).elim
            · rfl
            · exact (hz.2 (hcol_ab.symm.trans hcw_eq_ca.symm)).elim
          · rintro rfl; exact ⟨hbu, Or.inr (Or.inr (Or.inl rfl))⟩
        rw [heq, Finset.card_singleton]
      have hcu : (J.neighborFinset u ∩ U).card = 3 := by
        have heq : J.neighborFinset u ∩ U = {aK, bK, w} := by
          ext z; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, U,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hz, rfl | rfl | rfl | rfl⟩
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact (J.loopless.irrefl _ hz).elim
            · exact Or.inr (Or.inr rfl)
          · rintro (rfl | rfl | rfl)
            · exact ⟨hau.symm, Or.inl rfl⟩
            · exact ⟨hbu.symm, Or.inr (Or.inl rfl)⟩
            · exact ⟨huw, Or.inr (Or.inr (Or.inr rfl))⟩
        rw [heq, Finset.card_insert_of_notMem (by simp [hab, hwa.symm]), Finset.card_pair hwb.symm]
      have hcw : (J.neighborFinset w ∩ U).card = 1 := by
        have heq : J.neighborFinset w ∩ U = {u} := by
          ext z; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, U,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hz, rfl | rfl | rfl | rfl⟩
            · exact (hz.2 hcw_eq_ca).elim
            · exact (hz.2 (hcw_eq_ca.trans hcol_ab)).elim
            · rfl
            · exact (J.loopless.irrefl _ hz).elim
          · rintro rfl; exact ⟨huw.symm, Or.inr (Or.inr (Or.inl rfl))⟩
        rw [heq, Finset.card_singleton]
      omega
    have hN_U : edgeCountIn NK U = 0 := by
      apply edgeCountIn_eq_zero_of_indep
      intro z₁ hz₁ z₂ hz₂ hnc
      have hpos1 : 0 < NK.degree z₁ := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨z₂, (SimpleGraph.mem_neighborFinset _ _ _).mpr hnc⟩
      have hpos2 : 0 < NK.degree z₂ := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨z₁, (SimpleGraph.mem_neighborFinset _ _ _).mpr hnc.symm⟩
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at hz₁ hz₂
      rcases hz₁ with rfl | rfl | rfl | rfl
      · omega
      · omega
      · omega
      · rcases hz₂ with rfl | rfl | rfl | rfl
        · omega
        · omega
        · omega
        · exact NK.loopless.irrefl _ hnc
    have hloss := switchCut_cutSize_loss K colK₀ U
    dsimp only [J, NK] at hF_U hN_U
    rw [hsum_sl, hF_U, hN_U] at hloss
    let colK' := switchCut colK₀ U
    have hc_notU : cK ∉ U := by
      simp only [U, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hac.symm, hbc.symm, fun h => huNotP (by simp [portsK, h]),
        fun h => hw_notP (by simp [portsK, h])⟩
    have hd_notU : dK ∉ U := by
      simp only [U, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨had.symm, hbd.symm, fun h => huNotP (by simp [portsK, h]),
        fun h => hw_notP (by simp [portsK, h])⟩
    have hac' : colK' aK = colK' cK := by
      simp only [colK', switchCut, show aK ∈ U by simp [U], hc_notU, ↓reduceIte]
      exact bool_not_eq_of_ne hcol_ac
    have hbd' : colK' bK = colK' dK := by
      simp only [colK', switchCut, show bK ∈ U by simp [U], hd_notU, ↓reduceIte]
      exact bool_not_eq_of_ne hcol_bd
    have hab' : colK' aK = colK' bK := by
      simp only [colK', switchCut, show aK ∈ U by simp [U], show bK ∈ U by simp [U], ↓reduceIte]
      rw [hcol_ab]
    have := hK_both_same colK' hac' hbd' hab'
    dsimp only [colK'] at *; omega

/-- Helper 4 for `one_pole_bound`: `tripleQuotientGraph F x r y a b` has `δ ≥ 2` and no low triple. -/
private lemma one_pole_Jstar_props {V : Type*} [Fintype V] [DecidableEq V]
    {A : SimpleGraph V} [DecidableRel A.Adj] {col : V → Bool}
    {x r y a b : V}
    (hxa : x ≠ a) (har : a ≠ r) (hya : y ≠ a) (hab : a ≠ b)
    (hxb : x ≠ b) (hbr : b ≠ r) (hyb : y ≠ b)
    (hcol_ab : col a = col b)
    (hJ_deg : (crossingGraph (A.induce {v : V | v ∉ ({x, r, y} : Finset V)}) (fun v => col v.1)).degree
        ⟨a, by simp [hxa.symm, har, hya.symm]⟩ = 2 ∧
      (crossingGraph (A.induce {v : V | v ∉ ({x, r, y} : Finset V)}) (fun v => col v.1)).degree
        ⟨b, by simp [hxb.symm, hbr, hyb.symm]⟩ = 2)
    (hJ_min : ∀ v : {v : V // v ∉ ({x, r, y} : Finset V)},
      2 ≤ (crossingGraph (A.induce {v : V | v ∉ ({x, r, y} : Finset V)}) (fun v => col v.1)).degree v)
    (hJ_no_triple : ∀ v, (crossingGraph (A.induce {v : V | v ∉ ({x, r, y} : Finset V)}) (fun v => col v.1)).degree v = 2 →
      ∀ u w,
        (crossingGraph (A.induce {v : V | v ∉ ({x, r, y} : Finset V)}) (fun v => col v.1)).Adj v u →
        (crossingGraph (A.induce {v : V | v ∉ ({x, r, y} : Finset V)}) (fun v => col v.1)).Adj v w →
        (crossingGraph (A.induce {v : V | v ∉ ({x, r, y} : Finset V)}) (fun v => col v.1)).degree u = 2 →
        (crossingGraph (A.induce {v : V | v ∉ ({x, r, y} : Finset V)}) (fun v => col v.1)).degree w = 2 →
        u = w)
    (hcommon_high : ∀ u,
      (crossingGraph (A.induce {v : V | v ∉ ({x, r, y} : Finset V)}) (fun v => col v.1)).Adj
        ⟨a, by simp [hxa.symm, har, hya.symm]⟩ u →
      (crossingGraph (A.induce {v : V | v ∉ ({x, r, y} : Finset V)}) (fun v => col v.1)).Adj
        ⟨b, by simp [hxb.symm, hbr, hyb.symm]⟩ u →
      (crossingGraph (A.induce {v : V | v ∉ ({x, r, y} : Finset V)}) (fun v => col v.1)).degree u = 3)
    (hcommon_unique : ∀ u w,
      (crossingGraph (A.induce {v : V | v ∉ ({x, r, y} : Finset V)}) (fun v => col v.1)).Adj
        ⟨a, by simp [hxa.symm, har, hya.symm]⟩ u →
      (crossingGraph (A.induce {v : V | v ∉ ({x, r, y} : Finset V)}) (fun v => col v.1)).Adj
        ⟨b, by simp [hxb.symm, hbr, hyb.symm]⟩ u →
      (crossingGraph (A.induce {v : V | v ∉ ({x, r, y} : Finset V)}) (fun v => col v.1)).Adj
        ⟨a, by simp [hxa.symm, har, hya.symm]⟩ w →
      (crossingGraph (A.induce {v : V | v ∉ ({x, r, y} : Finset V)}) (fun v => col v.1)).Adj
        ⟨b, by simp [hxb.symm, hbr, hyb.symm]⟩ w → u = w)
    (hcommon_third_high : ∀ u w,
      (crossingGraph (A.induce {v : V | v ∉ ({x, r, y} : Finset V)}) (fun v => col v.1)).Adj
        ⟨a, by simp [hxa.symm, har, hya.symm]⟩ u →
      (crossingGraph (A.induce {v : V | v ∉ ({x, r, y} : Finset V)}) (fun v => col v.1)).Adj
        ⟨b, by simp [hxb.symm, hbr, hyb.symm]⟩ u →
      (crossingGraph (A.induce {v : V | v ∉ ({x, r, y} : Finset V)}) (fun v => col v.1)).Adj u w →
      w ≠ ⟨a, by simp [hxa.symm, har, hya.symm]⟩ →
      w ≠ ⟨b, by simp [hxb.symm, hbr, hyb.symm]⟩ →
      (crossingGraph (A.induce {v : V | v ∉ ({x, r, y} : Finset V)}) (fun v => col v.1)).degree w = 3) :
    let Jstar := tripleQuotientGraph (crossingGraph A col) x r y a b
    (∀ v, 2 ≤ Jstar.degree v) ∧
    (∀ v, Jstar.degree v = 2 → ∀ u w, Jstar.Adj v u → Jstar.Adj v w →
      Jstar.degree u = 2 → Jstar.degree w = 2 → u = w) := by
  intro Jstar
  let T : Finset V := {x, r, y}
  let K := A.induce {v : V | v ∉ T}
  let J := crossingGraph K (fun v => col v.1)
  let aK : {v : V // v ∉ T} := ⟨a, by simp [T, hxa.symm, har, hya.symm]⟩
  let bK : {v : V // v ∉ T} := ⟨b, by simp [T, hxb.symm, hbr, hyb.symm]⟩
  have haK_ne_bK : aK ≠ bK := fun h => hab (congrArg Subtype.val h)
  have haW : a ∉ ({x, r, y, b} : Finset V) := by simp [hxa.symm, har, hya.symm, hab]
  let q : {v : V // v ∉ ({x, r, y, b} : Finset V)} := ⟨a, haW⟩
  let toK : {v : V // v ∉ ({x, r, y, b} : Finset V)} → {v : V // v ∉ T} :=
    fun v => ⟨v.1, fun h => v.2 (by simp only [T, Finset.mem_insert, Finset.mem_singleton] at h ⊢; tauto)⟩
  have htoK_inj : Function.Injective toK := fun _ _ h => Subtype.ext (congrArg (fun z : {z : V // z ∉ T} => z.1) h)
  have hdeg_q : 3 ≤ Jstar.degree q := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hbij : (Jstar.neighborFinset q).card = (J.neighborFinset aK ∪ J.neighborFinset bK).card := by
      refine Finset.card_bij (fun w _ => toK w) ?_ ?_ ?_
      · intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        obtain ⟨_, hadj⟩ := hw
        simp only [q, ↓reduceIte] at hadj
        rw [Finset.mem_union, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
        exact hadj
      · intro w₁ _ w₂ _ h; exact htoK_inj h
      · intro w hw
        rw [Finset.mem_union, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hw
        have hwb : w.1 ≠ b := by
          intro heq
          have hwbK : w = bK := Subtype.ext heq
          rcases hw with ha | hb
          · exact ha.2 (by change col a = col w.1; rw [heq, hcol_ab])
          · exact J.loopless.irrefl bK (hwbK ▸ hb)
        have hwa : w.1 ≠ a := by
          intro heq
          have hwaK : w = aK := Subtype.ext heq
          rcases hw with ha | hb
          · exact J.loopless.irrefl aK (hwaK ▸ ha)
          · exact hb.2 (by change col b = col w.1; rw [heq, hcol_ab])
        have hwW : w.1 ∉ ({x, r, y, b} : Finset V) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          have hT := w.2; simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at hT
          exact ⟨hT.1, hT.2.1, hT.2.2, hwb⟩
        refine ⟨⟨w.1, hwW⟩, ?_, Subtype.ext rfl⟩
        rw [SimpleGraph.mem_neighborFinset]
        refine ⟨fun heq => hwa (congrArg Subtype.val heq).symm, ?_⟩
        simp only [q, ↓reduceIte]
        exact hw
    have hinter_le1 : (J.neighborFinset aK ∩ J.neighborFinset bK).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro u hu w hw
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hu hw
      exact hcommon_unique u w hu.1 hu.2 hw.1 hw.2
    have huc := Finset.card_union_add_card_inter (J.neighborFinset aK) (J.neighborFinset bK)
    have ha2 : (J.neighborFinset aK).card = 2 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hJ_deg.1
    have hb2 : (J.neighborFinset bK).card = 2 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hJ_deg.2
    omega
  have hdeg_nonq : ∀ v : {u : V // u ∉ ({x, r, y, b} : Finset V)}, v ≠ q →
      (J.Adj aK (toK v) ∧ J.Adj bK (toK v) → Jstar.degree v = 2) ∧
      (¬ (J.Adj aK (toK v) ∧ J.Adj bK (toK v)) → Jstar.degree v = J.degree (toK v)) := by
    intro v hvq
    have hva : v.1 ≠ a := fun h => hvq (Subtype.ext h)
    have hnb_map : ∀ w : {u : V // u ∉ T}, w ≠ aK → w ≠ bK →
        ∃ (hw : w.1 ∉ ({x, r, y, b} : Finset V)),
          (Jstar.Adj v ⟨w.1, hw⟩ ↔ J.Adj (toK v) w) := by
      intro w hwa hwb
      have hwW : w.1 ∉ ({x, r, y, b} : Finset V) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        have hT := w.2; simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at hT
        exact ⟨hT.1, hT.2.1, hT.2.2, fun h => hwb (Subtype.ext h)⟩
      refine ⟨hwW, ?_⟩
      constructor
      · intro hadj
        obtain ⟨_, h⟩ := hadj
        rw [if_neg hva, if_neg (fun h' => hwa (Subtype.ext h'))] at h
        exact h
      · intro hadj
        refine ⟨fun heq => J.ne_of_adj hadj (Subtype.ext (congrArg (fun z : {z : V // z ∉ ({x, r, y, b} : Finset V)} => z.1) heq)), ?_⟩
        rw [if_neg hva, if_neg (fun h' => hwa (Subtype.ext h'))]
        exact hadj
    have hsplit_Jstar : Jstar.degree v =
        (if J.Adj aK (toK v) ∨ J.Adj bK (toK v) then 1 else 0) +
        (J.neighborFinset (toK v) \ {aK, bK}).card := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hqv : Jstar.Adj v q ↔ J.Adj aK (toK v) ∨ J.Adj bK (toK v) := by
        constructor
        · rintro ⟨_, h⟩
          rw [if_neg hva, if_pos rfl] at h
          exact h.imp (fun h' => ⟨h'.1.symm, h'.2.symm⟩) (fun h' => ⟨h'.1.symm, h'.2.symm⟩)
        · intro h
          refine ⟨hvq, ?_⟩
          rw [if_neg hva, if_pos rfl]
          exact h.imp (fun h' => ⟨h'.1.symm, h'.2.symm⟩) (fun h' => ⟨h'.1.symm, h'.2.symm⟩)
      have hcard_other : (Jstar.neighborFinset v \ {q}).card =
          (J.neighborFinset (toK v) \ {aK, bK}).card := by
        refine Finset.card_bij (fun w _ => toK w) ?_ ?_ ?_
        · intro w hw
          rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_singleton] at hw
          rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
            Finset.mem_singleton, not_or]
          have hwa : w.1 ≠ a := fun h => hw.2 (Subtype.ext h)
          have hwb : w.1 ≠ b := fun h => w.2 (by simp [h])
          obtain ⟨_, h⟩ := hw.1
          rw [if_neg hva, if_neg hwa] at h
          exact ⟨h, fun h' => hwa (congrArg Subtype.val h'), fun h' => hwb (congrArg Subtype.val h')⟩
        · intro _ _ _ _ h; exact htoK_inj h
        · intro w hw
          rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
            Finset.mem_singleton, not_or] at hw
          obtain ⟨hwW, hiff⟩ := hnb_map w hw.2.1 hw.2.2
          refine ⟨⟨w.1, hwW⟩, ?_, Subtype.ext rfl⟩
          rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
          exact ⟨hiff.mpr hw.1, fun h => hw.2.1 (Subtype.ext (congrArg (fun z : {z : V // z ∉ ({x, r, y, b} : Finset V)} => z.1) h))⟩
      by_cases hq_adj : J.Adj aK (toK v) ∨ J.Adj bK (toK v)
      · rw [if_pos hq_adj]
        have hqmem : q ∈ Jstar.neighborFinset v :=
          (SimpleGraph.mem_neighborFinset _ _ _).mpr (hqv.mpr hq_adj)
        have := Finset.card_sdiff_add_card_inter (Jstar.neighborFinset v) {q}
        have hinter : Jstar.neighborFinset v ∩ {q} = {q} := by
          ext z; simp only [Finset.mem_inter, Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ hqmem, h⟩⟩
        rw [hinter, Finset.card_singleton, hcard_other] at this
        omega
      · rw [if_neg hq_adj]
        have hqnot : q ∉ Jstar.neighborFinset v := fun h =>
          hq_adj (hqv.mp ((SimpleGraph.mem_neighborFinset _ _ _).mp h))
        have heq : Jstar.neighborFinset v \ {q} = Jstar.neighborFinset v := by
          rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hqnot]
        rw [← heq, hcard_other]
        omega
    have hsplit_J := Finset.card_inter_add_card_sdiff (J.neighborFinset (toK v)) {aK, bK}
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hsplit_J
    constructor
    · rintro ⟨ha, hb⟩
      have hu3 : J.degree (toK v) = 3 := hcommon_high (toK v) ha hb
      have hinter : J.neighborFinset (toK v) ∩ {aK, bK} = {aK, bK} := by
        ext z; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · exact fun h => h.2
        · rintro (rfl | rfl)
          · exact ⟨ha.symm, Or.inl rfl⟩
          · exact ⟨hb.symm, Or.inr rfl⟩
      rw [hinter, Finset.card_pair haK_ne_bK] at hsplit_J
      rw [if_pos (Or.inl ha)] at hsplit_Jstar
      omega
    · intro hnotboth
      by_cases ha : J.Adj aK (toK v)
      · have hb : ¬ J.Adj bK (toK v) := fun hb => hnotboth ⟨ha, hb⟩
        have hinter : J.neighborFinset (toK v) ∩ {aK, bK} = {aK} := by
          ext z; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨hz, rfl | rfl⟩; rfl; exact (hb hz.symm).elim
          · rintro rfl; exact ⟨ha.symm, Or.inl rfl⟩
        rw [hinter, Finset.card_singleton] at hsplit_J
        rw [if_pos (Or.inl ha)] at hsplit_Jstar
        omega
      · by_cases hb : J.Adj bK (toK v)
        · have hinter : J.neighborFinset (toK v) ∩ {aK, bK} = {bK} := by
            ext z; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
              Finset.mem_singleton]
            constructor
            · rintro ⟨hz, rfl | rfl⟩; exact (ha hz.symm).elim; rfl
            · rintro rfl; exact ⟨hb.symm, Or.inr rfl⟩
          rw [hinter, Finset.card_singleton] at hsplit_J
          rw [if_pos (Or.inr hb)] at hsplit_Jstar
          omega
        · have hinter : J.neighborFinset (toK v) ∩ {aK, bK} = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro z hz
            simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
              Finset.mem_singleton] at hz
            rcases hz.2 with rfl | rfl <;> [exact ha hz.1.symm; exact hb hz.1.symm]
          rw [hinter, Finset.card_empty] at hsplit_J
          rw [if_neg (by tauto)] at hsplit_Jstar
          omega
  have hJstar_min : ∀ v, 2 ≤ Jstar.degree v := by
    intro v
    by_cases hvq : v = q
    · rw [hvq]; exact Nat.le_of_succ_le hdeg_q
    · by_cases hboth : J.Adj aK (toK v) ∧ J.Adj bK (toK v)
      · rw [(hdeg_nonq v hvq).1 hboth]
      · rw [(hdeg_nonq v hvq).2 hboth]; exact hJ_min (toK v)
  have hcommon_no_low_nbr : ∀ v w,
      v ≠ q → J.Adj aK (toK v) → J.Adj bK (toK v) → Jstar.Adj v w → 3 ≤ Jstar.degree w := by
    intro v w hvq ha hb hvw
    by_cases hwq : w = q
    · rw [hwq]; exact hdeg_q
    · have hva : v.1 ≠ a := fun h => hvq (Subtype.ext h)
      have hwa : w.1 ≠ a := fun h => hwq (Subtype.ext h)
      have hwb : w.1 ≠ b := fun h => w.2 (by simp [h])
      have hvwJ : J.Adj (toK v) (toK w) := by
        obtain ⟨_, h⟩ := hvw
        rw [if_neg hva, if_neg hwa] at h
        exact h
      have hwJ3 : J.degree (toK w) = 3 :=
        hcommon_third_high (toK v) (toK w) ha hb hvwJ
          (fun h => hwa (congrArg Subtype.val h)) (fun h => hwb (congrArg Subtype.val h))
      have hnotboth : ¬ (J.Adj aK (toK w) ∧ J.Adj bK (toK w)) := by
        rintro ⟨haw, _⟩
        exact bool_false_of_three_ne ha.2 hvwJ.2 haw.2
      rw [(hdeg_nonq w hwq).2 hnotboth, hwJ3]
  refine ⟨hJstar_min, ?_⟩
  intro v hv u w hvu hvw hu hw
  have hvq : v ≠ q := fun h => by rw [h] at hv; omega
  have huq : u ≠ q := fun h => by rw [h] at hu; omega
  have hwq : w ≠ q := fun h => by rw [h] at hw; omega
  have hnot_v : ¬ (J.Adj aK (toK v) ∧ J.Adj bK (toK v)) := fun ⟨ha, hb⟩ => by
    have := hcommon_no_low_nbr v u hvq ha hb hvu; omega
  have hnot_u : ¬ (J.Adj aK (toK u) ∧ J.Adj bK (toK u)) := fun ⟨ha, hb⟩ => by
    have := hcommon_no_low_nbr u v huq ha hb hvu.symm; omega
  have hnot_w : ¬ (J.Adj aK (toK w) ∧ J.Adj bK (toK w)) := fun ⟨ha, hb⟩ => by
    have := hcommon_no_low_nbr w v hwq ha hb hvw.symm; omega
  have hJv : J.degree (toK v) = 2 := by rw [← (hdeg_nonq v hvq).2 hnot_v, hv]
  have hJu : J.degree (toK u) = 2 := by rw [← (hdeg_nonq u huq).2 hnot_u, hu]
  have hJw : J.degree (toK w) = 2 := by rw [← (hdeg_nonq w hwq).2 hnot_w, hw]
  have hvuJ : J.Adj (toK v) (toK u) := by
    obtain ⟨_, h⟩ := hvu
    rw [if_neg (fun h' => hvq (Subtype.ext h')), if_neg (fun h' => huq (Subtype.ext h'))] at h
    exact h
  have hvwJ : J.Adj (toK v) (toK w) := by
    obtain ⟨_, h⟩ := hvw
    rw [if_neg (fun h' => hvq (Subtype.ext h')), if_neg (fun h' => hwq (Subtype.ext h'))] at h
    exact h
  exact htoK_inj (hJ_no_triple (toK v) hJv (toK u) (toK w) hvuJ hvwJ hJu hJw)

/-- **Theorem 3.1 (`thm:one-pole`):** Every finite, simple, connected, triangle-free graph `A`
with exactly one vertex `r` of degree 2 and all other vertices of degree 3 satisfies
`ι₁(A) ≤ |V(A)| / 4`. -/
theorem one_pole_bound
    (hHY : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      H.Connected → (∀ v : Fin n, 2 ≤ H.degree v) → (∃ v : Fin n, 3 ≤ H.degree v) →
      (∀ C₁ C₂ : (lowSubgraph H).ConnectedComponent,
        4 ≤ (lowCompVerts H C₁).card → 4 ≤ (lowCompVerts H C₂).card → C₁ = C₂) →
      2 * totalDominationNumber H ≤ n + hyChargedCount H)
    {V : Type*} [Fintype V] [DecidableEq V]
    (A : SimpleGraph V) [DecidableRel A.Adj]
    (hconn : A.Connected)
    (htf : A.CliqueFree 3)
    (r : V) (hr : A.degree r = 2)
    (hcubic : ∀ x : V, x ≠ r → A.degree x = 3) :
    k12IsolationNumber A ≤ Fintype.card V / 4 := by
  have hdeg : ∀ x : V, A.degree x = 2 ∨ A.degree x = 3 := fun x =>
    if h : x = r then Or.inl (h ▸ hr) else Or.inr (hcubic x h)
  have hsub : ∀ x : V, A.degree x ≤ 3 := fun x => by rcases hdeg x with h | h <;> omega
  have huniq_port : ∀ x : V, A.degree x = 2 → x = r := fun x hx => by
    by_contra hne; have := hcubic x hne; omega
  have hports : ∀ p q : V, A.degree p = 2 → A.degree q = 2 → ¬ A.Adj p q := by
    intro p q hp hq hadj
    rw [huniq_port p hp, huniq_port q hq] at hadj
    exact A.loopless.irrefl r hadj
  -- Case 1: Some maximum cut of `A` has a crossing leaf.
  by_cases hleaf : ∃ col : V → Bool, IsMaxCut A col ∧ (crossingLeaves A col).Nonempty
  · obtain ⟨col, hmax, ⟨l, hl⟩⟩ := hleaf
    have hlr : l = r := huniq_port l (leaf_is_port hdeg hmax hl).1
    have hrL : r ∈ crossingLeaves A col := hlr ▸ hl
    let F' := leafDeletedCrossingGraph A col
    have hmin' : ∀ x : {v : V // v ∉ crossingLeaves A col}, 2 ≤ F'.degree x :=
      leafDeleted_min_degree_two hdeg hports hmax
    have hno' : ∀ v, F'.degree v = 2 →
        ∀ u w, F'.Adj v u → F'.Adj v w → F'.degree u = 2 → F'.degree w = 2 → u = w := by
      intro v hv u w hvu hvw hu hw
      by_contra huw
      have hport := leafDeleted_three_path_has_port htf hdeg hports hmax huw
        (F'.symm.symm _ _ hvu) hvw hu hv hw
      rcases hport with h | h | h
      · exact u.2 (huniq_port u.1 h ▸ hrL)
      · exact v.2 (huniq_port v.1 h ▸ hrL)
      · exact w.2 (huniq_port w.1 h ▸ hrL)
    have htds := two_mul_tds_le_card_of_no_low_triple hHY F' hmin' hno'
    obtain ⟨D', hD'card, hD'⟩ :=
      exists_totalDominationNumber_card_eq (hasNoIsolated_of_two_le_degree hmin')
    have hiso := two_mul_k12IsolationNumber_le_of_leafDeleted_tds hdeg hports hmax hD'
    have hcard_le : Fintype.card {v : V // v ∉ crossingLeaves A col} ≤ Fintype.card V := by
      rw [Fintype.card_subtype]; exact Finset.card_le_univ _
    omega
  -- Case 2: Every maximum cut of `A` is leaf-free.
  push Not at hleaf
  have hnoleaf : ∀ col : V → Bool, IsMaxCut A col → ∀ x : V, 2 ≤ (crossingGraph A col).degree x := by
    intro col hmax x
    have hne1 : (crossingGraph A col).degree x ≠ 1 := by
      intro h1
      exact Finset.notMem_empty x (hleaf col hmax ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ x, h1⟩)
    have hb := maxCut_basic_degree hmax x
    rcases hdeg x with h2 | h3
    · have hmem := (hb.2.2 h2).1; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem; omega
    · have hmem := (hb.2.1 h3).1; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem; omega
  by_contra hgt
  push Not at hgt
  obtain ⟨hmod4, hforced⟩ := one_pole_noleaf_forced hHY A hconn htf r hr hcubic hnoleaf hgt
  obtain ⟨col, hmax⟩ := exists_isMaxCut A
  let m := Fintype.card V / 4
  have hcardV : Fintype.card V = 4 * m + 3 := by omega
  let F := crossingGraph A col
  let N := noncrossingGraph A col
  have hFr : F.degree r = 2 := by
    have h1 := hnoleaf col hmax r
    have h2 := degree_crossing_add_noncrossing A col r
    dsimp only [F] at *; omega
  obtain ⟨x, y, hxy, hFr_nb⟩ := Finset.card_eq_two.mp
    (by rw [SimpleGraph.card_neighborFinset_eq_degree F r]; exact hFr)
  have hrxF : F.Adj r x := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hFr_nb]; simp)
  have hryF : F.Adj r y := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hFr_nb]; simp)
  have hxrF : F.Adj x r := F.symm.symm _ _ hrxF
  have hNr_A : A.neighborFinset r = {x, y} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [SimpleGraph.mem_neighborFinset]
      rcases hw with rfl | rfl <;> [exact hrxF.1; exact hryF.1]
    · rw [Finset.card_pair hxy, SimpleGraph.card_neighborFinset_eq_degree, hr]
  have hxr : x ≠ r := F.ne_of_adj hxrF
  have hry : r ≠ y := F.ne_of_adj hryF
  have hFx : F.degree x = 2 := hforced col hmax x hrxF.1
  have hFy : F.degree y = 2 := hforced col hmax y hryF.1
  have hx3 : A.degree x = 3 := hcubic x hxr
  have hy3 : A.degree y = 3 := hcubic y hry.symm
  have hNx_deg : N.degree x = 1 := by
    have := degree_crossing_add_noncrossing A col x; dsimp only [F, N] at *; omega
  have hNy_deg : N.degree y = 1 := by
    have := degree_crossing_add_noncrossing A col y; dsimp only [F, N] at *; omega
  obtain ⟨a, ha_mem, har⟩ := Finset.exists_mem_ne
    (show 1 < (F.neighborFinset x).card by rw [SimpleGraph.card_neighborFinset_eq_degree]; omega) r
  have hxaF : F.Adj x a := (SimpleGraph.mem_neighborFinset _ _ _).mp ha_mem
  have hFx_nb : F.neighborFinset x = {r, a} := by
    symm; apply Finset.eq_of_subset_of_card_le
    · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [SimpleGraph.mem_neighborFinset]; rcases hw with rfl | rfl <;> [exact hxrF; exact hxaF]
    · rw [Finset.card_pair har.symm, SimpleGraph.card_neighborFinset_eq_degree, hFx]
  obtain ⟨c, hc_nb⟩ := Finset.card_eq_one.mp
    (by rw [SimpleGraph.card_neighborFinset_eq_degree N x]; exact hNx_deg)
  have hxcN : N.Adj x c := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hc_nb]; simp)
  obtain ⟨b, hb_mem, hbr⟩ := Finset.exists_mem_ne
    (show 1 < (F.neighborFinset y).card by rw [SimpleGraph.card_neighborFinset_eq_degree]; omega) r
  have hybF : F.Adj y b := (SimpleGraph.mem_neighborFinset _ _ _).mp hb_mem
  have hFy_nb : F.neighborFinset y = {r, b} := by
    symm; apply Finset.eq_of_subset_of_card_le
    · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [SimpleGraph.mem_neighborFinset]; rcases hw with rfl | rfl <;> [exact hryF.symm; exact hybF]
    · rw [Finset.card_pair hbr.symm, SimpleGraph.card_neighborFinset_eq_degree, hFy]
  obtain ⟨d, hd_nb⟩ := Finset.card_eq_one.mp
    (by rw [SimpleGraph.card_neighborFinset_eq_degree N y]; exact hNy_deg)
  have hydN : N.Adj y d := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hd_nb]; simp)
  have hNx_A : A.neighborFinset x = {r, a, c} := by
    rw [← neighborFinset_crossing_union_noncrossing A col x]
    change F.neighborFinset x ∪ N.neighborFinset x = {r, a, c}
    rw [hFx_nb, hc_nb]; ext w; simp
  have hNy_A : A.neighborFinset y = {r, b, d} := by
    rw [← neighborFinset_crossing_union_noncrossing A col y]
    change F.neighborFinset y ∪ N.neighborFinset y = {r, b, d}
    rw [hFy_nb, hd_nb]; ext w; simp
  have hcol_rx : col r ≠ col x := hrxF.2
  have hcol_xy : col x = col y := bool_eq_of_ne_ne hrxF.2 hryF.2
  have hcol_ar : col a = col r := bool_eq_of_ne_ne hxaF.2 hxrF.2
  have hcol_br : col b = col r := bool_eq_of_ne_ne hybF.2 hryF.2.symm
  have hcol_cx : col c = col x := hxcN.2.symm
  have hcol_dx : col d = col x := hydN.2.symm.trans hcol_xy.symm
  have hnot_xy : ¬ A.Adj x y := not_adj_of_cliqueFree_three htf hxrF.1 hryF.1
  have hnot_ra : ¬ A.Adj r a := not_adj_of_cliqueFree_three htf hrxF.1 hxaF.1
  have hnot_ac : ¬ A.Adj a c := not_adj_of_cliqueFree_three htf hxaF.1.symm hxcN.1
  have hnot_bd : ¬ A.Adj b d := not_adj_of_cliqueFree_three htf hybF.1.symm hydN.1
  have hxa : x ≠ a := F.ne_of_adj hxaF
  have hxc : x ≠ c := N.ne_of_adj hxcN
  have hyb : y ≠ b := F.ne_of_adj hybF
  have hyd : y ≠ d := N.ne_of_adj hydN
  have hxb : x ≠ b := fun h => hcol_rx (hcol_br.symm.trans (h ▸ rfl))
  have hya : y ≠ a := fun h => hcol_rx ((hcol_ar.symm.trans (h ▸ rfl)).trans hcol_xy.symm)
  have hrc : r ≠ c := fun h => hcol_rx (h.symm ▸ hcol_cx)
  have hrd : r ≠ d := fun h => hcol_rx (h.symm ▸ hcol_dx)
  have hac : a ≠ c := fun h => hcol_rx (hcol_ar.symm.trans (h ▸ hcol_cx))
  have had : a ≠ d := fun h => hcol_rx (hcol_ar.symm.trans (h ▸ hcol_dx))
  have hbc : b ≠ c := fun h => hcol_rx (hcol_br.symm.trans (h ▸ hcol_cx))
  have hbd : b ≠ d := fun h => hcol_rx (hcol_br.symm.trans (h ▸ hcol_dx))
  have hxd : x ≠ d := fun h => hnot_xy (h ▸ hydN.1.symm)
  have hyc : y ≠ c := fun h => hnot_xy (h ▸ hxcN.1)
  have hcd : c ≠ d := fun h => hxy (maxCut_noncrossing_matching hsub hmax
    (N.symm.symm _ _ hxcN) (N.symm.symm _ _ (h ▸ hydN)))
  have hab : a ≠ b := by
    intro heq; subst heq
    let U : Finset V := {x, r, y, a}
    have hmx : x ∉ ({r, y, a} : Finset V) := by simp [hxr, hxy, hxa]
    have hmr : r ∉ ({y, a} : Finset V) := by simp [hry, har.symm]
    have hsum_sl : ∑ v ∈ U, switchSlack A col v ≤ 7 := by
      rw [Finset.sum_insert hmx, Finset.sum_insert hmr, Finset.sum_pair hya]
      have hsa := degree_crossing_add_noncrossing A col a
      have ha3 : A.degree a = 3 := hcubic a har
      have hsr := degree_crossing_add_noncrossing A col r
      have hsx := degree_crossing_add_noncrossing A col x
      have hsy := degree_crossing_add_noncrossing A col y
      unfold switchSlack; dsimp only [F, N] at *; omega
    have hF_edges : edgeCountIn F U = 4 := by
      have h2e := two_mul_edgeCountIn F U
      rw [Finset.sum_insert hmx, Finset.sum_insert hmr, Finset.sum_pair hya] at h2e
      have hcx : (F.neighborFinset x ∩ U).card = 2 := by
        have heq : F.neighborFinset x ∩ U = {r, a} := by
          ext v; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, U,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hv, rfl | rfl | rfl | rfl⟩
            · exact (F.loopless.irrefl _ hv).elim
            · exact Or.inl rfl
            · exact (hnot_xy hv.1).elim
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨hxrF, Or.inr (Or.inl rfl)⟩
            · exact ⟨hxaF, Or.inr (Or.inr (Or.inr rfl))⟩
        rw [heq, Finset.card_pair har.symm]
      have hcr : (F.neighborFinset r ∩ U).card = 2 := by
        have heq : F.neighborFinset r ∩ U = {x, y} := by
          ext v; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, U,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hv, rfl | rfl | rfl | rfl⟩
            · exact Or.inl rfl
            · exact (F.loopless.irrefl _ hv).elim
            · exact Or.inr rfl
            · exact (hnot_ra hv.1).elim
          · rintro (rfl | rfl)
            · exact ⟨hrxF, Or.inl rfl⟩
            · exact ⟨hryF, Or.inr (Or.inr (Or.inl rfl))⟩
        rw [heq, Finset.card_pair hxy]
      have hcy : (F.neighborFinset y ∩ U).card = 2 := by
        have heq : F.neighborFinset y ∩ U = {r, a} := by
          ext v; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, U,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hv, rfl | rfl | rfl | rfl⟩
            · exact (hnot_xy hv.1.symm).elim
            · exact Or.inl rfl
            · exact (F.loopless.irrefl _ hv).elim
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨hryF.symm, Or.inr (Or.inl rfl)⟩
            · exact ⟨hybF, Or.inr (Or.inr (Or.inr rfl))⟩
        rw [heq, Finset.card_pair har.symm]
      have hca : (F.neighborFinset a ∩ U).card = 2 := by
        have heq : F.neighborFinset a ∩ U = {x, y} := by
          ext v; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, U,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hv, rfl | rfl | rfl | rfl⟩
            · exact Or.inl rfl
            · exact (hnot_ra hv.1.symm).elim
            · exact Or.inr rfl
            · exact (F.loopless.irrefl _ hv).elim
          · rintro (rfl | rfl)
            · exact ⟨hxaF.symm, Or.inl rfl⟩
            · exact ⟨hybF.symm, Or.inr (Or.inr (Or.inl rfl))⟩
        rw [heq, Finset.card_pair hxy]
      omega
    have hN_edges : edgeCountIn N U = 0 := by
      apply edgeCountIn_eq_zero_of_indep
      intro u hu v hv hnc
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
      · exact N.loopless.irrefl _ hnc
      · exact hxrF.2 hnc.2
      · exact hnot_xy hnc.1
      · exact hxaF.2 hnc.2
      · exact hrxF.2 hnc.2
      · exact N.loopless.irrefl _ hnc
      · exact hryF.2 hnc.2
      · exact hnot_ra hnc.1
      · exact hnot_xy hnc.1.symm
      · exact hryF.2 hnc.2.symm
      · exact N.loopless.irrefl _ hnc
      · exact hybF.2 hnc.2
      · exact hxaF.2 hnc.2.symm
      · exact hnot_ra hnc.1.symm
      · exact hybF.2 hnc.2.symm
      · exact N.loopless.irrefl _ hnc
    have hloss := isMaxCut_switchLoss_nonneg hmax U
    dsimp only [F, N] at hF_edges hN_edges; omega
  -- Build `K = A - {x, r, y}`, `J`, and `Jstar`.
  let T : Finset V := {x, r, y}
  let K := A.induce {v : V | v ∉ T}
  let aK : {v : V // v ∉ T} := ⟨a, by simp [T, hxa.symm, har, hya.symm]⟩
  let bK : {v : V // v ∉ T} := ⟨b, by simp [T, hxb.symm, hbr, hyb.symm]⟩
  let cK : {v : V // v ∉ T} := ⟨c, by simp [T, hxc.symm, hrc.symm, hyc.symm]⟩
  let dK : {v : V // v ∉ T} := ⟨d, by simp [T, hxd.symm, hrd.symm, hyd.symm]⟩
  obtain ⟨hKmax, hK_break, hK_both_opp, hK_both_same⟩ :=
    one_pole_K_bounds hmax hxr hxy hry hxa hxc hxb hxd har hrc hbr hrd hya hyc hyb hyd
      hab hac had hbc hbd hcd hNr_A hNx_A hNy_A hrxF.1 hxaF.1 hxcN.1
      hcol_rx hcol_xy hcol_ar hcol_br hcol_cx hcol_dx hnoleaf hforced
  have hK_tf : K.CliqueFree 3 := by
    intro s ⟨hscl, hscard⟩
    have hclA : A.IsNClique 3 (s.map ⟨Subtype.val, Subtype.val_injective⟩) := by
      refine ⟨?_, by rw [Finset.card_map]; exact hscard⟩
      intro u hu v hv huv
      simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Function.Embedding.coeFn_mk] at hu hv
      obtain ⟨u', hu', rfl⟩ := hu; obtain ⟨v', hv', rfl⟩ := hv
      exact hscl hu' hv' (fun h => huv (congrArg Subtype.val h))
    exact htf _ hclA
  have hK_deg : ∀ v : {u : V // u ∉ T},
      K.degree v = if v ∈ ({aK, bK, cK, dK} : Finset {u : V // u ∉ T}) then 2 else 3 := by
    intro v
    have hK_eq : K.degree v = (A.neighborFinset v.1 \ T).card := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
      · intro w hw; rw [SimpleGraph.mem_neighborFinset] at hw
        exact Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hw, w.2⟩
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro w hw; rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hw
        exact ⟨⟨w, hw.2⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hw.1, rfl⟩
    have hsplit := Finset.card_inter_add_card_sdiff (A.neighborFinset v.1) T
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hsplit
    have hv3 : A.degree v.1 = 3 := hcubic v.1 (fun h => v.2 (by simp [T, h]))
    have hvr : ¬ A.Adj v.1 r := fun h => by
      have hw := hNr_A ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr h.symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      apply v.2; rcases hw with h' | h' <;> simp [T, h']
    have hvx : A.Adj v.1 x ↔ v.1 = a ∨ v.1 = c := by
      rw [← SimpleGraph.adj_comm, ← SimpleGraph.mem_neighborFinset, hNx_A]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h | h | h); exact (v.2 (by simp [T, h])).elim; exact Or.inl h; exact Or.inr h
      · rintro (h | h) <;> simp [h]
    have hvy : A.Adj v.1 y ↔ v.1 = b ∨ v.1 = d := by
      rw [← SimpleGraph.adj_comm, ← SimpleGraph.mem_neighborFinset, hNy_A]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h | h | h); exact (v.2 (by simp [T, h])).elim; exact Or.inl h; exact Or.inr h
      · rintro (h | h) <;> simp [h]
    by_cases hvP : v ∈ ({aK, bK, cK, dK} : Finset {u : V // u ∉ T})
    · rw [if_pos hvP]
      have hinter1 : (A.neighborFinset v.1 ∩ T).card = 1 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvP
        rcases hvP with rfl | rfl | rfl | rfl
        · have heq : A.neighborFinset a ∩ T = {x} := by
            ext w; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, T,
              Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hw, rfl | rfl | rfl⟩
              · rfl
              · exact (hvr hw).elim
              · exfalso; rcases hvy.mp hw with h | h <;> [exact hab h; exact had h]
            · rintro rfl; exact ⟨hxaF.1.symm, Or.inl rfl⟩
          rw [heq, Finset.card_singleton]
        · have heq : A.neighborFinset b ∩ T = {y} := by
            ext w; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, T,
              Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hw, rfl | rfl | rfl⟩
              · exfalso; rcases hvx.mp hw with h | h <;> [exact hab h.symm; exact hbc h]
              · exact (hvr hw).elim
              · rfl
            · rintro rfl; exact ⟨hybF.1.symm, Or.inr (Or.inr rfl)⟩
          rw [heq, Finset.card_singleton]
        · have heq : A.neighborFinset c ∩ T = {x} := by
            ext w; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, T,
              Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hw, rfl | rfl | rfl⟩
              · rfl
              · exact (hvr hw).elim
              · exfalso; rcases hvy.mp hw with h | h <;> [exact hbc h.symm; exact hcd h]
            · rintro rfl; exact ⟨hxcN.1.symm, Or.inl rfl⟩
          rw [heq, Finset.card_singleton]
        · have heq : A.neighborFinset d ∩ T = {y} := by
            ext w; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, T,
              Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hw, rfl | rfl | rfl⟩
              · exfalso; rcases hvx.mp hw with h | h <;> [exact had h.symm; exact hcd h.symm]
              · exact (hvr hw).elim
              · rfl
            · rintro rfl; exact ⟨hydN.1.symm, Or.inr (Or.inr rfl)⟩
          rw [heq, Finset.card_singleton]
      omega
    · rw [if_neg hvP]
      have hinter0 : A.neighborFinset v.1 ∩ T = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hw
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw.2 with rfl | rfl | rfl
        · rcases hvx.mp hw.1 with h | h
          · have hv_eq : v = aK := Subtype.ext h; exact hvP (by simp [hv_eq])
          · have hv_eq : v = cK := Subtype.ext h; exact hvP (by simp [hv_eq])
        · exact hvr hw.1
        · rcases hvy.mp hw.1 with h | h
          · have hv_eq : v = bK := Subtype.ext h; exact hvP (by simp [hv_eq])
          · have hv_eq : v = dK := Subtype.ext h; exact hvP (by simp [hv_eq])
      rw [hinter0, Finset.card_empty] at hsplit; omega
  have habK : aK ≠ bK := fun h => hab (congrArg Subtype.val h)
  have hacK : aK ≠ cK := fun h => hac (congrArg Subtype.val h)
  have hadK : aK ≠ dK := fun h => had (congrArg Subtype.val h)
  have hbcK : bK ≠ cK := fun h => hbc (congrArg Subtype.val h)
  have hbdK : bK ≠ dK := fun h => hbd (congrArg Subtype.val h)
  have hcdK : cK ≠ dK := fun h => hcd (congrArg Subtype.val h)
  have hcol_abK : col aK.1 = col bK.1 := hcol_ar.trans hcol_br.symm
  have hcol_acK : col aK.1 ≠ col cK.1 := by change col a ≠ col c; rw [hcol_ar, hcol_cx]; exact hcol_rx
  have hcol_cdK : col cK.1 = col dK.1 := hcol_cx.trans hcol_dx.symm
  obtain ⟨hJ_port_deg, hJ_min, hJ_no_triple⟩ :=
    one_pole_J_no_triple (K := K) (colK₀ := fun v => col v.1) hK_tf
      habK hacK hadK hbcK hbdK hcdK (fun h => hnot_ac h) (fun h => hnot_bd h)
      hcol_abK hcol_acK hcol_cdK hK_deg hKmax hK_break hK_both_opp hK_both_same
  obtain ⟨hcommon_high, hcommon_unique, hcommon_third_high⟩ :=
    one_pole_J_common (K := K) (colK₀ := fun v => col v.1)
      habK hacK hadK hbcK hbdK hcol_abK hcol_acK hcol_cdK
      hK_deg hJ_port_deg hJ_min hJ_no_triple hK_both_same
  have hJ_deg : (crossingGraph K (fun v => col v.1)).degree aK = 2 ∧
      (crossingGraph K (fun v => col v.1)).degree bK = 2 :=
    ⟨(hJ_port_deg aK (by simp)).1, (hJ_port_deg bK (by simp)).1⟩
  obtain ⟨hJstar_min, hJstar_no_triple⟩ :=
    one_pole_Jstar_props hxa har hya hab hxb hbr hyb (hcol_ar.trans hcol_br.symm)
      hJ_deg hJ_min hJ_no_triple hcommon_high hcommon_unique hcommon_third_high
  -- Apply componentwise Henning–Yeo to `Jstar` and lift to `F`!
  let Jstar := tripleQuotientGraph F x r y a b
  have htds_Jstar := two_mul_tds_le_card_of_no_low_triple hHY Jstar hJstar_min hJstar_no_triple
  have hcard_Jstar : Fintype.card {v : V // v ∉ ({x, r, y, b} : Finset V)} + 4 = Fintype.card V :=
    tripleQuotientGraph_card (fun _ _ h => crossingGraph_bipartite A col h)
      hxrF hryF hxy hxaF hybF har hbr hab
  obtain ⟨D_J, hDcard, hD_J⟩ :=
    exists_totalDominationNumber_card_eq (hasNoIsolated_of_two_le_degree hJstar_min)
  obtain ⟨D_F, hDF_tds, hDF_card, _, _⟩ := bipartite_triple_quotient_lift
    (fun _ _ h => crossingGraph_bipartite A col h) hxrF hryF hxaF hybF har hab hD_J
  have hiso := two_mul_k12IsolationNumber_le_of_tds hsub hmax hDF_tds
  dsimp only [Jstar, F] at htds_Jstar hDcard
  omega

/-! ## 3. Corollary 3.2 (`cor:disconnected`): Disconnected `H = G - v` -/

/-- Adjoin a new apex vertex `none` to a graph `B` on `W`, adjacent precisely to `p₁` and `p₂`. -/
private def adjoinApexGraph {W : Type*} (B : SimpleGraph W) (p₁ p₂ : W) :
    SimpleGraph (Option W) where
  Adj u v :=
    match u, v with
    | some x, some y => B.Adj x y
    | none, some y => y = p₁ ∨ y = p₂
    | some x, none => x = p₁ ∨ x = p₂
    | none, none => False
  symm := ⟨fun u v h => by
    cases u with
    | none => cases v <;> exact h
    | some x =>
      cases v with
      | none => exact h
      | some y => exact B.symm.symm _ _ h⟩
  loopless := ⟨fun u h => by
    cases u with
    | none => exact h
    | some x => exact B.loopless.irrefl x h⟩

private instance instDecidableRelAdjoinApexGraph {W : Type*} [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj] (p₁ p₂ : W) :
    DecidableRel (adjoinApexGraph B p₁ p₂).Adj := fun u v =>
  match u, v with
  | none, none => isFalse id
  | none, some y => inferInstanceAs (Decidable (y = p₁ ∨ y = p₂))
  | some x, none => inferInstanceAs (Decidable (x = p₁ ∨ x = p₂))
  | some x, some y => inferInstanceAs (Decidable (B.Adj x y))

/-- Properties of `adjoinApexGraph B p₁ p₂` when `B` is connected, triangle-free, with two
nonadjacent degree-2 ports `p₁, p₂` and all other vertices of degree 3: it is a connected
triangle-free one-pole with apex `none`. -/
private lemma adjoinApexGraph_one_pole {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (hconn : B.Connected) (htf : B.CliqueFree 3)
    {p₁ p₂ : W} (hp12 : p₁ ≠ p₂) (hnotadj : ¬ B.Adj p₁ p₂)
    (hp₁ : B.degree p₁ = 2) (hp₂ : B.degree p₂ = 2)
    (hrest : ∀ x : W, x ≠ p₁ → x ≠ p₂ → B.degree x = 3) :
    let D := adjoinApexGraph B p₁ p₂
    D.Connected ∧ D.CliqueFree 3 ∧ D.degree none = 2 ∧
      ∀ u : Option W, u ≠ none → D.degree u = 3 := by
  intro D
  have hDconn : D.Connected := by
    refine ⟨fun u v => ?_⟩
    have hto : ∀ w : Option W, D.Reachable none w := by
      intro w
      cases w with
      | none => exact SimpleGraph.Reachable.refl none
      | some x =>
        have hr : B.Reachable p₁ x := hconn p₁ x
        have lift : ∀ {a b : W}, B.Reachable a b → D.Reachable (some a) (some b) := by
          intro a b hab
          obtain ⟨w⟩ := hab
          induction w with
          | nil => exact SimpleGraph.Reachable.refl _
          | cons h _ ih => exact (SimpleGraph.Adj.reachable (G := D) (show D.Adj (some _) (some _) from h)).trans ih
        exact (SimpleGraph.Adj.reachable (show D.Adj none (some p₁) from Or.inl rfl)).trans (lift hr)
    exact (hto u).symm.trans (hto v)
  have hDtf : D.CliqueFree 3 := by
    intro s ⟨hscl, hscard⟩
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hscard
    have h1 : D.Adj a b := hscl (by simp) (by simp) hab
    have h2 : D.Adj a c := hscl (by simp) (by simp) hac
    have h3 : D.Adj b c := hscl (by simp) (by simp) hbc
    cases a with
    | none =>
      cases b with
      | none => exact hab rfl
      | some y =>
        cases c with
        | none => exact hac rfl
        | some z =>
          rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
          · exact hbc rfl
          · exact hnotadj h3
          · exact hnotadj h3.symm
          · exact hbc rfl
    | some x =>
      cases b with
      | none =>
        cases c with
        | none => exact hbc rfl
        | some z =>
          rcases h1 with rfl | rfl <;> rcases h3 with rfl | rfl
          · exact hac rfl
          · exact hnotadj h2
          · exact hnotadj h2.symm
          · exact hac rfl
      | some y =>
        cases c with
        | none =>
          rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl
          · exact hab rfl
          · exact hnotadj h1
          · exact hnotadj h1.symm
          · exact hab rfl
        | some z =>
          exact not_adj_of_cliqueFree_three htf h1 h3 h2
  have hDnone : D.degree none = 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnb : D.neighborFinset none = {some p₁, some p₂} := by
      ext u
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      cases u with
      | none => simp [D, adjoinApexGraph]
      | some x => simp [D, adjoinApexGraph]
    rw [hnb, Finset.card_pair (fun h => hp12 (Option.some.inj h))]
  have hDsome : ∀ u : Option W, u ≠ none → D.degree u = 3 := by
    intro u hu
    cases u with
    | none => exact (hu rfl).elim
    | some x =>
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hsub : (D.neighborFinset (some x)).erase none =
          (B.neighborFinset x).map ⟨Option.some, Option.some_injective W⟩ := by
        ext w
        simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        cases w with
        | none => simp
        | some y =>
          constructor
          · rintro ⟨_, hxy⟩; exact ⟨y, hxy, rfl⟩
          · rintro ⟨z, hxz, hz⟩; exact ⟨Option.some_ne_none _, Option.some.inj hz ▸ hxz⟩
      by_cases hxp : x = p₁ ∨ x = p₂
      · have hmem : none ∈ D.neighborFinset (some x) := by
          rw [SimpleGraph.mem_neighborFinset]; exact hxp
        have hcard := Finset.card_erase_add_one hmem
        rw [hsub, Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree] at hcard
        rcases hxp with rfl | rfl <;> omega
      · have hnotmem : none ∉ D.neighborFinset (some x) := by
          rw [SimpleGraph.mem_neighborFinset]; exact hxp
        have heq := Finset.erase_eq_of_notMem hnotmem
        rw [← heq, hsub, Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree]
        push Not at hxp
        exact hrest x hxp.1 hxp.2
  exact ⟨hDconn, hDtf, hDnone, hDsome⟩

/-- **Corollary 3.2 (`cor:disconnected`):** If `G` is connected, triangle-free, cubic with
`4 * ι₁(G) = |V(G)|`, and `H = G - v` is disconnected, then `ι₁(H) = ι₁(G) - 1`. -/
theorem disconnected_H_critical
    (hHY : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      H.Connected → (∀ v : Fin n, 2 ≤ H.degree v) → (∃ v : Fin n, 3 ≤ H.degree v) →
      (∀ C₁ C₂ : (lowSubgraph H).ConnectedComponent,
        4 ≤ (lowCompVerts H C₁).card → 4 ≤ (lowCompVerts H C₂).card → C₁ = C₂) →
      2 * totalDominationNumber H ≤ n + hyChargedCount H)
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected)
    (htf : G.CliqueFree 3)
    (hcubic : G.IsRegularOfDegree 3)
    (htight : 4 * k12IsolationNumber G = Fintype.card V)
    (v : V)
    (hdisconn : ¬ (G.induce {x : V | x ≠ v}).Connected) :
    k12IsolationNumber (G.induce {x : V | x ≠ v}) = k12IsolationNumber G - 1 := by
  classical
  let H := G.induce {x : V | x ≠ v}
  let k := k12IsolationNumber G
  have hk_pos : 1 ≤ k := k12IsolationNumber_pos_of_cubic hconn hcubic
  have hlow := k12IsolationNumber_le_delete_add_one G v
  suffices hup : k12IsolationNumber H ≤ k - 1 by dsimp only [H, k] at hup; omega
  have hcardH : Fintype.card {x : V // x ≠ v} = 4 * k - 1 := by
    have h1 := Fintype.card_subtype_compl (fun x : V => x = v)
    simp only [Fintype.card_unique] at h1
    change Fintype.card {x : V // x ≠ v} = Fintype.card V - 1 at h1
    dsimp only [k] at *
    omega
  have hH_nonempty : Nonempty {x : V // x ≠ v} := Fintype.card_pos_iff.mp (by omega)
  have hH_tf : H.CliqueFree 3 := by
    intro s ⟨hscl, hscard⟩
    have hclG : G.IsNClique 3 (s.map ⟨Subtype.val, Subtype.val_injective⟩) := by
      refine ⟨?_, by rw [Finset.card_map]; exact hscard⟩
      intro a ha b hb hab
      simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Function.Embedding.coeFn_mk] at ha hb
      obtain ⟨a', ha', rfl⟩ := ha; obtain ⟨b', hb', rfl⟩ := hb
      exact hscl ha' hb' (fun h => hab (congrArg Subtype.val h))
    exact htf _ hclG
  have hH_deg : ∀ u : {x : V // x ≠ v}, H.degree u = if G.Adj v u.1 then 2 else 3 := by
    intro u
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hbij : (H.neighborFinset u).card = ((G.neighborFinset u.1).erase v).card := by
      refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
      · intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        exact Finset.mem_erase.mpr ⟨w.2, (SimpleGraph.mem_neighborFinset _ _ _).mpr hw⟩
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro w hw
        obtain ⟨hwv, hwu⟩ := Finset.mem_erase.mp hw
        exact ⟨⟨w, hwv⟩, (SimpleGraph.mem_neighborFinset H u ⟨w, hwv⟩).mpr
          ((SimpleGraph.mem_neighborFinset G u.1 w).mp hwu), rfl⟩
    rw [hbij]
    by_cases hadj : G.Adj v u.1
    · rw [if_pos hadj]
      have hmem : v ∈ G.neighborFinset u.1 := (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj.symm
      have := Finset.card_erase_add_one hmem
      rw [SimpleGraph.card_neighborFinset_eq_degree, hcubic u.1] at this
      omega
    · rw [if_neg hadj]
      have hnot : v ∉ G.neighborFinset u.1 := fun h =>
        hadj ((SimpleGraph.mem_neighborFinset _ _ _).mp h).symm
      rw [Finset.erase_eq_of_notMem hnot, SimpleGraph.card_neighborFinset_eq_degree, hcubic u.1]
  let ports : Finset {x : V // x ≠ v} := Finset.univ.filter fun u => G.Adj v u.1
  have hports_card : ports.card = 3 := by
    have hbij : ports.card = (G.neighborFinset v).card := by
      refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
      · intro u hu; exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hu).2
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro w hw
        have hvw : G.Adj v w := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
        exact ⟨⟨w, (G.ne_of_adj hvw).symm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw⟩, rfl⟩
    rw [hbij, SimpleGraph.card_neighborFinset_eq_degree, hcubic v]
  have hports_indep : ∀ p₁ ∈ ports, ∀ p₂ ∈ ports, ¬ H.Adj p₁ p₂ := fun p₁ hp₁ p₂ hp₂ hadj =>
    not_adj_of_cliqueFree_three htf (Finset.mem_filter.mp hp₁).2.symm
      (Finset.mem_filter.mp hp₂).2 hadj
  -- Every component of `H` contains at least one port.
  have hwalk_to_port : ∀ {a b : V} (w : G.Walk a b), b = v → ∀ (ha : a ≠ v),
      ∃ p : {x : V // x ≠ v}, H.Reachable ⟨a, ha⟩ p ∧ p ∈ ports := by
    intro a b w
    induction w with
    | nil => intro hbv ha; exact (ha hbv).elim
    | @cons a b c hab w' ih =>
      intro hcv ha
      by_cases hbv : b = v
      · subst hbv
        exact ⟨⟨a, ha⟩, SimpleGraph.Reachable.refl _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.symm⟩⟩
      · obtain ⟨p, hreach, hp⟩ := ih hcv hbv
        exact ⟨p, (SimpleGraph.Adj.reachable (G := H) (show H.Adj ⟨a, ha⟩ ⟨b, hbv⟩ from hab)).trans hreach, hp⟩
  have hcomp_has_port : ∀ c ∈ componentFinset H, 1 ≤ (compVerts H c ∩ ports).card := by
    intro c _
    obtain ⟨u₀⟩ := c.connected_toSimpleGraph.nonempty
    obtain ⟨w⟩ := hconn u₀.1.1 v
    obtain ⟨p, hreach, hp⟩ := hwalk_to_port w rfl u₀.1.2
    refine Finset.card_pos.mpr ⟨p, Finset.mem_inter.mpr ⟨?_, hp⟩⟩
    rw [mem_compVerts]
    have hu₀ : H.connectedComponentMk u₀.1 = c :=
      (SimpleGraph.ConnectedComponent.mem_supp_iff c u₀.1).mp u₀.2
    rw [← hu₀]
    exact (SimpleGraph.ConnectedComponent.eq.mpr hreach).symm
  -- Sum of ports across components equals `ports.card = 3`.
  have hsum_ports : ∑ c ∈ componentFinset H, (compVerts H c ∩ ports).card = 3 := by
    have hdisj : Set.PairwiseDisjoint (↑(componentFinset H) : Set H.ConnectedComponent)
        (fun c => compVerts H c ∩ ports) := by
      intro c₁ _ c₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro u hu₁ hu₂
      have h1 := (mem_compVerts H c₁ u).mp (Finset.mem_inter.mp hu₁).1
      have h2 := (mem_compVerts H c₂ u).mp (Finset.mem_inter.mp hu₂).1
      exact hne (h1.symm.trans h2)
    have hunion : (componentFinset H).biUnion (fun c => compVerts H c ∩ ports) = ports := by
      ext u
      simp only [Finset.mem_biUnion, Finset.mem_inter]
      constructor
      · rintro ⟨_, _, _, hp⟩; exact hp
      · intro hp
        exact ⟨H.connectedComponentMk u, mem_componentFinset H _,
          (mem_compVerts H _ u).mpr rfl, hp⟩
    rw [← Finset.card_biUnion hdisj, hunion, hports_card]
  -- Since `H` is nonempty and disconnected, it has at least 2 components.
  have hcomp_ge2 : 2 ≤ (componentFinset H).card := by
    by_contra hlt
    push Not at hlt
    apply hdisconn
    refine { preconnected := fun x y => ?_, nonempty := hH_nonempty }
    have hle1 : (componentFinset H).card ≤ 1 := by omega
    have heq := Finset.card_le_one.mp hle1
      _ (mem_componentFinset H (H.connectedComponentMk x))
      _ (mem_componentFinset H (H.connectedComponentMk y))
    exact SimpleGraph.ConnectedComponent.eq.mp heq
  -- Helper: a component with 1 port is a connected triangle-free one-pole.
  have hone_pole_comp : ∀ c : H.ConnectedComponent, (compVerts H c ∩ ports).card = 1 →
      Fintype.card c.supp % 2 = 1 ∧
      k12IsolationNumber (H.induce c.supp) ≤ Fintype.card c.supp / 4 := by
    intro c hc1
    obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hc1
    have hp_mem : p ∈ compVerts H c ∩ ports := hp_eq ▸ Finset.mem_singleton_self p
    have hp_supp : p ∈ c.supp := (mem_compVerts_iff_mem_supp H c p).mp (Finset.mem_inter.mp hp_mem).1
    have hp_port : p ∈ ports := (Finset.mem_inter.mp hp_mem).2
    let r : c.supp := ⟨p, hp_supp⟩
    have htf_c : (H.induce c.supp).CliqueFree 3 := by
      intro s ⟨hscl, hscard⟩
      have hclH : H.IsNClique 3 (s.map ⟨Subtype.val, Subtype.val_injective⟩) := by
        refine ⟨?_, by rw [Finset.card_map]; exact hscard⟩
        intro a ha b hb hab
        simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Function.Embedding.coeFn_mk] at ha hb
        obtain ⟨a', ha', rfl⟩ := ha; obtain ⟨b', hb', rfl⟩ := hb
        exact hscl ha' hb' (fun h => hab (congrArg Subtype.val h))
      exact hH_tf _ hclH
    have hr_deg : (H.induce c.supp).degree r = 2 := by
      rw [induce_component_degree H c r, hH_deg p, if_pos (Finset.mem_filter.mp hp_port).2]
    have hcub_c : ∀ x : c.supp, x ≠ r → (H.induce c.supp).degree x = 3 := by
      intro x hxr
      rw [induce_component_degree H c x, hH_deg x.1]
      have hnotp : ¬ G.Adj v x.1.1 := by
        intro hadj
        have hx_in : x.1 ∈ compVerts H c ∩ ports :=
          Finset.mem_inter.mpr ⟨(mem_compVerts_iff_mem_supp H c x.1).mpr x.2,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩⟩
        rw [hp_eq, Finset.mem_singleton] at hx_in
        exact hxr (Subtype.ext hx_in)
      rw [if_neg hnotp]
    exact ⟨one_pole_card_odd (H.induce c.supp) r hr_deg hcub_c,
      one_pole_bound hHY (H.induce c.supp) c.connected_toSimpleGraph htf_c r hr_deg hcub_c⟩
  -- Split into Case 1 (every component has 1 port) vs Case 2 (some component has ≥ 2 ports).
  by_cases hall1 : ∀ c ∈ componentFinset H, (compVerts H c ∩ ports).card = 1
  · calc k12IsolationNumber H
        ≤ ∑ c ∈ componentFinset H, k12IsolationNumber (H.induce c.supp) :=
          k12IsolationNumber_le_sum_components H
      _ ≤ ∑ c ∈ componentFinset H, Fintype.card c.supp / 4 :=
          Finset.sum_le_sum fun c hc => (hone_pole_comp c (hall1 c hc)).2
      _ ≤ (∑ c ∈ componentFinset H, Fintype.card c.supp) / 4 :=
          sum_div_four_le _ _
      _ = Fintype.card {x : V // x ≠ v} / 4 := by
          congr 1
          change ∑ c ∈ componentFinset H, Fintype.card c.supp = Fintype.card ↑{x : V | x ≠ v}
          rw [← sum_card_compVerts H]
          exact Finset.sum_congr rfl fun c _ => (card_compVerts_eq_card_supp H c).symm
      _ ≤ k - 1 := by omega
  · push Not at hall1
    obtain ⟨cB, hcB_mem, hcB_ne1⟩ := hall1
    have hcB_ge2 : 2 ≤ (compVerts H cB ∩ ports).card := by
      have := hcomp_has_port cB hcB_mem; omega
    -- There exists another component `cA ≠ cB`.
    have herase_pos : 1 ≤ ((componentFinset H).erase cB).card := by
      have := Finset.card_erase_of_mem hcB_mem
      omega
    obtain ⟨cA, hcA_er⟩ := Finset.card_pos.mp herase_pos
    obtain ⟨hcAB, hcA_mem⟩ := Finset.mem_erase.mp hcA_er
    have hsplit_ports := Finset.add_sum_erase (componentFinset H)
      (fun c => (compVerts H c ∩ ports).card) hcB_mem
    have hsum_er_ge : ((componentFinset H).erase cB).card ≤
        ∑ c ∈ (componentFinset H).erase cB, (compVerts H c ∩ ports).card := by
      calc ((componentFinset H).erase cB).card
          = ∑ _c ∈ (componentFinset H).erase cB, 1 := by simp
        _ ≤ ∑ c ∈ (componentFinset H).erase cB, (compVerts H c ∩ ports).card :=
          Finset.sum_le_sum fun c hc => hcomp_has_port c (Finset.mem_of_mem_erase hc)
    have herase_card1 : ((componentFinset H).erase cB).card = 1 := by omega
    have herase_eq : (componentFinset H).erase cB = {cA} := by
      symm
      exact Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hcA_er)
        (by rw [Finset.card_singleton]; omega)
    have hcomp_eq : componentFinset H = {cB, cA} := by
      rw [← Finset.insert_erase hcB_mem, herase_eq]
    have hcB_card2 : (compVerts H cB ∩ ports).card = 2 := by
      rw [herase_eq, Finset.sum_singleton] at hsplit_ports
      have := hcomp_has_port cA hcA_mem; omega
    have hcA_card1 : (compVerts H cA ∩ ports).card = 1 := by
      rw [herase_eq, Finset.sum_singleton] at hsplit_ports; omega
    -- `cA` is a connected one-pole.
    obtain ⟨hA_odd, hA_iso⟩ := hone_pole_comp cA hcA_card1
    -- `cB` has two nonadjacent ports `p₁, p₂`; adjoin apex `none` to form one-pole `D`.
    obtain ⟨q₁, q₂, hq12, hB_ports_eq⟩ := Finset.card_eq_two.mp hcB_card2
    have hq₁_mem : q₁ ∈ compVerts H cB ∩ ports := by rw [hB_ports_eq]; simp
    have hq₂_mem : q₂ ∈ compVerts H cB ∩ ports := by rw [hB_ports_eq]; simp
    let p₁ : cB.supp := ⟨q₁, (mem_compVerts_iff_mem_supp H cB q₁).mp (Finset.mem_inter.mp hq₁_mem).1⟩
    let p₂ : cB.supp := ⟨q₂, (mem_compVerts_iff_mem_supp H cB q₂).mp (Finset.mem_inter.mp hq₂_mem).1⟩
    have hp12 : p₁ ≠ p₂ := fun h => hq12 (congrArg Subtype.val h)
    have hnotadj : ¬ (H.induce cB.supp).Adj p₁ p₂ :=
      hports_indep q₁ (Finset.mem_inter.mp hq₁_mem).2 q₂ (Finset.mem_inter.mp hq₂_mem).2
    have hB_tf : (H.induce cB.supp).CliqueFree 3 := by
      intro s ⟨hscl, hscard⟩
      have hclH : H.IsNClique 3 (s.map ⟨Subtype.val, Subtype.val_injective⟩) := by
        refine ⟨?_, by rw [Finset.card_map]; exact hscard⟩
        intro a ha b hb hab
        simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Function.Embedding.coeFn_mk] at ha hb
        obtain ⟨a', ha', rfl⟩ := ha; obtain ⟨b', hb', rfl⟩ := hb
        exact hscl ha' hb' (fun h => hab (congrArg Subtype.val h))
      exact hH_tf _ hclH
    have hp₁_deg : (H.induce cB.supp).degree p₁ = 2 := by
      rw [induce_component_degree H cB p₁, hH_deg q₁,
        if_pos (Finset.mem_filter.mp (Finset.mem_inter.mp hq₁_mem).2).2]
    have hp₂_deg : (H.induce cB.supp).degree p₂ = 2 := by
      rw [induce_component_degree H cB p₂, hH_deg q₂,
        if_pos (Finset.mem_filter.mp (Finset.mem_inter.mp hq₂_mem).2).2]
    have hB_rest : ∀ x : cB.supp, x ≠ p₁ → x ≠ p₂ → (H.induce cB.supp).degree x = 3 := by
      intro x hx1 hx2
      rw [induce_component_degree H cB x, hH_deg x.1]
      have hnotp : ¬ G.Adj v x.1.1 := by
        intro hadj
        have hx_in : x.1 ∈ compVerts H cB ∩ ports :=
          Finset.mem_inter.mpr ⟨(mem_compVerts_iff_mem_supp H cB x.1).mpr x.2,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩⟩
        rw [hB_ports_eq, Finset.mem_insert, Finset.mem_singleton] at hx_in
        rcases hx_in with h | h
        · exact hx1 (Subtype.ext h)
        · exact hx2 (Subtype.ext h)
      rw [if_neg hnotp]
    let D := adjoinApexGraph (H.induce cB.supp) p₁ p₂
    obtain ⟨hDconn, hDtf, hDnone, hDsome⟩ :=
      adjoinApexGraph_one_pole (B := H.induce cB.supp) cB.connected_toSimpleGraph
        hB_tf hp12 hnotadj hp₁_deg hp₂_deg hB_rest
    have hD_odd : Fintype.card (Option cB.supp) % 2 = 1 :=
      one_pole_card_odd D none hDnone hDsome
    have hD_iso : k12IsolationNumber D ≤ Fintype.card (Option cB.supp) / 4 :=
      one_pole_bound hHY D hDconn hDtf none hDnone hDsome
    have hcard_sum : Fintype.card cA.supp + Fintype.card (Option cB.supp) = 4 * k := by
      have htot := sum_card_compVerts H
      rw [hcomp_eq, Finset.sum_pair hcAB.symm, card_compVerts_eq_card_supp,
        card_compVerts_eq_card_supp] at htot
      change Fintype.card cB.supp + Fintype.card cA.supp = Fintype.card {x : V // x ≠ v} at htot
      rw [Fintype.card_option]
      omega
    have hdiv_sum : Fintype.card cA.supp / 4 + Fintype.card (Option cB.supp) / 4 = k - 1 := by omega
    obtain ⟨S_A, hSA_card, hSA_iso⟩ := exists_k12IsolatingSet_card_eq (H.induce cA.supp)
    obtain ⟨S_D, hSD_card, hSD_iso⟩ := exists_k12IsolatingSet_card_eq D
    -- `none` cannot lie in `S_D`, else we get a `K_{1,2}`-isolating set of `G` of size `≤ k - 1`.
    have hnone_not_mem : none ∉ S_D := by
      intro hnone_mem
      let S_A_V : Finset V := S_A.image fun x => x.1.1
      let S_D_V : Finset V := (Finset.univ.filter fun x : cB.supp => some x ∈ S_D).image fun x => x.1.1
      let S_G : Finset V := insert v (S_A_V ∪ S_D_V)
      have hSDV_card : S_D_V.card ≤ S_D.card - 1 := by
        have h1 : S_D_V.card ≤ (Finset.univ.filter fun x : cB.supp => some x ∈ S_D).card :=
          Finset.card_image_le
        have h2 : (Finset.univ.filter fun x : cB.supp => some x ∈ S_D).card ≤ (S_D.erase none).card := by
          refine Finset.card_le_card_of_injOn Option.some ?_ ?_
          · intro x hx
            rw [Finset.mem_coe, Finset.mem_erase]
            exact ⟨Option.some_ne_none x, (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2⟩
          · intro _ _ _ _ h; exact Option.some.inj h
        have h3 := Finset.card_erase_add_one hnone_mem
        omega
      have hSG_card : S_G.card ≤ k - 1 := by
        have h1 : S_G.card ≤ (S_A_V ∪ S_D_V).card + 1 := Finset.card_insert_le _ _
        have h2 : (S_A_V ∪ S_D_V).card ≤ S_A_V.card + S_D_V.card := Finset.card_union_le _ _
        have h3 : S_A_V.card ≤ S_A.card := Finset.card_image_le
        have hSD_pos : 1 ≤ S_D.card := Finset.card_pos.mpr ⟨none, hnone_mem⟩
        omega
      have hSG_iso : IsK12IsolatingSet G S_G := by
        intro u hu x y hx hy hux huy
        have hnotv : ∀ z : V, (z ∉ S_G ∧ ∀ s ∈ S_G, ¬ G.Adj s z) → z ≠ v ∧ ¬ G.Adj v z := fun z ⟨hz1, hz2⟩ =>
          ⟨fun h => hz1 (h ▸ Finset.mem_insert_self v _), hz2 v (Finset.mem_insert_self v _)⟩
        obtain ⟨huv_ne, huv_na⟩ := hnotv u hu
        obtain ⟨hxv_ne, hxv_na⟩ := hnotv x hx
        obtain ⟨hyv_ne, hyv_na⟩ := hnotv y hy
        let uH : {z : V // z ≠ v} := ⟨u, huv_ne⟩
        let xH : {z : V // z ≠ v} := ⟨x, hxv_ne⟩
        let yH : {z : V // z ≠ v} := ⟨y, hyv_ne⟩
        have hcu_mem : H.connectedComponentMk uH ∈ ({cB, cA} : Finset H.ConnectedComponent) :=
          hcomp_eq ▸ mem_componentFinset H _
        simp only [Finset.mem_insert, Finset.mem_singleton] at hcu_mem
        rcases hcu_mem with hcuB | hcuA
        · -- All three lie in `cB` and avoid `p₁, p₂`, hence are residual for `S_D` in `D`.
          have huB : uH ∈ cB.supp := (SimpleGraph.ConnectedComponent.mem_supp_iff cB uH).mpr hcuB
          have hxB : xH ∈ cB.supp := (SimpleGraph.ConnectedComponent.mem_supp_iff cB xH).mpr
            ((SimpleGraph.ConnectedComponent.eq.mpr (show H.Adj uH xH from hux).reachable).symm.trans hcuB)
          have hyB : yH ∈ cB.supp := (SimpleGraph.ConnectedComponent.mem_supp_iff cB yH).mpr
            ((SimpleGraph.ConnectedComponent.eq.mpr (show H.Adj uH yH from huy).reachable).symm.trans hcuB)
          have hresD : ∀ (z : {w : V // w ≠ v}) (hzB : z ∈ cB.supp),
              (z.1 ∉ S_G ∧ ∀ s ∈ S_G, ¬ G.Adj s z.1) → ¬ G.Adj v z.1 →
              some (⟨z, hzB⟩ : cB.supp) ∉ S_D ∧
              ∀ s ∈ S_D, ¬ D.Adj s (some ⟨z, hzB⟩) := by
            intro z hzB ⟨hz1, hz2⟩ hzna
            refine ⟨?_, ?_⟩
            · intro hmem
              apply hz1
              refine Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_)
              exact Finset.mem_image.mpr ⟨⟨z, hzB⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩, rfl⟩
            · intro s hs hadj
              cases s with
              | none =>
                rcases hadj with h | h
                · have hz_eq : z = q₁ := congrArg Subtype.val h
                  exact hzna (hz_eq ▸ (Finset.mem_filter.mp (Finset.mem_inter.mp hq₁_mem).2).2)
                · have hz_eq : z = q₂ := congrArg Subtype.val h
                  exact hzna (hz_eq ▸ (Finset.mem_filter.mp (Finset.mem_inter.mp hq₂_mem).2).2)
              | some sB =>
                apply hz2 sB.1.1
                · refine Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_)
                  exact Finset.mem_image.mpr ⟨sB, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, rfl⟩
                · exact hadj
          have hxyD := hSD_iso (some ⟨uH, huB⟩) (hresD uH huB hu huv_na)
            (some ⟨xH, hxB⟩) (some ⟨yH, hyB⟩) (hresD xH hxB hx hxv_na) (hresD yH hyB hy hyv_na) hux huy
          exact congrArg (fun o : Option cB.supp => match o with | none => v | some w => w.1.1) hxyD
        · -- All three lie in `cA`, hence are residual for `S_A` in `H.induce cA.supp`.
          have huA : uH ∈ cA.supp := (SimpleGraph.ConnectedComponent.mem_supp_iff cA uH).mpr hcuA
          have hxA : xH ∈ cA.supp := (SimpleGraph.ConnectedComponent.mem_supp_iff cA xH).mpr
            ((SimpleGraph.ConnectedComponent.eq.mpr (show H.Adj uH xH from hux).reachable).symm.trans hcuA)
          have hyA : yH ∈ cA.supp := (SimpleGraph.ConnectedComponent.mem_supp_iff cA yH).mpr
            ((SimpleGraph.ConnectedComponent.eq.mpr (show H.Adj uH yH from huy).reachable).symm.trans hcuA)
          have hresA : ∀ (z : {w : V // w ≠ v}) (hzA : z ∈ cA.supp),
              (z.1 ∉ S_G ∧ ∀ s ∈ S_G, ¬ G.Adj s z.1) →
              (⟨z, hzA⟩ : cA.supp) ∉ S_A ∧
              ∀ s ∈ S_A, ¬ (H.induce cA.supp).Adj s ⟨z, hzA⟩ := by
            intro z hzA ⟨hz1, hz2⟩
            refine ⟨?_, ?_⟩
            · intro hmem
              apply hz1
              exact Finset.mem_insert_of_mem (Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨⟨z, hzA⟩, hmem, rfl⟩))
            · intro s hs hadj
              apply hz2 s.1.1
              · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
                  (Finset.mem_image.mpr ⟨s, hs, rfl⟩))
              · exact hadj
          have hxyA := hSA_iso ⟨uH, huA⟩ (hresA uH huA hu)
            ⟨xH, hxA⟩ ⟨yH, hyA⟩ (hresA xH hxA hx) (hresA yH hyA hy) hux huy
          exact congrArg (fun w : cA.supp => w.1.1) hxyA
      have hle := k12IsolationNumber_le hSG_iso
      omega
    -- Since `none ∉ S_D`, `S_D` restricts directly to an isolating set `S_B` of `H.induce cB.supp`.
    let S_B : Finset cB.supp := Finset.univ.filter fun x : cB.supp => some x ∈ S_D
    have hSB_card : S_B.card ≤ S_D.card := by
      refine Finset.card_le_card_of_injOn Option.some ?_ ?_
      · intro x hx; exact Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
      · intro _ _ _ _ h; exact Option.some.inj h
    have hSB_iso : IsK12IsolatingSet (H.induce cB.supp) S_B := by
      intro u hu x y hx hy hux huy
      have hresD : ∀ z : cB.supp, (z ∉ S_B ∧ ∀ s ∈ S_B, ¬ (H.induce cB.supp).Adj s z) →
          some z ∉ S_D ∧ ∀ s ∈ S_D, ¬ D.Adj s (some z) := by
        intro z ⟨hz1, hz2⟩
        refine ⟨fun hmem => hz1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩), ?_⟩
        intro s hs hadj
        cases s with
        | none => exact hnone_not_mem hs
        | some sB => exact hz2 sB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩) hadj
      exact Option.some.inj (hSD_iso (some u) (hresD u hu) (some x) (some y)
        (hresD x hx) (hresD y hy) hux huy)
    have hB_iso : k12IsolationNumber (H.induce cB.supp) ≤ Fintype.card (Option cB.supp) / 4 := by
      have := k12IsolationNumber_le hSB_iso; omega
    have hsum := k12IsolationNumber_le_sum_components H
    rw [hcomp_eq, Finset.sum_pair hcAB.symm] at hsum
    omega

/-! ## 4. Lemma 3.3 (`lem:two-port`): Two-port graphs of order `4m` -/

/-- Any graph with two vertices of degree 2 and all other vertices of degree 3 has even order. -/
private lemma two_port_card_even {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj]
    {p q : V} (hpq : p ≠ q) (hp : B.degree p = 2) (hq : B.degree q = 2)
    (hcubic : ∀ x : V, x ≠ p → x ≠ q → B.degree x = 3) :
    Fintype.card V % 2 = 0 := by
  have hhand := B.sum_degrees_eq_twice_card_edges
  have hcard_ge2 : 2 ≤ Fintype.card V := by
    calc 2 = ({p, q} : Finset V).card := (Finset.card_pair hpq).symm
      _ ≤ (Finset.univ : Finset V).card := Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card V := Finset.card_univ
  have hsplit1 := Finset.add_sum_erase (Finset.univ : Finset V) (fun x => B.degree x)
    (Finset.mem_univ p)
  have hq_er : q ∈ (Finset.univ : Finset V).erase p :=
    Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩
  have hsplit2 := Finset.add_sum_erase ((Finset.univ : Finset V).erase p)
    (fun x => B.degree x) hq_er
  have hsum_rest : ∑ x ∈ ((Finset.univ : Finset V).erase p).erase q, B.degree x =
      3 * (Fintype.card V - 2) := by
    have hcongr : ∑ x ∈ ((Finset.univ : Finset V).erase p).erase q, B.degree x =
        ∑ _x ∈ ((Finset.univ : Finset V).erase p).erase q, 3 := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have h1 := Finset.mem_erase.mp hx
      have h2 := Finset.mem_erase.mp h1.2
      exact hcubic x h2.1 h1.1
    rw [hcongr, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hq_er,
      Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ]
    omega
  omega

/-- Every interior vertex of a simple path has two distinct neighbors along the path. -/
private lemma path_interior_two_neighbors {V : Type*} {G : SimpleGraph V}
    {a b : V} (p : G.Walk a b) (hp : p.IsPath)
    {z : V} (hz : z ∈ p.support) (hza : z ≠ a) (hzb : z ≠ b) :
    ∃ x₁ x₂ : V, x₁ ≠ x₂ ∧ G.Adj z x₁ ∧ G.Adj z x₂ ∧
      x₁ ∈ p.support ∧ x₂ ∈ p.support := by
  induction p with
  | nil =>
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    exact (hza hz).elim
  | @cons u v w huv q ih =>
    have hq : q.IsPath := hp.of_cons
    have hu_not : u ∉ q.support := by
      have hnd := hp.support_nodup
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hzq
    · exact (hza rfl).elim
    · by_cases hzv : z = v
      · subst hzv
        cases q with
        | nil => exact (hzb rfl).elim
        | @cons _ w' _ hvw' q' =>
          refine ⟨u, w', ?_, huv.symm, hvw', ?_, ?_⟩
          · intro huw'
            apply hu_not
            rw [huw', SimpleGraph.Walk.support_cons]
            exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support q')
          · rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_self
          · rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons]
            exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (SimpleGraph.Walk.start_mem_support q'))
      · obtain ⟨x₁, x₂, hne, h1, h2, hm1, hm2⟩ := ih hq hzq hzv hzb
        refine ⟨x₁, x₂, hne, h1, h2, ?_, ?_⟩
        · rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hm1
        · rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hm2

/-- Lift a walk whose vertices satisfy `P` to reachability in the induced subgraph. -/
private lemma lift_walk_induce {V : Type*} {G : SimpleGraph V} {P : V → Prop}
    {a b : V} (p : G.Walk a b) (hp : ∀ z ∈ p.support, P z) :
    (G.induce {x : V | P x}).Reachable
      ⟨a, hp a (SimpleGraph.Walk.start_mem_support p)⟩
      ⟨b, hp b (SimpleGraph.Walk.end_mem_support p)⟩ := by
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons u v w huv q ih =>
    have hq : ∀ z ∈ q.support, P z := fun z hz => hp z (List.mem_cons_of_mem u hz)
    have hstep : (G.induce {x : V | P x}).Adj
        ⟨u, hp u (SimpleGraph.Walk.start_mem_support (SimpleGraph.Walk.cons huv q))⟩
        ⟨v, hq v (SimpleGraph.Walk.start_mem_support q)⟩ := huv
    exact (SimpleGraph.Adj.reachable (G := G.induce {x : V | P x}) hstep).trans (ih hq)

/-- Case C of Lemma 3.3: connected triangle-free two-port graph `B` with adjacent ports `p ~ q`
and a maximum cut `c` for which `p` is a crossing leaf. -/
private lemma two_port_adj_leaf_bound
    (hHY : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      H.Connected → (∀ v : Fin n, 2 ≤ H.degree v) → (∃ v : Fin n, 3 ≤ H.degree v) →
      (∀ C₁ C₂ : (lowSubgraph H).ConnectedComponent,
        4 ≤ (lowCompVerts H C₁).card → 4 ≤ (lowCompVerts H C₂).card → C₁ = C₂) →
      2 * totalDominationNumber H ≤ n + hyChargedCount H)
    {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj]
    (hconn : B.Connected) (htf : B.CliqueFree 3)
    {p q : V} (hpq : p ≠ q) (hadj_pq : B.Adj p q)
    (hp : B.degree p = 2) (hq : B.degree q = 2)
    (hcubic : ∀ x : V, x ≠ p → x ≠ q → B.degree x = 3)
    {c : V → Bool} (hmax : IsMaxCut B c) (hp_leaf : p ∈ crossingLeaves B c) :
    k12IsolationNumber B ≤ (Fintype.card V + 2) / 4 := by
  let F := crossingGraph B c
  let N := noncrossingGraph B c
  have hFconn : F.Connected := (maxCut_connected_iff hmax).mp hconn
  have heven : Fintype.card V % 2 = 0 := two_port_card_even B hpq hp hq hcubic
  have hsub : ∀ x : V, B.degree x ≤ 3 := fun x => by
    by_cases hxp : x = p
    · subst hxp; omega
    · by_cases hxq : x = q
      · subst hxq; omega
      · have := hcubic x hxp hxq; omega
  have hdeg : ∀ x : V, B.degree x = 2 ∨ B.degree x = 3 := fun x => by
    by_cases hxp : x = p
    · subst hxp; exact Or.inl hp
    · by_cases hxq : x = q
      · subst hxq; exact Or.inl hq
      · exact Or.inr (hcubic x hxp hxq)
  -- Identify the other neighbor `b` of `p` and the other neighbor `w` of `q`.
  have hq_mem_p : q ∈ B.neighborFinset p := (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj_pq
  have hp_er_card : ((B.neighborFinset p).erase q).card = 1 := by
    have := Finset.card_erase_add_one hq_mem_p
    rw [SimpleGraph.card_neighborFinset_eq_degree, hp] at this
    omega
  obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hp_er_card
  have hNb_p : B.neighborFinset p = {q, b} := by
    rw [← Finset.insert_erase hq_mem_p, hb_eq]
  have hpb : B.Adj p b :=
    (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hNb_p]; simp)
  have hbp : b ≠ p := (B.ne_of_adj hpb).symm
  have hbq : b ≠ q := by
    intro h
    have hmem : b ∈ (B.neighborFinset p).erase q := by rw [hb_eq]; simp
    exact (Finset.mem_erase.mp hmem).1 h
  have hp_mem_q : p ∈ B.neighborFinset q := (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj_pq.symm
  have hq_er_card : ((B.neighborFinset q).erase p).card = 1 := by
    have := Finset.card_erase_add_one hp_mem_q
    rw [SimpleGraph.card_neighborFinset_eq_degree, hq] at this
    omega
  obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hq_er_card
  have hNb_q : B.neighborFinset q = {p, w} := by
    rw [← Finset.insert_erase hp_mem_q, hw_eq]
  have hqw : B.Adj q w :=
    (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hNb_q]; simp)
  have hwq : w ≠ q := (B.ne_of_adj hqw).symm
  have hwp : w ≠ p := by
    intro h
    have hmem : w ∈ (B.neighborFinset q).erase p := by rw [hw_eq]; simp
    exact (Finset.mem_erase.mp hmem).1 h
  have hbw : b ≠ w := fun h => not_adj_of_cliqueFree_three htf hadj_pq hqw (h ▸ hpb)
  have hnot_pw : ¬ B.Adj p w := by
    intro h
    have hmem : w ∈ B.neighborFinset p := (SimpleGraph.mem_neighborFinset _ _ _).mpr h
    rw [hNb_p, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · exact hwq rfl
    · exact hbw rfl
  have hnot_qb : ¬ B.Adj q b := by
    intro h
    have hmem : b ∈ B.neighborFinset q := (SimpleGraph.mem_neighborFinset _ _ _).mpr h
    rw [hNb_q, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · exact hbp rfl
    · exact hbw rfl
  have hb3 : B.degree b = 3 := hcubic b hbp hbq
  have hw3 : B.degree w = 3 := hcubic w hwp hwq
  have hFp1 : F.degree p = 1 := (leaf_is_port hdeg hmax hp_leaf).2.1
  have hNp1 : N.degree p = 1 := (leaf_is_port hdeg hmax hp_leaf).2.2
  have hF_ge2_cub : ∀ x : V, B.degree x = 3 → 2 ≤ F.degree x ∧ F.degree x ≤ 3 := fun x hx3 => by
    have hbas := maxCut_basic_degree hmax x
    have hsum := degree_crossing_add_noncrossing B c x
    dsimp only [F]
    omega
  have hcard_ge4 : 4 ≤ Fintype.card V := by
    have h1 : ({p, q, b, w} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hpq, hbp.symm, hwp.symm]),
        Finset.card_insert_of_notMem (by simp [hbq.symm, hwq.symm]),
        Finset.card_pair hbw]
    calc 4 = ({p, q, b, w} : Finset V).card := h1.symm
      _ ≤ (Finset.univ : Finset V).card := Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card V := Finset.card_univ
  -- Unified structural facts for both `F.Adj p q` and `¬ F.Adj p q`.
  let S_pq : Finset V := {p, q}
  have hstruct :
      c b = c w ∧
      ((F.neighborFinset b).filter (fun z => z ∉ S_pq)).card = 2 ∧
      ((F.neighborFinset w).filter (fun z => z ∉ S_pq)).card = 2 ∧
      (F.degree q = 1 ∨ F.neighborFinset q = {p, w}) ∧
      (F.degree b = 2 ∨ (F.degree q = 1 ∧ F.Adj q w ∧ F.degree w = 3)) := by
    by_cases hFpq : F.Adj p q
    · -- Subcase C1: `p q` is a crossing edge.
      have hFp_nb : F.neighborFinset p = {q} := by
        symm
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · rw [Finset.singleton_subset_iff, SimpleGraph.mem_neighborFinset]; exact hFpq
        · rw [SimpleGraph.card_neighborFinset_eq_degree, hFp1, Finset.card_singleton]
      have hnotFpb : ¬ F.Adj p b := by
        intro h
        have hm : b ∈ F.neighborFinset p := (SimpleGraph.mem_neighborFinset _ _ _).mpr h
        rw [hFp_nb, Finset.mem_singleton] at hm
        exact hbq hm
      have hNpb : N.Adj p b := ⟨hpb, by
        by_contra hne
        exact hnotFpb ⟨hpb, hne⟩⟩
      have hFq_deg : F.degree q = 2 := by
        have hsum := degree_crossing_add_noncrossing B c q
        have hbas := maxCut_basic_degree hmax q
        dsimp only [F] at *
        have hq_ge1 : 1 ≤ (crossingGraph B c).degree q := by omega
        have hq_le2 : (crossingGraph B c).degree q ≤ 2 := by omega
        by_contra hne2
        have hFq1 : F.degree q = 1 := by dsimp only [F]; omega
        have hFq_nb : F.neighborFinset q = {p} := by
          symm
          refine Finset.eq_of_subset_of_card_le ?_ ?_
          · rw [Finset.singleton_subset_iff, SimpleGraph.mem_neighborFinset]; exact hFpq.symm
          · rw [SimpleGraph.card_neighborFinset_eq_degree, hFq1, Finset.card_singleton]
        -- Any `F`-walk starting in `{p, q}` stays in `{p, q}`, contradicting `F.Connected`.
        have hstay : ∀ {u v : V} (walk : F.Walk u v), u ∈ ({p, q} : Finset V) →
            v ∈ ({p, q} : Finset V) := by
          intro u v walk
          induction walk with
          | nil => exact id
          | @cons x y _ hxy _ ih =>
            intro hx
            apply ih
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
            rcases hx with hxp | hxq
            · have hm : y ∈ F.neighborFinset p := (SimpleGraph.mem_neighborFinset _ _ _).mpr (hxp ▸ hxy)
              rw [hFp_nb, Finset.mem_singleton] at hm; exact Or.inr hm
            · have hm : y ∈ F.neighborFinset q := (SimpleGraph.mem_neighborFinset _ _ _).mpr (hxq ▸ hxy)
              rw [hFq_nb, Finset.mem_singleton] at hm; exact Or.inl hm
        obtain ⟨walk⟩ := hFconn p b
        have hb_in := hstay walk (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb_in
        rcases hb_in with h | h
        · exact hbp h
        · exact hbq h
      have hFq_nb : F.neighborFinset q = {p, w} := by
        have hsub_q : F.neighborFinset q ⊆ {p, w} := by
          rw [← hNb_q]
          intro z hz
          rw [SimpleGraph.mem_neighborFinset] at hz ⊢
          exact hz.1
        refine Finset.eq_of_subset_of_card_le hsub_q ?_
        rw [SimpleGraph.card_neighborFinset_eq_degree, hFq_deg, Finset.card_pair hwp.symm]
      have hFqw : F.Adj q w :=
        (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hFq_nb]; simp)
      have hcbw : c b = c w := by
        have h1 : c p = c b := hNpb.2
        have h2 : c p ≠ c q := hFpq.2
        have h3 : c q ≠ c w := hFqw.2
        rw [← h1]
        exact bool_eq_of_ne_ne h2.symm h3
      -- `F.degree b = 2` since `N.Adj p b`.
      have hFb2 : F.degree b = 2 := by
        have hNb_pos : 1 ≤ N.degree b := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨p, (SimpleGraph.mem_neighborFinset _ _ _).mpr hNpb.symm⟩
        have hsum := degree_crossing_add_noncrossing B c b
        have hge := (hF_ge2_cub b hb3).1
        dsimp only [F, N] at *
        omega
      -- `F.degree w = 3`, else switching `{p, q, w}` increases the cut.
      have hFw3 : F.degree w = 3 := by
        have hbounds := hF_ge2_cub w hw3
        by_contra hne3
        have hFw2 : F.degree w = 2 := by omega
        let U : Finset V := {p, q, w}
        have hp_not_qw : p ∉ ({q, w} : Finset V) := by simp [hpq, hwp.symm]
        have hsum_sl : ∑ z ∈ U, switchSlack B c z = 3 := by
          rw [Finset.sum_insert hp_not_qw, Finset.sum_pair hwq.symm]
          have hsp := degree_crossing_add_noncrossing B c p
          have hsq := degree_crossing_add_noncrossing B c q
          have hsw := degree_crossing_add_noncrossing B c w
          dsimp only [F, N] at hFp1 hNp1 hFq_deg hFw2
          unfold switchSlack
          omega
        have hF_edges : edgeCountIn F U = 2 := by
          have h2e := two_mul_edgeCountIn F U
          rw [Finset.sum_insert hp_not_qw, Finset.sum_pair hwq.symm] at h2e
          have hcp : (F.neighborFinset p ∩ U).card = 1 := by
            have heq : F.neighborFinset p ∩ U = {q} := by
              ext z
              simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, U,
                Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨hz, rfl | rfl | rfl⟩
                · exact (F.loopless.irrefl _ hz).elim
                · rfl
                · exact (hnot_pw hz.1).elim
              · rintro rfl; exact ⟨hFpq, Or.inr (Or.inl rfl)⟩
            rw [heq, Finset.card_singleton]
          have hcq : (F.neighborFinset q ∩ U).card = 2 := by
            have heq : F.neighborFinset q ∩ U = {p, w} := by
              ext z
              simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, U,
                Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨hz, rfl | rfl | rfl⟩
                · exact Or.inl rfl
                · exact (F.loopless.irrefl _ hz).elim
                · exact Or.inr rfl
              · rintro (rfl | rfl)
                · exact ⟨hFpq.symm, Or.inl rfl⟩
                · exact ⟨hFqw, Or.inr (Or.inr rfl)⟩
            rw [heq, Finset.card_pair hwp.symm]
          have hcw : (F.neighborFinset w ∩ U).card = 1 := by
            have heq : F.neighborFinset w ∩ U = {q} := by
              ext z
              simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, U,
                Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨hz, rfl | rfl | rfl⟩
                · exact (hnot_pw hz.1.symm).elim
                · rfl
                · exact (F.loopless.irrefl _ hz).elim
              · rintro rfl; exact ⟨hFqw.symm, Or.inr (Or.inl rfl)⟩
            rw [heq, Finset.card_singleton]
          omega
        have hN_edges : edgeCountIn N U = 0 := by
          refine edgeCountIn_eq_zero_of_indep N U fun u hu v hv hadj => ?_
          simp only [U, Finset.mem_insert, Finset.mem_singleton] at hu hv
          rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
          · exact N.loopless.irrefl _ hadj
          · exact hFpq.2 hadj.2
          · exact hnot_pw hadj.1
          · exact hFpq.symm.2 hadj.2
          · exact N.loopless.irrefl _ hadj
          · exact hFqw.2 hadj.2
          · exact hnot_pw hadj.1.symm
          · exact hFqw.symm.2 hadj.2
          · exact N.loopless.irrefl _ hadj
        have hloss := isMaxCut_switchLoss_nonneg hmax U
        dsimp only [F, N] at hF_edges hN_edges
        omega
      have hJb : ((F.neighborFinset b).filter (fun z => z ∉ S_pq)).card = 2 := by
        have heq : (F.neighborFinset b).filter (fun z => z ∉ S_pq) = F.neighborFinset b := by
          refine Finset.filter_true_of_mem fun z hz => ?_
          rw [SimpleGraph.mem_neighborFinset] at hz
          simp only [S_pq, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => hnotFpb (h ▸ hz.symm), fun h => hnot_qb (h ▸ hz.1.symm)⟩
        rw [heq, SimpleGraph.card_neighborFinset_eq_degree, hFb2]
      have hJw : ((F.neighborFinset w).filter (fun z => z ∉ S_pq)).card = 2 := by
        have heq : (F.neighborFinset w).filter (fun z => z ∉ S_pq) =
            (F.neighborFinset w).erase q := by
          ext z
          simp only [Finset.mem_filter, Finset.mem_erase, SimpleGraph.mem_neighborFinset,
            S_pq, Finset.mem_insert, Finset.mem_singleton, not_or]
          constructor
          · rintro ⟨hz, _, hzq⟩; exact ⟨hzq, hz⟩
          · rintro ⟨hzq, hz⟩; exact ⟨hz, fun h => hnot_pw (h ▸ hz.1.symm), hzq⟩
        rw [heq]
        have hq_in : q ∈ F.neighborFinset w := (SimpleGraph.mem_neighborFinset _ _ _).mpr hFqw.symm
        have := Finset.card_erase_add_one hq_in
        rw [SimpleGraph.card_neighborFinset_eq_degree, hFw3] at this
        omega
      exact ⟨hcbw, hJb, hJw, Or.inr hFq_nb, Or.inl hFb2⟩
    · -- Subcase C2: `p q` is a noncrossing edge.
      have hNpq : N.Adj p q := ⟨hadj_pq, by
        by_contra hne
        exact hFpq ⟨hadj_pq, hne⟩⟩
      have hFq1 : F.degree q = 1 := by
        have hNq_pos : 1 ≤ N.degree q := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨p, (SimpleGraph.mem_neighborFinset _ _ _).mpr hNpq.symm⟩
        have hsum := degree_crossing_add_noncrossing B c q
        have hbas := maxCut_basic_degree hmax q
        dsimp only [F, N] at *
        omega
      have hFpb : F.Adj p b := by
        have hpos : 0 < (F.neighborFinset p).card := by
          rw [SimpleGraph.card_neighborFinset_eq_degree, hFp1]; omega
        obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
        rw [SimpleGraph.mem_neighborFinset] at hz
        have hzB : z ∈ B.neighborFinset p := (SimpleGraph.mem_neighborFinset _ _ _).mpr hz.1
        rw [hNb_p, Finset.mem_insert, Finset.mem_singleton] at hzB
        rcases hzB with rfl | rfl
        · exact (hFpq hz).elim
        · exact hz
      have hFqw : F.Adj q w := by
        have hpos : 0 < (F.neighborFinset q).card := by
          rw [SimpleGraph.card_neighborFinset_eq_degree, hFq1]; omega
        obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
        rw [SimpleGraph.mem_neighborFinset] at hz
        have hzB : z ∈ B.neighborFinset q := (SimpleGraph.mem_neighborFinset _ _ _).mpr hz.1
        rw [hNb_q, Finset.mem_insert, Finset.mem_singleton] at hzB
        rcases hzB with rfl | rfl
        · exact (hFpq hz.symm).elim
        · exact hz
      have hcbw : c b = c w := by
        have h1 : c p = c q := hNpq.2
        have h2 : c p ≠ c b := hFpb.2
        have h3 : c q ≠ c w := hFqw.2
        exact bool_eq_of_ne_ne h2 (h1 ▸ h3)
      have hFb3 : F.degree b = 3 := by
        have hbounds := hF_ge2_cub b hb3
        by_contra hne3
        have hFb2 : F.degree b = 2 := by omega
        have hsum_sl : ∑ z ∈ ({p, b} : Finset V), switchSlack B c z = 1 := by
          rw [Finset.sum_pair hbp.symm]
          have hsb := degree_crossing_add_noncrossing B c b
          dsimp only [F, N] at hFp1 hNp1 hFb2
          unfold switchSlack
          omega
        have hFe : edgeCountIn F {p, b} = 1 := by
          rw [edgeCountIn_pair F hbp.symm, if_pos hFpb]
        have hNe : edgeCountIn N {p, b} = 0 := by
          rw [edgeCountIn_pair N hbp.symm, if_neg (fun h => hFpb.2 h.2)]
        have hloss := isMaxCut_switchLoss_nonneg hmax {p, b}
        dsimp only [F, N] at hFe hNe
        omega
      have hFw3 : F.degree w = 3 := by
        have hbounds := hF_ge2_cub w hw3
        by_contra hne3
        have hFw2 : F.degree w = 2 := by omega
        have hsum_sl : ∑ z ∈ ({q, w} : Finset V), switchSlack B c z = 1 := by
          rw [Finset.sum_pair hwq.symm]
          have hsq := degree_crossing_add_noncrossing B c q
          have hsw := degree_crossing_add_noncrossing B c w
          dsimp only [F, N] at hFq1 hFw2
          unfold switchSlack
          omega
        have hFe : edgeCountIn F {q, w} = 1 := by
          rw [edgeCountIn_pair F hwq.symm, if_pos hFqw]
        have hNe : edgeCountIn N {q, w} = 0 := by
          rw [edgeCountIn_pair N hwq.symm, if_neg (fun h => hFqw.2 h.2)]
        have hloss := isMaxCut_switchLoss_nonneg hmax {q, w}
        dsimp only [F, N] at hFe hNe
        omega
      have hJb : ((F.neighborFinset b).filter (fun z => z ∉ S_pq)).card = 2 := by
        have heq : (F.neighborFinset b).filter (fun z => z ∉ S_pq) =
            (F.neighborFinset b).erase p := by
          ext z
          simp only [Finset.mem_filter, Finset.mem_erase, SimpleGraph.mem_neighborFinset,
            S_pq, Finset.mem_insert, Finset.mem_singleton, not_or]
          constructor
          · rintro ⟨hz, hzp, _⟩; exact ⟨hzp, hz⟩
          · rintro ⟨hzp, hz⟩; exact ⟨hz, hzp, fun h => hnot_qb (h ▸ hz.1.symm)⟩
        rw [heq]
        have hp_in : p ∈ F.neighborFinset b := (SimpleGraph.mem_neighborFinset _ _ _).mpr hFpb.symm
        have := Finset.card_erase_add_one hp_in
        rw [SimpleGraph.card_neighborFinset_eq_degree, hFb3] at this
        omega
      have hJw : ((F.neighborFinset w).filter (fun z => z ∉ S_pq)).card = 2 := by
        have heq : (F.neighborFinset w).filter (fun z => z ∉ S_pq) =
            (F.neighborFinset w).erase q := by
          ext z
          simp only [Finset.mem_filter, Finset.mem_erase, SimpleGraph.mem_neighborFinset,
            S_pq, Finset.mem_insert, Finset.mem_singleton, not_or]
          constructor
          · rintro ⟨hz, _, hzq⟩; exact ⟨hzq, hz⟩
          · rintro ⟨hzq, hz⟩; exact ⟨hz, fun h => hnot_pw (h ▸ hz.1.symm), hzq⟩
        rw [heq]
        have hq_in : q ∈ F.neighborFinset w := (SimpleGraph.mem_neighborFinset _ _ _).mpr hFqw.symm
        have := Finset.card_erase_add_one hq_in
        rw [SimpleGraph.card_neighborFinset_eq_degree, hFw3] at this
        omega
      exact ⟨hcbw, hJb, hJw, Or.inl hFq1, Or.inr ⟨hFq1, hFqw, hFw3⟩⟩
  obtain ⟨hcbw, hJb_card, hJw_card, hFq_case, hlow_extra⟩ := hstruct
  -- Work on `J = F - {p, q}`.
  let J := F.induce {v : V | v ∉ S_pq}
  have hb_not : b ∉ S_pq := by simp [S_pq, hbp, hbq]
  have hw_not : w ∉ S_pq := by simp [S_pq, hwp, hwq]
  have hcardJ : Fintype.card {v : V // v ∉ S_pq} = Fintype.card V - 2 := by
    have h1 := Fintype.card_subtype_compl (fun v : V => v ∈ S_pq)
    rw [Fintype.card_coe, Finset.card_pair hpq] at h1
    exact h1
  have hJconn : J.Connected := by
    refine { preconnected := fun u v => ?_, nonempty := ⟨⟨b, hb_not⟩⟩ }
    obtain ⟨walk0⟩ := hFconn u.1 v.1
    let pth := walk0.toPath
    have hp_not_sup : p ∉ pth.1.support := by
      intro hp_sup
      have hpu : p ≠ u.1 := fun h => u.2 (by simp [S_pq, h])
      have hpv : p ≠ v.1 := fun h => v.2 (by simp [S_pq, h])
      obtain ⟨x₁, x₂, hne, h1, h2, _, _⟩ :=
        path_interior_two_neighbors pth.1 pth.2 hp_sup hpu hpv
      have hge2 : 2 ≤ F.degree p := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        calc 2 = ({x₁, x₂} : Finset V).card := (Finset.card_pair hne).symm
          _ ≤ (F.neighborFinset p).card := Finset.card_le_card (by
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rw [SimpleGraph.mem_neighborFinset]
              rcases hz with rfl | rfl <;> assumption)
      omega
    have hsup : ∀ z ∈ pth.1.support, z ∉ S_pq := by
      intro z hz hzS
      simp only [S_pq, Finset.mem_insert, Finset.mem_singleton] at hzS
      rcases hzS with hzp | hzq
      · exact hp_not_sup (hzp ▸ hz)
      · rw [hzq] at hz
        have hqu : q ≠ u.1 := fun h => u.2 (by simp [S_pq, h.symm])
        have hqv : q ≠ v.1 := fun h => v.2 (by simp [S_pq, h.symm])
        obtain ⟨x₁, x₂, hne, h1, h2, hm1, hm2⟩ :=
          path_interior_two_neighbors pth.1 pth.2 hz hqu hqv
        rcases hFq_case with hFq1 | hFq_nb
        · have hge2 : 2 ≤ F.degree q := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            calc 2 = ({x₁, x₂} : Finset V).card := (Finset.card_pair hne).symm
              _ ≤ (F.neighborFinset q).card := Finset.card_le_card (by
                  intro t ht
                  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                  rw [SimpleGraph.mem_neighborFinset]
                  rcases ht with rfl | rfl <;> assumption)
          omega
        · have hx1 : x₁ ∈ ({p, w} : Finset V) :=
            hFq_nb ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr h1
          have hx2 : x₂ ∈ ({p, w} : Finset V) :=
            hFq_nb ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr h2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
          rcases hx1 with rfl | rfl
          · exact hp_not_sup hm1
          · rcases hx2 with rfl | rfl
            · exact hp_not_sup hm2
            · exact hne rfl
    exact lift_walk_induce pth.1 hsup
  have hJ_deg_eq : ∀ u : {v : V // v ∉ S_pq},
      J.degree u = ((F.neighborFinset u.1).filter (fun z => z ∉ S_pq)).card := by
    intro u
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun z _ => z.1) ?_ ?_ ?_
    · intro z hz
      rw [SimpleGraph.mem_neighborFinset] at hz
      exact Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hz, z.2⟩
    · intro _ _ _ _ h; exact Subtype.ext h
    · intro z hz
      obtain ⟨hzF, hzS⟩ := Finset.mem_filter.mp hz
      exact ⟨⟨z, hzS⟩, (SimpleGraph.mem_neighborFinset J u ⟨z, hzS⟩).mpr
        ((SimpleGraph.mem_neighborFinset F u.1 z).mp hzF), rfl⟩
  have hJ_deg_other : ∀ u : {v : V // v ∉ S_pq}, u.1 ≠ b → u.1 ≠ w →
      J.degree u = F.degree u.1 := by
    intro u hub huw
    rw [hJ_deg_eq]
    have heq : (F.neighborFinset u.1).filter (fun z => z ∉ S_pq) = F.neighborFinset u.1 := by
      refine Finset.filter_true_of_mem fun z hz => ?_
      rw [SimpleGraph.mem_neighborFinset] at hz
      simp only [S_pq, Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor
      · intro hzp
        have hu_nb : u.1 ∈ B.neighborFinset p :=
          (SimpleGraph.mem_neighborFinset _ _ _).mpr (hzp ▸ hz.1.symm)
        rw [hNb_p, Finset.mem_insert, Finset.mem_singleton] at hu_nb
        rcases hu_nb with h | h
        · exact u.2 (by simp [S_pq, h])
        · exact hub h
      · intro hzq
        have hu_nb : u.1 ∈ B.neighborFinset q :=
          (SimpleGraph.mem_neighborFinset _ _ _).mpr (hzq ▸ hz.1.symm)
        rw [hNb_q, Finset.mem_insert, Finset.mem_singleton] at hu_nb
        rcases hu_nb with h | h
        · exact u.2 (by simp [S_pq, h])
        · exact huw h
    rw [heq, SimpleGraph.card_neighborFinset_eq_degree]
  have hJmin : ∀ u : {v : V // v ∉ S_pq}, 2 ≤ J.degree u := by
    intro u
    by_cases hub : u.1 = b
    · rw [hJ_deg_eq, hub, hJb_card]
    · by_cases huw : u.1 = w
      · rw [hJ_deg_eq, huw, hJw_card]
      · rw [hJ_deg_other u hub huw]
        have hup : u.1 ≠ p := fun h => u.2 (by simp [S_pq, h])
        have huq : u.1 ≠ q := fun h => u.2 (by simp [S_pq, h])
        exact (hF_ge2_cub u.1 (hcubic u.1 hup huq)).1
  -- Bound `2 * totalDominationNumber J ≤ Fintype.card V`.
  have hJ_tds : 2 * totalDominationNumber J ≤ Fintype.card V := by
    by_cases hJmax : ∃ u : {v : V // v ∉ S_pq}, 3 ≤ J.degree u
    · let P_J : Finset {v : V // v ∉ S_pq} := {⟨b, hb_not⟩, ⟨w, hw_not⟩}
      have hPJ_card : P_J.card = 2 := Finset.card_pair (fun h => hbw (congrArg Subtype.val h))
      have hhy_ch : hyChargedCount J ≤ 2 := by
        calc hyChargedCount J ≤ P_J.card := by
              refine hyChargedCount_le_card_hitting hJconn hJmin hJmax P_J ?_
              intro x y z hxz hxy hyz hdx hdy hdz
              by_contra hnone
              simp only [P_J, Finset.mem_insert, Finset.mem_singleton, not_or] at hnone
              have hxb : x.1 ≠ b := fun h => hnone.1.1 (Subtype.ext h)
              have hxw : x.1 ≠ w := fun h => hnone.1.2 (Subtype.ext h)
              have hyb : y.1 ≠ b := fun h => hnone.2.1.1 (Subtype.ext h)
              have hyw : y.1 ≠ w := fun h => hnone.2.1.2 (Subtype.ext h)
              have hzb : z.1 ≠ b := fun h => hnone.2.2.1 (Subtype.ext h)
              have hzw : z.1 ≠ w := fun h => hnone.2.2.2 (Subtype.ext h)
              rw [hJ_deg_other x hxb hxw] at hdx
              rw [hJ_deg_other y hyb hyw] at hdy
              rw [hJ_deg_other z hzb hzw] at hdz
              have hx3 := hcubic x.1 (fun h => x.2 (by simp [S_pq, h])) (fun h => x.2 (by simp [S_pq, h]))
              have hy3 := hcubic y.1 (fun h => y.2 (by simp [S_pq, h])) (fun h => y.2 (by simp [S_pq, h]))
              have hz3 := hcubic z.1 (fun h => z.2 (by simp [S_pq, h])) (fun h => z.2 (by simp [S_pq, h]))
              exact maxCut_no_all_cubic_low_triple htf hmax (fun h => hxz (Subtype.ext h))
                hxy hyz hdx hdy hdz hx3 hy3 hz3
          _ = 2 := hPJ_card
      have hJ_atMostOne : ∀ C₁ C₂ : (lowSubgraph J).ConnectedComponent,
          4 ≤ (lowCompVerts J C₁).card → 4 ≤ (lowCompVerts J C₂).card → C₁ = C₂ := by
        rcases hlow_extra with hFb2 | ⟨hFq1, hFqw, hFw3⟩
        · -- Subcase C1: `F.degree b = 2`, so every low triple in `J` must hit `{⟨w, hw_not⟩}`.
          refine atMostOne_lowComp_ge4_of_card_hitting_le_one hJconn hJmin hJmax
            {⟨w, hw_not⟩} (by simp) ?_
          intro x y z hxz hxy hyz hdx hdy hdz
          by_contra hnone
          simp only [Finset.mem_singleton, not_or] at hnone
          have hFdeg : ∀ u : {v : V // v ∉ S_pq}, u.1 ≠ w → J.degree u = 2 → F.degree u.1 = 2 := by
            intro u huw hdu
            by_cases hub : u.1 = b
            · rw [hub]; exact hFb2
            · rw [← hJ_deg_other u hub huw]; exact hdu
          have hFx := hFdeg x (fun h => hnone.1 (Subtype.ext h)) hdx
          have hFy := hFdeg y (fun h => hnone.2.1 (Subtype.ext h)) hdy
          have hFz := hFdeg z (fun h => hnone.2.2 (Subtype.ext h)) hdz
          have hx3 := hcubic x.1 (fun h => x.2 (by simp [S_pq, h])) (fun h => x.2 (by simp [S_pq, h]))
          have hy3 := hcubic y.1 (fun h => y.2 (by simp [S_pq, h])) (fun h => y.2 (by simp [S_pq, h]))
          have hz3 := hcubic z.1 (fun h => z.2 (by simp [S_pq, h])) (fun h => z.2 (by simp [S_pq, h]))
          exact maxCut_no_all_cubic_low_triple htf hmax (fun h => hxz (Subtype.ext h))
            hxy hyz hFx hFy hFz hx3 hy3 hz3
        · -- Subcase C2: `F.degree q = 1`, `F.Adj q w`, `F.degree w = 3`; switching `{q, w, u, v}`
          -- forbids any 2-step low path starting at `w` outside `{b, w}`, so every low component
          -- of size `≥ 4` must contain `⟨b, hb_not⟩`.
          have hno_w_step2 : ∀ u v : {z : V // z ∉ S_pq},
              w ≠ v.1 → J.Adj ⟨w, hw_not⟩ u → J.Adj u v →
              u.1 ≠ b → u.1 ≠ w → v.1 ≠ b → v.1 ≠ w →
              J.degree u = 2 → J.degree v = 2 → False := by
            intro u v hwv hwu huv hub huw hvb hvw hdu hdv
            have hFu2 : F.degree u.1 = 2 := by rw [← hJ_deg_other u hub huw]; exact hdu
            have hFv2 : F.degree v.1 = 2 := by rw [← hJ_deg_other v hvb hvw]; exact hdv
            have hu3 := hcubic u.1 (fun h => u.2 (by simp [S_pq, h])) (fun h => u.2 (by simp [S_pq, h]))
            have hv3 := hcubic v.1 (fun h => v.2 (by simp [S_pq, h])) (fun h => v.2 (by simp [S_pq, h]))
            have hqu : q ≠ u.1 := fun h => u.2 (by simp [S_pq, h.symm])
            have hqv : q ≠ v.1 := fun h => v.2 (by simp [S_pq, h.symm])
            have huv_ne : u.1 ≠ v.1 := F.ne_of_adj huv
            have hnot_qu : ¬ B.Adj q u.1 := by
              intro h
              have hm : u.1 ∈ B.neighborFinset q := (SimpleGraph.mem_neighborFinset _ _ _).mpr h
              rw [hNb_q, Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with h1 | h1
              · exact u.2 (by simp [S_pq, h1])
              · exact huw h1
            have hnot_qv : ¬ B.Adj q v.1 := by
              intro h
              have hm : v.1 ∈ B.neighborFinset q := (SimpleGraph.mem_neighborFinset _ _ _).mpr h
              rw [hNb_q, Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with h1 | h1
              · exact v.2 (by simp [S_pq, h1])
              · exact hvw h1
            have hnot_wv : ¬ B.Adj w v.1 := not_adj_of_cliqueFree_three htf hwu.1 huv.1
            let U : Finset V := {q, w, u.1, v.1}
            have hq_not : q ∉ ({w, u.1, v.1} : Finset V) := by simp [hwq.symm, hqu, hqv]
            have hw_notU : w ∉ ({u.1, v.1} : Finset V) := by simp [huw.symm, hwv]
            have hsum_sl : ∑ z ∈ U, switchSlack B c z = 5 := by
              rw [Finset.sum_insert hq_not, Finset.sum_insert hw_notU, Finset.sum_pair huv_ne]
              have hsq := degree_crossing_add_noncrossing B c q
              have hsw := degree_crossing_add_noncrossing B c w
              have hsu := degree_crossing_add_noncrossing B c u.1
              have hsv := degree_crossing_add_noncrossing B c v.1
              dsimp only [F] at hFq1 hFw3 hFu2 hFv2
              unfold switchSlack
              omega
            have hF_edges : edgeCountIn F U = 3 := by
              have h2e := two_mul_edgeCountIn F U
              rw [Finset.sum_insert hq_not, Finset.sum_insert hw_notU, Finset.sum_pair huv_ne] at h2e
              have hcq : (F.neighborFinset q ∩ U).card = 1 := by
                have heq : F.neighborFinset q ∩ U = {w} := by
                  ext z
                  simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, U,
                    Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · rintro ⟨hz, rfl | rfl | rfl | rfl⟩
                    · exact (F.loopless.irrefl _ hz).elim
                    · rfl
                    · exact (hnot_qu hz.1).elim
                    · exact (hnot_qv hz.1).elim
                  · rintro rfl; exact ⟨hFqw, Or.inr (Or.inl rfl)⟩
                rw [heq, Finset.card_singleton]
              have hcw : (F.neighborFinset w ∩ U).card = 2 := by
                have heq : F.neighborFinset w ∩ U = {q, u.1} := by
                  ext z
                  simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, U,
                    Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · rintro ⟨hz, rfl | rfl | rfl | rfl⟩
                    · exact Or.inl rfl
                    · exact (F.loopless.irrefl _ hz).elim
                    · exact Or.inr rfl
                    · exact (hnot_wv hz.1).elim
                  · rintro (rfl | rfl)
                    · exact ⟨hFqw.symm, Or.inl rfl⟩
                    · exact ⟨hwu, Or.inr (Or.inr (Or.inl rfl))⟩
                rw [heq, Finset.card_pair hqu]
              have hcu : (F.neighborFinset u.1 ∩ U).card = 2 := by
                have heq : F.neighborFinset u.1 ∩ U = {w, v.1} := by
                  ext z
                  simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, U,
                    Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · rintro ⟨hz, rfl | rfl | rfl | rfl⟩
                    · exact (hnot_qu hz.1.symm).elim
                    · exact Or.inl rfl
                    · exact (F.loopless.irrefl _ hz).elim
                    · exact Or.inr rfl
                  · rintro (rfl | rfl)
                    · exact ⟨hwu.symm, Or.inr (Or.inl rfl)⟩
                    · exact ⟨huv, Or.inr (Or.inr (Or.inr rfl))⟩
                rw [heq, Finset.card_pair hwv]
              have hcv : (F.neighborFinset v.1 ∩ U).card = 1 := by
                have heq : F.neighborFinset v.1 ∩ U = {u.1} := by
                  ext z
                  simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, U,
                    Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · rintro ⟨hz, rfl | rfl | rfl | rfl⟩
                    · exact (hnot_qv hz.1.symm).elim
                    · exact (hnot_wv hz.1.symm).elim
                    · rfl
                    · exact (F.loopless.irrefl _ hz).elim
                  · rintro rfl; exact ⟨huv.symm, Or.inr (Or.inr (Or.inl rfl))⟩
                rw [heq, Finset.card_singleton]
              omega
            have hN_edges : edgeCountIn N U = 0 := by
              refine edgeCountIn_eq_zero_of_indep N U fun x hx y hy hadj => ?_
              simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx hy
              rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
              · exact N.loopless.irrefl _ hadj
              · exact hFqw.2 hadj.2
              · exact hnot_qu hadj.1
              · exact hnot_qv hadj.1
              · exact hFqw.symm.2 hadj.2
              · exact N.loopless.irrefl _ hadj
              · exact hwu.2 hadj.2
              · exact hnot_wv hadj.1
              · exact hnot_qu hadj.1.symm
              · exact hwu.symm.2 hadj.2
              · exact N.loopless.irrefl _ hadj
              · exact huv.2 hadj.2
              · exact hnot_qv hadj.1.symm
              · exact hnot_wv hadj.1.symm
              · exact huv.symm.2 hadj.2
              · exact N.loopless.irrefl _ hadj
            have hloss := isMaxCut_switchLoss_nonneg hmax U
            dsimp only [F, N] at hF_edges hN_edges
            omega
          have hb_in_ge4 : ∀ C : (lowSubgraph J).ConnectedComponent,
              4 ≤ (lowCompVerts J C).card → (⟨b, hb_not⟩ : {v : V // v ∉ S_pq}) ∈ lowCompVerts J C := by
            intro C hge4
            by_contra hb_not_C
            obtain ⟨_, pth, _, _, hp_inj, hp_mem, hp_adj, _, _, _, _, _⟩ :=
              lowComp_is_path hJconn hJmin hJmax C
            let i0 : Fin (lowCompVerts J C).card := ⟨0, by omega⟩
            let i1 : Fin (lowCompVerts J C).card := ⟨1, by omega⟩
            let i2 : Fin (lowCompVerts J C).card := ⟨2, by omega⟩
            let i3 : Fin (lowCompVerts J C).card := ⟨3, by omega⟩
            have hm0 : pth i0 ∈ lowCompVerts J C := (hp_mem _).mpr ⟨i0, rfl⟩
            have hm1 : pth i1 ∈ lowCompVerts J C := (hp_mem _).mpr ⟨i1, rfl⟩
            have hm2 : pth i2 ∈ lowCompVerts J C := (hp_mem _).mpr ⟨i2, rfl⟩
            have hm3 : pth i3 ∈ lowCompVerts J C := (hp_mem _).mpr ⟨i3, rfl⟩
            have hd0 := lowCompVerts_degree_eq_two hm0
            have hd1 := lowCompVerts_degree_eq_two hm1
            have hd2 := lowCompVerts_degree_eq_two hm2
            have hd3 := lowCompVerts_degree_eq_two hm3
            have h01 : J.Adj (pth i0) (pth i1) := (hp_adj i0 i1).mpr (by left; rfl)
            have h12 : J.Adj (pth i1) (pth i2) := (hp_adj i1 i2).mpr (by left; rfl)
            have h23 : J.Adj (pth i2) (pth i3) := (hp_adj i2 i3).mpr (by left; rfl)
            have hne_val : ∀ (i j : Fin (lowCompVerts J C).card), i ≠ j → (pth i).1 ≠ (pth j).1 :=
              fun i j hij h => hij (hp_inj (Subtype.ext h))
            have hneb : ∀ i : Fin (lowCompVerts J C).card, (pth i).1 ≠ b := fun i h => by
              have hpeq : pth i = ⟨b, hb_not⟩ := Subtype.ext h
              exact hb_not_C (hpeq ▸ (hp_mem (pth i)).mpr ⟨i, rfl⟩)
            have htriple_w : ∀ (a d e : Fin (lowCompVerts J C).card),
                a ≠ e → J.Adj (pth a) (pth d) → J.Adj (pth d) (pth e) →
                (pth a).1 = w ∨ (pth d).1 = w ∨ (pth e).1 = w := by
              intro a d e hae had hde
              by_contra hnow
              push Not at hnow
              have hda := lowCompVerts_degree_eq_two ((hp_mem (pth a)).mpr ⟨a, rfl⟩)
              have hdd := lowCompVerts_degree_eq_two ((hp_mem (pth d)).mpr ⟨d, rfl⟩)
              have hde_deg := lowCompVerts_degree_eq_two ((hp_mem (pth e)).mpr ⟨e, rfl⟩)
              rw [hJ_deg_other (pth a) (hneb a) hnow.1] at hda
              rw [hJ_deg_other (pth d) (hneb d) hnow.2.1] at hdd
              rw [hJ_deg_other (pth e) (hneb e) hnow.2.2] at hde_deg
              have ha3 := hcubic (pth a).1 (fun h => (pth a).2 (by simp [S_pq, h]))
                (fun h => (pth a).2 (by simp [S_pq, h]))
              have hd3' := hcubic (pth d).1 (fun h => (pth d).2 (by simp [S_pq, h]))
                (fun h => (pth d).2 (by simp [S_pq, h]))
              have he3 := hcubic (pth e).1 (fun h => (pth e).2 (by simp [S_pq, h]))
                (fun h => (pth e).2 (by simp [S_pq, h]))
              exact maxCut_no_all_cubic_low_triple htf hmax (hne_val a e hae)
                had hde hda hdd hde_deg ha3 hd3' he3
            have ht1 := htriple_w i0 i1 i2 (by intro h; have := congrArg Fin.val h; dsimp [i0, i2] at this; omega) h01 h12
            have ht2 := htriple_w i1 i2 i3 (by intro h; have := congrArg Fin.val h; dsimp [i1, i3] at this; omega) h12 h23
            have h12w : (pth i1).1 = w ∨ (pth i2).1 = w := by
              rcases ht1 with h0w | h1w | h2w
              · rcases ht2 with h1w | h2w | h3w
                · exact Or.inl h1w
                · exact Or.inr h2w
                · exact (hne_val i0 i3 (by intro h; have := congrArg Fin.val h; dsimp [i0, i3] at this; omega)
                    (h0w.trans h3w.symm)).elim
              · exact Or.inl h1w
              · exact Or.inr h2w
            rcases h12w with h1w | h2w
            · have hp1_eq : pth i1 = ⟨w, hw_not⟩ := Subtype.ext h1w
              exact hno_w_step2 (pth i2) (pth i3)
                (h1w ▸ hne_val i1 i3 (by intro h; have := congrArg Fin.val h; dsimp [i1, i3] at this; omega))
                (hp1_eq ▸ h12) h23 (hneb i2)
                (h1w ▸ hne_val i2 i1 (by intro h; have := congrArg Fin.val h; dsimp [i2, i1] at this; omega))
                (hneb i3)
                (h1w ▸ hne_val i3 i1 (by intro h; have := congrArg Fin.val h; dsimp [i3, i1] at this; omega))
                hd2 hd3
            · have hp2_eq : pth i2 = ⟨w, hw_not⟩ := Subtype.ext h2w
              exact hno_w_step2 (pth i1) (pth i0)
                (h2w ▸ hne_val i2 i0 (by intro h; have := congrArg Fin.val h; dsimp [i2, i0] at this; omega))
                (hp2_eq ▸ h12.symm) h01.symm (hneb i1)
                (h2w ▸ hne_val i1 i2 (by intro h; have := congrArg Fin.val h; dsimp [i1, i2] at this; omega))
                (hneb i0)
                (h2w ▸ hne_val i0 i2 (by intro h; have := congrArg Fin.val h; dsimp [i0, i2] at this; omega))
                hd1 hd0
          intro C₁ C₂ h1 h2
          obtain ⟨_, hc1⟩ := (mem_lowCompVerts J C₁ ⟨b, hb_not⟩).mp (hb_in_ge4 C₁ h1)
          obtain ⟨_, hc2⟩ := (mem_lowCompVerts J C₂ ⟨b, hb_not⟩).mp (hb_in_ge4 C₂ h2)
          exact hc1.symm.trans hc2
      have hhy := hy_of_fin hHY J hJconn hJmin hJmax hJ_atMostOne
      change 2 * totalDominationNumber J ≤ Fintype.card {v : V // v ∉ S_pq} + hyChargedCount J at hhy
      omega
    · push Not at hJmax
      have hJreg : ∀ u : {v : V // v ∉ S_pq}, J.degree u = 2 := fun u => by
        have := hJmin u; have := hJmax u; omega
      have hcyc := totalDominationNumber_cycle_exact_upper hJconn hJreg
      change totalDominationNumber J ≤
        2 * (Fintype.card {v : V // v ∉ S_pq} / 4) +
        min (Fintype.card {v : V // v ∉ S_pq} % 4) 2 at hcyc
      omega
  -- Split a minimum TDS `D` of `J` by color relative to `c b`.
  obtain ⟨D, hDcard, hD_tds⟩ :=
    exists_totalDominationNumber_card_eq (hasNoIsolated_of_two_le_degree hJmin)
  let D_opp := D.filter (fun u => c u.1 ≠ c b)
  let D_same := D.filter (fun u => c u.1 = c b)
  let S_opp : Finset V := D_opp.image Subtype.val
  let S_same : Finset V := D_same.image Subtype.val
  let S_same_p : Finset V := insert p S_same
  -- Vertices outside `{p, q}` of color `c b` are dominated by `S_opp`; color `≠ c b` by `S_same`.
  have hcov_opp : ∀ z : V, z ∉ S_pq → c z = c b → ∃ s ∈ S_opp, B.Adj s z := by
    intro z hz hcz
    obtain ⟨u, huD, huz⟩ := hD_tds ⟨z, hz⟩
    have hcu : c u.1 ≠ c b := hcz ▸ huz.2
    exact ⟨u.1, Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨huD, hcu⟩, rfl⟩, huz.1⟩
  have hcov_same : ∀ z : V, z ∉ S_pq → c z ≠ c b → ∃ s ∈ S_same, B.Adj s z := by
    intro z hz hcz
    obtain ⟨u, huD, huz⟩ := hD_tds ⟨z, hz⟩
    have hcu : c u.1 = c b := bool_eq_of_ne_ne huz.2.symm hcz
    exact ⟨u.1, Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨huD, hcu⟩, rfl⟩, huz.1⟩
  -- `S_opp` is `K_{1,2}`-isolating in `B`.
  have hiso_opp : IsK12IsolatingSet B S_opp := by
    intro u hu x y hx hy hux huy
    have hb_not_res : ∀ z : V, (z ∉ S_opp ∧ ∀ s ∈ S_opp, ¬ B.Adj s z) → z ≠ b ∧ z ≠ w := by
      intro z ⟨_, hz2⟩
      constructor
      · intro h
        rw [h] at hz2
        obtain ⟨s, hs, hsb⟩ := hcov_opp b hb_not rfl
        exact hz2 s hs hsb
      · intro h
        rw [h] at hz2
        obtain ⟨s, hs, hsw⟩ := hcov_opp w hw_not hcbw.symm
        exact hz2 s hs hsw
    by_cases hup : u = p
    · subst hup
      have hx_in : x ∈ ({q, b} : Finset V) :=
        hNb_p ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr hux
      have hy_in : y ∈ ({q, b} : Finset V) :=
        hNb_p ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr huy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in hy_in
      have hxb : x ≠ b := (hb_not_res x hx).1
      have hyb : y ≠ b := (hb_not_res y hy).1
      rcases hx_in with rfl | rfl
      · rcases hy_in with rfl | rfl
        · rfl
        · exact (hyb rfl).elim
      · exact (hxb rfl).elim
    · by_cases huq : u = q
      · subst huq
        have hx_in : x ∈ ({p, w} : Finset V) :=
          hNb_q ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr hux
        have hy_in : y ∈ ({p, w} : Finset V) :=
          hNb_q ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr huy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in hy_in
        have hxw : x ≠ w := (hb_not_res x hx).2
        have hyw : y ≠ w := (hb_not_res y hy).2
        rcases hx_in with rfl | rfl
        · rcases hy_in with rfl | rfl
          · rfl
          · exact (hyw rfl).elim
        · exact (hxw rfl).elim
      · have hu_not : u ∉ S_pq := by simp [S_pq, hup, huq]
        have hubw := hb_not_res u hu
        have hnb_not_pq : ∀ z : V, B.Adj u z → z ∉ S_pq := by
          intro z huz hzS
          simp only [S_pq, Finset.mem_insert, Finset.mem_singleton] at hzS
          rcases hzS with rfl | rfl
          · have hu_in : u ∈ ({q, b} : Finset V) :=
              hNb_p ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr huz.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in
            rcases hu_in with rfl | rfl
            · exact huq rfl
            · exact hubw.1 rfl
          · have hu_in : u ∈ ({p, w} : Finset V) :=
              hNb_q ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr huz.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in
            rcases hu_in with rfl | rfl
            · exact hup rfl
            · exact hubw.2 rfl
        have hx_not : x ∉ S_pq := hnb_not_pq x hux
        have hy_not : y ∉ S_pq := hnb_not_pq y huy
        have hcu : c u ≠ c b := fun h => by
          obtain ⟨s, hs, hsu⟩ := hcov_opp u hu_not h; exact hu.2 s hs hsu
        have hcx : c x ≠ c b := fun h => by
          obtain ⟨s, hs, hsx⟩ := hcov_opp x hx_not h; exact hx.2 s hs hsx
        have hcy : c y ≠ c b := fun h => by
          obtain ⟨s, hs, hsy⟩ := hcov_opp y hy_not h; exact hy.2 s hs hsy
        have hNux : N.Adj u x := ⟨hux, bool_eq_of_ne_ne hcu.symm hcx.symm⟩
        have hNuy : N.Adj u y := ⟨huy, bool_eq_of_ne_ne hcu.symm hcy.symm⟩
        exact maxCut_noncrossing_matching hsub hmax hNux hNuy
  -- `insert p S_same` is `K_{1,2}`-isolating in `B`.
  have hiso_same : IsK12IsolatingSet B S_same_p := by
    intro u hu x y hx hy hux huy
    have hnot_pq : ∀ z : V, (z ∉ S_same_p ∧ ∀ s ∈ S_same_p, ¬ B.Adj s z) → z ∉ S_pq := by
      intro z ⟨hz1, hz2⟩ hzS
      simp only [S_pq, Finset.mem_insert, Finset.mem_singleton] at hzS
      rcases hzS with hzp | hzq
      · rw [hzp] at hz1; exact hz1 (Finset.mem_insert_self p S_same)
      · rw [hzq] at hz2; exact hz2 p (Finset.mem_insert_self p S_same) hadj_pq
    have hcol_cb : ∀ z : V, (z ∉ S_same_p ∧ ∀ s ∈ S_same_p, ¬ B.Adj s z) → c z = c b := by
      intro z hz
      by_contra hne
      obtain ⟨s, hs, hsz⟩ := hcov_same z (hnot_pq z hz) hne
      exact hz.2 s (Finset.mem_insert_of_mem hs) hsz
    have hNux : N.Adj u x := ⟨hux, (hcol_cb u hu).trans (hcol_cb x hx).symm⟩
    have hNuy : N.Adj u y := ⟨huy, (hcol_cb u hu).trans (hcol_cb y hy).symm⟩
    exact maxCut_noncrossing_matching hsub hmax hNux hNuy
  have h1 := k12IsolationNumber_le hiso_opp
  have h2 := k12IsolationNumber_le hiso_same
  have hc1 : S_opp.card ≤ D_opp.card := Finset.card_image_le
  have hc2 : S_same.card ≤ D_same.card := Finset.card_image_le
  have hc3 : S_same_p.card ≤ S_same.card + 1 := Finset.card_insert_le _ _
  have hpart : D_same.card + D_opp.card = D.card :=
    Finset.card_filter_add_card_filter_not (s := D) (p := fun u => c u.1 = c b)
  omega

/-- Connected two-port bound: any connected triangle-free graph `B` with two degree-2 ports
`p ≠ q` and all other vertices of degree 3 satisfies `ι₁(B) ≤ (|V(B)| + 2) / 4`. -/
private lemma two_port_connected_bound
    (hHY : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      H.Connected → (∀ v : Fin n, 2 ≤ H.degree v) → (∃ v : Fin n, 3 ≤ H.degree v) →
      (∀ C₁ C₂ : (lowSubgraph H).ConnectedComponent,
        4 ≤ (lowCompVerts H C₁).card → 4 ≤ (lowCompVerts H C₂).card → C₁ = C₂) →
      2 * totalDominationNumber H ≤ n + hyChargedCount H)
    {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj]
    (hconn : B.Connected) (htf : B.CliqueFree 3)
    {p q : V} (hpq : p ≠ q)
    (hp : B.degree p = 2) (hq : B.degree q = 2)
    (hcubic : ∀ x : V, x ≠ p → x ≠ q → B.degree x = 3) :
    k12IsolationNumber B ≤ (Fintype.card V + 2) / 4 := by
  have heven : Fintype.card V % 2 = 0 := two_port_card_even B hpq hp hq hcubic
  have hdeg : ∀ x : V, B.degree x = 2 ∨ B.degree x = 3 := fun x => by
    by_cases hxp : x = p
    · subst hxp; exact Or.inl hp
    · by_cases hxq : x = q
      · subst hxq; exact Or.inl hq
      · exact Or.inr (hcubic x hxp hxq)
  have hsub : ∀ x : V, B.degree x ≤ 3 := fun x => by rcases hdeg x with h | h <;> omega
  by_cases hex_leaf : ∃ c : V → Bool, IsMaxCut B c ∧ (crossingLeaves B c).Nonempty
  · -- Crossing leaves exist for some maximum cut `c`.
    obtain ⟨c, hmax, hLne⟩ := hex_leaf
    by_cases hadj : B.Adj p q
    · -- Case C: `p ~ q` and at least one of `p, q` is a crossing leaf.
      obtain ⟨l, hl⟩ := hLne
      have hl2 : B.degree l = 2 := (leaf_is_port hdeg hmax hl).1
      by_cases hlp : l = p
      · exact two_port_adj_leaf_bound hHY B hconn htf hpq hadj hp hq hcubic hmax (hlp ▸ hl)
      · have hlq : l = q := by
          by_contra hne
          have := hcubic l hlp hne; omega
        exact two_port_adj_leaf_bound hHY B hconn htf hpq.symm hadj.symm hq hp
          (fun x h1 h2 => hcubic x h2 h1) hmax (hlq ▸ hl)
    · -- Case B: `¬ B.Adj p q` and `crossingLeaves B c` is nonempty.
      have hports : ∀ x y : V, B.degree x = 2 → B.degree y = 2 → ¬ B.Adj x y := by
        intro x y hx hy hxy
        have hxin : x = p ∨ x = q := by
          by_contra h; push Not at h; have := hcubic x h.1 h.2; omega
        have hyin : y = p ∨ y = q := by
          by_contra h; push Not at h; have := hcubic y h.1 h.2; omega
        rcases hxin with rfl | rfl <;> rcases hyin with rfl | rfl
        · exact B.loopless.irrefl _ hxy
        · exact hadj hxy
        · exact hadj hxy.symm
        · exact B.loopless.irrefl _ hxy
      let L := crossingLeaves B c
      let F' := leafDeletedCrossingGraph B c
      have hLsub : L ⊆ {p, q} := by
        intro l hl
        have hl2 := (leaf_is_port hdeg hmax hl).1
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra h; push Not at h; have := hcubic l h.1 h.2; omega
      have hL_pos : 1 ≤ L.card := Finset.card_pos.mpr hLne
      have hL_le2 : L.card ≤ 2 := by
        calc L.card ≤ ({p, q} : Finset V).card := Finset.card_le_card hLsub
          _ = 2 := Finset.card_pair hpq
      have hF'conn : F'.Connected := leafDeleted_connected hdeg hports hmax hconn
      have hF'min : ∀ v : {x : V // x ∉ L}, 2 ≤ F'.degree v := leafDeleted_min_degree_two hdeg hports hmax
      have hcardF' : Fintype.card {x : V // x ∉ L} = Fintype.card V - L.card := by
        have h1 := Fintype.card_subtype_compl (fun x : V => x ∈ L)
        rw [Fintype.card_coe] at h1
        exact h1
      let P' : Finset {x : V // x ∉ L} := Finset.univ.filter fun v => v.1 = p ∨ v.1 = q
      have hP'card : P'.card = 2 - L.card := by
        have hbij : P'.card = (({p, q} : Finset V) \ L).card := by
          refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
          · intro v hv
            have hvpq := (Finset.mem_filter.mp hv).2
            exact Finset.mem_sdiff.mpr ⟨by simp [hvpq], v.2⟩
          · intro _ _ _ _ h; exact Subtype.ext h
          · intro x hx
            obtain ⟨hxpq, hxL⟩ := Finset.mem_sdiff.mp hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxpq
            exact ⟨⟨x, hxL⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxpq⟩, rfl⟩
        have hsdiff := Finset.card_sdiff_add_card_eq_card hLsub
        rw [Finset.card_pair hpq] at hsdiff
        omega
      have hF'hit : ∀ x y z : {v : V // v ∉ L}, x ≠ z → F'.Adj x y → F'.Adj y z →
          F'.degree x = 2 → F'.degree y = 2 → F'.degree z = 2 →
          x ∈ P' ∨ y ∈ P' ∨ z ∈ P' := by
        intro x y z hxz hxy hyz hdx hdy hdz
        have hpor := leafDeleted_three_path_has_port htf hdeg hports hmax hxz hxy hyz hdx hdy hdz
        have h2toP : ∀ u : {v : V // v ∉ L}, B.degree u.1 = 2 → u ∈ P' := by
          intro u hu2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩
          by_contra h; push Not at h; have := hcubic u.1 h.1 h.2; omega
        rcases hpor with hx2 | hy2 | hz2
        · exact Or.inl (h2toP x hx2)
        · exact Or.inr (Or.inl (h2toP y hy2))
        · exact Or.inr (Or.inr (h2toP z hz2))
      have hF'max : ∃ v : {x : V // x ∉ L}, 3 ≤ F'.degree v := by
        by_cases hL1 : L.card = 1
        · by_contra hlt
          push Not at hlt
          have hF'reg : ∀ v : {x : V // x ∉ L}, F'.degree v = 2 := fun v => by
            have := hF'min v; have := hlt v; omega
          have hF'even := even_card_of_bipartite_two_regular (F := F') (fun v => c v.1)
            (fun _ _ h => crossingGraph_bipartite B c h) hF'reg
          have hL_leV : L.card ≤ Fintype.card V := by
            calc L.card ≤ (Finset.univ : Finset V).card := Finset.card_le_card (Finset.subset_univ _)
              _ = Fintype.card V := Finset.card_univ
          change Fintype.card {x : V // x ∉ L} % 2 = 0 at hF'even
          omega
        · have hL2 : L.card = 2 := by omega
          have hP'empty : P' = ∅ := Finset.card_eq_zero.mp (by omega)
          refine exists_deg_ge_three_of_no_low_triple hF'conn.nonempty hF'min ?_
          intro v hv u w hvu hvw hu hw
          by_contra huw
          have hmem := hF'hit u v w huw hvu.symm hvw hu hv hw
          rw [hP'empty] at hmem
          simp at hmem
      have hhy_ch : hyChargedCount F' ≤ 2 - L.card := by
        calc hyChargedCount F' ≤ P'.card :=
              hyChargedCount_le_card_hitting hF'conn hF'min hF'max P' hF'hit
          _ = 2 - L.card := hP'card
      have hhy := hy_of_fin hHY F' hF'conn hF'min hF'max
        (atMostOne_lowComp_ge4_of_card_hitting_le_one hF'conn hF'min hF'max P' (by omega) hF'hit)
      change 2 * totalDominationNumber F' ≤
        Fintype.card {x : V // x ∉ L} + hyChargedCount F' at hhy
      obtain ⟨D', hD'card, hD'⟩ :=
        exists_totalDominationNumber_card_eq (hasNoIsolated_of_two_le_degree hF'min)
      have hiso := two_mul_k12IsolationNumber_le_of_leafDeleted_tds hdeg hports hmax hD'
      omega
  · -- Case A: every maximum cut of `B` is leaf-free (`δ(F) ≥ 2`).
    have hnoleaf : ∀ c' : V → Bool, IsMaxCut B c' → ∀ x : V, 2 ≤ (crossingGraph B c').degree x := by
      intro c' hmax' x
      have hbas := maxCut_basic_degree hmax' x
      have hsum := degree_crossing_add_noncrossing B c' x
      have hge1 : 1 ≤ (crossingGraph B c').degree x := by rcases hdeg x with h | h <;> omega
      by_contra hlt
      have h1 : (crossingGraph B c').degree x = 1 := by omega
      exact hex_leaf ⟨c', hmax', ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, h1⟩⟩⟩
    obtain ⟨c, hmax⟩ := exists_isMaxCut B
    let F := crossingGraph B c
    have hFconn : F.Connected := (maxCut_connected_iff hmax).mp hconn
    have hFmin : ∀ x : V, 2 ≤ F.degree x := hnoleaf c hmax
    by_cases hFmax : ∃ x : V, 3 ≤ F.degree x
    · have hFhit : ∀ x y z : V, x ≠ z → F.Adj x y → F.Adj y z →
          F.degree x = 2 → F.degree y = 2 → F.degree z = 2 →
          x ∈ ({p, q} : Finset V) ∨ y ∈ ({p, q} : Finset V) ∨ z ∈ ({p, q} : Finset V) := by
        intro x y z hxz hxy hyz hdx hdy hdz
        by_contra hnone
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnone
        exact maxCut_no_all_cubic_low_triple htf hmax hxz hxy hyz hdx hdy hdz
          (hcubic x hnone.1.1 hnone.1.2)
          (hcubic y hnone.2.1.1 hnone.2.1.2)
          (hcubic z hnone.2.2.1 hnone.2.2.2)
      have hhy_ch : hyChargedCount F ≤ 2 := by
        calc hyChargedCount F ≤ ({p, q} : Finset V).card :=
              hyChargedCount_le_card_hitting hFconn hFmin hFmax {p, q} hFhit
          _ = 2 := Finset.card_pair hpq
      have hF_atMostOne : ∀ C₁ C₂ : (lowSubgraph F).ConnectedComponent,
          4 ≤ (lowCompVerts F C₁).card → 4 ≤ (lowCompVerts F C₂).card → C₁ = C₂ := by
        by_cases hadj : B.Adj p q
        · -- `p` and `q` both have `F`-degree 2 and are `F`-adjacent, so they lie in the same low component.
          have hFp2 : F.degree p = 2 := by
            have := degree_crossing_add_noncrossing B c p
            have := hFmin p
            dsimp only [F] at *
            omega
          have hFq2 : F.degree q = 2 := by
            have := degree_crossing_add_noncrossing B c q
            have := hFmin q
            dsimp only [F] at *
            omega
          have hFpq : F.Adj p q := by
            have hsub_p : F.neighborFinset p ⊆ B.neighborFinset p := fun z hz => by
              rw [SimpleGraph.mem_neighborFinset] at hz ⊢; exact hz.1
            have heq_p : F.neighborFinset p = B.neighborFinset p :=
              Finset.eq_of_subset_of_card_le hsub_p
                (by rw [SimpleGraph.card_neighborFinset_eq_degree,
                  SimpleGraph.card_neighborFinset_eq_degree, hFp2, hp])
            exact (SimpleGraph.mem_neighborFinset _ _ _).mp
              (heq_p ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj)
          have hmk_eq : (lowSubgraph F).connectedComponentMk ⟨p, hFp2⟩ =
              (lowSubgraph F).connectedComponentMk ⟨q, hFq2⟩ :=
            SimpleGraph.ConnectedComponent.eq.mpr
              (SimpleGraph.Adj.reachable (G := lowSubgraph F) (show (lowSubgraph F).Adj ⟨p, hFp2⟩ ⟨q, hFq2⟩ from hFpq))
          have hcomp_eq : ∀ C : (lowSubgraph F).ConnectedComponent,
              4 ≤ (lowCompVerts F C).card → C = (lowSubgraph F).connectedComponentMk ⟨p, hFp2⟩ := by
            intro C hge4
            obtain ⟨_, pth, _, _, hp_inj, hp_mem, hp_adj, _, _, _, _, _⟩ :=
              lowComp_is_path hFconn hFmin hFmax C
            let i0 : Fin (lowCompVerts F C).card := ⟨0, by omega⟩
            let i1 : Fin (lowCompVerts F C).card := ⟨1, by omega⟩
            let i2 : Fin (lowCompVerts F C).card := ⟨2, by omega⟩
            have hm0 : pth i0 ∈ lowCompVerts F C := (hp_mem _).mpr ⟨i0, rfl⟩
            have hm1 : pth i1 ∈ lowCompVerts F C := (hp_mem _).mpr ⟨i1, rfl⟩
            have hm2 : pth i2 ∈ lowCompVerts F C := (hp_mem _).mpr ⟨i2, rfl⟩
            have h02 : pth i0 ≠ pth i2 := fun h => by
              have := congrArg Fin.val (hp_inj h); dsimp [i0, i2] at this; omega
            have h01 : F.Adj (pth i0) (pth i1) := (hp_adj i0 i1).mpr (by left; rfl)
            have h12 : F.Adj (pth i1) (pth i2) := (hp_adj i1 i2).mpr (by left; rfl)
            have hex_pq : p ∈ lowCompVerts F C ∨ q ∈ lowCompVerts F C := by
              rcases hFhit (pth i0) (pth i1) (pth i2) h02 h01 h12
                (lowCompVerts_degree_eq_two hm0) (lowCompVerts_degree_eq_two hm1)
                (lowCompVerts_degree_eq_two hm2) with h | h | h
              · simp only [Finset.mem_insert, Finset.mem_singleton] at h
                rcases h with hp_eq | hq_eq
                · exact Or.inl (hp_eq ▸ hm0)
                · exact Or.inr (hq_eq ▸ hm0)
              · simp only [Finset.mem_insert, Finset.mem_singleton] at h
                rcases h with hp_eq | hq_eq
                · exact Or.inl (hp_eq ▸ hm1)
                · exact Or.inr (hq_eq ▸ hm1)
              · simp only [Finset.mem_insert, Finset.mem_singleton] at h
                rcases h with hp_eq | hq_eq
                · exact Or.inl (hp_eq ▸ hm2)
                · exact Or.inr (hq_eq ▸ hm2)
            rcases hex_pq with hpC | hqC
            · exact ((mem_lowCompVerts F C p).mp hpC).2.symm
            · exact (((mem_lowCompVerts F C q).mp hqC).2.symm).trans hmk_eq.symm
          intro C₁ C₂ h1 h2
          exact (hcomp_eq C₁ h1).trans (hcomp_eq C₂ h2).symm
        · -- `¬ B.Adj p q` and `hnoleaf`: no low `P₄` exists by `maxCut_noleaf_no_four_path`.
          have hports : ∀ x y : V, B.degree x = 2 → B.degree y = 2 → ¬ B.Adj x y := by
            intro x y hx hy hxy
            have hxin : x = p ∨ x = q := by
              by_contra h; push Not at h; have := hcubic x h.1 h.2; omega
            have hyin : y = p ∨ y = q := by
              by_contra h; push Not at h; have := hcubic y h.1 h.2; omega
            rcases hxin with rfl | rfl <;> rcases hyin with rfl | rfl
            · exact B.loopless.irrefl _ hxy
            · exact hadj hxy
            · exact hadj hxy.symm
            · exact B.loopless.irrefl _ hxy
          intro C₁ _ h1 _
          exfalso
          obtain ⟨_, pth, _, _, hp_inj, hp_mem, hp_adj, _, _, _, _, _⟩ :=
            lowComp_is_path hFconn hFmin hFmax C₁
          let i0 : Fin (lowCompVerts F C₁).card := ⟨0, by omega⟩
          let i1 : Fin (lowCompVerts F C₁).card := ⟨1, by omega⟩
          let i2 : Fin (lowCompVerts F C₁).card := ⟨2, by omega⟩
          let i3 : Fin (lowCompVerts F C₁).card := ⟨3, by omega⟩
          have hm0 : pth i0 ∈ lowCompVerts F C₁ := (hp_mem _).mpr ⟨i0, rfl⟩
          have hm1 : pth i1 ∈ lowCompVerts F C₁ := (hp_mem _).mpr ⟨i1, rfl⟩
          have hm2 : pth i2 ∈ lowCompVerts F C₁ := (hp_mem _).mpr ⟨i2, rfl⟩
          have hm3 : pth i3 ∈ lowCompVerts F C₁ := (hp_mem _).mpr ⟨i3, rfl⟩
          exact maxCut_noleaf_no_four_path htf hdeg hports hnoleaf hmax
            (fun h => by have := congrArg Fin.val (hp_inj h); dsimp [i0, i2] at this; omega)
            (fun h => by have := congrArg Fin.val (hp_inj h); dsimp [i0, i3] at this; omega)
            (fun h => by have := congrArg Fin.val (hp_inj h); dsimp [i1, i3] at this; omega)
            ((hp_adj i0 i1).mpr (by left; rfl))
            ((hp_adj i1 i2).mpr (by left; rfl))
            ((hp_adj i2 i3).mpr (by left; rfl))
            (lowCompVerts_degree_eq_two hm0) (lowCompVerts_degree_eq_two hm1)
            (lowCompVerts_degree_eq_two hm2) (lowCompVerts_degree_eq_two hm3)
      have hhy := hy_of_fin hHY F hFconn hFmin hFmax hF_atMostOne
      obtain ⟨D, hDcard, hD⟩ :=
        exists_totalDominationNumber_card_eq (hasNoIsolated_of_two_le_degree hFmin)
      have hiso := two_mul_k12IsolationNumber_le_of_tds hsub hmax hD
      omega
    · push Not at hFmax
      have hFreg : ∀ x : V, F.degree x = 2 := fun x => by
        have := hFmin x; have := hFmax x; omega
      have hcyc := totalDominationNumber_cycle_exact_upper hFconn hFreg
      obtain ⟨D, hDcard, hD⟩ :=
        exists_totalDominationNumber_card_eq (hasNoIsolated_of_two_le_degree hFmin)
      have hiso := two_mul_k12IsolationNumber_le_of_tds hsub hmax hD
      omega

/-- **Lemma 3.3 (`lem:two-port`):** Every triangle-free graph `B` of order `4m` (`m ≥ 1`) with
two distinct vertices `p, q` of degree 2 and all other vertices of degree 3 satisfies
`ι₁(B) ≤ m`. -/
theorem two_port_4m_bound
    (hHY : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      H.Connected → (∀ v : Fin n, 2 ≤ H.degree v) → (∃ v : Fin n, 3 ≤ H.degree v) →
      (∀ C₁ C₂ : (lowSubgraph H).ConnectedComponent,
        4 ≤ (lowCompVerts H C₁).card → 4 ≤ (lowCompVerts H C₂).card → C₁ = C₂) →
      2 * totalDominationNumber H ≤ n + hyChargedCount H)
    {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj]
    (htf : B.CliqueFree 3)
    (m : ℕ) (hm : 1 ≤ m) (hcard : Fintype.card V = 4 * m)
    (p q : V) (hpq : p ≠ q)
    (hp : B.degree p = 2) (hq : B.degree q = 2)
    (hcubic : ∀ x : V, x ≠ p → x ≠ q → B.degree x = 3) :
    k12IsolationNumber B ≤ m := by
  classical
  have _ := hm
  have htf_comp : ∀ c : B.ConnectedComponent, (B.induce c.supp).CliqueFree 3 := by
    intro c s ⟨hscl, hscard⟩
    have hclB : B.IsNClique 3 (s.map ⟨Subtype.val, Subtype.val_injective⟩) := by
      refine ⟨?_, by rw [Finset.card_map]; exact hscard⟩
      intro a ha b hb hab
      simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Function.Embedding.coeFn_mk] at ha hb
      obtain ⟨a', ha', rfl⟩ := ha; obtain ⟨b', hb', rfl⟩ := hb
      exact hscl ha' hb' (fun h => hab (congrArg Subtype.val h))
    exact htf _ hclB
  have hcub_comp : ∀ c : B.ConnectedComponent, p ∉ c.supp → q ∉ c.supp →
      k12IsolationNumber (B.induce c.supp) ≤ Fintype.card c.supp / 4 := by
    intro c hpnot hqnot
    have hreg : (B.induce c.supp).IsRegularOfDegree 3 := fun x => by
      rw [induce_component_degree B c x]
      exact hcubic x.1 (fun h => hpnot (h ▸ x.2)) (fun h => hqnot (h ▸ x.2))
    exact cubic_isolation_bound hHY (B.induce c.supp) (htf_comp c) hreg
  let cp := B.connectedComponentMk p
  let cq := B.connectedComponentMk q
  have hcp_mem : cp ∈ componentFinset B := mem_componentFinset B cp
  have hp_supp : p ∈ cp.supp := (SimpleGraph.ConnectedComponent.mem_supp_iff cp p).mpr rfl
  have hq_supp : q ∈ cq.supp := (SimpleGraph.ConnectedComponent.mem_supp_iff cq q).mpr rfl
  by_cases hsame : cp = cq
  · -- Case 1: `p` and `q` lie in the same connected component `cp`.
    have hq_cp : q ∈ cp.supp := hsame ▸ hq_supp
    let p' : cp.supp := ⟨p, hp_supp⟩
    let q' : cp.supp := ⟨q, hq_cp⟩
    have hpq' : p' ≠ q' := fun h => hpq (congrArg Subtype.val h)
    have hp' : (B.induce cp.supp).degree p' = 2 := by
      rw [induce_component_degree B cp p', hp]
    have hq' : (B.induce cp.supp).degree q' = 2 := by
      rw [induce_component_degree B cp q', hq]
    have hcub' : ∀ x : cp.supp, x ≠ p' → x ≠ q' → (B.induce cp.supp).degree x = 3 := by
      intro x hxp hxq
      rw [induce_component_degree B cp x]
      exact hcubic x.1 (fun h => hxp (Subtype.ext h)) (fun h => hxq (Subtype.ext h))
    have hcp_even : Fintype.card cp.supp % 2 = 0 :=
      two_port_card_even (B.induce cp.supp) hpq' hp' hq' hcub'
    have hcp_iso : k12IsolationNumber (B.induce cp.supp) ≤ (Fintype.card cp.supp + 2) / 4 :=
      two_port_connected_bound hHY (B.induce cp.supp) cp.connected_toSimpleGraph
        (htf_comp cp) hpq' hp' hq' hcub'
    have hrest_iso : ∑ c ∈ (componentFinset B).erase cp, k12IsolationNumber (B.induce c.supp) ≤
        (∑ c ∈ (componentFinset B).erase cp, Fintype.card c.supp) / 4 := by
      calc ∑ c ∈ (componentFinset B).erase cp, k12IsolationNumber (B.induce c.supp)
          ≤ ∑ c ∈ (componentFinset B).erase cp, Fintype.card c.supp / 4 := by
            refine Finset.sum_le_sum fun c hc => ?_
            have hcne : c ≠ cp := (Finset.mem_erase.mp hc).1
            have hpnot : p ∉ c.supp := fun h =>
              hcne ((SimpleGraph.ConnectedComponent.mem_supp_iff c p).mp h).symm
            have hqnot : q ∉ c.supp := fun h =>
              hcne (((SimpleGraph.ConnectedComponent.mem_supp_iff c q).mp h).symm.trans hsame.symm)
            exact hcub_comp c hpnot hqnot
        _ ≤ (∑ c ∈ (componentFinset B).erase cp, Fintype.card c.supp) / 4 :=
            sum_div_four_le _ _
    have hsum_cards : Fintype.card cp.supp +
        ∑ c ∈ (componentFinset B).erase cp, Fintype.card c.supp = 4 * m := by
      rw [Finset.add_sum_erase (componentFinset B) (fun c => Fintype.card c.supp) hcp_mem]
      rw [← hcard, ← sum_card_compVerts B]
      exact Finset.sum_congr rfl fun c _ => (card_compVerts_eq_card_supp B c).symm
    have hsum_iso := k12IsolationNumber_le_sum_components B
    rw [← Finset.add_sum_erase (componentFinset B)
      (fun c => k12IsolationNumber (B.induce c.supp)) hcp_mem] at hsum_iso
    omega
  · -- Case 2: `p` and `q` lie in distinct connected components `cp ≠ cq`.
    have hall : ∀ c ∈ componentFinset B,
        k12IsolationNumber (B.induce c.supp) ≤ Fintype.card c.supp / 4 := by
      intro c _
      by_cases hcp : c = cp
      · subst hcp
        let p' : cp.supp := ⟨p, hp_supp⟩
        have hp' : (B.induce cp.supp).degree p' = 2 := by
          rw [induce_component_degree B cp p', hp]
        have hcub' : ∀ x : cp.supp, x ≠ p' → (B.induce cp.supp).degree x = 3 := by
          intro x hxp
          rw [induce_component_degree B cp x]
          have hxq : x.1 ≠ q := fun h =>
            hsame (((SimpleGraph.ConnectedComponent.mem_supp_iff cp x.1).mp x.2).symm.trans
              (congrArg B.connectedComponentMk h))
          exact hcubic x.1 (fun h => hxp (Subtype.ext h)) hxq
        exact one_pole_bound hHY (B.induce cp.supp) cp.connected_toSimpleGraph
          (htf_comp cp) p' hp' hcub'
      · by_cases hcq : c = cq
        · subst hcq
          let q' : cq.supp := ⟨q, hq_supp⟩
          have hq' : (B.induce cq.supp).degree q' = 2 := by
            rw [induce_component_degree B cq q', hq]
          have hcub' : ∀ x : cq.supp, x ≠ q' → (B.induce cq.supp).degree x = 3 := by
            intro x hxq
            rw [induce_component_degree B cq x]
            have hxp : x.1 ≠ p := fun h =>
              hsame ((((SimpleGraph.ConnectedComponent.mem_supp_iff cq x.1).mp x.2).symm.trans
                (congrArg B.connectedComponentMk h)).symm)
            exact hcubic x.1 hxp (fun h => hxq (Subtype.ext h))
          exact one_pole_bound hHY (B.induce cq.supp) cq.connected_toSimpleGraph
            (htf_comp cq) q' hq' hcub'
        · have hpnot : p ∉ c.supp := fun h =>
            hcp ((SimpleGraph.ConnectedComponent.mem_supp_iff c p).mp h).symm
          have hqnot : q ∉ c.supp := fun h =>
            hcq ((SimpleGraph.ConnectedComponent.mem_supp_iff c q).mp h).symm
          exact hcub_comp c hpnot hqnot
    calc k12IsolationNumber B
        ≤ ∑ c ∈ componentFinset B, k12IsolationNumber (B.induce c.supp) :=
          k12IsolationNumber_le_sum_components B
      _ ≤ ∑ c ∈ componentFinset B, Fintype.card c.supp / 4 := Finset.sum_le_sum hall
      _ ≤ (∑ c ∈ componentFinset B, Fintype.card c.supp) / 4 := sum_div_four_le _ _
      _ = Fintype.card V / 4 := by
          congr 1
          rw [← sum_card_compVerts B]
          exact Finset.sum_congr rfl fun c _ => (card_compVerts_eq_card_supp B c).symm
      _ = m := by rw [hcard]; omega
