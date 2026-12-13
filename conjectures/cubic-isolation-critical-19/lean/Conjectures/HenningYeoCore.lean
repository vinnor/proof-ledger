import Conjectures.TotalDomination
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Prod.Lex
import Mathlib.Order.Lattice.Nat
import Mathlib.SetTheory.Cardinal.Finite

set_option autoImplicit false

open SimpleGraph

/-!
# Henning–Yeo (2007) Total Domination Bound: Core Formalization

This module formalizes Henning & Yeo (2007), *Electron. J. Combin.* 14, #R65,
"A new upper bound on the total domination number of a graph", together with
lifting/componentwise corollaries and an explicit counterexample to the unreduced
published statement.

## Mathematical Note on Unreduced Graphs

The published statement of Henning & Yeo Theorem 2 asserts that for every connected
graph `G` of order `n` with `δ(G) ≥ 2` and `Δ(G) ≥ 3`,
`2 * γ_t(G) ≤ n + p₀ + p₁ + p₃` (`hyChargedCount G`), where a `P_{4k}`-component is
charged only when its two exterior high neighbors coincide or are adjacent.
However, their proof step "By Lemma 1, we may assume that `G` is a reduced graph"
is invalid when two or more `P_{4k}`-components share the same pair of nonadjacent
high endpoints: contracting one `P₄` into an edge `uv` turns the remaining `P_{4k}`
components between `u` and `v` into `0`-paths, increasing `p₀`.

In Section 2 we formally verify the 14-vertex counterexample `Theta555` (two high
vertices joined by three internally disjoint 5-edge paths): `Theta555` is connected
with `δ = 2`, `Δ = 3`, `hyChargedCount Theta555 = 0`, and `totalDominationNumber Theta555 = 8`,
so `2 * 8 = 16 > 14 + 0`.

For **reduced** graphs (`IsReducedLow G`, which includes all graphs whose low components
have order `≤ 3`), Henning & Yeo's Section 3.2 proof (Observations 4–8) goes through
completely (`henning_yeo_reduced_of_lam_wei`). Moreover, charging all `|C| ≡ 0 (mod 4)`
low components (`hyChargedCountAllZero G`) yields an unconditional bound for **all**
connected graphs with `δ ≥ 2, Δ ≥ 3` (`henning_yeo_all_zero_of_lam_wei`).
-/

/-! ## 1. Transport, Fin-Lifting, and Componentwise Corollaries -/

section TransportAndComponentwise

/-- Transport a simple graph along an equivalence of vertex types. -/
def graphTransport {V W : Type*} (G : SimpleGraph V) (e : V ≃ W) : SimpleGraph W where
  Adj a b := G.Adj (e.symm a) (e.symm b)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun a h => G.loopless.irrefl (e.symm a) h⟩

instance instDecidableRelGraphTransport {V W : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : V ≃ W) : DecidableRel (graphTransport G e).Adj := fun a b =>
  inferInstanceAs (Decidable (G.Adj (e.symm a) (e.symm b)))

/-- The canonical graph isomorphism `G ≃g graphTransport G e`. -/
def graphTransportIso {V W : Type*} (G : SimpleGraph V) (e : V ≃ W) :
    G ≃g graphTransport G e where
  toEquiv := e
  map_rel_iff' := by
    intro a b
    change G.Adj (e.symm (e a)) (e.symm (e b)) ↔ G.Adj a b
    simp

lemma connected_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hconn : G.Connected) : H.Connected := by
  have : Nonempty W := ⟨e hconn.nonempty.some⟩
  refine SimpleGraph.Connected.mk fun a b => ?_
  obtain ⟨w⟩ := hconn (e.symm a) (e.symm b)
  refine ⟨?_⟩
  have w' : H.Walk (e (e.symm a)) (e (e.symm b)) := w.map e.toHom
  simpa using w'

/-- Lift a Henning–Yeo bound from `SimpleGraph (Fin n)` to any finite type `V`. -/
theorem hy_bound_of_fin
    (hHY : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      H.Connected → (∀ v : Fin n, 2 ≤ H.degree v) → (∃ v : Fin n, 3 ≤ H.degree v) →
      2 * totalDominationNumber H ≤ n + hyChargedCount H)
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected)
    (hmin : ∀ v : V, 2 ≤ G.degree v)
    (hhigh : ∃ v : V, 3 ≤ G.degree v) :
    2 * totalDominationNumber G ≤ Fintype.card V + hyChargedCount G := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let H : SimpleGraph (Fin (Fintype.card V)) := graphTransport G e
  let iso : G ≃g H := graphTransportIso G e
  have hHconn : H.Connected := connected_of_iso iso hconn
  have hHmin : ∀ v : Fin (Fintype.card V), 2 ≤ H.degree v := by
    intro v
    have hdeg := iso.symm.degree_eq v
    have := hmin (iso.symm v)
    omega
  have hHhigh : ∃ v : Fin (Fintype.card V), 3 ≤ H.degree v := by
    obtain ⟨v, hv⟩ := hhigh
    refine ⟨iso v, ?_⟩
    have hdeg := iso.degree_eq v
    omega
  have hbound := hHY (Fintype.card V) H hHconn hHmin hHhigh
  rw [totalDominationNumber_iso iso, hyChargedCount_iso iso]
  exact hbound

lemma degree_induce_component_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (c : G.ConnectedComponent) [Fintype c.supp] (x : c.supp) :
    (G.induce c.supp).degree x = G.degree x.1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have heq : ((G.induce c.supp).neighborFinset x).map ⟨Subtype.val, Subtype.val_injective⟩ =
      G.neighborFinset x.1 := by
    ext w
    rw [Finset.mem_map, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (SimpleGraph.mem_neighborFinset (G.induce c.supp) x y).mp hy
    · intro hadj
      have hw : w ∈ c.supp := by
        have hx := (SimpleGraph.ConnectedComponent.mem_supp_iff c x.1).mp x.2
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff, ← hx]
        exact (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).symm
      exact ⟨⟨w, hw⟩, (SimpleGraph.mem_neighborFinset (G.induce c.supp) x ⟨w, hw⟩).mpr hadj, rfl⟩
  rw [← heq, Finset.card_map]

/-- `hyChargedCount` is additive across connected components of `G`. -/
lemma hyChargedCount_eq_sum_components {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    [∀ c : G.ConnectedComponent, Fintype c.supp] :
    hyChargedCount G =
      ∑ c ∈ componentFinset G, hyChargedCount (G.induce c.supp) := by
  classical
  let mapLow (c : G.ConnectedComponent) :
      lowSubgraph (G.induce c.supp) →g lowSubgraph G :=
    { toFun := fun x => ⟨x.1.1, show G.degree x.1.1 = 2 by
        have h1 := degree_induce_component_eq c x.1
        have hx : (G.induce c.supp).degree x.1 = 2 := x.2
        omega⟩
      map_rel' := fun h => h }
  let liftComp (c : G.ConnectedComponent)
      (C : (lowSubgraph (G.induce c.supp)).ConnectedComponent) :
      (lowSubgraph G).ConnectedComponent :=
    ConnectedComponent.map (mapLow c) C
  have hverts : ∀ (c : G.ConnectedComponent)
      (C : (lowSubgraph (G.induce c.supp)).ConnectedComponent),
      lowCompVerts G (liftComp c C) =
        (lowCompVerts (G.induce c.supp) C).map ⟨Subtype.val, Subtype.val_injective⟩ := by
    intro c C
    ext v
    rw [mem_lowCompVerts, Finset.mem_map]
    constructor
    · rintro ⟨hvdeg, hvcomp⟩
      obtain ⟨⟨⟨v₀, hv₀c⟩, hv₀deg⟩, hmem₀⟩ := C.nonempty_supp
      have hv₀degG : G.degree v₀ = 2 := by
        have h1 := degree_induce_component_eq c ⟨v₀, hv₀c⟩
        dsimp at h1
        have h2 : (G.induce c.supp).degree ⟨v₀, hv₀c⟩ = 2 := hv₀deg
        omega
      have hmk₀ : liftComp c C = (lowSubgraph G).connectedComponentMk ⟨v₀, hv₀degG⟩ := by
        rw [← (SimpleGraph.ConnectedComponent.mem_supp_iff C _).mp hmem₀]
        rfl
      have hreach : (lowSubgraph G).Reachable ⟨v, hvdeg⟩ ⟨v₀, hv₀degG⟩ :=
        SimpleGraph.ConnectedComponent.exact (hvcomp.trans hmk₀)
      have hvc : v ∈ c.supp := by
        have hGreach : G.Reachable v v₀ := by
          obtain ⟨w⟩ := hreach
          exact ⟨w.map ⟨Subtype.val, fun h => h⟩⟩
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hv₀c ⊢
        rw [← hv₀c]
        exact SimpleGraph.ConnectedComponent.eq.mpr hGreach
      have hvdeg' : (G.induce c.supp).degree ⟨v, hvc⟩ = 2 := by
        rw [degree_induce_component_eq]; exact hvdeg
      refine ⟨⟨v, hvc⟩, (mem_lowCompVerts (G.induce c.supp) C ⟨v, hvc⟩).mpr ⟨hvdeg', ?_⟩, rfl⟩
      rw [← (SimpleGraph.ConnectedComponent.mem_supp_iff C _).mp hmem₀]
      apply SimpleGraph.ConnectedComponent.eq.mpr
      obtain ⟨w⟩ := hreach
      suffices ∀ {a b : {x : V | G.degree x = 2}}
          (q : (lowSubgraph G).Walk a b) (ha : a.1 ∈ c.supp) (hb : b.1 ∈ c.supp),
          (lowSubgraph (G.induce c.supp)).Reachable
            ⟨⟨a.1, ha⟩, show (G.induce c.supp).degree ⟨a.1, ha⟩ = 2 by
              rw [degree_induce_component_eq]; exact a.2⟩
            ⟨⟨b.1, hb⟩, show (G.induce c.supp).degree ⟨b.1, hb⟩ = 2 by
              rw [degree_induce_component_eq]; exact b.2⟩ by
        exact this w hvc hv₀c
      intro a b q
      induction q with
      | nil => intro ha hb; exact Reachable.refl _
      | @cons a' b' d' hadj _ ih =>
        intro ha hd
        have hb : b'.1 ∈ c.supp := by
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at ha ⊢
          rw [← ha]
          exact (SimpleGraph.ConnectedComponent.eq.mpr
            (Adj.reachable (show G.Adj a'.1 b'.1 from hadj))).symm
        exact (Adj.reachable (show (lowSubgraph (G.induce c.supp)).Adj ⟨⟨a'.1, ha⟩, show (G.induce c.supp).degree ⟨a'.1, ha⟩ = 2 by rw [degree_induce_component_eq]; exact a'.2⟩ ⟨⟨b'.1, hb⟩, show (G.induce c.supp).degree ⟨b'.1, hb⟩ = 2 by rw [degree_induce_component_eq]; exact b'.2⟩ from hadj)).trans (ih hb hd)
    · rintro ⟨⟨x, hxc⟩, hxmem, rfl⟩
      obtain ⟨hxdeg, hxcomp⟩ := (mem_lowCompVerts (G.induce c.supp) C ⟨x, hxc⟩).mp hxmem
      have hxdegG : G.degree x = 2 := by
        have h1 := degree_induce_component_eq c ⟨x, hxc⟩
        dsimp at h1
        omega
      refine ⟨hxdegG, ?_⟩
      rw [← hxcomp]
      rfl
  have hext : ∀ (c : G.ConnectedComponent)
      (C : (lowSubgraph (G.induce c.supp)).ConnectedComponent),
      lowCompExtNeighbors G (liftComp c C) =
        (lowCompExtNeighbors (G.induce c.supp) C).map ⟨Subtype.val, Subtype.val_injective⟩ := by
    intro c C
    ext w
    rw [mem_lowCompExtNeighbors, Finset.mem_map, hverts c C]
    constructor
    · rintro ⟨hwhi, v, hv, hvw⟩
      obtain ⟨⟨v', hv'c⟩, hv'mem, rfl⟩ := Finset.mem_map.mp hv
      have hwc : w ∈ c.supp := by
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hv'c ⊢
        rw [← hv'c]
        exact (SimpleGraph.ConnectedComponent.eq.mpr hvw.reachable).symm
      refine ⟨⟨w, hwc⟩, (mem_lowCompExtNeighbors (G.induce c.supp) C ⟨w, hwc⟩).mpr ?_, rfl⟩
      refine ⟨by rw [degree_induce_component_eq]; exact hwhi, ⟨v', hv'c⟩, hv'mem, hvw⟩
    · rintro ⟨⟨w', hw'c⟩, hw'mem, rfl⟩
      obtain ⟨hwhi, v, hv, hvw⟩ := (mem_lowCompExtNeighbors (G.induce c.supp) C ⟨w', hw'c⟩).mp hw'mem
      refine ⟨by dsimp; rw [← degree_induce_component_eq c ⟨w', hw'c⟩]; exact hwhi,
        v.1, Finset.mem_map.mpr ⟨v, hv, rfl⟩, hvw⟩
  have hcharged : ∀ (c : G.ConnectedComponent)
      (C : (lowSubgraph (G.induce c.supp)).ConnectedComponent),
      IsChargedLowComp G (liftComp c C) ↔ IsChargedLowComp (G.induce c.supp) C := by
    intro c C
    unfold IsChargedLowComp
    rw [hverts c C, hext c C, Finset.card_map, Finset.card_map]
    have hadj : (∃ u ∈ (lowCompExtNeighbors (G.induce c.supp) C).map
          ⟨Subtype.val, Subtype.val_injective⟩,
        ∃ v ∈ (lowCompExtNeighbors (G.induce c.supp) C).map
          ⟨Subtype.val, Subtype.val_injective⟩, G.Adj u v) ↔
        (∃ u ∈ lowCompExtNeighbors (G.induce c.supp) C,
          ∃ v ∈ lowCompExtNeighbors (G.induce c.supp) C, (G.induce c.supp).Adj u v) := by
      constructor
      · rintro ⟨u, hu, v, hv, huv⟩
        obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
        obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
        exact ⟨u', hu', v', hv', huv⟩
      · rintro ⟨u', hu', v', hv', huv⟩
        exact ⟨u'.1, Finset.mem_map.mpr ⟨u', hu', rfl⟩,
          v'.1, Finset.mem_map.mpr ⟨v', hv', rfl⟩, huv⟩
    rw [hadj]
  rw [hyChargedCount_eq_card_filter]
  have hsum : ∑ c ∈ componentFinset G, hyChargedCount (G.induce c.supp) =
      ∑ c ∈ componentFinset G,
        ((componentFinset (lowSubgraph (G.induce c.supp))).filter
          (IsChargedLowComp (G.induce c.supp))).card := by
    refine Finset.sum_congr rfl fun c _ => ?_
    exact hyChargedCount_eq_card_filter (G.induce c.supp)
  rw [hsum]
  let fimg (c : G.ConnectedComponent) : Finset (lowSubgraph G).ConnectedComponent :=
    ((componentFinset (lowSubgraph (G.induce c.supp))).filter
      (IsChargedLowComp (G.induce c.supp))).image (liftComp c)
  have hcard_img : ∀ c : G.ConnectedComponent,
      (fimg c).card =
        ((componentFinset (lowSubgraph (G.induce c.supp))).filter
          (IsChargedLowComp (G.induce c.supp))).card := by
    intro c
    apply Finset.card_image_of_injective
    intro C₁ C₂ heq
    obtain ⟨⟨⟨v, hvc⟩, hvdeg⟩, hvmem⟩ := C₁.nonempty_supp
    have hv1 : v ∈ lowCompVerts G (liftComp c C₁) := by
      rw [hverts]
      exact Finset.mem_map.mpr ⟨⟨v, hvc⟩,
        (mem_lowCompVerts _ C₁ _).mpr ⟨hvdeg, (SimpleGraph.ConnectedComponent.mem_supp_iff C₁ _).mp hvmem⟩,
        rfl⟩
    rw [heq, hverts] at hv1
    obtain ⟨⟨v', hv'c⟩, hv'mem, hvv'⟩ := Finset.mem_map.mp hv1
    dsimp at hvv'
    subst hvv'
    have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff C₁ _).mp hvmem
    have h2 := ((mem_lowCompVerts _ C₂ _).mp hv'mem).2
    exact h1.symm.trans h2
  have hdisj : Set.PairwiseDisjoint (↑(componentFinset G) : Set G.ConnectedComponent) fimg := by
    intro c₁ _ c₂ _ hne
    exact Finset.disjoint_left.mpr fun C hC₁ hC₂ => by
      obtain ⟨C₁, _, rfl⟩ := Finset.mem_image.mp hC₁
      obtain ⟨C₂, _, hCeq⟩ := Finset.mem_image.mp hC₂
      obtain ⟨v, hv⟩ := lowCompVerts_nonempty G (liftComp c₁ C₁)
      have hv1 := hv
      rw [hverts] at hv1
      obtain ⟨⟨x₁, hx₁c⟩, _, hxeq1⟩ := Finset.mem_map.mp hv1
      dsimp at hxeq1
      subst hxeq1
      rw [← hCeq, hverts] at hv
      obtain ⟨⟨x₂, hx₂c⟩, _, hxeq2⟩ := Finset.mem_map.mp hv
      dsimp at hxeq2
      subst hxeq2
      have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff c₁ x₂).mp hx₁c
      have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff c₂ x₂).mp hx₂c
      exact hne (h1.symm.trans h2)
  have hbi : (componentFinset G).biUnion fimg =
      (componentFinset (lowSubgraph G)).filter (IsChargedLowComp G) := by
    ext C
    simp only [Finset.mem_biUnion, Finset.mem_filter, mem_componentFinset, true_and, fimg,
      Finset.mem_image]
    constructor
    · rintro ⟨c, C', hC'ch, rfl⟩
      exact (hcharged c C').mpr hC'ch
    · intro hCch
      obtain ⟨v, hv⟩ := lowCompVerts_nonempty G C
      obtain ⟨hvdeg, hvcomp⟩ := (mem_lowCompVerts G C v).mp hv
      let c := G.connectedComponentMk v
      have hvc : v ∈ c.supp := (SimpleGraph.ConnectedComponent.mem_supp_iff c v).mpr rfl
      have hvdeg' : (G.induce c.supp).degree ⟨v, hvc⟩ = 2 := by
        rw [degree_induce_component_eq]; exact hvdeg
      let C' : (lowSubgraph (G.induce c.supp)).ConnectedComponent :=
        (lowSubgraph (G.induce c.supp)).connectedComponentMk ⟨⟨v, hvc⟩, hvdeg'⟩
      have hlC : liftComp c C' = C := by
        dsimp only [liftComp, C']
        rw [ConnectedComponent.map_mk]
        exact hvcomp
      refine ⟨c, C', ?_, hlC⟩
      rw [← hcharged c C', hlC]
      exact hCch
  rw [← hbi, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun c _ => hcard_img c

/-- Componentwise Henning–Yeo bound: if every connected component has a vertex of degree `≥ 3`
(no cycle components), then `2 * γ_t(G) ≤ |V| + hyChargedCount G`. -/
theorem hy_componentwise
    (hHY : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      H.Connected → (∀ v : Fin n, 2 ≤ H.degree v) → (∃ v : Fin n, 3 ≤ H.degree v) →
      2 * totalDominationNumber H ≤ n + hyChargedCount H)
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : ∀ v : V, 2 ≤ G.degree v)
    (hno_cycle : ∀ c : G.ConnectedComponent, ∃ v ∈ c.supp, 3 ≤ G.degree v) :
    2 * totalDominationNumber G ≤ Fintype.card V + hyChargedCount G := by
  classical
  have hiso : HasNoIsolated G := hasNoIsolated_of_two_le_degree hmin
  have hbound : ∀ c : G.ConnectedComponent,
      2 * totalDominationNumber (G.induce c.supp) ≤
        Fintype.card c.supp + hyChargedCount (G.induce c.supp) := by
    intro c
    apply hy_bound_of_fin hHY (G.induce c.supp)
    · exact c.connected_toSimpleGraph
    · intro x
      rw [degree_induce_component_eq]
      exact hmin x.1
    · obtain ⟨v, hvc, hvdeg⟩ := hno_cycle c
      refine ⟨⟨v, hvc⟩, ?_⟩
      rw [degree_induce_component_eq]
      exact hvdeg
  have htot := totalDominationNumber_sum_components hiso
    (fun c => hyChargedCount (G.induce c.supp)) hbound
  rw [← hyChargedCount_eq_sum_components G] at htot
  exact htot

/-- Componentwise corollary when `G` has no low triple (every low component has order `≤ 2`). -/
theorem hy_componentwise_no_low_triple
    (hHY : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      H.Connected → (∀ v : Fin n, 2 ≤ H.degree v) → (∃ v : Fin n, 3 ≤ H.degree v) →
      2 * totalDominationNumber H ≤ n + hyChargedCount H)
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : ∀ v : V, 2 ≤ G.degree v)
    (hno_cycle : ∀ c : G.ConnectedComponent, ∃ v ∈ c.supp, 3 ≤ G.degree v)
    (hno : ∀ v : V, G.degree v = 2 →
      ∀ u w : V, G.Adj v u → G.Adj v w → G.degree u = 2 → G.degree w = 2 → u = w) :
    2 * totalDominationNumber G ≤ Fintype.card V := by
  have h := hy_componentwise hHY G hmin hno_cycle
  rw [hyChargedCount_eq_zero_of_no_low_triple hno] at h
  omega

end TransportAndComponentwise

/-! ## 2. Explicit Counterexample to Unreduced Henning–Yeo Theorem 2 (`Theta555`) -/

section Counterexample

private def theta555Adj (a b : Fin 14) : Bool :=
  let (x, y) := if a.val ≤ b.val then (a.val, b.val) else (b.val, a.val)
  (x == 0 && (y == 2 || y == 6 || y == 10)) ||
  (x == 1 && (y == 5 || y == 9 || y == 13)) ||
  (x == 2 && y == 3) || (x == 3 && y == 4) || (x == 4 && y == 5) ||
  (x == 6 && y == 7) || (x == 7 && y == 8) || (x == 8 && y == 9) ||
  (x == 10 && y == 11) || (x == 11 && y == 12) || (x == 12 && y == 13)

/-- The theta graph `Θ_{5,5,5}` on 14 vertices: two nonadjacent degree-3 vertices (`0, 1`)
joined by three internally disjoint `P₄`-paths (`2-3-4-5`, `6-7-8-9`, `10-11-12-13`). -/
def Theta555 : SimpleGraph (Fin 14) where
  Adj a b := theta555Adj a b = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel Theta555.Adj := fun a b => by
  unfold Theta555
  dsimp
  infer_instance

lemma Theta555_connected : Theta555.Connected := by
  refine SimpleGraph.Connected.mk ?_
  have h0 : ∀ x : Fin 14, Theta555.Reachable 0 x := by
    intro x
    fin_cases x
    · exact Reachable.refl 0
    · exact (((((Adj.reachable (by decide : Theta555.Adj 0 2)).trans
        (Adj.reachable (by decide : Theta555.Adj 2 3))).trans
        (Adj.reachable (by decide : Theta555.Adj 3 4))).trans
        (Adj.reachable (by decide : Theta555.Adj 4 5))).trans
        (Adj.reachable (by decide : Theta555.Adj 5 1)))
    · exact Adj.reachable (by decide : Theta555.Adj 0 2)
    · exact (Adj.reachable (by decide : Theta555.Adj 0 2)).trans
        (Adj.reachable (by decide : Theta555.Adj 2 3))
    · exact ((Adj.reachable (by decide : Theta555.Adj 0 2)).trans
        (Adj.reachable (by decide : Theta555.Adj 2 3))).trans
        (Adj.reachable (by decide : Theta555.Adj 3 4))
    · exact (((Adj.reachable (by decide : Theta555.Adj 0 2)).trans
        (Adj.reachable (by decide : Theta555.Adj 2 3))).trans
        (Adj.reachable (by decide : Theta555.Adj 3 4))).trans
        (Adj.reachable (by decide : Theta555.Adj 4 5))
    · exact Adj.reachable (by decide : Theta555.Adj 0 6)
    · exact (Adj.reachable (by decide : Theta555.Adj 0 6)).trans
        (Adj.reachable (by decide : Theta555.Adj 6 7))
    · exact ((Adj.reachable (by decide : Theta555.Adj 0 6)).trans
        (Adj.reachable (by decide : Theta555.Adj 6 7))).trans
        (Adj.reachable (by decide : Theta555.Adj 7 8))
    · exact (((Adj.reachable (by decide : Theta555.Adj 0 6)).trans
        (Adj.reachable (by decide : Theta555.Adj 6 7))).trans
        (Adj.reachable (by decide : Theta555.Adj 7 8))).trans
        (Adj.reachable (by decide : Theta555.Adj 8 9))
    · exact Adj.reachable (by decide : Theta555.Adj 0 10)
    · exact (Adj.reachable (by decide : Theta555.Adj 0 10)).trans
        (Adj.reachable (by decide : Theta555.Adj 10 11))
    · exact ((Adj.reachable (by decide : Theta555.Adj 0 10)).trans
        (Adj.reachable (by decide : Theta555.Adj 10 11))).trans
        (Adj.reachable (by decide : Theta555.Adj 11 12))
    · exact (((Adj.reachable (by decide : Theta555.Adj 0 10)).trans
        (Adj.reachable (by decide : Theta555.Adj 10 11))).trans
        (Adj.reachable (by decide : Theta555.Adj 11 12))).trans
        (Adj.reachable (by decide : Theta555.Adj 12 13))
  intro u v
  exact (h0 u).symm.trans (h0 v)

lemma Theta555_min_degree : ∀ v : Fin 14, 2 ≤ Theta555.degree v := by
  intro v; fin_cases v <;> decide

lemma Theta555_high_vertex : ∃ v : Fin 14, 3 ≤ Theta555.degree v :=
  ⟨0, by decide⟩

lemma Theta555_hyChargedCount_eq_zero : hyChargedCount Theta555 = 0 := by
  unfold hyChargedCount
  have hempty : IsEmpty {C : (lowSubgraph Theta555).ConnectedComponent //
      IsChargedLowComp Theta555 C} := by
    refine ⟨fun ⟨C, hC⟩ => ?_⟩
    obtain ⟨_, _, u, v, _, _, _, hu_hi, hv_hi, hext, _, _⟩ :=
      lowComp_is_path Theta555_connected Theta555_min_degree Theta555_high_vertex C
    have hhi_01 : ∀ x : Fin 14, 3 ≤ Theta555.degree x → x = 0 ∨ x = 1 := by
      intro x; fin_cases x <;> decide
    have hnotadj_hi : ∀ x y : Fin 14, 3 ≤ Theta555.degree x → 3 ≤ Theta555.degree y →
        ¬ Theta555.Adj x y := by
      intro x y hx hy
      rcases hhi_01 x hx with rfl | rfl <;> rcases hhi_01 y hy with rfl | rfl <;> decide
    have hstep_blk : ∀ x y : Fin 14, Theta555.degree x = 2 → Theta555.degree y = 2 →
        Theta555.Adj x y → (x.val - 2) / 4 = (y.val - 2) / 4 := by decide
    have hreach_same_block : ∀ a b : {x : Fin 14 | Theta555.degree x = 2},
        (lowSubgraph Theta555).Reachable a b →
        (a.1.val - 2) / 4 = (b.1.val - 2) / 4 := by
      intro a b h
      obtain ⟨w⟩ := h
      induction w with
      | nil => rfl
      | @cons x y _ hxy _ ih =>
        exact (hstep_blk x.1 y.1 x.2 y.2 hxy).trans ih
    obtain ⟨v₀, hv₀⟩ := lowCompVerts_nonempty Theta555 C
    obtain ⟨hv₀_deg, hv₀_c⟩ := (mem_lowCompVerts Theta555 C v₀).mp hv₀
    have hblk_card : ∀ a : Fin 14, Theta555.degree a = 2 →
        (Finset.univ.filter fun x : Fin 14 =>
          Theta555.degree x = 2 ∧ (x.val - 2) / 4 = (a.val - 2) / 4).card = 4 := by
      intro a; fin_cases a <;> decide
    have hcard_le4 : (lowCompVerts Theta555 C).card ≤ 4 := by
      have hsub : lowCompVerts Theta555 C ⊆
          Finset.univ.filter fun x : Fin 14 =>
            Theta555.degree x = 2 ∧ (x.val - 2) / 4 = (v₀.val - 2) / 4 := by
        intro x hx
        obtain ⟨hx_deg, hx_c⟩ := (mem_lowCompVerts Theta555 C x).mp hx
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx_deg, ?_⟩
        exact (hreach_same_block ⟨v₀, hv₀_deg⟩ ⟨x, hx_deg⟩
          (SimpleGraph.ConnectedComponent.exact (hv₀_c.trans hx_c.symm))).symm
      calc (lowCompVerts Theta555 C).card
          ≤ (Finset.univ.filter fun x : Fin 14 =>
              Theta555.degree x = 2 ∧ (x.val - 2) / 4 = (v₀.val - 2) / 4).card :=
            Finset.card_le_card hsub
        _ = 4 := hblk_card v₀ hv₀_deg
    have hcard_ge4 : 4 ≤ (lowCompVerts Theta555 C).card := by
      have hlow_reach : ∀ a b : Fin 14, (ha : Theta555.degree a = 2) →
          (hb : Theta555.degree b = 2) → (a.val - 2) / 4 = (b.val - 2) / 4 →
          (lowSubgraph Theta555).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
        have hL : ∀ (x y : Fin 14) (hx : Theta555.degree x = 2) (hy : Theta555.degree y = 2),
            Theta555.Adj x y → (lowSubgraph Theta555).Reachable ⟨x, hx⟩ ⟨y, hy⟩ :=
          fun _ _ _ _ h => Adj.reachable h
        have hstep : ∀ a : Fin 14, (ha : Theta555.degree a = 2) →
            ∃ r : Fin 14, ∃ hr : Theta555.degree r = 2,
              r.val = 2 + 4 * ((a.val - 2) / 4) ∧
              (lowSubgraph Theta555).Reachable ⟨a, ha⟩ ⟨r, hr⟩ := by
          intro a ha
          fin_cases a
          · exfalso; exact absurd ha (by decide)
          · exfalso; exact absurd ha (by decide)
          · exact ⟨2, by decide, by decide, Reachable.refl _⟩
          · exact ⟨2, by decide, by decide, hL 3 2 ha (by decide) (by decide)⟩
          · exact ⟨2, by decide, by decide,
              (hL 4 3 ha (by decide) (by decide)).trans (hL 3 2 (by decide) (by decide) (by decide))⟩
          · exact ⟨2, by decide, by decide,
              ((hL 5 4 ha (by decide) (by decide)).trans (hL 4 3 (by decide) (by decide) (by decide))).trans
                (hL 3 2 (by decide) (by decide) (by decide))⟩
          · exact ⟨6, by decide, by decide, Reachable.refl _⟩
          · exact ⟨6, by decide, by decide, hL 7 6 ha (by decide) (by decide)⟩
          · exact ⟨6, by decide, by decide,
              (hL 8 7 ha (by decide) (by decide)).trans (hL 7 6 (by decide) (by decide) (by decide))⟩
          · exact ⟨6, by decide, by decide,
              ((hL 9 8 ha (by decide) (by decide)).trans (hL 8 7 (by decide) (by decide) (by decide))).trans
                (hL 7 6 (by decide) (by decide) (by decide))⟩
          · exact ⟨10, by decide, by decide, Reachable.refl _⟩
          · exact ⟨10, by decide, by decide, hL 11 10 ha (by decide) (by decide)⟩
          · exact ⟨10, by decide, by decide,
              (hL 12 11 ha (by decide) (by decide)).trans (hL 11 10 (by decide) (by decide) (by decide))⟩
          · exact ⟨10, by decide, by decide,
              ((hL 13 12 ha (by decide) (by decide)).trans (hL 12 11 (by decide) (by decide) (by decide))).trans
                (hL 11 10 (by decide) (by decide) (by decide))⟩
        intro a b ha hb hblk
        obtain ⟨ra, hra, hrav, hwa⟩ := hstep a ha
        obtain ⟨rb, hrb, hrbv, hwb⟩ := hstep b hb
        have hr_eq : ra = rb := Fin.ext (by omega)
        subst hr_eq
        exact hwa.trans hwb.symm
      have hsup : (Finset.univ.filter fun x : Fin 14 =>
            Theta555.degree x = 2 ∧ (x.val - 2) / 4 = (v₀.val - 2) / 4) ⊆
          lowCompVerts Theta555 C := by
        intro x hx
        obtain ⟨_, hx_deg, hx_blk⟩ := Finset.mem_filter.mp hx
        rw [mem_lowCompVerts]
        refine ⟨hx_deg, ?_⟩
        rw [← hv₀_c]
        exact SimpleGraph.ConnectedComponent.eq.mpr (hlow_reach x v₀ hx_deg hv₀_deg hx_blk)
      calc 4 = (Finset.univ.filter fun x : Fin 14 =>
              Theta555.degree x = 2 ∧ (x.val - 2) / 4 = (v₀.val - 2) / 4).card :=
            (hblk_card v₀ hv₀_deg).symm
        _ ≤ (lowCompVerts Theta555 C).card := Finset.card_le_card hsup
    have hcard4 : (lowCompVerts Theta555 C).card = 4 := le_antisymm hcard_le4 hcard_ge4
    have h01_ext : (0 : Fin 14) ∈ lowCompExtNeighbors Theta555 C ∧
        (1 : Fin 14) ∈ lowCompExtNeighbors Theta555 C := by
      have hex_ends : ∀ a : Fin 14, Theta555.degree a = 2 →
          (∃ x : Fin 14, Theta555.degree x = 2 ∧ (x.val - 2) / 4 = (a.val - 2) / 4 ∧
            Theta555.Adj x 0) ∧
          (∃ y : Fin 14, Theta555.degree y = 2 ∧ (y.val - 2) / 4 = (a.val - 2) / 4 ∧
            Theta555.Adj y 1) := by
        intro a; fin_cases a <;> decide
      obtain ⟨⟨x, hxdeg, hxblk, hx0⟩, ⟨y, hydeg, hyblk, hy1⟩⟩ := hex_ends v₀ hv₀_deg
      have hsub_eq : lowCompVerts Theta555 C =
          Finset.univ.filter fun z : Fin 14 =>
            Theta555.degree z = 2 ∧ (z.val - 2) / 4 = (v₀.val - 2) / 4 := by
        apply Finset.eq_of_subset_of_card_le
        · intro z hz
          obtain ⟨hz_deg, hz_c⟩ := (mem_lowCompVerts Theta555 C z).mp hz
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz_deg, ?_⟩
          exact (hreach_same_block ⟨v₀, hv₀_deg⟩ ⟨z, hz_deg⟩
            (SimpleGraph.ConnectedComponent.exact (hv₀_c.trans hz_c.symm))).symm
        · rw [hblk_card v₀ hv₀_deg, hcard4]
      constructor
      · rw [mem_lowCompExtNeighbors]
        exact ⟨by decide, x, by rw [hsub_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxdeg, hxblk⟩, hx0⟩
      · rw [mem_lowCompExtNeighbors]
        exact ⟨by decide, y, by rw [hsub_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hydeg, hyblk⟩, hy1⟩
    have huv_ne : u ≠ v := by
      intro heq
      rw [hext, heq, Finset.pair_eq_singleton] at h01_ext
      have h0 := Finset.mem_singleton.mp h01_ext.1
      have h1 := Finset.mem_singleton.mp h01_ext.2
      exact absurd (h0.trans h1.symm) (by decide)
    rw [isChargedLowComp_iff_of_extNeighbors hext, hcard4] at hC
    rcases hC with h | ⟨_, h | h⟩ | ⟨h, _, _⟩
    · omega
    · exact huv_ne h
    · exact hnotadj_hi u v hu_hi hv_hi h
    · omega
  exact Nat.card_eq_zero.mpr (Or.inl hempty)

lemma Theta555_eight_le_totalDominationNumber : 8 ≤ totalDominationNumber Theta555 := by
  apply le_totalDominationNumber (hasNoIsolated_of_two_le_degree Theta555_min_degree)
  intro D hD
  have hpath_ge2 : ∀ (a b c d : Fin 14),
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (∀ x : Fin 14, Theta555.Adj x b → x = a ∨ x = c) →
      (∀ x : Fin 14, Theta555.Adj x c → x = b ∨ x = d) →
      2 ≤ (D ∩ ({a, b, c, d} : Finset (Fin 14))).card := by
    intro a b c d hab hac had hbc hbd hcd hNb hNc
    obtain ⟨x, hxD, hxb⟩ := hD b
    obtain ⟨y, hyD, hyc⟩ := hD c
    have hx := hNb x hxb
    have hy := hNc y hyc
    have hxy : x ≠ y := by
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact hab
      · exact had
      · exact hbc.symm
      · exact hcd
    have hsub : ({x, y} : Finset (Fin 14)) ⊆ D ∩ {a, b, c, d} := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hxD, by rcases hx with rfl | rfl <;> simp⟩
      · exact Finset.mem_inter.mpr ⟨hyD, by rcases hy with rfl | rfl <;> simp⟩
    calc 2 = ({x, y} : Finset (Fin 14)).card := (Finset.card_pair hxy).symm
      _ ≤ (D ∩ {a, b, c, d}).card := Finset.card_le_card hsub
  have hNb3 : ∀ x : Fin 14, Theta555.Adj x 3 → x = 2 ∨ x = 4 := by decide
  have hNc4 : ∀ x : Fin 14, Theta555.Adj x 4 → x = 3 ∨ x = 5 := by decide
  have hNb7 : ∀ x : Fin 14, Theta555.Adj x 7 → x = 6 ∨ x = 8 := by decide
  have hNc8 : ∀ x : Fin 14, Theta555.Adj x 8 → x = 7 ∨ x = 9 := by decide
  have hNb11 : ∀ x : Fin 14, Theta555.Adj x 11 → x = 10 ∨ x = 12 := by decide
  have hNc12 : ∀ x : Fin 14, Theta555.Adj x 12 → x = 11 ∨ x = 13 := by decide
  have hNa2 : ∀ x : Fin 14, Theta555.Adj x 2 → x = 0 ∨ x = 3 := by decide
  have hNd5 : ∀ x : Fin 14, Theta555.Adj x 5 → x = 4 ∨ x = 1 := by decide
  have hNa6 : ∀ x : Fin 14, Theta555.Adj x 6 → x = 0 ∨ x = 7 := by decide
  have hNd9 : ∀ x : Fin 14, Theta555.Adj x 9 → x = 8 ∨ x = 1 := by decide
  have hNa10 : ∀ x : Fin 14, Theta555.Adj x 10 → x = 0 ∨ x = 11 := by decide
  have hNd13 : ∀ x : Fin 14, Theta555.Adj x 13 → x = 12 ∨ x = 1 := by decide
  have hN0 : ∀ x : Fin 14, Theta555.Adj x 0 → x = 2 ∨ x = 6 ∨ x = 10 := by decide
  have hN1 : ∀ x : Fin 14, Theta555.Adj x 1 → x = 5 ∨ x = 9 ∨ x = 13 := by decide
  let P0 : Finset (Fin 14) := {0, 1}
  let P1 : Finset (Fin 14) := {2, 3, 4, 5}
  let P2 : Finset (Fin 14) := {6, 7, 8, 9}
  let P3 : Finset (Fin 14) := {10, 11, 12, 13}
  have hcard_sum : (D ∩ P0).card + (D ∩ P1).card + (D ∩ P2).card + (D ∩ P3).card = D.card := by
    have hsub : D ∩ P0 ∪ D ∩ P1 ∪ D ∩ P2 ∪ D ∩ P3 = D := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro (((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro hx
        have hpart : x ∈ P0 ∨ x ∈ P1 ∨ x ∈ P2 ∨ x ∈ P3 :=
          (by decide : ∀ y : Fin 14, y ∈ P0 ∨ y ∈ P1 ∨ y ∈ P2 ∨ y ∈ P3) x
        rcases hpart with h | h | h | h
        · exact Or.inl (Or.inl (Or.inl ⟨hx, h⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨hx, h⟩))
        · exact Or.inl (Or.inr ⟨hx, h⟩)
        · exact Or.inr ⟨hx, h⟩
    have hd01 : Disjoint (D ∩ P0) (D ∩ P1) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (by decide : Disjoint P0 P1)
    have hd012 : Disjoint (D ∩ P0 ∪ D ∩ P1) (D ∩ P2) :=
      Finset.disjoint_union_left.mpr
        ⟨Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (by decide : Disjoint P0 P2),
         Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (by decide : Disjoint P1 P2)⟩
    have hd0123 : Disjoint (D ∩ P0 ∪ D ∩ P1 ∪ D ∩ P2) (D ∩ P3) :=
      Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr
          ⟨Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (by decide : Disjoint P0 P3),
           Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (by decide : Disjoint P1 P3)⟩,
         Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (by decide : Disjoint P2 P3)⟩
    conv_rhs => rw [← hsub]
    rw [Finset.card_union_of_disjoint hd0123, Finset.card_union_of_disjoint hd012,
      Finset.card_union_of_disjoint hd01]
  have h1 : 2 ≤ (D ∩ P1).card :=
    hpath_ge2 2 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hNb3 hNc4
  have h2 : 2 ≤ (D ∩ P2).card :=
    hpath_ge2 6 7 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hNb7 hNc8
  have h3 : 2 ≤ (D ∩ P3).card :=
    hpath_ge2 10 11 12 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hNb11 hNc12
  have hge3_of_not0_d : ∀ (a b c d : Fin 14),
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (∀ x : Fin 14, Theta555.Adj x a → x = 0 ∨ x = b) →
      (∀ x : Fin 14, Theta555.Adj x b → x = a ∨ x = c) →
      (0 : Fin 14) ∉ D → d ∈ D →
      3 ≤ (D ∩ ({a, b, c, d} : Finset (Fin 14))).card := by
    intro a b c d hab hac had hbc hbd hcd hNa hNb h0not hdD
    obtain ⟨u, huD, hua⟩ := hD a
    have hbD : b ∈ D := by
      rcases hNa u hua with rfl | rfl
      · exact (h0not huD).elim
      · exact huD
    obtain ⟨x, hxD, hxb⟩ := hD b
    have hx := hNb x hxb
    have hsub : ({x, b, d} : Finset (Fin 14)) ⊆ D ∩ {a, b, c, d} := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hxD, by rcases hx with rfl | rfl <;> simp⟩
      · exact Finset.mem_inter.mpr ⟨hbD, by simp⟩
      · exact Finset.mem_inter.mpr ⟨hdD, by simp⟩
    have hcard3 : ({x, b, d} : Finset (Fin 14)).card = 3 := by
      rcases hx with rfl | rfl
      · rw [Finset.card_insert_of_notMem (by simp [hab, had]), Finset.card_pair hbd]
      · rw [Finset.card_insert_of_notMem (by simp [hbc.symm, hcd]), Finset.card_pair hbd]
    calc 3 = ({x, b, d} : Finset (Fin 14)).card := hcard3.symm
      _ ≤ (D ∩ {a, b, c, d}).card := Finset.card_le_card hsub
  have hge3_of_not1_a : ∀ (a b c d : Fin 14),
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (∀ x : Fin 14, Theta555.Adj x d → x = c ∨ x = 1) →
      (∀ x : Fin 14, Theta555.Adj x c → x = b ∨ x = d) →
      (1 : Fin 14) ∉ D → a ∈ D →
      3 ≤ (D ∩ ({a, b, c, d} : Finset (Fin 14))).card := by
    intro a b c d hab hac had hbc hbd hcd hNd hNc h1not haD
    obtain ⟨u, huD, hud⟩ := hD d
    have hcD : c ∈ D := by
      rcases hNd u hud with rfl | rfl
      · exact huD
      · exact (h1not huD).elim
    obtain ⟨x, hxD, hxc⟩ := hD c
    have hx := hNc x hxc
    have hsub : ({a, c, x} : Finset (Fin 14)) ⊆ D ∩ {a, b, c, d} := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact Finset.mem_inter.mpr ⟨haD, by simp⟩
      · exact Finset.mem_inter.mpr ⟨hcD, by simp⟩
      · exact Finset.mem_inter.mpr ⟨hxD, by rcases hx with rfl | rfl <;> simp⟩
    have hcard3 : ({a, c, x} : Finset (Fin 14)).card = 3 := by
      rcases hx with rfl | rfl
      · rw [Finset.card_insert_of_notMem (by simp [hac, hab]), Finset.card_pair hbc.symm]
      · rw [Finset.card_insert_of_notMem (by simp [hac, had]), Finset.card_pair hcd]
    calc 3 = ({a, c, x} : Finset (Fin 14)).card := hcard3.symm
      _ ≤ (D ∩ {a, b, c, d}).card := Finset.card_le_card hsub
  by_cases h0 : (0 : Fin 14) ∈ D
  · by_cases h1in : (1 : Fin 14) ∈ D
    · have h01 : 2 ≤ (D ∩ P0).card := by
        have hsub : ({0, 1} : Finset (Fin 14)) ⊆ D ∩ P0 := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨h0, by simp [P0]⟩
          · exact Finset.mem_inter.mpr ⟨h1in, by simp [P0]⟩
        calc 2 = ({0, 1} : Finset (Fin 14)).card := (Finset.card_pair (by decide)).symm
          _ ≤ (D ∩ P0).card := Finset.card_le_card hsub
      omega
    · have h0card : 1 ≤ (D ∩ P0).card :=
        Finset.card_pos.mpr ⟨0, Finset.mem_inter.mpr ⟨h0, by simp [P0]⟩⟩
      obtain ⟨w, hwD, hw0⟩ := hD 0
      rcases hN0 w hw0 with rfl | rfl | rfl
      · have hP1 : 3 ≤ (D ∩ P1).card :=
          hge3_of_not1_a 2 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hNd5 hNc4 h1in hwD
        omega
      · have hP2 : 3 ≤ (D ∩ P2).card :=
          hge3_of_not1_a 6 7 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hNd9 hNc8 h1in hwD
        omega
      · have hP3 : 3 ≤ (D ∩ P3).card :=
          hge3_of_not1_a 10 11 12 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hNd13 hNc12 h1in hwD
        omega
  · by_cases h1in : (1 : Fin 14) ∈ D
    · have h1card : 1 ≤ (D ∩ P0).card :=
        Finset.card_pos.mpr ⟨1, Finset.mem_inter.mpr ⟨h1in, by simp [P0]⟩⟩
      obtain ⟨w, hwD, hw1⟩ := hD 1
      rcases hN1 w hw1 with rfl | rfl | rfl
      · have hP1 : 3 ≤ (D ∩ P1).card :=
          hge3_of_not0_d 2 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hNa2 hNb3 h0 hwD
        omega
      · have hP2 : 3 ≤ (D ∩ P2).card :=
          hge3_of_not0_d 6 7 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hNa6 hNb7 h0 hwD
        omega
      · have hP3 : 3 ≤ (D ∩ P3).card :=
          hge3_of_not0_d 10 11 12 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hNa10 hNb11 h0 hwD
        omega
    · have hmem_mid : ({3, 4, 7, 8, 11, 12} : Finset (Fin 14)) ⊆ D := by
        have h3D : (3 : Fin 14) ∈ D := by
          obtain ⟨u, huD, hu⟩ := hD 2; rcases hNa2 u hu with rfl | rfl; exact (h0 huD).elim; exact huD
        have h4D : (4 : Fin 14) ∈ D := by
          obtain ⟨u, huD, hu⟩ := hD 5; rcases hNd5 u hu with rfl | rfl; exact huD; exact (h1in huD).elim
        have h7D : (7 : Fin 14) ∈ D := by
          obtain ⟨u, huD, hu⟩ := hD 6; rcases hNa6 u hu with rfl | rfl; exact (h0 huD).elim; exact huD
        have h8D : (8 : Fin 14) ∈ D := by
          obtain ⟨u, huD, hu⟩ := hD 9; rcases hNd9 u hu with rfl | rfl; exact huD; exact (h1in huD).elim
        have h11D : (11 : Fin 14) ∈ D := by
          obtain ⟨u, huD, hu⟩ := hD 10; rcases hNa10 u hu with rfl | rfl; exact (h0 huD).elim; exact huD
        have h12D : (12 : Fin 14) ∈ D := by
          obtain ⟨u, huD, hu⟩ := hD 13; rcases hNd13 u hu with rfl | rfl; exact huD; exact (h1in huD).elim
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      obtain ⟨u, huD, hu0⟩ := hD 0
      obtain ⟨w, hwD, hw1⟩ := hD 1
      have hu := hN0 u hu0
      have hw := hN1 w hw1
      have hsub : insert u (insert w ({3, 4, 7, 8, 11, 12} : Finset (Fin 14))) ⊆ D := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact huD
        · rcases Finset.mem_insert.mp hz with rfl | hz
          · exact hwD
          · exact hmem_mid hz
      have hcard8 : (insert u (insert w ({3, 4, 7, 8, 11, 12} : Finset (Fin 14)))).card = 8 := by
        rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;> decide
      calc 8 = (insert u (insert w ({3, 4, 7, 8, 11, 12} : Finset (Fin 14)))).card := hcard8.symm
        _ ≤ D.card := Finset.card_le_card hsub

/-- **Counterexample to unreduced Henning–Yeo Theorem 2:**
`Theta555` is connected on 14 vertices with `δ = 2`, `Δ = 3`, `hyChargedCount = 0`,
and `totalDominationNumber ≥ 8`, so `2 * γ_t(Theta555) ≥ 16 > 14 = |V| + hyChargedCount`. -/
theorem henning_yeo_unreduced_counterexample :
    Theta555.Connected ∧
    (∀ v : Fin 14, 2 ≤ Theta555.degree v) ∧
    (∃ v : Fin 14, 3 ≤ Theta555.degree v) ∧
    ¬ (2 * totalDominationNumber Theta555 ≤
        Fintype.card (Fin 14) + hyChargedCount Theta555) := by
  refine ⟨Theta555_connected, Theta555_min_degree, Theta555_high_vertex, ?_⟩
  have h8 := Theta555_eight_le_totalDominationNumber
  have hc := Theta555_hyChargedCount_eq_zero
  simp only [Fintype.card_fin]
  omega

end Counterexample

/-! ## 3. Reduced Graphs, All-Zero Charged Count, and Low-Component Transfer -/

section ReducedAndTransfer

/-- A low component `C` of `G` is reduced if `|C| ≤ 5`, `|C| = 5` implies its two exterior
high neighbors coincide, and `|C| = 4` implies its exterior high neighbors coincide or are
adjacent. -/
def IsReducedLowComp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : (lowSubgraph G).ConnectedComponent) : Prop :=
  (lowCompVerts G C).card ≤ 5 ∧
  ((lowCompVerts G C).card = 5 → (lowCompExtNeighbors G C).card = 1) ∧
  ((lowCompVerts G C).card = 4 →
    (lowCompExtNeighbors G C).card = 1 ∨
      ∃ u ∈ lowCompExtNeighbors G C, ∃ v ∈ lowCompExtNeighbors G C, G.Adj u v)

/-- A graph `G` is Henning–Yeo reduced (`IsReducedLow G`) if every connected component of
`lowSubgraph G` is reduced (equivalently, `G` has no induced `P₆` with 4 internal deg-2
vertices). -/
def IsReducedLow {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ C : (lowSubgraph G).ConnectedComponent, IsReducedLowComp G C

lemma isReducedLow_of_card_le_three {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hle : ∀ C : (lowSubgraph G).ConnectedComponent, (lowCompVerts G C).card ≤ 3) :
    IsReducedLow G := by
  intro C
  have h := hle C
  exact ⟨by omega, fun h5 => by omega, fun h4 => by omega⟩

lemma isReducedLow_iso {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (e : G ≃g H) : IsReducedLow G ↔ IsReducedLow H := by
  have hcomp : ∀ C : (lowSubgraph G).ConnectedComponent,
      IsReducedLowComp G C ↔
        IsReducedLowComp H (connectedComponentEquivOfIso (lowSubgraphIso e) C) := by
    intro C
    unfold IsReducedLowComp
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
  constructor
  · intro hG C'
    let eC := connectedComponentEquivOfIso (lowSubgraphIso e)
    rw [← eC.apply_symm_apply C']
    exact (hcomp (eC.symm C')).mp (hG (eC.symm C'))
  · intro hH C
    exact (hcomp C).mpr (hH _)

/-- Unconditionally charged low component predicate: charges all `|C| ≡ 0 (mod 4)` components
(regardless of endpoint adjacency), in addition to `3`-paths and `1`-paths. -/
def IsChargedLowCompAllZero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : (lowSubgraph G).ConnectedComponent) : Prop :=
  (lowCompVerts G C).card % 4 = 3 ∨
  (lowCompVerts G C).card % 4 = 0 ∨
  (5 ≤ (lowCompVerts G C).card ∧ (lowCompVerts G C).card % 4 = 1 ∧
    (lowCompExtNeighbors G C).card = 1)

/-- The unconditional charged count `p₀^all + p₁ + p₃` (valid for ALL connected graphs
with `δ ≥ 2, Δ ≥ 3`, reduced or not). -/
noncomputable def hyChargedCountAllZero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  Nat.card {C : (lowSubgraph G).ConnectedComponent // IsChargedLowCompAllZero G C}

lemma hyChargedCountAllZero_eq_card_filter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    hyChargedCountAllZero G =
      by
        classical
        exact ((componentFinset (lowSubgraph G)).filter (IsChargedLowCompAllZero G)).card := by
  classical
  unfold hyChargedCountAllZero
  let _ : Fintype (lowSubgraph G).ConnectedComponent := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext C
  simp [mem_componentFinset]

lemma hyChargedCountAllZero_iso {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (e : G ≃g H) :
    hyChargedCountAllZero G = hyChargedCountAllZero H := by
  unfold hyChargedCountAllZero
  apply Nat.card_congr
  refine Equiv.subtypeEquiv (connectedComponentEquivOfIso (lowSubgraphIso e)) fun C => ?_
  unfold IsChargedLowCompAllZero
  rw [lowCompVerts_iso e C, lowCompExtNeighbors_iso e C, Finset.card_map, Finset.card_map]

lemma hyChargedCountAllZero_eq_hyChargedCount_of_reduced {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hred : IsReducedLow G) :
    hyChargedCountAllZero G = hyChargedCount G := by
  unfold hyChargedCountAllZero hyChargedCount
  apply Nat.card_congr
  refine Equiv.subtypeEquiv (Equiv.refl _) fun C => ?_
  have hpos := lowCompVerts_card_pos G C
  obtain ⟨hle5, _, h4⟩ := hred C
  unfold IsChargedLowCompAllZero IsChargedLowComp
  constructor
  · rintro (h3 | h0 | h1)
    · exact Or.inl h3
    · have hcard4 : (lowCompVerts G C).card = 4 := by omega
      exact Or.inr (Or.inl ⟨h0, h4 hcard4⟩)
    · exact Or.inr (Or.inr h1)
  · rintro (h3 | ⟨h0, _⟩ | h1)
    · exact Or.inl h3
    · exact Or.inr (Or.inl h0)
    · exact Or.inr (Or.inr h1)

/-- In a reduced graph with `hyChargedCount G = 0`, every low component has order `≤ 2`,
so no degree-2 vertex has two distinct degree-2 neighbors. -/
lemma no_low_triple_of_reduced_of_hyChargedCount_zero {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hred : IsReducedLow G) (hzero : hyChargedCount G = 0) :
    ∀ v : V, G.degree v = 2 →
      ∀ u w : V, G.Adj v u → G.Adj v w → G.degree u = 2 → G.degree w = 2 → u = w := by
  classical
  have hno_charged : ∀ C : (lowSubgraph G).ConnectedComponent, ¬ IsChargedLowComp G C := by
    intro C hC
    rw [hyChargedCount_eq_card_filter] at hzero
    have hpos : 0 < ((componentFinset (lowSubgraph G)).filter (IsChargedLowComp G)).card :=
      Finset.card_pos.mpr ⟨C, Finset.mem_filter.mpr ⟨mem_componentFinset _ C, hC⟩⟩
    omega
  have hcard_le2 : ∀ C : (lowSubgraph G).ConnectedComponent, (lowCompVerts G C).card ≤ 2 := by
    intro C
    have hpos := lowCompVerts_card_pos G C
    obtain ⟨hle5, h5, h4⟩ := hred C
    by_contra hgt
    have hge3 : 3 ≤ (lowCompVerts G C).card := by omega
    apply hno_charged C
    unfold IsChargedLowComp
    have hcases : (lowCompVerts G C).card = 3 ∨ (lowCompVerts G C).card = 4 ∨
        (lowCompVerts G C).card = 5 := by omega
    rcases hcases with h | h | h
    · left; omega
    · right; left; exact ⟨by omega, h4 h⟩
    · right; right; exact ⟨by omega, by omega, h5 h⟩
  intro v hv u w hvu hvw hu hw
  let C := (lowSubgraph G).connectedComponentMk ⟨v, hv⟩
  have hvC : v ∈ lowCompVerts G C := (mem_lowCompVerts G C v).mpr ⟨hv, rfl⟩
  have huC : u ∈ lowCompVerts G C := (mem_lowCompVerts G C u).mpr ⟨hu,
    (SimpleGraph.ConnectedComponent.eq.mpr (Adj.reachable (show (lowSubgraph G).Adj ⟨v, hv⟩ ⟨u, hu⟩ from hvu))).symm⟩
  have hwC : w ∈ lowCompVerts G C := (mem_lowCompVerts G C w).mpr ⟨hw,
    (SimpleGraph.ConnectedComponent.eq.mpr (Adj.reachable (show (lowSubgraph G).Adj ⟨v, hv⟩ ⟨w, hw⟩ from hvw))).symm⟩
  have hne_vu : v ≠ u := G.ne_of_adj hvu
  have hne_vw : v ≠ w := G.ne_of_adj hvw
  by_contra hne_uw
  have hsub : ({v, u, w} : Finset V) ⊆ lowCompVerts G C := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard3 : ({v, u, w} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hne_vu, hne_vw]), Finset.card_pair hne_uw]
  have := Finset.card_le_card hsub
  have := hcard_le2 C
  omega

/-- Local low-component transfer lemma:
Given an embedding `f : {v : V // v ∈ S} ↪ W` between graphs `G` and `G'` that preserves
degree-2/degree-≥3 status and adjacencies on `S`, and such that low vertices in `S` (resp.
`f '' S`) have all their neighbors inside `S` (resp. `f '' S`), every low component `C` of
`G` inside `S` transfers to a low component `C'` of `G'` inside `f '' S` with identical
vertex count, exterior high neighbor count/adjacency, `IsChargedLowComp`, `IsReducedLowComp`,
and `IsChargedLowCompAllZero` truth values. -/
lemma lowComp_transfer_count {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {G' : SimpleGraph W} [DecidableRel G'.Adj]
    (S : Finset V) (f : {v : V // v ∈ S} ↪ W)
    (hdeg2 : ∀ x : {v : V // v ∈ S}, G.degree x.1 = 2 ↔ G'.degree (f x) = 2)
    (hdeg3 : ∀ x : {v : V // v ∈ S}, 3 ≤ G.degree x.1 ↔ 3 ≤ G'.degree (f x))
    (hadj : ∀ x y : {v : V // v ∈ S}, G'.Adj (f x) (f y) ↔ G.Adj x.1 y.1)
    (hclosedG : ∀ x : {v : V // v ∈ S}, G.degree x.1 = 2 → ∀ u : V, G.Adj x.1 u → u ∈ S)
    (hclosedG' : ∀ x : {v : V // v ∈ S}, G'.degree (f x) = 2 → ∀ w : W, G'.Adj (f x) w →
      ∃ y : {v : V // v ∈ S}, f y = w) :
    (∀ C' : (lowSubgraph G').ConnectedComponent,
      (∃ x : {v : V // v ∈ S}, f x ∈ lowCompVerts G' C') →
      ∃ C : (lowSubgraph G).ConnectedComponent,
        (∀ z ∈ lowCompVerts G C, z ∈ S) ∧
        (lowCompVerts G' C').card = (lowCompVerts G C).card ∧
        (IsChargedLowComp G' C' ↔ IsChargedLowComp G C) ∧
        (IsReducedLowComp G' C' ↔ IsReducedLowComp G C) ∧
        (IsChargedLowCompAllZero G' C' ↔ IsChargedLowCompAllZero G C)) ∧
    (by
      classical
      exact ((componentFinset (lowSubgraph G')).filter fun C' =>
        (∃ x : {v : V // v ∈ S}, f x ∈ lowCompVerts G' C') ∧ IsChargedLowComp G' C').card =
      ((componentFinset (lowSubgraph G)).filter fun C =>
        (∃ v ∈ lowCompVerts G C, v ∈ S) ∧ IsChargedLowComp G C).card) ∧
    (by
      classical
      exact ((componentFinset (lowSubgraph G')).filter fun C' =>
        (∃ x : {v : V // v ∈ S}, f x ∈ lowCompVerts G' C') ∧ IsChargedLowCompAllZero G' C').card =
      ((componentFinset (lowSubgraph G)).filter fun C =>
        (∃ v ∈ lowCompVerts G C, v ∈ S) ∧ IsChargedLowCompAllZero G C).card) := by
  classical
  have hwalkG : ∀ {a b : {v : V | G.degree v = 2}} (q : (lowSubgraph G).Walk a b),
      a.1 ∈ S → b.1 ∈ S := by
    intro a b q
    induction q with
    | nil => exact id
    | @cons x y z hxy _ ih =>
      intro hx
      exact ih (hclosedG ⟨x.1, hx⟩ x.2 y.1 hxy)
  have hwalkG' : ∀ {a b : {w : W | G'.degree w = 2}} (q : (lowSubgraph G').Walk a b),
      (∃ x : {v : V // v ∈ S}, f x = a.1) → ∃ y : {v : V // v ∈ S}, f y = b.1 := by
    intro a b q
    induction q with
    | nil => exact id
    | @cons x y z hxy _ ih =>
      rintro ⟨x₀, hx₀⟩
      have hx₀deg : G'.degree (f x₀) = 2 := by rw [hx₀]; exact x.2
      have hxy' : G'.Adj (f x₀) y.1 := by rw [hx₀]; exact hxy
      exact ih (hclosedG' x₀ hx₀deg y.1 hxy')
  have hreach_to : ∀ (x y : {v : V // v ∈ S}) (hx : G.degree x.1 = 2) (hy : G.degree y.1 = 2),
      (lowSubgraph G).Reachable ⟨x.1, hx⟩ ⟨y.1, hy⟩ →
      (lowSubgraph G').Reachable ⟨f x, (hdeg2 x).mp hx⟩ ⟨f y, (hdeg2 y).mp hy⟩ := by
    intro x y hx hy hr
    obtain ⟨q⟩ := hr
    suffices ∀ {a b : {v : V | G.degree v = 2}} (w : (lowSubgraph G).Walk a b)
        (ha : a.1 ∈ S) (hb : b.1 ∈ S),
        (lowSubgraph G').Reachable
          ⟨f ⟨a.1, ha⟩, (hdeg2 ⟨a.1, ha⟩).mp a.2⟩
          ⟨f ⟨b.1, hb⟩, (hdeg2 ⟨b.1, hb⟩).mp b.2⟩ by
      exact this q x.2 y.2
    intro a b w
    induction w with
    | nil => intro ha hb; exact Reachable.refl _
    | @cons u v z huv _ ih =>
      intro hu hz
      have hv : v.1 ∈ S := hclosedG ⟨u.1, hu⟩ u.2 v.1 huv
      have hadj' : (lowSubgraph G').Adj
          ⟨f ⟨u.1, hu⟩, (hdeg2 ⟨u.1, hu⟩).mp u.2⟩
          ⟨f ⟨v.1, hv⟩, (hdeg2 ⟨v.1, hv⟩).mp v.2⟩ := (hadj ⟨u.1, hu⟩ ⟨v.1, hv⟩).mpr huv
      exact (Adj.reachable hadj').trans (ih hv hz)
  have hreach_from : ∀ (x y : {v : V // v ∈ S}) (hx : G.degree x.1 = 2) (hy : G.degree y.1 = 2),
      (lowSubgraph G').Reachable ⟨f x, (hdeg2 x).mp hx⟩ ⟨f y, (hdeg2 y).mp hy⟩ →
      (lowSubgraph G).Reachable ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
    intro x y hx hy hr
    obtain ⟨q⟩ := hr
    suffices ∀ {a b : {w : W | G'.degree w = 2}} (w : (lowSubgraph G').Walk a b)
        (xa : {v : V // v ∈ S}) (hxa : f xa = a.1)
        (xb : {v : V // v ∈ S}) (hxb : f xb = b.1),
        (lowSubgraph G).Reachable
          ⟨xa.1, (hdeg2 xa).mpr (hxa.symm ▸ a.2)⟩
          ⟨xb.1, (hdeg2 xb).mpr (hxb.symm ▸ b.2)⟩ by
      exact this q x rfl y rfl
    intro a b w
    induction w with
    | nil =>
      intro xa hxa xb hxb
      have heq : xa = xb := f.injective (hxa.trans hxb.symm)
      subst heq
      exact Reachable.refl _
    | @cons u v z huv _ ih =>
      intro xu hxu xz hxz
      have hxu_deg : G'.degree (f xu) = 2 := by rw [hxu]; exact u.2
      obtain ⟨xv, hxv⟩ := hclosedG' xu hxu_deg v.1 (by rw [hxu]; exact huv)
      have huvG : G.Adj xu.1 xv.1 := (hadj xu xv).mp (by rw [hxu, hxv]; exact huv)
      have hadjG : (lowSubgraph G).Adj
          ⟨xu.1, (hdeg2 xu).mpr (hxu.symm ▸ u.2)⟩
          ⟨xv.1, (hdeg2 xv).mpr (hxv.symm ▸ v.2)⟩ := huvG
      exact (Adj.reachable hadjG).trans (ih xv hxv xz hxz)
  have hpair : ∀ (x : {v : V // v ∈ S}) (hx : G.degree x.1 = 2),
      let C := (lowSubgraph G).connectedComponentMk ⟨x.1, hx⟩
      let C' := (lowSubgraph G').connectedComponentMk ⟨f x, (hdeg2 x).mp hx⟩
      (∀ z ∈ lowCompVerts G C, z ∈ S) ∧
      (lowCompVerts G' C').card = (lowCompVerts G C).card ∧
      (IsChargedLowComp G' C' ↔ IsChargedLowComp G C) ∧
      (IsReducedLowComp G' C' ↔ IsReducedLowComp G C) ∧
      (IsChargedLowCompAllZero G' C' ↔ IsChargedLowCompAllZero G C) := by
    intro x hx C C'
    have hC_sub : ∀ z ∈ lowCompVerts G C, z ∈ S := by
      intro z hz
      obtain ⟨hzdeg, hzc⟩ := (mem_lowCompVerts G C z).mp hz
      obtain ⟨q⟩ := SimpleGraph.ConnectedComponent.exact hzc.symm
      exact hwalkG q x.2
    have hverts_eq : lowCompVerts G' C' =
        (Finset.univ.filter fun y : {v : V // v ∈ S} => y.1 ∈ lowCompVerts G C).map f := by
      ext w
      rw [mem_lowCompVerts, Finset.mem_map]
      constructor
      · rintro ⟨hwdeg, hwc⟩
        obtain ⟨q⟩ := SimpleGraph.ConnectedComponent.exact hwc.symm
        obtain ⟨y, hy⟩ := hwalkG' q ⟨x, rfl⟩
        have hydeg : G.degree y.1 = 2 := (hdeg2 y).mpr (hy.symm ▸ hwdeg)
        refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, (mem_lowCompVerts G C y.1).mpr ⟨hydeg, ?_⟩⟩, hy⟩
        apply SimpleGraph.ConnectedComponent.eq.mpr
        apply (hreach_from x y hx hydeg _).symm
        have hr' : (lowSubgraph G').Reachable ⟨f x, (hdeg2 x).mp hx⟩ ⟨w, hwdeg⟩ :=
          SimpleGraph.ConnectedComponent.exact hwc.symm
        convert hr' using 1
        exact Subtype.ext hy
      · rintro ⟨y, hy, rfl⟩
        have hyC := (Finset.mem_filter.mp hy).2
        obtain ⟨hydeg, hyc⟩ := (mem_lowCompVerts G C y.1).mp hyC
        refine ⟨(hdeg2 y).mp hydeg, ?_⟩
        apply SimpleGraph.ConnectedComponent.eq.mpr
        exact (hreach_to x y hx hydeg (SimpleGraph.ConnectedComponent.exact hyc.symm)).symm
    have hverts_G_eq : lowCompVerts G C =
        (Finset.univ.filter fun y : {v : V // v ∈ S} => y.1 ∈ lowCompVerts G C).map
          ⟨Subtype.val, Subtype.val_injective⟩ := by
      ext z
      rw [Finset.mem_map]
      constructor
      · intro hz
        exact ⟨⟨z, hC_sub z hz⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact (Finset.mem_filter.mp hy).2
    have hverts_card : (lowCompVerts G' C').card = (lowCompVerts G C).card := by
      calc (lowCompVerts G' C').card
          = (Finset.univ.filter fun y : {v : V // v ∈ S} => y.1 ∈ lowCompVerts G C).card := by
            rw [hverts_eq, Finset.card_map]
        _ = (lowCompVerts G C).card := by
            conv_rhs => rw [hverts_G_eq]
            rw [Finset.card_map]
    have hext_sub : ∀ u ∈ lowCompExtNeighbors G C, u ∈ S := by
      intro u hu
      obtain ⟨_, z, hzC, hzu⟩ := (mem_lowCompExtNeighbors G C u).mp hu
      exact hclosedG ⟨z, hC_sub z hzC⟩ (lowCompVerts_degree_eq_two hzC) u hzu
    have hext_eq : lowCompExtNeighbors G' C' =
        (Finset.univ.filter fun y : {v : V // v ∈ S} => y.1 ∈ lowCompExtNeighbors G C).map f := by
      ext w
      rw [mem_lowCompExtNeighbors, Finset.mem_map]
      constructor
      · rintro ⟨hwhi, z', hz'C', hz'w⟩
        rw [hverts_eq] at hz'C'
        obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hz'C'
        have hzC := (Finset.mem_filter.mp hz).2
        have hzdeg' : G'.degree (f z) = 2 := (hdeg2 z).mp (lowCompVerts_degree_eq_two hzC)
        obtain ⟨y, rfl⟩ := hclosedG' z hzdeg' w hz'w
        refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y,
          (mem_lowCompExtNeighbors G C y.1).mpr ⟨(hdeg3 y).mpr hwhi, z.1, hzC,
            (hadj z y).mp hz'w⟩⟩, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        have hyext := (Finset.mem_filter.mp hy).2
        obtain ⟨hyhi, z, hzC, hzy⟩ := (mem_lowCompExtNeighbors G C y.1).mp hyext
        refine ⟨(hdeg3 y).mp hyhi, f ⟨z, hC_sub z hzC⟩, ?_, (hadj ⟨z, hC_sub z hzC⟩ y).mpr hzy⟩
        rw [hverts_eq]
        exact Finset.mem_map.mpr ⟨⟨z, hC_sub z hzC⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzC⟩, rfl⟩
    have hext_G_eq : lowCompExtNeighbors G C =
        (Finset.univ.filter fun y : {v : V // v ∈ S} => y.1 ∈ lowCompExtNeighbors G C).map
          ⟨Subtype.val, Subtype.val_injective⟩ := by
      ext u
      rw [Finset.mem_map]
      constructor
      · intro hu
        exact ⟨⟨u, hext_sub u hu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact (Finset.mem_filter.mp hy).2
    have hext_card : (lowCompExtNeighbors G' C').card = (lowCompExtNeighbors G C).card := by
      calc (lowCompExtNeighbors G' C').card
          = (Finset.univ.filter fun y : {v : V // v ∈ S} => y.1 ∈ lowCompExtNeighbors G C).card := by
            rw [hext_eq, Finset.card_map]
        _ = (lowCompExtNeighbors G C).card := by
            conv_rhs => rw [hext_G_eq]
            rw [Finset.card_map]
    have hext_adj : (∃ a ∈ lowCompExtNeighbors G' C', ∃ b ∈ lowCompExtNeighbors G' C', G'.Adj a b) ↔
        (∃ a ∈ lowCompExtNeighbors G C, ∃ b ∈ lowCompExtNeighbors G C, G.Adj a b) := by
      rw [hext_eq]
      constructor
      · rintro ⟨a', ha', b', hb', hab'⟩
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp ha'
        obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hb'
        exact ⟨a.1, (Finset.mem_filter.mp ha).2, b.1, (Finset.mem_filter.mp hb).2,
          (hadj a b).mp hab'⟩
      · rintro ⟨a, ha, b, hb, hab⟩
        exact ⟨f ⟨a, hext_sub a ha⟩,
          Finset.mem_map.mpr ⟨⟨a, hext_sub a ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩,
          f ⟨b, hext_sub b hb⟩,
          Finset.mem_map.mpr ⟨⟨b, hext_sub b hb⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩,
          (hadj ⟨a, hext_sub a ha⟩ ⟨b, hext_sub b hb⟩).mpr hab⟩
    refine ⟨hC_sub, hverts_card, ?_, ?_, ?_⟩
    · unfold IsChargedLowComp; rw [hverts_card, hext_card, hext_adj]
    · unfold IsReducedLowComp; rw [hverts_card, hext_card, hext_adj]
    · unfold IsChargedLowCompAllZero; rw [hverts_card, hext_card]
  have hpart1 : ∀ C' : (lowSubgraph G').ConnectedComponent,
      (∃ x : {v : V // v ∈ S}, f x ∈ lowCompVerts G' C') →
      ∃ C : (lowSubgraph G).ConnectedComponent,
        (∀ z ∈ lowCompVerts G C, z ∈ S) ∧
        (lowCompVerts G' C').card = (lowCompVerts G C).card ∧
        (IsChargedLowComp G' C' ↔ IsChargedLowComp G C) ∧
        (IsReducedLowComp G' C' ↔ IsReducedLowComp G C) ∧
        (IsChargedLowCompAllZero G' C' ↔ IsChargedLowCompAllZero G C) := by
    rintro C' ⟨x, hxC'⟩
    obtain ⟨hxdeg', hxc'⟩ := (mem_lowCompVerts G' C' (f x)).mp hxC'
    have hxdeg : G.degree x.1 = 2 := (hdeg2 x).mpr hxdeg'
    have hC'eq : C' = (lowSubgraph G').connectedComponentMk ⟨f x, (hdeg2 x).mp hxdeg⟩ := hxc'.symm
    rw [hC'eq]
    exact ⟨(lowSubgraph G).connectedComponentMk ⟨x.1, hxdeg⟩, hpair x hxdeg⟩
  have hbij : ∀ (P : (lowSubgraph G).ConnectedComponent → Prop)
      (P' : (lowSubgraph G').ConnectedComponent → Prop),
      (∀ (x : {v : V // v ∈ S}) (hx : G.degree x.1 = 2),
        P' ((lowSubgraph G').connectedComponentMk ⟨f x, (hdeg2 x).mp hx⟩) ↔
          P ((lowSubgraph G).connectedComponentMk ⟨x.1, hx⟩)) →
      ((componentFinset (lowSubgraph G')).filter fun C' =>
        (∃ x : {v : V // v ∈ S}, f x ∈ lowCompVerts G' C') ∧ P' C').card =
      ((componentFinset (lowSubgraph G)).filter fun C =>
        (∃ v ∈ lowCompVerts G C, v ∈ S) ∧ P C).card := by
    intro P P' hP
    apply Finset.card_bij
      (fun C' hC' =>
        let h := (Finset.mem_filter.mp hC').2.1
        let x := h.choose
        let hxdeg' := ((mem_lowCompVerts G' C' (f x)).mp h.choose_spec).1
        (lowSubgraph G).connectedComponentMk ⟨x.1, (hdeg2 x).mpr hxdeg'⟩)
    · intro C' hC'
      have h := (Finset.mem_filter.mp hC').2
      let x := h.1.choose
      have hxC' : f x ∈ lowCompVerts G' C' := h.1.choose_spec
      obtain ⟨hxdeg', hxc'⟩ := (mem_lowCompVerts G' C' (f x)).mp hxC'
      have hxdeg : G.degree x.1 = 2 := (hdeg2 x).mpr hxdeg'
      refine Finset.mem_filter.mpr ⟨mem_componentFinset _ _, ?_, ?_⟩
      · exact ⟨x.1, (mem_lowCompVerts G _ x.1).mpr ⟨hxdeg, rfl⟩, x.2⟩
      · rw [← hP x hxdeg]
        convert h.2 using 1
    · intro C₁' h₁ C₂' h₂ heq
      have h1 := (Finset.mem_filter.mp h₁).2.1
      have h2 := (Finset.mem_filter.mp h₂).2.1
      let x₁ := h1.choose
      let x₂ := h2.choose
      obtain ⟨hx1deg', hx1c'⟩ := (mem_lowCompVerts G' C₁' (f x₁)).mp h1.choose_spec
      obtain ⟨hx2deg', hx2c'⟩ := (mem_lowCompVerts G' C₂' (f x₂)).mp h2.choose_spec
      have hr : (lowSubgraph G).Reachable ⟨x₁.1, (hdeg2 x₁).mpr hx1deg'⟩
          ⟨x₂.1, (hdeg2 x₂).mpr hx2deg'⟩ :=
        SimpleGraph.ConnectedComponent.exact heq
      have hr' := hreach_to x₁ x₂ ((hdeg2 x₁).mpr hx1deg') ((hdeg2 x₂).mpr hx2deg') hr
      rw [← hx1c', ← hx2c']
      exact SimpleGraph.ConnectedComponent.eq.mpr hr'
    · intro C hC
      have h := (Finset.mem_filter.mp hC).2
      obtain ⟨v, hvC, hvS⟩ := h.1
      obtain ⟨hvdeg, hvc⟩ := (mem_lowCompVerts G C v).mp hvC
      let x : {u : V // u ∈ S} := ⟨v, hvS⟩
      let C' := (lowSubgraph G').connectedComponentMk ⟨f x, (hdeg2 x).mp hvdeg⟩
      have hC'mem : C' ∈ (componentFinset (lowSubgraph G')).filter fun K =>
          (∃ y : {u : V // u ∈ S}, f y ∈ lowCompVerts G' K) ∧ P' K := by
        refine Finset.mem_filter.mpr ⟨mem_componentFinset _ C', ?_, ?_⟩
        · exact ⟨x, (mem_lowCompVerts G' C' (f x)).mpr ⟨(hdeg2 x).mp hvdeg, rfl⟩⟩
        · rw [hP x hvdeg, hvc]; exact h.2
      refine ⟨C', hC'mem, ?_⟩
      dsimp only
      have hex := (Finset.mem_filter.mp hC'mem).2.1
      let y := hex.choose
      obtain ⟨hydeg', hyc'⟩ := (mem_lowCompVerts G' C' (f y)).mp hex.choose_spec
      have hr' : (lowSubgraph G').Reachable ⟨f y, hydeg'⟩ ⟨f x, (hdeg2 x).mp hvdeg⟩ :=
        SimpleGraph.ConnectedComponent.exact hyc'
      have hr := hreach_from y x ((hdeg2 y).mpr hydeg') hvdeg hr'
      rw [← hvc]
      exact SimpleGraph.ConnectedComponent.eq.mpr hr
  refine ⟨hpart1, ?_, ?_⟩
  · exact hbij (IsChargedLowComp G) (IsChargedLowComp G') fun x hx => (hpair x hx).2.2.1
  · exact hbij (IsChargedLowCompAllZero G) (IsChargedLowCompAllZero G') fun x hx =>
      (hpair x hx).2.2.2.2

end ReducedAndTransfer

/-! ## 4. Elementary 4-Path Contraction and Reduction Lemmas -/

section Contract4

lemma isChargedLowComp_iff_card_eq_three {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {C : (lowSubgraph G).ConnectedComponent}
    (hle3 : (lowCompVerts G C).card ≤ 3) :
    IsChargedLowComp G C ↔ (lowCompVerts G C).card = 3 := by
  have hpos := lowCompVerts_card_pos G C
  unfold IsChargedLowComp
  constructor
  · rintro (h3 | ⟨h0, _⟩ | ⟨h5, _, _⟩) <;> omega
  · intro h3; left; omega

lemma card_le_three_of_reduced_no_p0_p1 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hred : IsReducedLow G)
    (hno4 : ∀ C : (lowSubgraph G).ConnectedComponent, (lowCompVerts G C).card ≠ 4)
    (hno5 : ∀ C : (lowSubgraph G).ConnectedComponent, (lowCompVerts G C).card ≠ 5) :
    ∀ C : (lowSubgraph G).ConnectedComponent, (lowCompVerts G C).card ≤ 3 := by
  intro C
  have hle5 := (hred C).1
  have h4 := hno4 C
  have h5 := hno5 C
  omega

/-- Delete four vertices `P4 = {x₀, x₁, x₂, x₃}` from `G` and add the edge `a - b`
between two distinct nonadjacent vertices `a, b ∉ P4`. -/
def contract4Graph {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (x₀ x₁ x₂ x₃ a b : V) :
    SimpleGraph {v : V // v ∉ ({x₀, x₁, x₂, x₃} : Finset V)} where
  Adj u v := u ≠ v ∧ (G.Adj u.1 v.1 ∨ (u.1 = a ∧ v.1 = b) ∨ (u.1 = b ∧ v.1 = a))
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, by
    rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨h2, h1⟩)
    · exact Or.inr (Or.inl ⟨h2, h1⟩)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

instance instDecidableRelContract4Graph {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x₀ x₁ x₂ x₃ a b : V) :
    DecidableRel (contract4Graph G x₀ x₁ x₂ x₃ a b).Adj := fun u v => by
  unfold contract4Graph
  dsimp
  infer_instance

/-- Fundamental properties of contracting a degree-2 `P₄` (`x₀-x₁-x₂-x₃`) with distinct
nonadjacent external neighbors `a, b` into the edge `a - b`. -/
lemma contract4Graph_props {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hmin : ∀ v : V, 2 ≤ G.degree v)
    {x₀ x₁ x₂ x₃ a b : V}
    (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h03 : x₀ ≠ x₃)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (ha_not : a ∉ ({x₀, x₁, x₂, x₃} : Finset V))
    (hb_not : b ∉ ({x₀, x₁, x₂, x₃} : Finset V))
    (hab : a ≠ b) (hnotadj : ¬ G.Adj a b)
    (hN0 : G.neighborFinset x₀ = {a, x₁})
    (hN1 : G.neighborFinset x₁ = {x₀, x₂})
    (hN2 : G.neighborFinset x₂ = {x₁, x₃})
    (hN3 : G.neighborFinset x₃ = {x₂, b}) :
    let P4 : Finset V := {x₀, x₁, x₂, x₃}
    let G' := contract4Graph G x₀ x₁ x₂ x₃ a b
    Fintype.card {v : V // v ∉ P4} + 4 = Fintype.card V ∧
    G'.Connected ∧
    (∀ y : {v : V // v ∉ P4}, G'.degree y = G.degree y.1) ∧
    totalDominationNumber G ≤ totalDominationNumber G' + 2 := by
  intro P4 G'
  have hP4card : P4.card = 4 := by
    dsimp [P4]
    rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
      Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_pair h23]
  have hcard : Fintype.card {v : V // v ∉ P4} + 4 = Fintype.card V := by
    have h1 := Fintype.card_subtype_compl (p := fun v : V => v ∈ P4)
    have h2 : Fintype.card {v : V // v ∈ P4} = 4 := by
      rw [Fintype.card_coe, hP4card]
    have h3 : P4.card ≤ Fintype.card V := Finset.card_le_univ P4
    omega
  have ha0 : G.Adj x₀ a := (SimpleGraph.mem_neighborFinset G x₀ a).mp (by rw [hN0]; simp)
  have h01a : G.Adj x₀ x₁ := (SimpleGraph.mem_neighborFinset G x₀ x₁).mp (by rw [hN0]; simp)
  have h12a : G.Adj x₁ x₂ := (SimpleGraph.mem_neighborFinset G x₁ x₂).mp (by rw [hN1]; simp)
  have h23a : G.Adj x₂ x₃ := (SimpleGraph.mem_neighborFinset G x₂ x₃).mp (by rw [hN2]; simp)
  have hb3 : G.Adj x₃ b := (SimpleGraph.mem_neighborFinset G x₃ b).mp (by rw [hN3]; simp)
  have hadj_x0 : ∀ w : V, G.Adj x₀ w ↔ w = a ∨ w = x₁ := fun w => by
    rw [← SimpleGraph.mem_neighborFinset, hN0]; simp
  have hadj_x1 : ∀ w : V, G.Adj x₁ w ↔ w = x₀ ∨ w = x₂ := fun w => by
    rw [← SimpleGraph.mem_neighborFinset, hN1]; simp
  have hadj_x2 : ∀ w : V, G.Adj x₂ w ↔ w = x₁ ∨ w = x₃ := fun w => by
    rw [← SimpleGraph.mem_neighborFinset, hN2]; simp
  have hadj_x3 : ∀ w : V, G.Adj x₃ w ↔ w = x₂ ∨ w = b := fun w => by
    rw [← SimpleGraph.mem_neighborFinset, hN3]; simp
  have ha_ne : a ≠ x₀ ∧ a ≠ x₁ ∧ a ≠ x₂ ∧ a ≠ x₃ := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha_not
    exact ⟨ha_not.1, ha_not.2.1, ha_not.2.2.1, ha_not.2.2.2⟩
  have hb_ne : b ≠ x₀ ∧ b ≠ x₁ ∧ b ≠ x₂ ∧ b ≠ x₃ := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb_not
    exact ⟨hb_not.1, hb_not.2.1, hb_not.2.2.1, hb_not.2.2.2⟩
  -- Degree preservation
  have hdeg : ∀ y : {v : V // v ∉ P4}, G'.degree y = G.degree y.1 := by
    intro y
    have hy_ne : y.1 ≠ x₀ ∧ y.1 ≠ x₁ ∧ y.1 ≠ x₂ ∧ y.1 ≠ x₃ := by
      have hy := y.2
      simp only [P4, Finset.mem_insert, Finset.mem_singleton, not_or] at hy
      exact ⟨hy.1, hy.2.1, hy.2.2.1, hy.2.2.2⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    by_cases hya : y.1 = a
    · have heq : (G'.neighborFinset y).map ⟨Subtype.val, Subtype.val_injective⟩ =
          (G.neighborFinset y.1).erase x₀ ∪ {b} := by
        ext w
        rw [Finset.mem_map, Finset.mem_union, Finset.mem_erase, SimpleGraph.mem_neighborFinset,
          Finset.mem_singleton]
        constructor
        · rintro ⟨z, hz, rfl⟩
          have hzadj := (SimpleGraph.mem_neighborFinset G' y z).mp hz
          have hz_not : z.1 ∉ P4 := z.2
          have hz_ne0 : z.1 ≠ x₀ := fun h => hz_not (by rw [h]; simp [P4])
          rcases hzadj.2 with hG | ⟨_, hzb⟩ | ⟨hyb, _⟩
          · exact Or.inl ⟨hz_ne0, hG⟩
          · exact Or.inr hzb
          · exact (hab (hya.symm.trans hyb)).elim
        · rintro (⟨hw0, hGw⟩ | hwb)
          · have hw_not : w ∉ P4 := by
              intro hwP
              simp only [P4, Finset.mem_insert, Finset.mem_singleton] at hwP
              rcases hwP with rfl | rfl | rfl | rfl
              · exact hw0 rfl
              · rcases (hadj_x1 y.1).mp hGw.symm with h | h
                · exact hy_ne.1 h
                · exact hy_ne.2.2.1 h
              · rcases (hadj_x2 y.1).mp hGw.symm with h | h
                · exact hy_ne.2.1 h
                · exact hy_ne.2.2.2 h
              · rcases (hadj_x3 y.1).mp hGw.symm with h | h
                · exact hy_ne.2.2.1 h
                · exact hab (hya.symm.trans h)
            refine ⟨⟨w, hw_not⟩, (SimpleGraph.mem_neighborFinset G' y ⟨w, hw_not⟩).mpr ?_, rfl⟩
            exact ⟨fun h => G.loopless.irrefl y.1 (congrArg Subtype.val h ▸ hGw), Or.inl hGw⟩
          · rw [hwb]
            refine ⟨⟨b, hb_not⟩, (SimpleGraph.mem_neighborFinset G' y ⟨b, hb_not⟩).mpr ?_, rfl⟩
            exact ⟨fun h => hab (hya.symm.trans (congrArg Subtype.val h)), Or.inr (Or.inl ⟨hya, rfl⟩)⟩
      have hx0_mem : x₀ ∈ G.neighborFinset y.1 := by
        rw [SimpleGraph.mem_neighborFinset, hya]; exact ha0.symm
      have hb_not_mem : b ∉ (G.neighborFinset y.1).erase x₀ := by
        intro hmem
        have := (SimpleGraph.mem_neighborFinset G y.1 b).mp (Finset.mem_of_mem_erase hmem)
        rw [hya] at this; exact hnotadj this
      calc (G'.neighborFinset y).card
          = ((G'.neighborFinset y).map ⟨Subtype.val, Subtype.val_injective⟩).card :=
            (Finset.card_map _).symm
        _ = ((G.neighborFinset y.1).erase x₀ ∪ {b}).card := by rw [heq]
        _ = ((G.neighborFinset y.1).erase x₀).card + 1 := by
            rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hb_not_mem),
              Finset.card_singleton]
        _ = (G.neighborFinset y.1).card := by
            have := Finset.card_erase_add_one hx0_mem
            omega
    · by_cases hyb : y.1 = b
      · have heq : (G'.neighborFinset y).map ⟨Subtype.val, Subtype.val_injective⟩ =
            (G.neighborFinset y.1).erase x₃ ∪ {a} := by
          ext w
          rw [Finset.mem_map, Finset.mem_union, Finset.mem_erase, SimpleGraph.mem_neighborFinset,
            Finset.mem_singleton]
          constructor
          · rintro ⟨z, hz, rfl⟩
            have hzadj := (SimpleGraph.mem_neighborFinset G' y z).mp hz
            have hz_not : z.1 ∉ P4 := z.2
            have hz_ne3 : z.1 ≠ x₃ := fun h => hz_not (by rw [h]; simp [P4])
            rcases hzadj.2 with hG | ⟨hya', _⟩ | ⟨_, hza⟩
            · exact Or.inl ⟨hz_ne3, hG⟩
            · exact (hya hya').elim
            · exact Or.inr hza
          · rintro (⟨hw3, hGw⟩ | hwa)
            · have hw_not : w ∉ P4 := by
                intro hwP
                simp only [P4, Finset.mem_insert, Finset.mem_singleton] at hwP
                rcases hwP with rfl | rfl | rfl | rfl
                · rcases (hadj_x0 y.1).mp hGw.symm with h | h
                  · exact hya h
                  · exact hy_ne.2.1 h
                · rcases (hadj_x1 y.1).mp hGw.symm with h | h
                  · exact hy_ne.1 h
                  · exact hy_ne.2.2.1 h
                · rcases (hadj_x2 y.1).mp hGw.symm with h | h
                  · exact hy_ne.2.1 h
                  · exact hy_ne.2.2.2 h
                · exact hw3 rfl
              refine ⟨⟨w, hw_not⟩, (SimpleGraph.mem_neighborFinset G' y ⟨w, hw_not⟩).mpr ?_, rfl⟩
              exact ⟨fun h => G.loopless.irrefl y.1 (congrArg Subtype.val h ▸ hGw), Or.inl hGw⟩
            · rw [hwa]
              refine ⟨⟨a, ha_not⟩, (SimpleGraph.mem_neighborFinset G' y ⟨a, ha_not⟩).mpr ?_, rfl⟩
              exact ⟨fun h => hab.symm (hyb.symm.trans (congrArg Subtype.val h)), Or.inr (Or.inr ⟨hyb, rfl⟩)⟩
        have hx3_mem : x₃ ∈ G.neighborFinset y.1 := by
          rw [SimpleGraph.mem_neighborFinset, hyb]; exact hb3.symm
        have ha_not_mem : a ∉ (G.neighborFinset y.1).erase x₃ := by
          intro hmem
          have := (SimpleGraph.mem_neighborFinset G y.1 a).mp (Finset.mem_of_mem_erase hmem)
          rw [hyb] at this; exact hnotadj this.symm
        calc (G'.neighborFinset y).card
            = ((G'.neighborFinset y).map ⟨Subtype.val, Subtype.val_injective⟩).card :=
              (Finset.card_map _).symm
          _ = ((G.neighborFinset y.1).erase x₃ ∪ {a}).card := by rw [heq]
          _ = ((G.neighborFinset y.1).erase x₃).card + 1 := by
              rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr ha_not_mem),
                Finset.card_singleton]
          _ = (G.neighborFinset y.1).card := by
              have := Finset.card_erase_add_one hx3_mem
              omega
      · have heq : (G'.neighborFinset y).map ⟨Subtype.val, Subtype.val_injective⟩ =
            G.neighborFinset y.1 := by
          ext w
          rw [Finset.mem_map, SimpleGraph.mem_neighborFinset]
          constructor
          · rintro ⟨z, hz, rfl⟩
            have hzadj := (SimpleGraph.mem_neighborFinset G' y z).mp hz
            rcases hzadj.2 with hG | ⟨h, _⟩ | ⟨h, _⟩
            · exact hG
            · exact (hya h).elim
            · exact (hyb h).elim
          · intro hGw
            have hw_not : w ∉ P4 := by
              intro hwP
              simp only [P4, Finset.mem_insert, Finset.mem_singleton] at hwP
              rcases hwP with rfl | rfl | rfl | rfl
              · rcases (hadj_x0 y.1).mp hGw.symm with h | h
                · exact hya h
                · exact hy_ne.2.1 h
              · rcases (hadj_x1 y.1).mp hGw.symm with h | h
                · exact hy_ne.1 h
                · exact hy_ne.2.2.1 h
              · rcases (hadj_x2 y.1).mp hGw.symm with h | h
                · exact hy_ne.2.1 h
                · exact hy_ne.2.2.2 h
              · rcases (hadj_x3 y.1).mp hGw.symm with h | h
                · exact hy_ne.2.2.1 h
                · exact hyb h
            refine ⟨⟨w, hw_not⟩, (SimpleGraph.mem_neighborFinset G' y ⟨w, hw_not⟩).mpr ?_, rfl⟩
            exact ⟨fun h => G.loopless.irrefl y.1 (congrArg Subtype.val h ▸ hGw), Or.inl hGw⟩
        calc (G'.neighborFinset y).card
            = ((G'.neighborFinset y).map ⟨Subtype.val, Subtype.val_injective⟩).card :=
              (Finset.card_map _).symm
          _ = (G.neighborFinset y.1).card := by rw [heq]
  -- Connectivity of `G'`
  have hconn' : G'.Connected := by
    have : Nonempty {v : V // v ∉ P4} := ⟨⟨a, ha_not⟩⟩
    refine SimpleGraph.Connected.mk fun u v => ?_
    obtain ⟨w⟩ := hconn u.1 v.1
    -- Map any vertex of `V` to a vertex of `G'`: `P4` maps to `⟨a, ha_not⟩`
    let proj : V → {z : V // z ∉ P4} := fun z =>
      if hz : z ∈ P4 then ⟨a, ha_not⟩ else ⟨z, hz⟩
    have hproj_not : ∀ z : {z : V // z ∉ P4}, proj z.1 = z := fun z => by
      dsimp [proj]; rw [dif_neg z.2]
    have hstep : ∀ {p q : V}, G.Adj p q → G'.Reachable (proj p) (proj q) := by
      intro p q hpq
      by_cases hp : p ∈ P4
      · by_cases hq : q ∈ P4
        · simp only [proj, dif_pos hp, dif_pos hq]; exact Reachable.refl _
        · simp only [proj, dif_pos hp, dif_neg hq]
          have hq_ab : q = a ∨ q = b := by
            simp only [P4, Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl | rfl | rfl
            · rcases (hadj_x0 q).mp hpq with rfl | rfl
              · exact Or.inl rfl
              · exact (hq (by simp [P4])).elim
            · rcases (hadj_x1 q).mp hpq with rfl | rfl <;> exact (hq (by simp [P4])).elim
            · rcases (hadj_x2 q).mp hpq with rfl | rfl <;> exact (hq (by simp [P4])).elim
            · rcases (hadj_x3 q).mp hpq with rfl | rfl
              · exact (hq (by simp [P4])).elim
              · exact Or.inr rfl
          rcases hq_ab with rfl | rfl
          · exact Reachable.refl _
          · exact Adj.reachable ⟨fun h => hab (congrArg Subtype.val h), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      · by_cases hq : q ∈ P4
        · simp only [proj, dif_neg hp, dif_pos hq]
          have hp_ab : p = a ∨ p = b := by
            simp only [P4, Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with rfl | rfl | rfl | rfl
            · rcases (hadj_x0 p).mp hpq.symm with rfl | rfl
              · exact Or.inl rfl
              · exact (hp (by simp [P4])).elim
            · rcases (hadj_x1 p).mp hpq.symm with rfl | rfl <;> exact (hp (by simp [P4])).elim
            · rcases (hadj_x2 p).mp hpq.symm with rfl | rfl <;> exact (hp (by simp [P4])).elim
            · rcases (hadj_x3 p).mp hpq.symm with rfl | rfl
              · exact (hp (by simp [P4])).elim
              · exact Or.inr rfl
          rcases hp_ab with rfl | rfl
          · exact Reachable.refl _
          · exact Adj.reachable ⟨fun h => hab.symm (congrArg Subtype.val h), Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
        · simp only [proj, dif_neg hp, dif_neg hq]
          exact Adj.reachable ⟨fun h => by have heq : p = q := congrArg Subtype.val h; subst heq; exact G.loopless.irrefl p hpq, Or.inl hpq⟩
    have hwalk : ∀ {p q : V} (walk : G.Walk p q), G'.Reachable (proj p) (proj q) := by
      intro p q walk
      induction walk with
      | nil => exact Reachable.refl _
      | cons hadj _ ih => exact (hstep hadj).trans ih
    have hr := hwalk w
    rw [hproj_not u, hproj_not v] at hr
    exact hr
  -- Isomorphism `G ≃g subdivide4 G' ⟨a, ha_not⟩ ⟨b, hb_not⟩` and TDS bound
  have htds : totalDominationNumber G ≤ totalDominationNumber G' + 2 := by
    let a' : {v : V // v ∉ P4} := ⟨a, ha_not⟩
    let b' : {v : V // v ∉ P4} := ⟨b, hb_not⟩
    let e : V ≃ ({v : V // v ∉ P4} ⊕ Fin 4) :=
      { toFun := fun v =>
          if h0 : v = x₀ then Sum.inr 0
          else if h1 : v = x₁ then Sum.inr 1
          else if h2 : v = x₂ then Sum.inr 2
          else if h3 : v = x₃ then Sum.inr 3
          else Sum.inl ⟨v, by simp [P4, h0, h1, h2, h3]⟩
        invFun := fun s =>
          match s with
          | Sum.inl y => y.1
          | Sum.inr 0 => x₀
          | Sum.inr 1 => x₁
          | Sum.inr 2 => x₂
          | Sum.inr 3 => x₃
        left_inv := fun v => by
          by_cases h0 : v = x₀
          · simp [h0]
          · by_cases h1 : v = x₁
            · simp [h1, h01.symm]
            · by_cases h2 : v = x₂
              · simp [h2, h02.symm, h12.symm]
              · by_cases h3 : v = x₃
                · simp [h3, h03.symm, h13.symm, h23.symm]
                · simp [h0, h1, h2, h3]
        right_inv := fun s => by
          cases s with
          | inl y =>
            have hy := y.2
            simp only [P4, Finset.mem_insert, Finset.mem_singleton, not_or] at hy
            simp [hy.1, hy.2.1, hy.2.2.1, hy.2.2.2]
          | inr i =>
            fin_cases i
            · simp
            · simp [h01.symm]
            · simp [h02.symm, h12.symm]
            · simp [h03.symm, h13.symm, h23.symm] }
    have iso : G ≃g subdivide4 G' a' b' :=
      { toEquiv := e
        map_rel_iff' := by
          intro u v
          -- Easier to prove via `invFun` by substituting `u = e.symm s`, `v = e.symm t`
          suffices ∀ s t : {v : V // v ∉ P4} ⊕ Fin 4,
              (subdivide4 G' a' b').Adj s t ↔ G.Adj (e.symm s) (e.symm t) by
            have := this (e u) (e v)
            simpa using this
          intro s t
          cases s with
          | inl y =>
            cases t with
            | inl z =>
              simp only [subdivide4, e, Equiv.coe_fn_symm_mk, contract4Graph, G', a', b']
              constructor
              · rintro ⟨⟨_, hG | ⟨hya, hzb⟩ | ⟨hyb, hza⟩⟩, hnot⟩
                · exact hG
                · exact (hnot (Or.inl ⟨Subtype.ext hya, Subtype.ext hzb⟩)).elim
                · exact (hnot (Or.inr ⟨Subtype.ext hyb, Subtype.ext hza⟩)).elim
              · intro hG
                refine ⟨⟨fun h => G.loopless.irrefl y.1 (congrArg Subtype.val h ▸ hG), Or.inl hG⟩, ?_⟩
                rintro (⟨hya, hzb⟩ | ⟨hyb, hza⟩)
                · have h1 : y.1 = a := congrArg Subtype.val hya
                  have h2 : z.1 = b := congrArg Subtype.val hzb
                  rw [h1, h2] at hG; exact hnotadj hG
                · have h1 : y.1 = b := congrArg Subtype.val hyb
                  have h2 : z.1 = a := congrArg Subtype.val hza
                  rw [h1, h2] at hG; exact hnotadj hG.symm
            | inr j =>
              have hy := y.2
              simp only [P4, Finset.mem_insert, Finset.mem_singleton, not_or] at hy
              fin_cases j
              · change (y = a' ∧ (0 : Fin 4) = 0 ∨ y = b' ∧ (0 : Fin 4) = 3) ↔ G.Adj y.1 x₀
                rw [G.adj_comm, hadj_x0 y.1]
                simp [a', Subtype.ext_iff, hy.2.1]
              · change (y = a' ∧ (1 : Fin 4) = 0 ∨ y = b' ∧ (1 : Fin 4) = 3) ↔ G.Adj y.1 x₁
                rw [G.adj_comm, hadj_x1 y.1]
                simp [hy.1, hy.2.2.1]
              · change (y = a' ∧ (2 : Fin 4) = 0 ∨ y = b' ∧ (2 : Fin 4) = 3) ↔ G.Adj y.1 x₂
                rw [G.adj_comm, hadj_x2 y.1]
                simp [hy.2.1, hy.2.2.2]
              · change (y = a' ∧ (3 : Fin 4) = 0 ∨ y = b' ∧ (3 : Fin 4) = 3) ↔ G.Adj y.1 x₃
                rw [G.adj_comm, hadj_x3 y.1]
                simp [b', Subtype.ext_iff, hy.2.2.1]
          | inr i =>
            cases t with
            | inl z =>
              have hz := z.2
              simp only [P4, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
              fin_cases i
              · dsimp only [subdivide4, e, Equiv.coe_fn_symm_mk]
                rw [hadj_x0 z.1]
                simp [a', Subtype.ext_iff, hz.2.1]
              · dsimp only [subdivide4, e, Equiv.coe_fn_symm_mk]
                rw [hadj_x1 z.1]
                simp [hz.1, hz.2.2.1]
              · dsimp only [subdivide4, e, Equiv.coe_fn_symm_mk]
                rw [hadj_x2 z.1]
                simp [hz.2.1, hz.2.2.2]
              · dsimp only [subdivide4, e, Equiv.coe_fn_symm_mk]
                rw [hadj_x3 z.1]
                simp [b', Subtype.ext_iff, hz.2.2.1]
            | inr j =>
              fin_cases i <;> fin_cases j <;>
                simp only [subdivide4, e, Equiv.coe_fn_symm_mk]
              · simp
              · simp [h01a]
              · simp [hadj_x0, ha_ne.2.2.1.symm, h12.symm]
              · simp [hadj_x0, ha_ne.2.2.2.symm, h13.symm]
              · simp [h01a.symm]
              · simp
              · simp [h12a]
              · simp [hadj_x1, h03.symm, h23.symm]
              · simp [hadj_x2, h01, h03]
              · simp [h12a.symm]
              · simp
              · simp [h23a]
              · simp [hadj_x3, h02, hb_ne.1.symm]
              · simp [hadj_x3, h12, hb_ne.2.1.symm]
              · simp [h23a.symm]
              · simp }
    have hiso' : HasNoIsolated G' := hasNoIsolated_of_two_le_degree fun y => by
      rw [hdeg y]; exact hmin y.1
    rw [totalDominationNumber_iso iso]
    exact totalDominationNumber_subdivide4_le hiso'
  exact ⟨hcard, hconn', hdeg, htds⟩

/-- **Sublemma 4A (Shortening a long low path):**
If a low component `C` has `k ≥ 6` or (`k = 5` and `|ext C| ≠ 1`), contracting its first
4 vertices into an edge `u - p 4` decreases `|V|` by 4, increases `γ_t` by at most 2,
preserves `Connected`, `δ ≥ 2`, `Δ ≥ 3`, `hyChargedCount`, and `hyChargedCountAllZero`,
keeps all other low components identical (preserving `IsReducedLowComp`), and turns `C`
into a single low component `C'` of order `k - 4` with the same exterior neighbors. -/
lemma contract4_shorten_lowComp {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hmin : ∀ v : V, 2 ≤ G.degree v)
    (hhigh : ∃ v : V, 3 ≤ G.degree v)
    (C : (lowSubgraph G).ConnectedComponent)
    (hlong : 6 ≤ (lowCompVerts G C).card ∨
      ((lowCompVerts G C).card = 5 ∧ (lowCompExtNeighbors G C).card ≠ 1)) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (G' : SimpleGraph W) (_ : DecidableRel G'.Adj)
      (C' : (lowSubgraph G').ConnectedComponent),
      Fintype.card W + 4 = Fintype.card V ∧
      G'.Connected ∧
      (∀ y : W, 2 ≤ G'.degree y) ∧
      (∃ y : W, 3 ≤ G'.degree y) ∧
      totalDominationNumber G ≤ totalDominationNumber G' + 2 ∧
      hyChargedCount G' = hyChargedCount G ∧
      hyChargedCountAllZero G' = hyChargedCountAllZero G ∧
      (lowCompVerts G' C').card + 4 = (lowCompVerts G C).card ∧
      (∀ Q' : (lowSubgraph G').ConnectedComponent, Q' ≠ C' →
        ∃ Q : (lowSubgraph G).ConnectedComponent, Q ≠ C ∧
          (IsReducedLowComp G' Q' ↔ IsReducedLowComp G Q)) := by
  classical
  obtain ⟨hkpos, p, u, v, hp_inj, hp_mem, hp_adj, hu_hi, hv_hi, hext, _, hge2⟩ :=
    lowComp_is_path hconn hmin hhigh C
  let k := (lowCompVerts G C).card
  have hk5 : 5 ≤ k := by rcases hlong with h | ⟨h, _⟩ <;> omega
  have hge2' := hge2 (by omega)
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  let i2 : Fin k := ⟨2, by omega⟩
  let i3 : Fin k := ⟨3, by omega⟩
  let i4 : Fin k := ⟨4, by omega⟩
  let x₀ := p i0; let x₁ := p i1; let x₂ := p i2; let x₃ := p i3; let b := p i4
  have hp_ne : ∀ {r s : Fin k}, r.val ≠ s.val → p r ≠ p s := fun h heq =>
    h (congrArg Fin.val (hp_inj heq))
  have h01 : x₀ ≠ x₁ := hp_ne (by simp [i0, i1])
  have h02 : x₀ ≠ x₂ := hp_ne (by simp [i0, i2])
  have h03 : x₀ ≠ x₃ := hp_ne (by simp [i0, i3])
  have h12 : x₁ ≠ x₂ := hp_ne (by simp [i1, i2])
  have h13 : x₁ ≠ x₃ := hp_ne (by simp [i1, i3])
  have h23 : x₂ ≠ x₃ := hp_ne (by simp [i2, i3])
  let P4 : Finset V := {x₀, x₁, x₂, x₃}
  have hu_not_C : u ∉ lowCompVerts G C := fun h => by
    have := lowCompVerts_degree_eq_two h; unfold IsHigh at hu_hi; omega
  have hu_not : u ∉ P4 := fun h => by
    apply hu_not_C
    simp only [P4, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl <;> exact (hp_mem _).mpr ⟨_, rfl⟩
  have hb_not : b ∉ P4 := by
    simp only [P4, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hp_ne (by simp [i4, i0]), hp_ne (by simp [i4, i1]), hp_ne (by simp [i4, i2]), hp_ne (by simp [i4, i3])⟩
  have hub : u ≠ b := fun h => hu_not_C (h ▸ (hp_mem _).mpr ⟨i4, rfl⟩)
  have hnotadj_ub : ¬ G.Adj u b := by
    intro hadj
    have huN : u ∈ G.neighborFinset (p i4) := (SimpleGraph.mem_neighborFinset G b u).mpr hadj.symm
    by_cases hk_eq5 : k = 5
    · have hi4_last : i4 = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp [i4]; omega)
      rw [hi4_last, hge2'.2.1] at huN
      simp only [Finset.mem_insert, Finset.mem_singleton] at huN
      rcases huN with hu_p | huv
      · exact hu_not_C (hu_p ▸ (hp_mem _).mpr ⟨_, rfl⟩)
      · rcases hlong with h6 | ⟨_, hne1⟩
        · omega
        · apply hne1; rw [hext, huv]; simp
    · have hi4_lt : 4 + 1 < k := by omega
      have hN4 := hge2'.2.2 4 (by omega) hi4_lt
      rw [hN4] at huN
      simp only [Finset.mem_insert, Finset.mem_singleton] at huN
      rcases huN with hu_p | hu_p <;> exact hu_not_C (hu_p ▸ (hp_mem _).mpr ⟨_, rfl⟩)
  have hN0 : G.neighborFinset x₀ = {u, x₁} := hge2'.1
  have hN1 : G.neighborFinset x₁ = {x₀, x₂} := hge2'.2.2 1 (by omega) (by omega)
  have hN2 : G.neighborFinset x₂ = {x₁, x₃} := hge2'.2.2 2 (by omega) (by omega)
  have hN3 : G.neighborFinset x₃ = {x₂, b} := hge2'.2.2 3 (by omega) (by omega)
  let G' := contract4Graph G x₀ x₁ x₂ x₃ u b
  obtain ⟨hcard, hconn', hdeg', htds⟩ :=
    contract4Graph_props hconn hmin h01 h02 h03 h12 h13 h23 hu_not hb_not hub hnotadj_ub
      hN0 hN1 hN2 hN3
  -- Transfer all components outside `C` via `lowComp_transfer_count` with `S = V \ lowCompVerts G C`
  let S : Finset V := Finset.univ \ lowCompVerts G C
  have hS_not_P4 : ∀ z : V, z ∈ S → z ∉ P4 := by
    intro z hz hP
    apply (Finset.mem_sdiff.mp hz).2
    simp only [P4, Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with rfl | rfl | rfl | rfl <;> exact (hp_mem _).mpr ⟨_, rfl⟩
  let f : {z : V // z ∈ S} ↪ {w : V // w ∉ P4} :=
    ⟨fun z => ⟨z.1, hS_not_P4 z.1 z.2⟩,
      fun _ _ h => Subtype.ext (congrArg (Subtype.val : {w : V // w ∉ P4} → V) h)⟩
  have htr := lowComp_transfer_count (G := G) (G' := G') S f
    (fun z => by rw [hdeg' (f z)]; rfl)
    (fun z => by rw [hdeg' (f z)]; rfl)
    (fun z₁ z₂ => by
      change (f z₁ ≠ f z₂ ∧ (G.Adj z₁.1 z₂.1 ∨ (z₁.1 = u ∧ z₂.1 = b) ∨ (z₁.1 = b ∧ z₂.1 = u))) ↔
        G.Adj z₁.1 z₂.1
      have hb_not_S : b ∉ S := fun h => (Finset.mem_sdiff.mp h).2 ((hp_mem _).mpr ⟨i4, rfl⟩)
      have hz1b : z₁.1 ≠ b := fun h => hb_not_S (h ▸ z₁.2)
      have hz2b : z₂.1 ≠ b := fun h => hb_not_S (h ▸ z₂.2)
      constructor
      · rintro ⟨_, hG | ⟨_, h⟩ | ⟨h, _⟩⟩
        · exact hG
        · exact (hz2b h).elim
        · exact (hz1b h).elim
      · intro hG
        exact ⟨fun h => G.loopless.irrefl z₁.1 (congrArg Subtype.val h ▸ hG), Or.inl hG⟩)
    (fun z hzdeg w hzw => by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hwC => ?_⟩
      -- If `w ∈ C` and `G.Adj z w` with `deg z = 2`, then `z ∈ C`, contradicting `z ∈ S`
      apply (Finset.mem_sdiff.mp z.2).2
      obtain ⟨hwdeg, hwc⟩ := (mem_lowCompVerts G C w).mp hwC
      refine (mem_lowCompVerts G C z.1).mpr ⟨hzdeg, ?_⟩
      rw [← hwc]
      exact SimpleGraph.ConnectedComponent.eq.mpr
        (Adj.reachable (show (lowSubgraph G).Adj ⟨z.1, hzdeg⟩ ⟨w, hwdeg⟩ from hzw)))
    (fun z hzdeg' w hzw' => by
      have hzdeg : G.degree z.1 = 2 := (hdeg' (f z)).symm.trans hzdeg'
      have hzu : z.1 ≠ u := fun h => by rw [h] at hzdeg; unfold IsHigh at hu_hi; omega
      have hzb : z.1 ≠ b := fun h => (Finset.mem_sdiff.mp z.2).2 (h ▸ (hp_mem _).mpr ⟨i4, rfl⟩)
      have hzwG : G.Adj z.1 w.1 := by
        rcases hzw'.2 with hG | ⟨h, _⟩ | ⟨h, _⟩
        · exact hG
        · exact (hzu h).elim
        · exact (hzb h).elim
      have hwS : w.1 ∈ S := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hwC => ?_⟩
        apply (Finset.mem_sdiff.mp z.2).2
        obtain ⟨hwdeg, hwc⟩ := (mem_lowCompVerts G C w.1).mp hwC
        refine (mem_lowCompVerts G C z.1).mpr ⟨hzdeg, ?_⟩
        rw [← hwc]
        exact SimpleGraph.ConnectedComponent.eq.mpr
          (Adj.reachable (show (lowSubgraph G).Adj ⟨z.1, hzdeg⟩ ⟨w.1, hwdeg⟩ from hzwG))
      exact ⟨⟨w.1, hwS⟩, Subtype.ext rfl⟩)
  -- Identify the shortened component `C'` containing `⟨b, hb_not⟩`
  have hb_deg : G'.degree ⟨b, hb_not⟩ = 2 := by
    rw [hdeg']; exact lowCompVerts_degree_eq_two ((hp_mem _).mpr ⟨i4, rfl⟩)
  let C' : (lowSubgraph G').ConnectedComponent :=
    (lowSubgraph G').connectedComponentMk ⟨⟨b, hb_not⟩, hb_deg⟩
  -- Vertices of `C'` are exactly `lowCompVerts G C \ P4`
  have hC'_verts : ∀ y : {w : V // w ∉ P4},
      y ∈ lowCompVerts G' C' ↔ y.1 ∈ lowCompVerts G C := by
    intro y
    constructor
    · intro hyC'
      by_contra hy_not_C
      have hyS : y.1 ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy_not_C⟩
      have hb_in_S : ∃ z : {v : V // v ∈ S}, f z = ⟨b, hb_not⟩ := by
        obtain ⟨hydeg', hyc'⟩ := (mem_lowCompVerts G' C' y).mp hyC'
        have hr : (lowSubgraph G').Reachable ⟨y, hydeg'⟩ ⟨⟨b, hb_not⟩, hb_deg⟩ :=
          SimpleGraph.ConnectedComponent.exact hyc'
        obtain ⟨q⟩ := hr
        suffices ∀ {s t : {w : {v : V // v ∉ P4} | G'.degree w = 2}}
            (walk : (lowSubgraph G').Walk s t),
            s.1.1 ∈ S → t.1.1 ∈ S by
          have hbS := this q hyS
          exact ⟨⟨b, hbS⟩, Subtype.ext rfl⟩
        intro s t walk
        induction walk with
        | nil => exact id
        | @cons s₁ s₂ s₃ hs12 _ ih =>
          intro hs1S
          have hs1deg : G.degree s₁.1.1 = 2 := by rw [← hdeg' s₁.1]; exact s₁.2
          have hs1u : s₁.1.1 ≠ u := fun h => by rw [h] at hs1deg; unfold IsHigh at hu_hi; omega
          have hs1b : s₁.1.1 ≠ b := fun h =>
            (Finset.mem_sdiff.mp hs1S).2 (by rw [h]; exact (hp_mem _).mpr ⟨i4, rfl⟩)
          have hG12 : G.Adj s₁.1.1 s₂.1.1 := by
            rcases hs12.2 with hG | ⟨h, _⟩ | ⟨h, _⟩
            · exact hG
            · exact (hs1u h).elim
            · exact (hs1b h).elim
          have hs2S : s₂.1.1 ∈ S := by
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hC2 => ?_⟩
            apply (Finset.mem_sdiff.mp hs1S).2
            obtain ⟨h2deg, h2c⟩ := (mem_lowCompVerts G C s₂.1.1).mp hC2
            refine (mem_lowCompVerts G C s₁.1.1).mpr ⟨hs1deg, ?_⟩
            rw [← h2c]
            exact SimpleGraph.ConnectedComponent.eq.mpr
              (Adj.reachable (show (lowSubgraph G).Adj ⟨s₁.1.1, hs1deg⟩ ⟨s₂.1.1, h2deg⟩ from hG12))
          exact ih hs2S
      obtain ⟨z, hz⟩ := hb_in_S
      exact (Finset.mem_sdiff.mp z.2).2 (congrArg Subtype.val hz ▸ (hp_mem _).mpr ⟨i4, rfl⟩)
    · intro hyC
      obtain ⟨j, hj⟩ := (hp_mem y.1).mp hyC
      have hj4 : 4 ≤ j.val := by
        have hy := y.2
        simp only [P4, Finset.mem_insert, Finset.mem_singleton, not_or] at hy
        by_contra hlt
        have hcases : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 := by omega
        rcases hcases with h | h | h | h
        · exact hy.1 (hj ▸ congrArg p (Fin.ext h))
        · exact hy.2.1 (hj ▸ congrArg p (Fin.ext h))
        · exact hy.2.2.1 (hj ▸ congrArg p (Fin.ext h))
        · exact hy.2.2.2 (hj ▸ congrArg p (Fin.ext h))
      have hydeg' : G'.degree y = 2 := by rw [hdeg']; exact lowCompVerts_degree_eq_two hyC
      refine (mem_lowCompVerts G' C' y).mpr ⟨hydeg', ?_⟩
      apply SimpleGraph.ConnectedComponent.eq.mpr
      -- Walk along `p j, p (j-1), ..., p 4 = b`
      suffices ∀ m : ℕ, (hm : 4 + m < k) →
          ∃ hy_not : p ⟨4 + m, hm⟩ ∉ P4,
            ∃ hd : G'.degree ⟨p ⟨4 + m, hm⟩, hy_not⟩ = 2,
              (lowSubgraph G').Reachable ⟨⟨p ⟨4 + m, hm⟩, hy_not⟩, hd⟩ ⟨⟨b, hb_not⟩, hb_deg⟩ by
        obtain ⟨hnot, hd, hr⟩ := this (j.val - 4) (by omega)
        have heq : (⟨p ⟨4 + (j.val - 4), by omega⟩, hnot⟩ : {w : V // w ∉ P4}) = y := by
          apply Subtype.ext; dsimp; rw [← hj]; congr 1; apply Fin.ext; dsimp; omega
        convert hr using 1
        exact Subtype.ext heq.symm
      intro m
      induction m with
      | zero =>
        intro hm
        exact ⟨hb_not, hb_deg, Reachable.refl _⟩
      | succ m ih =>
        intro hm
        obtain ⟨hnot_m, hd_m, hr_m⟩ := ih (by omega)
        have hnot_s : p ⟨4 + (m + 1), hm⟩ ∉ P4 := by
          simp only [P4, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hp_ne (by simp [i0]), hp_ne (by simp [i1]; omega),
            hp_ne (by simp [i2]; omega), hp_ne (by simp [i3]; omega)⟩
        have hd_s : G'.degree ⟨p ⟨4 + (m + 1), hm⟩, hnot_s⟩ = 2 := by
          rw [hdeg']; exact lowCompVerts_degree_eq_two ((hp_mem _).mpr ⟨_, rfl⟩)
        have hadjG : G.Adj (p ⟨4 + (m + 1), hm⟩) (p ⟨4 + m, by omega⟩) :=
          (hp_adj _ _).mpr (Or.inr (by dsimp; omega))
        have hadj' : (lowSubgraph G').Adj ⟨⟨p ⟨4 + (m + 1), hm⟩, hnot_s⟩, hd_s⟩
            ⟨⟨p ⟨4 + m, by omega⟩, hnot_m⟩, hd_m⟩ :=
          ⟨fun h => by
            have heq := congrArg (Subtype.val : {w : V // w ∉ P4} → V) h
            dsimp at heq
            rw [heq] at hadjG
            exact G.loopless.irrefl _ hadjG, Or.inl hadjG⟩
        exact ⟨hnot_s, hd_s, (Adj.reachable hadj').trans hr_m⟩
  have hC'_card : (lowCompVerts G' C').card + 4 = k := by
    have hmap : (lowCompVerts G' C').map ⟨Subtype.val, Subtype.val_injective⟩ =
        lowCompVerts G C \ P4 := by
      ext z
      rw [Finset.mem_map, Finset.mem_sdiff]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨(hC'_verts y).mp hy, y.2⟩
      · rintro ⟨hzC, hznot⟩
        exact ⟨⟨z, hznot⟩, (hC'_verts ⟨z, hznot⟩).mpr hzC, rfl⟩
    have hP4_sub : P4 ⊆ lowCompVerts G C := by
      intro z hz
      simp only [P4, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> exact (hp_mem _).mpr ⟨_, rfl⟩
    have hP4_card : P4.card = 4 := by
      dsimp [P4]
      rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
        Finset.card_insert_of_notMem (by simp [h12, h13]),
        Finset.card_pair h23]
    have hsdiff := Finset.card_sdiff_add_card_eq_card hP4_sub
    rw [← hmap, Finset.card_map, hP4_card] at hsdiff
    exact hsdiff
  -- Exterior neighbors of `C'` are `{⟨u, hu_not⟩, ⟨v, hv_not⟩}`
  have hv_not : v ∉ P4 := fun h => by
    have hv_not_C : v ∉ lowCompVerts G C := fun hc => by
      have := lowCompVerts_degree_eq_two hc; unfold IsHigh at hv_hi; omega
    apply hv_not_C
    simp only [P4, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl <;> exact (hp_mem _).mpr ⟨_, rfl⟩
  have hC'_ext : lowCompExtNeighbors G' C' = {⟨u, hu_not⟩, ⟨v, hv_not⟩} := by
    ext w
    rw [mem_lowCompExtNeighbors]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hwhi, y, hyC', hyw⟩
      have hwhiG : 3 ≤ G.degree w.1 := by rw [← hdeg' w]; exact hwhi
      have hyC : y.1 ∈ lowCompVerts G C := (hC'_verts y).mp hyC'
      rcases hyw.2 with hG | ⟨hyu, hwb⟩ | ⟨hyb, hwu⟩
      · have hw_ext : w.1 ∈ lowCompExtNeighbors G C :=
          (mem_lowCompExtNeighbors G C w.1).mpr ⟨hwhiG, y.1, hyC, hG⟩
        rw [hext] at hw_ext
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw_ext
        rcases hw_ext with h | h
        · left; exact Subtype.ext h
        · right; exact Subtype.ext h
      · exfalso
        have : G.degree y.1 = 2 := lowCompVerts_degree_eq_two hyC
        rw [hyu] at this; unfold IsHigh at hu_hi; omega
      · left; exact Subtype.ext hwu
    · rintro (rfl | rfl)
      · refine ⟨by rw [hdeg']; exact hu_hi, ⟨b, hb_not⟩,
          (hC'_verts ⟨b, hb_not⟩).mpr ((hp_mem _).mpr ⟨i4, rfl⟩),
          ⟨fun h => hub (congrArg Subtype.val h).symm, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩⟩
      · have hlast_not : p ⟨k - 1, by omega⟩ ∉ P4 := by
          simp only [P4, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hp_ne (by simp only [i0]; omega),
            hp_ne (by simp only [i1]; omega),
            hp_ne (by simp only [i2]; omega),
            hp_ne (by simp only [i3]; omega)⟩
        have hlast_v : G.Adj (p ⟨k - 1, by omega⟩) v :=
          (SimpleGraph.mem_neighborFinset G _ _).mp (by rw [hge2'.2.1]; simp)
        refine ⟨by rw [hdeg']; exact hv_hi, ⟨p ⟨k - 1, by omega⟩, hlast_not⟩,
          (hC'_verts _).mpr ((hp_mem _).mpr ⟨_, rfl⟩),
          ⟨fun h => by
            have heq := congrArg (Subtype.val : {w : V // w ∉ P4} → V) h
            dsimp at heq
            rw [heq] at hlast_v
            exact G.loopless.irrefl _ hlast_v, Or.inl hlast_v⟩⟩
  have hC'_charged : IsChargedLowComp G' C' ↔ IsChargedLowComp G C := by
    rw [isChargedLowComp_iff_of_extNeighbors hC'_ext, isChargedLowComp_iff_of_extNeighbors hext]
    have hmod : (lowCompVerts G' C').card % 4 = k % 4 := by omega
    have huveq : (⟨u, hu_not⟩ : {w : V // w ∉ P4}) = ⟨v, hv_not⟩ ↔ u = v :=
      ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    have huvadj : G'.Adj ⟨u, hu_not⟩ ⟨v, hv_not⟩ ↔ G.Adj u v := by
      change ((⟨u, hu_not⟩ : {w : V // w ∉ P4}) ≠ ⟨v, hv_not⟩ ∧ (G.Adj u v ∨ (u = u ∧ v = b) ∨ (u = b ∧ v = u))) ↔ G.Adj u v
      have hvb : v ≠ b := fun h => by
        have : G.degree b = 2 := lowCompVerts_degree_eq_two ((hp_mem _).mpr ⟨i4, rfl⟩)
        rw [← h] at this; unfold IsHigh at hv_hi; omega
      constructor
      · rintro ⟨_, hG | ⟨_, h⟩ | ⟨h, _⟩⟩
        · exact hG
        · exact (hvb h).elim
        · exact (hub h).elim
      · intro hG
        exact ⟨fun h => by have heq : u = v := congrArg Subtype.val h; rw [heq] at hG; exact G.loopless.irrefl _ hG, Or.inl hG⟩
    have h5iff : (5 ≤ (lowCompVerts G' C').card ∧ (lowCompVerts G' C').card % 4 = 1 ∧
          (⟨u, hu_not⟩ : {w : V // w ∉ P4}) = ⟨v, hv_not⟩) ↔
        (5 ≤ k ∧ k % 4 = 1 ∧ u = v) := by
      rw [huveq]
      constructor
      · rintro ⟨h5, hm, huv⟩; exact ⟨by omega, by omega, huv⟩
      · rintro ⟨_, hm, huv⟩
        have hk6 : 6 ≤ k := by
          rcases hlong with h | ⟨h5', hne1⟩
          · exact h
          · exfalso; apply hne1; rw [hext, huv]; simp
        exact ⟨by omega, by omega, huv⟩
    change (lowCompVerts G' C').card % 4 = 3 ∨
        ((lowCompVerts G' C').card % 4 = 0 ∧
          ((⟨u, hu_not⟩ : {w : V // w ∉ P4}) = ⟨v, hv_not⟩ ∨ G'.Adj ⟨u, hu_not⟩ ⟨v, hv_not⟩)) ∨
        (5 ≤ (lowCompVerts G' C').card ∧ (lowCompVerts G' C').card % 4 = 1 ∧
          (⟨u, hu_not⟩ : {w : V // w ∉ P4}) = ⟨v, hv_not⟩) ↔
      k % 4 = 3 ∨ (k % 4 = 0 ∧ (u = v ∨ G.Adj u v)) ∨ (5 ≤ k ∧ k % 4 = 1 ∧ u = v)
    rw [h5iff, hmod, huveq, huvadj]
  have hC'_allzero : IsChargedLowCompAllZero G' C' ↔ IsChargedLowCompAllZero G C := by
    unfold IsChargedLowCompAllZero
    rw [hC'_ext, hext]
    have hcard1 : ({⟨u, hu_not⟩, ⟨v, hv_not⟩} : Finset {w : V // w ∉ P4}).card = 1 ↔
        ({u, v} : Finset V).card = 1 := by
      by_cases huv : u = v
      · subst huv; simp
      · have hne' : (⟨u, hu_not⟩ : {w : V // w ∉ P4}) ≠ ⟨v, hv_not⟩ :=
          fun h => huv (congrArg Subtype.val h)
        rw [Finset.card_pair hne', Finset.card_pair huv]
    have hmod : (lowCompVerts G' C').card % 4 = k % 4 := by omega
    have h5iff : (5 ≤ (lowCompVerts G' C').card ∧ (lowCompVerts G' C').card % 4 = 1 ∧
          ({⟨u, hu_not⟩, ⟨v, hv_not⟩} : Finset {w : V // w ∉ P4}).card = 1) ↔
        (5 ≤ k ∧ k % 4 = 1 ∧ ({u, v} : Finset V).card = 1) := by
      rw [hcard1]
      constructor
      · rintro ⟨_, hm, h1⟩; exact ⟨by omega, by omega, h1⟩
      · rintro ⟨_, hm, h1⟩
        have hk6 : 6 ≤ k := by
          rcases hlong with h | ⟨_, hne1⟩
          · exact h
          · exact (hne1 (by rw [hext]; exact h1)).elim
        exact ⟨by omega, by omega, h1⟩
    change (lowCompVerts G' C').card % 4 = 3 ∨ (lowCompVerts G' C').card % 4 = 0 ∨
        (5 ≤ (lowCompVerts G' C').card ∧ (lowCompVerts G' C').card % 4 = 1 ∧
          ({⟨u, hu_not⟩, ⟨v, hv_not⟩} : Finset {w : V // w ∉ P4}).card = 1) ↔
      k % 4 = 3 ∨ k % 4 = 0 ∨ (5 ≤ k ∧ k % 4 = 1 ∧ ({u, v} : Finset V).card = 1)
    rw [h5iff, hmod]
  -- Partition `componentFinset (lowSubgraph G')` into `{C'}` and components intersecting `f '' S`
  have hpart_G' : ∀ Q' : (lowSubgraph G').ConnectedComponent,
      Q' ≠ C' ↔ (∃ x : {z : V // z ∈ S}, f x ∈ lowCompVerts G' Q') := by
    intro Q'
    constructor
    · intro hne
      obtain ⟨y, hyQ'⟩ := lowCompVerts_nonempty G' Q'
      have hy_not_C : y.1 ∉ lowCompVerts G C := by
        intro hyC
        have hyC' := (hC'_verts y).mpr hyC
        have h1 := ((mem_lowCompVerts G' Q' y).mp hyQ').2
        have h2 := ((mem_lowCompVerts G' C' y).mp hyC').2
        exact hne (h1.symm.trans h2)
      exact ⟨⟨y.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy_not_C⟩⟩, by
        convert hyQ' using 1; exact Subtype.ext rfl⟩
    · rintro ⟨x, hxQ'⟩ heq
      subst heq
      have hxC := (hC'_verts (f x)).mp hxQ'
      exact (Finset.mem_sdiff.mp x.2).2 hxC
  have hpart_G : ∀ Q : (lowSubgraph G).ConnectedComponent,
      Q ≠ C ↔ (∃ z ∈ lowCompVerts G Q, z ∈ S) := by
    intro Q
    constructor
    · intro hne
      obtain ⟨z, hzQ⟩ := lowCompVerts_nonempty G Q
      have hz_not_C : z ∉ lowCompVerts G C := by
        intro hzC
        have h1 := ((mem_lowCompVerts G Q z).mp hzQ).2
        have h2 := ((mem_lowCompVerts G C z).mp hzC).2
        exact hne (h1.symm.trans h2)
      exact ⟨z, hzQ, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz_not_C⟩⟩
    · rintro ⟨z, hzQ, hzS⟩ heq
      subst heq
      exact (Finset.mem_sdiff.mp hzS).2 hzQ
  -- Combine count over `Q' ≠ C'` and `Q' = C'`
  have hcount_split : ∀ (P : (lowSubgraph G).ConnectedComponent → Prop)
      (P' : (lowSubgraph G').ConnectedComponent → Prop),
      (P' C' ↔ P C) →
      ((componentFinset (lowSubgraph G')).filter fun Q' =>
        (∃ x : {z : V // z ∈ S}, f x ∈ lowCompVerts G' Q') ∧ P' Q').card =
      ((componentFinset (lowSubgraph G)).filter fun Q =>
        (∃ z ∈ lowCompVerts G Q, z ∈ S) ∧ P Q).card →
      ((componentFinset (lowSubgraph G')).filter P').card =
      ((componentFinset (lowSubgraph G)).filter P).card := by
    intro P P' hCiff hrest
    have hsplit' : ((componentFinset (lowSubgraph G')).filter P').card =
        ((componentFinset (lowSubgraph G')).filter fun Q' => Q' ≠ C' ∧ P' Q').card +
          if P' C' then 1 else 0 := by
      have hdisj : Disjoint
          ((componentFinset (lowSubgraph G')).filter fun Q' => Q' ≠ C' ∧ P' Q')
          (if P' C' then ({C'} : Finset _) else ∅) := by
        rw [Finset.disjoint_left]
        intro Q' h1 h2
        split_ifs at h2 with hp
        · exact (Finset.mem_filter.mp h1).2.1 (Finset.mem_singleton.mp h2)
        · simp at h2
      have hunion : (componentFinset (lowSubgraph G')).filter P' =
          ((componentFinset (lowSubgraph G')).filter fun Q' => Q' ≠ C' ∧ P' Q') ∪
          (if P' C' then {C'} else ∅) := by
        ext Q'
        simp only [Finset.mem_filter, mem_componentFinset, true_and, Finset.mem_union]
        by_cases hQ : Q' = C'
        · subst hQ; split_ifs with hp <;> simp [hp]
        · split_ifs with hp <;> simp [hQ]
      rw [hunion, Finset.card_union_of_disjoint hdisj]
      split_ifs <;> simp
    have hsplit : ((componentFinset (lowSubgraph G)).filter P).card =
        ((componentFinset (lowSubgraph G)).filter fun Q => Q ≠ C ∧ P Q).card +
          if P C then 1 else 0 := by
      have hdisj : Disjoint
          ((componentFinset (lowSubgraph G)).filter fun Q => Q ≠ C ∧ P Q)
          (if P C then ({C} : Finset _) else ∅) := by
        rw [Finset.disjoint_left]
        intro Q h1 h2
        split_ifs at h2 with hp
        · exact (Finset.mem_filter.mp h1).2.1 (Finset.mem_singleton.mp h2)
        · simp at h2
      have hunion : (componentFinset (lowSubgraph G)).filter P =
          ((componentFinset (lowSubgraph G)).filter fun Q => Q ≠ C ∧ P Q) ∪
          (if P C then {C} else ∅) := by
        ext Q
        simp only [Finset.mem_filter, mem_componentFinset, true_and, Finset.mem_union]
        by_cases hQ : Q = C
        · subst hQ; split_ifs with hp <;> simp [hp]
        · split_ifs with hp <;> simp [hQ]
      rw [hunion, Finset.card_union_of_disjoint hdisj]
      split_ifs <;> simp
    have heq' : ((componentFinset (lowSubgraph G')).filter fun Q' => Q' ≠ C' ∧ P' Q') =
        ((componentFinset (lowSubgraph G')).filter fun Q' =>
          (∃ x : {z : V // z ∈ S}, f x ∈ lowCompVerts G' Q') ∧ P' Q') := by
      ext Q'; simp [hpart_G']
    have heq : ((componentFinset (lowSubgraph G)).filter fun Q => Q ≠ C ∧ P Q) =
        ((componentFinset (lowSubgraph G)).filter fun Q =>
          (∃ z ∈ lowCompVerts G Q, z ∈ S) ∧ P Q) := by
      ext Q; simp [hpart_G]
    rw [hsplit', hsplit, heq', heq, hrest, hCiff]
  have hhy_eq : hyChargedCount G' = hyChargedCount G := by
    rw [hyChargedCount_eq_card_filter, hyChargedCount_eq_card_filter]
    exact hcount_split (IsChargedLowComp G) (IsChargedLowComp G') hC'_charged htr.2.1
  have hallzero_eq : hyChargedCountAllZero G' = hyChargedCountAllZero G := by
    rw [hyChargedCountAllZero_eq_card_filter, hyChargedCountAllZero_eq_card_filter]
    exact hcount_split (IsChargedLowCompAllZero G) (IsChargedLowCompAllZero G') hC'_allzero htr.2.2
  -- Transport `G'` to `Fin (Fintype.card {w : V // w ∉ P4})` so `W : Type`
  let n' := Fintype.card {w : V // w ∉ P4}
  let eW : {w : V // w ∉ P4} ≃ Fin n' := Fintype.equivFin _
  let H := graphTransport G' eW
  let iso : G' ≃g H := graphTransportIso G' eW
  let C_H := connectedComponentEquivOfIso (lowSubgraphIso iso) C'
  refine ⟨Fin n', inferInstance, inferInstance, H, inferInstance, C_H, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_fin]; exact hcard
  · exact connected_of_iso iso hconn'
  · intro y
    have h1 : H.degree y = G'.degree (iso.symm y) := (iso.symm.degree_eq y).symm
    have h2 : G'.degree (iso.symm y) = G.degree (iso.symm y).1 := hdeg' (iso.symm y)
    have h3 := hmin (iso.symm y).1
    omega
  · refine ⟨iso ⟨u, hu_not⟩, ?_⟩
    have h1 : H.degree (iso ⟨u, hu_not⟩) = G'.degree ⟨u, hu_not⟩ := iso.degree_eq ⟨u, hu_not⟩
    have h2 : G'.degree ⟨u, hu_not⟩ = G.degree u := hdeg' ⟨u, hu_not⟩
    unfold IsHigh at hu_hi
    omega
  · rw [← totalDominationNumber_iso iso]; exact htds
  · rw [← hyChargedCount_iso iso]; exact hhy_eq
  · rw [← hyChargedCountAllZero_iso iso]; exact hallzero_eq
  · rw [lowCompVerts_iso iso C', Finset.card_map]; exact hC'_card
  · intro Q_H hQ_H
    let eC := connectedComponentEquivOfIso (lowSubgraphIso iso)
    let Q' := eC.symm Q_H
    have hQ'_ne : Q' ≠ C' := fun h => hQ_H (by dsimp only [Q'] at h; rw [← eC.apply_symm_apply Q_H, h])
    obtain ⟨Q, hQsub, _, _, hQred, _⟩ := htr.1 Q' ((hpart_G' Q').mp hQ'_ne)
    have hQne : Q ≠ C := by
      intro h; subst h
      obtain ⟨z, hz⟩ := lowCompVerts_nonempty G Q
      exact (Finset.mem_sdiff.mp (hQsub z hz)).2 hz
    refine ⟨Q, hQne, ?_⟩
    have hiso_red : IsReducedLowComp H Q_H ↔ IsReducedLowComp G' Q' := by
      have h := (isReducedLow_iso iso)
      -- Direct componentwise equivalence
      have hQ_eq : Q_H = eC Q' := (eC.apply_symm_apply Q_H).symm
      rw [hQ_eq]
      unfold IsReducedLowComp
      rw [lowCompVerts_iso iso Q', lowCompExtNeighbors_iso iso Q', Finset.card_map, Finset.card_map]
      have hadj : (∃ a ∈ (lowCompExtNeighbors G' Q').map iso.toEquiv.toEmbedding,
            ∃ b ∈ (lowCompExtNeighbors G' Q').map iso.toEquiv.toEmbedding, H.Adj a b) ↔
          (∃ a ∈ lowCompExtNeighbors G' Q', ∃ b ∈ lowCompExtNeighbors G' Q', G'.Adj a b) := by
        constructor
        · rintro ⟨a', ha', b', hb', hab'⟩
          obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp ha'
          obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hb'
          exact ⟨a, ha, b, hb, (iso.map_rel_iff).1 hab'⟩
        · rintro ⟨a, ha, b, hb, hab⟩
          exact ⟨iso a, Finset.mem_map.mpr ⟨a, ha, rfl⟩, iso b, Finset.mem_map.mpr ⟨b, hb, rfl⟩,
            (iso.map_rel_iff).2 hab⟩
      rw [hadj]
    exact hiso_red.trans hQred

/-- **Sublemma 4B (Contracting a non-reduced `P₄` component):**
If a low component `C` has `|C| = 4` and its two exterior high neighbors `u, v` are distinct
and nonadjacent, contracting `C` into edge `u - v` yields `G'` with `|W| + 4 = |V|`,
`γ_t(G) ≤ γ_t(G') + 2`, `hyChargedCountAllZero G' + 1 = hyChargedCountAllZero G`, and
if every `Q ≠ C` satisfies `IsReducedLowComp G Q`, then `IsReducedLow G'` and
`hyChargedCount G' = hyChargedCount G`. -/
lemma contract4_p4_nonadj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hmin : ∀ v : V, 2 ≤ G.degree v)
    (hhigh : ∃ v : V, 3 ≤ G.degree v)
    (C : (lowSubgraph G).ConnectedComponent)
    (hcard4 : (lowCompVerts G C).card = 4)
    (hnot_red : ¬ IsReducedLowComp G C) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (G' : SimpleGraph W) (_ : DecidableRel G'.Adj),
      Fintype.card W + 4 = Fintype.card V ∧
      G'.Connected ∧
      (∀ y : W, 2 ≤ G'.degree y) ∧
      (∃ y : W, 3 ≤ G'.degree y) ∧
      totalDominationNumber G ≤ totalDominationNumber G' + 2 ∧
      hyChargedCountAllZero G' + 1 = hyChargedCountAllZero G ∧
      ((∀ Q : (lowSubgraph G).ConnectedComponent, Q ≠ C → IsReducedLowComp G Q) →
        IsReducedLow G' ∧ hyChargedCount G' = hyChargedCount G) := by
  classical
  obtain ⟨_, p, u, v, hp_inj, hp_mem, _, hu_hi, hv_hi, hext, _, hge2⟩ :=
    lowComp_is_path hconn hmin hhigh C
  let k := (lowCompVerts G C).card
  have hk4 : k = 4 := hcard4
  have huv_ne : u ≠ v := by
    intro heq
    apply hnot_red
    refine ⟨by omega, fun h5 => by omega, fun _ => Or.inl ?_⟩
    rw [hext, heq]; simp
  have huv_notadj : ¬ G.Adj u v := by
    intro hadj
    apply hnot_red
    refine ⟨by omega, fun h5 => by omega, fun _ => Or.inr ?_⟩
    exact ⟨u, by rw [hext]; simp, v, by rw [hext]; simp, hadj⟩
  have hge2' := hge2 (by omega)
  let x₀ := p ⟨0, by omega⟩
  let x₁ := p ⟨1, by omega⟩
  let x₂ := p ⟨2, by omega⟩
  let x₃ := p ⟨3, by omega⟩
  have hp_ne : ∀ {r s : Fin k}, r.val ≠ s.val → p r ≠ p s := fun h heq =>
    h (congrArg Fin.val (hp_inj heq))
  have h01 : x₀ ≠ x₁ := hp_ne (by simp only; omega)
  have h02 : x₀ ≠ x₂ := hp_ne (by simp only; omega)
  have h03 : x₀ ≠ x₃ := hp_ne (by simp only; omega)
  have h12 : x₁ ≠ x₂ := hp_ne (by simp only; omega)
  have h13 : x₁ ≠ x₃ := hp_ne (by simp only; omega)
  have h23 : x₂ ≠ x₃ := hp_ne (by simp only; omega)
  let P4 : Finset V := {x₀, x₁, x₂, x₃}
  have hC_eq_P4 : lowCompVerts G C = P4 := by
    ext z
    rw [hp_mem]
    simp only [P4, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
      rcases hi with h | h | h | h
      · left; congr 1; exact Fin.ext h
      · right; left; congr 1; exact Fin.ext h
      · right; right; left; congr 1; exact Fin.ext h
      · right; right; right; congr 1; exact Fin.ext h
    · rintro (rfl | rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
  have hu_not : u ∉ P4 := fun h => by
    have := lowCompVerts_degree_eq_two (hC_eq_P4 ▸ h); unfold IsHigh at hu_hi; omega
  have hv_not : v ∉ P4 := fun h => by
    have := lowCompVerts_degree_eq_two (hC_eq_P4 ▸ h); unfold IsHigh at hv_hi; omega
  have hN0 : G.neighborFinset x₀ = {u, x₁} := hge2'.1
  have hN1 : G.neighborFinset x₁ = {x₀, x₂} := hge2'.2.2 1 (by omega) (by omega)
  have hN2 : G.neighborFinset x₂ = {x₁, x₃} := hge2'.2.2 2 (by omega) (by omega)
  have hN3 : G.neighborFinset x₃ = {x₂, v} := by
    have h := hge2'.2.1
    have h3 : (⟨(lowCompVerts G C).card - 1, by omega⟩ : Fin (lowCompVerts G C).card) =
        ⟨3, by omega⟩ := Fin.ext (by simp only; omega)
    have h2 : (⟨(lowCompVerts G C).card - 2, by omega⟩ : Fin (lowCompVerts G C).card) =
        ⟨2, by omega⟩ := Fin.ext (by simp only; omega)
    rw [h3, h2] at h
    exact h
  let G' := contract4Graph G x₀ x₁ x₂ x₃ u v
  obtain ⟨hcard, hconn', hdeg', htds⟩ :=
    contract4Graph_props hconn hmin h01 h02 h03 h12 h13 h23 hu_not hv_not huv_ne huv_notadj
      hN0 hN1 hN2 hN3
  -- Notice `G'.Adj y z ↔ G.Adj y.1 z.1` whenever at least one of `y, z` has degree 2!
  have hadj_of_low : ∀ (y z : {w : V // w ∉ P4}), G.degree y.1 = 2 →
      (G'.Adj y z ↔ G.Adj y.1 z.1) := by
    intro y z hydeg
    have hyu : y.1 ≠ u := fun h => by rw [h] at hydeg; unfold IsHigh at hu_hi; omega
    have hyv : y.1 ≠ v := fun h => by rw [h] at hydeg; unfold IsHigh at hv_hi; omega
    constructor
    · rintro ⟨_, hG | ⟨h, _⟩ | ⟨h, _⟩⟩
      · exact hG
      · exact (hyu h).elim
      · exact (hyv h).elim
    · intro hG
      exact ⟨fun h => G.loopless.irrefl y.1 (congrArg Subtype.val h ▸ hG), Or.inl hG⟩
  -- Therefore `lowSubgraph G'` is isomorphic to `lowSubgraph G` minus `C`!
  let lift : lowSubgraph G' →g lowSubgraph G :=
    { toFun := fun x => ⟨x.1.1, show G.degree x.1.1 = 2 by rw [← hdeg' x.1]; exact x.2⟩
      map_rel' := fun {a b} h => (hadj_of_low a.1 b.1 (by rw [← hdeg' a.1]; exact a.2)).mp h }
  let liftC : (lowSubgraph G').ConnectedComponent → (lowSubgraph G).ConnectedComponent :=
    ConnectedComponent.map lift
  have hlift_ne_C : ∀ Q' : (lowSubgraph G').ConnectedComponent, liftC Q' ≠ C := by
    intro Q' heq
    obtain ⟨⟨y, hydeg'⟩, hyQ'⟩ := Q'.nonempty_supp
    have hydeg : G.degree y.1 = 2 := by rw [← hdeg' y]; exact hydeg'
    have hy_in_C : y.1 ∈ lowCompVerts G C := by
      refine (mem_lowCompVerts G C y.1).mpr ⟨hydeg, ?_⟩
      rw [← heq, ← (SimpleGraph.ConnectedComponent.mem_supp_iff Q' _).mp hyQ']
      rfl
    rw [hC_eq_P4] at hy_in_C
    exact y.2 hy_in_C
  have hlift_verts : ∀ Q' : (lowSubgraph G').ConnectedComponent,
      lowCompVerts G (liftC Q') = (lowCompVerts G' Q').map ⟨Subtype.val, Subtype.val_injective⟩ := by
    intro Q'
    ext z
    rw [mem_lowCompVerts, Finset.mem_map]
    constructor
    · rintro ⟨hzdeg, hzc⟩
      have hz_not : z ∉ P4 := by
        intro hzP
        apply hlift_ne_C Q'
        rw [← hzc]
        have hzC : z ∈ lowCompVerts G C := hC_eq_P4 ▸ hzP
        exact ((mem_lowCompVerts G C z).mp hzC).2
      have hzdeg' : G'.degree ⟨z, hz_not⟩ = 2 := by rw [hdeg']; exact hzdeg
      refine ⟨⟨z, hz_not⟩, (mem_lowCompVerts G' Q' ⟨z, hz_not⟩).mpr ⟨hzdeg', ?_⟩, rfl⟩
      obtain ⟨⟨y, hydeg'⟩, hyQ'⟩ := Q'.nonempty_supp
      have hydegG : G.degree y.1 = 2 := by rw [← hdeg' y]; exact hydeg'
      have hmk : liftC Q' = (lowSubgraph G).connectedComponentMk ⟨y.1, hydegG⟩ := by
        rw [← (SimpleGraph.ConnectedComponent.mem_supp_iff Q' _).mp hyQ']; rfl
      have hr : (lowSubgraph G).Reachable ⟨z, hzdeg⟩ ⟨y.1, hydegG⟩ :=
        SimpleGraph.ConnectedComponent.exact (hzc.trans hmk)
      rw [← (SimpleGraph.ConnectedComponent.mem_supp_iff Q' _).mp hyQ']
      apply SimpleGraph.ConnectedComponent.eq.mpr
      obtain ⟨q⟩ := hr
      suffices ∀ {a b : {w : V | G.degree w = 2}} (walk : (lowSubgraph G).Walk a b)
          (ha : a.1 ∉ P4) (hb : b.1 ∉ P4),
          (lowSubgraph G').Reachable
            ⟨⟨a.1, ha⟩, show G'.degree ⟨a.1, ha⟩ = 2 by rw [hdeg']; exact a.2⟩
            ⟨⟨b.1, hb⟩, show G'.degree ⟨b.1, hb⟩ = 2 by rw [hdeg']; exact b.2⟩ by
        exact this q hz_not y.2
      intro a b walk
      induction walk with
      | nil => intro ha hb; exact Reachable.refl _
      | @cons a₁ a₂ a₃ h12' _ ih =>
        intro ha1 ha3
        have ha2 : a₂.1 ∉ P4 := by
          intro h2P
          apply ha1
          rw [← hC_eq_P4] at h2P ⊢
          obtain ⟨h2deg, h2c⟩ := (mem_lowCompVerts G C a₂.1).mp h2P
          refine (mem_lowCompVerts G C a₁.1).mpr ⟨a₁.2, ?_⟩
          rw [← h2c]
          exact SimpleGraph.ConnectedComponent.eq.mpr (Adj.reachable h12')
        have hstep : (lowSubgraph G').Adj
            ⟨⟨a₁.1, ha1⟩, show G'.degree ⟨a₁.1, ha1⟩ = 2 by rw [hdeg']; exact a₁.2⟩
            ⟨⟨a₂.1, ha2⟩, show G'.degree ⟨a₂.1, ha2⟩ = 2 by rw [hdeg']; exact a₂.2⟩ :=
          (hadj_of_low ⟨a₁.1, ha1⟩ ⟨a₂.1, ha2⟩ a₁.2).mpr h12'
        exact (Adj.reachable hstep).trans (ih ha2 ha3)
    · rintro ⟨y, hyQ', rfl⟩
      obtain ⟨hydeg', hyc'⟩ := (mem_lowCompVerts G' Q' y).mp hyQ'
      refine ⟨by dsimp; rw [← hdeg' y]; exact hydeg', ?_⟩
      rw [← hyc']; rfl
  have hlift_ext : ∀ Q' : (lowSubgraph G').ConnectedComponent,
      lowCompExtNeighbors G (liftC Q') =
        (lowCompExtNeighbors G' Q').map ⟨Subtype.val, Subtype.val_injective⟩ := by
    intro Q'
    ext w
    rw [mem_lowCompExtNeighbors, Finset.mem_map, hlift_verts Q']
    constructor
    · rintro ⟨hwhi, z, hz, hzw⟩
      obtain ⟨y, hyQ', rfl⟩ := Finset.mem_map.mp hz
      have hw_not : w ∉ P4 := fun hwP => by
        have := lowCompVerts_degree_eq_two (hC_eq_P4 ▸ hwP); omega
      have hydeg : G.degree y.1 = 2 := by rw [← hdeg' y]; exact lowCompVerts_degree_eq_two hyQ'
      refine ⟨⟨w, hw_not⟩, (mem_lowCompExtNeighbors G' Q' ⟨w, hw_not⟩).mpr ?_, rfl⟩
      exact ⟨by rw [hdeg']; exact hwhi, y, hyQ', (hadj_of_low y ⟨w, hw_not⟩ hydeg).mpr hzw⟩
    · rintro ⟨y, hyext, rfl⟩
      obtain ⟨hyhi, z, hzQ', hzy⟩ := (mem_lowCompExtNeighbors G' Q' y).mp hyext
      have hzdeg : G.degree z.1 = 2 := by rw [← hdeg' z]; exact lowCompVerts_degree_eq_two hzQ'
      refine ⟨by dsimp; rw [← hdeg' y]; exact hyhi, z.1, Finset.mem_map.mpr ⟨z, hzQ', rfl⟩,
        (hadj_of_low z y hzdeg).mp hzy⟩
  have hlift_inj : Function.Injective liftC := by
    intro Q₁' Q₂' heq
    obtain ⟨y, hy1⟩ := lowCompVerts_nonempty G' Q₁'
    have hy1' : y.1 ∈ lowCompVerts G (liftC Q₁') := by
      rw [hlift_verts]; exact Finset.mem_map.mpr ⟨y, hy1, rfl⟩
    rw [heq, hlift_verts] at hy1'
    obtain ⟨y', hy2, hyy'⟩ := Finset.mem_map.mp hy1'
    have hy_eq : y' = y := Subtype.ext hyy'
    subst hy_eq
    have h1 := ((mem_lowCompVerts G' Q₁' y').mp hy1).2
    have h2 := ((mem_lowCompVerts G' Q₂' y').mp hy2).2
    exact h1.symm.trans h2
  have hlift_surj : ∀ Q : (lowSubgraph G).ConnectedComponent, Q ≠ C →
      ∃ Q' : (lowSubgraph G').ConnectedComponent, liftC Q' = Q := by
    intro Q hQne
    obtain ⟨z, hzQ⟩ := lowCompVerts_nonempty G Q
    obtain ⟨hzdeg, hzc⟩ := (mem_lowCompVerts G Q z).mp hzQ
    have hz_not : z ∉ P4 := by
      intro hzP
      rw [← hC_eq_P4] at hzP
      exact hQne (hzc.symm.trans ((mem_lowCompVerts G C z).mp hzP).2)
    have hzdeg' : G'.degree ⟨z, hz_not⟩ = 2 := by rw [hdeg']; exact hzdeg
    refine ⟨(lowSubgraph G').connectedComponentMk ⟨⟨z, hz_not⟩, hzdeg'⟩, ?_⟩
    dsimp [liftC]; exact hzc
  have hlift_allzero : ∀ Q' : (lowSubgraph G').ConnectedComponent,
      IsChargedLowCompAllZero G' Q' ↔ IsChargedLowCompAllZero G (liftC Q') := by
    intro Q'
    unfold IsChargedLowCompAllZero
    rw [hlift_verts Q', hlift_ext Q', Finset.card_map, Finset.card_map]
  have hallzero_eq : hyChargedCountAllZero G' + 1 = hyChargedCountAllZero G := by
    rw [hyChargedCountAllZero_eq_card_filter, hyChargedCountAllZero_eq_card_filter]
    have hC_az : IsChargedLowCompAllZero G C := Or.inr (Or.inl (by omega))
    have hsplit : ((componentFinset (lowSubgraph G)).filter (IsChargedLowCompAllZero G)) =
        insert C (((componentFinset (lowSubgraph G')).filter (IsChargedLowCompAllZero G')).image liftC) := by
      ext Q
      simp only [Finset.mem_filter, mem_componentFinset, true_and, Finset.mem_insert, Finset.mem_image]
      constructor
      · intro hQ
        by_cases hQC : Q = C
        · exact Or.inl hQC
        · right
          obtain ⟨Q', rfl⟩ := hlift_surj Q hQC
          exact ⟨Q', (hlift_allzero Q').mpr hQ, rfl⟩
      · rintro (rfl | ⟨Q', hQ', rfl⟩)
        · exact hC_az
        · exact (hlift_allzero Q').mp hQ'
    have hC_not_img : C ∉ (((componentFinset (lowSubgraph G')).filter (IsChargedLowCompAllZero G')).image liftC) := by
      intro hmem
      obtain ⟨Q', _, hQ'⟩ := Finset.mem_image.mp hmem
      exact hlift_ne_C Q' hQ'
    rw [hsplit, Finset.card_insert_of_notMem hC_not_img, Finset.card_image_of_injective _ hlift_inj]
  -- If all other components of `G` are reduced, then `G'` is reduced and `hyChargedCount G' = hyChargedCount G`
  have hred_branch : (∀ Q : (lowSubgraph G).ConnectedComponent, Q ≠ C → IsReducedLowComp G Q) →
      IsReducedLow G' ∧ hyChargedCount G' = hyChargedCount G := by
    intro hall_red
    have hQ'_iff : ∀ Q' : (lowSubgraph G').ConnectedComponent,
        IsReducedLowComp G' Q' ∧ (IsChargedLowComp G' Q' ↔ IsChargedLowComp G (liftC Q')) := by
      intro Q'
      have hQred := hall_red (liftC Q') (hlift_ne_C Q')
      have hvc : (lowCompVerts G (liftC Q')).card = (lowCompVerts G' Q').card := by
        rw [hlift_verts Q', Finset.card_map]
      have hec : (lowCompExtNeighbors G (liftC Q')).card = (lowCompExtNeighbors G' Q').card := by
        rw [hlift_ext Q', Finset.card_map]
      have hadj_fwd : (∃ a ∈ lowCompExtNeighbors G (liftC Q'),
            ∃ b ∈ lowCompExtNeighbors G (liftC Q'), G.Adj a b) →
          (∃ a ∈ lowCompExtNeighbors G' Q', ∃ b ∈ lowCompExtNeighbors G' Q', G'.Adj a b) := by
        rintro ⟨a, ha, b, hb, hab⟩
        rw [hlift_ext Q'] at ha hb
        obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
        obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hb
        exact ⟨a', ha', b', hb', ⟨fun h => by
          have heq : a'.1 = b'.1 := congrArg Subtype.val h
          dsimp at hab
          rw [heq] at hab
          exact G.loopless.irrefl _ hab, Or.inl hab⟩⟩
      have hred' : IsReducedLowComp G' Q' := by
        obtain ⟨hle5, h5, h4⟩ := hQred
        refine ⟨by omega, fun h => by rw [← hec]; exact h5 (by omega), fun h => ?_⟩
        rcases h4 (by omega) with h1 | hadj
        · exact Or.inl (by omega)
        · exact Or.inr (hadj_fwd hadj)
      refine ⟨hred', ?_⟩
      unfold IsChargedLowComp
      rw [← hvc, ← hec]
      constructor
      · rintro (h3 | ⟨h0, h1 | ⟨a', ha', b', hb', hab'⟩⟩ | h1)
        · exact Or.inl h3
        · exact Or.inr (Or.inl ⟨h0, Or.inl h1⟩)
        · -- Here `|Q'| % 4 = 0`, and since `IsReducedLowComp G (liftC Q')`, `|Q| = 4`!
          have hpos := lowCompVerts_card_pos G (liftC Q')
          have hle5 := hQred.1
          have hcard4Q : (lowCompVerts G (liftC Q')).card = 4 := by omega
          exact Or.inr (Or.inl ⟨h0, hQred.2.2 hcard4Q⟩)
        · exact Or.inr (Or.inr h1)
      · rintro (h3 | ⟨h0, h1 | hadj⟩ | h1)
        · exact Or.inl h3
        · exact Or.inr (Or.inl ⟨h0, Or.inl h1⟩)
        · exact Or.inr (Or.inl ⟨h0, Or.inr (hadj_fwd hadj)⟩)
        · exact Or.inr (Or.inr h1)
    refine ⟨fun Q' => (hQ'_iff Q').1, ?_⟩
    rw [hyChargedCount_eq_card_filter, hyChargedCount_eq_card_filter]
    have hC_not_ch : ¬ IsChargedLowComp G C := by
      rw [isChargedLowComp_iff_of_extNeighbors hext, hcard4]
      rintro (h | ⟨_, h | h⟩ | ⟨h, _, _⟩)
      · omega
      · exact huv_ne h
      · exact huv_notadj h
      · omega
    have hbi : (componentFinset (lowSubgraph G)).filter (IsChargedLowComp G) =
        ((componentFinset (lowSubgraph G')).filter (IsChargedLowComp G')).image liftC := by
      ext Q
      simp only [Finset.mem_filter, mem_componentFinset, true_and, Finset.mem_image]
      constructor
      · intro hQ
        have hQne : Q ≠ C := fun h => hC_not_ch (h ▸ hQ)
        obtain ⟨Q', rfl⟩ := hlift_surj Q hQne
        exact ⟨Q', (hQ'_iff Q').2.mpr hQ, rfl⟩
      · rintro ⟨Q', hQ', rfl⟩
        exact (hQ'_iff Q').2.mp hQ'
    rw [hbi, Finset.card_image_of_injective _ hlift_inj]
  -- Transport `G'` to `Fin n'`
  let n' := Fintype.card {w : V // w ∉ P4}
  let eW : {w : V // w ∉ P4} ≃ Fin n' := Fintype.equivFin _
  let H := graphTransport G' eW
  let iso : G' ≃g H := graphTransportIso G' eW
  refine ⟨Fin n', inferInstance, inferInstance, H, inferInstance, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_fin]; exact hcard
  · exact connected_of_iso iso hconn'
  · intro y
    have h1 : H.degree y = G'.degree (iso.symm y) := (iso.symm.degree_eq y).symm
    have h2 : G'.degree (iso.symm y) = G.degree (iso.symm y).1 := hdeg' (iso.symm y)
    have h3 := hmin (iso.symm y).1
    omega
  · refine ⟨iso ⟨u, hu_not⟩, ?_⟩
    have h1 : H.degree (iso ⟨u, hu_not⟩) = G'.degree ⟨u, hu_not⟩ := iso.degree_eq ⟨u, hu_not⟩
    have h2 : G'.degree ⟨u, hu_not⟩ = G.degree u := hdeg' ⟨u, hu_not⟩
    unfold IsHigh at hu_hi
    omega
  · rw [← totalDominationNumber_iso iso]; exact htds
  · rw [← hyChargedCountAllZero_iso iso]; exact hallzero_eq
  · intro hall
    obtain ⟨hredG', hchG'⟩ := hred_branch hall
    exact ⟨(isReducedLow_iso iso).mp hredG', by rw [← hyChargedCount_iso iso]; exact hchG'⟩

/-- **Sublemma 4C (Reducing a single non-reduced low component):**
If every low component of `G` other than `C₀` satisfies `IsReducedLowComp`, then repeatedly
applying 4-path contractions produces a **reduced** graph `H` on `Fin m` with `m + 4*t = |V|`,
`γ_t(G) ≤ γ_t(H) + 2*t`, and `hyChargedCount H ≤ hyChargedCount G`. -/
lemma reduce_single_nonreduced :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Connected → (∀ v : Fin n, 2 ≤ G.degree v) → (∃ v : Fin n, 3 ≤ G.degree v) →
      (∃ C₀ : (lowSubgraph G).ConnectedComponent,
        ∀ Q : (lowSubgraph G).ConnectedComponent, Q ≠ C₀ → IsReducedLowComp G Q) →
      ∃ (m t : ℕ) (H : SimpleGraph (Fin m)) (_ : DecidableRel H.Adj),
        m + 4 * t = n ∧
        H.Connected ∧
        (∀ v : Fin m, 2 ≤ H.degree v) ∧
        (∃ v : Fin m, 3 ≤ H.degree v) ∧
        IsReducedLow H ∧
        totalDominationNumber G ≤ totalDominationNumber H + 2 * t ∧
        hyChargedCount H ≤ hyChargedCount G := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ hconn hmin hhigh ⟨C₀, hother⟩
    by_cases hred0 : IsReducedLowComp G C₀
    · refine ⟨n, 0, G, inferInstance, by omega, hconn, hmin, hhigh, ?_, by omega, le_rfl⟩
      intro Q
      by_cases hQ : Q = C₀
      · subst hQ; exact hred0
      · exact hother Q hQ
    · -- `C₀` is NOT reduced: either `|C₀| ≥ 6`, or `(|C₀| = 5 ∧ |ext| ≠ 1)`, or `|C₀| = 4`
      have hpos := lowCompVerts_card_pos G C₀
      by_cases hlong : 6 ≤ (lowCompVerts G C₀).card ∨
          ((lowCompVerts G C₀).card = 5 ∧ (lowCompExtNeighbors G C₀).card ≠ 1)
      · obtain ⟨W, _, _, G', _, C', hcard, hconn', hmin', hhigh', htds, hhy, _, _, hQother⟩ :=
          contract4_shorten_lowComp hconn hmin hhigh C₀ hlong
        -- Transport `G'` to `Fin (Fintype.card W)`
        let m₀ := Fintype.card W
        let e := Fintype.equivFin W
        let G₁ := graphTransport G' e
        let iso := graphTransportIso G' e
        have hm₀_lt : m₀ < n := by simp only [Fintype.card_fin] at hcard; omega
        have hG₁_other : ∃ C₁ : (lowSubgraph G₁).ConnectedComponent,
            ∀ Q : (lowSubgraph G₁).ConnectedComponent, Q ≠ C₁ → IsReducedLowComp G₁ Q := by
          let eC := connectedComponentEquivOfIso (lowSubgraphIso iso)
          refine ⟨eC C', fun Q₁ hQ₁ => ?_⟩
          have hne' : eC.symm Q₁ ≠ C' := fun h => hQ₁ (by rw [← eC.apply_symm_apply Q₁, h])
          obtain ⟨Q, hQne, hQiff⟩ := hQother (eC.symm Q₁) hne'
          have hredQ' : IsReducedLowComp G' (eC.symm Q₁) := hQiff.mpr (hother Q hQne)
          -- Transfer `IsReducedLowComp` along `iso`
          have hQ₁eq : Q₁ = eC (eC.symm Q₁) := (eC.apply_symm_apply Q₁).symm
          rw [hQ₁eq]
          unfold IsReducedLowComp at hredQ' ⊢
          rw [lowCompVerts_iso iso _, lowCompExtNeighbors_iso iso _, Finset.card_map, Finset.card_map]
          refine ⟨hredQ'.1, hredQ'.2.1, fun h4 => ?_⟩
          rcases hredQ'.2.2 h4 with h1 | ⟨a, ha, b, hb, hab⟩
          · exact Or.inl h1
          · exact Or.inr ⟨iso a, Finset.mem_map.mpr ⟨a, ha, rfl⟩,
              iso b, Finset.mem_map.mpr ⟨b, hb, rfl⟩, (iso.map_rel_iff).2 hab⟩
        have hG₁min : ∀ y : Fin m₀, 2 ≤ G₁.degree y := fun y => by
          have h1 : G₁.degree y = G'.degree (iso.symm y) := (iso.symm.degree_eq y).symm
          have h2 := hmin' (iso.symm y); omega
        have hG₁high : ∃ y : Fin m₀, 3 ≤ G₁.degree y := by
          obtain ⟨y, hy⟩ := hhigh'
          exact ⟨iso y, by have h1 : G₁.degree (iso y) = G'.degree y := iso.degree_eq y; omega⟩
        obtain ⟨m, t, H, _, hmt, hHconn, hHmin, hHhigh, hHred, hHtds, hHhy⟩ :=
          ih m₀ hm₀_lt G₁ (connected_of_iso iso hconn') hG₁min hG₁high hG₁_other
        have htds1 : totalDominationNumber G ≤ totalDominationNumber G₁ + 2 := by
          rw [← totalDominationNumber_iso iso]; exact htds
        have hhy1 : hyChargedCount G₁ = hyChargedCount G := by
          rw [← hyChargedCount_iso iso]; exact hhy
        refine ⟨m, t + 1, H, inferInstance, ?_, hHconn, hHmin, hHhigh, hHred, by omega, by omega⟩
        simp only [Fintype.card_fin] at hcard; omega
      · -- Must have `|C₀| = 4`
        have hcard4 : (lowCompVerts G C₀).card = 4 := by
          by_contra hne4
          apply hred0
          unfold IsReducedLowComp
          push Not at hlong
          refine ⟨by omega, fun h5 => hlong.2 h5, fun h4 => (hne4 h4).elim⟩
        obtain ⟨W, _, _, G', _, hcard, hconn', hmin', hhigh', htds, _, hred_ch⟩ :=
          contract4_p4_nonadj hconn hmin hhigh C₀ hcard4 hred0
        obtain ⟨hred', hch'⟩ := hred_ch hother
        let m := Fintype.card W
        let e := Fintype.equivFin W
        let H := graphTransport G' e
        let iso := graphTransportIso G' e
        have hHmin : ∀ y : Fin m, 2 ≤ H.degree y := fun y => by
          have h1 : H.degree y = G'.degree (iso.symm y) := (iso.symm.degree_eq y).symm
          have h2 := hmin' (iso.symm y); omega
        have hHhigh : ∃ y : Fin m, 3 ≤ H.degree y := by
          obtain ⟨y, hy⟩ := hhigh'
          exact ⟨iso y, by have h1 : H.degree (iso y) = G'.degree y := iso.degree_eq y; omega⟩
        refine ⟨m, 1, H, inferInstance, ?_, connected_of_iso iso hconn', hHmin, hHhigh,
          (isReducedLow_iso iso).mp hred',
          (by rw [← totalDominationNumber_iso iso]; omega),
          (by rw [← hyChargedCount_iso iso, hch'])⟩
        simp only [Fintype.card_fin] at hcard; omega

/-- **Global reduction for `hyChargedCountAllZero`:**
Any connected graph `G` on `Fin n` with `δ ≥ 2, Δ ≥ 3` reduces via 4-path contractions to a
reduced graph `H` on `Fin m` with `m + 4*t = n`, `γ_t(G) ≤ γ_t(H) + 2*t`, and
`hyChargedCount H ≤ hyChargedCountAllZero G`. -/
lemma reduce_all_zero :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Connected → (∀ v : Fin n, 2 ≤ G.degree v) → (∃ v : Fin n, 3 ≤ G.degree v) →
      ∃ (m t : ℕ) (H : SimpleGraph (Fin m)) (_ : DecidableRel H.Adj),
        m + 4 * t = n ∧
        H.Connected ∧
        (∀ v : Fin m, 2 ≤ H.degree v) ∧
        (∃ v : Fin m, 3 ≤ H.degree v) ∧
        IsReducedLow H ∧
        totalDominationNumber G ≤ totalDominationNumber H + 2 * t ∧
        hyChargedCount H ≤ hyChargedCountAllZero G := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ hconn hmin hhigh
    by_cases hred : IsReducedLow G
    · refine ⟨n, 0, G, inferInstance, by omega, hconn, hmin, hhigh, hred, by omega, ?_⟩
      rw [hyChargedCountAllZero_eq_hyChargedCount_of_reduced hred]
    · unfold IsReducedLow at hred
      push Not at hred
      obtain ⟨C₀, hnot_red⟩ := hred
      by_cases hlong : 6 ≤ (lowCompVerts G C₀).card ∨
          ((lowCompVerts G C₀).card = 5 ∧ (lowCompExtNeighbors G C₀).card ≠ 1)
      · obtain ⟨W, _, _, G', _, _, hcard, hconn', hmin', hhigh', htds, _, hallz, _, _⟩ :=
          contract4_shorten_lowComp hconn hmin hhigh C₀ hlong
        let m₀ := Fintype.card W
        let e := Fintype.equivFin W
        let G₁ := graphTransport G' e
        let iso := graphTransportIso G' e
        have hm₀_lt : m₀ < n := by simp only [Fintype.card_fin] at hcard; omega
        have hG₁min : ∀ y : Fin m₀, 2 ≤ G₁.degree y := fun y => by
          have h1 : G₁.degree y = G'.degree (iso.symm y) := (iso.symm.degree_eq y).symm
          have h2 := hmin' (iso.symm y); omega
        have hG₁high : ∃ y : Fin m₀, 3 ≤ G₁.degree y := by
          obtain ⟨y, hy⟩ := hhigh'
          exact ⟨iso y, by have h1 : G₁.degree (iso y) = G'.degree y := iso.degree_eq y; omega⟩
        obtain ⟨m, t, H, _, hmt, hHconn, hHmin, hHhigh, hHred, hHtds, hHhy⟩ :=
          ih m₀ hm₀_lt G₁ (connected_of_iso iso hconn') hG₁min hG₁high
        have htds1 : totalDominationNumber G ≤ totalDominationNumber G₁ + 2 := by
          rw [← totalDominationNumber_iso iso]; exact htds
        have haz1 : hyChargedCountAllZero G₁ = hyChargedCountAllZero G := by
          rw [← hyChargedCountAllZero_iso iso]; exact hallz
        refine ⟨m, t + 1, H, inferInstance, ?_, hHconn, hHmin, hHhigh, hHred, by omega, by omega⟩
        simp only [Fintype.card_fin] at hcard; omega
      · have hcard4 : (lowCompVerts G C₀).card = 4 := by
          by_contra hne4
          apply hnot_red
          unfold IsReducedLowComp
          push Not at hlong
          refine ⟨by omega, fun h5 => hlong.2 h5, fun h4 => (hne4 h4).elim⟩
        obtain ⟨W, _, _, G', _, hcard, hconn', hmin', hhigh', htds, hallz, _⟩ :=
          contract4_p4_nonadj hconn hmin hhigh C₀ hcard4 hnot_red
        let m₀ := Fintype.card W
        let e := Fintype.equivFin W
        let G₁ := graphTransport G' e
        let iso := graphTransportIso G' e
        have hm₀_lt : m₀ < n := by simp only [Fintype.card_fin] at hcard; omega
        have hG₁min : ∀ y : Fin m₀, 2 ≤ G₁.degree y := fun y => by
          have h1 : G₁.degree y = G'.degree (iso.symm y) := (iso.symm.degree_eq y).symm
          have h2 := hmin' (iso.symm y); omega
        have hG₁high : ∃ y : Fin m₀, 3 ≤ G₁.degree y := by
          obtain ⟨y, hy⟩ := hhigh'
          exact ⟨iso y, by have h1 : G₁.degree (iso y) = G'.degree y := iso.degree_eq y; omega⟩
        obtain ⟨m, t, H, _, hmt, hHconn, hHmin, hHhigh, hHred, hHtds, hHhy⟩ :=
          ih m₀ hm₀_lt G₁ (connected_of_iso iso hconn') hG₁min hG₁high
        have htds1 : totalDominationNumber G ≤ totalDominationNumber G₁ + 2 := by
          rw [← totalDominationNumber_iso iso]; exact htds
        have haz1 : hyChargedCountAllZero G₁ + 1 = hyChargedCountAllZero G := by
          rw [← hyChargedCountAllZero_iso iso]; exact hallz
        refine ⟨m, t + 1, H, inferInstance, ?_, hHconn, hHmin, hHhigh, hHred, by omega, by omega⟩
        simp only [Fintype.card_fin] at hcard; omega

end Contract4

/-! ## 5. Henning–Yeo Observations 4–8 and Final Case -/

section Observations

/-- **Universal card-≤-3 low-component transfer lemma (used in Obs 6, 7c, 8, and Final Case):**
Suppose every low component of `G` has order `≤ 3`, `C` is a low component of `G` of order `3`,
and `B'` is a finset of vertices of `G'` such that:
- every low component of `G'` intersecting `B'` has order `≤ 2`;
- a map `g : V' → V` is injective on `{y | G'.degree y = 2 ∧ y ∉ B'}`, sends every such `y`
  to a degree-2 vertex of `G` outside `lowCompVerts G C`, and preserves low-subgraph edges
  (and no low vertex outside `B'` is adjacent to a low vertex in `B'`).
Then every low component of `G'` has order `≤ 3` (hence `IsReducedLow G'`), and
`hyChargedCount G' + 1 ≤ hyChargedCount G`. -/
lemma lowComp_card_le_three_count_of_embed
    {V V' : Type*} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {G' : SimpleGraph V'} [DecidableRel G'.Adj]
    (hle3 : ∀ Q : (lowSubgraph G).ConnectedComponent, (lowCompVerts G Q).card ≤ 3)
    (C : (lowSubgraph G).ConnectedComponent)
    (hC3 : (lowCompVerts G C).card = 3)
    (B' : Finset V')
    (hB'_small : ∀ Q' : (lowSubgraph G').ConnectedComponent,
      (∃ y ∈ lowCompVerts G' Q', y ∈ B') → (lowCompVerts G' Q').card ≤ 2)
    (g : V' → V)
    (hg_inj : ∀ y₁ y₂ : V', G'.degree y₁ = 2 → y₁ ∉ B' → G'.degree y₂ = 2 → y₂ ∉ B' →
      g y₁ = g y₂ → y₁ = y₂)
    (hg_deg : ∀ y : V', G'.degree y = 2 → y ∉ B' → G.degree (g y) = 2)
    (hg_notC : ∀ y : V', G'.degree y = 2 → y ∉ B' → g y ∉ lowCompVerts G C)
    (hg_adj : ∀ y z : V', G'.degree y = 2 → y ∉ B' → G'.degree z = 2 → G'.Adj y z →
      z ∉ B' ∧ G.Adj (g y) (g z)) :
    (∀ Q' : (lowSubgraph G').ConnectedComponent, (lowCompVerts G' Q').card ≤ 3) ∧
    IsReducedLow G' ∧
    hyChargedCount G' + 1 ≤ hyChargedCount G := by
  classical
  -- For any `Q'` disjoint from `B'`, every walk in `lowSubgraph G'` maps to a walk in `lowSubgraph G`.
  have hQ'_embed : ∀ Q' : (lowSubgraph G').ConnectedComponent,
      (∀ y ∈ lowCompVerts G' Q', y ∉ B') →
      ∃ Q : (lowSubgraph G).ConnectedComponent,
        Q ≠ C ∧
        (∀ y ∈ lowCompVerts G' Q', g y ∈ lowCompVerts G Q) ∧
        (lowCompVerts G' Q').card ≤ (lowCompVerts G Q).card := by
    intro Q' hdisj
    obtain ⟨y₀, hy₀⟩ := lowCompVerts_nonempty G' Q'
    obtain ⟨hy₀deg', hy₀c'⟩ := (mem_lowCompVerts G' Q' y₀).mp hy₀
    have hy₀notB : y₀ ∉ B' := hdisj y₀ hy₀
    have hy₀deg : G.degree (g y₀) = 2 := hg_deg y₀ hy₀deg' hy₀notB
    let Q : (lowSubgraph G).ConnectedComponent := (lowSubgraph G).connectedComponentMk ⟨g y₀, hy₀deg⟩
    have hQne : Q ≠ C := by
      intro hQC
      apply hg_notC y₀ hy₀deg' hy₀notB
      exact (mem_lowCompVerts G C (g y₀)).mpr ⟨hy₀deg, hQC⟩
    have hmem : ∀ y ∈ lowCompVerts G' Q', g y ∈ lowCompVerts G Q := by
      intro y hy
      obtain ⟨hydeg', hyc'⟩ := (mem_lowCompVerts G' Q' y).mp hy
      have hynotB : y ∉ B' := hdisj y hy
      have hydeg : G.degree (g y) = 2 := hg_deg y hydeg' hynotB
      refine (mem_lowCompVerts G Q (g y)).mpr ⟨hydeg, ?_⟩
      apply SimpleGraph.ConnectedComponent.eq.mpr
      have hr' : (lowSubgraph G').Reachable ⟨y, hydeg'⟩ ⟨y₀, hy₀deg'⟩ :=
        SimpleGraph.ConnectedComponent.exact (hyc'.trans hy₀c'.symm)
      obtain ⟨w⟩ := hr'
      suffices ∀ {a b : {v : V' | G'.degree v = 2}} (walk : (lowSubgraph G').Walk a b)
          (ha : a.1 ∉ B') (hb : b.1 ∉ B'),
          (lowSubgraph G).Reachable ⟨g a.1, hg_deg a.1 a.2 ha⟩ ⟨g b.1, hg_deg b.1 b.2 hb⟩ by
        exact this w hynotB hy₀notB
      intro a b walk
      induction walk with
      | nil => intro ha hb; exact Reachable.refl _
      | @cons a₁ a₂ a₃ h12 _ ih =>
        intro ha1 ha3
        obtain ⟨ha2, hG12⟩ := hg_adj a₁.1 a₂.1 a₁.2 ha1 a₂.2 h12
        exact (Adj.reachable (show (lowSubgraph G).Adj ⟨g a₁.1, hg_deg a₁.1 a₁.2 ha1⟩ ⟨g a₂.1, hg_deg a₂.1 a₂.2 ha2⟩ from hG12)).trans (ih ha2 ha3)
    have hcard : (lowCompVerts G' Q').card ≤ (lowCompVerts G Q).card := by
      calc (lowCompVerts G' Q').card
          = ((lowCompVerts G' Q').image g).card := by
            rw [Finset.card_image_of_injOn]
            intro a ha b hb hab
            exact hg_inj a b (lowCompVerts_degree_eq_two ha) (hdisj a ha)
              (lowCompVerts_degree_eq_two hb) (hdisj b hb) hab
        _ ≤ (lowCompVerts G Q).card := Finset.card_le_card fun z hz => by
            obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
            exact hmem y hy
    exact ⟨Q, hQne, hmem, hcard⟩
  have hle3' : ∀ Q' : (lowSubgraph G').ConnectedComponent, (lowCompVerts G' Q').card ≤ 3 := by
    intro Q'
    by_cases hB : ∃ y ∈ lowCompVerts G' Q', y ∈ B'
    · have := hB'_small Q' hB; omega
    · push Not at hB
      obtain ⟨Q, _, _, hcard⟩ := hQ'_embed Q' hB
      have := hle3 Q
      omega
  have hred' : IsReducedLow G' := isReducedLow_of_card_le_three hle3'
  -- Count charged (= size 3) components via injection into `filter (card = 3) \ {C}`
  have hcount : hyChargedCount G' + 1 ≤ hyChargedCount G := by
    rw [hyChargedCount_eq_card_filter, hyChargedCount_eq_card_filter]
    let S' := (componentFinset (lowSubgraph G')).filter (IsChargedLowComp G')
    let S := (componentFinset (lowSubgraph G)).filter (IsChargedLowComp G)
    have hC_mem : C ∈ S :=
      Finset.mem_filter.mpr ⟨mem_componentFinset _ C,
        (isChargedLowComp_iff_card_eq_three (hle3 C)).mpr hC3⟩
    have hcard_le : S'.card ≤ (S.erase C).card := by
      have hdisj_of_mem : ∀ Q' ∈ S', ∀ y ∈ lowCompVerts G' Q', y ∉ B' := by
        intro Q' hQ' y hy hyB
        have hch := (Finset.mem_filter.mp hQ').2
        have h3 := (isChargedLowComp_iff_card_eq_three (hle3' Q')).mp hch
        have h2 := hB'_small Q' ⟨y, hy, hyB⟩
        omega
      refine Finset.card_le_card_of_injOn
        (fun Q' => if h : Q' ∈ S' then (hQ'_embed Q' (hdisj_of_mem Q' h)).choose else C)
        ?_ ?_
      · intro Q' hQ'
        have hQ'' : Q' ∈ S' := Finset.mem_coe.mp hQ'
        dsimp only
        rw [dif_pos hQ'']
        have hspec := (hQ'_embed Q' (hdisj_of_mem Q' hQ'')).choose_spec
        have h3' := (isChargedLowComp_iff_card_eq_three (hle3' Q')).mp (Finset.mem_filter.mp hQ'').2
        have h3Q : (lowCompVerts G (hQ'_embed Q' (hdisj_of_mem Q' hQ'')).choose).card = 3 := by
          have := hle3 (hQ'_embed Q' (hdisj_of_mem Q' hQ'')).choose
          have := hspec.2.2
          omega
        exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hspec.1, Finset.mem_filter.mpr
          ⟨mem_componentFinset _ _,
            (isChargedLowComp_iff_card_eq_three (hle3 _)).mpr h3Q⟩⟩)
      · intro Q₁' h₁ Q₂' h₂ heq
        have h₁' : Q₁' ∈ S' := Finset.mem_coe.mp h₁
        have h₂' : Q₂' ∈ S' := Finset.mem_coe.mp h₂
        dsimp only at heq
        rw [dif_pos h₁', dif_pos h₂'] at heq
        let Q := (hQ'_embed Q₁' (hdisj_of_mem Q₁' h₁')).choose
        have hspec1 := (hQ'_embed Q₁' (hdisj_of_mem Q₁' h₁')).choose_spec
        have hspec2 := (hQ'_embed Q₂' (hdisj_of_mem Q₂' h₂')).choose_spec
        have h31 := (isChargedLowComp_iff_card_eq_three (hle3' Q₁')).mp (Finset.mem_filter.mp h₁').2
        have h3Q : (lowCompVerts G Q).card = 3 := by
          have := hle3 Q
          have hleQ : (lowCompVerts G' Q₁').card ≤ (lowCompVerts G Q).card := hspec1.2.2
          omega
        have himg_sub : (lowCompVerts G' Q₁').image g ⊆ lowCompVerts G Q := fun z hz => by
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
          exact hspec1.2.1 y hy
        have himg_card : ((lowCompVerts G' Q₁').image g).card = (lowCompVerts G Q).card := by
          rw [Finset.card_image_of_injOn]
          · omega
          · intro a ha b hb hab
            exact hg_inj a b (lowCompVerts_degree_eq_two ha) (hdisj_of_mem Q₁' h₁' a ha)
              (lowCompVerts_degree_eq_two hb) (hdisj_of_mem Q₁' h₁' b hb) hab
        have himg_eq : (lowCompVerts G' Q₁').image g = lowCompVerts G Q :=
          Finset.eq_of_subset_of_card_le himg_sub (by omega)
        obtain ⟨y₂, hy₂⟩ := lowCompVerts_nonempty G' Q₂'
        have hgy₂ : g y₂ ∈ lowCompVerts G Q := by
          change g y₂ ∈ lowCompVerts G (hQ'_embed Q₁' (hdisj_of_mem Q₁' h₁')).choose
          rw [heq]; exact hspec2.2.1 y₂ hy₂
        rw [← himg_eq] at hgy₂
        obtain ⟨y₁, hy₁, hgy⟩ := Finset.mem_image.mp hgy₂
        have hy_eq : y₁ = y₂ :=
          hg_inj y₁ y₂ (lowCompVerts_degree_eq_two hy₁) (hdisj_of_mem Q₁' h₁' y₁ hy₁)
            (lowCompVerts_degree_eq_two hy₂) (hdisj_of_mem Q₂' h₂' y₂ hy₂) hgy
        subst hy_eq
        exact ((mem_lowCompVerts G' Q₁' y₁).mp hy₁).2.symm.trans
          ((mem_lowCompVerts G' Q₂' y₁).mp hy₂).2
    have herase := Finset.card_erase_add_one hC_mem
    change S'.card + 1 ≤ S.card
    omega
  exact ⟨hle3', hred', hcount⟩

/-- **Henning–Yeo Observation 4a (2-regular subcase):**
If `G` is reduced, `C` is a `P₄` component with distinct adjacent ends `u, v`, and `G - V(C)`
is 2-regular (a cycle), then `2 * totalDominationNumber G ≤ |V| + hyChargedCount G`. -/
lemma obs4a_cycle {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hmin : ∀ v : V, 2 ≤ G.degree v)
    (hhigh : ∃ v : V, 3 ≤ G.degree v)
    (hred : IsReducedLow G)
    (C : (lowSubgraph G).ConnectedComponent)
    (hC4 : (lowCompVerts G C).card = 4)
    {u v : V} (huv_ne : u ≠ v) (huv_adj : G.Adj u v)
    (hext : lowCompExtNeighbors G C = {u, v})
    (hreg : ∀ y : {x : V // x ∉ lowCompVerts G C},
      (G.induce {x : V | x ∉ lowCompVerts G C}).degree y = 2) :
    2 * totalDominationNumber G ≤ Fintype.card V + hyChargedCount G := by
  classical
  let P := lowCompVerts G C
  let G' := G.induce {x : V | x ∉ P}
  obtain ⟨_, p, u₀, v₀, hp_inj, hp_mem, hp_adj, hu₀_hi, hv₀_hi, hext₀, _, hge2⟩ :=
    lowComp_is_path hconn hmin hhigh C
  have hge2' := hge2 (by omega)
  let x₀ := p ⟨0, by omega⟩
  let x₁ := p ⟨1, by omega⟩
  let x₂ := p ⟨2, by omega⟩
  let x₃ := p ⟨3, by omega⟩
  have hP_eq : P = {x₀, x₁, x₂, x₃} := by
    ext z
    change z ∈ lowCompVerts G C ↔ _
    rw [hp_mem]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
      rcases hi with h | h | h | h
      · left; congr 1; exact Fin.ext h
      · right; left; congr 1; exact Fin.ext h
      · right; right; left; congr 1; exact Fin.ext h
      · right; right; right; congr 1; exact Fin.ext h
    · rintro (rfl | rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
  have hu₀v₀_eq : ({u₀, v₀} : Finset V) = {u, v} := hext₀.symm.trans hext
  have hu_hi : IsHigh G u := by
    have : u ∈ ({u₀, v₀} : Finset V) := by rw [hu₀v₀_eq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl <;> assumption
  have hv_hi : IsHigh G v := by
    have : v ∈ ({u₀, v₀} : Finset V) := by rw [hu₀v₀_eq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl <;> assumption
  have hu_not : u ∉ P := fun h => by
    have := lowCompVerts_degree_eq_two h; unfold IsHigh at hu_hi; omega
  have hv_not : v ∉ P := fun h => by
    have := lowCompVerts_degree_eq_two h; unfold IsHigh at hv_hi; omega
  have hx_not_adj_out : ∀ z ∈ P, ∀ w ∉ P, G.Adj z w → w = u ∨ w = v := by
    intro z hz w hw hzw
    have hdegw : 3 ≤ G.degree w := by
      by_contra hlt
      have h2 : G.degree w = 2 := by have := hmin w; omega
      apply hw
      obtain ⟨hzdeg, hzc⟩ := (mem_lowCompVerts G C z).mp hz
      refine (mem_lowCompVerts G C w).mpr ⟨h2, ?_⟩
      rw [← hzc]
      exact SimpleGraph.ConnectedComponent.eq.mpr
        (Adj.reachable (show (lowSubgraph G).Adj ⟨w, h2⟩ ⟨z, hzdeg⟩ from hzw.symm))
    have hw_ext : w ∈ lowCompExtNeighbors G C :=
      (mem_lowCompExtNeighbors G C w).mpr ⟨hdegw, z, hz, hzw⟩
    rw [hext] at hw_ext
    simpa using hw_ext
  -- `G'` is connected
  have hconn' : G'.Connected := by
    have : Nonempty ↑{x : V | x ∉ P} := ⟨⟨u, hu_not⟩⟩
    refine SimpleGraph.Connected.mk fun a b => ?_
    obtain ⟨w⟩ := hconn a.1 b.1
    let proj : V → {x : V // x ∉ P} := fun z => if hz : z ∈ P then ⟨u, hu_not⟩ else ⟨z, hz⟩
    have hstep : ∀ {p₁ p₂ : V}, G.Adj p₁ p₂ → G'.Reachable (proj p₁) (proj p₂) := by
      intro p₁ p₂ h12
      by_cases h1 : p₁ ∈ P
      · by_cases h2 : p₂ ∈ P
        · simp only [proj, dif_pos h1, dif_pos h2]; exact Reachable.refl _
        · simp only [proj, dif_pos h1, dif_neg h2]
          rcases hx_not_adj_out p₁ h1 p₂ h2 h12 with rfl | rfl
          · exact Reachable.refl _
          · exact Adj.reachable huv_adj
      · by_cases h2 : p₂ ∈ P
        · simp only [proj, dif_neg h1, dif_pos h2]
          rcases hx_not_adj_out p₂ h2 p₁ h1 h12.symm with rfl | rfl
          · exact Reachable.refl _
          · exact Adj.reachable huv_adj.symm
        · simp only [proj, dif_neg h1, dif_neg h2]; exact Adj.reachable h12
    have hwalk : ∀ {p₁ p₂ : V} (walk : G.Walk p₁ p₂), G'.Reachable (proj p₁) (proj p₂) := by
      intro p₁ p₂ walk
      induction walk with
      | nil => exact Reachable.refl _
      | cons hadj _ ih => exact (hstep hadj).trans ih
    have hr := hwalk w
    simpa [proj, dif_neg a.2, dif_neg b.2] using hr
  -- Degree in `G` of every vertex outside `P ∪ {u, v}` is 2!
  have hdeg_out : ∀ y : {x : V // x ∉ P}, y.1 ≠ u → y.1 ≠ v → G.degree y.1 = 2 := by
    intro y hyu hyv
    have hmap : (G'.neighborFinset y).map ⟨Subtype.val, Subtype.val_injective⟩ =
        G.neighborFinset y.1 := by
      ext z
      rw [Finset.mem_map, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact (SimpleGraph.mem_neighborFinset G' y w).mp hw
      · intro hyz
        have hz_not : z ∉ P := fun hzP => by
          rcases hx_not_adj_out z hzP y.1 y.2 hyz.symm with h | h
          · exact hyu h
          · exact hyv h
        exact ⟨⟨z, hz_not⟩, (SimpleGraph.mem_neighborFinset G' y ⟨z, hz_not⟩).mpr hyz, rfl⟩
    have hcard := congrArg Finset.card hmap
    rw [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.card_neighborFinset_eq_degree] at hcard
    rw [← hcard]
    exact hreg y
  -- Size of `G'`: `m + 4 = |V|` and `m ≥ 3`
  let m := Fintype.card {x : V // x ∉ P}
  have hm_add : m + 4 = Fintype.card V := by
    have h1 := Fintype.card_subtype_compl (p := fun x : V => x ∈ P)
    have h2 : Fintype.card {x : V // x ∈ P} = 4 := by rw [Fintype.card_coe]; exact hC4
    have h3 : P.card ≤ Fintype.card V := Finset.card_le_univ P
    have hP4 : P.card = 4 := hC4
    dsimp [m]; omega
  have hm3 : 3 ≤ m := by
    have h : G'.degree ⟨u, hu_not⟩ < Fintype.card ↑{x : V | x ∉ P} := G'.degree_lt_card_verts ⟨u, hu_not⟩
    have hu2 : G'.degree ⟨u, hu_not⟩ = 2 := hreg ⟨u, hu_not⟩
    change 3 ≤ Fintype.card ↑{x : V | x ∉ P}; omega
  -- `γ_t(G) ≤ γ_t(G') + 2`
  have htds : totalDominationNumber G ≤ totalDominationNumber G' + 2 := by
    have hiso' : HasNoIsolated G' := hasNoIsolated_of_two_le_degree fun y => by
      have hy2 : G'.degree y = 2 := hreg y; omega
    obtain ⟨D', hD'card, hD'tds⟩ := exists_totalDominationNumber_card_eq hiso'
    let D : Finset V := D'.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ {x₁, x₂}
    have hDtds : IsTotalDominatingSet G D := by
      intro w
      by_cases hwP : w ∈ P
      · rw [hP_eq] at hwP
        simp only [Finset.mem_insert, Finset.mem_singleton] at hwP
        rcases hwP with rfl | rfl | rfl | rfl
        · exact ⟨x₁, Finset.mem_union_right _ (by simp),
            ((hp_adj ⟨0, by omega⟩ ⟨1, by omega⟩).mpr (Or.inl rfl)).symm⟩
        · exact ⟨x₂, Finset.mem_union_right _ (by simp),
            ((hp_adj ⟨1, by omega⟩ ⟨2, by omega⟩).mpr (Or.inl rfl)).symm⟩
        · exact ⟨x₁, Finset.mem_union_right _ (by simp),
            ((hp_adj ⟨2, by omega⟩ ⟨1, by omega⟩).mpr (Or.inr rfl)).symm⟩
        · exact ⟨x₂, Finset.mem_union_right _ (by simp),
            ((hp_adj ⟨3, by omega⟩ ⟨2, by omega⟩).mpr (Or.inr rfl)).symm⟩
      · obtain ⟨d, hdD', hd_adj⟩ := hD'tds ⟨w, hwP⟩
        exact ⟨d.1, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨d, hdD', rfl⟩), hd_adj⟩
    have hle := totalDominationNumber_le hDtds
    have hcardD : D.card ≤ D'.card + 2 := by
      calc D.card
          ≤ (D'.map ⟨Subtype.val, Subtype.val_injective⟩).card + ({x₁, x₂} : Finset V).card :=
            Finset.card_union_le _ _
        _ ≤ D'.card + 2 := by
            rw [Finset.card_map]
            have := Finset.card_le_two (a := x₁) (b := x₂)
            omega
    omega
  -- `G'` is a cycle on `m` vertices, so deleting edge `u-v` makes `V(G') \ {u, v}` a single
  -- connected low component `Q` of `G` with `|Q| = m - 2` and `ext Q = {u, v}`!
  have hQ_exists : ∃ Q : (lowSubgraph G).ConnectedComponent,
      Q ≠ C ∧ (lowCompVerts G Q).card = m - 2 ∧ lowCompExtNeighbors G Q = {u, v} := by
    obtain ⟨_, e, hadj_cyc⟩ := cycle_exists_ordering hconn' hreg
    -- Pick a vertex `z₀` in `V(G') \ {u, v}`
    have hex_z : ∃ z : {x : V // x ∉ P}, z.1 ≠ u ∧ z.1 ≠ v := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ : Finset {x : V // x ∉ P}) ⊆ {⟨u, hu_not⟩, ⟨v, hv_not⟩} := by
        intro z _
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases hzu : z.1 = u
        · left; exact Subtype.ext hzu
        · right; exact Subtype.ext (hall z hzu)
      have := Finset.card_le_card hsub
      rw [Finset.card_univ] at this
      have := Finset.card_le_two (a := (⟨u, hu_not⟩ : {x : V // x ∉ P})) (b := ⟨v, hv_not⟩)
      dsimp [m] at hm3; omega
    obtain ⟨z₀, hz₀u, hz₀v⟩ := hex_z
    let Q := (lowSubgraph G).connectedComponentMk ⟨z₀.1, hdeg_out z₀ hz₀u hz₀v⟩
    -- Every vertex of `V(G') \ {u, v}` is in `Q`!
    -- Since `G'` is a cycle `C_m` and `u, v` are adjacent in `G'`, they are consecutive on the cycle,
    -- so `V(G') \ {u, v}` is a single path of length `m - 2`!
    have hcycle_path : ∀ (z : {x : V // x ∉ P}) (hzu : z.1 ≠ u) (hzv : z.1 ≠ v),
        (lowSubgraph G).Reachable ⟨z.1, hdeg_out z hzu hzv⟩
          ⟨z₀.1, hdeg_out z₀ hz₀u hz₀v⟩ := by
      -- On the cycle `e : Fin m ≃ V(G')`, `u' = e a` and `v' = e b` are adjacent, so `a` and `b`
      -- are adjacent mod `m`. Deleting `{a, b}` leaves a single interval of `Fin m`, hence connected!
      let a := e.symm ⟨u, hu_not⟩
      let b := e.symm ⟨v, hv_not⟩
      have hab_ne : a ≠ b := fun h => huv_ne (congrArg Subtype.val (e.symm.injective h))
      have hab_adj : G'.Adj (e a) (e b) := by
        rw [e.apply_symm_apply, e.apply_symm_apply]; exact huv_adj
      -- In `C_m`, the neighbors of `e a` are `e (a + 1)` and `e (a - 1)`
      have hnb_cyc : ∀ i : Fin m,
          G'.neighborFinset (e i) =
            {e ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩,
             e ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩} := by
        intro i
        let i_next : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
        let i_prev : Fin m := ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
        have h1 : G'.Adj (e i) (e i_next) := hadj_cyc i
        have h2 : G'.Adj (e i) (e i_prev) := by
          have hstep := hadj_cyc i_prev
          have hnext_prev : (⟨(i_prev.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i := by
            apply Fin.ext; dsimp [i_prev]
            have hi := i.isLt
            by_cases hi0 : i.val = 0
            · rw [hi0]; simp [Nat.sub_add_cancel (show 1 ≤ m by omega)]
            · have hadd : i.val + m - 1 = m + (i.val - 1) := by omega
              have hlt1 : i.val - 1 < m := by omega
              have hge1 : 1 ≤ i.val := by omega
              rw [hadd, Nat.add_mod_left, Nat.mod_eq_of_lt hlt1,
                Nat.sub_add_cancel hge1, Nat.mod_eq_of_lt hi]
          change G'.Adj (e i_prev) (e ⟨(i_prev.val + 1) % m, Nat.mod_lt _ (by omega)⟩) at hstep
          rw [hnext_prev] at hstep
          exact hstep.symm
        have hne_np : e i_next ≠ e i_prev := by
          intro h
          have heq := congrArg Fin.val (e.injective h)
          dsimp [i_next, i_prev] at heq
          have hi := i.isLt
          have h1m : (i.val + 1) % m = if i.val + 1 < m then i.val + 1 else 0 := by
            by_cases hlt : i.val + 1 < m
            · rw [if_pos hlt, Nat.mod_eq_of_lt hlt]
            · rw [if_neg hlt]
              have h1eq : i.val + 1 = m := by omega
              rw [h1eq, Nat.mod_self]
          have h2m : (i.val + m - 1) % m = if i.val = 0 then m - 1 else i.val - 1 := by
            by_cases h0 : i.val = 0
            · rw [if_pos h0, h0, zero_add, Nat.mod_eq_of_lt (by omega)]
            · rw [if_neg h0]; have : i.val + m - 1 = m + (i.val - 1) := by omega
              rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [h1m, h2m] at heq
          split_ifs at heq <;> omega
        have hsub : ({e i_next, e i_prev} : Finset {x : V // x ∉ P}) ⊆ G'.neighborFinset (e i) := by
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact (SimpleGraph.mem_neighborFinset G' _ _).mpr h1
          · exact (SimpleGraph.mem_neighborFinset G' _ _).mpr h2
        symm
        apply Finset.eq_of_subset_of_card_le hsub
        rw [Finset.card_pair hne_np, SimpleGraph.card_neighborFinset_eq_degree, hreg (e i)]
      -- So `b = a + 1` or `b = a - 1` (mod `m`). Pick `s : Fin m` so `{a, b} = {s, s + 1}`.
      have hconsec : ∃ s : Fin m,
          ({a, b} : Finset (Fin m)) = {s, ⟨(s.val + 1) % m, Nat.mod_lt _ (by omega)⟩} := by
        have hb_mem : e b ∈ G'.neighborFinset (e a) := (SimpleGraph.mem_neighborFinset G' _ _).mpr hab_adj
        rw [hnb_cyc a] at hb_mem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb_mem
        rcases hb_mem with h1 | h2
        · refine ⟨a, ?_⟩; rw [e.injective h1]
        · let s : Fin m := ⟨(a.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
          have hs1 : (⟨(s.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = a := by
            apply Fin.ext; dsimp [s]
            have ha := a.isLt
            by_cases ha0 : a.val = 0
            · rw [ha0]; simp [Nat.sub_add_cancel (show 1 ≤ m by omega)]
            · have ha_m : a.val < m := ha
              have hadd : a.val + m - 1 = m + (a.val - 1) := by omega
              have hlt1 : a.val - 1 < m := by omega
              have hge1 : 1 ≤ a.val := by omega
              rw [hadd, Nat.add_mod_left, Nat.mod_eq_of_lt hlt1,
                Nat.sub_add_cancel hge1, Nat.mod_eq_of_lt ha_m]
          refine ⟨s, ?_⟩
          rw [e.injective h2, hs1, Finset.pair_comm]
      obtain ⟨s, hs_eq⟩ := hconsec
      -- Every vertex `e ⟨(s.val + 2 + t) % m, _⟩` for `0 ≤ t < m - 2` is distinct from `u, v`
      -- and reachable from `e ⟨(s.val + 2) % m, _⟩` in `lowSubgraph G`!
      let idx : ℕ → Fin m := fun t => ⟨(s.val + 2 + t) % m, Nat.mod_lt _ (by omega)⟩
      have hidx_not : ∀ t < m - 2, (e (idx t)).1 ≠ u ∧ (e (idx t)).1 ≠ v := by
        intro t ht
        have hnot_ab : idx t ∉ ({a, b} : Finset (Fin m)) := by
          rw [hs_eq]
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          constructor <;> intro heq
          · have hv := congrArg Fin.val heq; dsimp [idx] at hv
            have hs := s.isLt
            have : (s.val + 2 + t) % m ≠ s.val := by
              by_cases hlt : s.val + 2 + t < m
              · rw [Nat.mod_eq_of_lt hlt]; omega
              · have : s.val + 2 + t = m + (s.val + 2 + t - m) := by omega
                rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
            exact this hv
          · have hv := congrArg Fin.val heq; dsimp [idx] at hv
            have hs := s.isLt
            have h1 : (s.val + 2 + t) % m ≠ (s.val + 1) % m := by
              by_cases hlt1 : s.val + 1 < m
              · rw [Nat.mod_eq_of_lt hlt1]
                by_cases hlt2 : s.val + 2 + t < m
                · rw [Nat.mod_eq_of_lt hlt2]; omega
                · have : s.val + 2 + t = m + (s.val + 2 + t - m) := by omega
                  rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
              · have hs_eq' : s.val = m - 1 := by omega
                rw [hs_eq', Nat.sub_add_cancel (by omega), Nat.mod_self]
                have : m - 1 + 2 + t = m + (1 + t) := by omega
                rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
            exact h1 hv
        constructor <;> intro h
        · apply hnot_ab
          have : idx t = a := e.injective (by rw [e.apply_symm_apply]; exact Subtype.ext h)
          rw [this]; simp
        · apply hnot_ab
          have : idx t = b := e.injective (by rw [e.apply_symm_apply]; exact Subtype.ext h)
          rw [this]; simp
      have hidx_reach : ∀ t (ht : t < m - 2),
          (lowSubgraph G).Reachable
            ⟨(e (idx t)).1, hdeg_out _ (hidx_not t ht).1 (hidx_not t ht).2⟩
            ⟨(e (idx 0)).1, hdeg_out _ (hidx_not 0 (by omega)).1 (hidx_not 0 (by omega)).2⟩ := by
        intro t
        induction t with
        | zero => intro _; exact Reachable.refl _
        | succ t ih =>
          intro ht
          have hstep : G'.Adj (e (idx t)) (e (idx (t + 1))) := by
            have h : G'.Adj (e (idx t)) (e ⟨((idx t).val + 1) % m, Nat.mod_lt _ (by omega)⟩) := hadj_cyc (idx t)
            have heq : (⟨((idx t).val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = idx (t + 1) := by
              apply Fin.ext; dsimp [idx]
              rw [Nat.mod_add_mod, add_assoc]
            rw [heq] at h; exact h
          exact (Adj.reachable (show (lowSubgraph G).Adj
            ⟨(e (idx (t + 1))).1, hdeg_out _ (hidx_not (t + 1) ht).1 (hidx_not (t + 1) ht).2⟩
            ⟨(e (idx t)).1, hdeg_out _ (hidx_not t (by omega)).1 (hidx_not t (by omega)).2⟩
            from hstep.symm)).trans (ih (by omega))
      -- Any `z` with `z.1 ≠ u, v` is `e (idx t)` for some `t < m - 2`
      have hfind_t : ∀ z : {x : V // x ∉ P}, z.1 ≠ u → z.1 ≠ v →
          ∃ t < m - 2, e (idx t) = z := by
        intro z hzu hzv
        let i := e.symm z
        have hi_not : i ∉ ({a, b} : Finset (Fin m)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          constructor <;> intro h
          · exact hzu (congrArg Subtype.val (e.symm.injective h))
          · exact hzv (congrArg Subtype.val (e.symm.injective h))
        rw [hs_eq] at hi_not
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi_not
        let t := (i.val + m - (s.val + 2) % m) % m
        have ht_eq : idx t = i := by
          apply Fin.ext; dsimp [idx, t]
          have hi := i.isLt; have hs := s.isLt
          have h1 : (s.val + 2) % m < m := Nat.mod_lt _ (by omega)
          rw [Nat.add_mod (s.val + 2), Nat.mod_mod, Nat.add_mod_mod]
          have hi_m : i.val < m := hi
          have hsum : (s.val + 2) % m + (i.val + m - (s.val + 2) % m) = m + i.val := by omega
          rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt hi_m]
        have ht_lt : t < m - 2 := by
          by_contra hge
          have ht_m : t < m := Nat.mod_lt _ (by omega)
          have hcases : t = m - 2 ∨ t = m - 1 := by omega
          rcases hcases with ht2 | ht1
          · apply hi_not.1
            rw [← ht_eq]; apply Fin.ext; dsimp [idx]
            rw [ht2]
            have hs := s.isLt
            have : s.val + 2 + (m - 2) = m + s.val := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hs]
          · apply hi_not.2
            rw [← ht_eq]; apply Fin.ext; dsimp [idx]
            rw [ht1]
            have hs := s.isLt
            have : s.val + 2 + (m - 1) = m + (s.val + 1) := by omega
            rw [this, Nat.add_mod_left]
        exact ⟨t, ht_lt, by rw [ht_eq, e.apply_symm_apply]⟩
      intro z hzu hzv
      obtain ⟨tz, htz, hzeq⟩ := hfind_t z hzu hzv
      obtain ⟨t0, ht0, h0eq⟩ := hfind_t z₀ hz₀u hz₀v
      have hr1 := hidx_reach tz htz
      have hr2 := (hidx_reach t0 ht0).symm
      have hr := hr1.trans hr2
      convert hr using 1 <;> (apply Subtype.ext; simp [hzeq, h0eq])
    -- Now compute `lowCompVerts G Q`, `Q ≠ C`, `|Q| = m - 2`, and `ext Q = {u, v}`
    have hQne : Q ≠ C := by
      intro hQC
      have hzC : z₀.1 ∈ lowCompVerts G C :=
        (mem_lowCompVerts G C z₀.1).mpr ⟨hdeg_out z₀ hz₀u hz₀v, hQC⟩
      exact z₀.2 hzC
    have hQ_verts : lowCompVerts G Q =
        ((Finset.univ : Finset {x : V // x ∉ P}).filter fun z => z.1 ≠ u ∧ z.1 ≠ v).map
          ⟨Subtype.val, Subtype.val_injective⟩ := by
      ext w
      rw [mem_lowCompVerts, Finset.mem_map]
      constructor
      · rintro ⟨hwdeg, hwc⟩
        have hw_not_P : w ∉ P := fun hwP =>
          hQne (hwc.symm.trans ((mem_lowCompVerts G C w).mp hwP).2)
        have hwu : w ≠ u := fun h => by rw [h] at hwdeg; unfold IsHigh at hu_hi; omega
        have hwv : w ≠ v := fun h => by rw [h] at hwdeg; unfold IsHigh at hv_hi; omega
        exact ⟨⟨w, hw_not_P⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwu, hwv⟩, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨_, hzu, hzv⟩ := Finset.mem_filter.mp hz
        refine ⟨hdeg_out z hzu hzv, ?_⟩
        exact SimpleGraph.ConnectedComponent.eq.mpr (hcycle_path z hzu hzv)
    have hQ_card : (lowCompVerts G Q).card = m - 2 := by
      rw [hQ_verts, Finset.card_map]
      have heq : ((Finset.univ : Finset {x : V // x ∉ P}).filter fun z => z.1 ≠ u ∧ z.1 ≠ v) =
          Finset.univ \ {⟨u, hu_not⟩, ⟨v, hv_not⟩} := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
          Finset.mem_insert, Finset.mem_singleton, not_or, Subtype.ext_iff]
      rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Finset.card_pair (fun h => huv_ne (congrArg Subtype.val h))]
    have hQ_ext : lowCompExtNeighbors G Q = {u, v} := by
      ext w
      rw [mem_lowCompExtNeighbors]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hwhi, y, hyQ, hyw⟩
        rw [hQ_verts] at hyQ
        obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hyQ
        obtain ⟨_, hzu, hzv⟩ := Finset.mem_filter.mp hz
        have hw_not_P : w ∉ P := fun hwP => by
          have := lowCompVerts_degree_eq_two hwP; omega
        by_contra hnot
        push Not at hnot
        have h2w : G.degree w = 2 := hdeg_out ⟨w, hw_not_P⟩ hnot.1 hnot.2
        omega
      · rintro (hw | hw)
        · subst w
          have hcard2 : (G'.neighborFinset ⟨u, hu_not⟩).card = 2 := by
            rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hreg ⟨u, hu_not⟩
          have hv_mem : (⟨v, hv_not⟩ : {x : V // x ∉ P}) ∈ G'.neighborFinset ⟨u, hu_not⟩ :=
            (SimpleGraph.mem_neighborFinset G' _ _).mpr huv_adj
          have hne_emp : ((G'.neighborFinset ⟨u, hu_not⟩).erase ⟨v, hv_not⟩).Nonempty := by
            rw [← Finset.card_pos]
            have := Finset.card_erase_add_one hv_mem
            omega
          obtain ⟨y, hy⟩ := hne_emp
          have hyv : y ≠ ⟨v, hv_not⟩ := (Finset.mem_erase.mp hy).1
          have hyu_adj : G'.Adj ⟨u, hu_not⟩ y :=
            (SimpleGraph.mem_neighborFinset G' _ _).mp (Finset.mem_of_mem_erase hy)
          have hyu : y.1 ≠ u := fun h => G.loopless.irrefl u (h ▸ hyu_adj.symm)
          have hyv' : y.1 ≠ v := fun h => hyv (Subtype.ext h)
          refine ⟨hu_hi, y.1, ?_, hyu_adj.symm⟩
          rw [hQ_verts]
          exact Finset.mem_map.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyu, hyv'⟩, rfl⟩
        · subst w
          have hcard2 : (G'.neighborFinset ⟨v, hv_not⟩).card = 2 := by
            rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hreg ⟨v, hv_not⟩
          have hu_mem : (⟨u, hu_not⟩ : {x : V // x ∉ P}) ∈ G'.neighborFinset ⟨v, hv_not⟩ :=
            (SimpleGraph.mem_neighborFinset G' _ _).mpr huv_adj.symm
          have hne_emp : ((G'.neighborFinset ⟨v, hv_not⟩).erase ⟨u, hu_not⟩).Nonempty := by
            rw [← Finset.card_pos]
            have := Finset.card_erase_add_one hu_mem
            omega
          obtain ⟨y, hy⟩ := hne_emp
          have hyu : y ≠ ⟨u, hu_not⟩ := (Finset.mem_erase.mp hy).1
          have hyv_adj : G'.Adj ⟨v, hv_not⟩ y :=
            (SimpleGraph.mem_neighborFinset G' _ _).mp (Finset.mem_of_mem_erase hy)
          have hyv : y.1 ≠ v := fun h => G.loopless.irrefl v (h ▸ hyv_adj.symm)
          have hyu' : y.1 ≠ u := fun h => hyu (Subtype.ext h)
          refine ⟨hv_hi, y.1, ?_, hyv_adj.symm⟩
          rw [hQ_verts]
          exact Finset.mem_map.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyu', hyv⟩, rfl⟩
    exact ⟨Q, hQne, hQ_card, hQ_ext⟩
  obtain ⟨Q, hQne, hQ_card, hQ_ext⟩ := hQ_exists
  -- Since `IsReducedLow G`, `|Q| ≤ 4` (if `|Q| = 5`, `|ext Q| = 1`, contradicting `u ≠ v`)!
  have hQ_le4 : (lowCompVerts G Q).card ≤ 4 := by
    have hredQ := hred Q
    by_contra hgt
    have h5 : (lowCompVerts G Q).card = 5 := by have := hredQ.1; omega
    have h1 := hredQ.2.1 h5
    rw [hQ_ext, Finset.card_pair huv_ne] at h1
    omega
  -- `C` is charged, so `hyChargedCount G ≥ 1`; if `m = 5` or `m = 6`, `Q` is also charged, so `≥ 2`!
  have hC_ch : IsChargedLowComp G C := by
    rw [isChargedLowComp_iff_of_extNeighbors hext, hC4]
    exact Or.inr (Or.inl ⟨rfl, Or.inr huv_adj⟩)
  have hhy1 : 1 ≤ hyChargedCount G := by
    rw [hyChargedCount_eq_card_filter]
    exact Finset.card_pos.mpr ⟨C, Finset.mem_filter.mpr ⟨mem_componentFinset _ C, hC_ch⟩⟩
  have hcyc : totalDominationNumber G' ≤ 2 * (m / 4) + min (m % 4) 2 :=
    totalDominationNumber_cycle_exact_upper hconn' hreg
  have hm_cases : m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
  rcases hm_cases with hm3' | hm4' | hm5' | hm6'
  · rw [hm3'] at hcyc; omega
  · rw [hm4'] at hcyc; omega
  · have hQ_ch : IsChargedLowComp G Q := by
      rw [isChargedLowComp_iff_of_extNeighbors hQ_ext]
      left; omega
    have hhy2 : 2 ≤ hyChargedCount G := by
      rw [hyChargedCount_eq_card_filter]
      have hsub : ({C, Q} : Finset _) ⊆ (componentFinset (lowSubgraph G)).filter (IsChargedLowComp G) := by
        intro K hK
        simp only [Finset.mem_insert, Finset.mem_singleton] at hK
        rcases hK with hK | hK
        · rw [hK]; exact Finset.mem_filter.mpr ⟨mem_componentFinset _ C, hC_ch⟩
        · rw [hK]; exact Finset.mem_filter.mpr ⟨mem_componentFinset _ Q, hQ_ch⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_pair hQne.symm] at this
      exact this
    rw [hm5'] at hcyc; omega
  · have hQ_ch : IsChargedLowComp G Q := by
      rw [isChargedLowComp_iff_of_extNeighbors hQ_ext]
      exact Or.inr (Or.inl ⟨by omega, Or.inr huv_adj⟩)
    have hhy2 : 2 ≤ hyChargedCount G := by
      rw [hyChargedCount_eq_card_filter]
      have hsub : ({C, Q} : Finset _) ⊆ (componentFinset (lowSubgraph G)).filter (IsChargedLowComp G) := by
        intro K hK
        simp only [Finset.mem_insert, Finset.mem_singleton] at hK
        rcases hK with hK | hK
        · rw [hK]; exact Finset.mem_filter.mpr ⟨mem_componentFinset _ C, hC_ch⟩
        · rw [hK]; exact Finset.mem_filter.mpr ⟨mem_componentFinset _ Q, hQ_ch⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_pair hQne.symm] at this
      exact this
    rw [hm6'] at hcyc; omega

set_option maxHeartbeats 400000 in
/-- **Henning–Yeo Observation 4a (`Δ(G - V(C)) ≥ 3` subcase):**
Deletes `P₄` component `C` with distinct adjacent ends `u, v`, applies `reduce_single_nonreduced`
to produce a strictly smaller reduced graph `H` on `Fin m` with `m + 4*t + 4 = n`,
`hyChargedCount H ≤ hyChargedCount G`, and `γ_t(G) ≤ γ_t(H) + 2*t + 2`. -/
lemma obs4a_high {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hconn : G.Connected) (hmin : ∀ v : Fin n, 2 ≤ G.degree v)
    (hhigh : ∃ v : Fin n, 3 ≤ G.degree v)
    (hred : IsReducedLow G)
    (C : (lowSubgraph G).ConnectedComponent)
    (hC4 : (lowCompVerts G C).card = 4)
    {u v : Fin n} (huv_ne : u ≠ v) (huv_adj : G.Adj u v)
    (hext : lowCompExtNeighbors G C = {u, v})
    (hhigh' : ∃ y : {x : Fin n // x ∉ lowCompVerts G C},
      3 ≤ (G.induce {x : Fin n | x ∉ lowCompVerts G C}).degree y) :
    ∃ (m t : ℕ) (H : SimpleGraph (Fin m)) (_ : DecidableRel H.Adj),
      m + 4 * t + 4 = n ∧
      H.Connected ∧
      (∀ y : Fin m, 2 ≤ H.degree y) ∧
      (∃ y : Fin m, 3 ≤ H.degree y) ∧
      IsReducedLow H ∧
      totalDominationNumber G ≤ totalDominationNumber H + 2 * t + 2 ∧
      hyChargedCount H ≤ hyChargedCount G := by
  classical
  let P := lowCompVerts G C
  let G' := G.induce {x : Fin n | x ∉ P}
  obtain ⟨_, p, u₀, v₀, _, hp_mem, hp_adj, hu₀_hi, hv₀_hi, hext₀, _, hge2⟩ :=
    lowComp_is_path hconn hmin hhigh C
  have hge2' := hge2 (by omega)
  let x₀ := p ⟨0, by omega⟩
  let x₁ := p ⟨1, by omega⟩
  let x₂ := p ⟨2, by omega⟩
  let x₃ := p ⟨3, by omega⟩
  have hP_eq : P = {x₀, x₁, x₂, x₃} := by
    ext z
    change z ∈ lowCompVerts G C ↔ _
    rw [hp_mem]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
      rcases hi with h | h | h | h
      · left; congr 1; exact Fin.ext h
      · right; left; congr 1; exact Fin.ext h
      · right; right; left; congr 1; exact Fin.ext h
      · right; right; right; congr 1; exact Fin.ext h
    · rintro (rfl | rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
  have hu₀v₀_eq : ({u₀, v₀} : Finset (Fin n)) = {u, v} := hext₀.symm.trans hext
  have hu_hi : IsHigh G u := by
    have : u ∈ ({u₀, v₀} : Finset (Fin n)) := by rw [hu₀v₀_eq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl <;> assumption
  have hv_hi : IsHigh G v := by
    have : v ∈ ({u₀, v₀} : Finset (Fin n)) := by rw [hu₀v₀_eq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl <;> assumption
  have hu_not : u ∉ P := fun h => by
    have := lowCompVerts_degree_eq_two h; unfold IsHigh at hu_hi; omega
  have hv_not : v ∉ P := fun h => by
    have := lowCompVerts_degree_eq_two h; unfold IsHigh at hv_hi; omega
  have hx_not_adj_out : ∀ z ∈ P, ∀ w ∉ P, G.Adj z w → w = u ∨ w = v := by
    intro z hz w hw hzw
    have hdegw : 3 ≤ G.degree w := by
      by_contra hlt
      have h2 : G.degree w = 2 := by have := hmin w; omega
      apply hw
      obtain ⟨hzdeg, hzc⟩ := (mem_lowCompVerts G C z).mp hz
      refine (mem_lowCompVerts G C w).mpr ⟨h2, ?_⟩
      rw [← hzc]
      exact SimpleGraph.ConnectedComponent.eq.mpr
        (Adj.reachable (show (lowSubgraph G).Adj ⟨w, h2⟩ ⟨z, hzdeg⟩ from hzw.symm))
    have hw_ext : w ∈ lowCompExtNeighbors G C :=
      (mem_lowCompExtNeighbors G C w).mpr ⟨hdegw, z, hz, hzw⟩
    rw [hext] at hw_ext
    simpa using hw_ext
  -- Cardinality of `G'`
  have hcard' : Fintype.card {x : Fin n // x ∉ P} + 4 = n := by
    have h1 := Fintype.card_subtype_compl (p := fun x : Fin n => x ∈ P)
    have h2 : Fintype.card {x : Fin n // x ∈ P} = 4 := by rw [Fintype.card_coe]; exact hC4
    have h3 : P.card ≤ Fintype.card (Fin n) := Finset.card_le_univ P
    have hP4 : P.card = 4 := hC4
    simp only [Fintype.card_fin] at h1 h3
    omega
  -- Degrees in `G'`
  have hdeg_out : ∀ y : {x : Fin n // x ∉ P}, y.1 ≠ u → y.1 ≠ v → G'.degree y = G.degree y.1 := by
    intro y hyu hyv
    have hmap : (G'.neighborFinset y).map ⟨Subtype.val, Subtype.val_injective⟩ =
        G.neighborFinset y.1 := by
      ext z
      rw [Finset.mem_map, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨w, hw, rfl⟩; exact (SimpleGraph.mem_neighborFinset G' y w).mp hw
      · intro hyz
        have hz_not : z ∉ P := fun hzP => by
          rcases hx_not_adj_out z hzP y.1 y.2 hyz.symm with h | h
          · exact hyu h
          · exact hyv h
        exact ⟨⟨z, hz_not⟩, (SimpleGraph.mem_neighborFinset G' y ⟨z, hz_not⟩).mpr hyz, rfl⟩
    have hcard := congrArg Finset.card hmap
    rw [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.card_neighborFinset_eq_degree] at hcard
    exact hcard
  have hdeg_uv_ge : ∀ y : {x : Fin n // x ∉ P}, y.1 = u ∨ y.1 = v → 2 ≤ G'.degree y := by
    intro y hyv
    -- `y` has at most 1 neighbor in `P`! (Since `u₀ ≠ v₀`, `x₀` is the unique neighbor of `u₀` in `P`
    -- and `x₃` is the unique neighbor of `v₀` in `P`.)
    have hu₀_ne_v₀ : u₀ ≠ v₀ := by
      intro h; rw [h, Finset.pair_eq_singleton] at hu₀v₀_eq
      have := congrArg Finset.card hu₀v₀_eq
      rw [Finset.card_singleton, Finset.card_pair huv_ne] at this; omega
    have hP_nbr_le1 : ((G.neighborFinset y.1).filter (· ∈ P)).card ≤ 1 := by
      have hsub : (G.neighborFinset y.1).filter (· ∈ P) ⊆
          if y.1 = u₀ then {x₀} else {x₃} := by
        intro z hz
        obtain ⟨hzN, hzP⟩ := Finset.mem_filter.mp hz
        have hzy : G.Adj z y.1 := ((SimpleGraph.mem_neighborFinset G y.1 z).mp hzN).symm
        rw [hP_eq] at hzP
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzP
        have hy_not_P : y.1 ∉ P := y.2
        have hx0_in : x₀ ∈ P := (hp_mem _).mpr ⟨_, rfl⟩
        have hx1_in : x₁ ∈ P := (hp_mem _).mpr ⟨_, rfl⟩
        have hx2_in : x₂ ∈ P := (hp_mem _).mpr ⟨_, rfl⟩
        have hx3_in : x₃ ∈ P := (hp_mem _).mpr ⟨_, rfl⟩
        rcases hzP with rfl | rfl | rfl | rfl
        · have hyN : y.1 ∈ G.neighborFinset x₀ := (SimpleGraph.mem_neighborFinset G _ _).mpr hzy
          rw [hge2'.1] at hyN
          simp only [Finset.mem_insert, Finset.mem_singleton] at hyN
          rcases hyN with rfl | h1
          · simp
          · exact (hy_not_P (h1 ▸ hx1_in)).elim
        · have hyN : y.1 ∈ G.neighborFinset x₁ := (SimpleGraph.mem_neighborFinset G _ _).mpr hzy
          have hN1 := hge2'.2.2 1 (by omega) (by omega)
          rw [hN1] at hyN
          simp only [Finset.mem_insert, Finset.mem_singleton] at hyN
          rcases hyN with h | h <;> exact (hy_not_P (h ▸ (hp_mem _).mpr ⟨_, rfl⟩)).elim
        · have hyN : y.1 ∈ G.neighborFinset x₂ := (SimpleGraph.mem_neighborFinset G _ _).mpr hzy
          have hN2 := hge2'.2.2 2 (by omega) (by omega)
          rw [hN2] at hyN
          simp only [Finset.mem_insert, Finset.mem_singleton] at hyN
          rcases hyN with h | h <;> exact (hy_not_P (h ▸ (hp_mem _).mpr ⟨_, rfl⟩)).elim
        · have hyN : y.1 ∈ G.neighborFinset x₃ := (SimpleGraph.mem_neighborFinset G _ _).mpr hzy
          have h3 : (⟨(lowCompVerts G C).card - 1, by omega⟩ : Fin (lowCompVerts G C).card) =
              ⟨3, by omega⟩ := Fin.ext (by simp only; omega)
          have hN3 := hge2'.2.1
          rw [h3] at hN3
          rw [hN3] at hyN
          simp only [Finset.mem_insert, Finset.mem_singleton] at hyN
          rcases hyN with h | rfl
          · exact (hy_not_P (h ▸ (hp_mem _).mpr ⟨_, rfl⟩)).elim
          · simp [hu₀_ne_v₀.symm]
      calc ((G.neighborFinset y.1).filter (· ∈ P)).card
          ≤ (if y.1 = u₀ then ({x₀} : Finset (Fin n)) else {x₃}).card := Finset.card_le_card hsub
        _ = 1 := by split_ifs <;> simp
    have hmap : (G'.neighborFinset y).map ⟨Subtype.val, Subtype.val_injective⟩ =
        (G.neighborFinset y.1).filter (· ∉ P) := by
      ext z
      rw [Finset.mem_map, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨(SimpleGraph.mem_neighborFinset G' y w).mp hw, w.2⟩
      · rintro ⟨hyz, hznot⟩
        exact ⟨⟨z, hznot⟩, (SimpleGraph.mem_neighborFinset G' y ⟨z, hznot⟩).mpr hyz, rfl⟩
    have hsplit := Finset.card_filter_add_card_filter_not (s := G.neighborFinset y.1) (p := (· ∈ P))
    have hcard_eq : (G'.neighborFinset y).card = ((G.neighborFinset y.1).filter (· ∉ P)).card := by
      rw [← hmap, Finset.card_map]
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hcard_eq hsplit
    have hhi : 3 ≤ G.degree y.1 := by
      rcases hyv with h | h <;> rw [h]
      · exact hu_hi
      · exact hv_hi
    omega
  have hmin' : ∀ y : {x : Fin n // x ∉ P}, 2 ≤ G'.degree y := fun y => by
    by_cases hyu : y.1 = u
    · exact hdeg_uv_ge y (Or.inl hyu)
    · by_cases hyv : y.1 = v
      · exact hdeg_uv_ge y (Or.inr hyv)
      · rw [hdeg_out y hyu hyv]; exact hmin y.1
  -- Connectivity of `G'`
  have hconn' : G'.Connected := by
    have : Nonempty ↑{x : Fin n | x ∉ P} := ⟨⟨u, hu_not⟩⟩
    refine SimpleGraph.Connected.mk fun a b => ?_
    obtain ⟨w⟩ := hconn a.1 b.1
    let proj : Fin n → {x : Fin n // x ∉ P} := fun z => if hz : z ∈ P then ⟨u, hu_not⟩ else ⟨z, hz⟩
    have hstep : ∀ {p₁ p₂ : Fin n}, G.Adj p₁ p₂ → G'.Reachable (proj p₁) (proj p₂) := by
      intro p₁ p₂ h12
      by_cases h1 : p₁ ∈ P
      · by_cases h2 : p₂ ∈ P
        · simp only [proj, dif_pos h1, dif_pos h2]; exact Reachable.refl _
        · simp only [proj, dif_pos h1, dif_neg h2]
          rcases hx_not_adj_out p₁ h1 p₂ h2 h12 with rfl | rfl
          · exact Reachable.refl _
          · exact Adj.reachable huv_adj
      · by_cases h2 : p₂ ∈ P
        · simp only [proj, dif_neg h1, dif_pos h2]
          rcases hx_not_adj_out p₂ h2 p₁ h1 h12.symm with rfl | rfl
          · exact Reachable.refl _
          · exact Adj.reachable huv_adj.symm
        · simp only [proj, dif_neg h1, dif_neg h2]; exact Adj.reachable h12
    have hwalk : ∀ {p₁ p₂ : Fin n} (walk : G.Walk p₁ p₂), G'.Reachable (proj p₁) (proj p₂) := by
      intro p₁ p₂ walk
      induction walk with
      | nil => exact Reachable.refl _
      | cons hadj _ ih => exact (hstep hadj).trans ih
    have hr := hwalk w
    simpa [proj, dif_neg a.2, dif_neg b.2] using hr
  -- TDS lifting `γ_t(G) ≤ γ_t(G') + 2`
  have htds' : totalDominationNumber G ≤ totalDominationNumber G' + 2 := by
    have hiso' : HasNoIsolated G' := hasNoIsolated_of_two_le_degree hmin'
    obtain ⟨D', hD'card, hD'tds⟩ := exists_totalDominationNumber_card_eq hiso'
    let D : Finset (Fin n) := D'.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ {x₁, x₂}
    have hDtds : IsTotalDominatingSet G D := by
      intro w
      by_cases hwP : w ∈ P
      · rw [hP_eq] at hwP
        simp only [Finset.mem_insert, Finset.mem_singleton] at hwP
        rcases hwP with rfl | rfl | rfl | rfl
        · exact ⟨x₁, Finset.mem_union_right _ (by simp), ((hp_adj ⟨0, by omega⟩ ⟨1, by omega⟩).mpr (Or.inl rfl)).symm⟩
        · exact ⟨x₂, Finset.mem_union_right _ (by simp), ((hp_adj ⟨1, by omega⟩ ⟨2, by omega⟩).mpr (Or.inl rfl)).symm⟩
        · exact ⟨x₁, Finset.mem_union_right _ (by simp), ((hp_adj ⟨2, by omega⟩ ⟨1, by omega⟩).mpr (Or.inr rfl)).symm⟩
        · exact ⟨x₂, Finset.mem_union_right _ (by simp), ((hp_adj ⟨3, by omega⟩ ⟨2, by omega⟩).mpr (Or.inr rfl)).symm⟩
      · obtain ⟨d, hdD', hd_adj⟩ := hD'tds ⟨w, hwP⟩
        exact ⟨d.1, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨d, hdD', rfl⟩), hd_adj⟩
    have hle := totalDominationNumber_le hDtds
    have hcardD : D.card ≤ D'.card + 2 := by
      calc D.card
          ≤ (D'.map ⟨Subtype.val, Subtype.val_injective⟩).card + ({x₁, x₂} : Finset (Fin n)).card :=
            Finset.card_union_le _ _
        _ ≤ D'.card + 2 := by
            rw [Finset.card_map]
            have := Finset.card_le_two (a := x₁) (b := x₂)
            omega
    omega
  -- Now analyze low components of `G'`: at most ONE component `C₀` contains `u'` or `v'`!
  have hC_ch : IsChargedLowComp G C := by
    rw [isChargedLowComp_iff_of_extNeighbors hext, hC4]
    exact Or.inr (Or.inl ⟨rfl, Or.inr huv_adj⟩)
  -- Helper: transport `G'` to `Fin m₀` and finish via `reduce_single_nonreduced` or directly
  let m₀ := Fintype.card {x : Fin n // x ∉ P}
  let eW : {x : Fin n // x ∉ P} ≃ Fin m₀ := Fintype.equivFin _
  let G₁ := graphTransport G' eW
  let iso : G' ≃g G₁ := graphTransportIso G' eW
  have hG₁min : ∀ y : Fin m₀, 2 ≤ G₁.degree y := fun y => by
    have h1 : G₁.degree y = G'.degree (iso.symm y) := (iso.symm.degree_eq y).symm
    have h2 := hmin' (iso.symm y); omega
  have hG₁high : ∃ y : Fin m₀, 3 ≤ G₁.degree y := by
    obtain ⟨y, hy⟩ := hhigh'
    have hy' : 3 ≤ G'.degree y := hy
    exact ⟨iso y, by have h1 : G₁.degree (iso y) = G'.degree y := iso.degree_eq y; omega⟩
  have hG₁tds : totalDominationNumber G ≤ totalDominationNumber G₁ + 2 := by
    rw [← totalDominationNumber_iso iso]; exact htds'
  -- Check whether `u'` or `v'` became degree 2 in `G'`
  by_cases huv_low : G'.degree ⟨u, hu_not⟩ = 2 ∨ G'.degree ⟨v, hv_not⟩ = 2
  · -- Pick the unique low component `C₀` of `G'` containing whichever of `u', v'` has degree 2!
    have hC₀_ex : ∃ C₀ : (lowSubgraph G').ConnectedComponent,
        (G'.degree ⟨u, hu_not⟩ = 2 → (⟨u, hu_not⟩ : {x : Fin n // x ∉ P}) ∈ lowCompVerts G' C₀) ∧
        (G'.degree ⟨v, hv_not⟩ = 2 → (⟨v, hv_not⟩ : {x : Fin n // x ∉ P}) ∈ lowCompVerts G' C₀) := by
      rcases huv_low with hu2 | hv2
      · refine ⟨(lowSubgraph G').connectedComponentMk ⟨⟨u, hu_not⟩, hu2⟩,
          fun _ => (mem_lowCompVerts G' _ _).mpr ⟨hu2, rfl⟩,
          fun hv2 => (mem_lowCompVerts G' _ _).mpr ⟨hv2, ?_⟩⟩
        exact SimpleGraph.ConnectedComponent.eq.mpr
          (Adj.reachable (show (lowSubgraph G').Adj ⟨⟨v, hv_not⟩, hv2⟩ ⟨⟨u, hu_not⟩, hu2⟩ from huv_adj.symm))
      · refine ⟨(lowSubgraph G').connectedComponentMk ⟨⟨v, hv_not⟩, hv2⟩,
          fun hu2 => (mem_lowCompVerts G' _ _).mpr ⟨hu2, ?_⟩,
          fun _ => (mem_lowCompVerts G' _ _).mpr ⟨hv2, rfl⟩⟩
        exact SimpleGraph.ConnectedComponent.eq.mpr
          (Adj.reachable (show (lowSubgraph G').Adj ⟨⟨u, hu_not⟩, hu2⟩ ⟨⟨v, hv_not⟩, hv2⟩ from huv_adj))
    obtain ⟨C₀, huC₀, hvC₀⟩ := hC₀_ex
    let S : Finset (Fin n) := Finset.univ.filter fun z =>
      ∃ h : z ∉ P, (⟨z, h⟩ : {x : Fin n // x ∉ P}) ∉ lowCompVerts G' C₀
    have hS_notP : ∀ z ∈ S, z ∉ P := fun z hz => (Finset.mem_filter.mp hz).2.choose
    have hS_notC₀ : ∀ (z : {x : Fin n // x ∈ S}),
        (⟨z.1, hS_notP z.1 z.2⟩ : {x : Fin n // x ∉ P}) ∉ lowCompVerts G' C₀ := fun z =>
      (Finset.mem_filter.mp z.2).2.choose_spec
    let f : {z : Fin n // z ∈ S} ↪ {x : Fin n // x ∉ P} :=
      ⟨fun z => ⟨z.1, hS_notP z.1 z.2⟩,
        fun _ _ h => Subtype.ext (congrArg (Subtype.val : {x : Fin n // x ∉ P} → Fin n) h)⟩
    have hdeg2_iff : ∀ z : {x : Fin n // x ∈ S}, G.degree z.1 = 2 ↔ G'.degree (f z) = 2 := by
      intro z
      by_cases hzu : z.1 = u
      · have hne2' : G'.degree (f z) ≠ 2 := fun h2 => by
          apply hS_notC₀ z
          have h1 : (⟨z.1, hS_notP z.1 z.2⟩ : {x : Fin n // x ∉ P}) = ⟨u, hu_not⟩ := Subtype.ext hzu
          change G'.degree ⟨z.1, hS_notP z.1 z.2⟩ = 2 at h2
          rw [h1] at h2 ⊢
          exact huC₀ h2
        have hne2 : G.degree z.1 ≠ 2 := by rw [hzu]; unfold IsHigh at hu_hi; omega
        tauto
      · by_cases hzv : z.1 = v
        · have hne2' : G'.degree (f z) ≠ 2 := fun h2 => by
            apply hS_notC₀ z
            have h1 : (⟨z.1, hS_notP z.1 z.2⟩ : {x : Fin n // x ∉ P}) = ⟨v, hv_not⟩ := Subtype.ext hzv
            change G'.degree ⟨z.1, hS_notP z.1 z.2⟩ = 2 at h2
            rw [h1] at h2 ⊢
            exact hvC₀ h2
          have hne2 : G.degree z.1 ≠ 2 := by rw [hzv]; unfold IsHigh at hv_hi; omega
          tauto
        · rw [hdeg_out (f z) hzu hzv]; rfl
    have htr := lowComp_transfer_count (G := G) (G' := G') S f
      hdeg2_iff
      (fun z => by
        have h1 := hdeg2_iff z
        have h2 := hmin z.1
        have h3 := hmin' (f z)
        omega)
      (fun _ _ => Iff.rfl)
      (fun z hzdeg w hzw => by
        have hzu : z.1 ≠ u := fun h => by rw [h] at hzdeg; unfold IsHigh at hu_hi; omega
        have hzv : z.1 ≠ v := fun h => by rw [h] at hzdeg; unfold IsHigh at hv_hi; omega
        have hw_not_P : w ∉ P := fun hwP => by
          rcases hx_not_adj_out w hwP z.1 (hS_notP z.1 z.2) hzw.symm with h | h
          · exact hzu h
          · exact hzv h
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw_not_P, fun hwC₀ => ?_⟩
        apply hS_notC₀ z
        obtain ⟨hwdeg', hwc'⟩ := (mem_lowCompVerts G' C₀ ⟨w, hw_not_P⟩).mp hwC₀
        have hzdeg' : G'.degree (f z) = 2 := (hdeg2_iff z).mp hzdeg
        refine (mem_lowCompVerts G' C₀ (f z)).mpr ⟨hzdeg', ?_⟩
        rw [← hwc']
        exact SimpleGraph.ConnectedComponent.eq.mpr
          (Adj.reachable (show (lowSubgraph G').Adj ⟨f z, hzdeg'⟩ ⟨⟨w, hw_not_P⟩, hwdeg'⟩ from hzw)))
      (fun z hzdeg' w hzw' => by
        have hw_notC₀ : w ∉ lowCompVerts G' C₀ := fun hwC₀ => by
          apply hS_notC₀ z
          obtain ⟨hwdeg', hwc'⟩ := (mem_lowCompVerts G' C₀ w).mp hwC₀
          refine (mem_lowCompVerts G' C₀ (f z)).mpr ⟨hzdeg', ?_⟩
          rw [← hwc']
          exact SimpleGraph.ConnectedComponent.eq.mpr
            (Adj.reachable (show (lowSubgraph G').Adj ⟨f z, hzdeg'⟩ ⟨w, hwdeg'⟩ from hzw'))
        have hwS : w.1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2, hw_notC₀⟩
        exact ⟨⟨w.1, hwS⟩, Subtype.ext rfl⟩)
    -- Every `Q' ≠ C₀` intersects `f '' S`, hence is reduced!
    have hpart_G' : ∀ Q' : (lowSubgraph G').ConnectedComponent,
        Q' ≠ C₀ ↔ (∃ x : {z : Fin n // z ∈ S}, f x ∈ lowCompVerts G' Q') := by
      intro Q'
      constructor
      · intro hne
        obtain ⟨y, hyQ'⟩ := lowCompVerts_nonempty G' Q'
        have hy_notC₀ : y ∉ lowCompVerts G' C₀ := fun hyC₀ =>
          hne (((mem_lowCompVerts G' Q' y).mp hyQ').2.symm.trans
            ((mem_lowCompVerts G' C₀ y).mp hyC₀).2)
        have hyS : y.1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2, hy_notC₀⟩
        exact ⟨⟨y.1, hyS⟩, hyQ'⟩
      · rintro ⟨x, hxQ'⟩ rfl
        exact hS_notC₀ x hxQ'
    have hother_G' : ∀ Q' : (lowSubgraph G').ConnectedComponent, Q' ≠ C₀ → IsReducedLowComp G' Q' := by
      intro Q' hne
      obtain ⟨Q, _, _, _, hred_iff, _⟩ := htr.1 Q' ((hpart_G' Q').mp hne)
      exact hred_iff.mpr (hred Q)
    -- Charged count: `hyChargedCount G' ≤ hyChargedCount G`
    have hhy_le : hyChargedCount G' ≤ hyChargedCount G := by
      rw [hyChargedCount_eq_card_filter, hyChargedCount_eq_card_filter]
      have hsplit' : ((componentFinset (lowSubgraph G')).filter (IsChargedLowComp G')).card ≤
          ((componentFinset (lowSubgraph G')).filter fun Q' =>
            Q' ≠ C₀ ∧ IsChargedLowComp G' Q').card + 1 := by
        have hsub : (componentFinset (lowSubgraph G')).filter (IsChargedLowComp G') ⊆
            insert C₀ ((componentFinset (lowSubgraph G')).filter fun Q' =>
              Q' ≠ C₀ ∧ IsChargedLowComp G' Q') := by
          intro Q' hQ'
          rw [Finset.mem_insert]
          by_cases hQ : Q' = C₀
          · exact Or.inl hQ
          · exact Or.inr (Finset.mem_filter.mpr
              ⟨mem_componentFinset _ Q', hQ, (Finset.mem_filter.mp hQ').2⟩)
        calc ((componentFinset (lowSubgraph G')).filter (IsChargedLowComp G')).card
            ≤ (insert C₀ ((componentFinset (lowSubgraph G')).filter fun Q' =>
                Q' ≠ C₀ ∧ IsChargedLowComp G' Q')).card := Finset.card_le_card hsub
          _ ≤ _ + 1 := Finset.card_insert_le _ _
      have heq' : ((componentFinset (lowSubgraph G')).filter fun Q' =>
            Q' ≠ C₀ ∧ IsChargedLowComp G' Q') =
          ((componentFinset (lowSubgraph G')).filter fun Q' =>
            (∃ x : {z : Fin n // z ∈ S}, f x ∈ lowCompVerts G' Q') ∧ IsChargedLowComp G' Q') := by
        ext Q'; simp [hpart_G']
      have hsub_G : ((componentFinset (lowSubgraph G)).filter fun Q =>
            (∃ z ∈ lowCompVerts G Q, z ∈ S) ∧ IsChargedLowComp G Q) ⊆
          ((componentFinset (lowSubgraph G)).filter (IsChargedLowComp G)).erase C := by
        intro Q hQ
        obtain ⟨_, ⟨z, hzQ, hzS⟩, hch⟩ := Finset.mem_filter.mp hQ
        have hQne : Q ≠ C := fun h => by rw [h] at hzQ; exact hS_notP z hzS hzQ
        exact Finset.mem_erase.mpr ⟨hQne, Finset.mem_filter.mpr ⟨mem_componentFinset _ Q, hch⟩⟩
      have hC_mem : C ∈ (componentFinset (lowSubgraph G)).filter (IsChargedLowComp G) :=
        Finset.mem_filter.mpr ⟨mem_componentFinset _ C, hC_ch⟩
      have hle_erase := Finset.card_le_card hsub_G
      have herase := Finset.card_erase_add_one hC_mem
      have htr_card :
          ((componentFinset (lowSubgraph G')).filter fun Q' =>
            (∃ x : {z : Fin n // z ∈ S}, f x ∈ lowCompVerts G' Q') ∧ IsChargedLowComp G' Q').card =
          ((componentFinset (lowSubgraph G)).filter fun Q =>
            (∃ z ∈ lowCompVerts G Q, z ∈ S) ∧ IsChargedLowComp G Q).card := by
        have h := htr.2.1
        refine (congrArg Finset.card (Finset.filter_congr_decidable _ _ _)).trans ?_
        exact h.trans (congrArg Finset.card (Finset.filter_congr_decidable _ _ _))
      rw [← heq'] at htr_card
      omega
    -- Apply `reduce_single_nonreduced` to `G₁`
    have hG₁_other : ∃ C₁ : (lowSubgraph G₁).ConnectedComponent,
        ∀ Q : (lowSubgraph G₁).ConnectedComponent, Q ≠ C₁ → IsReducedLowComp G₁ Q := by
      let eC := connectedComponentEquivOfIso (lowSubgraphIso iso)
      refine ⟨eC C₀, fun Q₁ hQ₁ => ?_⟩
      have hne' : eC.symm Q₁ ≠ C₀ := fun h => hQ₁ (by rw [← eC.apply_symm_apply Q₁, h])
      have hredQ' := hother_G' (eC.symm Q₁) hne'
      have hQ₁eq : Q₁ = eC (eC.symm Q₁) := (eC.apply_symm_apply Q₁).symm
      rw [hQ₁eq]
      unfold IsReducedLowComp at hredQ' ⊢
      rw [lowCompVerts_iso iso _, lowCompExtNeighbors_iso iso _, Finset.card_map, Finset.card_map]
      refine ⟨hredQ'.1, hredQ'.2.1, fun h4 => ?_⟩
      rcases hredQ'.2.2 h4 with h1 | ⟨a, ha, b, hb, hab⟩
      · exact Or.inl h1
      · exact Or.inr ⟨iso a, Finset.mem_map.mpr ⟨a, ha, rfl⟩,
          iso b, Finset.mem_map.mpr ⟨b, hb, rfl⟩, (iso.map_rel_iff).2 hab⟩
    obtain ⟨m, t, H, _, hmt, hHconn, hHmin, hHhigh, hHred, hHtds, hHhy⟩ :=
      reduce_single_nonreduced m₀ G₁ (connected_of_iso iso hconn') hG₁min hG₁high hG₁_other
    have hhy1 : hyChargedCount G₁ ≤ hyChargedCount G := by
      rw [← hyChargedCount_iso iso]; exact hhy_le
    refine ⟨m, t, H, inferInstance, ?_, hHconn, hHmin, hHhigh, hHred, by omega, by omega⟩
    dsimp [m₀] at hmt; omega
  · -- Neither `u'` nor `v'` has degree 2 in `G'`: `G'` is ALREADY reduced and `hyChargedCount G' < hyChargedCount G`!
    push Not at huv_low
    let S : Finset (Fin n) := Finset.univ \ P
    have hS_notP : ∀ z ∈ S, z ∉ P := fun z hz => (Finset.mem_sdiff.mp hz).2
    let f : {z : Fin n // z ∈ S} ↪ {x : Fin n // x ∉ P} :=
      ⟨fun z => ⟨z.1, hS_notP z.1 z.2⟩,
        fun _ _ h => Subtype.ext (congrArg (Subtype.val : {x : Fin n // x ∉ P} → Fin n) h)⟩
    have hdeg2_iff : ∀ z : {x : Fin n // x ∈ S}, G.degree z.1 = 2 ↔ G'.degree (f z) = 2 := by
      intro z
      by_cases hzu : z.1 = u
      · have h1 : G.degree z.1 ≠ 2 := by rw [hzu]; unfold IsHigh at hu_hi; omega
        have h2 : G'.degree (f z) ≠ 2 := by
          have : f z = ⟨u, hu_not⟩ := Subtype.ext hzu; rw [this]; exact huv_low.1
        tauto
      · by_cases hzv : z.1 = v
        · have h1 : G.degree z.1 ≠ 2 := by rw [hzv]; unfold IsHigh at hv_hi; omega
          have h2 : G'.degree (f z) ≠ 2 := by
            have : f z = ⟨v, hv_not⟩ := Subtype.ext hzv; rw [this]; exact huv_low.2
          tauto
        · rw [hdeg_out (f z) hzu hzv]; rfl
    have htr := lowComp_transfer_count (G := G) (G' := G') S f
      hdeg2_iff
      (fun z => by have := hdeg2_iff z; have := hmin z.1; have := hmin' (f z); omega)
      (fun _ _ => Iff.rfl)
      (fun z hzdeg w hzw => by
        have hzu : z.1 ≠ u := fun h => by rw [h] at hzdeg; unfold IsHigh at hu_hi; omega
        have hzv : z.1 ≠ v := fun h => by rw [h] at hzdeg; unfold IsHigh at hv_hi; omega
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hwP => ?_⟩
        rcases hx_not_adj_out w hwP z.1 (hS_notP z.1 z.2) hzw.symm with h | h
        · exact hzu h
        · exact hzv h)
      (fun _ _ w _ => ⟨⟨w.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, w.2⟩⟩, Subtype.ext rfl⟩)
    have hall_G' : ∀ Q' : (lowSubgraph G').ConnectedComponent,
        ∃ x : {z : Fin n // z ∈ S}, f x ∈ lowCompVerts G' Q' := fun Q' => by
      obtain ⟨y, hyQ'⟩ := lowCompVerts_nonempty G' Q'
      exact ⟨⟨y.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, y.2⟩⟩, hyQ'⟩
    have hred' : IsReducedLow G' := fun Q' => by
      obtain ⟨Q, _, _, _, hred_iff, _⟩ := htr.1 Q' (hall_G' Q')
      exact hred_iff.mpr (hred Q)
    have hhy_le : hyChargedCount G' ≤ hyChargedCount G := by
      rw [hyChargedCount_eq_card_filter, hyChargedCount_eq_card_filter]
      have heq' : (componentFinset (lowSubgraph G')).filter (IsChargedLowComp G') =
          (componentFinset (lowSubgraph G')).filter fun Q' =>
            (∃ x : {z : Fin n // z ∈ S}, f x ∈ lowCompVerts G' Q') ∧ IsChargedLowComp G' Q' := by
        ext Q'
        simp only [Finset.mem_filter, mem_componentFinset, true_and]
        exact ⟨fun h => ⟨hall_G' Q', h⟩, fun h => h.2⟩
      have htr_card :
          ((componentFinset (lowSubgraph G')).filter fun Q' =>
            (∃ x : {z : Fin n // z ∈ S}, f x ∈ lowCompVerts G' Q') ∧ IsChargedLowComp G' Q').card =
          ((componentFinset (lowSubgraph G)).filter fun Q =>
            (∃ z ∈ lowCompVerts G Q, z ∈ S) ∧ IsChargedLowComp G Q).card := by
        have h := htr.2.1
        refine (congrArg Finset.card (Finset.filter_congr_decidable _ _ _)).trans ?_
        exact h.trans (congrArg Finset.card (Finset.filter_congr_decidable _ _ _))
      rw [heq', htr_card]
      exact Finset.card_le_card fun Q hQ =>
        Finset.mem_filter.mpr ⟨mem_componentFinset _ Q, (Finset.mem_filter.mp hQ).2.2⟩
    refine ⟨m₀, 0, G₁, inferInstance, ?_, connected_of_iso iso hconn', hG₁min, hG₁high,
      (isReducedLow_iso iso).mp hred', by omega, by rw [← hyChargedCount_iso iso]; exact hhy_le⟩
    dsimp [m₀]; omega

/-- **Henning–Yeo Observation 4b (`u = v`):**
Deletes `C ∪ {v}` (5 vertices) from `G` and attaches the diamond gadget `Z` (4 vertices) to
`A = N_G(v) \ {v₀, v₃}`, producing a reduced graph `H` on `Fin (n - 1)` with
`hyChargedCount H + 1 = hyChargedCount G` and `γ_t(G) ≤ γ_t(H) + 1`. -/
lemma obs4b_same_end {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hconn : G.Connected) (hmin : ∀ v : Fin n, 2 ≤ G.degree v)
    (hhigh : ∃ v : Fin n, 3 ≤ G.degree v)
    (hred : IsReducedLow G)
    (C : (lowSubgraph G).ConnectedComponent)
    (hC4 : (lowCompVerts G C).card = 4)
    {v : Fin n} (hext : lowCompExtNeighbors G C = {v}) :
    ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (_ : DecidableRel H.Adj),
      m + 1 = n ∧
      H.Connected ∧
      (∀ y : Fin m, 2 ≤ H.degree y) ∧
      (∃ y : Fin m, 3 ≤ H.degree y) ∧
      IsReducedLow H ∧
      totalDominationNumber G ≤ totalDominationNumber H + 1 ∧
      hyChargedCount H + 1 = hyChargedCount G := by
  classical
  let P := lowCompVerts G C
  obtain ⟨_, p, u₀, v₀, hp_inj, hp_mem, hp_adj, hu₀_hi, _, hext₀, _, hge2⟩ :=
    lowComp_is_path hconn hmin hhigh C
  have hu₀_eq : u₀ = v := by
    have : u₀ ∈ ({v} : Finset (Fin n)) := by rw [← hext, hext₀]; simp
    exact Finset.mem_singleton.mp this
  have hv₀_eq : v₀ = v := by
    have : v₀ ∈ ({v} : Finset (Fin n)) := by rw [← hext, hext₀]; simp
    exact Finset.mem_singleton.mp this
  subst u₀; subst v₀
  have hge2' := hge2 (by omega)
  let x₀ := p ⟨0, by omega⟩
  let x₁ := p ⟨1, by omega⟩
  let x₂ := p ⟨2, by omega⟩
  let x₃ := p ⟨3, by omega⟩
  have hP_eq : P = {x₀, x₁, x₂, x₃} := by
    ext z
    change z ∈ lowCompVerts G C ↔ _
    rw [hp_mem]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
      rcases hi with h | h | h | h
      · left; congr 1; exact Fin.ext h
      · right; left; congr 1; exact Fin.ext h
      · right; right; left; congr 1; exact Fin.ext h
      · right; right; right; congr 1; exact Fin.ext h
    · rintro (rfl | rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
  have hv_not_P : v ∉ P := fun h => by
    have := lowCompVerts_degree_eq_two h; unfold IsHigh at hu₀_hi; omega
  let R : Finset (Fin n) := insert v P
  have hR_card : R.card = 5 := by
    rw [Finset.card_insert_of_notMem hv_not_P, hC4]
  have hx0_v : G.Adj x₀ v := (SimpleGraph.mem_neighborFinset G _ _).mp (by rw [hge2'.1]; simp)
  have hx3_v : G.Adj x₃ v := by
    have h := hge2'.2.1
    have h3 : (⟨(lowCompVerts G C).card - 1, by omega⟩ : Fin (lowCompVerts G C).card) =
        ⟨3, by omega⟩ := Fin.ext (by simp only; omega)
    rw [h3] at h
    exact (SimpleGraph.mem_neighborFinset G _ _).mp (by rw [h]; simp)
  have hx_not_adj_out : ∀ z ∈ P, ∀ w ∉ P, G.Adj z w → w = v := by
    intro z hz w hw hzw
    have hdegw : 3 ≤ G.degree w := by
      by_contra hlt
      have h2 : G.degree w = 2 := by have := hmin w; omega
      apply hw
      obtain ⟨hzdeg, hzc⟩ := (mem_lowCompVerts G C z).mp hz
      refine (mem_lowCompVerts G C w).mpr ⟨h2, ?_⟩
      rw [← hzc]
      exact SimpleGraph.ConnectedComponent.eq.mpr
        (Adj.reachable (show (lowSubgraph G).Adj ⟨w, h2⟩ ⟨z, hzdeg⟩ from hzw.symm))
    have hw_ext : w ∈ lowCompExtNeighbors G C :=
      (mem_lowCompExtNeighbors G C w).mpr ⟨hdegw, z, hz, hzw⟩
    rw [hext] at hw_ext
    exact Finset.mem_singleton.mp hw_ext
  have hNv_inter_P : (G.neighborFinset v).filter (· ∈ P) ⊆ {x₀, x₃} := by
    intro z hz
    obtain ⟨hzN, hzP⟩ := Finset.mem_filter.mp hz
    have hzv : G.Adj z v := ((SimpleGraph.mem_neighborFinset G v z).mp hzN).symm
    rw [hP_eq] at hzP
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzP ⊢
    rcases hzP with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · have hvN : v ∈ G.neighborFinset x₁ := (SimpleGraph.mem_neighborFinset G _ _).mpr hzv
      rw [hge2'.2.2 1 (by omega) (by omega)] at hvN
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvN
      rcases hvN with h | h <;> exact (hv_not_P (h ▸ (hp_mem _).mpr ⟨_, rfl⟩)).elim
    · have hvN : v ∈ G.neighborFinset x₂ := (SimpleGraph.mem_neighborFinset G _ _).mpr hzv
      rw [hge2'.2.2 2 (by omega) (by omega)] at hvN
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvN
      rcases hvN with h | h <;> exact (hv_not_P (h ▸ (hp_mem _).mpr ⟨_, rfl⟩)).elim
    · exact Or.inr rfl
  let G₀ := G.induce {x : Fin n | x ∉ R}
  let A : Finset {x : Fin n // x ∉ R} := Finset.univ.filter fun y => G.Adj v y.1
  have hA_nonempty : A.Nonempty := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := G.neighborFinset v) (p := (· ∈ P))
    have hle2 : ((G.neighborFinset v).filter (· ∈ P)).card ≤ 2 :=
      (Finset.card_le_card hNv_inter_P).trans (Finset.card_le_two)
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hsplit
    unfold IsHigh at hu₀_hi
    have hpos : 0 < ((G.neighborFinset v).filter (· ∉ P)).card := by omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    obtain ⟨hwN, hwP⟩ := Finset.mem_filter.mp hw
    have hvw : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).mp hwN
    have hwR : w ∉ R := fun h => by
      simp only [R, Finset.mem_insert] at h
      rcases h with hwv | hP
      · rw [hwv] at hvw; exact G.loopless.irrefl v hvw
      · exact hwP hP
    exact ⟨⟨w, hwR⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw⟩⟩
  let G' := attachZ G₀ A
  have hcard' : Fintype.card ({x : Fin n // x ∉ R} ⊕ Fin 4) + 1 = n := by
    rw [Fintype.card_sum, Fintype.card_fin]
    have h1 := Fintype.card_subtype_compl (p := fun x : Fin n => x ∈ R)
    have h2 : Fintype.card {x : Fin n // x ∈ R} = 5 := by rw [Fintype.card_coe]; exact hR_card
    have h3 : R.card ≤ Fintype.card (Fin n) := Finset.card_le_univ R
    simp only [Fintype.card_fin] at h1 h3
    omega
  -- Degrees in `G'`
  have hdeg_inl : ∀ y : {x : Fin n // x ∉ R}, G'.degree (Sum.inl y) = G.degree y.1 := by
    intro y
    rw [attachZ_degree_inl]
    have hy_not_P : y.1 ∉ P := fun h => y.2 (Finset.mem_insert_of_mem h)
    have hy_ne_v : y.1 ≠ v := fun h => y.2 (by rw [h]; exact Finset.mem_insert_self v P)
    have hmap : (G₀.neighborFinset y).map ⟨Subtype.val, Subtype.val_injective⟩ =
        (G.neighborFinset y.1).erase v := by
      ext z
      rw [Finset.mem_map, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨fun h => w.2 (by change w.1 = v at h; rw [h]; exact Finset.mem_insert_self v P),
          (SimpleGraph.mem_neighborFinset G₀ y w).mp hw⟩
      · rintro ⟨hzv, hyz⟩
        have hz_not_P : z ∉ P := fun hzP => hy_ne_v (hx_not_adj_out z hzP y.1 hy_not_P hyz.symm)
        have hz_not_R : z ∉ R := fun h => by
          simp only [R, Finset.mem_insert] at h; rcases h with rfl | hP
          · exact hzv rfl
          · exact hz_not_P hP
        exact ⟨⟨z, hz_not_R⟩, (SimpleGraph.mem_neighborFinset G₀ y ⟨z, hz_not_R⟩).mpr hyz, rfl⟩
    have hcard0 : G₀.degree y = ((G.neighborFinset y.1).erase v).card := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, hmap]
    rw [hcard0]
    by_cases hyA : y ∈ A
    · have hv_mem : v ∈ G.neighborFinset y.1 :=
        (SimpleGraph.mem_neighborFinset G y.1 v).mpr ((Finset.mem_filter.mp hyA).2).symm
      rw [if_pos hyA, Finset.card_erase_add_one hv_mem, SimpleGraph.card_neighborFinset_eq_degree]
    · have hv_not : v ∉ G.neighborFinset y.1 := fun h =>
        hyA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((SimpleGraph.mem_neighborFinset G y.1 v).mp h).symm⟩)
      rw [if_neg hyA, add_zero, Finset.erase_eq_of_notMem hv_not, SimpleGraph.card_neighborFinset_eq_degree]
  have hdeg_z0 : 3 ≤ G'.degree (Sum.inr 0) := by
    rw [attachZ_degree_inr_zero]
    have := Finset.card_pos.mpr hA_nonempty; omega
  have hdeg_z1 : G'.degree (Sum.inr 1) = 3 := attachZ_degree_inr_one G₀ A
  have hdeg_z2 : G'.degree (Sum.inr 2) = 3 := attachZ_degree_inr_two G₀ A
  have hdeg_z3 : G'.degree (Sum.inr 3) = 2 := attachZ_degree_inr_three G₀ A
  have hmin' : ∀ y : {x : Fin n // x ∉ R} ⊕ Fin 4, 2 ≤ G'.degree y := by
    intro y
    cases y with
    | inl x => rw [hdeg_inl]; exact hmin x.1
    | inr i =>
      fin_cases i
      · exact le_trans (by omega) hdeg_z0
      · exact le_trans (by omega) (le_of_eq hdeg_z1.symm)
      · exact le_trans (by omega) (le_of_eq hdeg_z2.symm)
      · exact le_of_eq hdeg_z3.symm
  -- Connectivity of `G'`
  have hconn' : G'.Connected := by
    have : Nonempty ({x : Fin n // x ∉ R} ⊕ Fin 4) := ⟨Sum.inr 0⟩
    have hreach_z0 : ∀ i : Fin 4, G'.Reachable (Sum.inr i) (Sum.inr 0) := fun i => by
      fin_cases i
      · exact Reachable.refl _
      · exact Adj.reachable (by simp [G', attachZ])
      · exact Adj.reachable (by simp [G', attachZ])
      · exact (Adj.reachable (show G'.Adj (Sum.inr 3) (Sum.inr 1) by simp [G', attachZ])).trans
          (Adj.reachable (by simp [G', attachZ]))
    let proj : Fin n → {x : Fin n // x ∉ R} ⊕ Fin 4 :=
      fun z => if hz : z ∈ R then Sum.inr 0 else Sum.inl ⟨z, hz⟩
    have hstep : ∀ {p₁ p₂ : Fin n}, G.Adj p₁ p₂ → G'.Reachable (proj p₁) (proj p₂) := by
      intro p₁ p₂ h12
      by_cases h1 : p₁ ∈ R
      · by_cases h2 : p₂ ∈ R
        · simp only [proj, dif_pos h1, dif_pos h2]; exact Reachable.refl _
        · simp only [proj, dif_pos h1, dif_neg h2]
          have hp1_eq : p₁ = v := by
            simp only [R, Finset.mem_insert] at h1
            rcases h1 with rfl | hP
            · rfl
            · exfalso
              have := hx_not_adj_out p₁ hP p₂ (fun h => h2 (Finset.mem_insert_of_mem h)) h12
              exact h2 (by rw [this]; exact Finset.mem_insert_self v P)
          subst hp1_eq
          exact Adj.reachable (show G'.Adj (Sum.inr 0) (Sum.inl ⟨p₂, h2⟩) from
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h12⟩, rfl⟩)
      · by_cases h2 : p₂ ∈ R
        · simp only [proj, dif_neg h1, dif_pos h2]
          have hp2_eq : p₂ = v := by
            simp only [R, Finset.mem_insert] at h2
            rcases h2 with rfl | hP
            · rfl
            · exfalso
              have := hx_not_adj_out p₂ hP p₁ (fun h => h1 (Finset.mem_insert_of_mem h)) h12.symm
              exact h1 (by rw [this]; exact Finset.mem_insert_self v P)
          subst hp2_eq
          exact Adj.reachable (show G'.Adj (Sum.inl ⟨p₁, h1⟩) (Sum.inr 0) from
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h12.symm⟩, rfl⟩)
        · simp only [proj, dif_neg h1, dif_neg h2]; exact Adj.reachable h12
    have hwalk : ∀ {p₁ p₂ : Fin n} (walk : G.Walk p₁ p₂), G'.Reachable (proj p₁) (proj p₂) := by
      intro p₁ p₂ walk
      induction walk with
      | nil => exact Reachable.refl _
      | cons hadj _ ih => exact (hstep hadj).trans ih
    have hto_z0 : ∀ y : {x : Fin n // x ∉ R} ⊕ Fin 4, G'.Reachable y (Sum.inr 0) := by
      intro y
      cases y with
      | inr i => exact hreach_z0 i
      | inl x =>
        obtain ⟨w⟩ := hconn x.1 v
        have hr := hwalk w
        have hvR : v ∈ R := Finset.mem_insert_self v P
        simpa [proj, dif_neg x.2, dif_pos hvR] using hr
    refine SimpleGraph.Connected.mk fun a b => (hto_z0 a).trans (hto_z0 b).symm
  -- Transfer all low components outside `C` via `lowComp_transfer_count` on `S = V \ P`
  let S : Finset (Fin n) := Finset.univ \ P
  have hS_notP : ∀ z ∈ S, z ∉ P := fun z hz => (Finset.mem_sdiff.mp hz).2
  let fFun : {z : Fin n // z ∈ S} → ({x : Fin n // x ∉ R} ⊕ Fin 4) :=
    fun z => if hz : z.1 = v then Sum.inr 0
             else Sum.inl ⟨z.1, fun hR => by
               simp only [R, Finset.mem_insert] at hR
               rcases hR with h | hP
               · exact hz h
               · exact hS_notP z.1 z.2 hP⟩
  let f : {z : Fin n // z ∈ S} ↪ ({x : Fin n // x ∉ R} ⊕ Fin 4) :=
    ⟨fFun, fun a b h => by
      dsimp only [fFun] at h
      by_cases ha : a.1 = v
      · by_cases hb : b.1 = v
        · exact Subtype.ext (ha.trans hb.symm)
        · rw [dif_pos ha, dif_neg hb] at h; cases h
      · by_cases hb : b.1 = v
        · rw [dif_neg ha, dif_pos hb] at h; cases h
        · rw [dif_neg ha, dif_neg hb] at h
          injection h with h'; exact Subtype.ext (congrArg (Subtype.val : {x : Fin n // x ∉ R} → Fin n) h')⟩
  have hf_eq : ∀ z, f z = fFun z := fun _ => rfl
  have hdeg2_f : ∀ z : {x : Fin n // x ∈ S}, G.degree z.1 = 2 ↔ G'.degree (f z) = 2 := by
    intro z
    by_cases hzv : z.1 = v
    · have hfz : f z = Sum.inr 0 := by rw [hf_eq]; dsimp only [fFun]; rw [dif_pos hzv]
      have hdeg_eq : G'.degree (f z) = G'.degree (Sum.inr 0) := congrArg (fun x => G'.degree x) hfz
      have h1 : G.degree z.1 ≠ 2 := by rw [hzv]; unfold IsHigh at hu₀_hi; omega
      have h2 : G'.degree (f z) ≠ 2 := by omega
      tauto
    · have hfz : f z = Sum.inl ⟨z.1, fun hR => by
          simp only [R, Finset.mem_insert] at hR
          rcases hR with h | hP
          · exact hzv h
          · exact hS_notP z.1 z.2 hP⟩ := by rw [hf_eq]; dsimp only [fFun]; rw [dif_neg hzv]
      have hdeg_eq : G'.degree (f z) = G.degree z.1 :=
        (congrArg (fun x => G'.degree x) hfz).trans (hdeg_inl _)
      rw [hdeg_eq]
  have htr := lowComp_transfer_count (G := G) (G' := G') S f
    hdeg2_f
    (fun z => by have := hdeg2_f z; have := hmin z.1; have := hmin' (f z); omega)
    (fun z₁ z₂ => by
      rw [hf_eq, hf_eq]; dsimp only [fFun]
      split_ifs with h1 h2 h2
      · simp [h1, h2]
      · change (⟨z₂.1, _⟩ ∈ A ∧ (0 : Fin 4) = 0) ↔ G.Adj z₁.1 z₂.1
        simp [A, h1]
      · change (⟨z₁.1, _⟩ ∈ A ∧ (0 : Fin 4) = 0) ↔ G.Adj z₁.1 z₂.1
        simp [A, h2, G.adj_comm]
      · rfl)
    (fun z hzdeg w hzw => by
      have hzv : z.1 ≠ v := fun h => by rw [h] at hzdeg; unfold IsHigh at hu₀_hi; omega
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hwP => ?_⟩
      exact hzv (hx_not_adj_out w hwP z.1 (hS_notP z.1 z.2) hzw.symm))
    (fun z hzdeg' w hzw' => by
      have hzv : z.1 ≠ v := fun h => by
        have h1 : G.degree z.1 = 2 := (hdeg2_f z).mpr hzdeg'
        rw [h] at h1; unfold IsHigh at hu₀_hi; omega
      have hfz : f z = Sum.inl ⟨z.1, fun hR => by
          simp only [R, Finset.mem_insert] at hR
          rcases hR with h | hP
          · exact hzv h
          · exact hS_notP z.1 z.2 hP⟩ := by rw [hf_eq]; dsimp only [fFun]; rw [dif_neg hzv]
      rw [hfz] at hzw'
      cases w with
      | inl y =>
        have hyS : y.1 ∈ S := Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ _, fun h => y.2 (Finset.mem_insert_of_mem h)⟩
        have hyv : y.1 ≠ v := fun h => y.2 (by rw [h]; exact Finset.mem_insert_self v P)
        exact ⟨⟨y.1, hyS⟩, by rw [hf_eq]; dsimp only [fFun]; rw [dif_neg hyv]; rfl⟩
      | inr i =>
        rcases hzw' with ⟨_, rfl⟩
        exact ⟨⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv_not_P⟩⟩, by rw [hf_eq]; dsimp only [fFun]; rw [dif_pos rfl]⟩)
  -- Identify the sole new low component `C_Z = {Sum.inr 3}` in `G'`
  let C_Z : (lowSubgraph G').ConnectedComponent :=
    (lowSubgraph G').connectedComponentMk ⟨Sum.inr 3, hdeg_z3⟩
  have hCZ_verts : lowCompVerts G' C_Z = {Sum.inr 3} := by
    ext y
    rw [mem_lowCompVerts, Finset.mem_singleton]
    constructor
    · rintro ⟨hydeg, hyc⟩
      have hr : (lowSubgraph G').Reachable ⟨Sum.inr 3, hdeg_z3⟩ ⟨y, hydeg⟩ :=
        SimpleGraph.ConnectedComponent.exact hyc.symm
      obtain ⟨w⟩ := hr
      cases w with
      | nil => rfl
      | @cons _ b _ hab _ =>
        exfalso
        have hbadj : G'.Adj (Sum.inr 3) b.1 := hab
        cases hb1 : b.1 with
        | inl x => rw [hb1] at hbadj; simp [G', attachZ] at hbadj
        | inr i =>
          rw [hb1] at hbadj
          have hbdeg : G'.degree (Sum.inr i) = 2 := hb1 ▸ b.2
          fin_cases i
          · simp [G', attachZ] at hbadj
          · simp only [Fin.mk_one] at hbdeg; omega
          · simp only [Fin.reduceFinMk] at hbdeg; omega
          · simp [G', attachZ] at hbadj
    · rintro rfl; exact ⟨hdeg_z3, rfl⟩
  have hCZ_card : (lowCompVerts G' C_Z).card = 1 := by rw [hCZ_verts]; simp
  have hCZ_red : IsReducedLowComp G' C_Z := by
    unfold IsReducedLowComp; omega
  have hCZ_not_ch : ¬ IsChargedLowComp G' C_Z := by
    unfold IsChargedLowComp; omega
  have hpart_G' : ∀ Q' : (lowSubgraph G').ConnectedComponent,
      Q' ≠ C_Z ↔ (∃ x : {z : Fin n // z ∈ S}, f x ∈ lowCompVerts G' Q') := by
    intro Q'
    constructor
    · intro hne
      obtain ⟨y, hyQ'⟩ := lowCompVerts_nonempty G' Q'
      have hydeg := lowCompVerts_degree_eq_two hyQ'
      cases y with
      | inl x =>
        have hxS : x.1 ∈ S := Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ _, fun h => x.2 (Finset.mem_insert_of_mem h)⟩
        have hxv : x.1 ≠ v := fun h => x.2 (by rw [h]; exact Finset.mem_insert_self v P)
        refine ⟨⟨x.1, hxS⟩, ?_⟩
        have hfx : f ⟨x.1, hxS⟩ = Sum.inl x := by rw [hf_eq]; dsimp only [fFun]; rw [dif_neg hxv]; rfl
        rw [hfx]; exact hyQ'
      | inr i =>
        exfalso
        fin_cases i
        · simp only [Fin.zero_eta] at hydeg; omega
        · simp only [Fin.mk_one] at hydeg; omega
        · simp only [Fin.reduceFinMk] at hydeg; omega
        · apply hne
          exact ((mem_lowCompVerts G' Q' (Sum.inr 3)).mp hyQ').2.symm
    · rintro ⟨x, hxQ'⟩ rfl
      rw [hCZ_verts, Finset.mem_singleton] at hxQ'
      rw [hf_eq] at hxQ'; dsimp only [fFun] at hxQ'
      by_cases hxv : x.1 = v
      · rw [dif_pos hxv] at hxQ'; exact absurd hxQ' (by simp)
      · rw [dif_neg hxv] at hxQ'; exact absurd hxQ' (by simp)
  have hred' : IsReducedLow G' := fun Q' => by
    by_cases hQ : Q' = C_Z
    · rw [hQ]; exact hCZ_red
    · obtain ⟨Q, _, _, _, hred_iff, _⟩ := htr.1 Q' ((hpart_G' Q').mp hQ)
      exact hred_iff.mpr (hred Q)
  have hC_ch : IsChargedLowComp G C := by
    unfold IsChargedLowComp
    right; left
    refine ⟨by omega, Or.inl ?_⟩
    rw [hext, Finset.card_singleton]
  have hhy_eq : hyChargedCount G' + 1 = hyChargedCount G := by
    rw [hyChargedCount_eq_card_filter, hyChargedCount_eq_card_filter]
    have heq' : (componentFinset (lowSubgraph G')).filter (IsChargedLowComp G') =
        (componentFinset (lowSubgraph G')).filter fun Q' =>
          (∃ x : {z : Fin n // z ∈ S}, f x ∈ lowCompVerts G' Q') ∧ IsChargedLowComp G' Q' := by
      ext Q'
      simp only [Finset.mem_filter, mem_componentFinset, true_and, ← hpart_G']
      constructor
      · intro hch; exact ⟨fun h => hCZ_not_ch (h ▸ hch), hch⟩
      · exact And.right
    have heqG : (componentFinset (lowSubgraph G)).filter (fun Q =>
          (∃ z ∈ lowCompVerts G Q, z ∈ S) ∧ IsChargedLowComp G Q) =
        ((componentFinset (lowSubgraph G)).filter (IsChargedLowComp G)).erase C := by
      ext Q
      simp only [Finset.mem_filter, Finset.mem_erase, mem_componentFinset, true_and]
      constructor
      · rintro ⟨⟨z, hzQ, hzS⟩, hch⟩
        exact ⟨fun h => by rw [h] at hzQ; exact hS_notP z hzS hzQ, hch⟩
      · rintro ⟨hQne, hch⟩
        obtain ⟨z, hzQ⟩ := lowCompVerts_nonempty G Q
        have hzP : z ∉ P := fun hzP =>
          hQne (((mem_lowCompVerts G Q z).mp hzQ).2.symm.trans ((mem_lowCompVerts G C z).mp hzP).2)
        exact ⟨⟨z, hzQ, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzP⟩⟩, hch⟩
    have hC_mem : C ∈ (componentFinset (lowSubgraph G)).filter (IsChargedLowComp G) :=
      Finset.mem_filter.mpr ⟨mem_componentFinset _ C, hC_ch⟩
    have htr_card :
        ((componentFinset (lowSubgraph G')).filter fun Q' =>
          (∃ x : {z : Fin n // z ∈ S}, f x ∈ lowCompVerts G' Q') ∧ IsChargedLowComp G' Q').card =
        ((componentFinset (lowSubgraph G)).filter fun Q =>
          (∃ z ∈ lowCompVerts G Q, z ∈ S) ∧ IsChargedLowComp G Q).card := by
      have h := htr.2.1
      refine (congrArg Finset.card (Finset.filter_congr_decidable _ _ _)).trans ?_
      exact h.trans (congrArg Finset.card (Finset.filter_congr_decidable _ _ _))
    rw [heq', htr_card, heqG]
    exact Finset.card_erase_add_one hC_mem
  -- TDS lifting: `γ_t(G) ≤ γ_t(G') + 1`
  have htds' : totalDominationNumber G ≤ totalDominationNumber G' + 1 := by
    have hiso' : HasNoIsolated G' := hasNoIsolated_of_two_le_degree hmin'
    obtain ⟨D', hD'card, hD'tds, hD'right⟩ := attachZ_exists_min_tds hiso'
    let D₀' : Finset {x : Fin n // x ∉ R} := Finset.univ.filter fun y => Sum.inl y ∈ D'
    let D₀ : Finset (Fin n) := D₀'.map ⟨Subtype.val, Subtype.val_injective⟩
    let D : Finset (Fin n) := D₀ ∪ {v, x₀, x₁}
    have hD_tds : IsTotalDominatingSet G D := by
      intro w
      by_cases hwR : w ∈ R
      · simp only [R, Finset.mem_insert] at hwR
        rcases hwR with rfl | hwP
        · exact ⟨x₀, Finset.mem_union_right _ (by simp), hx0_v⟩
        · rw [hP_eq] at hwP
          simp only [Finset.mem_insert, Finset.mem_singleton] at hwP
          rcases hwP with rfl | rfl | rfl | rfl
          · exact ⟨v, Finset.mem_union_right _ (by simp), hx0_v.symm⟩
          · exact ⟨x₀, Finset.mem_union_right _ (by simp), ((hp_adj ⟨1, by omega⟩ ⟨0, by omega⟩).mpr (Or.inr rfl)).symm⟩
          · exact ⟨x₁, Finset.mem_union_right _ (by simp), ((hp_adj ⟨2, by omega⟩ ⟨1, by omega⟩).mpr (Or.inr rfl)).symm⟩
          · exact ⟨v, Finset.mem_union_right _ (by simp), hx3_v.symm⟩
      · obtain ⟨d, hdD', hd_adj⟩ := hD'tds (Sum.inl ⟨w, hwR⟩)
        cases d with
        | inl y =>
          have hyD₀ : y.1 ∈ D₀ :=
            Finset.mem_map.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdD'⟩, rfl⟩
          exact ⟨y.1, Finset.mem_union_left _ hyD₀, hd_adj⟩
        | inr i =>
          rcases hd_adj with ⟨hwA, _⟩
          have hvw : G.Adj v w := (Finset.mem_filter.mp hwA).2
          exact ⟨v, Finset.mem_union_right _ (by simp), hvw⟩
    have hD'_ge : D₀'.card + 2 ≤ D'.card := by
      have hsub : D₀'.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ {Sum.inr 0, Sum.inr 1} ⊆ D' := by
        intro x hx
        rcases Finset.mem_union.mp hx with hL | hR
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hL
          exact (Finset.mem_filter.mp hy).2
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hR
          rcases hR with rfl | rfl
          · exact (hD'right 0).mpr (Or.inl rfl)
          · exact (hD'right 1).mpr (Or.inr rfl)
      have hdisj : Disjoint (D₀'.map ⟨Sum.inl, Sum.inl_injective⟩)
          ({Sum.inr 0, Sum.inr 1} : Finset ({x : Fin n // x ∉ R} ⊕ Fin 4)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx1
        simp at hx2
      have hc := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_pair (by simp)] at hc
      exact hc
    have hD_card : D.card ≤ D₀'.card + 3 := by
      calc D.card
          ≤ D₀.card + ({v, x₀, x₁} : Finset (Fin n)).card := Finset.card_union_le _ _
        _ ≤ D₀'.card + 3 := by
            rw [Finset.card_map]
            have h1 := Finset.card_insert_le v ({x₀, x₁} : Finset (Fin n))
            have h2 := Finset.card_le_two (a := x₀) (b := x₁)
            omega
    have hle := totalDominationNumber_le hD_tds
    have hD'card' : D'.card = totalDominationNumber G' := hD'card
    omega
  -- Transport `G'` to `Fin m`
  let m := Fintype.card ({x : Fin n // x ∉ R} ⊕ Fin 4)
  let eW : ({x : Fin n // x ∉ R} ⊕ Fin 4) ≃ Fin m := Fintype.equivFin _
  let H := graphTransport G' eW
  let iso : G' ≃g H := graphTransportIso G' eW
  refine ⟨m, H, inferInstance, hcard', connected_of_iso iso hconn',
    fun y => by
      calc 2 ≤ G'.degree (iso.symm y) := hmin' (iso.symm y)
        _ = _ := by convert iso.symm.degree_eq y,
    ⟨iso (Sum.inr 0), by
      calc 3 ≤ G'.degree (Sum.inr 0) := by omega
        _ = _ := by convert (iso.degree_eq (Sum.inr 0)).symm⟩,
    (isReducedLow_iso iso).mp hred',
    by rw [← totalDominationNumber_iso iso]; exact htds',
    by rw [← hyChargedCount_iso iso]; exact hhy_eq⟩


/-- **Henning–Yeo Observation 5 (`P₅` with `u = v`):**
Deletes `x₂, x₃, x₄` from the `P₅` component `C` and adds the edge `v - x₁`, producing a reduced
graph `H` on `Fin (n - 3)` with `hyChargedCount H + 1 = hyChargedCount G` and
`totalDominationNumber G ≤ totalDominationNumber H + 2`. -/
lemma obs5_p5 {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hconn : G.Connected) (hmin : ∀ v : Fin n, 2 ≤ G.degree v)
    (hhigh : ∃ v : Fin n, 3 ≤ G.degree v)
    (hred : IsReducedLow G)
    (C : (lowSubgraph G).ConnectedComponent)
    (hC5 : (lowCompVerts G C).card = 5)
    {v : Fin n} (hext : lowCompExtNeighbors G C = {v}) :
    ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (_ : DecidableRel H.Adj),
      m + 3 = n ∧
      H.Connected ∧
      (∀ y : Fin m, 2 ≤ H.degree y) ∧
      (∃ y : Fin m, 3 ≤ H.degree y) ∧
      IsReducedLow H ∧
      totalDominationNumber G ≤ totalDominationNumber H + 2 ∧
      hyChargedCount H + 1 = hyChargedCount G := by
  classical
  let P := lowCompVerts G C
  obtain ⟨_, p, u₀, v₀, hp_inj, hp_mem, hp_adj, hu₀_hi, _, hext₀, _, hge2⟩ :=
    lowComp_is_path hconn hmin hhigh C
  have hu₀_eq : u₀ = v := Finset.mem_singleton.mp (by rw [← hext, hext₀]; simp)
  have hv₀_eq : v₀ = v := Finset.mem_singleton.mp (by rw [← hext, hext₀]; simp)
  subst u₀; subst v₀
  have hge2' := hge2 (by omega)
  let x₀ := p ⟨0, by omega⟩
  let x₁ := p ⟨1, by omega⟩
  let x₂ := p ⟨2, by omega⟩
  let x₃ := p ⟨3, by omega⟩
  let x₄ := p ⟨4, by omega⟩
  have hP_eq : P = {x₀, x₁, x₂, x₃, x₄} := by
    ext z
    change z ∈ lowCompVerts G C ↔ _
    rw [hp_mem]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 := by omega
      rcases hi with h | h | h | h | h
      · left; congr 1; exact Fin.ext h
      · right; left; congr 1; exact Fin.ext h
      · right; right; left; congr 1; exact Fin.ext h
      · right; right; right; left; congr 1; exact Fin.ext h
      · right; right; right; right; congr 1; exact Fin.ext h
    · rintro (rfl | rfl | rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
  have hv_not_P : v ∉ P := fun h => by
    have := lowCompVerts_degree_eq_two h; unfold IsHigh at hu₀_hi; omega
  have hx0_in : x₀ ∈ P := (hp_mem _).mpr ⟨⟨0, by omega⟩, rfl⟩
  have hx1_in : x₁ ∈ P := (hp_mem _).mpr ⟨⟨1, by omega⟩, rfl⟩
  have hx2_in : x₂ ∈ P := (hp_mem _).mpr ⟨⟨2, by omega⟩, rfl⟩
  have hx3_in : x₃ ∈ P := (hp_mem _).mpr ⟨⟨3, by omega⟩, rfl⟩
  have hx4_in : x₄ ∈ P := (hp_mem _).mpr ⟨⟨4, by omega⟩, rfl⟩
  have hne01 : x₀ ≠ x₁ := fun h => by have := congrArg Fin.val (hp_inj h); simp at this
  have hne02 : x₀ ≠ x₂ := fun h => by have := congrArg Fin.val (hp_inj h); simp at this
  have hne03 : x₀ ≠ x₃ := fun h => by have := congrArg Fin.val (hp_inj h); simp at this
  have hne04 : x₀ ≠ x₄ := fun h => by have := congrArg Fin.val (hp_inj h); simp at this
  have hne12 : x₁ ≠ x₂ := fun h => by have := congrArg Fin.val (hp_inj h); simp at this
  have hne13 : x₁ ≠ x₃ := fun h => by have := congrArg Fin.val (hp_inj h); simp at this
  have hne14 : x₁ ≠ x₄ := fun h => by have := congrArg Fin.val (hp_inj h); simp at this
  have hne23 : x₂ ≠ x₃ := fun h => by have := congrArg Fin.val (hp_inj h); simp at this
  have hne24 : x₂ ≠ x₄ := fun h => by have := congrArg Fin.val (hp_inj h); simp at this
  have hne34 : x₃ ≠ x₄ := fun h => by have := congrArg Fin.val (hp_inj h); simp at this
  have hv_ne0 : v ≠ x₀ := fun h => hv_not_P (h ▸ hx0_in)
  have hv_ne1 : v ≠ x₁ := fun h => hv_not_P (h ▸ hx1_in)
  have hv_ne2 : v ≠ x₂ := fun h => hv_not_P (h ▸ hx2_in)
  have hv_ne3 : v ≠ x₃ := fun h => hv_not_P (h ▸ hx3_in)
  have hv_ne4 : v ≠ x₄ := fun h => hv_not_P (h ▸ hx4_in)
  have hNx0 : G.neighborFinset x₀ = {v, x₁} := hge2'.1
  have hNx1 : G.neighborFinset x₁ = {x₀, x₂} := by
    have h := hge2'.2.2 1 (by omega) (by omega)
    convert h using 2
  have hNx2 : G.neighborFinset x₂ = {x₁, x₃} := by
    have h := hge2'.2.2 2 (by omega) (by omega)
    convert h using 2
  have hNx3 : G.neighborFinset x₃ = {x₂, x₄} := by
    have h := hge2'.2.2 3 (by omega) (by omega)
    convert h using 2
  have hNx4 : G.neighborFinset x₄ = {x₃, v} := by
    have h := hge2'.2.1
    have h4 : (⟨(lowCompVerts G C).card - 1, by omega⟩ : Fin (lowCompVerts G C).card) =
        ⟨4, by omega⟩ := Fin.ext (by simp only; omega)
    have h3 : (⟨(lowCompVerts G C).card - 2, by omega⟩ : Fin (lowCompVerts G C).card) =
        ⟨3, by omega⟩ := Fin.ext (by simp only; omega)
    rw [h4, h3] at h
    exact h
  have hx0_v : G.Adj x₀ v := (SimpleGraph.mem_neighborFinset G _ _).mp (by rw [hNx0]; simp)
  have hx4_v : G.Adj x₄ v := (SimpleGraph.mem_neighborFinset G _ _).mp (by rw [hNx4]; simp)
  have hnot_vx1 : ¬ G.Adj v x₁ := fun h => by
    have hvN : v ∈ G.neighborFinset x₁ := (SimpleGraph.mem_neighborFinset G _ _).mpr h.symm
    rw [hNx1] at hvN
    simp only [Finset.mem_insert, Finset.mem_singleton] at hvN
    rcases hvN with h0 | h2
    · exact hv_ne0 h0
    · exact hv_ne2 h2
  have hx_not_adj_out : ∀ z ∈ P, ∀ w ∉ P, G.Adj z w → w = v := by
    intro z hz w hw hzw
    have hdegw : 3 ≤ G.degree w := by
      by_contra hlt
      have h2 : G.degree w = 2 := by have := hmin w; omega
      apply hw
      obtain ⟨hzdeg, hzc⟩ := (mem_lowCompVerts G C z).mp hz
      refine (mem_lowCompVerts G C w).mpr ⟨h2, ?_⟩
      rw [← hzc]
      exact SimpleGraph.ConnectedComponent.eq.mpr
        (Adj.reachable (show (lowSubgraph G).Adj ⟨w, h2⟩ ⟨z, hzdeg⟩ from hzw.symm))
    have hw_ext : w ∈ lowCompExtNeighbors G C :=
      (mem_lowCompExtNeighbors G C w).mpr ⟨hdegw, z, hz, hzw⟩
    rw [hext] at hw_ext
    exact Finset.mem_singleton.mp hw_ext
  -- Deleted set `P3del = {x₂, x₃, x₄}`
  let P3del : Finset (Fin n) := {x₂, x₃, x₄}
  have hP3_card : P3del.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hne23, hne24]), Finset.card_pair hne34]
  have hP3_sub : P3del ⊆ P := by
    intro z hz
    simp only [P3del, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hv_not3 : v ∉ P3del := fun h => hv_not_P (hP3_sub h)
  have hx0_not3 : x₀ ∉ P3del := by simp [P3del, hne02, hne03, hne04]
  have hx1_not3 : x₁ ∉ P3del := by simp [P3del, hne12, hne13, hne14]
  have hP3_adj_out : ∀ z ∈ P3del, ∀ w ∉ P3del, G.Adj z w → w = x₁ ∨ w = v := by
    intro z hz w hw hzw
    simp only [P3del, Finset.mem_insert, Finset.mem_singleton] at hz
    have hwN : w ∈ G.neighborFinset z := (SimpleGraph.mem_neighborFinset G _ _).mpr hzw
    rcases hz with rfl | rfl | rfl
    · rw [hNx2] at hwN; simp only [Finset.mem_insert, Finset.mem_singleton] at hwN
      rcases hwN with rfl | rfl
      · exact Or.inl rfl
      · exact (hw (by simp [P3del])).elim
    · rw [hNx3] at hwN; simp only [Finset.mem_insert, Finset.mem_singleton] at hwN
      rcases hwN with rfl | rfl <;> exact (hw (by simp [P3del])).elim
    · rw [hNx4] at hwN; simp only [Finset.mem_insert, Finset.mem_singleton] at hwN
      rcases hwN with rfl | rfl
      · exact (hw (by simp [P3del])).elim
      · exact Or.inr rfl
  -- Define `G'` on `{x : Fin n // x ∉ P3del}` by adding edge `v - x₁`
  let V' := {x : Fin n // x ∉ P3del}
  let G' : SimpleGraph V' :=
    { Adj := fun a b => G.Adj a.1 b.1 ∨ (a.1 = v ∧ b.1 = x₁) ∨ (a.1 = x₁ ∧ b.1 = v)
      symm := ⟨fun a b h => by
        rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl h.symm
        · exact Or.inr (Or.inr ⟨h2, h1⟩)
        · exact Or.inr (Or.inl ⟨h2, h1⟩)⟩
      loopless := ⟨fun a h => by
        rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact G.loopless.irrefl a.1 h
        · exact hv_ne1 (h1.symm.trans h2)
        · exact hv_ne1 (h2.symm.trans h1)⟩ }
  have hcard' : Fintype.card V' + 3 = n := by
    have h1 := Fintype.card_subtype_compl (p := fun x : Fin n => x ∈ P3del)
    have h2 : Fintype.card {x : Fin n // x ∈ P3del} = 3 := by rw [Fintype.card_coe]; exact hP3_card
    have h3 : P3del.card ≤ Fintype.card (Fin n) := Finset.card_le_univ P3del
    simp only [Fintype.card_fin] at h1 h3
    change Fintype.card {x : Fin n // x ∉ P3del} + 3 = n
    omega
  -- Exact degree preservation `∀ y : V', G'.degree y = G.degree y.1`!
  have hNx0' : G'.neighborFinset ⟨x₀, hx0_not3⟩ = {⟨v, hv_not3⟩, ⟨x₁, hx1_not3⟩} := by
    ext y
    rw [SimpleGraph.mem_neighborFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | ⟨h1, _⟩ | ⟨h1, _⟩)
      · have hyN : y.1 ∈ G.neighborFinset x₀ := (SimpleGraph.mem_neighborFinset G _ _).mpr h
        rw [hNx0] at hyN; simp only [Finset.mem_insert, Finset.mem_singleton] at hyN
        rcases hyN with h' | h'
        · exact Or.inl (Subtype.ext h')
        · exact Or.inr (Subtype.ext h')
      · exact (hv_ne0 h1.symm).elim
      · exact (hne01 h1).elim
    · rintro (rfl | rfl)
      · left; exact (SimpleGraph.mem_neighborFinset G _ _).mp (by rw [hNx0]; simp)
      · left; exact (SimpleGraph.mem_neighborFinset G _ _).mp (by rw [hNx0]; simp)
  have hNx1' : G'.neighborFinset ⟨x₁, hx1_not3⟩ = {⟨x₀, hx0_not3⟩, ⟨v, hv_not3⟩} := by
    ext y
    rw [SimpleGraph.mem_neighborFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | ⟨h1, _⟩ | ⟨_, h2⟩)
      · have hyN : y.1 ∈ G.neighborFinset x₁ := (SimpleGraph.mem_neighborFinset G _ _).mpr h
        rw [hNx1] at hyN; simp only [Finset.mem_insert, Finset.mem_singleton] at hyN
        rcases hyN with h0 | h2
        · exact Or.inl (Subtype.ext h0)
        · exact (y.2 (by rw [h2]; simp [P3del])).elim
      · exact (hv_ne1 h1.symm).elim
      · exact Or.inr (Subtype.ext h2)
    · rintro (rfl | rfl)
      · left; exact (SimpleGraph.mem_neighborFinset G _ _).mp (by rw [hNx1]; simp)
      · right; right; exact ⟨rfl, rfl⟩
  have hdeg_eq : ∀ y : V', G'.degree y = G.degree y.1 := by
    intro y
    by_cases hyv : y.1 = v
    · have hy_eq : y = ⟨v, hv_not3⟩ := Subtype.ext hyv
      subst hy_eq
      have hmap : (G'.neighborFinset ⟨v, hv_not3⟩).map ⟨Subtype.val, Subtype.val_injective⟩ =
          insert x₁ ((G.neighborFinset v).erase x₄) := by
        ext z
        rw [Finset.mem_map, Finset.mem_insert, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨w, hw, rfl⟩
          have h := (SimpleGraph.mem_neighborFinset G' _ _).mp hw
          rcases h with hG | ⟨_, h1⟩ | ⟨h1, _⟩
          · right; exact ⟨fun h => w.2 (by dsimp at h; rw [h]; simp [P3del]), hG⟩
          · left; exact h1
          · exact (hv_ne1 h1).elim
        · rintro (rfl | ⟨hz4, hvz⟩)
          · exact ⟨⟨x₁, hx1_not3⟩, (SimpleGraph.mem_neighborFinset G' _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)), rfl⟩
          · have hz_not3 : z ∉ P3del := by
              intro hz3
              simp only [P3del, Finset.mem_insert, Finset.mem_singleton] at hz3
              rcases hz3 with rfl | rfl | rfl
              · have hvN : v ∈ G.neighborFinset x₂ := (SimpleGraph.mem_neighborFinset G _ _).mpr hvz.symm
                rw [hNx2] at hvN; simp only [Finset.mem_insert, Finset.mem_singleton] at hvN
                rcases hvN with h | h <;> exact hv_not_P (h ▸ (hp_mem _).mpr ⟨_, rfl⟩)
              · have hvN : v ∈ G.neighborFinset x₃ := (SimpleGraph.mem_neighborFinset G _ _).mpr hvz.symm
                rw [hNx3] at hvN; simp only [Finset.mem_insert, Finset.mem_singleton] at hvN
                rcases hvN with h | h <;> exact hv_not_P (h ▸ (hp_mem _).mpr ⟨_, rfl⟩)
              · exact hz4 rfl
            exact ⟨⟨z, hz_not3⟩, (SimpleGraph.mem_neighborFinset G' _ _).mpr (Or.inl hvz), rfl⟩
      have hx1_not : x₁ ∉ (G.neighborFinset v).erase x₄ := fun h =>
        hnot_vx1 ((SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_of_mem_erase h))
      have hx4_mem : x₄ ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G _ _).mpr hx4_v.symm
      have hc := congrArg Finset.card hmap
      rw [Finset.card_map, Finset.card_insert_of_notMem hx1_not,
        Finset.card_erase_add_one hx4_mem, SimpleGraph.card_neighborFinset_eq_degree,
        SimpleGraph.card_neighborFinset_eq_degree] at hc
      exact hc
    · by_cases hy1 : y.1 = x₁
      · have hy_eq : y = ⟨x₁, hx1_not3⟩ := Subtype.ext hy1
        subst hy_eq
        rw [← SimpleGraph.card_neighborFinset_eq_degree, hNx1',
          Finset.card_pair (fun h => hv_ne0 (congrArg Subtype.val h).symm),
          ← SimpleGraph.card_neighborFinset_eq_degree, hNx1, Finset.card_pair hne02]
      · have hmap : (G'.neighborFinset y).map ⟨Subtype.val, Subtype.val_injective⟩ =
            G.neighborFinset y.1 := by
          ext z
          rw [Finset.mem_map, SimpleGraph.mem_neighborFinset]
          constructor
          · rintro ⟨w, hw, rfl⟩
            rcases (SimpleGraph.mem_neighborFinset G' y w).mp hw with hG | ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hG
            · exact (hyv h1).elim
            · exact (hy1 h1).elim
          · intro hyz
            have hz_not3 : z ∉ P3del := fun hz3 => by
              rcases hP3_adj_out z hz3 y.1 y.2 hyz.symm with h | h
              · exact hy1 h
              · exact hyv h
            exact ⟨⟨z, hz_not3⟩, (SimpleGraph.mem_neighborFinset G' y ⟨z, hz_not3⟩).mpr (Or.inl hyz), rfl⟩
        have hc := congrArg Finset.card hmap
        rw [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree,
          SimpleGraph.card_neighborFinset_eq_degree] at hc
        exact hc
  have hmin' : ∀ y : V', 2 ≤ G'.degree y := fun y => by rw [hdeg_eq]; exact hmin y.1
  have hdeg_v' : 3 ≤ G'.degree ⟨v, hv_not3⟩ := by rw [hdeg_eq]; exact hu₀_hi
  have hdeg_x0' : G'.degree ⟨x₀, hx0_not3⟩ = 2 := by
    rw [hdeg_eq]; exact lowCompVerts_degree_eq_two hx0_in
  have hdeg_x1' : G'.degree ⟨x₁, hx1_not3⟩ = 2 := by
    rw [hdeg_eq]; exact lowCompVerts_degree_eq_two hx1_in
  -- Connectivity of `G'`
  have hconn' : G'.Connected := by
    have : Nonempty V' := ⟨⟨v, hv_not3⟩⟩
    refine SimpleGraph.Connected.mk fun a b => ?_
    obtain ⟨w⟩ := hconn a.1 b.1
    let proj : Fin n → V' := fun z => if hz : z ∈ P3del then ⟨v, hv_not3⟩ else ⟨z, hz⟩
    have hstep : ∀ {p₁ p₂ : Fin n}, G.Adj p₁ p₂ → G'.Reachable (proj p₁) (proj p₂) := by
      intro p₁ p₂ h12
      by_cases h1 : p₁ ∈ P3del
      · by_cases h2 : p₂ ∈ P3del
        · simp only [proj, dif_pos h1, dif_pos h2]; exact Reachable.refl _
        · simp only [proj, dif_pos h1, dif_neg h2]
          rcases hP3_adj_out p₁ h1 p₂ h2 h12 with hp2 | hp2
          · exact Adj.reachable (Or.inr (Or.inl ⟨rfl, hp2⟩))
          · have : (⟨v, hv_not3⟩ : V') = ⟨p₂, h2⟩ := Subtype.ext hp2.symm
            rw [this]
      · by_cases h2 : p₂ ∈ P3del
        · simp only [proj, dif_neg h1, dif_pos h2]
          rcases hP3_adj_out p₂ h2 p₁ h1 h12.symm with hp1 | hp1
          · exact Adj.reachable (Or.inr (Or.inr ⟨hp1, rfl⟩))
          · have : (⟨p₁, h1⟩ : V') = ⟨v, hv_not3⟩ := Subtype.ext hp1
            rw [this]
        · simp only [proj, dif_neg h1, dif_neg h2]; exact Adj.reachable (Or.inl h12)
    have hwalk : ∀ {p₁ p₂ : Fin n} (walk : G.Walk p₁ p₂), G'.Reachable (proj p₁) (proj p₂) := by
      intro p₁ p₂ walk
      induction walk with
      | nil => exact Reachable.refl _
      | cons hadj _ ih => exact (hstep hadj).trans ih
    have hr := hwalk w
    simpa [proj, dif_neg a.2, dif_neg b.2] using hr
  -- Identify the new `P₂` component `C_new = {x₀', x₁'}`
  let C_new : (lowSubgraph G').ConnectedComponent :=
    (lowSubgraph G').connectedComponentMk ⟨⟨x₀, hx0_not3⟩, hdeg_x0'⟩
  have hCnew_verts : lowCompVerts G' C_new = {⟨x₀, hx0_not3⟩, ⟨x₁, hx1_not3⟩} := by
    ext y
    rw [mem_lowCompVerts]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hydeg, hyc⟩
      have hr : (lowSubgraph G').Reachable ⟨⟨x₀, hx0_not3⟩, hdeg_x0'⟩ ⟨y, hydeg⟩ :=
        SimpleGraph.ConnectedComponent.exact hyc.symm
      obtain ⟨w⟩ := hr
      suffices ∀ {a b : {z : V' | G'.degree z = 2}} (walk : (lowSubgraph G').Walk a b),
          (a.1 = ⟨x₀, hx0_not3⟩ ∨ a.1 = ⟨x₁, hx1_not3⟩) →
          (b.1 = ⟨x₀, hx0_not3⟩ ∨ b.1 = ⟨x₁, hx1_not3⟩) by
        exact this w (Or.inl rfl)
      intro a b walk
      induction walk with
      | nil => exact id
      | @cons a₁ a₂ a₃ h12 _ ih =>
        intro ha1
        apply ih
        have hbadj : G'.Adj a₁.1 a₂.1 := h12
        rcases ha1 with h0 | h1
        · rw [h0] at hbadj
          have hmem : a₂.1 ∈ G'.neighborFinset ⟨x₀, hx0_not3⟩ := (SimpleGraph.mem_neighborFinset G' _ _).mpr hbadj
          rw [hNx0'] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with hv | h1'
          · exfalso; have h2 : G'.degree a₂.1 = 2 := a₂.2; rw [hv] at h2; omega
          · exact Or.inr h1'
        · rw [h1] at hbadj
          have hmem : a₂.1 ∈ G'.neighborFinset ⟨x₁, hx1_not3⟩ := (SimpleGraph.mem_neighborFinset G' _ _).mpr hbadj
          rw [hNx1'] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h0' | hv
          · exact Or.inl h0'
          · exfalso; have h2 : G'.degree a₂.1 = 2 := a₂.2; rw [hv] at h2; omega
    · rintro (rfl | rfl)
      · exact ⟨hdeg_x0', rfl⟩
      · refine ⟨hdeg_x1', SimpleGraph.ConnectedComponent.eq.mpr (Adj.reachable ?_)⟩
        exact show (lowSubgraph G').Adj ⟨⟨x₁, hx1_not3⟩, hdeg_x1'⟩ ⟨⟨x₀, hx0_not3⟩, hdeg_x0'⟩ from
          Or.inl ((hp_adj ⟨1, by omega⟩ ⟨0, by omega⟩).mpr (Or.inr rfl))
  have hCnew_card : (lowCompVerts G' C_new).card = 2 := by
    rw [hCnew_verts, Finset.card_pair (fun h => hne01 (congrArg Subtype.val h))]
  have hCnew_red : IsReducedLowComp G' C_new := by unfold IsReducedLowComp; omega
  have hCnew_not_ch : ¬ IsChargedLowComp G' C_new := by unfold IsChargedLowComp; omega
  -- Transfer all other low components via `lowComp_transfer_count` on `S = V \ P`
  let S : Finset (Fin n) := Finset.univ \ P
  have hS_notP : ∀ z ∈ S, z ∉ P := fun z hz => (Finset.mem_sdiff.mp hz).2
  let f : {z : Fin n // z ∈ S} ↪ V' :=
    ⟨fun z => ⟨z.1, fun h3 => hS_notP z.1 z.2 (hP3_sub h3)⟩,
      fun _ _ h => Subtype.ext (congrArg (Subtype.val : V' → Fin n) h)⟩
  have htr := lowComp_transfer_count (G := G) (G' := G') S f
    (fun z => by rw [hdeg_eq]; rfl)
    (fun z => by rw [hdeg_eq]; rfl)
    (fun z₁ z₂ => by
      change (G.Adj z₁.1 z₂.1 ∨ (z₁.1 = v ∧ z₂.1 = x₁) ∨ (z₁.1 = x₁ ∧ z₂.1 = v)) ↔ G.Adj z₁.1 z₂.1
      have h1 : z₁.1 ≠ x₁ := fun h => hS_notP z₁.1 z₁.2 (h ▸ hx1_in)
      have h2 : z₂.1 ≠ x₁ := fun h => hS_notP z₂.1 z₂.2 (h ▸ hx1_in)
      tauto)
    (fun z hzdeg w hzw => by
      have hzv : z.1 ≠ v := fun h => by rw [h] at hzdeg; unfold IsHigh at hu₀_hi; omega
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hwP => ?_⟩
      exact hzv (hx_not_adj_out w hwP z.1 (hS_notP z.1 z.2) hzw.symm))
    (fun z hzdeg' w hzw' => by
      have hzdeg : G.degree z.1 = 2 := (hdeg_eq (f z)).symm.trans hzdeg'
      have hzv : z.1 ≠ v := fun h => by rw [h] at hzdeg; unfold IsHigh at hu₀_hi; omega
      have hzx1 : z.1 ≠ x₁ := fun h => hS_notP z.1 z.2 (h ▸ hx1_in)
      have hGzw : G.Adj z.1 w.1 := by
        rcases hzw' with hG | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hG
        · exact (hzv h1).elim
        · exact (hzx1 h1).elim
      have hw_notP : w.1 ∉ P := fun hwP =>
        hzv (hx_not_adj_out w.1 hwP z.1 (hS_notP z.1 z.2) hGzw.symm)
      exact ⟨⟨w.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw_notP⟩⟩, Subtype.ext rfl⟩)
  have hpart_G' : ∀ Q' : (lowSubgraph G').ConnectedComponent,
      Q' ≠ C_new ↔ (∃ x : {z : Fin n // z ∈ S}, f x ∈ lowCompVerts G' Q') := by
    intro Q'
    constructor
    · intro hne
      obtain ⟨y, hyQ'⟩ := lowCompVerts_nonempty G' Q'
      have hy_notP : y.1 ∉ P := fun hyP => by
        rw [hP_eq] at hyP
        simp only [Finset.mem_insert, Finset.mem_singleton] at hyP
        rcases hyP with h0 | h1 | h2 | h3 | h4
        · apply hne
          have hy_eq : y = ⟨x₀, hx0_not3⟩ := Subtype.ext h0
          rw [hy_eq] at hyQ'
          exact ((mem_lowCompVerts G' Q' _).mp hyQ').2.symm
        · apply hne
          have hy_eq : y = ⟨x₁, hx1_not3⟩ := Subtype.ext h1
          rw [hy_eq] at hyQ'
          exact ((mem_lowCompVerts G' Q' _).mp hyQ').2.symm.trans
            ((mem_lowCompVerts G' C_new _).mp (by rw [hCnew_verts]; simp)).2
        · exact y.2 (by rw [h2]; simp [P3del])
        · exact y.2 (by rw [h3]; simp [P3del])
        · exact y.2 (by rw [h4]; simp [P3del])
      exact ⟨⟨y.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy_notP⟩⟩, hyQ'⟩
    · rintro ⟨x, hxQ'⟩ rfl
      rw [hCnew_verts] at hxQ'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxQ'
      rcases hxQ' with h | h
      · exact hS_notP x.1 x.2 ((congrArg (Subtype.val : V' → Fin n) h) ▸ hx0_in)
      · exact hS_notP x.1 x.2 ((congrArg (Subtype.val : V' → Fin n) h) ▸ hx1_in)
  have hred' : IsReducedLow G' := fun Q' => by
    by_cases hQ : Q' = C_new
    · rw [hQ]; exact hCnew_red
    · obtain ⟨Q, _, _, _, hred_iff, _⟩ := htr.1 Q' ((hpart_G' Q').mp hQ)
      exact hred_iff.mpr (hred Q)
  have hC_ch : IsChargedLowComp G C := by
    unfold IsChargedLowComp
    right; right
    refine ⟨by omega, by omega, ?_⟩
    rw [hext, Finset.card_singleton]
  have hhy_eq : hyChargedCount G' + 1 = hyChargedCount G := by
    rw [hyChargedCount_eq_card_filter, hyChargedCount_eq_card_filter]
    have heq' : (componentFinset (lowSubgraph G')).filter (IsChargedLowComp G') =
        (componentFinset (lowSubgraph G')).filter fun Q' =>
          (∃ x : {z : Fin n // z ∈ S}, f x ∈ lowCompVerts G' Q') ∧ IsChargedLowComp G' Q' := by
      ext Q'
      simp only [Finset.mem_filter, mem_componentFinset, true_and, ← hpart_G']
      exact ⟨fun hch => ⟨fun h => hCnew_not_ch (h ▸ hch), hch⟩, And.right⟩
    have heqG : (componentFinset (lowSubgraph G)).filter (fun Q =>
          (∃ z ∈ lowCompVerts G Q, z ∈ S) ∧ IsChargedLowComp G Q) =
        ((componentFinset (lowSubgraph G)).filter (IsChargedLowComp G)).erase C := by
      ext Q
      simp only [Finset.mem_filter, Finset.mem_erase, mem_componentFinset, true_and]
      constructor
      · rintro ⟨⟨z, hzQ, hzS⟩, hch⟩
        exact ⟨fun h => by rw [h] at hzQ; exact hS_notP z hzS hzQ, hch⟩
      · rintro ⟨hQne, hch⟩
        obtain ⟨z, hzQ⟩ := lowCompVerts_nonempty G Q
        have hzP : z ∉ P := fun hzP =>
          hQne (((mem_lowCompVerts G Q z).mp hzQ).2.symm.trans ((mem_lowCompVerts G C z).mp hzP).2)
        exact ⟨⟨z, hzQ, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzP⟩⟩, hch⟩
    have hC_mem : C ∈ (componentFinset (lowSubgraph G)).filter (IsChargedLowComp G) :=
      Finset.mem_filter.mpr ⟨mem_componentFinset _ C, hC_ch⟩
    have htr_card :
        ((componentFinset (lowSubgraph G')).filter fun Q' =>
          (∃ x : {z : Fin n // z ∈ S}, f x ∈ lowCompVerts G' Q') ∧ IsChargedLowComp G' Q').card =
        ((componentFinset (lowSubgraph G)).filter fun Q =>
          (∃ z ∈ lowCompVerts G Q, z ∈ S) ∧ IsChargedLowComp G Q).card := by
      have h := htr.2.1
      refine (congrArg Finset.card (Finset.filter_congr_decidable _ _ _)).trans ?_
      exact h.trans (congrArg Finset.card (Finset.filter_congr_decidable _ _ _))
    rw [heq', htr_card, heqG]
    exact Finset.card_erase_add_one hC_mem
  -- TDS lifting: `γ_t(G) ≤ γ_t(G') + 2`
  have htds' : totalDominationNumber G ≤ totalDominationNumber G' + 2 := by
    -- Find a neighbor `w₀` of `v` outside `P`
    have hw₀_ex : ∃ w₀ : Fin n, G.Adj v w₀ ∧ w₀ ∉ P := by
      have hNv_sub : (G.neighborFinset v).filter (· ∈ P) ⊆ {x₀, x₄} := by
        intro z hz
        obtain ⟨hzN, hzP⟩ := Finset.mem_filter.mp hz
        have hzv : G.Adj z v := ((SimpleGraph.mem_neighborFinset G v z).mp hzN).symm
        rw [hP_eq] at hzP
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzP ⊢
        rcases hzP with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · have hvN : v ∈ G.neighborFinset x₁ := (SimpleGraph.mem_neighborFinset G _ _).mpr hzv
          rw [hNx1] at hvN; simp only [Finset.mem_insert, Finset.mem_singleton] at hvN
          rcases hvN with h | h <;> exact (hv_not_P (h ▸ (hp_mem _).mpr ⟨_, rfl⟩)).elim
        · have hvN : v ∈ G.neighborFinset x₂ := (SimpleGraph.mem_neighborFinset G _ _).mpr hzv
          rw [hNx2] at hvN; simp only [Finset.mem_insert, Finset.mem_singleton] at hvN
          rcases hvN with h | h <;> exact (hv_not_P (h ▸ (hp_mem _).mpr ⟨_, rfl⟩)).elim
        · have hvN : v ∈ G.neighborFinset x₃ := (SimpleGraph.mem_neighborFinset G _ _).mpr hzv
          rw [hNx3] at hvN; simp only [Finset.mem_insert, Finset.mem_singleton] at hvN
          rcases hvN with h | h <;> exact (hv_not_P (h ▸ (hp_mem _).mpr ⟨_, rfl⟩)).elim
        · exact Or.inr rfl
      have hsplit := Finset.card_filter_add_card_filter_not (s := G.neighborFinset v) (p := (· ∈ P))
      have hle2 : ((G.neighborFinset v).filter (· ∈ P)).card ≤ 2 :=
        (Finset.card_le_card hNv_sub).trans Finset.card_le_two
      rw [SimpleGraph.card_neighborFinset_eq_degree] at hsplit
      unfold IsHigh at hu₀_hi
      have hpos : 0 < ((G.neighborFinset v).filter (· ∉ P)).card := by omega
      obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp hpos
      obtain ⟨hwN, hwP⟩ := Finset.mem_filter.mp hw₀
      exact ⟨w₀, (SimpleGraph.mem_neighborFinset G v w₀).mp hwN, hwP⟩
    obtain ⟨w₀, hvw₀, hw₀P⟩ := hw₀_ex
    have hiso' : HasNoIsolated G' := hasNoIsolated_of_two_le_degree hmin'
    obtain ⟨D', hD'card, hD'tds⟩ := exists_totalDominationNumber_card_eq hiso'
    let D₀ : Finset (Fin n) := D'.map ⟨Subtype.val, Subtype.val_injective⟩
    have hD₀_card : D₀.card = D'.card := Finset.card_map _
    -- Every `y ∉ P` with `y ≠ v` is dominated in `G` by some `d ∈ D₀` with `d ≠ x₀` and `d ≠ x₁`!
    have hdom_out : ∀ y : Fin n, y ∉ P → y ≠ v →
        ∃ d ∈ D₀, d ≠ x₀ ∧ d ≠ x₁ ∧ G.Adj d y := by
      intro y hyP hyv
      have hy3 : y ∉ P3del := fun h => hyP (hP3_sub h)
      obtain ⟨d, hdD', hd_adj⟩ := hD'tds ⟨y, hy3⟩
      have hd0 : d.1 ≠ x₀ := fun h => by
        have hdeq : d = ⟨x₀, hx0_not3⟩ := Subtype.ext h
        rw [hdeq] at hd_adj
        have hmem : (⟨y, hy3⟩ : V') ∈ G'.neighborFinset ⟨x₀, hx0_not3⟩ :=
          (SimpleGraph.mem_neighborFinset G' _ _).mpr hd_adj
        rw [hNx0'] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h' | h'
        · exact hyv (congrArg Subtype.val h')
        · have hyeq : y = x₁ := congrArg Subtype.val h'; exact hyP (hyeq ▸ hx1_in)
      have hd1 : d.1 ≠ x₁ := fun h => by
        have hdeq : d = ⟨x₁, hx1_not3⟩ := Subtype.ext h
        rw [hdeq] at hd_adj
        have hmem : (⟨y, hy3⟩ : V') ∈ G'.neighborFinset ⟨x₁, hx1_not3⟩ :=
          (SimpleGraph.mem_neighborFinset G' _ _).mpr hd_adj
        rw [hNx1'] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h' | h'
        · have hyeq : y = x₀ := congrArg Subtype.val h'; exact hyP (hyeq ▸ hx0_in)
        · exact hyv (congrArg Subtype.val h')
      have hGdy : G.Adj d.1 y := by
        rcases hd_adj with hG | ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hG
        · exact (hyP (by rw [show y = x₁ from h2]; exact hx1_in)).elim
        · exact (hd1 h1).elim
      exact ⟨d.1, Finset.mem_map.mpr ⟨d, hdD', rfl⟩, hd0, hd1, hGdy⟩
    -- Helper: any set `D` containing `(D₀.erase x₀).erase x₁` and `{v, w₀, x₂, x₃}` is a TDS of `G`!
    have htds_of_sup : ∀ D : Finset (Fin n),
        (∀ d ∈ D₀, d ≠ x₀ → d ≠ x₁ → d ∈ D) →
        v ∈ D → w₀ ∈ D → x₂ ∈ D → x₃ ∈ D →
        IsTotalDominatingSet G D := by
      intro D hsub hvD hw₀D hx2D hx3D w
      by_cases hwP : w ∈ P
      · rw [hP_eq] at hwP
        simp only [Finset.mem_insert, Finset.mem_singleton] at hwP
        rcases hwP with rfl | rfl | rfl | rfl | rfl
        · exact ⟨v, hvD, hx0_v.symm⟩
        · exact ⟨x₂, hx2D, ((hp_adj ⟨1, by omega⟩ ⟨2, by omega⟩).mpr (Or.inl rfl)).symm⟩
        · exact ⟨x₃, hx3D, ((hp_adj ⟨2, by omega⟩ ⟨3, by omega⟩).mpr (Or.inl rfl)).symm⟩
        · exact ⟨x₂, hx2D, ((hp_adj ⟨3, by omega⟩ ⟨2, by omega⟩).mpr (Or.inr rfl)).symm⟩
        · exact ⟨v, hvD, hx4_v.symm⟩
      · by_cases hwv : w = v
        · subst hwv; exact ⟨w₀, hw₀D, hvw₀.symm⟩
        · obtain ⟨d, hdD₀, hd0, hd1, hdw⟩ := hdom_out w hwP hwv
          exact ⟨d, hsub d hdD₀ hd0 hd1, hdw⟩
    -- Four cases on `x₀ ∈ D₀` and `x₁ ∈ D₀`
    by_cases hx0D : x₀ ∈ D₀
    · by_cases hx1D : x₁ ∈ D₀
      · -- Case 1: both `x₀, x₁ ∈ D₀`
        let D := ((D₀.erase x₀).erase x₁) ∪ {v, w₀, x₂, x₃}
        have hDtds : IsTotalDominatingSet G D := htds_of_sup D
          (fun d hd hd0 hd1 => Finset.mem_union_left _
            (Finset.mem_erase.mpr ⟨hd1, Finset.mem_erase.mpr ⟨hd0, hd⟩⟩))
          (Finset.mem_union_right _ (by simp))
          (Finset.mem_union_right _ (by simp))
          (Finset.mem_union_right _ (by simp))
          (Finset.mem_union_right _ (by simp))
        have hle := totalDominationNumber_le hDtds
        have h1 := Finset.card_erase_add_one hx0D
        have hx1_er : x₁ ∈ D₀.erase x₀ := Finset.mem_erase.mpr ⟨hne01.symm, hx1D⟩
        have h2 := Finset.card_erase_add_one hx1_er
        have hcardD : D.card ≤ ((D₀.erase x₀).erase x₁).card + 4 := by
          calc D.card
              ≤ ((D₀.erase x₀).erase x₁).card + ({v, w₀, x₂, x₃} : Finset (Fin n)).card :=
                Finset.card_union_le _ _
            _ ≤ _ + 4 := by
                have c1 := Finset.card_insert_le v ({w₀, x₂, x₃} : Finset (Fin n))
                have c2 := Finset.card_insert_le w₀ ({x₂, x₃} : Finset (Fin n))
                have c3 := Finset.card_le_two (a := x₂) (b := x₃)
                omega
        omega
      · -- Case 2: `x₀ ∈ D₀, x₁ ∉ D₀` => `v ∈ D₀`
        have hvD₀ : v ∈ D₀ := by
          obtain ⟨d, hdD', hd_adj⟩ := hD'tds ⟨x₀, hx0_not3⟩
          have hmem : d ∈ G'.neighborFinset ⟨x₀, hx0_not3⟩ :=
            (SimpleGraph.mem_neighborFinset G' _ _).mpr hd_adj.symm
          rw [hNx0'] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl
          · exact Finset.mem_map.mpr ⟨⟨v, hv_not3⟩, hdD', rfl⟩
          · exact (hx1D (Finset.mem_map.mpr ⟨⟨x₁, hx1_not3⟩, hdD', rfl⟩)).elim
        let D := (D₀.erase x₀) ∪ {w₀, x₂, x₃}
        have hDtds : IsTotalDominatingSet G D := htds_of_sup D
          (fun d hd hd0 _ => Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hd0, hd⟩))
          (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hv_ne0, hvD₀⟩))
          (Finset.mem_union_right _ (by simp))
          (Finset.mem_union_right _ (by simp))
          (Finset.mem_union_right _ (by simp))
        have hle := totalDominationNumber_le hDtds
        have h1 := Finset.card_erase_add_one hx0D
        have hcardD : D.card ≤ (D₀.erase x₀).card + 3 := by
          calc D.card
              ≤ (D₀.erase x₀).card + ({w₀, x₂, x₃} : Finset (Fin n)).card := Finset.card_union_le _ _
            _ ≤ _ + 3 := by
                have c1 := Finset.card_insert_le w₀ ({x₂, x₃} : Finset (Fin n))
                have c2 := Finset.card_le_two (a := x₂) (b := x₃)
                omega
        omega
    · by_cases hx1D : x₁ ∈ D₀
      · -- Case 3: `x₀ ∉ D₀, x₁ ∈ D₀` => `v ∈ D₀`
        have hvD₀ : v ∈ D₀ := by
          obtain ⟨d, hdD', hd_adj⟩ := hD'tds ⟨x₁, hx1_not3⟩
          have hmem : d ∈ G'.neighborFinset ⟨x₁, hx1_not3⟩ :=
            (SimpleGraph.mem_neighborFinset G' _ _).mpr hd_adj.symm
          rw [hNx1'] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl
          · exact (hx0D (Finset.mem_map.mpr ⟨⟨x₀, hx0_not3⟩, hdD', rfl⟩)).elim
          · exact Finset.mem_map.mpr ⟨⟨v, hv_not3⟩, hdD', rfl⟩
        let D := (D₀.erase x₁) ∪ {w₀, x₂, x₃}
        have hDtds : IsTotalDominatingSet G D := htds_of_sup D
          (fun d hd _ hd1 => Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hd1, hd⟩))
          (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hv_ne1, hvD₀⟩))
          (Finset.mem_union_right _ (by simp))
          (Finset.mem_union_right _ (by simp))
          (Finset.mem_union_right _ (by simp))
        have hle := totalDominationNumber_le hDtds
        have h1 := Finset.card_erase_add_one hx1D
        have hcardD : D.card ≤ (D₀.erase x₁).card + 3 := by
          calc D.card
              ≤ (D₀.erase x₁).card + ({w₀, x₂, x₃} : Finset (Fin n)).card := Finset.card_union_le _ _
            _ ≤ _ + 3 := by
                have c1 := Finset.card_insert_le w₀ ({x₂, x₃} : Finset (Fin n))
                have c2 := Finset.card_le_two (a := x₂) (b := x₃)
                omega
        omega
      · -- Case 4: `x₀ ∉ D₀, x₁ ∉ D₀` => `v ∈ D₀`, and `v` is dominated in `G` by `D₀`!
        have hvD₀ : v ∈ D₀ := by
          obtain ⟨d, hdD', hd_adj⟩ := hD'tds ⟨x₀, hx0_not3⟩
          have hmem : d ∈ G'.neighborFinset ⟨x₀, hx0_not3⟩ :=
            (SimpleGraph.mem_neighborFinset G' _ _).mpr hd_adj.symm
          rw [hNx0'] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl
          · exact Finset.mem_map.mpr ⟨⟨v, hv_not3⟩, hdD', rfl⟩
          · exact (hx1D (Finset.mem_map.mpr ⟨⟨x₁, hx1_not3⟩, hdD', rfl⟩)).elim
        let D := D₀ ∪ {x₂, x₃}
        have hDtds : IsTotalDominatingSet G D := by
          intro w
          by_cases hwP : w ∈ P
          · rw [hP_eq] at hwP
            simp only [Finset.mem_insert, Finset.mem_singleton] at hwP
            rcases hwP with rfl | rfl | rfl | rfl | rfl
            · exact ⟨v, Finset.mem_union_left _ hvD₀, hx0_v.symm⟩
            · exact ⟨x₂, Finset.mem_union_right _ (by simp), ((hp_adj ⟨1, by omega⟩ ⟨2, by omega⟩).mpr (Or.inl rfl)).symm⟩
            · exact ⟨x₃, Finset.mem_union_right _ (by simp), ((hp_adj ⟨2, by omega⟩ ⟨3, by omega⟩).mpr (Or.inl rfl)).symm⟩
            · exact ⟨x₂, Finset.mem_union_right _ (by simp), ((hp_adj ⟨3, by omega⟩ ⟨2, by omega⟩).mpr (Or.inr rfl)).symm⟩
            · exact ⟨v, Finset.mem_union_left _ hvD₀, hx4_v.symm⟩
          · by_cases hwv : w = v
            · subst w
              obtain ⟨d, hdD', hd_adj⟩ := hD'tds ⟨v, hv_not3⟩
              have hd1 : d.1 ≠ x₁ := fun h => hx1D (Finset.mem_map.mpr ⟨d, hdD', h⟩)
              have hGdv : G.Adj d.1 v := by
                rcases hd_adj with hG | ⟨_, h2⟩ | ⟨h1, _⟩
                · exact hG
                · exact (hv_ne1 h2).elim
                · exact (hd1 h1).elim
              exact ⟨d.1, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨d, hdD', rfl⟩), hGdv⟩
            · obtain ⟨d, hdD₀, _, _, hdw⟩ := hdom_out w hwP hwv
              exact ⟨d, Finset.mem_union_left _ hdD₀, hdw⟩
        have hle := totalDominationNumber_le hDtds
        have hcardD : D.card ≤ D₀.card + 2 := by
          calc D.card
              ≤ D₀.card + ({x₂, x₃} : Finset (Fin n)).card := Finset.card_union_le _ _
            _ ≤ D₀.card + 2 := by have := Finset.card_le_two (a := x₂) (b := x₃); omega
        omega
  -- Transport `G'` to `Fin m`
  let m := Fintype.card V'
  let eW : V' ≃ Fin m := Fintype.equivFin V'
  let H := graphTransport G' eW
  let iso : G' ≃g H := graphTransportIso G' eW
  refine ⟨m, H, inferInstance, hcard', connected_of_iso iso hconn',
    fun y => by have h1 : H.degree y = G'.degree (iso.symm y) := (iso.symm.degree_eq y).symm
                have h2 := hmin' (iso.symm y); omega,
    ⟨iso ⟨v, hv_not3⟩, by have h1 : H.degree (iso ⟨v, hv_not3⟩) = G'.degree ⟨v, hv_not3⟩ := iso.degree_eq _
                          omega⟩,
    (isReducedLow_iso iso).mp hred',
    by rw [← totalDominationNumber_iso iso]; exact htds',
    by rw [← hyChargedCount_iso iso]; exact hhy_eq⟩

/-- **Henning–Yeo Observation 6 (`P₃` with `u = v`, when all low components have order `≤ 3`):**
Deletes `C`, attaches triangle gadget `X` and diamond gadget `Z` to `v`, producing a reduced graph
`H` on `Fin (n + 4)` with `hyChargedCount H + 1 ≤ hyChargedCount G` and
`totalDominationNumber G + 2 ≤ totalDominationNumber H`. -/
lemma obs6_p3_same_end {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hconn : G.Connected) (hmin : ∀ v : Fin n, 2 ≤ G.degree v)
    (hhigh : ∃ v : Fin n, 3 ≤ G.degree v)
    (hle3 : ∀ Q : (lowSubgraph G).ConnectedComponent, (lowCompVerts G Q).card ≤ 3)
    (C : (lowSubgraph G).ConnectedComponent)
    (hC3 : (lowCompVerts G C).card = 3)
    {v : Fin n} (hext : lowCompExtNeighbors G C = {v}) :
    ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (_ : DecidableRel H.Adj),
      m = n + 4 ∧
      H.Connected ∧
      (∀ y : Fin m, 2 ≤ H.degree y) ∧
      (∃ y : Fin m, 3 ≤ H.degree y) ∧
      IsReducedLow H ∧
      totalDominationNumber G + 2 ≤ totalDominationNumber H ∧
      hyChargedCount H + 1 ≤ hyChargedCount G := by
  classical
  let P := lowCompVerts G C
  obtain ⟨_, p, u₀, v₀, hp_inj, hp_mem, hp_adj, hu₀_hi, _, hext₀, _, hge2⟩ :=
    lowComp_is_path hconn hmin hhigh C
  have hu₀_eq : u₀ = v := Finset.mem_singleton.mp (by rw [← hext, hext₀]; simp)
  have hv₀_eq : v₀ = v := Finset.mem_singleton.mp (by rw [← hext, hext₀]; simp)
  subst u₀; subst v₀
  have hge2' := hge2 (by omega)
  let x₀ := p ⟨0, by omega⟩
  let x₁ := p ⟨1, by omega⟩
  let x₂ := p ⟨2, by omega⟩
  have hP_eq : P = {x₀, x₁, x₂} := by
    ext z
    change z ∈ lowCompVerts G C ↔ _
    rw [hp_mem]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
      rcases hi with h | h | h
      · left; congr 1; exact Fin.ext h
      · right; left; congr 1; exact Fin.ext h
      · right; right; congr 1; exact Fin.ext h
    · rintro (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
  have hv_not_P : v ∉ P := fun h => by
    have := lowCompVerts_degree_eq_two h; unfold IsHigh at hu₀_hi; omega
  have hne02 : x₀ ≠ x₂ := fun h => by have := congrArg Fin.val (hp_inj h); simp at this
  have hNx0 : G.neighborFinset x₀ = {v, x₁} := hge2'.1
  have hNx1 : G.neighborFinset x₁ = {x₀, x₂} := by
    have h := hge2'.2.2 1 (by omega) (by omega)
    convert h using 2
  have hNx2 : G.neighborFinset x₂ = {x₁, v} := by
    have h := hge2'.2.1
    have h2 : (⟨(lowCompVerts G C).card - 1, by omega⟩ : Fin (lowCompVerts G C).card) =
        ⟨2, by omega⟩ := Fin.ext (by simp only; omega)
    have h1 : (⟨(lowCompVerts G C).card - 2, by omega⟩ : Fin (lowCompVerts G C).card) =
        ⟨1, by omega⟩ := Fin.ext (by simp only; omega)
    rw [h2, h1] at h; exact h
  have hx0_v : G.Adj x₀ v := (SimpleGraph.mem_neighborFinset G _ _).mp (by rw [hNx0]; simp)
  have hx2_v : G.Adj x₂ v := (SimpleGraph.mem_neighborFinset G _ _).mp (by rw [hNx2]; simp)
  have hx_not_adj_out : ∀ z ∈ P, ∀ w ∉ P, G.Adj z w → w = v := by
    intro z hz w hw hzw
    have hdegw : 3 ≤ G.degree w := by
      by_contra hlt
      have h2 : G.degree w = 2 := by have := hmin w; omega
      apply hw
      obtain ⟨hzdeg, hzc⟩ := (mem_lowCompVerts G C z).mp hz
      refine (mem_lowCompVerts G C w).mpr ⟨h2, ?_⟩
      rw [← hzc]
      exact SimpleGraph.ConnectedComponent.eq.mpr
        (Adj.reachable (show (lowSubgraph G).Adj ⟨w, h2⟩ ⟨z, hzdeg⟩ from hzw.symm))
    have hw_ext : w ∈ lowCompExtNeighbors G C :=
      (mem_lowCompExtNeighbors G C w).mpr ⟨hdegw, z, hz, hzw⟩
    rw [hext] at hw_ext
    exact Finset.mem_singleton.mp hw_ext
  let G₀ := G.induce {x : Fin n | x ∉ P}
  let v' : {x : Fin n // x ∉ P} := ⟨v, hv_not_P⟩
  let G₁ := attachX G₀ {v'}
  let G' := attachZ G₁ {Sum.inl v'}
  have hcard' : Fintype.card ((↑{x : Fin n | x ∉ P} ⊕ Fin 3) ⊕ Fin 4) = n + 4 := by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    have h1 := Fintype.card_subtype_compl (p := fun x : Fin n => x ∈ P)
    have h2 : Fintype.card {x : Fin n // x ∈ P} = 3 := by rw [Fintype.card_coe]; exact hC3
    have h3 : P.card ≤ Fintype.card (Fin n) := Finset.card_le_univ P
    have hP3 : P.card = 3 := hC3
    simp only [Fintype.card_fin] at h1 h3
    change Fintype.card {x : Fin n // x ∉ P} + 3 + 4 = n + 4
    omega
  -- Degrees in `G'`
  have hdeg_G₀_ne : ∀ y : {x : Fin n // x ∉ P}, y ≠ v' → G₀.degree y = G.degree y.1 := by
    intro y hyv
    have hy_ne : y.1 ≠ v := fun h => hyv (Subtype.ext h)
    have hmap : (G₀.neighborFinset y).map ⟨Subtype.val, Subtype.val_injective⟩ = G.neighborFinset y.1 := by
      ext z
      rw [Finset.mem_map, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨w, hw, rfl⟩; exact (SimpleGraph.mem_neighborFinset G₀ y w).mp hw
      · intro hyz
        have hz_notP : z ∉ P := fun hzP => hy_ne (hx_not_adj_out z hzP y.1 y.2 hyz.symm)
        exact ⟨⟨z, hz_notP⟩, (SimpleGraph.mem_neighborFinset G₀ y ⟨z, hz_notP⟩).mpr hyz, rfl⟩
    have hc := congrArg Finset.card hmap
    rw [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.card_neighborFinset_eq_degree] at hc
    exact hc
  have hdeg_G₀_v : G₀.degree v' + 2 = G.degree v := by
    have hmap : (G₀.neighborFinset v').map ⟨Subtype.val, Subtype.val_injective⟩ =
        ((G.neighborFinset v).erase x₀).erase x₂ := by
      ext z
      rw [Finset.mem_map, Finset.mem_erase, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨w, hw, rfl⟩
        refine ⟨fun h => w.2 (by dsimp at h; rw [h]; exact (hp_mem _).mpr ⟨⟨2, by omega⟩, rfl⟩),
          fun h => w.2 (by dsimp at h; rw [h]; exact (hp_mem _).mpr ⟨⟨0, by omega⟩, rfl⟩),
          (SimpleGraph.mem_neighborFinset G₀ v' w).mp hw⟩
      · rintro ⟨hz2, hz0, hvz⟩
        have hz_notP : z ∉ P := fun hzP => by
          rw [hP_eq] at hzP; simp only [Finset.mem_insert, Finset.mem_singleton] at hzP
          rcases hzP with rfl | rfl | rfl
          · exact hz0 rfl
          · have hvN : v ∈ G.neighborFinset x₁ := (SimpleGraph.mem_neighborFinset G _ _).mpr hvz.symm
            rw [hNx1] at hvN; simp only [Finset.mem_insert, Finset.mem_singleton] at hvN
            rcases hvN with h | h <;> exact hv_not_P (h ▸ (hp_mem _).mpr ⟨_, rfl⟩)
          · exact hz2 rfl
        exact ⟨⟨z, hz_notP⟩, (SimpleGraph.mem_neighborFinset G₀ v' ⟨z, hz_notP⟩).mpr hvz, rfl⟩
    have hx0_mem : x₀ ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G _ _).mpr hx0_v.symm
    have hx2_mem : x₂ ∈ (G.neighborFinset v).erase x₀ :=
      Finset.mem_erase.mpr ⟨hne02.symm, (SimpleGraph.mem_neighborFinset G _ _).mpr hx2_v.symm⟩
    have hc := congrArg Finset.card hmap
    rw [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree] at hc
    have h1 := Finset.card_erase_add_one hx0_mem
    have h2 := Finset.card_erase_add_one hx2_mem
    rw [SimpleGraph.card_neighborFinset_eq_degree] at h1
    omega
  have hdeg_inl_inl : ∀ y : {x : Fin n // x ∉ P}, G'.degree (Sum.inl (Sum.inl y)) = G.degree y.1 := by
    intro y
    rw [attachZ_degree_inl, attachX_degree_inl]
    by_cases hyv : y = v'
    · subst hyv
      simp only [Finset.mem_singleton, ↓reduceIte]
      change G₀.degree v' + 1 + 1 = G.degree v
      omega
    · have h1 : (Sum.inl y : ↑{x : Fin n | x ∉ P} ⊕ Fin 3) ∉ ({Sum.inl v'} : Finset _) := by
        simp [hyv]
      have h2 : y ∉ ({v'} : Finset _) := by simp [hyv]
      rw [if_neg h1, if_neg h2, add_zero, add_zero]
      exact hdeg_G₀_ne y hyv
  have hdeg_x0 : G'.degree (Sum.inl (Sum.inr 0)) = 3 := by
    rw [attachZ_degree_inl, if_neg (by simp), add_zero, attachX_degree_inr_zero, Finset.card_singleton]
  have hdeg_x1 : G'.degree (Sum.inl (Sum.inr 1)) = 2 := by
    rw [attachZ_degree_inl, if_neg (by simp), add_zero, attachX_degree_inr_one]
  have hdeg_x2 : G'.degree (Sum.inl (Sum.inr 2)) = 2 := by
    rw [attachZ_degree_inl, if_neg (by simp), add_zero, attachX_degree_inr_two]
  have hdeg_z0 : G'.degree (Sum.inr 0) = 3 := by
    rw [attachZ_degree_inr_zero, Finset.card_singleton]
  have hdeg_z1 : G'.degree (Sum.inr 1) = 3 := attachZ_degree_inr_one G₁ _
  have hdeg_z2 : G'.degree (Sum.inr 2) = 3 := attachZ_degree_inr_two G₁ _
  have hdeg_z3 : G'.degree (Sum.inr 3) = 2 := attachZ_degree_inr_three G₁ _
  have hmin' : ∀ y, 2 ≤ G'.degree y := by
    intro y
    cases y with
    | inl u =>
      cases u with
      | inl x => rw [hdeg_inl_inl]; exact hmin x.1
      | inr i =>
        fin_cases i
        · exact le_trans (by omega) (le_of_eq hdeg_x0.symm)
        · exact le_of_eq hdeg_x1.symm
        · exact le_of_eq hdeg_x2.symm
    | inr i =>
      fin_cases i
      · exact le_trans (by omega) (le_of_eq hdeg_z0.symm)
      · exact le_trans (by omega) (le_of_eq hdeg_z1.symm)
      · exact le_trans (by omega) (le_of_eq hdeg_z2.symm)
      · exact le_of_eq hdeg_z3.symm
  -- Connectivity of `G'`
  have hconn' : G'.Connected := by
    have : Nonempty ((↑{x : Fin n | x ∉ P} ⊕ Fin 3) ⊕ Fin 4) := ⟨Sum.inr 0⟩
    have hconn₀ : G₀.Connected := by
      have : Nonempty ↑{x : Fin n | x ∉ P} := ⟨v'⟩
      refine SimpleGraph.Connected.mk fun a b => ?_
      obtain ⟨w⟩ := hconn a.1 b.1
      let proj : Fin n → {x : Fin n // x ∉ P} := fun z => if hz : z ∈ P then v' else ⟨z, hz⟩
      have hstep : ∀ {p₁ p₂ : Fin n}, G.Adj p₁ p₂ → G₀.Reachable (proj p₁) (proj p₂) := by
        intro p₁ p₂ h12
        by_cases h1 : p₁ ∈ P
        · by_cases h2 : p₂ ∈ P
          · simp only [proj, dif_pos h1, dif_pos h2]; exact Reachable.refl _
          · simp only [proj, dif_pos h1, dif_neg h2]
            have hp2 := hx_not_adj_out p₁ h1 p₂ h2 h12
            have : v' = ⟨p₂, h2⟩ := Subtype.ext hp2.symm
            rw [this]
        · by_cases h2 : p₂ ∈ P
          · simp only [proj, dif_neg h1, dif_pos h2]
            have hp1 := hx_not_adj_out p₂ h2 p₁ h1 h12.symm
            have : (⟨p₁, h1⟩ : {x : Fin n // x ∉ P}) = v' := Subtype.ext hp1
            rw [this]
          · simp only [proj, dif_neg h1, dif_neg h2]; exact Adj.reachable h12
      have hwalk : ∀ {p₁ p₂ : Fin n} (walk : G.Walk p₁ p₂), G₀.Reachable (proj p₁) (proj p₂) := by
        intro p₁ p₂ walk
        induction walk with
        | nil => exact Reachable.refl _
        | cons hadj _ ih => exact (hstep hadj).trans ih
      simpa [proj, dif_neg a.2, dif_neg b.2] using hwalk w
    have hto_v : ∀ y : (↑{x : Fin n | x ∉ P} ⊕ Fin 3) ⊕ Fin 4,
        G'.Reachable y (Sum.inl (Sum.inl v')) := by
      intro y
      cases y with
      | inl u =>
        cases u with
        | inl x =>
          obtain ⟨w⟩ := hconn₀ x v'
          suffices ∀ {a b : {q : Fin n // q ∉ P}} (walk : G₀.Walk a b),
              G'.Reachable (Sum.inl (Sum.inl a)) (Sum.inl (Sum.inl b)) by
            exact this w
          intro a b walk
          induction walk with
          | nil => exact Reachable.refl _
          | cons hadj _ ih =>
            exact (Adj.reachable (show G'.Adj (Sum.inl (Sum.inl _)) (Sum.inl (Sum.inl _)) from hadj)).trans ih
        | inr i =>
          have h0 : G'.Reachable (Sum.inl (Sum.inr 0)) (Sum.inl (Sum.inl v')) :=
            Adj.reachable (show G'.Adj (Sum.inl (Sum.inr 0)) (Sum.inl (Sum.inl v')) by simp [G', G₁, attachZ, attachX])
          fin_cases i
          · exact h0
          · exact (Adj.reachable (show G'.Adj (Sum.inl (Sum.inr 1)) (Sum.inl (Sum.inr 0)) by
              simp [G', G₁, attachZ, attachX])).trans h0
          · exact (Adj.reachable (show G'.Adj (Sum.inl (Sum.inr 2)) (Sum.inl (Sum.inr 0)) by
              simp [G', G₁, attachZ, attachX])).trans h0
      | inr i =>
        have h0 : G'.Reachable (Sum.inr 0) (Sum.inl (Sum.inl v')) :=
          Adj.reachable (show G'.Adj (Sum.inr 0) (Sum.inl (Sum.inl v')) by simp [G', attachZ])
        fin_cases i
        · exact h0
        · exact (Adj.reachable (show G'.Adj (Sum.inr 1) (Sum.inr 0) by simp [G', attachZ])).trans h0
        · exact (Adj.reachable (show G'.Adj (Sum.inr 2) (Sum.inr 0) by simp [G', attachZ])).trans h0
        · exact (Adj.reachable (show G'.Adj (Sum.inr 3) (Sum.inr 1) by simp [G', attachZ])).trans
            ((Adj.reachable (show G'.Adj (Sum.inr 1) (Sum.inr 0) by simp [G', attachZ])).trans h0)
    exact SimpleGraph.Connected.mk fun a b => (hto_v a).trans (hto_v b).symm
  -- Low component transfer via `lowComp_card_le_three_count_of_embed`!
  let B' : Finset ((↑{x : Fin n | x ∉ P} ⊕ Fin 3) ⊕ Fin 4) :=
    {Sum.inl (Sum.inr 1), Sum.inl (Sum.inr 2), Sum.inr 3}
  let g : (↑{x : Fin n | x ∉ P} ⊕ Fin 3) ⊕ Fin 4 → Fin n := fun y =>
    match y with
    | Sum.inl (Sum.inl x) => x.1
    | _ => v
  have hlow_notB_inl : ∀ y : (↑{x : Fin n | x ∉ P} ⊕ Fin 3) ⊕ Fin 4,
      G'.degree y = 2 → y ∉ B' → ∃ x : {x : Fin n // x ∉ P}, y = Sum.inl (Sum.inl x) := by
    intro y hydeg hynotB
    cases y with
    | inl u =>
      cases u with
      | inl x => exact ⟨x, rfl⟩
      | inr i =>
        exfalso
        fin_cases i
        · simp only [Fin.zero_eta] at hydeg; omega
        · exact hynotB (by simp [B'])
        · exact hynotB (by simp [B'])
    | inr i =>
      exfalso
      fin_cases i
      · simp only [Fin.zero_eta] at hydeg; omega
      · simp only [Fin.mk_one] at hydeg; omega
      · simp only [Fin.reduceFinMk] at hydeg; omega
      · exact hynotB (by simp [B'])
  have hB'_small : ∀ Q' : (lowSubgraph G').ConnectedComponent,
      (∃ y ∈ lowCompVerts G' Q', y ∈ B') → (lowCompVerts G' Q').card ≤ 2 := by
    rintro Q' ⟨y₀, hy₀Q', hy₀B'⟩
    simp only [B', Finset.mem_insert, Finset.mem_singleton] at hy₀B'
    rcases hy₀B' with rfl | rfl | rfl
    · have hsub : lowCompVerts G' Q' ⊆ {Sum.inl (Sum.inr 1), Sum.inl (Sum.inr 2)} := by
        intro z hz
        obtain ⟨hzdeg, hzc⟩ := (mem_lowCompVerts G' Q' z).mp hz
        have hr : (lowSubgraph G').Reachable ⟨Sum.inl (Sum.inr 1), hdeg_x1⟩ ⟨z, hzdeg⟩ :=
          SimpleGraph.ConnectedComponent.exact
            (((mem_lowCompVerts G' Q' _).mp hy₀Q').2.trans hzc.symm)
        obtain ⟨w⟩ := hr
        suffices ∀ {a b : {q | G'.degree q = 2}} (walk : (lowSubgraph G').Walk a b),
            (a.1 = Sum.inl (Sum.inr 1) ∨ a.1 = Sum.inl (Sum.inr 2)) →
            b.1 ∈ ({Sum.inl (Sum.inr 1), Sum.inl (Sum.inr 2)} : Finset _) by
          exact this w (Or.inl rfl)
        intro a b walk
        induction walk with
        | nil => intro ha; rcases ha with h | h <;> simp [h]
        | @cons a₁ a₂ _ h12 _ ih =>
          intro ha1
          apply ih
          have hbadj : G'.Adj a₁.1 a₂.1 := h12
          rcases ha1 with h1 | h2
          · rw [h1] at hbadj
            cases ha2 : a₂.1 with
            | inr _ => rw [ha2] at hbadj; simp [G', attachZ] at hbadj
            | inl u =>
              cases u with
              | inl _ => rw [ha2] at hbadj; simp [G', G₁, attachZ, attachX] at hbadj
              | inr j =>
                rw [ha2] at hbadj
                have hd : G'.degree (Sum.inl (Sum.inr j)) = 2 := ha2 ▸ a₂.2
                fin_cases j
                · simp only [Fin.zero_eta] at hd; omega
                · simp [G', G₁, attachZ, attachX] at hbadj
                · exact Or.inr rfl
          · rw [h2] at hbadj
            cases ha2 : a₂.1 with
            | inr _ => rw [ha2] at hbadj; simp [G', attachZ] at hbadj
            | inl u =>
              cases u with
              | inl _ => rw [ha2] at hbadj; simp [G', G₁, attachZ, attachX] at hbadj
              | inr j =>
                rw [ha2] at hbadj
                have hd : G'.degree (Sum.inl (Sum.inr j)) = 2 := ha2 ▸ a₂.2
                fin_cases j
                · simp only [Fin.zero_eta] at hd; omega
                · exact Or.inl rfl
                · simp [G', G₁, attachZ, attachX] at hbadj
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    · have hsub : lowCompVerts G' Q' ⊆ {Sum.inl (Sum.inr 1), Sum.inl (Sum.inr 2)} := by
        intro z hz
        obtain ⟨hzdeg, hzc⟩ := (mem_lowCompVerts G' Q' z).mp hz
        have hr : (lowSubgraph G').Reachable ⟨Sum.inl (Sum.inr 2), hdeg_x2⟩ ⟨z, hzdeg⟩ :=
          SimpleGraph.ConnectedComponent.exact
            (((mem_lowCompVerts G' Q' _).mp hy₀Q').2.trans hzc.symm)
        obtain ⟨w⟩ := hr
        suffices ∀ {a b : {q | G'.degree q = 2}} (walk : (lowSubgraph G').Walk a b),
            (a.1 = Sum.inl (Sum.inr 1) ∨ a.1 = Sum.inl (Sum.inr 2)) →
            b.1 ∈ ({Sum.inl (Sum.inr 1), Sum.inl (Sum.inr 2)} : Finset _) by
          exact this w (Or.inr rfl)
        intro a b walk
        induction walk with
        | nil => intro ha; rcases ha with h | h <;> simp [h]
        | @cons a₁ a₂ _ h12 _ ih =>
          intro ha1
          apply ih
          have hbadj : G'.Adj a₁.1 a₂.1 := h12
          rcases ha1 with h1 | h2
          · rw [h1] at hbadj
            cases ha2 : a₂.1 with
            | inr _ => rw [ha2] at hbadj; simp [G', attachZ] at hbadj
            | inl u =>
              cases u with
              | inl _ => rw [ha2] at hbadj; simp [G', G₁, attachZ, attachX] at hbadj
              | inr j =>
                rw [ha2] at hbadj
                have hd : G'.degree (Sum.inl (Sum.inr j)) = 2 := ha2 ▸ a₂.2
                fin_cases j
                · simp only [Fin.zero_eta] at hd; omega
                · simp [G', G₁, attachZ, attachX] at hbadj
                · exact Or.inr rfl
          · rw [h2] at hbadj
            cases ha2 : a₂.1 with
            | inr _ => rw [ha2] at hbadj; simp [G', attachZ] at hbadj
            | inl u =>
              cases u with
              | inl _ => rw [ha2] at hbadj; simp [G', G₁, attachZ, attachX] at hbadj
              | inr j =>
                rw [ha2] at hbadj
                have hd : G'.degree (Sum.inl (Sum.inr j)) = 2 := ha2 ▸ a₂.2
                fin_cases j
                · simp only [Fin.zero_eta] at hd; omega
                · exact Or.inl rfl
                · simp [G', G₁, attachZ, attachX] at hbadj
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    · have hsub : lowCompVerts G' Q' ⊆ {Sum.inr 3} := by
        intro z hz
        obtain ⟨hzdeg, hzc⟩ := (mem_lowCompVerts G' Q' z).mp hz
        have hr : (lowSubgraph G').Reachable ⟨Sum.inr 3, hdeg_z3⟩ ⟨z, hzdeg⟩ :=
          SimpleGraph.ConnectedComponent.exact
            (((mem_lowCompVerts G' Q' _).mp hy₀Q').2.trans hzc.symm)
        obtain ⟨w⟩ := hr
        cases w with
        | nil => simp
        | @cons _ b _ hab _ =>
          exfalso
          have hbadj : G'.Adj (Sum.inr 3) b.1 := hab
          cases hb1 : b.1 with
          | inl _ => rw [hb1] at hbadj; simp [G', attachZ] at hbadj
          | inr j =>
            rw [hb1] at hbadj
            have hbdeg : G'.degree (Sum.inr j) = 2 := hb1 ▸ b.2
            fin_cases j
            · simp [G', attachZ] at hbadj
            · simp only [Fin.mk_one] at hbdeg; omega
            · simp only [Fin.reduceFinMk] at hbdeg; omega
            · simp [G', attachZ] at hbadj
      exact (Finset.card_le_card hsub).trans (by simp)
  have ⟨_, hred', hhy_le⟩ := lowComp_card_le_three_count_of_embed hle3 C hC3 B' hB'_small g
    (fun y₁ y₂ h1 h1B h2 h2B hgeq => by
      obtain ⟨x₁, rfl⟩ := hlow_notB_inl y₁ h1 h1B
      obtain ⟨x₂, rfl⟩ := hlow_notB_inl y₂ h2 h2B
      dsimp [g] at hgeq
      exact congrArg (fun x => Sum.inl (Sum.inl x)) (Subtype.ext hgeq))
    (fun y hy hyB => by
      obtain ⟨x, rfl⟩ := hlow_notB_inl y hy hyB
      rw [hdeg_inl_inl] at hy; exact hy)
    (fun y hy hyB => by
      obtain ⟨x, rfl⟩ := hlow_notB_inl y hy hyB
      exact x.2)
    (fun y z hy hyB hz hyz => by
      obtain ⟨x, rfl⟩ := hlow_notB_inl y hy hyB
      have hznotB : z ∉ B' := fun hzB => by
        simp only [B', Finset.mem_insert, Finset.mem_singleton] at hzB
        rcases hzB with rfl | rfl | rfl <;> simp [G', G₁, attachZ, attachX] at hyz
      obtain ⟨x', rfl⟩ := hlow_notB_inl z hz hznotB
      exact ⟨hznotB, hyz⟩)
  -- TDS lifting: `totalDominationNumber G + 2 ≤ totalDominationNumber G'`
  have htds' : totalDominationNumber G + 2 ≤ totalDominationNumber G' := by
    have hiso' : HasNoIsolated G' := hasNoIsolated_of_two_le_degree hmin'
    obtain ⟨D', hD'card, hD'tds⟩ := exists_totalDominationNumber_card_eq hiso'
    -- Normalize triangle gadget `X` inside `G'`
    obtain ⟨D₁, hD₁tds, hD₁card, hx0D₁, _, _, ⟨a, ha_not, ha_adj, haD₁⟩, _⟩ :=
      normalize_tds_triangle_gadget
        (H := G')
        (x₀ := Sum.inl (Sum.inr 0)) (x₁ := Sum.inl (Sum.inr 1)) (x₂ := Sum.inl (Sum.inr 2))
        (a₀ := Sum.inl (Sum.inl v'))
        (by simp [G', G₁, attachZ, attachX]) (by simp [G', G₁, attachZ, attachX])
        (by simp [G', G₁, attachZ, attachX])
        (fun w hw => by
          cases w with
          | inr _ => simp [G', attachZ] at hw
          | inl u =>
            cases u with
            | inl _ => simp [G', G₁, attachZ, attachX] at hw
            | inr j => fin_cases j <;> simp [G', G₁, attachZ, attachX] at hw ⊢)
        (fun w hw => by
          cases w with
          | inr _ => simp [G', attachZ] at hw
          | inl u =>
            cases u with
            | inl _ => simp [G', G₁, attachZ, attachX] at hw
            | inr j => fin_cases j <;> simp [G', G₁, attachZ, attachX] at hw ⊢)
        (by simp) (by simp [G', G₁, attachZ, attachX]) hD'tds
    have ha_eq : a = Sum.inl (Sum.inl v') := by
      cases a with
      | inr _ => simp [G', attachZ] at ha_adj
      | inl u =>
        cases u with
        | inl x =>
          simp only [G', G₁, attachZ, attachX, Finset.mem_singleton] at ha_adj
          exact congrArg (fun q => Sum.inl (Sum.inl q)) ha_adj.1
        | inr j =>
          exfalso; apply ha_not
          fin_cases j <;> simp
    subst ha_eq
    -- Normalize diamond gadget `Z` inside `G'` (preserving all `Sum.inl` memberships!)
    obtain ⟨D₂, hD₂tds, hD₂card, hD₂right, hD₂left⟩ := attachZ_normalize_tds hD₁tds
    have hv'D₂ : Sum.inl (Sum.inl v') ∈ D₂ := (hD₂left _).mpr haD₁
    have hx0D₂ : Sum.inl (Sum.inr 0) ∈ D₂ := (hD₂left _).mpr hx0D₁
    have hz0D₂ : Sum.inr 0 ∈ D₂ := (hD₂right 0).mpr (Or.inl rfl)
    have hz1D₂ : Sum.inr 1 ∈ D₂ := (hD₂right 1).mpr (Or.inr rfl)
    let D₀' : Finset {x : Fin n // x ∉ P} := Finset.univ.filter fun y => Sum.inl (Sum.inl y) ∈ D₂
    let D₀ : Finset (Fin n) := D₀'.map ⟨Subtype.val, Subtype.val_injective⟩
    let D : Finset (Fin n) := insert x₀ D₀
    have hvD₀ : v ∈ D₀ := Finset.mem_map.mpr ⟨v', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv'D₂⟩, rfl⟩
    have hDtds : IsTotalDominatingSet G D := by
      intro w
      by_cases hwP : w ∈ P
      · rw [hP_eq] at hwP; simp only [Finset.mem_insert, Finset.mem_singleton] at hwP
        rcases hwP with rfl | rfl | rfl
        · exact ⟨v, Finset.mem_insert_of_mem hvD₀, hx0_v.symm⟩
        · exact ⟨x₀, Finset.mem_insert_self _ _, ((hp_adj ⟨1, by omega⟩ ⟨0, by omega⟩).mpr (Or.inr rfl)).symm⟩
        · exact ⟨v, Finset.mem_insert_of_mem hvD₀, hx2_v.symm⟩
      · by_cases hwv : w = v
        · subst hwv; exact ⟨x₀, Finset.mem_insert_self _ _, hx0_v⟩
        · obtain ⟨d, hdD₂, hd_adj⟩ := hD₂tds (Sum.inl (Sum.inl ⟨w, hwP⟩))
          cases d with
          | inr i =>
            exfalso
            simp only [attachZ, Finset.mem_singleton] at hd_adj
            exact hwv (congrArg Subtype.val (Sum.inl.inj hd_adj.1))
          | inl u =>
            cases u with
            | inr j =>
              exfalso
              simp only [G₁, attachZ, attachX, Finset.mem_singleton] at hd_adj
              exact hwv (congrArg Subtype.val hd_adj.1)
            | inl y =>
              have hyD₀ : y.1 ∈ D₀ :=
                Finset.mem_map.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdD₂⟩, rfl⟩
              exact ⟨y.1, Finset.mem_insert_of_mem hyD₀, hd_adj⟩
    have hD₂_ge : D₀'.card + 3 ≤ D₂.card := by
      let emb : {x : Fin n // x ∉ P} ↪ (↑{x : Fin n | x ∉ P} ⊕ Fin 3) ⊕ Fin 4 :=
        ⟨fun y => Sum.inl (Sum.inl y), fun _ _ h => Sum.inl.inj (Sum.inl.inj h)⟩
      let S₃ : Finset ((↑{x : Fin n | x ∉ P} ⊕ Fin 3) ⊕ Fin 4) :=
        {Sum.inl (Sum.inr 0), Sum.inr 0, Sum.inr 1}
      have hsub : D₀'.map emb ∪ S₃ ⊆ D₂ := by
        intro q hq
        rcases Finset.mem_union.mp hq with hL | hR
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hL
          exact (Finset.mem_filter.mp hy).2
        · simp only [S₃, Finset.mem_insert, Finset.mem_singleton] at hR
          rcases hR with rfl | rfl | rfl <;> assumption
      have hdisj : Disjoint (D₀'.map emb) S₃ := by
        rw [Finset.disjoint_left]
        intro q h1 h2
        obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp h1
        change Sum.inl (Sum.inl y) ∈ S₃ at h2
        simp [S₃] at h2
      have hS₃_card : S₃.card = 3 := by
        simp [S₃]
      have hc := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, hS₃_card] at hc
      exact hc
    have hD_card : D.card ≤ D₀'.card + 1 := by
      calc D.card ≤ D₀.card + 1 := Finset.card_insert_le _ _
        _ = D₀'.card + 1 := by rw [Finset.card_map]
    have hle := totalDominationNumber_le hDtds
    omega
  -- Transport `G'` to `Fin m`
  let m := Fintype.card ((↑{x : Fin n | x ∉ P} ⊕ Fin 3) ⊕ Fin 4)
  let eW : ((↑{x : Fin n | x ∉ P} ⊕ Fin 3) ⊕ Fin 4) ≃ Fin m := Fintype.equivFin _
  let H := graphTransport G' eW
  let iso : G' ≃g H := graphTransportIso G' eW
  refine ⟨m, H, inferInstance, hcard', connected_of_iso iso hconn',
    fun y => by
      calc 2 ≤ G'.degree (iso.symm y) := hmin' (iso.symm y)
        _ = _ := by convert iso.symm.degree_eq y,
    ⟨iso (Sum.inr 0), by
      calc 3 ≤ G'.degree (Sum.inr 0) := by omega
        _ = _ := by convert (iso.degree_eq (Sum.inr 0)).symm⟩,
    (isReducedLow_iso iso).mp hred',
    by rw [← totalDominationNumber_iso iso]; exact htds',
    by rw [← hyChargedCount_iso iso]; exact hhy_le⟩


/-- Unpacks a `P₃` low component `C` with 2 distinct exterior neighbors into explicit path vertices
`x₀ - x₁ - x₂` and distinct high exterior neighbors `u, v` with `x₀ ~ u` and `x₂ ~ v`. -/
private lemma p3_decomp {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hconn : G.Connected) (hmin : ∀ v : Fin n, 2 ≤ G.degree v)
    (hhigh : ∃ v : Fin n, 3 ≤ G.degree v)
    (C : (lowSubgraph G).ConnectedComponent)
    (hC3 : (lowCompVerts G C).card = 3)
    (hcard_ext : (lowCompExtNeighbors G C).card = 2) :
    ∃ u v x₀ x₁ x₂ : Fin n,
      u ≠ v ∧ 3 ≤ G.degree u ∧ 3 ≤ G.degree v ∧
      lowCompVerts G C = {x₀, x₁, x₂} ∧
      lowCompExtNeighbors G C = {u, v} ∧
      u ∉ lowCompVerts G C ∧ v ∉ lowCompVerts G C ∧
      x₀ ≠ x₁ ∧ x₀ ≠ x₂ ∧ x₁ ≠ x₂ ∧
      G.neighborFinset x₀ = {u, x₁} ∧
      G.neighborFinset x₁ = {x₀, x₂} ∧
      G.neighborFinset x₂ = {x₁, v} ∧
      (∀ z ∈ lowCompVerts G C, ∀ w ∉ lowCompVerts G C, G.Adj z w → w = u ∨ w = v) := by
  obtain ⟨_, p, u, v, hp_inj, hp_mem, _, hu_hi, hv_hi, hext, _, hge2⟩ :=
    lowComp_is_path hconn hmin hhigh C
  have huv : u ≠ v := by
    intro h; rw [h, Finset.pair_eq_singleton] at hext
    rw [hext, Finset.card_singleton] at hcard_ext; omega
  have hge2' := hge2 (by omega)
  let x₀ : Fin n := p ⟨0, by omega⟩
  let x₁ : Fin n := p ⟨1, by omega⟩
  let x₂ : Fin n := p ⟨2, by omega⟩
  have hP_eq : lowCompVerts G C = {x₀, x₁, x₂} := by
    ext z; rw [hp_mem]; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨i, hi⟩, rfl⟩
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨⟨0, by omega⟩, rfl⟩
      · exact ⟨⟨1, by omega⟩, rfl⟩
      · exact ⟨⟨2, by omega⟩, rfl⟩
  have hu_not_P : u ∉ lowCompVerts G C := fun h => by
    have := lowCompVerts_degree_eq_two h; unfold IsHigh at hu_hi; omega
  have hv_not_P : v ∉ lowCompVerts G C := fun h => by
    have := lowCompVerts_degree_eq_two h; unfold IsHigh at hv_hi; omega
  have hne01 : x₀ ≠ x₁ := fun h => by have := congrArg Fin.val (hp_inj h); dsimp at this; omega
  have hne02 : x₀ ≠ x₂ := fun h => by have := congrArg Fin.val (hp_inj h); dsimp at this; omega
  have hne12 : x₁ ≠ x₂ := fun h => by have := congrArg Fin.val (hp_inj h); dsimp at this; omega
  have hNx0 : G.neighborFinset x₀ = {u, x₁} := hge2'.1
  have hNx1 : G.neighborFinset x₁ = {x₀, x₂} := by
    simpa [x₀, x₁, x₂] using hge2'.2.2 1 (by omega) (by omega)
  have hNx2 : G.neighborFinset x₂ = {x₁, v} := by
    have h := hge2'.2.1
    have hidx1 : (⟨(lowCompVerts G C).card - 1, by omega⟩ : Fin (lowCompVerts G C).card) =
        ⟨2, by omega⟩ := Fin.ext (by dsimp; omega)
    have hidx2 : (⟨(lowCompVerts G C).card - 2, by omega⟩ : Fin (lowCompVerts G C).card) =
        ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx1, hidx2] at h; exact h
  have hout : ∀ z ∈ lowCompVerts G C, ∀ w ∉ lowCompVerts G C, G.Adj z w → w = u ∨ w = v := by
    intro z hzP w hwP hzw
    have hw_hi : 3 ≤ G.degree w := by
      have hw2 := hmin w
      by_contra hlt
      have hwdeg : G.degree w = 2 := by omega
      have hzdeg : G.degree z = 2 := lowCompVerts_degree_eq_two hzP
      have hreach : (lowSubgraph G).Reachable ⟨z, hzdeg⟩ ⟨w, hwdeg⟩ :=
        Adj.reachable (show (lowSubgraph G).Adj ⟨z, hzdeg⟩ ⟨w, hwdeg⟩ from hzw)
      have hcomp := SimpleGraph.ConnectedComponent.eq.mpr hreach
      exact hwP ((mem_lowCompVerts G C w).mpr ⟨hwdeg, hcomp.symm.trans ((mem_lowCompVerts G C z).mp hzP).2⟩)
    have hw_mem : w ∈ lowCompExtNeighbors G C :=
      (mem_lowCompExtNeighbors G C w).mpr ⟨hw_hi, z, hzP, hzw⟩
    rw [hext] at hw_mem
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hw_mem
  exact ⟨u, v, x₀, x₁, x₂, huv, hu_hi, hv_hi, hP_eq, hext, hu_not_P, hv_not_P,
    hne01, hne02, hne12, hNx0, hNx1, hNx2, hout⟩

/-- **Henning–Yeo Observation 7(a):**
If a `P₃` component `C` with distinct exterior neighbors `u, v` has `W ≠ ∅` and `N_{uv} = ∅`,
then `G` is completely contained in `W ∪ {u, v, x₀, x₁, x₂}` and satisfies
`2 * totalDominationNumber G ≤ n + hyChargedCount G` directly. -/
private lemma obs7a_nuv_empty {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hconn : G.Connected) (_hmin : ∀ v : Fin n, 2 ≤ G.degree v)
    (C : (lowSubgraph G).ConnectedComponent)
    {u v x₀ x₁ x₂ : Fin n}
    (huv : u ≠ v) (hdu : 3 ≤ G.degree u) (_hdv : 3 ≤ G.degree v)
    (hP_eq : lowCompVerts G C = {x₀, x₁, x₂})
    (hu_not_P : u ∉ lowCompVerts G C) (hv_not_P : v ∉ lowCompVerts G C)
    (hne01 : x₀ ≠ x₁) (hne02 : x₀ ≠ x₂) (hne12 : x₁ ≠ x₂)
    (hNx0 : G.neighborFinset x₀ = {u, x₁})
    (hNx1 : G.neighborFinset x₁ = {x₀, x₂})
    (hNx2 : G.neighborFinset x₂ = {x₁, v})
    (hout : ∀ z ∈ lowCompVerts G C, ∀ w ∉ lowCompVerts G C, G.Adj z w → w = u ∨ w = v)
    (hW_ne : (Finset.univ.filter fun w : Fin n => G.degree w = 2 ∧ G.Adj u w ∧ G.Adj v w).Nonempty)
    (hNuv_empty : ((G.neighborFinset u ∪ G.neighborFinset v) \
      ((Finset.univ.filter fun w : Fin n => G.degree w = 2 ∧ G.Adj u w ∧ G.Adj v w) ∪
        {u, v, x₀, x₁, x₂})) = ∅) :
    2 * totalDominationNumber G ≤ n + hyChargedCount G := by
  classical
  let W : Finset (Fin n) := Finset.univ.filter fun w => G.degree w = 2 ∧ G.Adj u w ∧ G.Adj v w
  let R5 : Finset (Fin n) := {u, v, x₀, x₁, x₂}
  let R : Finset (Fin n) := W ∪ R5
  have hP_card : (lowCompVerts G C).card = 3 := by
    rw [hP_eq, Finset.card_insert_of_notMem (by simp [hne01, hne02]), Finset.card_pair hne12]
  have hhy_pos : 1 ≤ hyChargedCount G := by
    rw [hyChargedCount_eq_card_filter]
    exact Finset.card_pos.mpr ⟨C, Finset.mem_filter.mpr ⟨mem_componentFinset _ C,
      Or.inl (by omega)⟩⟩
  have hx0_u : G.Adj x₀ u := (SimpleGraph.mem_neighborFinset G _ _).mp (by rw [hNx0]; simp)
  have hx0_x1 : G.Adj x₀ x₁ := (SimpleGraph.mem_neighborFinset G _ _).mp (by rw [hNx0]; simp)
  have hx2_v : G.Adj x₂ v := (SimpleGraph.mem_neighborFinset G _ _).mp (by rw [hNx2]; simp)
  have hW_Nw : ∀ w ∈ W, G.neighborFinset w = {u, v} := by
    intro w hw
    obtain ⟨_, hdw, huw, hvw⟩ := Finset.mem_filter.mp hw
    have hsub : ({u, v} : Finset (Fin n)) ⊆ G.neighborFinset w := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact (SimpleGraph.mem_neighborFinset G _ _).mpr huw.symm
      · exact (SimpleGraph.mem_neighborFinset G _ _).mpr hvw.symm
    exact (Finset.eq_of_subset_of_card_le hsub (by
      rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pair huv]; omega)).symm
  have hdisj : Disjoint W R5 := by
    rw [Finset.disjoint_left]
    intro w hw hR5
    obtain ⟨_, _, huw, hvw⟩ := Finset.mem_filter.mp hw
    simp only [R5, Finset.mem_insert, Finset.mem_singleton] at hR5
    rcases hR5 with h | h | h | h | h
    · rw [h] at huw; exact G.loopless.irrefl _ huw
    · rw [h] at hvw; exact G.loopless.irrefl _ hvw
    · rw [h] at hvw
      have hmem : v ∈ G.neighborFinset x₀ := (SimpleGraph.mem_neighborFinset G _ _).mpr hvw.symm
      rw [hNx0] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h' | h'
      · exact huv h'.symm
      · exact hv_not_P (by rw [h', hP_eq]; simp)
    · rw [h] at huw
      have hmem : u ∈ G.neighborFinset x₁ := (SimpleGraph.mem_neighborFinset G _ _).mpr huw.symm
      rw [hNx1] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h' | h' <;> exact hu_not_P (by rw [h', hP_eq]; simp)
    · rw [h] at huw
      have hmem : u ∈ G.neighborFinset x₂ := (SimpleGraph.mem_neighborFinset G _ _).mpr huw.symm
      rw [hNx2] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h' | h'
      · exact hu_not_P (by rw [h', hP_eq]; simp)
      · exact huv h'
  have hR5_card : R5.card = 5 := by
    have hu0 : u ≠ x₀ := fun h => hu_not_P (by rw [h, hP_eq]; simp)
    have hu1 : u ≠ x₁ := fun h => hu_not_P (by rw [h, hP_eq]; simp)
    have hu2 : u ≠ x₂ := fun h => hu_not_P (by rw [h, hP_eq]; simp)
    have hv0 : v ≠ x₀ := fun h => hv_not_P (by rw [h, hP_eq]; simp)
    have hv1 : v ≠ x₁ := fun h => hv_not_P (by rw [h, hP_eq]; simp)
    have hv2 : v ≠ x₂ := fun h => hv_not_P (by rw [h, hP_eq]; simp)
    simp only [R5]
    rw [Finset.card_insert_of_notMem (by simp [huv, hu0, hu1, hu2]),
      Finset.card_insert_of_notMem (by simp [hv0, hv1, hv2]),
      Finset.card_insert_of_notMem (by simp [hne01, hne02]), Finset.card_pair hne12]
  have hR_closed : ∀ z ∈ R, ∀ y, G.Adj z y → y ∈ R := by
    intro z hz y hzy
    by_contra hyR
    have hyP : y ∉ lowCompVerts G C := fun h => by
      rw [hP_eq] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
      exact hyR (Finset.mem_union_right _ (by simp only [R5, Finset.mem_insert, Finset.mem_singleton]; tauto))
    rcases Finset.mem_union.mp hz with hzW | hz5
    · have hyN : y ∈ G.neighborFinset z := (SimpleGraph.mem_neighborFinset G _ _).mpr hzy
      rw [hW_Nw z hzW] at hyN; simp only [Finset.mem_insert, Finset.mem_singleton] at hyN
      rcases hyN with h | h <;> exact hyR (Finset.mem_union_right _ (by rw [h]; simp [R5]))
    · simp only [R5, Finset.mem_insert, Finset.mem_singleton] at hz5
      rcases hz5 with h | h | h | h | h
      · rw [h] at hzy
        have hy_mem : y ∈ (G.neighborFinset u ∪ G.neighborFinset v) \ R :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ ((SimpleGraph.mem_neighborFinset G _ _).mpr hzy), hyR⟩
        rw [hNuv_empty] at hy_mem; exact Finset.notMem_empty _ hy_mem
      · rw [h] at hzy
        have hy_mem : y ∈ (G.neighborFinset u ∪ G.neighborFinset v) \ R :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ ((SimpleGraph.mem_neighborFinset G _ _).mpr hzy), hyR⟩
        rw [hNuv_empty] at hy_mem; exact Finset.notMem_empty _ hy_mem
      · rw [h] at hzy
        rcases hout x₀ (by rw [hP_eq]; simp) y hyP hzy with h' | h' <;>
          exact hyR (Finset.mem_union_right _ (by rw [h']; simp [R5]))
      · rw [h] at hzy
        rcases hout x₁ (by rw [hP_eq]; simp) y hyP hzy with h' | h' <;>
          exact hyR (Finset.mem_union_right _ (by rw [h']; simp [R5]))
      · rw [h] at hzy
        rcases hout x₂ (by rw [hP_eq]; simp) y hyP hzy with h' | h' <;>
          exact hyR (Finset.mem_union_right _ (by rw [h']; simp [R5]))
  have hR_univ : ∀ z : Fin n, z ∈ R := by
    intro z
    obtain ⟨walk⟩ := hconn u z
    suffices ∀ {a b : Fin n} (w : G.Walk a b), a ∈ R → b ∈ R by
      exact this walk (Finset.mem_union_right _ (by simp [R5]))
    intro a b w
    induction w with
    | nil => exact id
    | cons hadj _ ih => intro ha; exact ih (hR_closed _ ha _ hadj)
  have hR_eq_univ : R = Finset.univ := Finset.eq_univ_iff_forall.mpr hR_univ
  have hn_eq : n = W.card + 5 := by
    have hc := congrArg Finset.card hR_eq_univ
    rw [Finset.card_union_of_disjoint hdisj, hR5_card, Finset.card_univ, Fintype.card_fin] at hc
    exact hc.symm
  have hW_pos : 1 ≤ W.card := Finset.card_pos.mpr hW_ne
  by_cases hW1 : W.card = 1
  · obtain ⟨w, hW_eq⟩ := Finset.card_eq_one.mp hW1
    have hwW : w ∈ W := by rw [hW_eq]; simp
    obtain ⟨_, _, huw, _⟩ := Finset.mem_filter.mp hwW
    have huv_adj : G.Adj u v := by
      by_contra hnot
      have hsub : G.neighborFinset u ⊆ {w, x₀} := by
        intro z hz
        have huz : G.Adj u z := (SimpleGraph.mem_neighborFinset G _ _).mp hz
        have hzR := hR_univ z
        rcases Finset.mem_union.mp hzR with hzW | hz5
        · rw [hW_eq, Finset.mem_singleton] at hzW; simp [hzW]
        · simp only [R5, Finset.mem_insert, Finset.mem_singleton] at hz5
          rcases hz5 with h | h | h | h | h
          · rw [h] at huz; exact (G.loopless.irrefl _ huz).elim
          · rw [h] at huz; exact (hnot huz).elim
          · rw [h]; simp
          · rw [h] at huz
            have hmem : u ∈ G.neighborFinset x₁ := (SimpleGraph.mem_neighborFinset G _ _).mpr huz.symm
            rw [hNx1] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h' | h' <;> exact (hu_not_P (by rw [h', hP_eq]; simp)).elim
          · rw [h] at huz
            have hmem : u ∈ G.neighborFinset x₂ := (SimpleGraph.mem_neighborFinset G _ _).mpr huz.symm
            rw [hNx2] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h' | h'
            · exact (hu_not_P (by rw [h', hP_eq]; simp)).elim
            · exact (huv h').elim
      have hc := (Finset.card_le_card hsub).trans Finset.card_le_two
      rw [SimpleGraph.card_neighborFinset_eq_degree] at hc
      omega
    let D : Finset (Fin n) := {u, v, x₀}
    have hDtds : IsTotalDominatingSet G D := by
      intro z
      rcases Finset.mem_union.mp (hR_univ z) with hzW | hz5
      · rw [hW_eq, Finset.mem_singleton] at hzW; subst z
        exact ⟨u, by simp [D], huw⟩
      · simp only [R5, Finset.mem_insert, Finset.mem_singleton] at hz5
        rcases hz5 with h | h | h | h | h <;> subst z
        · exact ⟨v, by simp [D], huv_adj.symm⟩
        · exact ⟨u, by simp [D], huv_adj⟩
        · exact ⟨u, by simp [D], hx0_u.symm⟩
        · exact ⟨x₀, by simp [D], hx0_x1⟩
        · exact ⟨v, by simp [D], hx2_v.symm⟩
    have hle := totalDominationNumber_le hDtds
    have hDcard : D.card ≤ 3 := by
      change ({u, v, x₀} : Finset (Fin n)).card ≤ 3
      have c1 := Finset.card_insert_le u ({v, x₀} : Finset (Fin n))
      have c2 := Finset.card_le_two (a := v) (b := x₀)
      omega
    omega
  · obtain ⟨w, hwW⟩ := hW_ne
    obtain ⟨_, _, huw, hvw⟩ := Finset.mem_filter.mp hwW
    let D : Finset (Fin n) := {u, v, x₀, w}
    have hDtds : IsTotalDominatingSet G D := by
      intro z
      rcases Finset.mem_union.mp (hR_univ z) with hzW | hz5
      · obtain ⟨_, _, huz, _⟩ := Finset.mem_filter.mp hzW
        exact ⟨u, by simp [D], huz⟩
      · simp only [R5, Finset.mem_insert, Finset.mem_singleton] at hz5
        rcases hz5 with h | h | h | h | h <;> subst z
        · exact ⟨w, by simp [D], huw.symm⟩
        · exact ⟨w, by simp [D], hvw.symm⟩
        · exact ⟨u, by simp [D], hx0_u.symm⟩
        · exact ⟨x₀, by simp [D], hx0_x1⟩
        · exact ⟨v, by simp [D], hx2_v.symm⟩
    have hle := totalDominationNumber_le hDtds
    have hDcard : D.card ≤ 4 := by
      change ({u, v, x₀, w} : Finset (Fin n)).card ≤ 4
      have c1 := Finset.card_insert_le u ({v, x₀, w} : Finset (Fin n))
      have c2 := Finset.card_insert_le v ({x₀, w} : Finset (Fin n))
      have c3 := Finset.card_le_two (a := x₀) (b := w)
      omega
    omega

set_option maxHeartbeats 600000 in
/-- Auxiliary lemma for **Henning–Yeo Observation 7(b)**: deletes one vertex `w₁ ∈ W` when
`2 ≤ W.card` and `v` has a neighbor `a ∈ N_{uv}`, preserving `IsReducedLow` and `hyChargedCount`
while strictly decreasing the vertex count by `1` and satisfying `γ_t(G) ≤ γ_t(H)`. -/
private lemma obs7b_w_ge_two_aux {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hconn : G.Connected) (hmin : ∀ v : Fin n, 2 ≤ G.degree v)
    (hle3 : ∀ Q : (lowSubgraph G).ConnectedComponent, (lowCompVerts G Q).card ≤ 3)
    (C : (lowSubgraph G).ConnectedComponent)
    {u v x₀ x₁ x₂ : Fin n}
    (huv : u ≠ v) (hdu : 3 ≤ G.degree u) (_hdv : 3 ≤ G.degree v)
    (hP_eq : lowCompVerts G C = {x₀, x₁, x₂})
    (hu_not_P : u ∉ lowCompVerts G C) (hv_not_P : v ∉ lowCompVerts G C)
    (hne01 : x₀ ≠ x₁) (hne02 : x₀ ≠ x₂) (hne12 : x₁ ≠ x₂)
    (hNx0 : G.neighborFinset x₀ = {u, x₁})
    (hNx1 : G.neighborFinset x₁ = {x₀, x₂})
    (hNx2 : G.neighborFinset x₂ = {x₁, v})
    (hout : ∀ z ∈ lowCompVerts G C, ∀ w ∉ lowCompVerts G C, G.Adj z w → w = u ∨ w = v)
    (hW_ge2 : 2 ≤ (Finset.univ.filter fun w : Fin n => G.degree w = 2 ∧ G.Adj u w ∧ G.Adj v w).card)
    {a : Fin n}
    (ha_notR : a ∉ ((Finset.univ.filter fun w : Fin n => G.degree w = 2 ∧ G.Adj u w ∧ G.Adj v w) ∪
        {u, v, x₀, x₁, x₂}))
    (hva : G.Adj v a) :
    ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (_ : DecidableRel H.Adj),
      m + 1 = n ∧ H.Connected ∧ (∀ y : Fin m, 2 ≤ H.degree y) ∧ (∃ y : Fin m, 3 ≤ H.degree y) ∧
      IsReducedLow H ∧
      totalDominationNumber G ≤ totalDominationNumber H ∧
      hyChargedCount H = hyChargedCount G := by
  classical
  let W : Finset (Fin n) := Finset.univ.filter fun w => G.degree w = 2 ∧ G.Adj u w ∧ G.Adj v w
  have hred : IsReducedLow G := isReducedLow_of_card_le_three hle3
  have hP_card : (lowCompVerts G C).card = 3 := by
    rw [hP_eq, Finset.card_insert_of_notMem (by simp [hne01, hne02]), Finset.card_pair hne12]
  have hW_Nw : ∀ w ∈ W, G.neighborFinset w = {u, v} := by
    intro w hw
    obtain ⟨_, hdw, huw, hvw⟩ := Finset.mem_filter.mp hw
    have hsub : ({u, v} : Finset (Fin n)) ⊆ G.neighborFinset w := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact (SimpleGraph.mem_neighborFinset G _ _).mpr huw.symm
      · exact (SimpleGraph.mem_neighborFinset G _ _).mpr hvw.symm
    exact (Finset.eq_of_subset_of_card_le hsub (by
      rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pair huv]; omega)).symm
  have hW_not_R5 : ∀ w ∈ W, w ∉ ({u, v, x₀, x₁, x₂} : Finset (Fin n)) := by
    intro w hw hR5
    obtain ⟨_, _, huw, hvw⟩ := Finset.mem_filter.mp hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hR5
    rcases hR5 with h | h | h | h | h
    · rw [h] at huw; exact G.loopless.irrefl _ huw
    · rw [h] at hvw; exact G.loopless.irrefl _ hvw
    · rw [h] at hvw
      have hmem : v ∈ G.neighborFinset x₀ := (SimpleGraph.mem_neighborFinset G _ _).mpr hvw.symm
      rw [hNx0] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h' | h'
      · exact huv h'.symm
      · exact hv_not_P (by rw [h', hP_eq]; simp)
    · rw [h] at huw
      have hmem : u ∈ G.neighborFinset x₁ := (SimpleGraph.mem_neighborFinset G _ _).mpr huw.symm
      rw [hNx1] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h' | h' <;> exact hu_not_P (by rw [h', hP_eq]; simp)
    · rw [h] at huw
      have hmem : u ∈ G.neighborFinset x₂ := (SimpleGraph.mem_neighborFinset G _ _).mpr huw.symm
      rw [hNx2] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h' | h'
      · exact hu_not_P (by rw [h', hP_eq]; simp)
      · exact huv h'
  have hW_gt1 : 1 < W.card := by change 2 ≤ W.card at hW_ge2; omega
  obtain ⟨w₁, hw₁W, w₂, hw₂W, hw12⟩ := Finset.one_lt_card.mp hW_gt1
  obtain ⟨_, hdw1, huw1, hvw1⟩ := Finset.mem_filter.mp hw₁W
  obtain ⟨_, hdw2, huw2, hvw2⟩ := Finset.mem_filter.mp hw₂W
  have hNw1 : G.neighborFinset w₁ = {u, v} := hW_Nw w₁ hw₁W
  have hNw2 : G.neighborFinset w₂ = {u, v} := hW_Nw w₂ hw₂W
  have hx0_u : G.Adj x₀ u := (SimpleGraph.mem_neighborFinset G _ _).mp (by rw [hNx0]; simp)
  have hx0_x1 : G.Adj x₀ x₁ := (SimpleGraph.mem_neighborFinset G _ _).mp (by rw [hNx0]; simp)
  have hx1_x2 : G.Adj x₁ x₂ := (SimpleGraph.mem_neighborFinset G _ _).mp (by rw [hNx1]; simp)
  have hx2_v : G.Adj x₂ v := (SimpleGraph.mem_neighborFinset G _ _).mp (by rw [hNx2]; simp)
  -- `4 ≤ G.degree v` via distinct neighbors `x₂, w₁, w₂, a`
  have hdv4 : 4 ≤ G.degree v := by
    have hsub : ({x₂, w₁, w₂, a} : Finset (Fin n)) ⊆ G.neighborFinset v := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact (SimpleGraph.mem_neighborFinset G _ _).mpr hx2_v.symm
      · exact (SimpleGraph.mem_neighborFinset G _ _).mpr hvw1
      · exact (SimpleGraph.mem_neighborFinset G _ _).mpr hvw2
      · exact (SimpleGraph.mem_neighborFinset G _ _).mpr hva
    have hx2_w1 : x₂ ≠ w₁ := fun h => hW_not_R5 w₁ hw₁W (by rw [← h]; simp)
    have hx2_w2 : x₂ ≠ w₂ := fun h => hW_not_R5 w₂ hw₂W (by rw [← h]; simp)
    have hx2_a : x₂ ≠ a := fun h => ha_notR (Finset.mem_union_right _ (by rw [← h]; simp))
    have hw1_a : w₁ ≠ a := fun h => ha_notR (Finset.mem_union_left _ (h ▸ hw₁W))
    have hw2_a : w₂ ≠ a := fun h => ha_notR (Finset.mem_union_left _ (h ▸ hw₂W))
    have hcard4 : ({x₂, w₁, w₂, a} : Finset (Fin n)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hx2_w1, hx2_w2, hx2_a]),
        Finset.card_insert_of_notMem (by simp [hw12, hw1_a]),
        Finset.card_pair hw2_a]
    have hc := Finset.card_le_card hsub
    rw [hcard4, SimpleGraph.card_neighborFinset_eq_degree] at hc
    exact hc
  -- Delete `w₁`: `G' = G.induce {x | x ≠ w₁}`
  let V' := {x : Fin n // x ≠ w₁}
  let G' : SimpleGraph V' := G.induce {x : Fin n | x ≠ w₁}
  have hu_ne : u ≠ w₁ := fun h => hW_not_R5 w₁ hw₁W (by rw [← h]; simp)
  have hv_ne : v ≠ w₁ := fun h => hW_not_R5 w₁ hw₁W (by rw [← h]; simp)
  have hx0_ne : x₀ ≠ w₁ := fun h => hW_not_R5 w₁ hw₁W (by rw [← h]; simp)
  have hx1_ne : x₁ ≠ w₁ := fun h => hW_not_R5 w₁ hw₁W (by rw [← h]; simp)
  have hx2_ne : x₂ ≠ w₁ := fun h => hW_not_R5 w₁ hw₁W (by rw [← h]; simp)
  let u' : V' := ⟨u, hu_ne⟩
  let v' : V' := ⟨v, hv_ne⟩
  let w₂' : V' := ⟨w₂, hw12.symm⟩
  let x₀' : V' := ⟨x₀, hx0_ne⟩
  let x₁' : V' := ⟨x₁, hx1_ne⟩
  let x₂' : V' := ⟨x₂, hx2_ne⟩
  have hcard' : Fintype.card V' + 1 = n := by
    have h1 := Fintype.card_subtype_compl (p := fun x : Fin n => x = w₁)
    have h2 : Fintype.card {x : Fin n // x = w₁} = 1 := Fintype.card_unique
    simp only [Fintype.card_fin] at h1
    have h3 : Fintype.card {x : Fin n // ¬ x = w₁} + 1 = n := by omega
    convert h3
  -- Exact degree formulas in `G'`
  have hdeg_u' : G'.degree u' + 1 = G.degree u := by
    have hmap : (G'.neighborFinset u').map ⟨Subtype.val, Subtype.val_injective⟩ =
        (G.neighborFinset u).erase w₁ := by
      ext z; rw [Finset.mem_map, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y.2, (SimpleGraph.mem_neighborFinset G' u' y).mp hy⟩
      · rintro ⟨hz, huz⟩
        exact ⟨⟨z, hz⟩, (SimpleGraph.mem_neighborFinset G' u' ⟨z, hz⟩).mpr huz, rfl⟩
    have hc := congrArg Finset.card hmap
    rw [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree] at hc
    have hmem : w₁ ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G _ _).mpr huw1
    have h2 := Finset.card_erase_add_one hmem
    rw [SimpleGraph.card_neighborFinset_eq_degree] at h2
    omega
  have hdeg_v' : G'.degree v' + 1 = G.degree v := by
    have hmap : (G'.neighborFinset v').map ⟨Subtype.val, Subtype.val_injective⟩ =
        (G.neighborFinset v).erase w₁ := by
      ext z; rw [Finset.mem_map, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y.2, (SimpleGraph.mem_neighborFinset G' v' y).mp hy⟩
      · rintro ⟨hz, hvz⟩
        exact ⟨⟨z, hz⟩, (SimpleGraph.mem_neighborFinset G' v' ⟨z, hz⟩).mpr hvz, rfl⟩
    have hc := congrArg Finset.card hmap
    rw [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree] at hc
    have hmem : w₁ ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G _ _).mpr hvw1
    have h2 := Finset.card_erase_add_one hmem
    rw [SimpleGraph.card_neighborFinset_eq_degree] at h2
    omega
  have hdeg_other : ∀ y : V', y.1 ≠ u → y.1 ≠ v → G'.degree y = G.degree y.1 := by
    intro y hyu hyv
    have hmap : (G'.neighborFinset y).map ⟨Subtype.val, Subtype.val_injective⟩ =
        G.neighborFinset y.1 := by
      ext z; rw [Finset.mem_map, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨q, hq, rfl⟩; exact (SimpleGraph.mem_neighborFinset G' y q).mp hq
      · intro hyz
        have hz : z ≠ w₁ := fun h => by
          rw [h] at hyz
          have hmem : y.1 ∈ G.neighborFinset w₁ := (SimpleGraph.mem_neighborFinset G _ _).mpr hyz.symm
          rw [hNw1] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h' | h'
          · exact hyu h'
          · exact hyv h'
        exact ⟨⟨z, hz⟩, (SimpleGraph.mem_neighborFinset G' y ⟨z, hz⟩).mpr hyz, rfl⟩
    have hc := congrArg Finset.card hmap
    rw [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.card_neighborFinset_eq_degree] at hc
    exact hc
  have hmin' : ∀ y : V', 2 ≤ G'.degree y := by
    intro y
    by_cases hyu : y.1 = u
    · have : y = u' := Subtype.ext hyu; rw [this]; omega
    · by_cases hyv : y.1 = v
      · have : y = v' := Subtype.ext hyv; rw [this]; omega
      · rw [hdeg_other y hyu hyv]; exact hmin y.1
  have hdeg_v'_hi : 3 ≤ G'.degree v' := by omega
  -- Connectivity of `G'` (replace `w₁` with `u'`, using path `u' - w₂' - v'`)
  have hconn' : G'.Connected := by
    have : Nonempty V' := ⟨u'⟩
    have huv_reach : G'.Reachable u' v' :=
      (Adj.reachable (show G'.Adj u' w₂' from huw2)).trans
        (Adj.reachable (show G'.Adj w₂' v' from hvw2.symm))
    refine SimpleGraph.Connected.mk fun p q => ?_
    obtain ⟨walk⟩ := hconn p.1 q.1
    let proj : Fin n → V' := fun z => if hz : z = w₁ then u' else ⟨z, hz⟩
    have hstep : ∀ {p₁ p₂ : Fin n}, G.Adj p₁ p₂ → G'.Reachable (proj p₁) (proj p₂) := by
      intro p₁ p₂ h12
      by_cases h1 : p₁ = w₁
      · subst p₁
        have h2 : p₂ ≠ w₁ := fun h => G.loopless.irrefl _ (h ▸ h12)
        simp only [proj, dif_pos rfl, dif_neg h2]
        have hmem : p₂ ∈ G.neighborFinset w₁ := (SimpleGraph.mem_neighborFinset G _ _).mpr h12
        rw [hNw1] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h' | h'
        · have : (⟨p₂, h2⟩ : V') = u' := Subtype.ext h'; rw [this]
        · have : (⟨p₂, h2⟩ : V') = v' := Subtype.ext h'; rw [this]; exact huv_reach
      · by_cases h2 : p₂ = w₁
        · subst p₂
          simp only [proj, dif_neg h1, dif_pos rfl]
          have hmem : p₁ ∈ G.neighborFinset w₁ := (SimpleGraph.mem_neighborFinset G _ _).mpr h12.symm
          rw [hNw1] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h' | h'
          · have : (⟨p₁, h1⟩ : V') = u' := Subtype.ext h'; rw [this]
          · have : (⟨p₁, h1⟩ : V') = v' := Subtype.ext h'; rw [this]; exact huv_reach.symm
        · simp only [proj, dif_neg h1, dif_neg h2]; exact Adj.reachable h12
    have hwalk : ∀ {p₁ p₂ : Fin n} (w : G.Walk p₁ p₂), G'.Reachable (proj p₁) (proj p₂) := by
      intro p₁ p₂ w
      induction w with
      | nil => exact Reachable.refl _
      | cons hadj _ ih => exact (hstep hadj).trans ih
    simpa [proj, dif_neg p.2, dif_neg q.2] using hwalk walk
  -- TDS lifting: `totalDominationNumber G ≤ totalDominationNumber G'`
  have htds' : totalDominationNumber G ≤ totalDominationNumber G' := by
    have hiso' : HasNoIsolated G' := hasNoIsolated_of_two_le_degree hmin'
    obtain ⟨D', hD'card, hD'tds⟩ := exists_totalDominationNumber_card_eq hiso'
    let D : Finset (Fin n) := D'.map ⟨Subtype.val, Subtype.val_injective⟩
    have hDtds : IsTotalDominatingSet G D := by
      intro z
      by_cases hzw1 : z = w₁
      · subst z
        obtain ⟨d, hdD', hd_adj⟩ := hD'tds w₂'
        have hd_mem : d.1 ∈ G.neighborFinset w₂ := (SimpleGraph.mem_neighborFinset G _ _).mpr hd_adj.symm
        rw [hNw2] at hd_mem; simp only [Finset.mem_insert, Finset.mem_singleton] at hd_mem
        rcases hd_mem with hdu' | hdv'
        · exact ⟨d.1, Finset.mem_map.mpr ⟨d, hdD', rfl⟩, hdu' ▸ huw1⟩
        · exact ⟨d.1, Finset.mem_map.mpr ⟨d, hdD', rfl⟩, hdv' ▸ hvw1⟩
      · obtain ⟨d, hdD', hd_adj⟩ := hD'tds ⟨z, hzw1⟩
        exact ⟨d.1, Finset.mem_map.mpr ⟨d, hdD', rfl⟩, hd_adj⟩
    calc totalDominationNumber G ≤ D.card := totalDominationNumber_le hDtds
      _ = D'.card := Finset.card_map _
      _ = totalDominationNumber G' := hD'card
  -- Low component transfer: split on `3 ≤ G'.degree u'` vs `G'.degree u' = 2`
  have hlow_res : IsReducedLow G' ∧ hyChargedCount G' = hyChargedCount G := by
    by_cases hdu'3 : 3 ≤ G'.degree u'
    · -- Subcase 2a: `u'` stays high, every low component of `G'` transfers directly from `S = univ.erase w₁`
      let S : Finset (Fin n) := Finset.univ.erase w₁
      let f : {z : Fin n // z ∈ S} ↪ V' :=
        ⟨fun z => ⟨z.1, (Finset.mem_erase.mp z.2).1⟩,
          fun _ _ h => Subtype.ext (congrArg (Subtype.val : V' → Fin n) h)⟩
      have hdeg2_iff : ∀ z : {z : Fin n // z ∈ S}, G.degree z.1 = 2 ↔ G'.degree (f z) = 2 := by
        intro z
        by_cases hzu : z.1 = u
        · have hfz : f z = u' := Subtype.ext hzu
          rw [hfz, hzu]; constructor <;> intro h <;> omega
        · by_cases hzv : z.1 = v
          · have hfz : f z = v' := Subtype.ext hzv
            rw [hfz, hzv]; constructor <;> intro h <;> omega
          · rw [hdeg_other (f z) hzu hzv]; rfl
      have hdeg3_iff : ∀ z : {z : Fin n // z ∈ S}, 3 ≤ G.degree z.1 ↔ 3 ≤ G'.degree (f z) := by
        intro z
        by_cases hzu : z.1 = u
        · have hfz : f z = u' := Subtype.ext hzu
          rw [hfz, hzu]; constructor <;> intro _ <;> omega
        · by_cases hzv : z.1 = v
          · have hfz : f z = v' := Subtype.ext hzv
            rw [hfz, hzv]; constructor <;> intro _ <;> omega
          · rw [hdeg_other (f z) hzu hzv]; rfl
      have htr := lowComp_transfer_count (G := G) (G' := G') S f
        hdeg2_iff hdeg3_iff (fun _ _ => Iff.rfl)
        (fun z hzdeg w hzw => by
          refine Finset.mem_erase.mpr ⟨fun hw1 => ?_, Finset.mem_univ w⟩
          rw [hw1] at hzw
          have hmem : z.1 ∈ G.neighborFinset w₁ := (SimpleGraph.mem_neighborFinset G _ _).mpr hzw.symm
          rw [hNw1] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h <;> rw [h] at hzdeg <;> omega)
        (fun _ _ w _ => ⟨⟨w.1, Finset.mem_erase.mpr ⟨w.2, Finset.mem_univ _⟩⟩, Subtype.ext rfl⟩)
      have hred' : IsReducedLow G' := fun Q' => by
        obtain ⟨y, hyQ'⟩ := lowCompVerts_nonempty G' Q'
        obtain ⟨Q, _, _, _, hred_iff, _⟩ := htr.1 Q'
          ⟨⟨y.1, Finset.mem_erase.mpr ⟨y.2, Finset.mem_univ _⟩⟩, hyQ'⟩
        exact hred_iff.mpr (hred Q)
      have hhy_eq : hyChargedCount G' = hyChargedCount G := by
        rw [hyChargedCount_eq_card_filter, hyChargedCount_eq_card_filter]
        have heq' : (componentFinset (lowSubgraph G')).filter (IsChargedLowComp G') =
            (componentFinset (lowSubgraph G')).filter fun Q' =>
              (∃ x : {z : Fin n // z ∈ S}, f x ∈ lowCompVerts G' Q') ∧ IsChargedLowComp G' Q' := by
          ext Q'; simp only [Finset.mem_filter, mem_componentFinset, true_and]
          refine ⟨fun hch => ⟨?_, hch⟩, And.right⟩
          obtain ⟨y, hyQ'⟩ := lowCompVerts_nonempty G' Q'
          exact ⟨⟨y.1, Finset.mem_erase.mpr ⟨y.2, Finset.mem_univ _⟩⟩, hyQ'⟩
        have heqG : (componentFinset (lowSubgraph G)).filter (fun Q =>
              (∃ z ∈ lowCompVerts G Q, z ∈ S) ∧ IsChargedLowComp G Q) =
            (componentFinset (lowSubgraph G)).filter (IsChargedLowComp G) := by
          ext Q; simp only [Finset.mem_filter, mem_componentFinset, true_and]
          refine ⟨And.right, fun hch => ⟨?_, hch⟩⟩
          by_contra hno
          push Not at hno
          have hsub : lowCompVerts G Q ⊆ {w₁} := fun z hz => by
            have hzS := hno z hz
            rw [Finset.mem_singleton]; by_contra hne
            exact hzS (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ z⟩)
          have hcard1 : (lowCompVerts G Q).card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
          have hpos := Finset.card_pos.mpr (lowCompVerts_nonempty G Q)
          unfold IsChargedLowComp at hch; omega
        have htr_card :
            ((componentFinset (lowSubgraph G')).filter fun Q' =>
              (∃ x : {z : Fin n // z ∈ S}, f x ∈ lowCompVerts G' Q') ∧ IsChargedLowComp G' Q').card =
            ((componentFinset (lowSubgraph G)).filter fun Q =>
              (∃ z ∈ lowCompVerts G Q, z ∈ S) ∧ IsChargedLowComp G Q).card := by
          have h := htr.2.1
          refine (congrArg Finset.card (Finset.filter_congr_decidable _ _ _)).trans ?_
          exact h.trans (congrArg Finset.card (Finset.filter_congr_decidable _ _ _))
        rw [heq', htr_card, heqG]
      exact ⟨hred', hhy_eq⟩
    · -- Subcase 2b: `G'.degree u' = 2`, so `N_G(u) = {x₀, w₁, w₂}` and `C_new = {w₂', u', x₀', x₁', x₂'}` is a charged `P₅`!
      have hdu'2 : G'.degree u' = 2 := by have := hmin' u'; omega
      have hdu3 : G.degree u = 3 := by omega
      have hx0_w1 : x₀ ≠ w₁ := hx0_ne
      have hx0_w2 : x₀ ≠ w₂ := fun h => hW_not_R5 w₂ hw₂W (by rw [← h]; simp)
      have hNu : G.neighborFinset u = {x₀, w₁, w₂} := by
        have hsub : ({x₀, w₁, w₂} : Finset (Fin n)) ⊆ G.neighborFinset u := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact (SimpleGraph.mem_neighborFinset G _ _).mpr hx0_u.symm
          · exact (SimpleGraph.mem_neighborFinset G _ _).mpr huw1
          · exact (SimpleGraph.mem_neighborFinset G _ _).mpr huw2
        have hcard3 : ({x₀, w₁, w₂} : Finset (Fin n)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hx0_w1, hx0_w2]), Finset.card_pair hw12]
        exact (Finset.eq_of_subset_of_card_le hsub (by
          rw [SimpleGraph.card_neighborFinset_eq_degree, hcard3]; omega)).symm
      have hNu' : G'.neighborFinset u' = {x₀', w₂'} := by
        ext y; rw [SimpleGraph.mem_neighborFinset]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro huy
          have hmem : y.1 ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G _ _).mpr huy
          rw [hNu] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h | h
          · exact Or.inl (Subtype.ext h)
          · exact (y.2 h).elim
          · exact Or.inr (Subtype.ext h)
        · rintro (rfl | rfl)
          · exact hx0_u.symm
          · exact huw2
      have hNw2' : G'.neighborFinset w₂' = {u', v'} := by
        ext y; rw [SimpleGraph.mem_neighborFinset]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hw2y
          have hmem : y.1 ∈ G.neighborFinset w₂ := (SimpleGraph.mem_neighborFinset G _ _).mpr hw2y
          rw [hNw2] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h
          · exact Or.inl (Subtype.ext h)
          · exact Or.inr (Subtype.ext h)
        · rintro (rfl | rfl)
          · exact huw2.symm
          · exact hvw2.symm
      have hNx0' : G'.neighborFinset x₀' = {u', x₁'} := by
        ext y; rw [SimpleGraph.mem_neighborFinset]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hxy
          have hmem : y.1 ∈ G.neighborFinset x₀ := (SimpleGraph.mem_neighborFinset G _ _).mpr hxy
          rw [hNx0] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h
          · exact Or.inl (Subtype.ext h)
          · exact Or.inr (Subtype.ext h)
        · rintro (rfl | rfl)
          · exact hx0_u
          · exact hx0_x1
      have hNx1' : G'.neighborFinset x₁' = {x₀', x₂'} := by
        ext y; rw [SimpleGraph.mem_neighborFinset]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hxy
          have hmem : y.1 ∈ G.neighborFinset x₁ := (SimpleGraph.mem_neighborFinset G _ _).mpr hxy
          rw [hNx1] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h
          · exact Or.inl (Subtype.ext h)
          · exact Or.inr (Subtype.ext h)
        · rintro (rfl | rfl)
          · exact hx0_x1.symm
          · exact hx1_x2
      have hNx2' : G'.neighborFinset x₂' = {x₁', v'} := by
        ext y; rw [SimpleGraph.mem_neighborFinset]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hxy
          have hmem : y.1 ∈ G.neighborFinset x₂ := (SimpleGraph.mem_neighborFinset G _ _).mpr hxy
          rw [hNx2] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h
          · exact Or.inl (Subtype.ext h)
          · exact Or.inr (Subtype.ext h)
        · rintro (rfl | rfl)
          · exact hx1_x2.symm
          · exact hx2_v
      have hw2_ne_u : w₂ ≠ u := fun h => hW_not_R5 w₂ hw₂W (by rw [h]; simp)
      have hw2_ne_v : w₂ ≠ v := fun h => hW_not_R5 w₂ hw₂W (by rw [h]; simp)
      have hx0_ne_u : x₀ ≠ u := fun h => hu_not_P (by rw [← h, hP_eq]; simp)
      have hx0_ne_v : x₀ ≠ v := fun h => hv_not_P (by rw [← h, hP_eq]; simp)
      have hx1_ne_u : x₁ ≠ u := fun h => hu_not_P (by rw [← h, hP_eq]; simp)
      have hx1_ne_v : x₁ ≠ v := fun h => hv_not_P (by rw [← h, hP_eq]; simp)
      have hx2_ne_u : x₂ ≠ u := fun h => hu_not_P (by rw [← h, hP_eq]; simp)
      have hx2_ne_v : x₂ ≠ v := fun h => hv_not_P (by rw [← h, hP_eq]; simp)
      have hdeg_w2' : G'.degree w₂' = 2 := by rw [hdeg_other w₂' hw2_ne_u hw2_ne_v]; exact hdw2
      have hdeg_x0' : G'.degree x₀' = 2 := by
        rw [hdeg_other x₀' hx0_ne_u hx0_ne_v]
        exact lowCompVerts_degree_eq_two (show x₀ ∈ lowCompVerts G C by rw [hP_eq]; simp)
      have hdeg_x1' : G'.degree x₁' = 2 := by
        rw [hdeg_other x₁' hx1_ne_u hx1_ne_v]
        exact lowCompVerts_degree_eq_two (show x₁ ∈ lowCompVerts G C by rw [hP_eq]; simp)
      have hdeg_x2' : G'.degree x₂' = 2 := by
        rw [hdeg_other x₂' hx2_ne_u hx2_ne_v]
        exact lowCompVerts_degree_eq_two (show x₂ ∈ lowCompVerts G C by rw [hP_eq]; simp)
      let C_new : (lowSubgraph G').ConnectedComponent :=
        (lowSubgraph G').connectedComponentMk ⟨u', hdu'2⟩
      have hCnew_verts : lowCompVerts G' C_new = {w₂', u', x₀', x₁', x₂'} := by
        ext y; rw [mem_lowCompVerts]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hydeg, hyc⟩
          have hr : (lowSubgraph G').Reachable ⟨u', hdu'2⟩ ⟨y, hydeg⟩ :=
            SimpleGraph.ConnectedComponent.exact hyc.symm
          obtain ⟨walk⟩ := hr
          suffices ∀ {p₁ p₂ : {q : V' | G'.degree q = 2}} (w : (lowSubgraph G').Walk p₁ p₂),
              (p₁.1 = w₂' ∨ p₁.1 = u' ∨ p₁.1 = x₀' ∨ p₁.1 = x₁' ∨ p₁.1 = x₂') →
              (p₂.1 = w₂' ∨ p₂.1 = u' ∨ p₂.1 = x₀' ∨ p₂.1 = x₁' ∨ p₂.1 = x₂') by
            exact this walk (Or.inr (Or.inl rfl))
          intro p₁ p₂ w
          induction w with
          | nil => exact id
          | @cons a₁ a₂ _ h12 _ ih =>
            intro ha1; apply ih
            have hbadj : G'.Adj a₁.1 a₂.1 := h12
            have ha2deg : G'.degree a₂.1 = 2 := a₂.2
            rcases ha1 with h | h | h | h | h
            · rw [h] at hbadj
              have hm : a₂.1 ∈ G'.neighborFinset w₂' := (SimpleGraph.mem_neighborFinset G' _ _).mpr hbadj
              rw [hNw2'] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with h' | h'
              · exact Or.inr (Or.inl h')
              · exfalso; rw [h'] at ha2deg; omega
            · rw [h] at hbadj
              have hm : a₂.1 ∈ G'.neighborFinset u' := (SimpleGraph.mem_neighborFinset G' _ _).mpr hbadj
              rw [hNu'] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with h' | h'
              · exact Or.inr (Or.inr (Or.inl h'))
              · exact Or.inl h'
            · rw [h] at hbadj
              have hm : a₂.1 ∈ G'.neighborFinset x₀' := (SimpleGraph.mem_neighborFinset G' _ _).mpr hbadj
              rw [hNx0'] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with h' | h'
              · exact Or.inr (Or.inl h')
              · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
            · rw [h] at hbadj
              have hm : a₂.1 ∈ G'.neighborFinset x₁' := (SimpleGraph.mem_neighborFinset G' _ _).mpr hbadj
              rw [hNx1'] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with h' | h'
              · exact Or.inr (Or.inr (Or.inl h'))
              · exact Or.inr (Or.inr (Or.inr (Or.inr h')))
            · rw [h] at hbadj
              have hm : a₂.1 ∈ G'.neighborFinset x₂' := (SimpleGraph.mem_neighborFinset G' _ _).mpr hbadj
              rw [hNx2'] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with h' | h'
              · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
              · exfalso; rw [h'] at ha2deg; omega
        · rintro (rfl | rfl | rfl | rfl | rfl)
          · exact ⟨hdeg_w2', SimpleGraph.ConnectedComponent.eq.mpr
              (Adj.reachable (show (lowSubgraph G').Adj ⟨w₂', hdeg_w2'⟩ ⟨u', hdu'2⟩ from huw2.symm))⟩
          · exact ⟨hdu'2, rfl⟩
          · exact ⟨hdeg_x0', SimpleGraph.ConnectedComponent.eq.mpr
              (Adj.reachable (show (lowSubgraph G').Adj ⟨x₀', hdeg_x0'⟩ ⟨u', hdu'2⟩ from hx0_u))⟩
          · refine ⟨hdeg_x1', SimpleGraph.ConnectedComponent.eq.mpr ?_⟩
            exact (Adj.reachable (show (lowSubgraph G').Adj ⟨x₁', hdeg_x1'⟩ ⟨x₀', hdeg_x0'⟩ from hx0_x1.symm)).trans
              (Adj.reachable (show (lowSubgraph G').Adj ⟨x₀', hdeg_x0'⟩ ⟨u', hdu'2⟩ from hx0_u))
          · refine ⟨hdeg_x2', SimpleGraph.ConnectedComponent.eq.mpr ?_⟩
            exact (Adj.reachable (show (lowSubgraph G').Adj ⟨x₂', hdeg_x2'⟩ ⟨x₁', hdeg_x1'⟩ from hx1_x2.symm)).trans
              ((Adj.reachable (show (lowSubgraph G').Adj ⟨x₁', hdeg_x1'⟩ ⟨x₀', hdeg_x0'⟩ from hx0_x1.symm)).trans
              (Adj.reachable (show (lowSubgraph G').Adj ⟨x₀', hdeg_x0'⟩ ⟨u', hdu'2⟩ from hx0_u)))
      have hCnew_card : (lowCompVerts G' C_new).card = 5 := by
        have hw2_u : w₂' ≠ u' := fun h => hw2_ne_u (congrArg Subtype.val h)
        have hw2_x0 : w₂' ≠ x₀' := fun h => hx0_w2 (congrArg Subtype.val h).symm
        have hw2_x1 : w₂' ≠ x₁' := fun h => hW_not_R5 w₂ hw₂W (by rw [show w₂ = x₁ from congrArg Subtype.val h]; simp)
        have hw2_x2 : w₂' ≠ x₂' := fun h => hW_not_R5 w₂ hw₂W (by rw [show w₂ = x₂ from congrArg Subtype.val h]; simp)
        have hu_x0 : u' ≠ x₀' := fun h => hx0_ne_u (congrArg Subtype.val h).symm
        have hu_x1 : u' ≠ x₁' := fun h => hx1_ne_u (congrArg Subtype.val h).symm
        have hu_x2 : u' ≠ x₂' := fun h => hx2_ne_u (congrArg Subtype.val h).symm
        have h01' : x₀' ≠ x₁' := fun h => hne01 (congrArg Subtype.val h)
        have h02' : x₀' ≠ x₂' := fun h => hne02 (congrArg Subtype.val h)
        have h12' : x₁' ≠ x₂' := fun h => hne12 (congrArg Subtype.val h)
        rw [hCnew_verts,
          Finset.card_insert_of_notMem (by simp [hw2_u, hw2_x0, hw2_x1, hw2_x2]),
          Finset.card_insert_of_notMem (by simp [hu_x0, hu_x1, hu_x2]),
          Finset.card_insert_of_notMem (by simp [h01', h02']),
          Finset.card_pair h12']
      have hCnew_ext : lowCompExtNeighbors G' C_new = {v'} := by
        ext y; rw [mem_lowCompExtNeighbors, Finset.mem_singleton]
        constructor
        · rintro ⟨hy_hi, z, hzC, hzy⟩
          rw [hCnew_verts] at hzC
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzC
          rcases hzC with rfl | rfl | rfl | rfl | rfl
          · have hm : y ∈ G'.neighborFinset w₂' := (SimpleGraph.mem_neighborFinset G' _ _).mpr hzy
            rw [hNw2'] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl
            · exfalso; omega
            · rfl
          · have hm : y ∈ G'.neighborFinset u' := (SimpleGraph.mem_neighborFinset G' _ _).mpr hzy
            rw [hNu'] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl <;> (exfalso; omega)
          · have hm : y ∈ G'.neighborFinset x₀' := (SimpleGraph.mem_neighborFinset G' _ _).mpr hzy
            rw [hNx0'] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl <;> (exfalso; omega)
          · have hm : y ∈ G'.neighborFinset x₁' := (SimpleGraph.mem_neighborFinset G' _ _).mpr hzy
            rw [hNx1'] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl <;> (exfalso; omega)
          · have hm : y ∈ G'.neighborFinset x₂' := (SimpleGraph.mem_neighborFinset G' _ _).mpr hzy
            rw [hNx2'] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl
            · exfalso; omega
            · rfl
        · rintro rfl
          exact ⟨hdeg_v'_hi, w₂', by rw [hCnew_verts]; simp, hvw2.symm⟩
      have hCnew_red : IsReducedLowComp G' C_new := by
        unfold IsReducedLowComp
        exact ⟨by omega, fun _ => by rw [hCnew_ext, Finset.card_singleton], fun h => by omega⟩
      have hCnew_ch : IsChargedLowComp G' C_new := by
        unfold IsChargedLowComp; right; right
        exact ⟨by omega, by omega, by rw [hCnew_ext, Finset.card_singleton]⟩
      -- Transfer all other components on `S = univ \ {w₁, w₂, u, x₀, x₁, x₂}`
      let B6 : Finset (Fin n) := {w₁, w₂, u, x₀, x₁, x₂}
      let S : Finset (Fin n) := Finset.univ \ B6
      have hS_notB : ∀ z ∈ S, z ∉ B6 := fun z hz => (Finset.mem_sdiff.mp hz).2
      let f : {z : Fin n // z ∈ S} ↪ V' :=
        ⟨fun z => ⟨z.1, fun h => hS_notB z.1 z.2 (by rw [h]; simp [B6])⟩,
          fun _ _ h => Subtype.ext (congrArg (Subtype.val : V' → Fin n) h)⟩
      have hdeg2_iff : ∀ z : {z : Fin n // z ∈ S}, G.degree z.1 = 2 ↔ G'.degree (f z) = 2 := by
        intro z
        have hzu : z.1 ≠ u := fun h => hS_notB z.1 z.2 (by rw [h]; simp [B6])
        by_cases hzv : z.1 = v
        · have hfz : f z = v' := Subtype.ext hzv
          rw [hfz, hzv]; constructor <;> intro h <;> omega
        · rw [hdeg_other (f z) hzu hzv]; rfl
      have hdeg3_iff : ∀ z : {z : Fin n // z ∈ S}, 3 ≤ G.degree z.1 ↔ 3 ≤ G'.degree (f z) := by
        intro z
        have hzu : z.1 ≠ u := fun h => hS_notB z.1 z.2 (by rw [h]; simp [B6])
        by_cases hzv : z.1 = v
        · have hfz : f z = v' := Subtype.ext hzv
          rw [hfz, hzv]; constructor <;> intro _ <;> omega
        · rw [hdeg_other (f z) hzu hzv]; rfl
      have hno_adj_B6 : ∀ z : {z : Fin n // z ∈ S}, G.degree z.1 = 2 → ∀ w ∈ B6, ¬ G.Adj z.1 w := by
        intro z hzdeg w hwB hzw
        have hzv : z.1 ≠ v := fun h => by rw [h] at hzdeg; omega
        have hzu : z.1 ≠ u := fun h => hS_notB z.1 z.2 (by rw [h]; simp [B6])
        have hzP : z.1 ∉ lowCompVerts G C := fun h => by
          rw [hP_eq] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with h' | h' | h' <;> exact hS_notB z.1 z.2 (by rw [h']; simp [B6])
        simp only [B6, Finset.mem_insert, Finset.mem_singleton] at hwB
        rcases hwB with h | h | h | h | h | h
        · rw [h] at hzw
          have hm : z.1 ∈ G.neighborFinset w₁ := (SimpleGraph.mem_neighborFinset G _ _).mpr hzw.symm
          rw [hNw1] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h' | h'
          · exact hzu h'
          · exact hzv h'
        · rw [h] at hzw
          have hm : z.1 ∈ G.neighborFinset w₂ := (SimpleGraph.mem_neighborFinset G _ _).mpr hzw.symm
          rw [hNw2] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h' | h'
          · exact hzu h'
          · exact hzv h'
        · rw [h] at hzw
          have hm : z.1 ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G _ _).mpr hzw.symm
          rw [hNu] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h' | h' | h' <;> exact hS_notB z.1 z.2 (by rw [h']; simp [B6])
        · rw [h] at hzw
          rcases hout x₀ (by rw [hP_eq]; simp) z.1 hzP hzw.symm with h' | h'
          · exact hzu h'
          · exact hzv h'
        · rw [h] at hzw
          rcases hout x₁ (by rw [hP_eq]; simp) z.1 hzP hzw.symm with h' | h'
          · exact hzu h'
          · exact hzv h'
        · rw [h] at hzw
          rcases hout x₂ (by rw [hP_eq]; simp) z.1 hzP hzw.symm with h' | h'
          · exact hzu h'
          · exact hzv h'
      have htr := lowComp_transfer_count (G := G) (G' := G') S f
        hdeg2_iff hdeg3_iff (fun _ _ => Iff.rfl)
        (fun z hzdeg w hzw => Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hwB => hno_adj_B6 z hzdeg w hwB hzw⟩)
        (fun z hzdeg' w hzw' => by
          have hzdeg : G.degree z.1 = 2 := (hdeg2_iff z).mpr hzdeg'
          have hw_notB : w.1 ∉ B6 := fun hwB => hno_adj_B6 z hzdeg w.1 hwB hzw'
          exact ⟨⟨w.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw_notB⟩⟩, Subtype.ext rfl⟩)
      have hpart_G' : ∀ Q' : (lowSubgraph G').ConnectedComponent,
          Q' ≠ C_new ↔ (∃ x : {z : Fin n // z ∈ S}, f x ∈ lowCompVerts G' Q') := by
        intro Q'
        constructor
        · intro hne
          obtain ⟨y, hyQ'⟩ := lowCompVerts_nonempty G' Q'
          have hy_notB : y.1 ∉ B6 := fun hyB => by
            simp only [B6, Finset.mem_insert, Finset.mem_singleton] at hyB
            rcases hyB with h | h | h | h | h | h
            · exact y.2 h
            · have hy_eq : y = w₂' := Subtype.ext h
              rw [hy_eq] at hyQ'
              exact hne (((mem_lowCompVerts G' Q' _).mp hyQ').2.symm.trans
                ((mem_lowCompVerts G' C_new _).mp (by rw [hCnew_verts]; simp)).2)
            · have hy_eq : y = u' := Subtype.ext h
              rw [hy_eq] at hyQ'
              exact hne (((mem_lowCompVerts G' Q' _).mp hyQ').2.symm.trans
                ((mem_lowCompVerts G' C_new _).mp (by rw [hCnew_verts]; simp)).2)
            · have hy_eq : y = x₀' := Subtype.ext h
              rw [hy_eq] at hyQ'
              exact hne (((mem_lowCompVerts G' Q' _).mp hyQ').2.symm.trans
                ((mem_lowCompVerts G' C_new _).mp (by rw [hCnew_verts]; simp)).2)
            · have hy_eq : y = x₁' := Subtype.ext h
              rw [hy_eq] at hyQ'
              exact hne (((mem_lowCompVerts G' Q' _).mp hyQ').2.symm.trans
                ((mem_lowCompVerts G' C_new _).mp (by rw [hCnew_verts]; simp)).2)
            · have hy_eq : y = x₂' := Subtype.ext h
              rw [hy_eq] at hyQ'
              exact hne (((mem_lowCompVerts G' Q' _).mp hyQ').2.symm.trans
                ((mem_lowCompVerts G' C_new _).mp (by rw [hCnew_verts]; simp)).2)
          exact ⟨⟨y.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy_notB⟩⟩, hyQ'⟩
        · rintro ⟨x, hxQ'⟩ rfl
          rw [hCnew_verts] at hxQ'; simp only [Finset.mem_insert, Finset.mem_singleton] at hxQ'
          rcases hxQ' with h | h | h | h | h
          · exact hS_notB x.1 x.2 (by rw [show x.1 = w₂ from congrArg (Subtype.val : V' → Fin n) h]; simp [B6])
          · exact hS_notB x.1 x.2 (by rw [show x.1 = u from congrArg (Subtype.val : V' → Fin n) h]; simp [B6])
          · exact hS_notB x.1 x.2 (by rw [show x.1 = x₀ from congrArg (Subtype.val : V' → Fin n) h]; simp [B6])
          · exact hS_notB x.1 x.2 (by rw [show x.1 = x₁ from congrArg (Subtype.val : V' → Fin n) h]; simp [B6])
          · exact hS_notB x.1 x.2 (by rw [show x.1 = x₂ from congrArg (Subtype.val : V' → Fin n) h]; simp [B6])
      have hred' : IsReducedLow G' := fun Q' => by
        by_cases hQ : Q' = C_new
        · rw [hQ]; exact hCnew_red
        · obtain ⟨Q, _, _, _, hred_iff, _⟩ := htr.1 Q' ((hpart_G' Q').mp hQ)
          exact hred_iff.mpr (hred Q)
      have hC_ch : IsChargedLowComp G C := Or.inl (by omega)
      have hhy_eq : hyChargedCount G' = hyChargedCount G := by
        rw [hyChargedCount_eq_card_filter, hyChargedCount_eq_card_filter]
        have heq' : (componentFinset (lowSubgraph G')).filter (fun Q' =>
              (∃ x : {z : Fin n // z ∈ S}, f x ∈ lowCompVerts G' Q') ∧ IsChargedLowComp G' Q') =
            ((componentFinset (lowSubgraph G')).filter (IsChargedLowComp G')).erase C_new := by
          ext Q'; simp only [Finset.mem_filter, Finset.mem_erase, mem_componentFinset, true_and, ← hpart_G']
        have heqG : (componentFinset (lowSubgraph G)).filter (fun Q =>
              (∃ z ∈ lowCompVerts G Q, z ∈ S) ∧ IsChargedLowComp G Q) =
            ((componentFinset (lowSubgraph G)).filter (IsChargedLowComp G)).erase C := by
          ext Q; simp only [Finset.mem_filter, Finset.mem_erase, mem_componentFinset, true_and]
          constructor
          · rintro ⟨⟨z, hzQ, hzS⟩, hch⟩
            refine ⟨fun h => ?_, hch⟩
            rw [h, hP_eq] at hzQ
            simp only [Finset.mem_insert, Finset.mem_singleton] at hzQ
            rcases hzQ with h' | h' | h' <;> exact hS_notB z hzS (by rw [h']; simp [B6])
          · rintro ⟨hQne, hch⟩
            refine ⟨?_, hch⟩
            by_contra hno; push Not at hno
            have hQsub : lowCompVerts G Q ⊆ B6 := fun z hz => by
              by_contra hnot; exact hno z hz (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)
            obtain ⟨z, hzQ⟩ := lowCompVerts_nonempty G Q
            have hzB := hQsub hzQ
            simp only [B6, Finset.mem_insert, Finset.mem_singleton] at hzB
            rcases hzB with h | h | h | h | h | h
            · rw [h] at hzQ
              have hsub1 : lowCompVerts G Q ⊆ {w₁} := fun q hq => by
                obtain ⟨hqdeg, hqc⟩ := (mem_lowCompVerts G Q q).mp hq
                have hr : (lowSubgraph G).Reachable ⟨w₁, hdw1⟩ ⟨q, hqdeg⟩ :=
                  SimpleGraph.ConnectedComponent.exact
                    (((mem_lowCompVerts G Q _).mp hzQ).2.trans hqc.symm)
                obtain ⟨walk⟩ := hr
                cases walk with
                | nil => simp
                | @cons _ b _ hab _ =>
                  exfalso
                  have hm : b.1 ∈ G.neighborFinset w₁ := (SimpleGraph.mem_neighborFinset G _ _).mpr hab
                  rw [hNw1] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                  have hbd : G.degree b.1 = 2 := b.2
                  rcases hm with h' | h' <;> rw [h'] at hbd <;> omega
              have hle1 : (lowCompVerts G Q).card ≤ 1 := (Finset.card_le_card hsub1).trans (by simp)
              have hpos := Finset.card_pos.mpr (lowCompVerts_nonempty G Q)
              unfold IsChargedLowComp at hch; omega
            · rw [h] at hzQ
              have hsub1 : lowCompVerts G Q ⊆ {w₂} := fun q hq => by
                obtain ⟨hqdeg, hqc⟩ := (mem_lowCompVerts G Q q).mp hq
                have hr : (lowSubgraph G).Reachable ⟨w₂, hdw2⟩ ⟨q, hqdeg⟩ :=
                  SimpleGraph.ConnectedComponent.exact
                    (((mem_lowCompVerts G Q _).mp hzQ).2.trans hqc.symm)
                obtain ⟨walk⟩ := hr
                cases walk with
                | nil => simp
                | @cons _ b _ hab _ =>
                  exfalso
                  have hm : b.1 ∈ G.neighborFinset w₂ := (SimpleGraph.mem_neighborFinset G _ _).mpr hab
                  rw [hNw2] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                  have hbd : G.degree b.1 = 2 := b.2
                  rcases hm with h' | h' <;> rw [h'] at hbd <;> omega
              have hle1 : (lowCompVerts G Q).card ≤ 1 := (Finset.card_le_card hsub1).trans (by simp)
              have hpos := Finset.card_pos.mpr (lowCompVerts_nonempty G Q)
              unfold IsChargedLowComp at hch; omega
            · rw [h] at hzQ; have := lowCompVerts_degree_eq_two hzQ; omega
            · rw [h] at hzQ
              exact hQne (((mem_lowCompVerts G Q _).mp hzQ).2.symm.trans
                ((mem_lowCompVerts G C _).mp (by rw [hP_eq]; simp)).2)
            · rw [h] at hzQ
              exact hQne (((mem_lowCompVerts G Q _).mp hzQ).2.symm.trans
                ((mem_lowCompVerts G C _).mp (by rw [hP_eq]; simp)).2)
            · rw [h] at hzQ
              exact hQne (((mem_lowCompVerts G Q _).mp hzQ).2.symm.trans
                ((mem_lowCompVerts G C _).mp (by rw [hP_eq]; simp)).2)
        have hCnew_mem : C_new ∈ (componentFinset (lowSubgraph G')).filter (IsChargedLowComp G') :=
          Finset.mem_filter.mpr ⟨mem_componentFinset _ C_new, hCnew_ch⟩
        have hC_mem : C ∈ (componentFinset (lowSubgraph G)).filter (IsChargedLowComp G) :=
          Finset.mem_filter.mpr ⟨mem_componentFinset _ C, hC_ch⟩
        have htr_card :
            ((componentFinset (lowSubgraph G')).filter fun Q' =>
              (∃ x : {z : Fin n // z ∈ S}, f x ∈ lowCompVerts G' Q') ∧ IsChargedLowComp G' Q').card =
            ((componentFinset (lowSubgraph G)).filter fun Q =>
              (∃ z ∈ lowCompVerts G Q, z ∈ S) ∧ IsChargedLowComp G Q).card := by
          have h := htr.2.1
          refine (congrArg Finset.card (Finset.filter_congr_decidable _ _ _)).trans ?_
          exact h.trans (congrArg Finset.card (Finset.filter_congr_decidable _ _ _))
        rw [heq', heqG] at htr_card
        have h1 := Finset.card_erase_add_one hCnew_mem
        have h2 := Finset.card_erase_add_one hC_mem
        omega
      exact ⟨hred', hhy_eq⟩
  -- Transport `G'` to `Fin m`
  let m := Fintype.card V'
  let eW : V' ≃ Fin m := Fintype.equivFin V'
  let H := graphTransport G' eW
  let iso : G' ≃g H := graphTransportIso G' eW
  refine ⟨m, H, inferInstance, hcard', connected_of_iso iso hconn',
    fun y => by
      calc 2 ≤ G'.degree (iso.symm y) := hmin' (iso.symm y)
        _ = _ := by convert iso.symm.degree_eq y,
    ⟨iso v', by
      calc 3 ≤ G'.degree v' := hdeg_v'_hi
        _ = _ := by convert (iso.degree_eq v').symm⟩,
    (isReducedLow_iso iso).mp hlow_res.1,
    by rw [← totalDominationNumber_iso iso]; exact htds',
    by rw [← hyChargedCount_iso iso]; exact hlow_res.2⟩

/-- **Henning–Yeo Observation 7(b) (symmetric wrapper):**
Handles `2 ≤ W.card` and `N_{uv}.Nonempty` regardless of whether the vertex in `N_{uv}` is
adjacent to `u` or to `v`. -/
private lemma obs7b_w_ge_two {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hconn : G.Connected) (hmin : ∀ v : Fin n, 2 ≤ G.degree v)
    (hle3 : ∀ Q : (lowSubgraph G).ConnectedComponent, (lowCompVerts G Q).card ≤ 3)
    (C : (lowSubgraph G).ConnectedComponent)
    {u v x₀ x₁ x₂ : Fin n}
    (huv : u ≠ v) (hdu : 3 ≤ G.degree u) (hdv : 3 ≤ G.degree v)
    (hP_eq : lowCompVerts G C = {x₀, x₁, x₂})
    (hu_not_P : u ∉ lowCompVerts G C) (hv_not_P : v ∉ lowCompVerts G C)
    (hne01 : x₀ ≠ x₁) (hne02 : x₀ ≠ x₂) (hne12 : x₁ ≠ x₂)
    (hNx0 : G.neighborFinset x₀ = {u, x₁})
    (hNx1 : G.neighborFinset x₁ = {x₀, x₂})
    (hNx2 : G.neighborFinset x₂ = {x₁, v})
    (hout : ∀ z ∈ lowCompVerts G C, ∀ w ∉ lowCompVerts G C, G.Adj z w → w = u ∨ w = v)
    (hW_ge2 : 2 ≤ (Finset.univ.filter fun w : Fin n => G.degree w = 2 ∧ G.Adj u w ∧ G.Adj v w).card)
    (hNuv_ne : ((G.neighborFinset u ∪ G.neighborFinset v) \
      ((Finset.univ.filter fun w : Fin n => G.degree w = 2 ∧ G.Adj u w ∧ G.Adj v w) ∪
        {u, v, x₀, x₁, x₂})).Nonempty) :
    ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (_ : DecidableRel H.Adj),
      m + 1 = n ∧ H.Connected ∧ (∀ y : Fin m, 2 ≤ H.degree y) ∧ (∃ y : Fin m, 3 ≤ H.degree y) ∧
      IsReducedLow H ∧
      totalDominationNumber G ≤ totalDominationNumber H ∧
      hyChargedCount H = hyChargedCount G := by
  obtain ⟨a, ha⟩ := hNuv_ne
  obtain ⟨ha_uv, ha_notR⟩ := Finset.mem_sdiff.mp ha
  rcases Finset.mem_union.mp ha_uv with hau | hav
  · -- `G.Adj u a`: apply `obs7b_w_ge_two_aux` with `(v, u, x₂, x₁, x₀)`!
    have hW_sym : (Finset.univ.filter fun w : Fin n => G.degree w = 2 ∧ G.Adj v w ∧ G.Adj u w) =
        (Finset.univ.filter fun w : Fin n => G.degree w = 2 ∧ G.Adj u w ∧ G.Adj v w) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have hR5_sym : ({v, u, x₂, x₁, x₀} : Finset (Fin n)) = {u, v, x₀, x₁, x₂} := by
      ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    exact obs7b_w_ge_two_aux hconn hmin hle3 C huv.symm hdv hdu
      (by rw [hP_eq]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
      hv_not_P hu_not_P hne12.symm hne02.symm hne01.symm
      (by rw [hNx2, Finset.pair_comm])
      (by rw [hNx1, Finset.pair_comm])
      (by rw [hNx0, Finset.pair_comm])
      (fun z hz w hw hzw => (hout z hz w hw hzw).symm)
      (by rw [hW_sym]; exact hW_ge2)
      (by rw [hW_sym, hR5_sym]; exact ha_notR)
      ((SimpleGraph.mem_neighborFinset G _ _).mp hau)
  · exact obs7b_w_ge_two_aux hconn hmin hle3 C huv hdu hdv hP_eq hu_not_P hv_not_P
      hne01 hne02 hne12 hNx0 hNx1 hNx2 hout hW_ge2 ha_notR
      ((SimpleGraph.mem_neighborFinset G _ _).mp hav)


set_option maxHeartbeats 600000 in
/-- **Henning–Yeo Observation 7(c)(i):**
When `W = {w}`, `N_{uv}.Nonempty`, and no vertex in `N_{uv}` is adjacent to both `u` and `v`,
replacing `R = {w, u, v, x₀, x₁, x₂}` by `attachX G₀ N_{uv}'` yields a reduced graph `H` on
`Fin (n - 3)` with `hyChargedCount H + 1 ≤ hyChargedCount G` and
`totalDominationNumber G ≤ totalDominationNumber H + 2`. -/
private lemma obs7c_nstar_empty {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hconn : G.Connected) (hmin : ∀ v : Fin n, 2 ≤ G.degree v)
    (hle3 : ∀ Q : (lowSubgraph G).ConnectedComponent, (lowCompVerts G Q).card ≤ 3)
    (C : (lowSubgraph G).ConnectedComponent)
    {u v x₀ x₁ x₂ w : Fin n}
    (huv : u ≠ v) (_hdu : 3 ≤ G.degree u) (_hdv : 3 ≤ G.degree v)
    (hP_eq : lowCompVerts G C = {x₀, x₁, x₂})
    (hu_not_P : u ∉ lowCompVerts G C) (hv_not_P : v ∉ lowCompVerts G C)
    (hne01 : x₀ ≠ x₁) (hne02 : x₀ ≠ x₂) (hne12 : x₁ ≠ x₂)
    (hNx0 : G.neighborFinset x₀ = {u, x₁})
    (hNx1 : G.neighborFinset x₁ = {x₀, x₂})
    (hNx2 : G.neighborFinset x₂ = {x₁, v})
    (hout : ∀ z ∈ lowCompVerts G C, ∀ y ∉ lowCompVerts G C, G.Adj z y → y = u ∨ y = v)
    (hW_eq : (Finset.univ.filter fun q : Fin n => G.degree q = 2 ∧ G.Adj u q ∧ G.Adj v q) = {w})
    (hNuv_ne : ((G.neighborFinset u ∪ G.neighborFinset v) \ ({w, u, v, x₀, x₁, x₂} : Finset (Fin n))).Nonempty)
    (hNstar_empty : ∀ y ∈ (G.neighborFinset u ∪ G.neighborFinset v) \ ({w, u, v, x₀, x₁, x₂} : Finset (Fin n)),
      ¬ (G.Adj u y ∧ G.Adj v y)) :
    ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (_ : DecidableRel H.Adj),
      m + 3 = n ∧ H.Connected ∧ (∀ y : Fin m, 2 ≤ H.degree y) ∧ (∃ y : Fin m, 3 ≤ H.degree y) ∧
      IsReducedLow H ∧
      totalDominationNumber G ≤ totalDominationNumber H + 2 ∧
      hyChargedCount H + 1 ≤ hyChargedCount G := by
  classical
  let R : Finset (Fin n) := {w, u, v, x₀, x₁, x₂}
  have hP_card : (lowCompVerts G C).card = 3 := by
    rw [hP_eq, Finset.card_insert_of_notMem (by simp [hne01, hne02]), Finset.card_pair hne12]
  have hwW : w ∈ Finset.univ.filter (fun q : Fin n => G.degree q = 2 ∧ G.Adj u q ∧ G.Adj v q) := by
    rw [hW_eq]; simp
  obtain ⟨_, hdw, huw, hvw⟩ := Finset.mem_filter.mp hwW
  have hNw : G.neighborFinset w = {u, v} := by
    have hsub : ({u, v} : Finset (Fin n)) ⊆ G.neighborFinset w := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact (SimpleGraph.mem_neighborFinset G _ _).mpr huw.symm
      · exact (SimpleGraph.mem_neighborFinset G _ _).mpr hvw.symm
    exact (Finset.eq_of_subset_of_card_le hsub (by
      rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pair huv]; omega)).symm
  have hx0_u : G.Adj x₀ u := (SimpleGraph.mem_neighborFinset G _ _).mp (by rw [hNx0]; simp)
  have hx0_x1 : G.Adj x₀ x₁ := (SimpleGraph.mem_neighborFinset G _ _).mp (by rw [hNx0]; simp)
  have hx1_x2 : G.Adj x₁ x₂ := (SimpleGraph.mem_neighborFinset G _ _).mp (by rw [hNx1]; simp)
  have hx2_v : G.Adj x₂ v := (SimpleGraph.mem_neighborFinset G _ _).mp (by rw [hNx2]; simp)
  have hw_not5 : w ∉ ({u, v, x₀, x₁, x₂} : Finset (Fin n)) := by
    intro h5; simp only [Finset.mem_insert, Finset.mem_singleton] at h5
    rcases h5 with h | h | h | h | h
    · rw [h] at huw; exact G.loopless.irrefl _ huw
    · rw [h] at hvw; exact G.loopless.irrefl _ hvw
    · rw [h] at hvw
      have hm : v ∈ G.neighborFinset x₀ := (SimpleGraph.mem_neighborFinset G _ _).mpr hvw.symm
      rw [hNx0] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h' | h'
      · exact huv h'.symm
      · exact hv_not_P (by rw [h', hP_eq]; simp)
    · rw [h] at huw
      have hm : u ∈ G.neighborFinset x₁ := (SimpleGraph.mem_neighborFinset G _ _).mpr huw.symm
      rw [hNx1] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h' | h' <;> exact hu_not_P (by rw [h', hP_eq]; simp)
    · rw [h] at huw
      have hm : u ∈ G.neighborFinset x₂ := (SimpleGraph.mem_neighborFinset G _ _).mpr huw.symm
      rw [hNx2] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h' | h'
      · exact hu_not_P (by rw [h', hP_eq]; simp)
      · exact huv h'
  have hR_card : R.card = 6 := by
    have hu0 : u ≠ x₀ := fun h => hu_not_P (by rw [h, hP_eq]; simp)
    have hu1 : u ≠ x₁ := fun h => hu_not_P (by rw [h, hP_eq]; simp)
    have hu2 : u ≠ x₂ := fun h => hu_not_P (by rw [h, hP_eq]; simp)
    have hv0 : v ≠ x₀ := fun h => hv_not_P (by rw [h, hP_eq]; simp)
    have hv1 : v ≠ x₁ := fun h => hv_not_P (by rw [h, hP_eq]; simp)
    have hv2 : v ≠ x₂ := fun h => hv_not_P (by rw [h, hP_eq]; simp)
    simp only [R]
    rw [Finset.card_insert_of_notMem hw_not5,
      Finset.card_insert_of_notMem (by simp [huv, hu0, hu1, hu2]),
      Finset.card_insert_of_notMem (by simp [hv0, hv1, hv2]),
      Finset.card_insert_of_notMem (by simp [hne01, hne02]),
      Finset.card_pair hne12]
  have hR_edge_out : ∀ z ∈ R, ∀ y ∉ R, G.Adj z y → z = u ∨ z = v := by
    intro z hzR y hyR hzy
    have hyP : y ∉ lowCompVerts G C := fun h => by
      rw [hP_eq] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
      exact hyR (by rcases h with h | h | h <;> simp [R, h])
    simp only [R, Finset.mem_insert, Finset.mem_singleton] at hzR
    rcases hzR with h | h | h | h | h | h
    · rw [h] at hzy
      have hm : y ∈ G.neighborFinset w := (SimpleGraph.mem_neighborFinset G _ _).mpr hzy
      rw [hNw] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h' | h' <;> exact (hyR (by rw [h']; simp [R])).elim
    · exact Or.inl h
    · exact Or.inr h
    · rw [h] at hzy
      rcases hout x₀ (by rw [hP_eq]; simp) y hyP hzy with h' | h' <;>
        exact (hyR (by rw [h']; simp [R])).elim
    · rw [h] at hzy
      rcases hout x₁ (by rw [hP_eq]; simp) y hyP hzy with h' | h' <;>
        exact (hyR (by rw [h']; simp [R])).elim
    · rw [h] at hzy
      rcases hout x₂ (by rw [hP_eq]; simp) y hyP hzy with h' | h' <;>
        exact (hyR (by rw [h']; simp [R])).elim
  let V₀ := {x : Fin n // x ∉ R}
  let G₀ : SimpleGraph V₀ := G.induce {x : Fin n | x ∉ R}
  let Nuv' : Finset V₀ := Finset.univ.filter fun y => G.Adj u y.1 ∨ G.Adj v y.1
  let G' : SimpleGraph (V₀ ⊕ Fin 3) := attachX G₀ Nuv'
  have hNuv'_ne : Nuv'.Nonempty := by
    obtain ⟨a, ha⟩ := hNuv_ne
    obtain ⟨ha_uv, ha_notR⟩ := Finset.mem_sdiff.mp ha
    refine ⟨⟨a, ha_notR⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rcases Finset.mem_union.mp ha_uv with h | h
    · exact Or.inl ((SimpleGraph.mem_neighborFinset G _ _).mp h)
    · exact Or.inr ((SimpleGraph.mem_neighborFinset G _ _).mp h)
  have hcard' : Fintype.card (V₀ ⊕ Fin 3) + 3 = n := by
    have h1 := Fintype.card_subtype_compl (p := fun x : Fin n => x ∈ R)
    have h2 : Fintype.card {x : Fin n // x ∈ R} = 6 := by rw [Fintype.card_coe]; exact hR_card
    have h3 : R.card ≤ Fintype.card (Fin n) := Finset.card_le_univ R
    simp only [Fintype.card_sum, Fintype.card_fin] at h1 h3 ⊢
    change Fintype.card {x : Fin n // x ∉ R} + 3 + 3 = n
    omega
  -- Exact degree preservation on `V₀`
  have hdeg_inl : ∀ y : V₀, G'.degree (Sum.inl y) = G.degree y.1 := by
    intro y
    rw [attachX_degree_inl]
    by_cases hyu : G.Adj u y.1
    · have hyv_not : ¬ G.Adj v y.1 := fun hyv =>
        hNstar_empty y.1 (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _
          ((SimpleGraph.mem_neighborFinset G _ _).mpr hyu), y.2⟩) ⟨hyu, hyv⟩
      have hy_in : y ∈ Nuv' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hyu⟩
      rw [if_pos hy_in]
      have hmap : (G₀.neighborFinset y).map ⟨Subtype.val, Subtype.val_injective⟩ =
          (G.neighborFinset y.1).erase u := by
        ext z; rw [Finset.mem_map, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨q, hq, rfl⟩
          exact ⟨fun h => q.2 (by dsimp at h; rw [h]; simp [R]), (SimpleGraph.mem_neighborFinset G₀ y q).mp hq⟩
        · rintro ⟨hzu, hyz⟩
          have hzR : z ∉ R := fun h => by
            rcases hR_edge_out z h y.1 y.2 hyz.symm with h' | h'
            · exact hzu h'
            · exact hyv_not (h' ▸ hyz.symm)
          exact ⟨⟨z, hzR⟩, (SimpleGraph.mem_neighborFinset G₀ y ⟨z, hzR⟩).mpr hyz, rfl⟩
      have hc := congrArg Finset.card hmap
      rw [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree] at hc
      have hu_mem : u ∈ G.neighborFinset y.1 := (SimpleGraph.mem_neighborFinset G _ _).mpr hyu.symm
      have h2 := Finset.card_erase_add_one hu_mem
      rw [SimpleGraph.card_neighborFinset_eq_degree] at h2
      omega
    · by_cases hyv : G.Adj v y.1
      · have hy_in : y ∈ Nuv' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hyv⟩
        rw [if_pos hy_in]
        have hmap : (G₀.neighborFinset y).map ⟨Subtype.val, Subtype.val_injective⟩ =
            (G.neighborFinset y.1).erase v := by
          ext z; rw [Finset.mem_map, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
          constructor
          · rintro ⟨q, hq, rfl⟩
            exact ⟨fun h => q.2 (by dsimp at h; rw [h]; simp [R]), (SimpleGraph.mem_neighborFinset G₀ y q).mp hq⟩
          · rintro ⟨hzv, hyz⟩
            have hzR : z ∉ R := fun h => by
              rcases hR_edge_out z h y.1 y.2 hyz.symm with h' | h'
              · exact hyu (h' ▸ hyz.symm)
              · exact hzv h'
            exact ⟨⟨z, hzR⟩, (SimpleGraph.mem_neighborFinset G₀ y ⟨z, hzR⟩).mpr hyz, rfl⟩
        have hc := congrArg Finset.card hmap
        rw [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree] at hc
        have hv_mem : v ∈ G.neighborFinset y.1 := (SimpleGraph.mem_neighborFinset G _ _).mpr hyv.symm
        have h2 := Finset.card_erase_add_one hv_mem
        rw [SimpleGraph.card_neighborFinset_eq_degree] at h2
        omega
      · have hy_not : y ∉ Nuv' := by simp [Nuv', hyu, hyv]
        rw [if_neg hy_not, add_zero]
        have hmap : (G₀.neighborFinset y).map ⟨Subtype.val, Subtype.val_injective⟩ =
            G.neighborFinset y.1 := by
          ext z; rw [Finset.mem_map, SimpleGraph.mem_neighborFinset]
          constructor
          · rintro ⟨q, hq, rfl⟩; exact (SimpleGraph.mem_neighborFinset G₀ y q).mp hq
          · intro hyz
            have hzR : z ∉ R := fun h => by
              rcases hR_edge_out z h y.1 y.2 hyz.symm with h' | h'
              · exact hyu (h' ▸ hyz.symm)
              · exact hyv (h' ▸ hyz.symm)
            exact ⟨⟨z, hzR⟩, (SimpleGraph.mem_neighborFinset G₀ y ⟨z, hzR⟩).mpr hyz, rfl⟩
        have hc := congrArg Finset.card hmap
        rw [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree,
          SimpleGraph.card_neighborFinset_eq_degree] at hc
        exact hc
  have hdeg_x0 : 3 ≤ G'.degree (Sum.inr 0) := by
    rw [attachX_degree_inr_zero]; have := Finset.card_pos.mpr hNuv'_ne; omega
  have hdeg_x1 : G'.degree (Sum.inr 1) = 2 := attachX_degree_inr_one G₀ Nuv'
  have hdeg_x2 : G'.degree (Sum.inr 2) = 2 := attachX_degree_inr_two G₀ Nuv'
  have hmin' : ∀ y : V₀ ⊕ Fin 3, 2 ≤ G'.degree y := by
    intro y
    cases y with
    | inl x => rw [hdeg_inl]; exact hmin x.1
    | inr i =>
      fin_cases i
      · exact le_trans (by omega) hdeg_x0
      · exact le_of_eq hdeg_x1.symm
      · exact le_of_eq hdeg_x2.symm
  -- Connectivity of `G'`
  have hconn' : G'.Connected := by
    have : Nonempty (V₀ ⊕ Fin 3) := ⟨Sum.inr 0⟩
    let proj : Fin n → V₀ ⊕ Fin 3 := fun z => if hz : z ∈ R then Sum.inr 0 else Sum.inl ⟨z, hz⟩
    have hstep : ∀ {p₁ p₂ : Fin n}, G.Adj p₁ p₂ → G'.Reachable (proj p₁) (proj p₂) := by
      intro p₁ p₂ h12
      by_cases h1 : p₁ ∈ R
      · by_cases h2 : p₂ ∈ R
        · simp only [proj, dif_pos h1, dif_pos h2]; exact Reachable.refl _
        · simp only [proj, dif_pos h1, dif_neg h2]
          have hmem : (⟨p₂, h2⟩ : V₀) ∈ Nuv' := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rcases hR_edge_out p₁ h1 p₂ h2 h12 with rfl | rfl
            · exact Or.inl h12
            · exact Or.inr h12
          exact Adj.reachable (show G'.Adj (Sum.inr 0) (Sum.inl ⟨p₂, h2⟩) by simp [G', attachX, hmem])
      · by_cases h2 : p₂ ∈ R
        · simp only [proj, dif_neg h1, dif_pos h2]
          have hmem : (⟨p₁, h1⟩ : V₀) ∈ Nuv' := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rcases hR_edge_out p₂ h2 p₁ h1 h12.symm with rfl | rfl
            · exact Or.inl h12.symm
            · exact Or.inr h12.symm
          exact Adj.reachable (show G'.Adj (Sum.inl ⟨p₁, h1⟩) (Sum.inr 0) by simp [G', attachX, hmem])
        · simp only [proj, dif_neg h1, dif_neg h2]
          exact Adj.reachable (show G'.Adj (Sum.inl ⟨p₁, h1⟩) (Sum.inl ⟨p₂, h2⟩) from h12)
    have hwalk : ∀ {p₁ p₂ : Fin n} (walk : G.Walk p₁ p₂), G'.Reachable (proj p₁) (proj p₂) := by
      intro p₁ p₂ walk
      induction walk with
      | nil => exact Reachable.refl _
      | cons hadj _ ih => exact (hstep hadj).trans ih
    have hto0 : ∀ y : V₀ ⊕ Fin 3, G'.Reachable y (Sum.inr 0) := by
      intro y
      cases y with
      | inl x =>
        obtain ⟨walk⟩ := hconn x.1 u
        have hr := hwalk walk
        simpa [proj, dif_neg x.2, dif_pos (show u ∈ R by simp [R])] using hr
      | inr i =>
        fin_cases i
        · exact Reachable.refl _
        · exact Adj.reachable (show G'.Adj (Sum.inr 1) (Sum.inr 0) by simp [G', attachX])
        · exact Adj.reachable (show G'.Adj (Sum.inr 2) (Sum.inr 0) by simp [G', attachX])
    exact SimpleGraph.Connected.mk fun a b => (hto0 a).trans (hto0 b).symm
  -- Low component transfer via `lowComp_card_le_three_count_of_embed`
  let B' : Finset (V₀ ⊕ Fin 3) := {Sum.inr 1, Sum.inr 2}
  let g : V₀ ⊕ Fin 3 → Fin n := fun y => match y with | Sum.inl x => x.1 | Sum.inr _ => u
  have hlow_notB : ∀ y : V₀ ⊕ Fin 3, G'.degree y = 2 → y ∉ B' → ∃ x : V₀, y = Sum.inl x := by
    intro y hydeg hnotB
    cases y with
    | inl x => exact ⟨x, rfl⟩
    | inr i =>
      exfalso; fin_cases i
      · simp only [Fin.zero_eta] at hydeg; omega
      · exact hnotB (by simp [B'])
      · exact hnotB (by simp [B'])
  have hB'_small : ∀ Q' : (lowSubgraph G').ConnectedComponent,
      (∃ y ∈ lowCompVerts G' Q', y ∈ B') → (lowCompVerts G' Q').card ≤ 2 := by
    rintro Q' ⟨y₀, hy₀Q', hy₀B'⟩
    have hsub : lowCompVerts G' Q' ⊆ {Sum.inr 1, Sum.inr 2} := by
      intro z hz
      obtain ⟨hzdeg, hzc⟩ := (mem_lowCompVerts G' Q' z).mp hz
      have hy₀deg : G'.degree y₀ = 2 := lowCompVerts_degree_eq_two hy₀Q'
      have hr : (lowSubgraph G').Reachable ⟨y₀, hy₀deg⟩ ⟨z, hzdeg⟩ :=
        SimpleGraph.ConnectedComponent.exact (((mem_lowCompVerts G' Q' _).mp hy₀Q').2.trans hzc.symm)
      obtain ⟨walk⟩ := hr
      suffices ∀ {p₁ p₂ : {q | G'.degree q = 2}} (wk : (lowSubgraph G').Walk p₁ p₂),
          (p₁.1 = Sum.inr 1 ∨ p₁.1 = Sum.inr 2) →
          p₂.1 ∈ ({Sum.inr 1, Sum.inr 2} : Finset (V₀ ⊕ Fin 3)) by
        simp only [B', Finset.mem_insert, Finset.mem_singleton] at hy₀B'
        exact this walk hy₀B'
      intro p₁ p₂ wk
      induction wk with
      | nil => intro hp; rcases hp with h | h <;> simp [h]
      | @cons a₁ a₂ _ h12 _ ih =>
        intro ha1; apply ih
        have hbadj : G'.Adj a₁.1 a₂.1 := h12
        rcases ha1 with h1 | h2
        · rw [h1] at hbadj
          cases ha2 : a₂.1 with
          | inl _ => rw [ha2] at hbadj; simp [G', attachX] at hbadj
          | inr j =>
            rw [ha2] at hbadj
            have hd : G'.degree (Sum.inr j) = 2 := ha2 ▸ a₂.2
            fin_cases j
            · simp only [Fin.zero_eta] at hd; omega
            · simp [G', attachX] at hbadj
            · exact Or.inr rfl
        · rw [h2] at hbadj
          cases ha2 : a₂.1 with
          | inl _ => rw [ha2] at hbadj; simp [G', attachX] at hbadj
          | inr j =>
            rw [ha2] at hbadj
            have hd : G'.degree (Sum.inr j) = 2 := ha2 ▸ a₂.2
            fin_cases j
            · simp only [Fin.zero_eta] at hd; omega
            · exact Or.inl rfl
            · simp [G', attachX] at hbadj
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have ⟨_, hred', hhy_le⟩ := lowComp_card_le_three_count_of_embed hle3 C hP_card B' hB'_small g
    (fun y₁ y₂ h1 h1B h2 h2B hgeq => by
      obtain ⟨x₁, rfl⟩ := hlow_notB y₁ h1 h1B
      obtain ⟨x₂, rfl⟩ := hlow_notB y₂ h2 h2B
      dsimp [g] at hgeq
      exact congrArg Sum.inl (Subtype.ext hgeq))
    (fun y hy hyB => by
      obtain ⟨x, rfl⟩ := hlow_notB y hy hyB
      rw [hdeg_inl] at hy; exact hy)
    (fun y hy hyB => by
      obtain ⟨x, rfl⟩ := hlow_notB y hy hyB
      intro hP; rw [hP_eq] at hP; simp only [Finset.mem_insert, Finset.mem_singleton] at hP
      exact x.2 (by rcases hP with h | h | h <;> (dsimp [g] at h; simp [R, h])))
    (fun y z hy hyB hz hyz => by
      obtain ⟨x, rfl⟩ := hlow_notB y hy hyB
      have hznotB : z ∉ B' := fun hzB => by
        simp only [B', Finset.mem_insert, Finset.mem_singleton] at hzB
        rcases hzB with rfl | rfl <;> simp [G', attachX] at hyz
      obtain ⟨x', rfl⟩ := hlow_notB z hz hznotB
      exact ⟨hznotB, hyz⟩)
  -- TDS lifting via `attachX_exists_min_tds`: `totalDominationNumber G ≤ totalDominationNumber G' + 2`
  have htds' : totalDominationNumber G ≤ totalDominationNumber G' + 2 := by
    have hiso' : HasNoIsolated G' := hasNoIsolated_of_two_le_degree hmin'
    obtain ⟨D', hD'card, hD'tds, hD'right, a, ha_Nuv', ha_D'⟩ :=
      attachX_exists_min_tds hNuv'_ne hiso'
    let D₀' : Finset V₀ := Finset.univ.filter fun y => Sum.inl y ∈ D'
    let D₀ : Finset (Fin n) := D₀'.map ⟨Subtype.val, Subtype.val_injective⟩
    have hD'_ge : D₀'.card + 1 ≤ D'.card := by
      have hsub : insert (Sum.inr 0 : V₀ ⊕ Fin 3) (D₀'.map ⟨Sum.inl, Sum.inl_injective⟩) ⊆ D' := by
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hR
        · exact (hD'right 0).mpr rfl
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hR
          exact (Finset.mem_filter.mp hy).2
      have hnot : (Sum.inr 0 : V₀ ⊕ Fin 3) ∉ D₀'.map ⟨Sum.inl, Sum.inl_injective⟩ := by
        intro h; obtain ⟨y, _, hy⟩ := Finset.mem_map.mp h; cases hy
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot, Finset.card_map] at hc
      exact hc
    have ha_D₀ : a.1 ∈ D₀ := Finset.mem_map.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_D'⟩, rfl⟩
    have hdom_out : ∀ y : Fin n, y ∉ R → ∀ D : Finset (Fin n),
        D₀ ⊆ D → u ∈ D → v ∈ D → ∃ d ∈ D, G.Adj d y := by
      intro y hyR D hsub huD hvD
      obtain ⟨d, hdD', hd_adj⟩ := hD'tds (Sum.inl ⟨y, hyR⟩)
      cases d with
      | inl z =>
        exact ⟨z.1, hsub (Finset.mem_map.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdD'⟩, rfl⟩), hd_adj⟩
      | inr i =>
        simp only [attachX] at hd_adj
        rcases (Finset.mem_filter.mp hd_adj.1).2 with huy | hvy
        · exact ⟨u, huD, huy⟩
        · exact ⟨v, hvD, hvy⟩
    have hD'card' : D'.card = totalDominationNumber G' := hD'card
    rcases (Finset.mem_filter.mp ha_Nuv').2 with hau | hav
    · -- `G.Adj u a.1`: `D = D₀ ∪ {u, v, x₂}`
      let D := D₀ ∪ {u, v, x₂}
      have hDtds : IsTotalDominatingSet G D := by
        intro z
        by_cases hzR : z ∈ R
        · simp only [R, Finset.mem_insert, Finset.mem_singleton] at hzR
          rcases hzR with h | h | h | h | h | h <;> subst z
          · exact ⟨u, Finset.mem_union_right _ (by simp), huw⟩
          · exact ⟨a.1, Finset.mem_union_left _ ha_D₀, hau.symm⟩
          · exact ⟨x₂, Finset.mem_union_right _ (by simp), hx2_v⟩
          · exact ⟨u, Finset.mem_union_right _ (by simp), hx0_u.symm⟩
          · exact ⟨x₂, Finset.mem_union_right _ (by simp), hx1_x2.symm⟩
          · exact ⟨v, Finset.mem_union_right _ (by simp), hx2_v.symm⟩
        · exact hdom_out z hzR D Finset.subset_union_left
            (Finset.mem_union_right _ (by simp)) (Finset.mem_union_right _ (by simp))
      have hle := totalDominationNumber_le hDtds
      have hDcard : D.card ≤ D₀'.card + 3 := by
        calc D.card ≤ D₀.card + ({u, v, x₂} : Finset (Fin n)).card := Finset.card_union_le _ _
          _ ≤ D₀'.card + 3 := by
              rw [Finset.card_map]
              have c1 := Finset.card_insert_le u ({v, x₂} : Finset (Fin n))
              have c2 := Finset.card_le_two (a := v) (b := x₂)
              omega
      omega
    · -- `G.Adj v a.1`: `D = D₀ ∪ {u, v, x₀}`
      let D := D₀ ∪ {u, v, x₀}
      have hDtds : IsTotalDominatingSet G D := by
        intro z
        by_cases hzR : z ∈ R
        · simp only [R, Finset.mem_insert, Finset.mem_singleton] at hzR
          rcases hzR with h | h | h | h | h | h <;> subst z
          · exact ⟨u, Finset.mem_union_right _ (by simp), huw⟩
          · exact ⟨x₀, Finset.mem_union_right _ (by simp), hx0_u⟩
          · exact ⟨a.1, Finset.mem_union_left _ ha_D₀, hav.symm⟩
          · exact ⟨u, Finset.mem_union_right _ (by simp), hx0_u.symm⟩
          · exact ⟨x₀, Finset.mem_union_right _ (by simp), hx0_x1⟩
          · exact ⟨v, Finset.mem_union_right _ (by simp), hx2_v.symm⟩
        · exact hdom_out z hzR D Finset.subset_union_left
            (Finset.mem_union_right _ (by simp)) (Finset.mem_union_right _ (by simp))
      have hle := totalDominationNumber_le hDtds
      have hDcard : D.card ≤ D₀'.card + 3 := by
        calc D.card ≤ D₀.card + ({u, v, x₀} : Finset (Fin n)).card := Finset.card_union_le _ _
          _ ≤ D₀'.card + 3 := by
              rw [Finset.card_map]
              have c1 := Finset.card_insert_le u ({v, x₀} : Finset (Fin n))
              have c2 := Finset.card_le_two (a := v) (b := x₀)
              omega
      omega
  -- Transport `G'` to `Fin m`
  let m := Fintype.card (V₀ ⊕ Fin 3)
  let eW : (V₀ ⊕ Fin 3) ≃ Fin m := Fintype.equivFin _
  let H := graphTransport G' eW
  let iso : G' ≃g H := graphTransportIso G' eW
  refine ⟨m, H, inferInstance, hcard', connected_of_iso iso hconn',
    fun y => by
      calc 2 ≤ G'.degree (iso.symm y) := hmin' (iso.symm y)
        _ = _ := by convert iso.symm.degree_eq y,
    ⟨iso (Sum.inr 0), by
      calc 3 ≤ G'.degree (Sum.inr 0) := hdeg_x0
        _ = _ := by convert (iso.degree_eq (Sum.inr 0)).symm⟩,
    (isReducedLow_iso iso).mp hred',
    by rw [← totalDominationNumber_iso iso]; exact htds',
    by rw [← hyChargedCount_iso iso]; exact hhy_le⟩

set_option maxHeartbeats 600000 in
/-- Helper for `obs7c_nstar_nonempty`: TDS lifting from `attachZ (attachX G₀ Nuv') A_Z` to `G`. -/
private lemma obs7c_nstar_nonempty_tds {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {u v x₀ x₁ x₂ w yStar : Fin n}
    (huw : G.Adj u w) (hx0_u : G.Adj x₀ u) (hx0_x1 : G.Adj x₀ x₁)
    (hx1_x2 : G.Adj x₁ x₂) (hx2_v : G.Adj x₂ v)
    (hyStar_notR : yStar ∉ ({w, u, v, x₀, x₁, x₂} : Finset (Fin n)))
    (hyStar_u : G.Adj u yStar)
    (hiso' : HasNoIsolated (attachZ
        (attachX (G.induce {x : Fin n | x ∉ ({w, u, v, x₀, x₁, x₂} : Finset (Fin n))})
          (Finset.univ.filter fun q : {x : Fin n // x ∉ ({w, u, v, x₀, x₁, x₂} : Finset (Fin n))} =>
            G.Adj u q.1 ∨ G.Adj v q.1))
        ((Finset.univ.filter fun q : {x : Fin n // x ∉ ({w, u, v, x₀, x₁, x₂} : Finset (Fin n))} =>
            G.Adj u q.1 ∧ G.Adj v q.1).map ⟨Sum.inl, Sum.inl_injective⟩))) :
    totalDominationNumber G ≤
      totalDominationNumber (attachZ
        (attachX (G.induce {x : Fin n | x ∉ ({w, u, v, x₀, x₁, x₂} : Finset (Fin n))})
          (Finset.univ.filter fun q : {x : Fin n // x ∉ ({w, u, v, x₀, x₁, x₂} : Finset (Fin n))} =>
            G.Adj u q.1 ∨ G.Adj v q.1))
        ((Finset.univ.filter fun q : {x : Fin n // x ∉ ({w, u, v, x₀, x₁, x₂} : Finset (Fin n))} =>
            G.Adj u q.1 ∧ G.Adj v q.1).map ⟨Sum.inl, Sum.inl_injective⟩)) := by
  classical
  let R : Finset (Fin n) := {w, u, v, x₀, x₁, x₂}
  let V₀ := {x : Fin n // x ∉ R}
  let G₀ : SimpleGraph V₀ := G.induce {x : Fin n | x ∉ R}
  let Nuv' : Finset V₀ := Finset.univ.filter fun y => G.Adj u y.1 ∨ G.Adj v y.1
  let Nstar' : Finset V₀ := Finset.univ.filter fun y => G.Adj u y.1 ∧ G.Adj v y.1
  let yStar' : V₀ := ⟨yStar, hyStar_notR⟩
  have hyStar_Nuv : yStar' ∈ Nuv' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hyStar_u⟩
  let G₁ : SimpleGraph (V₀ ⊕ Fin 3) := attachX G₀ Nuv'
  let A_Z : Finset (V₀ ⊕ Fin 3) := Nstar'.map ⟨Sum.inl, Sum.inl_injective⟩
  let G' : SimpleGraph ((V₀ ⊕ Fin 3) ⊕ Fin 4) := attachZ G₁ A_Z
  have hnot_inr_AZ : ∀ i : Fin 3, Sum.inr i ∉ A_Z := by
    intro i h; obtain ⟨_, _, hq⟩ := Finset.mem_map.mp h; cases hq
  change totalDominationNumber G ≤ totalDominationNumber G'
  have hiso'' : HasNoIsolated G' := hiso'
  obtain ⟨D', hD'card, hD'tds⟩ := exists_totalDominationNumber_card_eq hiso''
  obtain ⟨D₁, hD₁tds, hD₁card, hx0D₁, _, _, ⟨a, ha_not, ha_adj, haD₁⟩, _⟩ :=
    normalize_tds_triangle_gadget
      (H := G')
      (x₀ := Sum.inl (Sum.inr 0)) (x₁ := Sum.inl (Sum.inr 1)) (x₂ := Sum.inl (Sum.inr 2))
      (a₀ := Sum.inl (Sum.inl yStar'))
      (by simp [G', G₁, attachZ, attachX]) (by simp [G', G₁, attachZ, attachX])
      (by simp [G', G₁, attachZ, attachX])
      (fun q hq => by
        cases q with
        | inr _ => simp [G', attachZ] at hq; exact (hnot_inr_AZ 1 hq.1).elim
        | inl r =>
          cases r with
          | inl _ => simp [G', G₁, attachZ, attachX] at hq
          | inr j => fin_cases j <;> simp [G', G₁, attachZ, attachX] at hq ⊢)
      (fun q hq => by
        cases q with
        | inr _ => simp [G', attachZ] at hq; exact (hnot_inr_AZ 2 hq.1).elim
        | inl r =>
          cases r with
          | inl _ => simp [G', G₁, attachZ, attachX] at hq
          | inr j => fin_cases j <;> simp [G', G₁, attachZ, attachX] at hq ⊢)
      (by simp) (by simp [G', G₁, attachZ, attachX, hyStar_Nuv]) hD'tds
  have ha_inl : ∃ a' : V₀, a = Sum.inl (Sum.inl a') ∧ a' ∈ Nuv' := by
    cases a with
    | inr _ => simp [G', attachZ] at ha_adj; exact (hnot_inr_AZ 0 ha_adj.1).elim
    | inl q =>
      cases q with
      | inl x =>
        simp only [G', G₁, attachZ, attachX] at ha_adj
        exact ⟨x, rfl, ha_adj.1⟩
      | inr j =>
        exfalso; apply ha_not; fin_cases j <;> simp
  obtain ⟨a', rfl, ha'_Nuv⟩ := ha_inl
  obtain ⟨D₂, hD₂tds, hD₂card, hD₂right, hD₂left⟩ := attachZ_normalize_tds hD₁tds
  have ha'D₂ : Sum.inl (Sum.inl a') ∈ D₂ := (hD₂left _).mpr haD₁
  have hx0D₂ : Sum.inl (Sum.inr 0) ∈ D₂ := (hD₂left _).mpr hx0D₁
  have hz0D₂ : Sum.inr 0 ∈ D₂ := (hD₂right 0).mpr (Or.inl rfl)
  have hz1D₂ : Sum.inr 1 ∈ D₂ := (hD₂right 1).mpr (Or.inr rfl)
  let D₀' : Finset V₀ := Finset.univ.filter fun y => Sum.inl (Sum.inl y) ∈ D₂
  let D₀ : Finset (Fin n) := D₀'.map ⟨Subtype.val, Subtype.val_injective⟩
  have ha'D₀ : a'.1 ∈ D₀ := Finset.mem_map.mpr ⟨a', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha'D₂⟩, rfl⟩
  have hD₂_ge : D₀'.card + 3 ≤ D₂.card := by
    let emb : V₀ ↪ (V₀ ⊕ Fin 3) ⊕ Fin 4 :=
      ⟨fun y => Sum.inl (Sum.inl y), fun _ _ h => Sum.inl.inj (Sum.inl.inj h)⟩
    let S₃ : Finset ((V₀ ⊕ Fin 3) ⊕ Fin 4) := {Sum.inl (Sum.inr 0), Sum.inr 0, Sum.inr 1}
    have hsub : D₀'.map emb ∪ S₃ ⊆ D₂ := by
      intro q hq
      rcases Finset.mem_union.mp hq with hL | hR
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hL
        exact (Finset.mem_filter.mp hy).2
      · simp only [S₃, Finset.mem_insert, Finset.mem_singleton] at hR
        rcases hR with rfl | rfl | rfl <;> assumption
    have hdisj : Disjoint (D₀'.map emb) S₃ := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp h1
      change Sum.inl (Sum.inl y) ∈ S₃ at h2
      simp [S₃] at h2
    have hS₃_card : S₃.card = 3 := by simp [S₃]
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, hS₃_card] at hc
    exact hc
  have hdom_out : ∀ y : Fin n, y ∉ R → ∀ D : Finset (Fin n),
      D₀ ⊆ D → u ∈ D → v ∈ D → ∃ d ∈ D, G.Adj d y := by
    intro y hyR D hsub huD hvD
    obtain ⟨d, hdD₂, hd_adj⟩ := hD₂tds (Sum.inl (Sum.inl ⟨y, hyR⟩))
    cases d with
    | inr i =>
      simp only [attachZ] at hd_adj
      obtain ⟨q, hq, hqe⟩ := Finset.mem_map.mp hd_adj.1
      have hqeq : q = ⟨y, hyR⟩ := Sum.inl.inj hqe; subst hqeq
      exact ⟨u, huD, (Finset.mem_filter.mp hq).2.1⟩
    | inl r =>
      cases r with
      | inr j =>
        simp only [G₁, attachZ, attachX] at hd_adj
        rcases (Finset.mem_filter.mp hd_adj.1).2 with huy | hvy
        · exact ⟨u, huD, huy⟩
        · exact ⟨v, hvD, hvy⟩
      | inl z =>
        exact ⟨z.1, hsub (Finset.mem_map.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdD₂⟩, rfl⟩), hd_adj⟩
  have hD'card' : D'.card = totalDominationNumber G' := hD'card
  rcases (Finset.mem_filter.mp ha'_Nuv).2 with hau | hav
  · let D := D₀ ∪ {u, v, x₂}
    have hDtds : IsTotalDominatingSet G D := by
      intro z
      by_cases hzR : z ∈ R
      · simp only [R, Finset.mem_insert, Finset.mem_singleton] at hzR
        rcases hzR with h | h | h | h | h | h <;> subst z
        · exact ⟨u, Finset.mem_union_right _ (by simp), huw⟩
        · exact ⟨a'.1, Finset.mem_union_left _ ha'D₀, hau.symm⟩
        · exact ⟨x₂, Finset.mem_union_right _ (by simp), hx2_v⟩
        · exact ⟨u, Finset.mem_union_right _ (by simp), hx0_u.symm⟩
        · exact ⟨x₂, Finset.mem_union_right _ (by simp), hx1_x2.symm⟩
        · exact ⟨v, Finset.mem_union_right _ (by simp), hx2_v.symm⟩
      · exact hdom_out z hzR D Finset.subset_union_left
          (Finset.mem_union_right _ (by simp)) (Finset.mem_union_right _ (by simp))
    have hle := totalDominationNumber_le hDtds
    have hDcard : D.card ≤ D₀'.card + 3 := by
      calc D.card ≤ D₀.card + ({u, v, x₂} : Finset (Fin n)).card := Finset.card_union_le _ _
        _ ≤ D₀'.card + 3 := by
            rw [Finset.card_map]
            have c1 := Finset.card_insert_le u ({v, x₂} : Finset (Fin n))
            have c2 := Finset.card_le_two (a := v) (b := x₂)
            omega
    exact le_trans hle (by omega)
  · let D := D₀ ∪ {u, v, x₀}
    have hDtds : IsTotalDominatingSet G D := by
      intro z
      by_cases hzR : z ∈ R
      · simp only [R, Finset.mem_insert, Finset.mem_singleton] at hzR
        rcases hzR with h | h | h | h | h | h <;> subst z
        · exact ⟨u, Finset.mem_union_right _ (by simp), huw⟩
        · exact ⟨x₀, Finset.mem_union_right _ (by simp), hx0_u⟩
        · exact ⟨a'.1, Finset.mem_union_left _ ha'D₀, hav.symm⟩
        · exact ⟨u, Finset.mem_union_right _ (by simp), hx0_u.symm⟩
        · exact ⟨x₀, Finset.mem_union_right _ (by simp), hx0_x1⟩
        · exact ⟨v, Finset.mem_union_right _ (by simp), hx2_v.symm⟩
      · exact hdom_out z hzR D Finset.subset_union_left
          (Finset.mem_union_right _ (by simp)) (Finset.mem_union_right _ (by simp))
    have hle := totalDominationNumber_le hDtds
    have hDcard : D.card ≤ D₀'.card + 3 := by
      calc D.card ≤ D₀.card + ({u, v, x₀} : Finset (Fin n)).card := Finset.card_union_le _ _
        _ ≤ D₀'.card + 3 := by
            rw [Finset.card_map]
            have c1 := Finset.card_insert_le u ({v, x₀} : Finset (Fin n))
            have c2 := Finset.card_le_two (a := v) (b := x₀)
            omega
    exact le_trans hle (by omega)

set_option maxHeartbeats 400000 in
/-- **Henning–Yeo Observation 7(c)(ii):**
When `W = {w}` and `N^* = {y ∈ N_{uv} | G.Adj u y ∧ G.Adj v y}` is nonempty,
replacing `R = {w, u, v, x₀, x₁, x₂}` by `attachZ (attachX G₀ N_{uv}') (N^* )` yields a reduced
graph `H` on `Fin (n + 1)` with `hyChargedCount H + 1 ≤ hyChargedCount G` and
`totalDominationNumber G ≤ totalDominationNumber H`. -/
private lemma obs7c_nstar_nonempty {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hconn : G.Connected) (hmin : ∀ v : Fin n, 2 ≤ G.degree v)
    (hle3 : ∀ Q : (lowSubgraph G).ConnectedComponent, (lowCompVerts G Q).card ≤ 3)
    (C : (lowSubgraph G).ConnectedComponent)
    {u v x₀ x₁ x₂ w : Fin n}
    (huv : u ≠ v) (_hdu : 3 ≤ G.degree u) (_hdv : 3 ≤ G.degree v)
    (hP_eq : lowCompVerts G C = {x₀, x₁, x₂})
    (hu_not_P : u ∉ lowCompVerts G C) (hv_not_P : v ∉ lowCompVerts G C)
    (hne01 : x₀ ≠ x₁) (hne02 : x₀ ≠ x₂) (hne12 : x₁ ≠ x₂)
    (hNx0 : G.neighborFinset x₀ = {u, x₁})
    (hNx1 : G.neighborFinset x₁ = {x₀, x₂})
    (hNx2 : G.neighborFinset x₂ = {x₁, v})
    (hout : ∀ z ∈ lowCompVerts G C, ∀ y ∉ lowCompVerts G C, G.Adj z y → y = u ∨ y = v)
    (hW_eq : (Finset.univ.filter fun q : Fin n => G.degree q = 2 ∧ G.Adj u q ∧ G.Adj v q) = {w})
    {yStar : Fin n}
    (hyStar_notR : yStar ∉ ({w, u, v, x₀, x₁, x₂} : Finset (Fin n)))
    (hyStar_u : G.Adj u yStar) (hyStar_v : G.Adj v yStar) :
    ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (_ : DecidableRel H.Adj),
      m = n + 1 ∧ H.Connected ∧ (∀ y : Fin m, 2 ≤ H.degree y) ∧ (∃ y : Fin m, 3 ≤ H.degree y) ∧
      IsReducedLow H ∧
      totalDominationNumber G ≤ totalDominationNumber H ∧
      hyChargedCount H + 1 ≤ hyChargedCount G := by
  classical
  let R : Finset (Fin n) := {w, u, v, x₀, x₁, x₂}
  have hP_card : (lowCompVerts G C).card = 3 := by
    rw [hP_eq, Finset.card_insert_of_notMem (by simp [hne01, hne02]), Finset.card_pair hne12]
  have hwW : w ∈ Finset.univ.filter (fun q : Fin n => G.degree q = 2 ∧ G.Adj u q ∧ G.Adj v q) := by
    rw [hW_eq]; simp
  obtain ⟨_, hdw, huw, hvw⟩ := Finset.mem_filter.mp hwW
  have hNw : G.neighborFinset w = {u, v} := by
    have hsub : ({u, v} : Finset (Fin n)) ⊆ G.neighborFinset w := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact (SimpleGraph.mem_neighborFinset G _ _).mpr huw.symm
      · exact (SimpleGraph.mem_neighborFinset G _ _).mpr hvw.symm
    exact (Finset.eq_of_subset_of_card_le hsub (by
      rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pair huv]; omega)).symm
  have hx0_u : G.Adj x₀ u := (SimpleGraph.mem_neighborFinset G _ _).mp (by rw [hNx0]; simp)
  have hx0_x1 : G.Adj x₀ x₁ := (SimpleGraph.mem_neighborFinset G _ _).mp (by rw [hNx0]; simp)
  have hx1_x2 : G.Adj x₁ x₂ := (SimpleGraph.mem_neighborFinset G _ _).mp (by rw [hNx1]; simp)
  have hx2_v : G.Adj x₂ v := (SimpleGraph.mem_neighborFinset G _ _).mp (by rw [hNx2]; simp)
  have hw_not5 : w ∉ ({u, v, x₀, x₁, x₂} : Finset (Fin n)) := by
    intro h5; simp only [Finset.mem_insert, Finset.mem_singleton] at h5
    rcases h5 with h | h | h | h | h
    · rw [h] at huw; exact G.loopless.irrefl _ huw
    · rw [h] at hvw; exact G.loopless.irrefl _ hvw
    · rw [h] at hvw
      have hm : v ∈ G.neighborFinset x₀ := (SimpleGraph.mem_neighborFinset G _ _).mpr hvw.symm
      rw [hNx0] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h' | h'
      · exact huv h'.symm
      · exact hv_not_P (by rw [h', hP_eq]; simp)
    · rw [h] at huw
      have hm : u ∈ G.neighborFinset x₁ := (SimpleGraph.mem_neighborFinset G _ _).mpr huw.symm
      rw [hNx1] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h' | h' <;> exact hu_not_P (by rw [h', hP_eq]; simp)
    · rw [h] at huw
      have hm : u ∈ G.neighborFinset x₂ := (SimpleGraph.mem_neighborFinset G _ _).mpr huw.symm
      rw [hNx2] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h' | h'
      · exact hu_not_P (by rw [h', hP_eq]; simp)
      · exact huv h'
  have hR_card : R.card = 6 := by
    have hu0 : u ≠ x₀ := fun h => hu_not_P (by rw [h, hP_eq]; simp)
    have hu1 : u ≠ x₁ := fun h => hu_not_P (by rw [h, hP_eq]; simp)
    have hu2 : u ≠ x₂ := fun h => hu_not_P (by rw [h, hP_eq]; simp)
    have hv0 : v ≠ x₀ := fun h => hv_not_P (by rw [h, hP_eq]; simp)
    have hv1 : v ≠ x₁ := fun h => hv_not_P (by rw [h, hP_eq]; simp)
    have hv2 : v ≠ x₂ := fun h => hv_not_P (by rw [h, hP_eq]; simp)
    simp only [R]
    rw [Finset.card_insert_of_notMem hw_not5,
      Finset.card_insert_of_notMem (by simp [huv, hu0, hu1, hu2]),
      Finset.card_insert_of_notMem (by simp [hv0, hv1, hv2]),
      Finset.card_insert_of_notMem (by simp [hne01, hne02]),
      Finset.card_pair hne12]
  have hR_edge_out : ∀ z ∈ R, ∀ y ∉ R, G.Adj z y → z = u ∨ z = v := by
    intro z hzR y hyR hzy
    have hyP : y ∉ lowCompVerts G C := fun h => by
      rw [hP_eq] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
      exact hyR (by rcases h with h | h | h <;> simp [R, h])
    simp only [R, Finset.mem_insert, Finset.mem_singleton] at hzR
    rcases hzR with h | h | h | h | h | h
    · rw [h] at hzy
      have hm : y ∈ G.neighborFinset w := (SimpleGraph.mem_neighborFinset G _ _).mpr hzy
      rw [hNw] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h' | h' <;> exact (hyR (by rw [h']; simp [R])).elim
    · exact Or.inl h
    · exact Or.inr h
    · rw [h] at hzy
      rcases hout x₀ (by rw [hP_eq]; simp) y hyP hzy with h' | h' <;>
        exact (hyR (by rw [h']; simp [R])).elim
    · rw [h] at hzy
      rcases hout x₁ (by rw [hP_eq]; simp) y hyP hzy with h' | h' <;>
        exact (hyR (by rw [h']; simp [R])).elim
    · rw [h] at hzy
      rcases hout x₂ (by rw [hP_eq]; simp) y hyP hzy with h' | h' <;>
        exact (hyR (by rw [h']; simp [R])).elim
  let V₀ := {x : Fin n // x ∉ R}
  let G₀ : SimpleGraph V₀ := G.induce {x : Fin n | x ∉ R}
  let Nuv' : Finset V₀ := Finset.univ.filter fun y => G.Adj u y.1 ∨ G.Adj v y.1
  let Nstar' : Finset V₀ := Finset.univ.filter fun y => G.Adj u y.1 ∧ G.Adj v y.1
  let yStar' : V₀ := ⟨yStar, hyStar_notR⟩
  have hyStar_Nstar : yStar' ∈ Nstar' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyStar_u, hyStar_v⟩
  have hyStar_Nuv : yStar' ∈ Nuv' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hyStar_u⟩
  let G₁ : SimpleGraph (V₀ ⊕ Fin 3) := attachX G₀ Nuv'
  let A_Z : Finset (V₀ ⊕ Fin 3) := Nstar'.map ⟨Sum.inl, Sum.inl_injective⟩
  let G' : SimpleGraph ((V₀ ⊕ Fin 3) ⊕ Fin 4) := attachZ G₁ A_Z
  have hcard' : Fintype.card ((V₀ ⊕ Fin 3) ⊕ Fin 4) = n + 1 := by
    have h1 := Fintype.card_subtype_compl (p := fun x : Fin n => x ∈ R)
    have h2 : Fintype.card {x : Fin n // x ∈ R} = 6 := by rw [Fintype.card_coe]; exact hR_card
    have h3 : R.card ≤ Fintype.card (Fin n) := Finset.card_le_univ R
    simp only [Fintype.card_sum, Fintype.card_fin] at h1 h3 ⊢
    change Fintype.card {x : Fin n // x ∉ R} + 3 + 4 = n + 1
    omega
  -- Exact degree preservation on `V₀`
  have hdeg_inl_inl : ∀ y : V₀, G'.degree (Sum.inl (Sum.inl y)) = G.degree y.1 := by
    intro y
    rw [attachZ_degree_inl, attachX_degree_inl]
    by_cases hyu : G.Adj u y.1
    · by_cases hyv : G.Adj v y.1
      · have hyNuv : y ∈ Nuv' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hyu⟩
        have hyAZ : Sum.inl y ∈ A_Z :=
          Finset.mem_map.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyu, hyv⟩, rfl⟩
        rw [if_pos hyAZ, if_pos hyNuv]
        have hmap : (G₀.neighborFinset y).map ⟨Subtype.val, Subtype.val_injective⟩ =
            ((G.neighborFinset y.1).erase u).erase v := by
          ext z; rw [Finset.mem_map, Finset.mem_erase, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
          constructor
          · rintro ⟨q, hq, rfl⟩
            exact ⟨fun h => q.2 (by dsimp at h; rw [h]; simp [R]),
              fun h => q.2 (by dsimp at h; rw [h]; simp [R]),
              (SimpleGraph.mem_neighborFinset G₀ y q).mp hq⟩
          · rintro ⟨hzv, hzu, hyz⟩
            have hzR : z ∉ R := fun h => by
              rcases hR_edge_out z h y.1 y.2 hyz.symm with h' | h'
              · exact hzu h'
              · exact hzv h'
            exact ⟨⟨z, hzR⟩, (SimpleGraph.mem_neighborFinset G₀ y ⟨z, hzR⟩).mpr hyz, rfl⟩
        have hc := congrArg Finset.card hmap
        rw [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree] at hc
        have hu_mem : u ∈ G.neighborFinset y.1 := (SimpleGraph.mem_neighborFinset G _ _).mpr hyu.symm
        have hv_mem : v ∈ (G.neighborFinset y.1).erase u :=
          Finset.mem_erase.mpr ⟨huv.symm, (SimpleGraph.mem_neighborFinset G _ _).mpr hyv.symm⟩
        have h1 := Finset.card_erase_add_one hu_mem
        have h2 := Finset.card_erase_add_one hv_mem
        rw [SimpleGraph.card_neighborFinset_eq_degree] at h1
        omega
      · have hyNuv : y ∈ Nuv' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hyu⟩
        have hyAZ : Sum.inl y ∉ A_Z := by
          intro h; obtain ⟨q, hq, hqe⟩ := Finset.mem_map.mp h
          have hqeq : q = y := Sum.inl.inj hqe; subst hqeq
          exact hyv (Finset.mem_filter.mp hq).2.2
        rw [if_neg hyAZ, add_zero, if_pos hyNuv]
        have hmap : (G₀.neighborFinset y).map ⟨Subtype.val, Subtype.val_injective⟩ =
            (G.neighborFinset y.1).erase u := by
          ext z; rw [Finset.mem_map, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
          constructor
          · rintro ⟨q, hq, rfl⟩
            exact ⟨fun h => q.2 (by dsimp at h; rw [h]; simp [R]), (SimpleGraph.mem_neighborFinset G₀ y q).mp hq⟩
          · rintro ⟨hzu, hyz⟩
            have hzR : z ∉ R := fun h => by
              rcases hR_edge_out z h y.1 y.2 hyz.symm with h' | h'
              · exact hzu h'
              · exact hyv (h' ▸ hyz.symm)
            exact ⟨⟨z, hzR⟩, (SimpleGraph.mem_neighborFinset G₀ y ⟨z, hzR⟩).mpr hyz, rfl⟩
        have hc := congrArg Finset.card hmap
        rw [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree] at hc
        have hu_mem : u ∈ G.neighborFinset y.1 := (SimpleGraph.mem_neighborFinset G _ _).mpr hyu.symm
        have h1 := Finset.card_erase_add_one hu_mem
        rw [SimpleGraph.card_neighborFinset_eq_degree] at h1
        omega
    · by_cases hyv : G.Adj v y.1
      · have hyNuv : y ∈ Nuv' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hyv⟩
        have hyAZ : Sum.inl y ∉ A_Z := by
          intro h; obtain ⟨q, hq, hqe⟩ := Finset.mem_map.mp h
          have hqeq : q = y := Sum.inl.inj hqe; subst hqeq
          exact hyu (Finset.mem_filter.mp hq).2.1
        rw [if_neg hyAZ, add_zero, if_pos hyNuv]
        have hmap : (G₀.neighborFinset y).map ⟨Subtype.val, Subtype.val_injective⟩ =
            (G.neighborFinset y.1).erase v := by
          ext z; rw [Finset.mem_map, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
          constructor
          · rintro ⟨q, hq, rfl⟩
            exact ⟨fun h => q.2 (by dsimp at h; rw [h]; simp [R]), (SimpleGraph.mem_neighborFinset G₀ y q).mp hq⟩
          · rintro ⟨hzv, hyz⟩
            have hzR : z ∉ R := fun h => by
              rcases hR_edge_out z h y.1 y.2 hyz.symm with h' | h'
              · exact hyu (h' ▸ hyz.symm)
              · exact hzv h'
            exact ⟨⟨z, hzR⟩, (SimpleGraph.mem_neighborFinset G₀ y ⟨z, hzR⟩).mpr hyz, rfl⟩
        have hc := congrArg Finset.card hmap
        rw [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree] at hc
        have hv_mem : v ∈ G.neighborFinset y.1 := (SimpleGraph.mem_neighborFinset G _ _).mpr hyv.symm
        have h1 := Finset.card_erase_add_one hv_mem
        rw [SimpleGraph.card_neighborFinset_eq_degree] at h1
        omega
      · have hyNuv : y ∉ Nuv' := by simp [Nuv', hyu, hyv]
        have hyAZ : Sum.inl y ∉ A_Z := by
          intro h; obtain ⟨q, hq, hqe⟩ := Finset.mem_map.mp h
          have hqeq : q = y := Sum.inl.inj hqe; subst hqeq
          exact hyu (Finset.mem_filter.mp hq).2.1
        rw [if_neg hyAZ, add_zero, if_neg hyNuv, add_zero]
        have hmap : (G₀.neighborFinset y).map ⟨Subtype.val, Subtype.val_injective⟩ =
            G.neighborFinset y.1 := by
          ext z; rw [Finset.mem_map, SimpleGraph.mem_neighborFinset]
          constructor
          · rintro ⟨q, hq, rfl⟩; exact (SimpleGraph.mem_neighborFinset G₀ y q).mp hq
          · intro hyz
            have hzR : z ∉ R := fun h => by
              rcases hR_edge_out z h y.1 y.2 hyz.symm with h' | h'
              · exact hyu (h' ▸ hyz.symm)
              · exact hyv (h' ▸ hyz.symm)
            exact ⟨⟨z, hzR⟩, (SimpleGraph.mem_neighborFinset G₀ y ⟨z, hzR⟩).mpr hyz, rfl⟩
        have hc := congrArg Finset.card hmap
        rw [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree,
          SimpleGraph.card_neighborFinset_eq_degree] at hc
        exact hc
  have hnot_inr_AZ : ∀ i : Fin 3, Sum.inr i ∉ A_Z := by
    intro i h; obtain ⟨_, _, hq⟩ := Finset.mem_map.mp h; cases hq
  have hdeg_x0 : 3 ≤ G'.degree (Sum.inl (Sum.inr 0)) := by
    rw [attachZ_degree_inl, if_neg (hnot_inr_AZ 0), add_zero, attachX_degree_inr_zero]
    have := Finset.card_pos.mpr ⟨yStar', hyStar_Nuv⟩; omega
  have hdeg_x1 : G'.degree (Sum.inl (Sum.inr 1)) = 2 := by
    rw [attachZ_degree_inl, if_neg (hnot_inr_AZ 1), add_zero, attachX_degree_inr_one]
  have hdeg_x2 : G'.degree (Sum.inl (Sum.inr 2)) = 2 := by
    rw [attachZ_degree_inl, if_neg (hnot_inr_AZ 2), add_zero, attachX_degree_inr_two]
  have hdeg_z0 : 3 ≤ G'.degree (Sum.inr 0) := by
    rw [attachZ_degree_inr_zero, Finset.card_map]
    have := Finset.card_pos.mpr ⟨yStar', hyStar_Nstar⟩; omega
  have hdeg_z1 : G'.degree (Sum.inr 1) = 3 := attachZ_degree_inr_one G₁ A_Z
  have hdeg_z2 : G'.degree (Sum.inr 2) = 3 := attachZ_degree_inr_two G₁ A_Z
  have hdeg_z3 : G'.degree (Sum.inr 3) = 2 := attachZ_degree_inr_three G₁ A_Z
  have hmin' : ∀ y : (V₀ ⊕ Fin 3) ⊕ Fin 4, 2 ≤ G'.degree y := by
    intro y
    cases y with
    | inl q =>
      cases q with
      | inl x => rw [hdeg_inl_inl]; exact hmin x.1
      | inr i =>
        fin_cases i
        · exact le_trans (by omega) hdeg_x0
        · exact le_of_eq hdeg_x1.symm
        · exact le_of_eq hdeg_x2.symm
    | inr i =>
      fin_cases i
      · exact le_trans (by omega) hdeg_z0
      · exact le_trans (by omega) (le_of_eq hdeg_z1.symm)
      · exact le_trans (by omega) (le_of_eq hdeg_z2.symm)
      · exact le_of_eq hdeg_z3.symm
  -- Connectivity of `G'`
  have hconn' : G'.Connected := by
    have : Nonempty ((V₀ ⊕ Fin 3) ⊕ Fin 4) := ⟨Sum.inr 0⟩
    let proj : Fin n → (V₀ ⊕ Fin 3) ⊕ Fin 4 :=
      fun z => if hz : z ∈ R then Sum.inl (Sum.inr 0) else Sum.inl (Sum.inl ⟨z, hz⟩)
    have hstep : ∀ {p₁ p₂ : Fin n}, G.Adj p₁ p₂ → G'.Reachable (proj p₁) (proj p₂) := by
      intro p₁ p₂ h12
      by_cases h1 : p₁ ∈ R
      · by_cases h2 : p₂ ∈ R
        · simp only [proj, dif_pos h1, dif_pos h2]; exact Reachable.refl _
        · simp only [proj, dif_pos h1, dif_neg h2]
          have hmem : (⟨p₂, h2⟩ : V₀) ∈ Nuv' := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rcases hR_edge_out p₁ h1 p₂ h2 h12 with rfl | rfl
            · exact Or.inl h12
            · exact Or.inr h12
          exact Adj.reachable (show G'.Adj (Sum.inl (Sum.inr 0)) (Sum.inl (Sum.inl ⟨p₂, h2⟩)) by
            simp [G', G₁, attachZ, attachX, hmem])
      · by_cases h2 : p₂ ∈ R
        · simp only [proj, dif_neg h1, dif_pos h2]
          have hmem : (⟨p₁, h1⟩ : V₀) ∈ Nuv' := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rcases hR_edge_out p₂ h2 p₁ h1 h12.symm with rfl | rfl
            · exact Or.inl h12.symm
            · exact Or.inr h12.symm
          exact Adj.reachable (show G'.Adj (Sum.inl (Sum.inl ⟨p₁, h1⟩)) (Sum.inl (Sum.inr 0)) by
            simp [G', G₁, attachZ, attachX, hmem])
        · simp only [proj, dif_neg h1, dif_neg h2]
          exact Adj.reachable (show G'.Adj (Sum.inl (Sum.inl ⟨p₁, h1⟩)) (Sum.inl (Sum.inl ⟨p₂, h2⟩)) from h12)
    have hwalk : ∀ {p₁ p₂ : Fin n} (walk : G.Walk p₁ p₂), G'.Reachable (proj p₁) (proj p₂) := by
      intro p₁ p₂ walk
      induction walk with
      | nil => exact Reachable.refl _
      | cons hadj _ ih => exact (hstep hadj).trans ih
    have hto0 : ∀ y : (V₀ ⊕ Fin 3) ⊕ Fin 4, G'.Reachable y (Sum.inl (Sum.inr 0)) := by
      intro y
      cases y with
      | inl q =>
        cases q with
        | inl x =>
          obtain ⟨walk⟩ := hconn x.1 u
          simpa [proj, dif_neg x.2, dif_pos (show u ∈ R by simp [R])] using hwalk walk
        | inr i =>
          fin_cases i
          · exact Reachable.refl _
          · exact Adj.reachable (show G'.Adj (Sum.inl (Sum.inr 1)) (Sum.inl (Sum.inr 0)) by
              simp [G', G₁, attachZ, attachX])
          · exact Adj.reachable (show G'.Adj (Sum.inl (Sum.inr 2)) (Sum.inl (Sum.inr 0)) by
              simp [G', G₁, attachZ, attachX])
      | inr i =>
        have hz0_to_x0 : G'.Reachable (Sum.inr 0) (Sum.inl (Sum.inr 0)) := by
          have hz0_ys : G'.Adj (Sum.inr 0) (Sum.inl (Sum.inl yStar')) := by
            simp [G', attachZ, A_Z, hyStar_Nstar]
          have hys_x0 : G'.Adj (Sum.inl (Sum.inl yStar')) (Sum.inl (Sum.inr 0)) := by
            simp [G', G₁, attachZ, attachX, hyStar_Nuv]
          exact (Adj.reachable hz0_ys).trans (Adj.reachable hys_x0)
        fin_cases i
        · exact hz0_to_x0
        · exact (Adj.reachable (show G'.Adj (Sum.inr 1) (Sum.inr 0) by simp [G', attachZ])).trans hz0_to_x0
        · exact (Adj.reachable (show G'.Adj (Sum.inr 2) (Sum.inr 0) by simp [G', attachZ])).trans hz0_to_x0
        · exact (Adj.reachable (show G'.Adj (Sum.inr 3) (Sum.inr 1) by simp [G', attachZ])).trans
            ((Adj.reachable (show G'.Adj (Sum.inr 1) (Sum.inr 0) by simp [G', attachZ])).trans hz0_to_x0)
    exact SimpleGraph.Connected.mk fun a b => (hto0 a).trans (hto0 b).symm
  -- Low component transfer via `lowComp_card_le_three_count_of_embed`
  let B' : Finset ((V₀ ⊕ Fin 3) ⊕ Fin 4) := {Sum.inl (Sum.inr 1), Sum.inl (Sum.inr 2), Sum.inr 3}
  let g : (V₀ ⊕ Fin 3) ⊕ Fin 4 → Fin n := fun y =>
    match y with | Sum.inl (Sum.inl x) => x.1 | _ => u
  have hlow_notB : ∀ y : (V₀ ⊕ Fin 3) ⊕ Fin 4, G'.degree y = 2 → y ∉ B' → ∃ x : V₀, y = Sum.inl (Sum.inl x) := by
    intro y hydeg hnotB
    cases y with
    | inl q =>
      cases q with
      | inl x => exact ⟨x, rfl⟩
      | inr i =>
        exfalso; fin_cases i
        · simp only [Fin.zero_eta] at hydeg; omega
        · exact hnotB (by simp [B'])
        · exact hnotB (by simp [B'])
    | inr i =>
      exfalso; fin_cases i
      · simp only [Fin.zero_eta] at hydeg; omega
      · simp only [Fin.mk_one] at hydeg; omega
      · simp only [Fin.reduceFinMk] at hydeg; omega
      · exact hnotB (by simp [B'])
  have hB'_small : ∀ Q' : (lowSubgraph G').ConnectedComponent,
      (∃ y ∈ lowCompVerts G' Q', y ∈ B') → (lowCompVerts G' Q').card ≤ 2 := by
    rintro Q' ⟨y₀, hy₀Q', hy₀B'⟩
    simp only [B', Finset.mem_insert, Finset.mem_singleton] at hy₀B'
    have hsplit : (y₀ = Sum.inl (Sum.inr 1) ∨ y₀ = Sum.inl (Sum.inr 2)) ∨ y₀ = Sum.inr 3 := by
      rcases hy₀B' with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    rcases hsplit with hyX | rfl
    · have hsub : lowCompVerts G' Q' ⊆ {Sum.inl (Sum.inr 1), Sum.inl (Sum.inr 2)} := by
        intro z hz
        obtain ⟨hzdeg, hzc⟩ := (mem_lowCompVerts G' Q' z).mp hz
        have hy₀deg : G'.degree y₀ = 2 := lowCompVerts_degree_eq_two hy₀Q'
        have hr : (lowSubgraph G').Reachable ⟨y₀, hy₀deg⟩ ⟨z, hzdeg⟩ :=
          SimpleGraph.ConnectedComponent.exact (((mem_lowCompVerts G' Q' _).mp hy₀Q').2.trans hzc.symm)
        obtain ⟨wk⟩ := hr
        suffices ∀ {a b : {q | G'.degree q = 2}} (walk : (lowSubgraph G').Walk a b),
            (a.1 = Sum.inl (Sum.inr 1) ∨ a.1 = Sum.inl (Sum.inr 2)) →
            b.1 ∈ ({Sum.inl (Sum.inr 1), Sum.inl (Sum.inr 2)} : Finset _) by
          exact this wk hyX
        intro a b walk
        induction walk with
        | nil => intro ha; rcases ha with h | h <;> simp [h]
        | @cons a₁ a₂ _ h12 _ ih =>
          intro ha1; apply ih
          have hbadj : G'.Adj a₁.1 a₂.1 := h12
          rcases ha1 with h1 | h2
          · rw [h1] at hbadj
            cases ha2 : a₂.1 with
            | inr _ =>
              rw [ha2] at hbadj; simp [G', attachZ] at hbadj
              exact (hnot_inr_AZ 1 hbadj.1).elim
            | inl q =>
              cases q with
              | inl _ => rw [ha2] at hbadj; simp [G', G₁, attachZ, attachX] at hbadj
              | inr j =>
                rw [ha2] at hbadj
                have hd : G'.degree (Sum.inl (Sum.inr j)) = 2 := ha2 ▸ a₂.2
                fin_cases j
                · simp only [Fin.zero_eta] at hd; omega
                · simp [G', G₁, attachZ, attachX] at hbadj
                · exact Or.inr rfl
          · rw [h2] at hbadj
            cases ha2 : a₂.1 with
            | inr _ =>
              rw [ha2] at hbadj; simp [G', attachZ] at hbadj
              exact (hnot_inr_AZ 2 hbadj.1).elim
            | inl q =>
              cases q with
              | inl _ => rw [ha2] at hbadj; simp [G', G₁, attachZ, attachX] at hbadj
              | inr j =>
                rw [ha2] at hbadj
                have hd : G'.degree (Sum.inl (Sum.inr j)) = 2 := ha2 ▸ a₂.2
                fin_cases j
                · simp only [Fin.zero_eta] at hd; omega
                · exact Or.inl rfl
                · simp [G', G₁, attachZ, attachX] at hbadj
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    · have hsub : lowCompVerts G' Q' ⊆ {Sum.inr 3} := by
        intro z hz
        obtain ⟨hzdeg, hzc⟩ := (mem_lowCompVerts G' Q' z).mp hz
        have hr : (lowSubgraph G').Reachable ⟨Sum.inr 3, hdeg_z3⟩ ⟨z, hzdeg⟩ :=
          SimpleGraph.ConnectedComponent.exact (((mem_lowCompVerts G' Q' _).mp hy₀Q').2.trans hzc.symm)
        obtain ⟨wk⟩ := hr
        cases wk with
        | nil => simp
        | @cons _ b _ hab _ =>
          exfalso
          have hbadj : G'.Adj (Sum.inr 3) b.1 := hab
          cases hb1 : b.1 with
          | inl _ => rw [hb1] at hbadj; simp [G', attachZ] at hbadj
          | inr j =>
            rw [hb1] at hbadj
            have hbdeg : G'.degree (Sum.inr j) = 2 := hb1 ▸ b.2
            fin_cases j
            · simp [G', attachZ] at hbadj
            · simp only [Fin.mk_one] at hbdeg; omega
            · simp only [Fin.reduceFinMk] at hbdeg; omega
            · simp [G', attachZ] at hbadj
      exact (Finset.card_le_card hsub).trans (by simp)
  have ⟨_, hred', hhy_le⟩ := lowComp_card_le_three_count_of_embed hle3 C hP_card B' hB'_small g
    (fun y₁ y₂ h1 h1B h2 h2B hgeq => by
      obtain ⟨x₁, rfl⟩ := hlow_notB y₁ h1 h1B
      obtain ⟨x₂, rfl⟩ := hlow_notB y₂ h2 h2B
      dsimp [g] at hgeq
      exact congrArg (fun x => Sum.inl (Sum.inl x)) (Subtype.ext hgeq))
    (fun y hy hyB => by
      obtain ⟨x, rfl⟩ := hlow_notB y hy hyB
      rw [hdeg_inl_inl] at hy; exact hy)
    (fun y hy hyB => by
      obtain ⟨x, rfl⟩ := hlow_notB y hy hyB
      intro hP; rw [hP_eq] at hP; simp only [Finset.mem_insert, Finset.mem_singleton] at hP
      exact x.2 (by rcases hP with h | h | h <;> (dsimp [g] at h; simp [R, h])))
    (fun y z hy hyB hz hyz => by
      obtain ⟨x, rfl⟩ := hlow_notB y hy hyB
      have hznotB : z ∉ B' := fun hzB => by
        simp only [B', Finset.mem_insert, Finset.mem_singleton] at hzB
        rcases hzB with rfl | rfl | rfl <;> simp [G', G₁, attachZ, attachX] at hyz
      obtain ⟨x', rfl⟩ := hlow_notB z hz hznotB
      exact ⟨hznotB, hyz⟩)
  -- TDS lifting via helper: `totalDominationNumber G ≤ totalDominationNumber G'`
  have htds' : totalDominationNumber G ≤ totalDominationNumber G' :=
    obs7c_nstar_nonempty_tds huw hx0_u hx0_x1 hx1_x2 hx2_v hyStar_notR hyStar_u
      (hasNoIsolated_of_two_le_degree hmin')
  -- Transport `G'` to `Fin m`
  let m := Fintype.card ((V₀ ⊕ Fin 3) ⊕ Fin 4)
  let eW : ((V₀ ⊕ Fin 3) ⊕ Fin 4) ≃ Fin m := Fintype.equivFin _
  let H := graphTransport G' eW
  let iso : G' ≃g H := graphTransportIso G' eW
  refine ⟨m, H, inferInstance, hcard', connected_of_iso iso hconn',
    fun y => by
      calc 2 ≤ G'.degree (iso.symm y) := hmin' (iso.symm y)
        _ = _ := by convert iso.symm.degree_eq y,
    ⟨iso (Sum.inr 0), by
      calc 3 ≤ G'.degree (Sum.inr 0) := hdeg_z0
        _ = _ := by convert (iso.degree_eq (Sum.inr 0)).symm⟩,
    (isReducedLow_iso iso).mp hred',
    by rw [← totalDominationNumber_iso iso]; exact htds',
    by rw [← hyChargedCount_iso iso]; exact hhy_le⟩

set_option maxHeartbeats 600000 in
/-- **Henning–Yeo Observation 8:**
When `W = ∅` and `2 ≤ N_{uv}.card`, deleting `P = {x₀, x₁, x₂}` and adding edge `u - v` plus all
missing edges between `{u, v}` and `N_{uv}` yields a reduced graph `H` on `Fin (n - 3)` with
`hyChargedCount H + 1 ≤ hyChargedCount G` and
`totalDominationNumber G ≤ totalDominationNumber H + 2`. -/
private lemma obs8_nuv_ge_two {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hconn : G.Connected) (hmin : ∀ v : Fin n, 2 ≤ G.degree v)
    (hle3 : ∀ Q : (lowSubgraph G).ConnectedComponent, (lowCompVerts G Q).card ≤ 3)
    (C : (lowSubgraph G).ConnectedComponent)
    {u v x₀ x₁ x₂ : Fin n}
    (huv : u ≠ v) (_hdu : 3 ≤ G.degree u) (_hdv : 3 ≤ G.degree v)
    (hP_eq : lowCompVerts G C = {x₀, x₁, x₂})
    (hu_not_P : u ∉ lowCompVerts G C) (hv_not_P : v ∉ lowCompVerts G C)
    (hne01 : x₀ ≠ x₁) (hne02 : x₀ ≠ x₂) (hne12 : x₁ ≠ x₂)
    (hNx0 : G.neighborFinset x₀ = {u, x₁})
    (hNx1 : G.neighborFinset x₁ = {x₀, x₂})
    (hNx2 : G.neighborFinset x₂ = {x₁, v})
    (hout : ∀ z ∈ lowCompVerts G C, ∀ y ∉ lowCompVerts G C, G.Adj z y → y = u ∨ y = v)
    (hW_empty : (Finset.univ.filter fun w : Fin n => G.degree w = 2 ∧ G.Adj u w ∧ G.Adj v w) = ∅)
    (hNuv_ge2 : 2 ≤ ((G.neighborFinset u ∪ G.neighborFinset v) \ ({u, v, x₀, x₁, x₂} : Finset (Fin n))).card) :
    ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (_ : DecidableRel H.Adj),
      m + 3 = n ∧ H.Connected ∧ (∀ y : Fin m, 2 ≤ H.degree y) ∧ (∃ y : Fin m, 3 ≤ H.degree y) ∧
      IsReducedLow H ∧
      totalDominationNumber G ≤ totalDominationNumber H + 2 ∧
      hyChargedCount H + 1 ≤ hyChargedCount G := by
  classical
  let Nuv : Finset (Fin n) := (G.neighborFinset u ∪ G.neighborFinset v) \ ({u, v, x₀, x₁, x₂} : Finset (Fin n))
  have hP_card : (lowCompVerts G C).card = 3 := by
    rw [hP_eq, Finset.card_insert_of_notMem (by simp [hne01, hne02]), Finset.card_pair hne12]
  have hx0_u : G.Adj x₀ u := (SimpleGraph.mem_neighborFinset G _ _).mp (by rw [hNx0]; simp)
  have hx0_x1 : G.Adj x₀ x₁ := (SimpleGraph.mem_neighborFinset G _ _).mp (by rw [hNx0]; simp)
  have hx1_x2 : G.Adj x₁ x₂ := (SimpleGraph.mem_neighborFinset G _ _).mp (by rw [hNx1]; simp)
  have hx2_v : G.Adj x₂ v := (SimpleGraph.mem_neighborFinset G _ _).mp (by rw [hNx2]; simp)
  have hNuv_props : ∀ y ∈ Nuv, y ≠ u ∧ y ≠ v ∧ y ∉ lowCompVerts G C ∧ (G.Adj u y ∨ G.Adj v y) := by
    intro y hy
    obtain ⟨huv_mem, hnot5⟩ := Finset.mem_sdiff.mp hy
    refine ⟨fun h => hnot5 (by rw [h]; simp), fun h => hnot5 (by rw [h]; simp),
      fun hP => by rw [hP_eq] at hP; simp only [Finset.mem_insert, Finset.mem_singleton] at hP
                   exact hnot5 (by simp only [Finset.mem_insert, Finset.mem_singleton]; tauto), ?_⟩
    rcases Finset.mem_union.mp huv_mem with h | h
    · exact Or.inl ((SimpleGraph.mem_neighborFinset G _ _).mp h)
    · exact Or.inr ((SimpleGraph.mem_neighborFinset G _ _).mp h)
  have hu_not_Nuv : u ∉ Nuv := fun h => (hNuv_props u h).1 rfl
  have hv_not_Nuv : v ∉ Nuv := fun h => (hNuv_props v h).2.1 rfl
  -- Define `G'` on `V' = {x // x ∉ P}`
  let V' := {x : Fin n // x ∉ lowCompVerts G C}
  let u' : V' := ⟨u, hu_not_P⟩
  let v' : V' := ⟨v, hv_not_P⟩
  let G' : SimpleGraph V' :=
    { Adj := fun a b => G.Adj a.1 b.1 ∨ (a.1 = u ∧ b.1 = v) ∨ (a.1 = v ∧ b.1 = u) ∨
        ((a.1 = u ∨ a.1 = v) ∧ b.1 ∈ Nuv) ∨ ((b.1 = u ∨ b.1 = v) ∧ a.1 ∈ Nuv)
      symm := ⟨fun a b h => by
        rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl h.symm
        · exact Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))
        · exact Or.inr (Or.inl ⟨h2, h1⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))⟩
      loopless := ⟨fun a h => by
        rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1 | h1, h2⟩ | ⟨h1 | h1, h2⟩
        · exact G.loopless.irrefl _ h
        · exact huv (h1.symm.trans h2)
        · exact huv (h2.symm.trans h1)
        · exact hu_not_Nuv (h1 ▸ h2)
        · exact hv_not_Nuv (h1 ▸ h2)
        · exact hu_not_Nuv (h1 ▸ h2)
        · exact hv_not_Nuv (h1 ▸ h2)⟩ }
  have hcard' : Fintype.card V' + 3 = n := by
    have h1 := Fintype.card_subtype_compl (p := fun x : Fin n => x ∈ lowCompVerts G C)
    have h2 : Fintype.card {x : Fin n // x ∈ lowCompVerts G C} = 3 := by rw [Fintype.card_coe]; exact hP_card
    have h3 : (lowCompVerts G C).card ≤ Fintype.card (Fin n) := Finset.card_le_univ _
    simp only [Fintype.card_fin] at h1 h3
    have h4 : Fintype.card {x : Fin n // ¬ x ∈ lowCompVerts G C} + 3 = n := by omega
    convert h4
  -- Degree lower bounds in `G'`
  have hdeg_u' : 3 ≤ G'.degree u' := by
    have hsub : insert v (Nuv) ⊆ (G'.neighborFinset u').map ⟨Subtype.val, Subtype.val_injective⟩ := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hzN
      · exact Finset.mem_map.mpr ⟨v', (SimpleGraph.mem_neighborFinset G' _ _).mpr
          (Or.inr (Or.inl ⟨rfl, rfl⟩)), rfl⟩
      · have hzP := (hNuv_props z hzN).2.2.1
        exact Finset.mem_map.mpr ⟨⟨z, hzP⟩, (SimpleGraph.mem_neighborFinset G' _ _).mpr
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, hzN⟩)))), rfl⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hv_not_Nuv, Finset.card_map,
      SimpleGraph.card_neighborFinset_eq_degree] at hc
    change 2 ≤ Nuv.card at hNuv_ge2
    omega
  have hdeg_v' : 3 ≤ G'.degree v' := by
    have hsub : insert u (Nuv) ⊆ (G'.neighborFinset v').map ⟨Subtype.val, Subtype.val_injective⟩ := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hzN
      · exact Finset.mem_map.mpr ⟨u', (SimpleGraph.mem_neighborFinset G' _ _).mpr
          (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), rfl⟩
      · have hzP := (hNuv_props z hzN).2.2.1
        exact Finset.mem_map.mpr ⟨⟨z, hzP⟩, (SimpleGraph.mem_neighborFinset G' _ _).mpr
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr rfl, hzN⟩)))), rfl⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hu_not_Nuv, Finset.card_map,
      SimpleGraph.card_neighborFinset_eq_degree] at hc
    change 2 ≤ Nuv.card at hNuv_ge2
    omega
  have hdeg_Nuv : ∀ y : V', y.1 ∈ Nuv → 3 ≤ G'.degree y := by
    intro y hyN
    obtain ⟨hyu, hyv, _, _⟩ := hNuv_props y.1 hyN
    have hsub : G.neighborFinset y.1 ⊆ (G'.neighborFinset y).map ⟨Subtype.val, Subtype.val_injective⟩ := by
      intro z hz
      have hyz : G.Adj y.1 z := (SimpleGraph.mem_neighborFinset G _ _).mp hz
      have hzP : z ∉ lowCompVerts G C := fun hP => by
        rcases hout z hP y.1 y.2 hyz.symm with h | h
        · exact hyu h
        · exact hyv h
      exact Finset.mem_map.mpr ⟨⟨z, hzP⟩, (SimpleGraph.mem_neighborFinset G' _ _).mpr (Or.inl hyz), rfl⟩
    have hu_in : u ∈ (G'.neighborFinset y).map ⟨Subtype.val, Subtype.val_injective⟩ :=
      Finset.mem_map.mpr ⟨u', (SimpleGraph.mem_neighborFinset G' _ _).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, hyN⟩)))), rfl⟩
    have hv_in : v ∈ (G'.neighborFinset y).map ⟨Subtype.val, Subtype.val_injective⟩ :=
      Finset.mem_map.mpr ⟨v', (SimpleGraph.mem_neighborFinset G' _ _).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inr rfl, hyN⟩)))), rfl⟩
    by_cases h3 : 3 ≤ G.degree y.1
    · have hc := Finset.card_le_card hsub
      rw [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree,
        SimpleGraph.card_neighborFinset_eq_degree] at hc
      omega
    · have hdy2 : G.degree y.1 = 2 := by have := hmin y.1; omega
      have hnot_both : ¬ (G.Adj u y.1 ∧ G.Adj v y.1) := fun ⟨hu, hv⟩ => by
        have hm : y.1 ∈ Finset.univ.filter (fun w : Fin n => G.degree w = 2 ∧ G.Adj u w ∧ G.Adj v w) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdy2, hu, hv⟩
        rw [hW_empty] at hm; exact Finset.notMem_empty _ hm
      by_cases huy : G.Adj u y.1
      · have hvy_not : ¬ G.Adj v y.1 := fun h => hnot_both ⟨huy, h⟩
        have hsub' : insert v (G.neighborFinset y.1) ⊆
            (G'.neighborFinset y).map ⟨Subtype.val, Subtype.val_injective⟩ :=
          Finset.insert_subset_iff.mpr ⟨hv_in, hsub⟩
        have hv_not : v ∉ G.neighborFinset y.1 := fun h =>
          hvy_not ((SimpleGraph.mem_neighborFinset G _ _).mp h).symm
        have hc := Finset.card_le_card hsub'
        rw [Finset.card_insert_of_notMem hv_not, Finset.card_map,
          SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at hc
        omega
      · have hsub' : insert u (G.neighborFinset y.1) ⊆
            (G'.neighborFinset y).map ⟨Subtype.val, Subtype.val_injective⟩ :=
          Finset.insert_subset_iff.mpr ⟨hu_in, hsub⟩
        have hu_not : u ∉ G.neighborFinset y.1 := fun h =>
          huy ((SimpleGraph.mem_neighborFinset G _ _).mp h).symm
        have hc := Finset.card_le_card hsub'
        rw [Finset.card_insert_of_notMem hu_not, Finset.card_map,
          SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at hc
        omega
  have hdeg_other : ∀ y : V', y.1 ≠ u → y.1 ≠ v → y.1 ∉ Nuv → G'.degree y = G.degree y.1 := by
    intro y hyu hyv hyN
    have hmap : (G'.neighborFinset y).map ⟨Subtype.val, Subtype.val_injective⟩ =
        G.neighborFinset y.1 := by
      ext z; rw [Finset.mem_map, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨q, hq, rfl⟩
        rcases (SimpleGraph.mem_neighborFinset G' y q).mp hq with hG | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1 | h1, _⟩ | ⟨_, h2⟩
        · exact hG
        · exact (hyu h1).elim
        · exact (hyv h1).elim
        · exact (hyu h1).elim
        · exact (hyv h1).elim
        · exact (hyN h2).elim
      · intro hyz
        have hzP : z ∉ lowCompVerts G C := fun hP => by
          rcases hout z hP y.1 y.2 hyz.symm with h | h
          · exact hyu h
          · exact hyv h
        exact ⟨⟨z, hzP⟩, (SimpleGraph.mem_neighborFinset G' y ⟨z, hzP⟩).mpr (Or.inl hyz), rfl⟩
    have hc := congrArg Finset.card hmap
    rw [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.card_neighborFinset_eq_degree] at hc
    exact hc
  have hmin' : ∀ y : V', 2 ≤ G'.degree y := by
    intro y
    by_cases hyu : y.1 = u
    · have : y = u' := Subtype.ext hyu; rw [this]; omega
    · by_cases hyv : y.1 = v
      · have : y = v' := Subtype.ext hyv; rw [this]; omega
      · by_cases hyN : y.1 ∈ Nuv
        · have := hdeg_Nuv y hyN; omega
        · rw [hdeg_other y hyu hyv hyN]; exact hmin y.1
  -- Connectivity of `G'`
  have hconn' : G'.Connected := by
    have : Nonempty V' := ⟨u'⟩
    let proj : Fin n → V' := fun z => if hz : z ∈ lowCompVerts G C then u' else ⟨z, hz⟩
    have hstep : ∀ {p₁ p₂ : Fin n}, G.Adj p₁ p₂ → G'.Reachable (proj p₁) (proj p₂) := by
      intro p₁ p₂ h12
      by_cases h1 : p₁ ∈ lowCompVerts G C
      · by_cases h2 : p₂ ∈ lowCompVerts G C
        · simp only [proj, dif_pos h1, dif_pos h2]; exact Reachable.refl _
        · simp only [proj, dif_pos h1, dif_neg h2]
          rcases hout p₁ h1 p₂ h2 h12 with hp2 | hp2
          · have : (⟨p₂, h2⟩ : V') = u' := Subtype.ext hp2; rw [this]
          · have : (⟨p₂, h2⟩ : V') = v' := Subtype.ext hp2; rw [this]
            exact Adj.reachable (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · by_cases h2 : p₂ ∈ lowCompVerts G C
        · simp only [proj, dif_neg h1, dif_pos h2]
          rcases hout p₂ h2 p₁ h1 h12.symm with hp1 | hp1
          · have : (⟨p₁, h1⟩ : V') = u' := Subtype.ext hp1; rw [this]
          · have : (⟨p₁, h1⟩ : V') = v' := Subtype.ext hp1; rw [this]
            exact Adj.reachable (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        · simp only [proj, dif_neg h1, dif_neg h2]; exact Adj.reachable (Or.inl h12)
    have hwalk : ∀ {p₁ p₂ : Fin n} (walk : G.Walk p₁ p₂), G'.Reachable (proj p₁) (proj p₂) := by
      intro p₁ p₂ walk
      induction walk with
      | nil => exact Reachable.refl _
      | cons hadj _ ih => exact (hstep hadj).trans ih
    refine SimpleGraph.Connected.mk fun a b => ?_
    obtain ⟨walk⟩ := hconn a.1 b.1
    simpa [proj, dif_neg a.2, dif_neg b.2] using hwalk walk
  -- Low component transfer via `lowComp_card_le_three_count_of_embed` with `B' = ∅`
  have hlow_outside : ∀ y : V', G'.degree y = 2 → y.1 ≠ u ∧ y.1 ≠ v ∧ y.1 ∉ Nuv := by
    intro y hydeg
    refine ⟨fun h => by have : y = u' := Subtype.ext h; rw [this] at hydeg; omega,
      fun h => by have : y = v' := Subtype.ext h; rw [this] at hydeg; omega,
      fun h => by have := hdeg_Nuv y h; omega⟩
  have ⟨_, hred', hhy_le⟩ := lowComp_card_le_three_count_of_embed (G' := G') hle3 C hP_card
    (∅ : Finset V') (fun _ ⟨_, _, h⟩ => (Finset.notMem_empty _ h).elim) Subtype.val
    (fun _ _ _ _ _ _ h => Subtype.ext h)
    (fun y hy _ => by
      obtain ⟨hyu, hyv, hyN⟩ := hlow_outside y hy
      rw [hdeg_other y hyu hyv hyN] at hy; exact hy)
    (fun y _ _ => y.2)
    (fun y z hy _ _ hyz => by
      obtain ⟨hyu, hyv, hyN⟩ := hlow_outside y hy
      refine ⟨Finset.notMem_empty _, ?_⟩
      rcases hyz with hG | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1 | h1, _⟩ | ⟨_, h2⟩
      · exact hG
      · exact (hyu h1).elim
      · exact (hyv h1).elim
      · exact (hyu h1).elim
      · exact (hyv h1).elim
      · exact (hyN h2).elim)
  -- TDS lifting: `totalDominationNumber G ≤ totalDominationNumber G' + 2`
  have htds' : totalDominationNumber G ≤ totalDominationNumber G' + 2 := by
    have hiso' : HasNoIsolated G' := hasNoIsolated_of_two_le_degree hmin'
    obtain ⟨D', hD'card, hD'tds⟩ := exists_totalDominationNumber_card_eq hiso'
    let D₀ : Finset (Fin n) := D'.map ⟨Subtype.val, Subtype.val_injective⟩
    have hD₀_card : D₀.card = D'.card := Finset.card_map _
    have hdom_non_Nuv : ∀ y : Fin n, y ∉ lowCompVerts G C → y ≠ u → y ≠ v → y ∉ Nuv →
        ∃ d ∈ D₀, G.Adj d y := by
      intro y hyP hyu hyv hyN
      obtain ⟨d, hdD', hd_adj⟩ := hD'tds ⟨y, hyP⟩
      have hGdy : G.Adj d.1 y := by
        rcases hd_adj with hG | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1 | h1, _⟩
        · exact hG
        · exact (hyv h2).elim
        · exact (hyu h2).elim
        · exact (hyN h2).elim
        · exact (hyu h1).elim
        · exact (hyv h1).elim
      exact ⟨d.1, Finset.mem_map.mpr ⟨d, hdD', rfl⟩, hGdy⟩
    have hdom_out_both : ∀ y : Fin n, y ∉ lowCompVerts G C → y ≠ u → y ≠ v →
        ∀ D : Finset (Fin n), D₀ ⊆ D → u ∈ D → v ∈ D → ∃ d ∈ D, G.Adj d y := by
      intro y hyP hyu hyv D hsub huD hvD
      by_cases hyN : y ∈ Nuv
      · rcases (hNuv_props y hyN).2.2.2 with huy | hvy
        · exact ⟨u, huD, huy⟩
        · exact ⟨v, hvD, hvy⟩
      · obtain ⟨d, hdD₀, hdy⟩ := hdom_non_Nuv y hyP hyu hyv hyN
        exact ⟨d, hsub hdD₀, hdy⟩
    have hdom_u_mem : ∀ d : V', G'.Adj d u' → d.1 ≠ v → d.1 ∈ Nuv := by
      intro d hdu' hdv'
      have hdu_ne : d.1 ≠ u := fun h => G'.loopless.irrefl u' ((Subtype.ext h : d = u') ▸ hdu')
      rcases hdu' with hG | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
      · refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ ((SimpleGraph.mem_neighborFinset G _ _).mpr hG.symm), ?_⟩
        intro h5; simp only [Finset.mem_insert, Finset.mem_singleton] at h5
        rcases h5 with h | h | h | h | h
        · exact hdu_ne h
        · exact hdv' h
        · exact d.2 (by rw [h, hP_eq]; simp)
        · exact d.2 (by rw [h, hP_eq]; simp)
        · exact d.2 (by rw [h, hP_eq]; simp)
      · exact (huv h2).elim
      · exact (hdv' h1).elim
      · exact (hu_not_Nuv h2).elim
      · exact h2
    have hdom_v_mem : ∀ d : V', G'.Adj d v' → d.1 ≠ u → d.1 ∈ Nuv := by
      intro d hdv' hdu'
      have hdv_ne : d.1 ≠ v := fun h => G'.loopless.irrefl v' ((Subtype.ext h : d = v') ▸ hdv')
      rcases hdv' with hG | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
      · refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ ((SimpleGraph.mem_neighborFinset G _ _).mpr hG.symm), ?_⟩
        intro h5; simp only [Finset.mem_insert, Finset.mem_singleton] at h5
        rcases h5 with h | h | h | h | h
        · exact hdu' h
        · exact hdv_ne h
        · exact d.2 (by rw [h, hP_eq]; simp)
        · exact d.2 (by rw [h, hP_eq]; simp)
        · exact d.2 (by rw [h, hP_eq]; simp)
      · exact (hdu' h1).elim
      · exact (huv h2.symm).elim
      · exact (hv_not_Nuv h2).elim
      · exact h2
    by_cases huD : u ∈ D₀
    · by_cases hvD : v ∈ D₀
      · -- Case 1: `u ∈ D₀, v ∈ D₀`: `D = D₀ ∪ {x₀, x₂}`
        let D := D₀ ∪ {x₀, x₂}
        have hDtds : IsTotalDominatingSet G D := by
          intro z
          by_cases hzP : z ∈ lowCompVerts G C
          · rw [hP_eq] at hzP; simp only [Finset.mem_insert, Finset.mem_singleton] at hzP
            rcases hzP with h | h | h <;> subst z
            · exact ⟨u, Finset.mem_union_left _ huD, hx0_u.symm⟩
            · exact ⟨x₀, Finset.mem_union_right _ (by simp), hx0_x1⟩
            · exact ⟨v, Finset.mem_union_left _ hvD, hx2_v.symm⟩
          · by_cases hzu : z = u
            · subst z; exact ⟨x₀, Finset.mem_union_right _ (by simp), hx0_u⟩
            · by_cases hzv : z = v
              · subst z; exact ⟨x₂, Finset.mem_union_right _ (by simp), hx2_v⟩
              · exact hdom_out_both z hzP hzu hzv D Finset.subset_union_left
                  (Finset.mem_union_left _ huD) (Finset.mem_union_left _ hvD)
        have hle := totalDominationNumber_le hDtds
        have hDc : D.card ≤ D₀.card + 2 :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_le_two _)
        omega
      · -- Case 2: `u ∈ D₀, v ∉ D₀`
        obtain ⟨a, haD', ha_adj⟩ := hD'tds u'
        have hav_ne : a.1 ≠ v := fun h => hvD (Finset.mem_map.mpr ⟨a, haD', h⟩)
        have haN : a.1 ∈ Nuv := hdom_u_mem a ha_adj hav_ne
        have haD₀ : a.1 ∈ D₀ := Finset.mem_map.mpr ⟨a, haD', rfl⟩
        rcases (hNuv_props a.1 haN).2.2.2 with hau | hav
        · let D := D₀ ∪ {v, x₂}
          have hDtds : IsTotalDominatingSet G D := by
            intro z
            by_cases hzP : z ∈ lowCompVerts G C
            · rw [hP_eq] at hzP; simp only [Finset.mem_insert, Finset.mem_singleton] at hzP
              rcases hzP with h | h | h <;> subst z
              · exact ⟨u, Finset.mem_union_left _ huD, hx0_u.symm⟩
              · exact ⟨x₂, Finset.mem_union_right _ (by simp), hx1_x2.symm⟩
              · exact ⟨v, Finset.mem_union_right _ (by simp), hx2_v.symm⟩
            · by_cases hzu : z = u
              · subst z; exact ⟨a.1, Finset.mem_union_left _ haD₀, hau.symm⟩
              · by_cases hzv : z = v
                · subst z; exact ⟨x₂, Finset.mem_union_right _ (by simp), hx2_v⟩
                · exact hdom_out_both z hzP hzu hzv D Finset.subset_union_left
                    (Finset.mem_union_left _ huD) (Finset.mem_union_right _ (by simp))
          have hle := totalDominationNumber_le hDtds
          have hDc : D.card ≤ D₀.card + 2 :=
            (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_le_two _)
          omega
        · let D := D₀ ∪ {v, x₀}
          have hDtds : IsTotalDominatingSet G D := by
            intro z
            by_cases hzP : z ∈ lowCompVerts G C
            · rw [hP_eq] at hzP; simp only [Finset.mem_insert, Finset.mem_singleton] at hzP
              rcases hzP with h | h | h <;> subst z
              · exact ⟨u, Finset.mem_union_left _ huD, hx0_u.symm⟩
              · exact ⟨x₀, Finset.mem_union_right _ (by simp), hx0_x1⟩
              · exact ⟨v, Finset.mem_union_right _ (by simp), hx2_v.symm⟩
            · by_cases hzu : z = u
              · subst z; exact ⟨x₀, Finset.mem_union_right _ (by simp), hx0_u⟩
              · by_cases hzv : z = v
                · subst z; exact ⟨a.1, Finset.mem_union_left _ haD₀, hav.symm⟩
                · exact hdom_out_both z hzP hzu hzv D Finset.subset_union_left
                    (Finset.mem_union_left _ huD) (Finset.mem_union_right _ (by simp))
          have hle := totalDominationNumber_le hDtds
          have hDc : D.card ≤ D₀.card + 2 :=
            (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_le_two _)
          omega
    · by_cases hvD : v ∈ D₀
      · -- Case 3: `u ∉ D₀, v ∈ D₀`
        obtain ⟨a, haD', ha_adj⟩ := hD'tds v'
        have hau_ne : a.1 ≠ u := fun h => huD (Finset.mem_map.mpr ⟨a, haD', h⟩)
        have haN : a.1 ∈ Nuv := hdom_v_mem a ha_adj hau_ne
        have haD₀ : a.1 ∈ D₀ := Finset.mem_map.mpr ⟨a, haD', rfl⟩
        rcases (hNuv_props a.1 haN).2.2.2 with hau | hav
        · let D := D₀ ∪ {u, x₂}
          have hDtds : IsTotalDominatingSet G D := by
            intro z
            by_cases hzP : z ∈ lowCompVerts G C
            · rw [hP_eq] at hzP; simp only [Finset.mem_insert, Finset.mem_singleton] at hzP
              rcases hzP with h | h | h <;> subst z
              · exact ⟨u, Finset.mem_union_right _ (by simp), hx0_u.symm⟩
              · exact ⟨x₂, Finset.mem_union_right _ (by simp), hx1_x2.symm⟩
              · exact ⟨v, Finset.mem_union_left _ hvD, hx2_v.symm⟩
            · by_cases hzu : z = u
              · subst z; exact ⟨a.1, Finset.mem_union_left _ haD₀, hau.symm⟩
              · by_cases hzv : z = v
                · subst z; exact ⟨x₂, Finset.mem_union_right _ (by simp), hx2_v⟩
                · exact hdom_out_both z hzP hzu hzv D Finset.subset_union_left
                    (Finset.mem_union_right _ (by simp)) (Finset.mem_union_left _ hvD)
          have hle := totalDominationNumber_le hDtds
          have hDc : D.card ≤ D₀.card + 2 :=
            (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_le_two _)
          omega
        · let D := D₀ ∪ {u, x₀}
          have hDtds : IsTotalDominatingSet G D := by
            intro z
            by_cases hzP : z ∈ lowCompVerts G C
            · rw [hP_eq] at hzP; simp only [Finset.mem_insert, Finset.mem_singleton] at hzP
              rcases hzP with h | h | h <;> subst z
              · exact ⟨u, Finset.mem_union_right _ (by simp), hx0_u.symm⟩
              · exact ⟨x₀, Finset.mem_union_right _ (by simp), hx0_x1⟩
              · exact ⟨v, Finset.mem_union_left _ hvD, hx2_v.symm⟩
            · by_cases hzu : z = u
              · subst z; exact ⟨x₀, Finset.mem_union_right _ (by simp), hx0_u⟩
              · by_cases hzv : z = v
                · subst z; exact ⟨a.1, Finset.mem_union_left _ haD₀, hav.symm⟩
                · exact hdom_out_both z hzP hzu hzv D Finset.subset_union_left
                    (Finset.mem_union_right _ (by simp)) (Finset.mem_union_left _ hvD)
          have hle := totalDominationNumber_le hDtds
          have hDc : D.card ≤ D₀.card + 2 :=
            (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_le_two _)
          omega
      · -- Case 4: `u ∉ D₀, v ∉ D₀`
        have hdom_out_neither : ∀ y : Fin n, y ∉ lowCompVerts G C → y ≠ u → y ≠ v →
            ∃ d ∈ D₀, G.Adj d y := by
          intro y hyP hyu hyv
          obtain ⟨d, hdD', hd_adj⟩ := hD'tds ⟨y, hyP⟩
          have hdu_ne : d.1 ≠ u := fun h => huD (Finset.mem_map.mpr ⟨d, hdD', h⟩)
          have hdv_ne : d.1 ≠ v := fun h => hvD (Finset.mem_map.mpr ⟨d, hdD', h⟩)
          have hGdy : G.Adj d.1 y := by
            rcases hd_adj with hG | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1 | h1, _⟩ | ⟨h1 | h1, _⟩
            · exact hG
            · exact (hdu_ne h1).elim
            · exact (hdv_ne h1).elim
            · exact (hdu_ne h1).elim
            · exact (hdv_ne h1).elim
            · exact (hyu h1).elim
            · exact (hyv h1).elim
          exact ⟨d.1, Finset.mem_map.mpr ⟨d, hdD', rfl⟩, hGdy⟩
        obtain ⟨a, haD', ha_adj⟩ := hD'tds u'
        have hav_ne : a.1 ≠ v := fun h => hvD (Finset.mem_map.mpr ⟨a, haD', h⟩)
        have haN : a.1 ∈ Nuv := hdom_u_mem a ha_adj hav_ne
        have haD₀ : a.1 ∈ D₀ := Finset.mem_map.mpr ⟨a, haD', rfl⟩
        rcases (hNuv_props a.1 haN).2.2.2 with hau | hav
        · let D := D₀ ∪ {x₁, x₂}
          have hDtds : IsTotalDominatingSet G D := by
            intro z
            by_cases hzP : z ∈ lowCompVerts G C
            · rw [hP_eq] at hzP; simp only [Finset.mem_insert, Finset.mem_singleton] at hzP
              rcases hzP with h | h | h <;> subst z
              · exact ⟨x₁, Finset.mem_union_right _ (by simp), hx0_x1.symm⟩
              · exact ⟨x₂, Finset.mem_union_right _ (by simp), hx1_x2.symm⟩
              · exact ⟨x₁, Finset.mem_union_right _ (by simp), hx1_x2⟩
            · by_cases hzu : z = u
              · subst z; exact ⟨a.1, Finset.mem_union_left _ haD₀, hau.symm⟩
              · by_cases hzv : z = v
                · subst z; exact ⟨x₂, Finset.mem_union_right _ (by simp), hx2_v⟩
                · obtain ⟨d, hdD₀, hdz⟩ := hdom_out_neither z hzP hzu hzv
                  exact ⟨d, Finset.mem_union_left _ hdD₀, hdz⟩
          have hle := totalDominationNumber_le hDtds
          have hDc : D.card ≤ D₀.card + 2 :=
            (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_le_two _)
          omega
        · let D := D₀ ∪ {x₀, x₁}
          have hDtds : IsTotalDominatingSet G D := by
            intro z
            by_cases hzP : z ∈ lowCompVerts G C
            · rw [hP_eq] at hzP; simp only [Finset.mem_insert, Finset.mem_singleton] at hzP
              rcases hzP with h | h | h <;> subst z
              · exact ⟨x₁, Finset.mem_union_right _ (by simp), hx0_x1.symm⟩
              · exact ⟨x₀, Finset.mem_union_right _ (by simp), hx0_x1⟩
              · exact ⟨x₁, Finset.mem_union_right _ (by simp), hx1_x2⟩
            · by_cases hzu : z = u
              · subst z; exact ⟨x₀, Finset.mem_union_right _ (by simp), hx0_u⟩
              · by_cases hzv : z = v
                · subst z; exact ⟨a.1, Finset.mem_union_left _ haD₀, hav.symm⟩
                · obtain ⟨d, hdD₀, hdz⟩ := hdom_out_neither z hzP hzu hzv
                  exact ⟨d, Finset.mem_union_left _ hdD₀, hdz⟩
          have hle := totalDominationNumber_le hDtds
          have hDc : D.card ≤ D₀.card + 2 :=
            (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_le_two _)
          omega
  -- Transport `G'` to `Fin m`
  let m := Fintype.card V'
  let eW : V' ≃ Fin m := Fintype.equivFin V'
  let H := graphTransport G' eW
  let iso : G' ≃g H := graphTransportIso G' eW
  refine ⟨m, H, inferInstance, hcard', connected_of_iso iso hconn',
    fun y => by
      calc 2 ≤ G'.degree (iso.symm y) := hmin' (iso.symm y)
        _ = _ := by convert iso.symm.degree_eq y,
    ⟨iso u', by
      calc 3 ≤ G'.degree u' := hdeg_u'
        _ = _ := by convert (iso.degree_eq u').symm⟩,
    (isReducedLow_iso iso).mp hred',
    by rw [← totalDominationNumber_iso iso]; exact htds',
    by rw [← hyChargedCount_iso iso]; exact hhy_le⟩

/-- **Henning–Yeo Final Case (`W = ∅`, `N_{uv}.card ≤ 1`):**
Forces `N_{uv} = {w}` with `G.Adj u v`, `G.Adj u w`, `G.Adj v w`, and `3 ≤ G.degree w`.
Deleting `P = {x₀, x₁, x₂}` yields a reduced graph `H` on `Fin (n - 3)` with
`hyChargedCount H + 1 ≤ hyChargedCount G` and
`totalDominationNumber G ≤ totalDominationNumber H + 2`. -/
private lemma final_nuv_le_one {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hconn : G.Connected) (hmin : ∀ v : Fin n, 2 ≤ G.degree v)
    (hle3 : ∀ Q : (lowSubgraph G).ConnectedComponent, (lowCompVerts G Q).card ≤ 3)
    (C : (lowSubgraph G).ConnectedComponent)
    {u v x₀ x₁ x₂ : Fin n}
    (huv : u ≠ v) (hdu : 3 ≤ G.degree u) (hdv : 3 ≤ G.degree v)
    (hP_eq : lowCompVerts G C = {x₀, x₁, x₂})
    (hu_not_P : u ∉ lowCompVerts G C) (hv_not_P : v ∉ lowCompVerts G C)
    (hne01 : x₀ ≠ x₁) (hne02 : x₀ ≠ x₂) (hne12 : x₁ ≠ x₂)
    (hNx0 : G.neighborFinset x₀ = {u, x₁})
    (hNx1 : G.neighborFinset x₁ = {x₀, x₂})
    (hNx2 : G.neighborFinset x₂ = {x₁, v})
    (hout : ∀ z ∈ lowCompVerts G C, ∀ y ∉ lowCompVerts G C, G.Adj z y → y = u ∨ y = v)
    (hW_empty : (Finset.univ.filter fun w : Fin n => G.degree w = 2 ∧ G.Adj u w ∧ G.Adj v w) = ∅)
    (hNuv_le1 : ((G.neighborFinset u ∪ G.neighborFinset v) \ ({u, v, x₀, x₁, x₂} : Finset (Fin n))).card ≤ 1) :
    ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (_ : DecidableRel H.Adj),
      m + 3 = n ∧ H.Connected ∧ (∀ y : Fin m, 2 ≤ H.degree y) ∧ (∃ y : Fin m, 3 ≤ H.degree y) ∧
      IsReducedLow H ∧
      totalDominationNumber G ≤ totalDominationNumber H + 2 ∧
      hyChargedCount H + 1 ≤ hyChargedCount G := by
  classical
  let Nuv : Finset (Fin n) := (G.neighborFinset u ∪ G.neighborFinset v) \ ({u, v, x₀, x₁, x₂} : Finset (Fin n))
  have hP_card : (lowCompVerts G C).card = 3 := by
    rw [hP_eq, Finset.card_insert_of_notMem (by simp [hne01, hne02]), Finset.card_pair hne12]
  have hx0_u : G.Adj x₀ u := (SimpleGraph.mem_neighborFinset G _ _).mp (by rw [hNx0]; simp)
  have hx0_x1 : G.Adj x₀ x₁ := (SimpleGraph.mem_neighborFinset G _ _).mp (by rw [hNx0]; simp)
  have hx1_x2 : G.Adj x₁ x₂ := (SimpleGraph.mem_neighborFinset G _ _).mp (by rw [hNx1]; simp)
  have hx2_v : G.Adj x₂ v := (SimpleGraph.mem_neighborFinset G _ _).mp (by rw [hNx2]; simp)
  -- `u` has at most 2 neighbors in `{u, v, x₀, x₁, x₂}` (namely `{x₀, v}`), so `Nuv` must be nonempty!
  have hNu_sub : G.neighborFinset u ⊆ {x₀, v} ∪ Nuv := by
    intro z hz
    have huz : G.Adj u z := (SimpleGraph.mem_neighborFinset G _ _).mp hz
    by_cases hz5 : z ∈ ({u, v, x₀, x₁, x₂} : Finset (Fin n))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hz5
      rcases hz5 with h | h | h | h | h
      · rw [h] at huz; exact (G.loopless.irrefl _ huz).elim
      · rw [h]; exact Finset.mem_union_left _ (by simp)
      · rw [h]; exact Finset.mem_union_left _ (by simp)
      · rw [h] at huz
        have hm : u ∈ G.neighborFinset x₁ := (SimpleGraph.mem_neighborFinset G _ _).mpr huz.symm
        rw [hNx1] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h' | h' <;> exact (hu_not_P (by rw [h', hP_eq]; simp)).elim
      · rw [h] at huz
        have hm : u ∈ G.neighborFinset x₂ := (SimpleGraph.mem_neighborFinset G _ _).mpr huz.symm
        rw [hNx2] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h' | h'
        · exact (hu_not_P (by rw [h', hP_eq]; simp)).elim
        · exact (huv h').elim
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hz, hz5⟩)
  have hNv_sub : G.neighborFinset v ⊆ {x₂, u} ∪ Nuv := by
    intro z hz
    have hvz : G.Adj v z := (SimpleGraph.mem_neighborFinset G _ _).mp hz
    by_cases hz5 : z ∈ ({u, v, x₀, x₁, x₂} : Finset (Fin n))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hz5
      rcases hz5 with h | h | h | h | h
      · rw [h]; exact Finset.mem_union_left _ (by simp)
      · rw [h] at hvz; exact (G.loopless.irrefl _ hvz).elim
      · rw [h] at hvz
        have hm : v ∈ G.neighborFinset x₀ := (SimpleGraph.mem_neighborFinset G _ _).mpr hvz.symm
        rw [hNx0] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h' | h'
        · exact (huv h'.symm).elim
        · exact (hv_not_P (by rw [h', hP_eq]; simp)).elim
      · rw [h] at hvz
        have hm : v ∈ G.neighborFinset x₁ := (SimpleGraph.mem_neighborFinset G _ _).mpr hvz.symm
        rw [hNx1] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h' | h' <;> exact (hv_not_P (by rw [h', hP_eq]; simp)).elim
      · rw [h]; exact Finset.mem_union_left _ (by simp)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hz, hz5⟩)
  have hNuv_card1 : Nuv.card = 1 := by
    have hc := (Finset.card_le_card hNu_sub).trans (Finset.card_union_le _ _)
    have c2 := Finset.card_le_two (a := x₀) (b := v)
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hc
    change Nuv.card ≤ 1 at hNuv_le1
    omega
  obtain ⟨w, hNuv_eq⟩ := Finset.card_eq_one.mp hNuv_card1
  have hwNuv : w ∈ Nuv := by rw [hNuv_eq]; simp
  have hw_not5 : w ∉ ({u, v, x₀, x₁, x₂} : Finset (Fin n)) := (Finset.mem_sdiff.mp hwNuv).2
  have hw_notP : w ∉ lowCompVerts G C := fun hP => by
    rw [hP_eq] at hP; simp only [Finset.mem_insert, Finset.mem_singleton] at hP
    exact hw_not5 (by rcases hP with h | h | h <;> simp [h])
  have hwu : w ≠ u := fun h => hw_not5 (by rw [h]; simp)
  have hwv : w ≠ v := fun h => hw_not5 (by rw [h]; simp)
  have hNu_eq : G.neighborFinset u = {x₀, v, w} := by
    have hsub : G.neighborFinset u ⊆ {x₀, v, w} := by
      intro z hz
      have hm := hNu_sub hz
      rw [hNuv_eq] at hm; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm ⊢
      rcases hm with (h | h) | h <;> simp [h]
    have hcard_le : ({x₀, v, w} : Finset (Fin n)).card ≤ 3 := by
      have c1 := Finset.card_insert_le x₀ ({v, w} : Finset (Fin n))
      have c2 := Finset.card_le_two (a := v) (b := w)
      omega
    exact Finset.eq_of_subset_of_card_le hsub (by rw [SimpleGraph.card_neighborFinset_eq_degree]; omega)
  have hNv_eq : G.neighborFinset v = {x₂, u, w} := by
    have hsub : G.neighborFinset v ⊆ {x₂, u, w} := by
      intro z hz
      have hm := hNv_sub hz
      rw [hNuv_eq] at hm; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm ⊢
      rcases hm with (h | h) | h <;> simp [h]
    have hcard_le : ({x₂, u, w} : Finset (Fin n)).card ≤ 3 := by
      have c1 := Finset.card_insert_le x₂ ({u, w} : Finset (Fin n))
      have c2 := Finset.card_le_two (a := u) (b := w)
      omega
    exact Finset.eq_of_subset_of_card_le hsub (by rw [SimpleGraph.card_neighborFinset_eq_degree]; omega)
  have huv_adj : G.Adj u v := (SimpleGraph.mem_neighborFinset G _ _).mp (by rw [hNu_eq]; simp)
  have huw_adj : G.Adj u w := (SimpleGraph.mem_neighborFinset G _ _).mp (by rw [hNu_eq]; simp)
  have hvw_adj : G.Adj v w := (SimpleGraph.mem_neighborFinset G _ _).mp (by rw [hNv_eq]; simp)
  have hdw3 : 3 ≤ G.degree w := by
    have := hmin w
    by_contra hlt
    have hdw2 : G.degree w = 2 := by omega
    have hm : w ∈ Finset.univ.filter (fun q : Fin n => G.degree q = 2 ∧ G.Adj u q ∧ G.Adj v q) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdw2, huw_adj, hvw_adj⟩
    rw [hW_empty] at hm; exact Finset.notMem_empty _ hm
  -- Delete `P = {x₀, x₁, x₂}`: `G' = G.induce {x | x ∉ P}`
  let V' := {x : Fin n // x ∉ lowCompVerts G C}
  let G' : SimpleGraph V' := G.induce {x : Fin n | x ∉ lowCompVerts G C}
  let u' : V' := ⟨u, hu_not_P⟩
  let v' : V' := ⟨v, hv_not_P⟩
  let w' : V' := ⟨w, hw_notP⟩
  have hcard' : Fintype.card V' + 3 = n := by
    have h1 := Fintype.card_subtype_compl (p := fun x : Fin n => x ∈ lowCompVerts G C)
    have h2 : Fintype.card {x : Fin n // x ∈ lowCompVerts G C} = 3 := by rw [Fintype.card_coe]; exact hP_card
    have h3 : (lowCompVerts G C).card ≤ Fintype.card (Fin n) := Finset.card_le_univ _
    simp only [Fintype.card_fin] at h1 h3
    have h4 : Fintype.card {x : Fin n // ¬ x ∈ lowCompVerts G C} + 3 = n := by omega
    convert h4
  have hNu' : G'.neighborFinset u' = {v', w'} := by
    ext y; rw [SimpleGraph.mem_neighborFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro huy
      have hm : y.1 ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G _ _).mpr huy
      rw [hNu_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h
      · exact (y.2 (by rw [h, hP_eq]; simp)).elim
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h)
    · rintro (rfl | rfl)
      · exact huv_adj
      · exact huw_adj
  have hNv' : G'.neighborFinset v' = {u', w'} := by
    ext y; rw [SimpleGraph.mem_neighborFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hvy
      have hm : y.1 ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G _ _).mpr hvy
      rw [hNv_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h
      · exact (y.2 (by rw [h, hP_eq]; simp)).elim
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h)
    · rintro (rfl | rfl)
      · exact huv_adj.symm
      · exact hvw_adj
  have hdeg_u' : G'.degree u' = 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hNu',
      Finset.card_pair (fun h => hwv (congrArg Subtype.val h).symm)]
  have hdeg_v' : G'.degree v' = 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hNv',
      Finset.card_pair (fun h => hwu (congrArg Subtype.val h).symm)]
  have hdeg_other : ∀ y : V', y.1 ≠ u → y.1 ≠ v → G'.degree y = G.degree y.1 := by
    intro y hyu hyv
    have hmap : (G'.neighborFinset y).map ⟨Subtype.val, Subtype.val_injective⟩ =
        G.neighborFinset y.1 := by
      ext z; rw [Finset.mem_map, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨q, hq, rfl⟩; exact (SimpleGraph.mem_neighborFinset G' y q).mp hq
      · intro hyz
        have hzP : z ∉ lowCompVerts G C := fun hP => by
          rcases hout z hP y.1 y.2 hyz.symm with h | h
          · exact hyu h
          · exact hyv h
        exact ⟨⟨z, hzP⟩, (SimpleGraph.mem_neighborFinset G' y ⟨z, hzP⟩).mpr hyz, rfl⟩
    have hc := congrArg Finset.card hmap
    rw [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.card_neighborFinset_eq_degree] at hc
    exact hc
  have hdeg_w' : 3 ≤ G'.degree w' := by
    rw [hdeg_other w' hwu hwv]; exact hdw3
  have hmin' : ∀ y : V', 2 ≤ G'.degree y := by
    intro y
    by_cases hyu : y.1 = u
    · have : y = u' := Subtype.ext hyu; rw [this, hdeg_u']
    · by_cases hyv : y.1 = v
      · have : y = v' := Subtype.ext hyv; rw [this, hdeg_v']
      · rw [hdeg_other y hyu hyv]; exact hmin y.1
  -- Connectivity of `G'`
  have hconn' : G'.Connected := by
    have : Nonempty V' := ⟨u'⟩
    let proj : Fin n → V' := fun z => if hz : z ∈ lowCompVerts G C then u' else ⟨z, hz⟩
    have hstep : ∀ {p₁ p₂ : Fin n}, G.Adj p₁ p₂ → G'.Reachable (proj p₁) (proj p₂) := by
      intro p₁ p₂ h12
      by_cases h1 : p₁ ∈ lowCompVerts G C
      · by_cases h2 : p₂ ∈ lowCompVerts G C
        · simp only [proj, dif_pos h1, dif_pos h2]; exact Reachable.refl _
        · simp only [proj, dif_pos h1, dif_neg h2]
          rcases hout p₁ h1 p₂ h2 h12 with hp2 | hp2
          · have : (⟨p₂, h2⟩ : V') = u' := Subtype.ext hp2; rw [this]
          · have : (⟨p₂, h2⟩ : V') = v' := Subtype.ext hp2; rw [this]
            exact Adj.reachable (show G'.Adj u' v' from huv_adj)
      · by_cases h2 : p₂ ∈ lowCompVerts G C
        · simp only [proj, dif_neg h1, dif_pos h2]
          rcases hout p₂ h2 p₁ h1 h12.symm with hp1 | hp1
          · have : (⟨p₁, h1⟩ : V') = u' := Subtype.ext hp1; rw [this]
          · have : (⟨p₁, h1⟩ : V') = v' := Subtype.ext hp1; rw [this]
            exact Adj.reachable (show G'.Adj v' u' from huv_adj.symm)
        · simp only [proj, dif_neg h1, dif_neg h2]; exact Adj.reachable h12
    have hwalk : ∀ {p₁ p₂ : Fin n} (walk : G.Walk p₁ p₂), G'.Reachable (proj p₁) (proj p₂) := by
      intro p₁ p₂ walk
      induction walk with
      | nil => exact Reachable.refl _
      | cons hadj _ ih => exact (hstep hadj).trans ih
    refine SimpleGraph.Connected.mk fun a b => ?_
    obtain ⟨walk⟩ := hconn a.1 b.1
    simpa [proj, dif_neg a.2, dif_neg b.2] using hwalk walk
  -- Low component transfer via `lowComp_card_le_three_count_of_embed` with `B' = {u', v'}`
  let B' : Finset V' := {u', v'}
  have hB'_small : ∀ Q' : (lowSubgraph G').ConnectedComponent,
      (∃ y ∈ lowCompVerts G' Q', y ∈ B') → (lowCompVerts G' Q').card ≤ 2 := by
    rintro Q' ⟨y₀, hy₀Q', hy₀B'⟩
    have hsub : lowCompVerts G' Q' ⊆ {u', v'} := by
      intro z hz
      obtain ⟨hzdeg, hzc⟩ := (mem_lowCompVerts G' Q' z).mp hz
      have hy₀deg : G'.degree y₀ = 2 := lowCompVerts_degree_eq_two hy₀Q'
      have hr : (lowSubgraph G').Reachable ⟨y₀, hy₀deg⟩ ⟨z, hzdeg⟩ :=
        SimpleGraph.ConnectedComponent.exact (((mem_lowCompVerts G' Q' _).mp hy₀Q').2.trans hzc.symm)
      obtain ⟨wk⟩ := hr
      suffices ∀ {p₁ p₂ : {q : V' | G'.degree q = 2}} (walk : (lowSubgraph G').Walk p₁ p₂),
          (p₁.1 = u' ∨ p₁.1 = v') → p₂.1 ∈ ({u', v'} : Finset V') by
        simp only [B', Finset.mem_insert, Finset.mem_singleton] at hy₀B'
        exact this wk hy₀B'
      intro p₁ p₂ walk
      induction walk with
      | nil => intro hp; rcases hp with h | h <;> simp [h]
      | @cons a₁ a₂ _ h12 _ ih =>
        intro ha1; apply ih
        have hbadj : G'.Adj a₁.1 a₂.1 := h12
        have ha2deg : G'.degree a₂.1 = 2 := a₂.2
        rcases ha1 with h1 | h2
        · rw [h1] at hbadj
          have hm : a₂.1 ∈ G'.neighborFinset u' := (SimpleGraph.mem_neighborFinset G' _ _).mpr hbadj
          rw [hNu'] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h' | h'
          · exact Or.inr h'
          · exfalso; rw [h'] at ha2deg; omega
        · rw [h2] at hbadj
          have hm : a₂.1 ∈ G'.neighborFinset v' := (SimpleGraph.mem_neighborFinset G' _ _).mpr hbadj
          rw [hNv'] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h' | h'
          · exact Or.inl h'
          · exfalso; rw [h'] at ha2deg; omega
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have ⟨_, hred', hhy_le⟩ := lowComp_card_le_three_count_of_embed hle3 C hP_card B' hB'_small Subtype.val
    (fun _ _ _ _ _ _ h => Subtype.ext h)
    (fun y hy hyB => by
      have hyu : y.1 ≠ u := fun h => hyB (by rw [(Subtype.ext h : y = u')]; simp [B'])
      have hyv : y.1 ≠ v := fun h => hyB (by rw [(Subtype.ext h : y = v')]; simp [B'])
      rw [hdeg_other y hyu hyv] at hy; exact hy)
    (fun y _ _ => y.2)
    (fun y z hy hyB _ hyz => by
      have hznotB : z ∉ B' := fun hzB => by
        simp only [B', Finset.mem_insert, Finset.mem_singleton] at hzB
        rcases hzB with rfl | rfl
        · have hm : y ∈ G'.neighborFinset u' := (SimpleGraph.mem_neighborFinset G' _ _).mpr hyz.symm
          rw [hNu'] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl
          · exact hyB (by simp [B'])
          · omega
        · have hm : y ∈ G'.neighborFinset v' := (SimpleGraph.mem_neighborFinset G' _ _).mpr hyz.symm
          rw [hNv'] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl
          · exact hyB (by simp [B'])
          · omega
      exact ⟨hznotB, hyz⟩)
  -- TDS lifting: `D = D₀ ∪ {x₀, x₁}` gives `totalDominationNumber G ≤ totalDominationNumber G' + 2`
  have htds' : totalDominationNumber G ≤ totalDominationNumber G' + 2 := by
    have hiso' : HasNoIsolated G' := hasNoIsolated_of_two_le_degree hmin'
    obtain ⟨D', hD'card, hD'tds⟩ := exists_totalDominationNumber_card_eq hiso'
    let D₀ : Finset (Fin n) := D'.map ⟨Subtype.val, Subtype.val_injective⟩
    let D : Finset (Fin n) := D₀ ∪ {x₀, x₁}
    have hDtds : IsTotalDominatingSet G D := by
      intro z
      by_cases hzP : z ∈ lowCompVerts G C
      · rw [hP_eq] at hzP; simp only [Finset.mem_insert, Finset.mem_singleton] at hzP
        rcases hzP with h | h | h <;> subst z
        · exact ⟨x₁, Finset.mem_union_right _ (by simp), hx0_x1.symm⟩
        · exact ⟨x₀, Finset.mem_union_right _ (by simp), hx0_x1⟩
        · exact ⟨x₁, Finset.mem_union_right _ (by simp), hx1_x2⟩
      · obtain ⟨d, hdD', hd_adj⟩ := hD'tds ⟨z, hzP⟩
        exact ⟨d.1, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨d, hdD', rfl⟩), hd_adj⟩
    have hle := totalDominationNumber_le hDtds
    have hDc : D.card ≤ D'.card + 2 := by
      calc D.card ≤ D₀.card + ({x₀, x₁} : Finset (Fin n)).card := Finset.card_union_le _ _
        _ ≤ D'.card + 2 := by rw [Finset.card_map]; have := Finset.card_le_two (a := x₀) (b := x₁); omega
    omega
  -- Transport `G'` to `Fin m`
  let m := Fintype.card V'
  let eW : V' ≃ Fin m := Fintype.equivFin V'
  let H := graphTransport G' eW
  let iso : G' ≃g H := graphTransportIso G' eW
  refine ⟨m, H, inferInstance, hcard', connected_of_iso iso hconn',
    fun y => by
      calc 2 ≤ G'.degree (iso.symm y) := hmin' (iso.symm y)
        _ = _ := by convert iso.symm.degree_eq y,
    ⟨iso w', by
      calc 3 ≤ G'.degree w' := hdeg_w'
        _ = _ := by convert (iso.degree_eq w').symm⟩,
    (isReducedLow_iso iso).mp hred',
    by rw [← totalDominationNumber_iso iso]; exact htds',
    by rw [← hyChargedCount_iso iso]; exact hhy_le⟩

end Observations


/-! ## 6. Main Henning–Yeo Theorems and Lifting / Componentwise Corollaries -/

section MainTheorems

set_option maxHeartbeats 600000 in
/-- Core finite-vertex induction for Henning–Yeo Theorem 2 on reduced connected graphs
with `δ ≥ 2, Δ ≥ 3`, parameterized by Lam–Wei Theorem 1 (`hLW`). -/
private lemma henning_yeo_reduced_fin_of_lam_wei
    (hLW : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (∀ v : Fin n, 2 ≤ G.degree v) →
      (∀ v : Fin n, G.degree v = 2 →
        ∀ u w : Fin n, G.Adj v u → G.Adj v w → G.degree u = 2 → G.degree w = 2 → u = w) →
      2 * totalDominationNumber G ≤ n) :
    ∀ (k n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      hyChargedCount G = k →
      G.Connected → (∀ v : Fin n, 2 ≤ G.degree v) → (∃ v : Fin n, 3 ≤ G.degree v) →
      IsReducedLow G →
      2 * totalDominationNumber G ≤ n + hyChargedCount G := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ihk =>
    intro n
    induction n using Nat.strong_induction_on with
    | h n ihn =>
      classical
      intro G _ hk hconn hmin hhigh hred
      by_cases hk0 : k = 0
      · -- Base case: `hyChargedCount G = 0` in a reduced graph ⇒ no low triple ⇒ apply `hLW`
        have hzero : hyChargedCount G = 0 := hk.trans hk0
        have hno := no_low_triple_of_reduced_of_hyChargedCount_zero hred hzero
        have hbd := hLW n G hmin hno
        omega
      · -- First check for a `P₄` low component (Observation 4)
        by_cases h4 : ∃ C : (lowSubgraph G).ConnectedComponent, (lowCompVerts G C).card = 4
        · obtain ⟨C, hC4⟩ := h4
          rcases (hred C).2.2 hC4 with hext1 | ⟨u, hu_ext, v, hv_ext, huv_adj⟩
          · -- Observation 4(b): `P₄` with single exterior neighbor `v`
            obtain ⟨v, hext⟩ := Finset.card_eq_one.mp hext1
            obtain ⟨m, H, _, hm, hHconn, hHmin, hHhigh, hHred, hHtds, hHhy⟩ :=
              obs4b_same_end hconn hmin hhigh hred C hC4 hext
            have hHbd := ihk (hyChargedCount H) (by omega) m H rfl hHconn hHmin hHhigh hHred
            omega
          · -- Observation 4(a): `P₄` with distinct adjacent exterior neighbors `u, v`
            have huv_ne : u ≠ v := fun h => G.loopless.irrefl _ (h ▸ huv_adj)
            obtain ⟨_, p, u₀, v₀, _, hp_mem, _, hu₀_hi, hv₀_hi, hext₀, _, hge2⟩ :=
              lowComp_is_path hconn hmin hhigh C
            have hext : lowCompExtNeighbors G C = {u, v} := by
              have hsub : ({u, v} : Finset (Fin n)) ⊆ lowCompExtNeighbors G C := by
                intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl <;> assumption
              have hle2 : (lowCompExtNeighbors G C).card ≤ 2 := by
                rw [hext₀]; exact Finset.card_le_two
              exact (Finset.eq_of_subset_of_card_le hsub
                (by rw [Finset.card_pair huv_ne]; exact hle2)).symm
            by_cases hhigh' : ∃ y : {x : Fin n // x ∉ lowCompVerts G C},
                3 ≤ (G.induce {x : Fin n | x ∉ lowCompVerts G C}).degree y
            · -- Subcase 4(a)(ii): `G - P` still has a vertex of degree `≥ 3`
              obtain ⟨m, t, H, _, hmt, hHconn, hHmin, hHhigh, hHred, hHtds, hHhy⟩ :=
                obs4a_high hconn hmin hhigh hred C hC4 huv_ne huv_adj hext hhigh'
              have hHbd : 2 * totalDominationNumber H ≤ m + hyChargedCount H := by
                rcases lt_or_eq_of_le (show hyChargedCount H ≤ k by omega) with hlt | heq
                · exact ihk (hyChargedCount H) hlt m H rfl hHconn hHmin hHhigh hHred
                · exact ihn m (by omega) H heq hHconn hHmin hHhigh hHred
              omega
            · -- Subcase 4(a)(i): `G - P` is 2-regular (a cycle)
              have hreg : ∀ y : {x : Fin n // x ∉ lowCompVerts G C},
                  (G.induce {x : Fin n | x ∉ lowCompVerts G C}).degree y = 2 := by
                have hle2_all : ∀ y : {x : Fin n // x ∉ lowCompVerts G C},
                    (G.induce {x : Fin n | x ∉ lowCompVerts G C}).degree y ≤ 2 := by
                  intro y; by_contra hgt
                  exact hhigh' ⟨y, by omega⟩
                have hge2_all : ∀ y : {x : Fin n // x ∉ lowCompVerts G C},
                    2 ≤ (G.induce {x : Fin n | x ∉ lowCompVerts G C}).degree y := by
                  have hge2' := hge2 (by omega)
                  have hu₀v₀_ne : u₀ ≠ v₀ := by
                    intro h; rw [h, Finset.pair_eq_singleton] at hext₀
                    have hc := congrArg Finset.card (hext.symm.trans hext₀)
                    rw [Finset.card_pair huv_ne, Finset.card_singleton] at hc; omega
                  have hu₀_notP : u₀ ∉ lowCompVerts G C := fun h => by
                    have := lowCompVerts_degree_eq_two h; unfold IsHigh at hu₀_hi; omega
                  have hv₀_notP : v₀ ∉ lowCompVerts G C := fun h => by
                    have := lowCompVerts_degree_eq_two h; unfold IsHigh at hv₀_hi; omega
                  let x₀ := p ⟨0, by omega⟩
                  let x₁ := p ⟨1, by omega⟩
                  let x₂ := p ⟨2, by omega⟩
                  let x₃ := p ⟨3, by omega⟩
                  have hNx0 : G.neighborFinset x₀ = {u₀, x₁} := hge2'.1
                  have hNx1 : G.neighborFinset x₁ = {x₀, x₂} := by
                    simpa [x₀, x₁, x₂] using hge2'.2.2 1 (by omega) (by omega)
                  have hNx2 : G.neighborFinset x₂ = {x₁, x₃} := by
                    simpa [x₁, x₂, x₃] using hge2'.2.2 2 (by omega) (by omega)
                  have hNx3 : G.neighborFinset x₃ = {x₂, v₀} := by
                    have h := hge2'.2.1
                    have h1 : (⟨(lowCompVerts G C).card - 1, by omega⟩ : Fin (lowCompVerts G C).card) =
                        ⟨3, by omega⟩ := Fin.ext (by dsimp; omega)
                    have h2 : (⟨(lowCompVerts G C).card - 2, by omega⟩ : Fin (lowCompVerts G C).card) =
                        ⟨2, by omega⟩ := Fin.ext (by dsimp; omega)
                    rw [h1, h2] at h; exact h
                  have hP_eq : lowCompVerts G C = {x₀, x₁, x₂, x₃} := by
                    ext z; rw [hp_mem]; simp only [Finset.mem_insert, Finset.mem_singleton]
                    constructor
                    · rintro ⟨⟨i, hi⟩, rfl⟩
                      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
                      · exact Or.inl rfl
                      · exact Or.inr (Or.inl rfl)
                      · exact Or.inr (Or.inr (Or.inl rfl))
                      · exact Or.inr (Or.inr (Or.inr rfl))
                    · rintro (rfl | rfl | rfl | rfl)
                      · exact ⟨⟨0, by omega⟩, rfl⟩
                      · exact ⟨⟨1, by omega⟩, rfl⟩
                      · exact ⟨⟨2, by omega⟩, rfl⟩
                      · exact ⟨⟨3, by omega⟩, rfl⟩
                  intro y
                  by_cases hyu₀ : y.1 = u₀
                  · have hsub : (G.neighborFinset u₀).erase x₀ ⊆
                        ((G.induce {x : Fin n | x ∉ lowCompVerts G C}).neighborFinset y).map
                          ⟨Subtype.val, Subtype.val_injective⟩ := by
                      intro z hz
                      obtain ⟨hzx₀, hzu₀⟩ := Finset.mem_erase.mp hz
                      have hu₀z : G.Adj u₀ z := (SimpleGraph.mem_neighborFinset G _ _).mp hzu₀
                      have hzP : z ∉ lowCompVerts G C := fun hP => by
                        rw [hP_eq] at hP; simp only [Finset.mem_insert, Finset.mem_singleton] at hP
                        rcases hP with rfl | rfl | rfl | rfl
                        · exact hzx₀ rfl
                        · have hm : u₀ ∈ G.neighborFinset x₁ := (SimpleGraph.mem_neighborFinset G _ _).mpr hu₀z.symm
                          rw [hNx1] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                          rcases hm with h | h <;> exact hu₀_notP (by rw [h, hP_eq]; simp)
                        · have hm : u₀ ∈ G.neighborFinset x₂ := (SimpleGraph.mem_neighborFinset G _ _).mpr hu₀z.symm
                          rw [hNx2] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                          rcases hm with h | h <;> exact hu₀_notP (by rw [h, hP_eq]; simp)
                        · have hm : u₀ ∈ G.neighborFinset x₃ := (SimpleGraph.mem_neighborFinset G _ _).mpr hu₀z.symm
                          rw [hNx3] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                          rcases hm with h | h
                          · exact hu₀_notP (by rw [h, hP_eq]; simp)
                          · exact hu₀v₀_ne h
                      exact Finset.mem_map.mpr ⟨⟨z, hzP⟩,
                        (SimpleGraph.mem_neighborFinset _ y ⟨z, hzP⟩).mpr (by change G.Adj y.1 z; rw [hyu₀]; exact hu₀z), rfl⟩
                    have hc := Finset.card_le_card hsub
                    rw [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree] at hc
                    have hx₀_mem : x₀ ∈ G.neighborFinset u₀ :=
                      (SimpleGraph.mem_neighborFinset G _ _).mpr
                        ((SimpleGraph.mem_neighborFinset G _ _).mp (by rw [hNx0]; simp)).symm
                    have hce := Finset.card_erase_add_one hx₀_mem
                    rw [SimpleGraph.card_neighborFinset_eq_degree] at hce
                    unfold IsHigh at hu₀_hi; omega
                  · by_cases hyv₀ : y.1 = v₀
                    · have hsub : (G.neighborFinset v₀).erase x₃ ⊆
                          ((G.induce {x : Fin n | x ∉ lowCompVerts G C}).neighborFinset y).map
                            ⟨Subtype.val, Subtype.val_injective⟩ := by
                        intro z hz
                        obtain ⟨hzx₃, hzv₀⟩ := Finset.mem_erase.mp hz
                        have hv₀z : G.Adj v₀ z := (SimpleGraph.mem_neighborFinset G _ _).mp hzv₀
                        have hzP : z ∉ lowCompVerts G C := fun hP => by
                          rw [hP_eq] at hP; simp only [Finset.mem_insert, Finset.mem_singleton] at hP
                          rcases hP with rfl | rfl | rfl | rfl
                          · have hm : v₀ ∈ G.neighborFinset x₀ := (SimpleGraph.mem_neighborFinset G _ _).mpr hv₀z.symm
                            rw [hNx0] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                            rcases hm with h | h
                            · exact hu₀v₀_ne h.symm
                            · exact hv₀_notP (by rw [h, hP_eq]; simp)
                          · have hm : v₀ ∈ G.neighborFinset x₁ := (SimpleGraph.mem_neighborFinset G _ _).mpr hv₀z.symm
                            rw [hNx1] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                            rcases hm with h | h <;> exact hv₀_notP (by rw [h, hP_eq]; simp)
                          · have hm : v₀ ∈ G.neighborFinset x₂ := (SimpleGraph.mem_neighborFinset G _ _).mpr hv₀z.symm
                            rw [hNx2] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                            rcases hm with h | h <;> exact hv₀_notP (by rw [h, hP_eq]; simp)
                          · exact hzx₃ rfl
                        exact Finset.mem_map.mpr ⟨⟨z, hzP⟩,
                          (SimpleGraph.mem_neighborFinset _ y ⟨z, hzP⟩).mpr (by change G.Adj y.1 z; rw [hyv₀]; exact hv₀z), rfl⟩
                      have hc := Finset.card_le_card hsub
                      rw [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree] at hc
                      have hx₃_mem : x₃ ∈ G.neighborFinset v₀ :=
                        (SimpleGraph.mem_neighborFinset G _ _).mpr
                          ((SimpleGraph.mem_neighborFinset G _ _).mp (by rw [hNx3]; simp)).symm
                      have hce := Finset.card_erase_add_one hx₃_mem
                      rw [SimpleGraph.card_neighborFinset_eq_degree] at hce
                      unfold IsHigh at hv₀_hi; omega
                    · have hsub : G.neighborFinset y.1 ⊆
                          ((G.induce {x : Fin n | x ∉ lowCompVerts G C}).neighborFinset y).map
                            ⟨Subtype.val, Subtype.val_injective⟩ := by
                        intro z hz
                        have hyz : G.Adj y.1 z := (SimpleGraph.mem_neighborFinset G _ _).mp hz
                        have hzP : z ∉ lowCompVerts G C := fun hP => by
                          have hyhi : 3 ≤ G.degree y.1 := by
                            have hymin := hmin y.1
                            by_contra hlt
                            have hydeg : G.degree y.1 = 2 := by omega
                            have hzdeg : G.degree z = 2 := lowCompVerts_degree_eq_two hP
                            have hreach : (lowSubgraph G).Reachable ⟨z, hzdeg⟩ ⟨y.1, hydeg⟩ :=
                              Adj.reachable (show (lowSubgraph G).Adj ⟨z, hzdeg⟩ ⟨y.1, hydeg⟩ from hyz.symm)
                            have hcomp := SimpleGraph.ConnectedComponent.eq.mpr hreach
                            exact y.2 ((mem_lowCompVerts G C y.1).mpr
                              ⟨hydeg, hcomp.symm.trans ((mem_lowCompVerts G C z).mp hP).2⟩)
                          have hymem : y.1 ∈ lowCompExtNeighbors G C :=
                            (mem_lowCompExtNeighbors G C y.1).mpr ⟨hyhi, z, hP, hyz.symm⟩
                          rw [hext₀] at hymem; simp only [Finset.mem_insert, Finset.mem_singleton] at hymem
                          rcases hymem with h | h
                          · exact hyu₀ h
                          · exact hyv₀ h
                        exact Finset.mem_map.mpr ⟨⟨z, hzP⟩,
                          (SimpleGraph.mem_neighborFinset _ y ⟨z, hzP⟩).mpr hyz, rfl⟩
                      have hc := Finset.card_le_card hsub
                      rw [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree,
                        SimpleGraph.card_neighborFinset_eq_degree] at hc
                      exact (hmin y.1).trans hc
                intro y; have := hle2_all y; have := hge2_all y; omega
              have hres := obs4a_cycle hconn hmin hhigh hred C hC4 huv_ne huv_adj hext hreg
              simpa only [Fintype.card_fin] using hres
        · -- Next check for a `P₅` low component (Observation 5)
          by_cases h5 : ∃ C : (lowSubgraph G).ConnectedComponent, (lowCompVerts G C).card = 5
          · obtain ⟨C, hC5⟩ := h5
            have hext1 : (lowCompExtNeighbors G C).card = 1 := (hred C).2.1 hC5
            obtain ⟨v, hext⟩ := Finset.card_eq_one.mp hext1
            obtain ⟨m, H, _, hm, hHconn, hHmin, hHhigh, hHred, hHtds, hHhy⟩ :=
              obs5_p5 hconn hmin hhigh hred C hC5 hext
            have hHbd := ihk (hyChargedCount H) (by omega) m H rfl hHconn hHmin hHhigh hHred
            omega
          · -- All low components have order `≤ 3`, and `hyChargedCount G > 0` ⇒ some `P₃` component `C`
            push Not at h4 h5
            have hle3 : ∀ Q : (lowSubgraph G).ConnectedComponent, (lowCompVerts G Q).card ≤ 3 :=
              card_le_three_of_reduced_no_p0_p1 hred h4 h5
            have hC_ex : ∃ C : (lowSubgraph G).ConnectedComponent, (lowCompVerts G C).card = 3 := by
              have hpos : 0 < hyChargedCount G := by omega
              rw [hyChargedCount_eq_card_filter] at hpos
              obtain ⟨C, hCmem⟩ := Finset.card_pos.mp hpos
              have hCch : IsChargedLowComp G C := (Finset.mem_filter.mp hCmem).2
              exact ⟨C, (isChargedLowComp_iff_card_eq_three (hle3 C)).mp hCch⟩
            obtain ⟨C, hC3⟩ := hC_ex
            obtain ⟨_, _, u₀, v₀, _, _, _, _, _, hext₀, _, _⟩ := lowComp_is_path hconn hmin hhigh C
            by_cases hext1 : (lowCompExtNeighbors G C).card = 1
            · -- Observation 6: `P₃` with single exterior neighbor `v`
              obtain ⟨v, hext⟩ := Finset.card_eq_one.mp hext1
              obtain ⟨m, H, _, hm, hHconn, hHmin, hHhigh, hHred, hHtds, hHhy⟩ :=
                obs6_p3_same_end hconn hmin hhigh hle3 C hC3 hext
              have hHbd := ihk (hyChargedCount H) (by omega) m H rfl hHconn hHmin hHhigh hHred
              omega
            · -- `P₃` with two distinct exterior neighbors `u, v` (Observations 7, 8, Final)
              have hext2 : (lowCompExtNeighbors G C).card = 2 := by
                have hpos : 0 < (lowCompExtNeighbors G C).card :=
                  Finset.card_pos.mpr ⟨u₀, by rw [hext₀]; simp⟩
                have hle2 : (lowCompExtNeighbors G C).card ≤ 2 := by
                  rw [hext₀]; exact Finset.card_le_two
                omega
              obtain ⟨u, v, x₀, x₁, x₂, huv, hdu, hdv, hP_eq, _, hu_not_P, hv_not_P,
                hne01, hne02, hne12, hNx0, hNx1, hNx2, hout⟩ :=
                p3_decomp hconn hmin hhigh C hC3 hext2
              let W : Finset (Fin n) :=
                Finset.univ.filter fun q => G.degree q = 2 ∧ G.Adj u q ∧ G.Adj v q
              let Nuv : Finset (Fin n) :=
                (G.neighborFinset u ∪ G.neighborFinset v) \ (W ∪ {u, v, x₀, x₁, x₂})
              by_cases hW_ne : W.Nonempty
              · -- Observation 7: `W ≠ ∅`
                by_cases hNuv_ne : Nuv.Nonempty
                · by_cases hW_ge2 : 2 ≤ W.card
                  · -- Observation 7(b): `|W| ≥ 2` and `N_{uv} ≠ ∅`
                    obtain ⟨m, H, _, hm, hHconn, hHmin, hHhigh, hHred, hHtds, hHhy⟩ :=
                      obs7b_w_ge_two hconn hmin hle3 C huv hdu hdv hP_eq hu_not_P hv_not_P
                        hne01 hne02 hne12 hNx0 hNx1 hNx2 hout hW_ge2 hNuv_ne
                    have hHbd := ihn m (by omega) H (by omega) hHconn hHmin hHhigh hHred
                    omega
                  · -- Observation 7(c): `|W| = 1`, `W = {w}`
                    have hW1 : W.card = 1 := by
                      have := Finset.card_pos.mpr hW_ne; omega
                    obtain ⟨w, hW_eq⟩ := Finset.card_eq_one.mp hW1
                    have hNuv_eq_w : Nuv = (G.neighborFinset u ∪ G.neighborFinset v) \
                        ({w, u, v, x₀, x₁, x₂} : Finset (Fin n)) := by
                      dsimp only [Nuv]; rw [hW_eq, Finset.singleton_union]
                    have hNuv_ne_w : ((G.neighborFinset u ∪ G.neighborFinset v) \
                        ({w, u, v, x₀, x₁, x₂} : Finset (Fin n))).Nonempty := by
                      rwa [← hNuv_eq_w]
                    by_cases hNstar : ∃ yStar ∈ (G.neighborFinset u ∪ G.neighborFinset v) \
                        ({w, u, v, x₀, x₁, x₂} : Finset (Fin n)), G.Adj u yStar ∧ G.Adj v yStar
                    · -- Observation 7(c)(ii): `N^* ≠ ∅`
                      obtain ⟨yStar, hyStar_mem, hyStar_u, hyStar_v⟩ := hNstar
                      have hyStar_notR := (Finset.mem_sdiff.mp hyStar_mem).2
                      obtain ⟨m, H, _, hm, hHconn, hHmin, hHhigh, hHred, hHtds, hHhy⟩ :=
                        obs7c_nstar_nonempty hconn hmin hle3 C huv hdu hdv hP_eq hu_not_P hv_not_P
                          hne01 hne02 hne12 hNx0 hNx1 hNx2 hout hW_eq hyStar_notR hyStar_u hyStar_v
                      have hHbd := ihk (hyChargedCount H) (by omega) m H rfl hHconn hHmin hHhigh hHred
                      omega
                    · -- Observation 7(c)(i): `N^* = ∅`
                      push Not at hNstar
                      have hNstar_empty : ∀ y ∈ (G.neighborFinset u ∪ G.neighborFinset v) \
                          ({w, u, v, x₀, x₁, x₂} : Finset (Fin n)), ¬ (G.Adj u y ∧ G.Adj v y) :=
                        fun y hy ⟨h1, h2⟩ => hNstar y hy h1 h2
                      obtain ⟨m, H, _, hm, hHconn, hHmin, hHhigh, hHred, hHtds, hHhy⟩ :=
                        obs7c_nstar_empty hconn hmin hle3 C huv hdu hdv hP_eq hu_not_P hv_not_P
                          hne01 hne02 hne12 hNx0 hNx1 hNx2 hout hW_eq hNuv_ne_w hNstar_empty
                      have hHbd := ihk (hyChargedCount H) (by omega) m H rfl hHconn hHmin hHhigh hHred
                      omega
                · -- Observation 7(a): `W ≠ ∅` and `N_{uv} = ∅`
                  have hNuv_empty : Nuv = ∅ := Finset.not_nonempty_iff_eq_empty.mp hNuv_ne
                  exact obs7a_nuv_empty hconn hmin C huv hdu hdv hP_eq hu_not_P hv_not_P
                    hne01 hne02 hne12 hNx0 hNx1 hNx2 hout hW_ne hNuv_empty
              · -- `W = ∅`: Observation 8 (`|N_{uv}| ≥ 2`) or Final Case (`|N_{uv}| ≤ 1`)
                have hW_empty : W = ∅ := Finset.not_nonempty_iff_eq_empty.mp hW_ne
                by_cases hNuv_ge2 : 2 ≤ ((G.neighborFinset u ∪ G.neighborFinset v) \
                    ({u, v, x₀, x₁, x₂} : Finset (Fin n))).card
                · -- Observation 8
                  obtain ⟨m, H, _, hm, hHconn, hHmin, hHhigh, hHred, hHtds, hHhy⟩ :=
                    obs8_nuv_ge_two hconn hmin hle3 C huv hdu hdv hP_eq hu_not_P hv_not_P
                      hne01 hne02 hne12 hNx0 hNx1 hNx2 hout hW_empty hNuv_ge2
                  have hHbd := ihk (hyChargedCount H) (by omega) m H rfl hHconn hHmin hHhigh hHred
                  omega
                · -- Final case (`|N_{uv}| ≤ 1`)
                  have hNuv_le1 : ((G.neighborFinset u ∪ G.neighborFinset v) \
                      ({u, v, x₀, x₁, x₂} : Finset (Fin n))).card ≤ 1 := by omega
                  obtain ⟨m, H, _, hm, hHconn, hHmin, hHhigh, hHred, hHtds, hHhy⟩ :=
                    final_nuv_le_one hconn hmin hle3 C huv hdu hdv hP_eq hu_not_P hv_not_P
                      hne01 hne02 hne12 hNx0 hNx1 hNx2 hout hW_empty hNuv_le1
                  have hHbd := ihk (hyChargedCount H) (by omega) m H rfl hHconn hHmin hHhigh hHred
                  omega

/-- Lift a reduced-graph Henning–Yeo bound from `Fin n` to arbitrary finite vertex types. -/
theorem hy_bound_reduced_of_fin
    (hHY : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      H.Connected → (∀ v : Fin n, 2 ≤ H.degree v) → (∃ v : Fin n, 3 ≤ H.degree v) →
      IsReducedLow H →
      2 * totalDominationNumber H ≤ n + hyChargedCount H)
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hmin : ∀ v : V, 2 ≤ G.degree v)
    (hhigh : ∃ v : V, 3 ≤ G.degree v) (hred : IsReducedLow G) :
    2 * totalDominationNumber G ≤ Fintype.card V + hyChargedCount G := by
  classical
  let n := Fintype.card V
  let e : V ≃ Fin n := Fintype.equivFin V
  let H : SimpleGraph (Fin n) := graphTransport G e
  let iso : G ≃g H := graphTransportIso G e
  have hHconn : H.Connected := connected_of_iso iso hconn
  have hHmin : ∀ v : Fin n, 2 ≤ H.degree v := fun v => by
    have h1 : H.degree v = G.degree (iso.symm v) := (iso.symm.degree_eq v).symm
    have h2 := hmin (iso.symm v); omega
  have hHhigh : ∃ v : Fin n, 3 ≤ H.degree v := by
    obtain ⟨v, hv⟩ := hhigh
    exact ⟨iso v, by have h1 : H.degree (iso v) = G.degree v := iso.degree_eq v; omega⟩
  have hHred : IsReducedLow H := (isReducedLow_iso iso).mp hred
  have hbound := hHY n H hHconn hHmin hHhigh hHred
  rw [← totalDominationNumber_iso iso, ← hyChargedCount_iso iso] at hbound
  exact hbound

/-- Lift an unconditional `hyChargedCountAllZero` bound from `Fin n` to arbitrary finite vertex types. -/
theorem hy_bound_all_zero_of_fin
    (hHY : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      H.Connected → (∀ v : Fin n, 2 ≤ H.degree v) → (∃ v : Fin n, 3 ≤ H.degree v) →
      2 * totalDominationNumber H ≤ n + hyChargedCountAllZero H)
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hmin : ∀ v : V, 2 ≤ G.degree v)
    (hhigh : ∃ v : V, 3 ≤ G.degree v) :
    2 * totalDominationNumber G ≤ Fintype.card V + hyChargedCountAllZero G := by
  classical
  let n := Fintype.card V
  let e : V ≃ Fin n := Fintype.equivFin V
  let H : SimpleGraph (Fin n) := graphTransport G e
  let iso : G ≃g H := graphTransportIso G e
  have hHconn : H.Connected := connected_of_iso iso hconn
  have hHmin : ∀ v : Fin n, 2 ≤ H.degree v := fun v => by
    have h1 : H.degree v = G.degree (iso.symm v) := (iso.symm.degree_eq v).symm
    have h2 := hmin (iso.symm v); omega
  have hHhigh : ∃ v : Fin n, 3 ≤ H.degree v := by
    obtain ⟨v, hv⟩ := hhigh
    exact ⟨iso v, by have h1 : H.degree (iso v) = G.degree v := iso.degree_eq v; omega⟩
  have hbound := hHY n H hHconn hHmin hHhigh
  rw [← totalDominationNumber_iso iso, ← hyChargedCountAllZero_iso iso] at hbound
  exact hbound

/-- **Henning–Yeo Theorem 2 for reduced graphs (parameterized by Lam–Wei Theorem 1):**
For every connected reduced graph `G` with `δ(G) ≥ 2` and `Δ(G) ≥ 3`,
`2 * totalDominationNumber G ≤ Fintype.card V + hyChargedCount G`. -/
theorem henning_yeo_reduced_of_lam_wei
    (hLW : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (∀ v : Fin n, 2 ≤ G.degree v) →
      (∀ v : Fin n, G.degree v = 2 →
        ∀ u w : Fin n, G.Adj v u → G.Adj v w → G.degree u = 2 → G.degree w = 2 → u = w) →
      2 * totalDominationNumber G ≤ n)
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected)
    (hmin : ∀ v : V, 2 ≤ G.degree v)
    (hhigh : ∃ v : V, 3 ≤ G.degree v)
    (hred : IsReducedLow G) :
    2 * totalDominationNumber G ≤ Fintype.card V + hyChargedCount G :=
  hy_bound_reduced_of_fin
    (fun n H _ hHc hHm hHh hHr =>
      henning_yeo_reduced_fin_of_lam_wei hLW (hyChargedCount H) n H rfl hHc hHm hHh hHr)
    G hconn hmin hhigh hred

/-- **Henning–Yeo Theorem 2 when all low components have order `≤ 3`:**
Immediate corollary of `henning_yeo_reduced_of_lam_wei` via `isReducedLow_of_card_le_three`. -/
theorem henning_yeo_of_lam_wei_of_card_le_three
    (hLW : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (∀ v : Fin n, 2 ≤ G.degree v) →
      (∀ v : Fin n, G.degree v = 2 →
        ∀ u w : Fin n, G.Adj v u → G.Adj v w → G.degree u = 2 → G.degree w = 2 → u = w) →
      2 * totalDominationNumber G ≤ n)
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected)
    (hmin : ∀ v : V, 2 ≤ G.degree v)
    (hhigh : ∃ v : V, 3 ≤ G.degree v)
    (hle3 : ∀ C : (lowSubgraph G).ConnectedComponent, (lowCompVerts G C).card ≤ 3) :
    2 * totalDominationNumber G ≤ Fintype.card V + hyChargedCount G :=
  henning_yeo_reduced_of_lam_wei hLW G hconn hmin hhigh (isReducedLow_of_card_le_three hle3)

/-- **Unconditional Henning–Yeo bound for ALL connected graphs with `δ ≥ 2, Δ ≥ 3`:**
Charging all `|C| ≡ 0 (mod 4)` low components (`hyChargedCountAllZero G`) avoids the
unreduced `Theta555` failure and holds unconditionally via `reduce_all_zero` and
`henning_yeo_reduced_fin_of_lam_wei`. -/
theorem henning_yeo_all_zero_of_lam_wei
    (hLW : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (∀ v : Fin n, 2 ≤ G.degree v) →
      (∀ v : Fin n, G.degree v = 2 →
        ∀ u w : Fin n, G.Adj v u → G.Adj v w → G.degree u = 2 → G.degree w = 2 → u = w) →
      2 * totalDominationNumber G ≤ n)
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected)
    (hmin : ∀ v : V, 2 ≤ G.degree v)
    (hhigh : ∃ v : V, 3 ≤ G.degree v) :
    2 * totalDominationNumber G ≤ Fintype.card V + hyChargedCountAllZero G := by
  refine hy_bound_all_zero_of_fin ?_ G hconn hmin hhigh
  intro n H _ hHc hHm hHh
  obtain ⟨m, t, K, _, hmt, hKc, hKm, hKh, hKred, hKtds, hKhy⟩ :=
    reduce_all_zero n H hHc hHm hHh
  have hKbd := henning_yeo_reduced_fin_of_lam_wei hLW (hyChargedCount K) m K rfl hKc hKm hKh hKred
  omega

/-- Reduction of `IsReducedLow` to each connected component `G.induce c.supp`. -/
lemma isReducedLow_induce_component {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hred : IsReducedLow G) (c : G.ConnectedComponent) [Fintype c.supp] :
    IsReducedLow (G.induce c.supp) := by
  classical
  let mapLow : lowSubgraph (G.induce c.supp) →g lowSubgraph G :=
    { toFun := fun x => ⟨x.1.1, show G.degree x.1.1 = 2 by
        have h1 := degree_induce_component_eq c x.1
        have hx : (G.induce c.supp).degree x.1 = 2 := x.2
        omega⟩
      map_rel' := fun h => h }
  let liftComp (C : (lowSubgraph (G.induce c.supp)).ConnectedComponent) :
      (lowSubgraph G).ConnectedComponent :=
    ConnectedComponent.map mapLow C
  intro C
  have hverts : lowCompVerts G (liftComp C) =
      (lowCompVerts (G.induce c.supp) C).map ⟨Subtype.val, Subtype.val_injective⟩ := by
    ext v
    rw [mem_lowCompVerts, Finset.mem_map]
    constructor
    · rintro ⟨hvdeg, hvcomp⟩
      obtain ⟨⟨⟨v₀, hv₀c⟩, hv₀deg⟩, hmem₀⟩ := C.nonempty_supp
      have hv₀degG : G.degree v₀ = 2 := by
        have h1 := degree_induce_component_eq c ⟨v₀, hv₀c⟩
        dsimp at h1
        have h2 : (G.induce c.supp).degree ⟨v₀, hv₀c⟩ = 2 := hv₀deg
        omega
      have hmk₀ : liftComp C = (lowSubgraph G).connectedComponentMk ⟨v₀, hv₀degG⟩ := by
        rw [← (SimpleGraph.ConnectedComponent.mem_supp_iff C _).mp hmem₀]
        rfl
      have hreach : (lowSubgraph G).Reachable ⟨v, hvdeg⟩ ⟨v₀, hv₀degG⟩ :=
        SimpleGraph.ConnectedComponent.exact (hvcomp.trans hmk₀)
      have hvc : v ∈ c.supp := by
        have hGreach : G.Reachable v v₀ := by
          obtain ⟨w⟩ := hreach
          exact ⟨w.map ⟨Subtype.val, fun h => h⟩⟩
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hv₀c ⊢
        rw [← hv₀c]
        exact SimpleGraph.ConnectedComponent.eq.mpr hGreach
      have hvdeg' : (G.induce c.supp).degree ⟨v, hvc⟩ = 2 := by
        rw [degree_induce_component_eq]; exact hvdeg
      refine ⟨⟨v, hvc⟩, (mem_lowCompVerts (G.induce c.supp) C ⟨v, hvc⟩).mpr ⟨hvdeg', ?_⟩, rfl⟩
      rw [← (SimpleGraph.ConnectedComponent.mem_supp_iff C _).mp hmem₀]
      apply SimpleGraph.ConnectedComponent.eq.mpr
      obtain ⟨w⟩ := hreach
      suffices ∀ {a b : {x : V | G.degree x = 2}}
          (q : (lowSubgraph G).Walk a b) (ha : a.1 ∈ c.supp) (hb : b.1 ∈ c.supp),
          (lowSubgraph (G.induce c.supp)).Reachable
            ⟨⟨a.1, ha⟩, show (G.induce c.supp).degree ⟨a.1, ha⟩ = 2 by
              rw [degree_induce_component_eq]; exact a.2⟩
            ⟨⟨b.1, hb⟩, show (G.induce c.supp).degree ⟨b.1, hb⟩ = 2 by
              rw [degree_induce_component_eq]; exact b.2⟩ by
        exact this w hvc hv₀c
      intro a b q
      induction q with
      | nil => intro ha hb; exact Reachable.refl _
      | @cons a' b' d' hadj _ ih =>
        intro ha hd
        have hb : b'.1 ∈ c.supp := by
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at ha ⊢
          rw [← ha]
          exact (SimpleGraph.ConnectedComponent.eq.mpr
            (Adj.reachable (show G.Adj a'.1 b'.1 from hadj))).symm
        exact (Adj.reachable (show (lowSubgraph (G.induce c.supp)).Adj
          ⟨⟨a'.1, ha⟩, show (G.induce c.supp).degree ⟨a'.1, ha⟩ = 2 by
            rw [degree_induce_component_eq]; exact a'.2⟩
          ⟨⟨b'.1, hb⟩, show (G.induce c.supp).degree ⟨b'.1, hb⟩ = 2 by
            rw [degree_induce_component_eq]; exact b'.2⟩ from hadj)).trans (ih hb hd)
    · rintro ⟨⟨x, hxc⟩, hxmem, rfl⟩
      obtain ⟨hxdeg, hxcomp⟩ := (mem_lowCompVerts (G.induce c.supp) C ⟨x, hxc⟩).mp hxmem
      have hxdegG : G.degree x = 2 := by
        have h1 := degree_induce_component_eq c ⟨x, hxc⟩
        dsimp at h1; omega
      refine ⟨hxdegG, ?_⟩
      rw [← hxcomp]; rfl
  have hext : lowCompExtNeighbors G (liftComp C) =
      (lowCompExtNeighbors (G.induce c.supp) C).map ⟨Subtype.val, Subtype.val_injective⟩ := by
    ext w
    rw [mem_lowCompExtNeighbors, Finset.mem_map, hverts]
    constructor
    · rintro ⟨hwhi, v, hv, hvw⟩
      obtain ⟨⟨v', hv'c⟩, hv'mem, rfl⟩ := Finset.mem_map.mp hv
      have hwc : w ∈ c.supp := by
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hv'c ⊢
        rw [← hv'c]
        exact (SimpleGraph.ConnectedComponent.eq.mpr hvw.reachable).symm
      refine ⟨⟨w, hwc⟩, (mem_lowCompExtNeighbors (G.induce c.supp) C ⟨w, hwc⟩).mpr ?_, rfl⟩
      refine ⟨by rw [degree_induce_component_eq]; exact hwhi, ⟨v', hv'c⟩, hv'mem, hvw⟩
    · rintro ⟨⟨w', hw'c⟩, hw'mem, rfl⟩
      obtain ⟨hwhi, v, hv, hvw⟩ := (mem_lowCompExtNeighbors (G.induce c.supp) C ⟨w', hw'c⟩).mp hw'mem
      refine ⟨by dsimp; rw [← degree_induce_component_eq c ⟨w', hw'c⟩]; exact hwhi,
        v.1, Finset.mem_map.mpr ⟨v, hv, rfl⟩, hvw⟩
  have hrc := hred (liftComp C)
  unfold IsReducedLowComp at hrc ⊢
  rw [hverts, hext, Finset.card_map, Finset.card_map] at hrc
  refine ⟨hrc.1, hrc.2.1, fun h4 => ?_⟩
  rcases hrc.2.2 h4 with h1 | ⟨u, hu, v, hv, huv⟩
  · exact Or.inl h1
  · obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
    exact Or.inr ⟨u', hu', v', hv', huv⟩

/-- `hyChargedCountAllZero G` equals the sum of `hyChargedCountAllZero (G.induce c.supp)`
over all connected components `c` of `G`. -/
lemma hyChargedCountAllZero_eq_sum_components {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    [∀ c : G.ConnectedComponent, Fintype c.supp] :
    hyChargedCountAllZero G =
      ∑ c ∈ componentFinset G, hyChargedCountAllZero (G.induce c.supp) := by
  classical
  let mapLow (c : G.ConnectedComponent) :
      lowSubgraph (G.induce c.supp) →g lowSubgraph G :=
    { toFun := fun x => ⟨x.1.1, show G.degree x.1.1 = 2 by
        have h1 := degree_induce_component_eq c x.1
        have hx : (G.induce c.supp).degree x.1 = 2 := x.2
        omega⟩
      map_rel' := fun h => h }
  let liftComp (c : G.ConnectedComponent)
      (C : (lowSubgraph (G.induce c.supp)).ConnectedComponent) :
      (lowSubgraph G).ConnectedComponent :=
    ConnectedComponent.map (mapLow c) C
  have hverts : ∀ (c : G.ConnectedComponent)
      (C : (lowSubgraph (G.induce c.supp)).ConnectedComponent),
      lowCompVerts G (liftComp c C) =
        (lowCompVerts (G.induce c.supp) C).map ⟨Subtype.val, Subtype.val_injective⟩ := by
    intro c C
    ext v
    rw [mem_lowCompVerts, Finset.mem_map]
    constructor
    · rintro ⟨hvdeg, hvcomp⟩
      obtain ⟨⟨⟨v₀, hv₀c⟩, hv₀deg⟩, hmem₀⟩ := C.nonempty_supp
      have hv₀degG : G.degree v₀ = 2 := by
        have h1 := degree_induce_component_eq c ⟨v₀, hv₀c⟩
        dsimp at h1
        have h2 : (G.induce c.supp).degree ⟨v₀, hv₀c⟩ = 2 := hv₀deg
        omega
      have hmk₀ : liftComp c C = (lowSubgraph G).connectedComponentMk ⟨v₀, hv₀degG⟩ := by
        rw [← (SimpleGraph.ConnectedComponent.mem_supp_iff C _).mp hmem₀]
        rfl
      have hreach : (lowSubgraph G).Reachable ⟨v, hvdeg⟩ ⟨v₀, hv₀degG⟩ :=
        SimpleGraph.ConnectedComponent.exact (hvcomp.trans hmk₀)
      have hvc : v ∈ c.supp := by
        have hGreach : G.Reachable v v₀ := by
          obtain ⟨w⟩ := hreach
          exact ⟨w.map ⟨Subtype.val, fun h => h⟩⟩
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hv₀c ⊢
        rw [← hv₀c]
        exact SimpleGraph.ConnectedComponent.eq.mpr hGreach
      have hvdeg' : (G.induce c.supp).degree ⟨v, hvc⟩ = 2 := by
        rw [degree_induce_component_eq]; exact hvdeg
      refine ⟨⟨v, hvc⟩, (mem_lowCompVerts (G.induce c.supp) C ⟨v, hvc⟩).mpr ⟨hvdeg', ?_⟩, rfl⟩
      rw [← (SimpleGraph.ConnectedComponent.mem_supp_iff C _).mp hmem₀]
      apply SimpleGraph.ConnectedComponent.eq.mpr
      obtain ⟨w⟩ := hreach
      suffices ∀ {a b : {x : V | G.degree x = 2}}
          (q : (lowSubgraph G).Walk a b) (ha : a.1 ∈ c.supp) (hb : b.1 ∈ c.supp),
          (lowSubgraph (G.induce c.supp)).Reachable
            ⟨⟨a.1, ha⟩, show (G.induce c.supp).degree ⟨a.1, ha⟩ = 2 by
              rw [degree_induce_component_eq]; exact a.2⟩
            ⟨⟨b.1, hb⟩, show (G.induce c.supp).degree ⟨b.1, hb⟩ = 2 by
              rw [degree_induce_component_eq]; exact b.2⟩ by
        exact this w hvc hv₀c
      intro a b q
      induction q with
      | nil => intro ha hb; exact Reachable.refl _
      | @cons a' b' d' hadj _ ih =>
        intro ha hd
        have hb : b'.1 ∈ c.supp := by
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at ha ⊢
          rw [← ha]
          exact (SimpleGraph.ConnectedComponent.eq.mpr
            (Adj.reachable (show G.Adj a'.1 b'.1 from hadj))).symm
        exact (Adj.reachable (show (lowSubgraph (G.induce c.supp)).Adj
          ⟨⟨a'.1, ha⟩, show (G.induce c.supp).degree ⟨a'.1, ha⟩ = 2 by
            rw [degree_induce_component_eq]; exact a'.2⟩
          ⟨⟨b'.1, hb⟩, show (G.induce c.supp).degree ⟨b'.1, hb⟩ = 2 by
            rw [degree_induce_component_eq]; exact b'.2⟩ from hadj)).trans (ih hb hd)
    · rintro ⟨⟨x, hxc⟩, hxmem, rfl⟩
      obtain ⟨hxdeg, hxcomp⟩ := (mem_lowCompVerts (G.induce c.supp) C ⟨x, hxc⟩).mp hxmem
      have hxdegG : G.degree x = 2 := by
        have h1 := degree_induce_component_eq c ⟨x, hxc⟩
        dsimp at h1; omega
      refine ⟨hxdegG, ?_⟩
      rw [← hxcomp]; rfl
  have hext : ∀ (c : G.ConnectedComponent)
      (C : (lowSubgraph (G.induce c.supp)).ConnectedComponent),
      lowCompExtNeighbors G (liftComp c C) =
        (lowCompExtNeighbors (G.induce c.supp) C).map ⟨Subtype.val, Subtype.val_injective⟩ := by
    intro c C
    ext w
    rw [mem_lowCompExtNeighbors, Finset.mem_map, hverts c C]
    constructor
    · rintro ⟨hwhi, v, hv, hvw⟩
      obtain ⟨⟨v', hv'c⟩, hv'mem, rfl⟩ := Finset.mem_map.mp hv
      have hwc : w ∈ c.supp := by
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hv'c ⊢
        rw [← hv'c]
        exact (SimpleGraph.ConnectedComponent.eq.mpr hvw.reachable).symm
      refine ⟨⟨w, hwc⟩, (mem_lowCompExtNeighbors (G.induce c.supp) C ⟨w, hwc⟩).mpr ?_, rfl⟩
      refine ⟨by rw [degree_induce_component_eq]; exact hwhi, ⟨v', hv'c⟩, hv'mem, hvw⟩
    · rintro ⟨⟨w', hw'c⟩, hw'mem, rfl⟩
      obtain ⟨hwhi, v, hv, hvw⟩ := (mem_lowCompExtNeighbors (G.induce c.supp) C ⟨w', hw'c⟩).mp hw'mem
      refine ⟨by dsimp; rw [← degree_induce_component_eq c ⟨w', hw'c⟩]; exact hwhi,
        v.1, Finset.mem_map.mpr ⟨v, hv, rfl⟩, hvw⟩
  have hcharged : ∀ (c : G.ConnectedComponent)
      (C : (lowSubgraph (G.induce c.supp)).ConnectedComponent),
      IsChargedLowCompAllZero G (liftComp c C) ↔ IsChargedLowCompAllZero (G.induce c.supp) C := by
    intro c C
    unfold IsChargedLowCompAllZero
    rw [hverts c C, hext c C, Finset.card_map, Finset.card_map]
  rw [hyChargedCountAllZero_eq_card_filter]
  have hsum : ∑ c ∈ componentFinset G, hyChargedCountAllZero (G.induce c.supp) =
      ∑ c ∈ componentFinset G,
        ((componentFinset (lowSubgraph (G.induce c.supp))).filter
          (IsChargedLowCompAllZero (G.induce c.supp))).card :=
    Finset.sum_congr rfl fun c _ => hyChargedCountAllZero_eq_card_filter (G.induce c.supp)
  rw [hsum]
  let fimg (c : G.ConnectedComponent) : Finset (lowSubgraph G).ConnectedComponent :=
    ((componentFinset (lowSubgraph (G.induce c.supp))).filter
      (IsChargedLowCompAllZero (G.induce c.supp))).image (liftComp c)
  have hcard_img : ∀ c : G.ConnectedComponent,
      (fimg c).card =
        ((componentFinset (lowSubgraph (G.induce c.supp))).filter
          (IsChargedLowCompAllZero (G.induce c.supp))).card := by
    intro c
    apply Finset.card_image_of_injective
    intro C₁ C₂ heq
    obtain ⟨⟨⟨v, hvc⟩, hvdeg⟩, hvmem⟩ := C₁.nonempty_supp
    have hv1 : v ∈ lowCompVerts G (liftComp c C₁) := by
      rw [hverts]
      exact Finset.mem_map.mpr ⟨⟨v, hvc⟩,
        (mem_lowCompVerts _ C₁ _).mpr ⟨hvdeg, (SimpleGraph.ConnectedComponent.mem_supp_iff C₁ _).mp hvmem⟩,
        rfl⟩
    rw [heq, hverts] at hv1
    obtain ⟨⟨v', hv'c⟩, hv'mem, hvv'⟩ := Finset.mem_map.mp hv1
    dsimp at hvv'; subst hvv'
    exact ((SimpleGraph.ConnectedComponent.mem_supp_iff C₁ _).mp hvmem).symm.trans
      ((mem_lowCompVerts _ C₂ _).mp hv'mem).2
  have hdisj : Set.PairwiseDisjoint (↑(componentFinset G) : Set G.ConnectedComponent) fimg := by
    intro c₁ _ c₂ _ hne
    exact Finset.disjoint_left.mpr fun C hC₁ hC₂ => by
      obtain ⟨C₁, _, rfl⟩ := Finset.mem_image.mp hC₁
      obtain ⟨C₂, _, hCeq⟩ := Finset.mem_image.mp hC₂
      obtain ⟨v, hv⟩ := lowCompVerts_nonempty G (liftComp c₁ C₁)
      have hv1 := hv; rw [hverts] at hv1
      obtain ⟨⟨x₁, hx₁c⟩, _, hxeq1⟩ := Finset.mem_map.mp hv1
      dsimp at hxeq1; subst hxeq1
      rw [← hCeq, hverts] at hv
      obtain ⟨⟨x₂, hx₂c⟩, _, hxeq2⟩ := Finset.mem_map.mp hv
      dsimp at hxeq2; subst hxeq2
      exact hne (((SimpleGraph.ConnectedComponent.mem_supp_iff c₁ x₂).mp hx₁c).symm.trans
        ((SimpleGraph.ConnectedComponent.mem_supp_iff c₂ x₂).mp hx₂c))
  have hbi : (componentFinset G).biUnion fimg =
      (componentFinset (lowSubgraph G)).filter (IsChargedLowCompAllZero G) := by
    ext C
    simp only [Finset.mem_biUnion, Finset.mem_filter, mem_componentFinset, true_and, fimg,
      Finset.mem_image]
    constructor
    · rintro ⟨c, C', hC'ch, rfl⟩; exact (hcharged c C').mpr hC'ch
    · intro hCch
      obtain ⟨v, hv⟩ := lowCompVerts_nonempty G C
      obtain ⟨hvdeg, hvcomp⟩ := (mem_lowCompVerts G C v).mp hv
      let c := G.connectedComponentMk v
      have hvc : v ∈ c.supp := (SimpleGraph.ConnectedComponent.mem_supp_iff c v).mpr rfl
      have hvdeg' : (G.induce c.supp).degree ⟨v, hvc⟩ = 2 := by
        rw [degree_induce_component_eq]; exact hvdeg
      let C' : (lowSubgraph (G.induce c.supp)).ConnectedComponent :=
        (lowSubgraph (G.induce c.supp)).connectedComponentMk ⟨⟨v, hvc⟩, hvdeg'⟩
      have hlC : liftComp c C' = C := by
        dsimp only [liftComp, C']; rw [ConnectedComponent.map_mk]; exact hvcomp
      refine ⟨c, C', ?_, hlC⟩
      rw [← hcharged c C', hlC]; exact hCch
  rw [← hbi, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun c _ => hcard_img c

/-- Componentwise Henning–Yeo bound for reduced graphs with no cycle components. -/
theorem hy_componentwise_reduced
    (hHY : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      H.Connected → (∀ v : Fin n, 2 ≤ H.degree v) → (∃ v : Fin n, 3 ≤ H.degree v) →
      IsReducedLow H →
      2 * totalDominationNumber H ≤ n + hyChargedCount H)
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : ∀ v : V, 2 ≤ G.degree v)
    (hno_cycle : ∀ c : G.ConnectedComponent, ∃ v ∈ c.supp, 3 ≤ G.degree v)
    (hred : IsReducedLow G) :
    2 * totalDominationNumber G ≤ Fintype.card V + hyChargedCount G := by
  classical
  have hiso : HasNoIsolated G := hasNoIsolated_of_two_le_degree hmin
  have hbound : ∀ c : G.ConnectedComponent,
      2 * totalDominationNumber (G.induce c.supp) ≤
        Fintype.card c.supp + hyChargedCount (G.induce c.supp) := by
    intro c
    apply hy_bound_reduced_of_fin hHY (G.induce c.supp)
    · exact c.connected_toSimpleGraph
    · intro x; rw [degree_induce_component_eq]; exact hmin x.1
    · obtain ⟨v, hvc, hvdeg⟩ := hno_cycle c
      exact ⟨⟨v, hvc⟩, by rw [degree_induce_component_eq]; exact hvdeg⟩
    · exact isReducedLow_induce_component hred c
  have htot := totalDominationNumber_sum_components hiso
    (fun c => hyChargedCount (G.induce c.supp)) hbound
  rw [← hyChargedCount_eq_sum_components G] at htot
  exact htot

/-- Componentwise unconditional `hyChargedCountAllZero` bound for any graph with
`δ ≥ 2` and no cycle components. -/
theorem hy_componentwise_all_zero
    (hHY : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      H.Connected → (∀ v : Fin n, 2 ≤ H.degree v) → (∃ v : Fin n, 3 ≤ H.degree v) →
      2 * totalDominationNumber H ≤ n + hyChargedCountAllZero H)
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : ∀ v : V, 2 ≤ G.degree v)
    (hno_cycle : ∀ c : G.ConnectedComponent, ∃ v ∈ c.supp, 3 ≤ G.degree v) :
    2 * totalDominationNumber G ≤ Fintype.card V + hyChargedCountAllZero G := by
  classical
  have hiso : HasNoIsolated G := hasNoIsolated_of_two_le_degree hmin
  have hbound : ∀ c : G.ConnectedComponent,
      2 * totalDominationNumber (G.induce c.supp) ≤
        Fintype.card c.supp + hyChargedCountAllZero (G.induce c.supp) := by
    intro c
    apply hy_bound_all_zero_of_fin hHY (G.induce c.supp)
    · exact c.connected_toSimpleGraph
    · intro x; rw [degree_induce_component_eq]; exact hmin x.1
    · obtain ⟨v, hvc, hvdeg⟩ := hno_cycle c
      exact ⟨⟨v, hvc⟩, by rw [degree_induce_component_eq]; exact hvdeg⟩
  have htot := totalDominationNumber_sum_components hiso
    (fun c => hyChargedCountAllZero (G.induce c.supp)) hbound
  rw [← hyChargedCountAllZero_eq_sum_components G] at htot
  exact htot

/-- Componentwise corollary when every low component of `G` has order `≤ 3` and
`G` has no cycle components. -/
theorem hy_componentwise_of_card_le_three
    (hHY : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      H.Connected → (∀ v : Fin n, 2 ≤ H.degree v) → (∃ v : Fin n, 3 ≤ H.degree v) →
      IsReducedLow H →
      2 * totalDominationNumber H ≤ n + hyChargedCount H)
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : ∀ v : V, 2 ≤ G.degree v)
    (hno_cycle : ∀ c : G.ConnectedComponent, ∃ v ∈ c.supp, 3 ≤ G.degree v)
    (hle3 : ∀ C : (lowSubgraph G).ConnectedComponent, (lowCompVerts G C).card ≤ 3) :
    2 * totalDominationNumber G ≤ Fintype.card V + hyChargedCount G :=
  hy_componentwise_reduced hHY G hmin hno_cycle (isReducedLow_of_card_le_three hle3)

/-- **Unified Henning–Yeo Theorem 2 when at most one low component has order `≥ 4`:**
Covers both reduced graphs (and all graphs with low components of order `≤ 3`) as well as
graphs with a single arbitrarily long low component (such as `LeafBranch` Steps 1 and 5).
Proved by transferring to `Fin (Fintype.card V)` and invoking `reduce_single_nonreduced`
together with `henning_yeo_reduced_fin_of_lam_wei`. -/
theorem henning_yeo_atMostOne_ge4_of_lam_wei
    (hLW : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (∀ v : Fin n, 2 ≤ G.degree v) →
      (∀ v : Fin n, G.degree v = 2 →
        ∀ u w : Fin n, G.Adj v u → G.Adj v w → G.degree u = 2 → G.degree w = 2 → u = w) →
      2 * totalDominationNumber G ≤ n)
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hconn : H.Connected)
    (hmin : ∀ v : V, 2 ≤ H.degree v)
    (hmax : ∃ v : V, 3 ≤ H.degree v)
    (hatMostOne : ∀ C₁ C₂ : (lowSubgraph H).ConnectedComponent,
      4 ≤ (lowCompVerts H C₁).card → 4 ≤ (lowCompVerts H C₂).card → C₁ = C₂) :
    2 * totalDominationNumber H ≤ Fintype.card V + hyChargedCount H := by
  classical
  by_cases hred : IsReducedLow H
  · exact henning_yeo_reduced_of_lam_wei hLW H hconn hmin hmax hred
  · unfold IsReducedLow at hred
    push Not at hred
    obtain ⟨C₀, hC₀_not⟩ := hred
    have hC₀_ge4 : 4 ≤ (lowCompVerts H C₀).card := by
      by_contra hlt
      apply hC₀_not
      exact ⟨by omega, fun h5 => by omega, fun h4 => by omega⟩
    have hother_le3 : ∀ Q : (lowSubgraph H).ConnectedComponent,
        Q ≠ C₀ → (lowCompVerts H Q).card ≤ 3 := by
      intro Q hQne
      by_contra hgt
      exact hQne (hatMostOne Q C₀ (by omega) hC₀_ge4)
    let n := Fintype.card V
    let e : V ≃ Fin n := Fintype.equivFin V
    let G : SimpleGraph (Fin n) := graphTransport H e
    let iso : H ≃g G := graphTransportIso H e
    have hGconn : G.Connected := connected_of_iso iso hconn
    have hGmin : ∀ v : Fin n, 2 ≤ G.degree v := fun v => by
      have h1 : G.degree v = H.degree (iso.symm v) := (iso.symm.degree_eq v).symm
      have h2 := hmin (iso.symm v); omega
    have hGmax : ∃ v : Fin n, 3 ≤ G.degree v := by
      obtain ⟨v, hv⟩ := hmax
      exact ⟨iso v, by have h1 : G.degree (iso v) = H.degree v := iso.degree_eq v; omega⟩
    have hG_other : ∃ C₁ : (lowSubgraph G).ConnectedComponent,
        ∀ Q : (lowSubgraph G).ConnectedComponent, Q ≠ C₁ → IsReducedLowComp G Q := by
      let eC := connectedComponentEquivOfIso (lowSubgraphIso iso)
      refine ⟨eC C₀, fun Q₁ hQ₁ => ?_⟩
      have hne : eC.symm Q₁ ≠ C₀ := fun h => hQ₁ (by rw [← eC.apply_symm_apply Q₁, h])
      have hle3 := hother_le3 (eC.symm Q₁) hne
      have hcard_eq : (lowCompVerts G Q₁).card = (lowCompVerts H (eC.symm Q₁)).card := by
        have h := congrArg Finset.card (lowCompVerts_iso iso (eC.symm Q₁))
        rw [Finset.card_map] at h
        simpa [eC] using h
      exact ⟨by omega, fun h5 => by omega, fun h4 => by omega⟩
    obtain ⟨m, t, K, _, hmt, hKc, hKm, hKh, hKred, hKtds, hKhy⟩ :=
      reduce_single_nonreduced n G hGconn hGmin hGmax hG_other
    have hKbd := henning_yeo_reduced_fin_of_lam_wei hLW (hyChargedCount K) m K rfl hKc hKm hKh hKred
    have hGbd : 2 * totalDominationNumber G ≤ n + hyChargedCount G := by omega
    rw [← totalDominationNumber_iso iso, ← hyChargedCount_iso iso] at hGbd
    exact hGbd

end MainTheorems
