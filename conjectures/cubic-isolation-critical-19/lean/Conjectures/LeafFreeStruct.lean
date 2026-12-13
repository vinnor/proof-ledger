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
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic

set_option autoImplicit false

open SimpleGraph

/-!
# Section 5: Leaf-Free Structural Reductions

Formalization of Section 5 (`sec:struct`) of `paper.tex`:
1. `IsMiddleTriple` and `IsEndportTriple` predicates for low triples in leaf-free maximum cuts.
2. `antipodal_two_port_hexagon` (`prop:antipodal`): an antipodal two-port crossing hexagon
   implies `ι₁(H) ≤ ι₁(G) - 1`.
3. `disjoint_ext_pairs_and_no_endport` (`lem:disjoint-ext`): disjointness of exterior pairs of
   distinct middle triples, and the no-shared-port-neighbor / no-endport consequence of two
   middle triples.
4. `mated_pair_of_middle_triples` (`prop:mated`): a mated pair of two middle triples (with the
   third port inactive) implies `ι₁(H) ≤ ι₁(G) - 1`.
-/

/-! ## 1. Low-Triple Predicates -/

/-- A middle triple `x - r - y` in `crossingGraph H c`: `r` is a degree-2 port, `x, y` are
distinct cubic vertices, and all three have crossing degree 2 with `x - r - y` in the crossing graph. -/
def IsMiddleTriple {W : Type*} (H : SimpleGraph W) [Fintype W] [DecidableEq W] [DecidableRel H.Adj]
    (c : W → Bool) (x r y : W) : Prop :=
  x ≠ y ∧ H.degree r = 2 ∧ H.degree x = 3 ∧ H.degree y = 3 ∧
  (crossingGraph H c).degree x = 2 ∧ (crossingGraph H c).degree r = 2 ∧
  (crossingGraph H c).degree y = 2 ∧
  (crossingGraph H c).Adj x r ∧ (crossingGraph H c).Adj r y

/-- An endport triple `p - u - q` in `crossingGraph H c`: `p, q` are distinct degree-2 ports,
`u` is cubic, and all three have crossing degree 2 with `p - u - q` in the crossing graph. -/
def IsEndportTriple {W : Type*} (H : SimpleGraph W) [Fintype W] [DecidableEq W] [DecidableRel H.Adj]
    (c : W → Bool) (p u q : W) : Prop :=
  p ≠ q ∧ H.degree p = 2 ∧ H.degree u = 3 ∧ H.degree q = 2 ∧
  (crossingGraph H c).degree p = 2 ∧ (crossingGraph H c).degree u = 2 ∧
  (crossingGraph H c).degree q = 2 ∧
  (crossingGraph H c).Adj p u ∧ (crossingGraph H c).Adj u q

private lemma bool_eq_of_ne_ne {a b d : Bool} (h1 : a ≠ b) (h2 : b ≠ d) : a = d := by
  cases a <;> cases b <;> cases d <;> simp_all

/-! ## 2. Transport of Henning–Yeo Theorem 2 and Bipartite Parity Helpers -/

section HYTransport

private def graphOnEquiv {W U : Type*} (F : SimpleGraph W) (e : W ≃ U) : SimpleGraph U where
  Adj u v := F.Adj (e.symm u) (e.symm v)
  symm := ⟨fun _ _ h => F.symm.symm _ _ h⟩
  loopless := ⟨fun _ h => F.loopless.irrefl _ h⟩

private def isoGraphOnEquiv {W U : Type*} (F : SimpleGraph W) (e : W ≃ U) :
    F ≃g graphOnEquiv F e where
  toEquiv := e
  map_rel_iff' := by
    intro a b
    simp [graphOnEquiv]

/-- Transport the `Fin n`-formulated Henning–Yeo Theorem 2 bound to any finite vertex type `W`. -/
lemma hy_bound_of_connected
    (hHY : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      H.Connected → (∀ v : Fin n, 2 ≤ H.degree v) → (∃ v : Fin n, 3 ≤ H.degree v) →
      (∀ C₁ C₂ : (lowSubgraph H).ConnectedComponent,
        4 ≤ (lowCompVerts H C₁).card → 4 ≤ (lowCompVerts H C₂).card → C₁ = C₂) →
      2 * totalDominationNumber H ≤ n + hyChargedCount H)
    {W : Type*} [Fintype W] [DecidableEq W]
    {F : SimpleGraph W} [DecidableRel F.Adj]
    (hconn : F.Connected) (hmin : ∀ v : W, 2 ≤ F.degree v) (hmax : ∃ v : W, 3 ≤ F.degree v)
    (hatMostOne : ∀ C₁ C₂ : (lowSubgraph F).ConnectedComponent,
      4 ≤ (lowCompVerts F C₁).card → 4 ≤ (lowCompVerts F C₂).card → C₁ = C₂) :
    2 * totalDominationNumber F ≤ Fintype.card W + hyChargedCount F := by
  classical
  let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let F' : SimpleGraph (Fin (Fintype.card W)) := graphOnEquiv F e
  let iso : F ≃g F' := isoGraphOnEquiv F e
  have hconn' : F'.Connected := by
    have : Nonempty (Fin (Fintype.card W)) := ⟨e hconn.nonempty.some⟩
    refine ⟨fun u v => ?_⟩
    obtain ⟨p⟩ := hconn.preconnected (e.symm u) (e.symm v)
    have hmap : F'.Reachable (iso (e.symm u)) (iso (e.symm v)) :=
      p.map iso.toHom |>.reachable
    simpa [iso, isoGraphOnEquiv] using hmap
  have hmin' : ∀ u : Fin (Fintype.card W), 2 ≤ F'.degree u := by
    intro u
    have hdeg := iso.degree_eq (e.symm u)
    have heq : iso (e.symm u) = u := e.apply_symm_apply u
    rw [heq] at hdeg
    rw [hdeg]
    exact hmin (e.symm u)
  have hmax' : ∃ u : Fin (Fintype.card W), 3 ≤ F'.degree u := by
    obtain ⟨v, hv⟩ := hmax
    refine ⟨iso v, ?_⟩
    rw [iso.degree_eq v]
    exact hv
  have hatMostOne' : ∀ C₁ C₂ : (lowSubgraph F').ConnectedComponent,
      4 ≤ (lowCompVerts F' C₁).card → 4 ≤ (lowCompVerts F' C₂).card → C₁ = C₂ := by
    intro C₁ C₂ hC₁ hC₂
    let eqv := connectedComponentEquivOfIso (lowSubgraphIso iso)
    have hcard : ∀ C : (lowSubgraph F').ConnectedComponent,
        (lowCompVerts F (eqv.symm C)).card = (lowCompVerts F' C).card := by
      intro C
      have h := lowCompVerts_iso iso (eqv.symm C)
      have heqv : connectedComponentEquivOfIso (lowSubgraphIso iso) (eqv.symm C) = C :=
        eqv.apply_symm_apply C
      rw [heqv] at h
      rw [h, Finset.card_map]
    have h1 : 4 ≤ (lowCompVerts F (eqv.symm C₁)).card := by rw [hcard C₁]; exact hC₁
    have h2 : 4 ≤ (lowCompVerts F (eqv.symm C₂)).card := by rw [hcard C₂]; exact hC₂
    exact eqv.symm.injective (hatMostOne (eqv.symm C₁) (eqv.symm C₂) h1 h2)
  have hbound := hHY (Fintype.card W) F' hconn' hmin' hmax' hatMostOne'
  rw [← totalDominationNumber_iso iso, ← hyChargedCount_iso iso] at hbound
  exact hbound

/-- Componentwise Henning–Yeo bound when every vertex has degree `≥ 2`, every component has a
vertex of degree `≥ 3`, and there is no low triple. -/
lemma hy_bound_components_no_low_triple
    (hHY : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      H.Connected → (∀ v : Fin n, 2 ≤ H.degree v) → (∃ v : Fin n, 3 ≤ H.degree v) →
      (∀ C₁ C₂ : (lowSubgraph H).ConnectedComponent,
        4 ≤ (lowCompVerts H C₁).card → 4 ≤ (lowCompVerts H C₂).card → C₁ = C₂) →
      2 * totalDominationNumber H ≤ n + hyChargedCount H)
    {W : Type*} [Fintype W] [DecidableEq W]
    {F : SimpleGraph W} [DecidableRel F.Adj]
    (hmin : ∀ v : W, 2 ≤ F.degree v)
    (hcomp_hi : ∀ C : F.ConnectedComponent, ∃ v ∈ C.supp, 3 ≤ F.degree v)
    (hnolow : ∀ v : W, F.degree v = 2 →
      ∀ u w : W, F.Adj v u → F.Adj v w → F.degree u = 2 → F.degree w = 2 → u = w) :
    2 * totalDominationNumber F ≤ Fintype.card W := by
  classical
  have hiso : HasNoIsolated F := hasNoIsolated_of_two_le_degree hmin
  have hdeg_comp : ∀ (C : F.ConnectedComponent) (x : C.supp),
      (F.induce C.supp).degree x = F.degree x.1 := by
    intro C x
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
    · intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy ⊢
      exact hy
    · intro y₁ _ y₂ _ h
      exact Subtype.ext h
    · intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      have hyC : y ∈ C.supp := by
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
        have hxC := (SimpleGraph.ConnectedComponent.mem_supp_iff C x.1).mp x.2
        rw [← hxC]
        exact (SimpleGraph.ConnectedComponent.eq.mpr hy.reachable).symm
      exact ⟨⟨y, hyC⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hy, rfl⟩
  have hsum := totalDominationNumber_sum_components hiso (f := fun _ => 0) (by
    intro C
    have hconnC : (F.induce C.supp).Connected := C.connected_toSimpleGraph
    have hminC : ∀ x : C.supp, 2 ≤ (F.induce C.supp).degree x := by
      intro x; rw [hdeg_comp C x]; exact hmin x.1
    have hmaxC : ∃ x : C.supp, 3 ≤ (F.induce C.supp).degree x := by
      obtain ⟨v, hv, hdv⟩ := hcomp_hi C
      exact ⟨⟨v, hv⟩, by rw [hdeg_comp C ⟨v, hv⟩]; exact hdv⟩
    have hnolowC : ∀ v : C.supp, (F.induce C.supp).degree v = 2 →
        ∀ u w : C.supp, (F.induce C.supp).Adj v u → (F.induce C.supp).Adj v w →
        (F.induce C.supp).degree u = 2 → (F.induce C.supp).degree w = 2 → u = w := by
      intro v hv u w hvu hvw hdu hdw
      rw [hdeg_comp C v] at hv
      rw [hdeg_comp C u] at hdu
      rw [hdeg_comp C w] at hdw
      exact Subtype.ext (hnolow v.1 hv u.1 w.1 hvu hvw hdu hdw)
    have hch0 : hyChargedCount (F.induce C.supp) = 0 :=
      hyChargedCount_eq_zero_of_no_low_triple hnolowC
    have hb := hy_bound_of_connected hHY hconnC hminC hmaxC
      (fun C₁ _ h4 => absurd h4 (by have := lowCompVerts_card_le_two_of_no_low_triple hnolowC C₁; omega))
    omega)
  simpa using hsum

/-- A 2-colored bipartite graph on an odd number of vertices with minimum degree `≥ 2` must have
a vertex of degree `≥ 3`. -/
lemma bipartite_odd_card_exists_deg_ge_three {W : Type*} [Fintype W] [DecidableEq W]
    {F : SimpleGraph W} [DecidableRel F.Adj] {c : W → Bool}
    (hbip : ∀ u v, F.Adj u v → c u ≠ c v)
    (hmin : ∀ v : W, 2 ≤ F.degree v)
    (hodd : Fintype.card W % 2 = 1) :
    ∃ v : W, 3 ≤ F.degree v := by
  by_contra hno
  push Not at hno
  have hreg : ∀ v : W, F.degree v = 2 := fun v => by have := hmin v; have := hno v; omega
  let T := Finset.univ.filter (fun v : W => c v = true)
  let B := Finset.univ.filter (fun v : W => c v = false)
  have hsum_eq : ∑ v ∈ T, F.degree v = ∑ v ∈ B, F.degree v := by
    have h1 : ∀ v ∈ T, F.degree v = ∑ w ∈ B, if F.Adj v w then 1 else 0 := by
      intro v hv
      have hcv : c v = true := (Finset.mem_filter.mp hv).2
      rw [Finset.sum_boole, Nat.cast_id, ← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and, B]
      constructor
      · intro hadj
        have hne := hbip v w hadj
        cases hcw : c w <;> simp_all
      · rintro ⟨_, hadj⟩; exact hadj
    have h2 : ∀ w ∈ B, F.degree w = ∑ v ∈ T, if F.Adj v w then 1 else 0 := by
      intro w hw
      have hcw : c w = false := (Finset.mem_filter.mp hw).2
      rw [Finset.sum_boole, Nat.cast_id, ← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1
      ext v
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and, T]
      constructor
      · intro hadj
        have hne := hbip w v hadj
        refine ⟨?_, F.symm.symm _ _ hadj⟩
        cases hcv : c v <;> simp_all
      · rintro ⟨_, hadj⟩; exact F.symm.symm _ _ hadj
    calc ∑ v ∈ T, F.degree v
        = ∑ v ∈ T, ∑ w ∈ B, if F.Adj v w then 1 else 0 := Finset.sum_congr rfl h1
      _ = ∑ w ∈ B, ∑ v ∈ T, if F.Adj v w then 1 else 0 := Finset.sum_comm
      _ = ∑ w ∈ B, F.degree w := Finset.sum_congr rfl fun w hw => (h2 w hw).symm
  have hT : ∑ v ∈ T, F.degree v = 2 * T.card := by
    rw [Finset.sum_congr rfl (fun v _ => hreg v), Finset.sum_const, smul_eq_mul, mul_comm]
  have hB : ∑ v ∈ B, F.degree v = 2 * B.card := by
    rw [Finset.sum_congr rfl (fun v _ => hreg v), Finset.sum_const, smul_eq_mul, mul_comm]
  have hpart : T.card + B.card = Fintype.card W := by
    have hdisj : Disjoint T B := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      have h1 := (Finset.mem_filter.mp hv1).2
      have h2 := (Finset.mem_filter.mp hv2).2
      simp [h1] at h2
    rw [← Finset.card_union_of_disjoint hdisj]
    have huniv : T ∪ B = Finset.univ := by
      ext v
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, T, B]
      cases c v <;> simp
    rw [huniv, Finset.card_univ]
  omega

end HYTransport

/-! ## 3. Basic Structure of `H = G - v` and Leaf-Free Maximum Cuts -/

section DeletedCubicHelpers

lemma induce_ne_card {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    Fintype.card {x : V | x ≠ v} + 1 = Fintype.card V := by
  have h : Fintype.card {x : V | x ≠ v} = (Finset.univ.erase v).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext x
    simp [Finset.mem_erase]
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  omega

lemma induce_ne_cliqueFree_three {V : Type*} {G : SimpleGraph V}
    (htfG : G.CliqueFree 3) (v : V) :
    (G.induce {x : V | x ≠ v}).CliqueFree 3 := by
  intro s hs
  obtain ⟨hcl, hcard⟩ := hs
  let f : {x : V | x ≠ v} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  apply htfG (s.map f)
  refine ⟨?_, by rw [Finset.card_map]; exact hcard⟩
  intro a ha b hb hab
  simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at ha hb
  obtain ⟨a', ha', rfl⟩ := ha
  obtain ⟨b', hb', rfl⟩ := hb
  exact hcl ha' hb' (fun h => hab (congrArg Subtype.val h))

lemma induce_ne_degree_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcubicG : G.IsRegularOfDegree 3) (v : V) (x : {x : V | x ≠ v}) :
    (G.induce {a : V | a ≠ v}).degree x = if G.Adj v x.1 then 2 else 3 := by
  let H := G.induce {a : V | a ≠ v}
  have hcard : H.degree x = (G.neighborFinset x.1 \ {v}).card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
    · intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      exact ⟨hy, y.2⟩
    · intro y₁ _ y₂ _ h
      exact Subtype.ext h
    · intro y hy
      rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_singleton] at hy
      exact ⟨⟨y, hy.2⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hy.1, rfl⟩
  rw [hcard]
  have hdeg3 : (G.neighborFinset x.1).card = 3 := hcubicG x.1
  by_cases hadj : G.Adj v x.1
  · rw [if_pos hadj]
    have hvmem : v ∈ G.neighborFinset x.1 :=
      (SimpleGraph.mem_neighborFinset _ _ _).mpr (G.symm.symm _ _ hadj)
    rw [Finset.card_sdiff, Finset.singleton_inter_of_mem hvmem, Finset.card_singleton, hdeg3]
  · rw [if_neg hadj]
    have hvnot : v ∉ G.neighborFinset x.1 := fun h =>
      hadj (G.symm.symm _ _ ((SimpleGraph.mem_neighborFinset _ _ _).mp h))
    rw [Finset.card_sdiff, Finset.singleton_inter_of_notMem hvnot, Finset.card_empty, hdeg3]

lemma induce_ne_degree_eq_two_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcubicG : G.IsRegularOfDegree 3) (v : V) (x : {x : V | x ≠ v}) :
    (G.induce {a : V | a ≠ v}).degree x = 2 ↔ G.Adj v x.1 := by
  rw [induce_ne_degree_eq hcubicG v x]
  split_ifs with h <;> simp [h]

lemma induce_ne_degree_two_or_three {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcubicG : G.IsRegularOfDegree 3) (v : V) (x : {x : V | x ≠ v}) :
    (G.induce {a : V | a ≠ v}).degree x = 2 ∨ (G.induce {a : V | a ≠ v}).degree x = 3 := by
  rw [induce_ne_degree_eq hcubicG v x]
  split_ifs <;> simp

lemma induce_ne_subcubic {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcubicG : G.IsRegularOfDegree 3) (v : V) (x : {x : V | x ≠ v}) :
    (G.induce {a : V | a ≠ v}).degree x ≤ 3 := by
  rcases induce_ne_degree_two_or_three hcubicG v x with h | h <;> omega

lemma induce_ne_ports_indep {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (htfG : G.CliqueFree 3) (hcubicG : G.IsRegularOfDegree 3) (v : V)
    (p q : {a : V | a ≠ v})
    (hp : (G.induce {a : V | a ≠ v}).degree p = 2)
    (hq : (G.induce {a : V | a ≠ v}).degree q = 2) :
    ¬ (G.induce {a : V | a ≠ v}).Adj p q := by
  rw [induce_ne_degree_eq_two_iff hcubicG v p] at hp
  rw [induce_ne_degree_eq_two_iff hcubicG v q] at hq
  exact not_adj_of_cliqueFree_three htfG (G.symm.symm _ _ hp) hq

lemma induce_ne_ports_card {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcubicG : G.IsRegularOfDegree 3) (v : V) :
    (Finset.univ.filter fun x : {a : V | a ≠ v} =>
      (G.induce {a : V | a ≠ v}).degree x = 2).card = 3 := by
  have hdeg3 : (G.neighborFinset v).card = 3 := hcubicG v
  rw [← hdeg3]
  refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter] at hx
    rw [SimpleGraph.mem_neighborFinset]
    exact (induce_ne_degree_eq_two_iff hcubicG v x).mp hx.2
  · intro x₁ _ x₂ _ h
    exact Subtype.ext h
  · intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    have hne : y ≠ v := (G.ne_of_adj hy).symm
    refine ⟨⟨y, hne⟩, ?_, rfl⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (induce_ne_degree_eq_two_iff hcubicG v ⟨y, hne⟩).mpr hy⟩

lemma exists_unique_third_port {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcubicG : G.IsRegularOfDegree 3) (v : V)
    {p q : {a : V | a ≠ v}}
    (hp : (G.induce {a : V | a ≠ v}).degree p = 2)
    (hq : (G.induce {a : V | a ≠ v}).degree q = 2)
    (hpq : p ≠ q) :
    ∃ r : {a : V | a ≠ v},
      (G.induce {a : V | a ≠ v}).degree r = 2 ∧ r ≠ p ∧ r ≠ q ∧
      ∀ z : {a : V | a ≠ v}, (G.induce {a : V | a ≠ v}).degree z = 2 →
        z = p ∨ z = q ∨ z = r := by
  let P := Finset.univ.filter fun x : {a : V | a ≠ v} =>
    (G.induce {a : V | a ≠ v}).degree x = 2
  have hcard : P.card = 3 := induce_ne_ports_card hcubicG v
  have hpP : p ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩
  have hqP : q ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩
  have hsub : ({p, q} : Finset _) ⊆ P := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hsdiff : (P \ {p, q}).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hcard, Finset.card_pair hpq]
  obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp hsdiff
  have hr_mem : r ∈ P \ {p, q} := by rw [hr_eq]; simp
  rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, not_or] at hr_mem
  refine ⟨r, hr_mem.1.2, hr_mem.2.1, hr_mem.2.2, ?_⟩
  intro z hz
  by_cases hzp : z = p
  · exact Or.inl hzp
  · by_cases hzq : z = q
    · exact Or.inr (Or.inl hzq)
    · right; right
      have hzS : z ∈ P \ {p, q} :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩, by simp [hzp, hzq]⟩
      rw [hr_eq, Finset.mem_singleton] at hzS
      exact hzS

lemma cubic_triangleFree_card_ge_six {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (htfG : G.CliqueFree 3) (hcubicG : G.IsRegularOfDegree 3) (v : V) :
    6 ≤ Fintype.card V := by
  have hv3 : (G.neighborFinset v).card = 3 := hcubicG v
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset v).card)
  have hvp : G.Adj v p := (SimpleGraph.mem_neighborFinset _ _ _).mp hp
  have hdisj : Disjoint (insert v (G.neighborFinset v)) (G.neighborFinset p \ {v}) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_singleton] at hx2
    rcases Finset.mem_insert.mp hx1 with rfl | hxv
    · exact hx2.2 rfl
    · exact not_adj_of_cliqueFree_three htfG hvp hx2.1
        ((SimpleGraph.mem_neighborFinset _ _ _).mp hxv)
  have hv_not : v ∉ G.neighborFinset v := by
    rw [SimpleGraph.mem_neighborFinset]; exact G.loopless.irrefl v
  have hc1 : (insert v (G.neighborFinset v)).card = 4 := by
    rw [Finset.card_insert_of_notMem hv_not, hv3]
  have hv_in_p : v ∈ G.neighborFinset p :=
    (SimpleGraph.mem_neighborFinset _ _ _).mpr (G.symm.symm _ _ hvp)
  have hc2 : (G.neighborFinset p \ {v}).card = 2 := by
    rw [Finset.card_sdiff, Finset.singleton_inter_of_mem hv_in_p, Finset.card_singleton, SimpleGraph.card_neighborFinset_eq_degree, hcubicG p]
  have hle : ((insert v (G.neighborFinset v)) ∪ (G.neighborFinset p \ {v})).card ≤ Fintype.card V :=
    Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hdisj, hc1, hc2] at hle
  omega

lemma two_le_k12IsolationNumber_of_tight {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (htfG : G.CliqueFree 3) (hcubicG : G.IsRegularOfDegree 3)
    (htight : 4 * k12IsolationNumber G = Fintype.card V) (v : V) :
    2 ≤ k12IsolationNumber G := by
  have h6 := cubic_triangleFree_card_ge_six htfG hcubicG v
  omega

/-! ## 4. General Leaf-Free Max-Cut and Switching Calculus Helpers -/

lemma noleaf_port_nc_deg_zero {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {c : W → Bool}
    (hnoleaf_c : ∀ x : W, 2 ≤ (crossingGraph H c).degree x)
    {p : W} (hp : H.degree p = 2) :
    (crossingGraph H c).degree p = 2 ∧ (noncrossingGraph H c).degree p = 0 := by
  have hsum := degree_crossing_add_noncrossing H c p
  have hge := hnoleaf_c p
  omega

lemma noleaf_ordinary_deg_cases {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {c : W → Bool}
    (hnoleaf_c : ∀ x : W, 2 ≤ (crossingGraph H c).degree x)
    {x : W} (hx : H.degree x = 3) :
    ((crossingGraph H c).degree x = 2 ∧ (noncrossingGraph H c).degree x = 1) ∨
    ((crossingGraph H c).degree x = 3 ∧ (noncrossingGraph H c).degree x = 0) := by
  have hsum := degree_crossing_add_noncrossing H c x
  have hge := hnoleaf_c x
  omega

lemma noleaf_low_ordinary_exists_mate {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {c : W → Bool}
    (hdeg : ∀ x, H.degree x = 2 ∨ H.degree x = 3)
    (hnoleaf_c : ∀ x : W, 2 ≤ (crossingGraph H c).degree x)
    {x : W} (hxH : H.degree x = 3) (hxF : (crossingGraph H c).degree x = 2) :
    ∃ m : W, (noncrossingGraph H c).Adj x m ∧
      H.degree m = 3 ∧ (crossingGraph H c).degree m = 2 ∧
      (noncrossingGraph H c).degree m = 1 := by
  have hsum := degree_crossing_add_noncrossing H c x
  have hN1 : (noncrossingGraph H c).degree x = 1 := by omega
  have hpos : 0 < ((noncrossingGraph H c).neighborFinset x).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
  obtain ⟨m, hm⟩ := Finset.card_pos.mp hpos
  rw [SimpleGraph.mem_neighborFinset] at hm
  have hmNpos : 1 ≤ (noncrossingGraph H c).degree m := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨x, (SimpleGraph.mem_neighborFinset _ _ _).mpr
      ((noncrossingGraph H c).symm.symm _ _ hm)⟩
  have hmH : H.degree m = 3 := by
    rcases hdeg m with h2 | h3
    · have := (noleaf_port_nc_deg_zero hnoleaf_c h2).2; omega
    · exact h3
  have hmSum := degree_crossing_add_noncrossing H c m
  have hmFge := hnoleaf_c m
  exact ⟨m, hm, hmH, by omega, by omega⟩

lemma noleaf_high_is_ordinary {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {c : W → Bool}
    (hdeg : ∀ x, H.degree x = 2 ∨ H.degree x = 3)
    {x : W} (hxF : (crossingGraph H c).degree x = 3) :
    H.degree x = 3 ∧ (noncrossingGraph H c).degree x = 0 := by
  have hsum := degree_crossing_add_noncrossing H c x
  rcases hdeg x with h2 | h3 <;> omega

lemma neighborFinset_eq_pair_of_deg_two {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj] {x a b : W}
    (hdeg : G.degree x = 2) (hab : a ≠ b) (ha : G.Adj x a) (hb : G.Adj x b) :
    G.neighborFinset x = {a, b} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rw [SimpleGraph.mem_neighborFinset]
    rcases hw with rfl | rfl <;> assumption
  · rw [Finset.card_pair hab, SimpleGraph.card_neighborFinset_eq_degree, hdeg]

lemma neighborFinset_eq_triple_of_deg_three {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj] {x a b d : W}
    (hdeg : G.degree x = 3) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (ha : G.Adj x a) (hb : G.Adj x b) (hd : G.Adj x d) :
    G.neighborFinset x = {a, b, d} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rw [SimpleGraph.mem_neighborFinset]
    rcases hw with rfl | rfl | rfl <;> assumption
  · rw [Finset.card_insert_of_notMem (by simp [hab, had]), Finset.card_pair hbd,
      SimpleGraph.card_neighborFinset_eq_degree, hdeg]

lemma exists_other_neighbor_of_deg_two {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj] {x a : W}
    (hdeg : G.degree x = 2) :
    ∃ b : W, G.Adj x b ∧ b ≠ a := by
  have hgt : 1 < (G.neighborFinset x).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg]; omega
  obtain ⟨b, hb, hne⟩ := Finset.exists_mem_ne hgt a
  exact ⟨b, (SimpleGraph.mem_neighborFinset _ _ _).mp hb, hne⟩

lemma exists_third_neighbor_of_deg_three {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj] {x a b : W}
    (hdeg : G.degree x = 3) :
    ∃ d : W, G.Adj x d ∧ d ≠ a ∧ d ≠ b := by
  have hlt : ({a, b} : Finset W).card < (G.neighborFinset x).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg]
    have := Finset.card_le_two (a := a) (b := b)
    omega
  obtain ⟨d, hd, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
  exact ⟨d, (SimpleGraph.mem_neighborFinset _ _ _).mp hd, hnot.1, hnot.2⟩

lemma switchCut_crossing_adj_in_in {W : Type*} [DecidableEq W]
    {H : SimpleGraph W} {c : W → Bool} {U : Finset W} {u v : W}
    (hu : u ∈ U) (hv : v ∈ U) :
    (crossingGraph H (switchCut c U)).Adj u v ↔ (crossingGraph H c).Adj u v := by
  simp only [crossingGraph_adj, switchCut, hu, hv, ↓reduceIte]
  cases c u <;> cases c v <;> simp

lemma switchCut_crossing_adj_out_out {W : Type*} [DecidableEq W]
    {H : SimpleGraph W} {c : W → Bool} {U : Finset W} {u v : W}
    (hu : u ∉ U) (hv : v ∉ U) :
    (crossingGraph H (switchCut c U)).Adj u v ↔ (crossingGraph H c).Adj u v := by
  simp only [crossingGraph_adj, switchCut, hu, hv, ↓reduceIte]

lemma switchCut_crossing_adj_in_out {W : Type*} [DecidableEq W]
    {H : SimpleGraph W} {c : W → Bool} {U : Finset W} {u v : W}
    (hu : u ∈ U) (hv : v ∉ U) :
    (crossingGraph H (switchCut c U)).Adj u v ↔ (noncrossingGraph H c).Adj u v := by
  simp only [crossingGraph_adj, noncrossingGraph_adj, switchCut, hu, hv, ↓reduceIte]
  cases c u <;> cases c v <;> simp

lemma switchCut_crossing_adj_out_in {W : Type*} [DecidableEq W]
    {H : SimpleGraph W} {c : W → Bool} {U : Finset W} {u v : W}
    (hu : u ∉ U) (hv : v ∈ U) :
    (crossingGraph H (switchCut c U)).Adj u v ↔ (noncrossingGraph H c).Adj u v := by
  simp only [crossingGraph_adj, noncrossingGraph_adj, switchCut, hu, hv, ↓reduceIte]
  cases c u <;> cases c v <;> simp

lemma switchCut_noncrossing_adj_in_out {W : Type*} [DecidableEq W]
    {H : SimpleGraph W} {c : W → Bool} {U : Finset W} {u v : W}
    (hu : u ∈ U) (hv : v ∉ U) :
    (noncrossingGraph H (switchCut c U)).Adj u v ↔ (crossingGraph H c).Adj u v := by
  simp only [crossingGraph_adj, noncrossingGraph_adj, switchCut, hu, hv, ↓reduceIte]
  cases c u <;> cases c v <;> simp

lemma switchCut_noncrossing_adj_out_in {W : Type*} [DecidableEq W]
    {H : SimpleGraph W} {c : W → Bool} {U : Finset W} {u v : W}
    (hu : u ∉ U) (hv : v ∈ U) :
    (noncrossingGraph H (switchCut c U)).Adj u v ↔ (crossingGraph H c).Adj u v := by
  simp only [crossingGraph_adj, noncrossingGraph_adj, switchCut, hu, hv, ↓reduceIte]
  cases c u <;> cases c v <;> simp

lemma switchCut_degree_in {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (c : W → Bool) (U : Finset W)
    {x : W} (hx : x ∈ U) :
    (crossingGraph H (switchCut c U)).degree x =
      ((crossingGraph H c).neighborFinset x ∩ U).card +
      ((noncrossingGraph H c).neighborFinset x \ U).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hsplit : (crossingGraph H (switchCut c U)).neighborFinset x =
      ((crossingGraph H c).neighborFinset x ∩ U) ∪
      ((noncrossingGraph H c).neighborFinset x \ U) := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    by_cases hy : y ∈ U
    · rw [switchCut_crossing_adj_in_in hx hy]; simp [hy]
    · rw [switchCut_crossing_adj_in_out hx hy]; simp [hy]
  have hdisj : Disjoint ((crossingGraph H c).neighborFinset x ∩ U)
      ((noncrossingGraph H c).neighborFinset x \ U) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    exact (Finset.mem_sdiff.mp hy2).2 (Finset.mem_inter.mp hy1).2
  rw [hsplit, Finset.card_union_of_disjoint hdisj]

lemma switchCut_degree_out {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (c : W → Bool) (U : Finset W)
    {x : W} (hx : x ∉ U) :
    (crossingGraph H (switchCut c U)).degree x =
      ((noncrossingGraph H c).neighborFinset x ∩ U).card +
      ((crossingGraph H c).neighborFinset x \ U).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hsplit : (crossingGraph H (switchCut c U)).neighborFinset x =
      ((noncrossingGraph H c).neighborFinset x ∩ U) ∪
      ((crossingGraph H c).neighborFinset x \ U) := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    by_cases hy : y ∈ U
    · rw [switchCut_crossing_adj_out_in hx hy]; simp [hy]
    · rw [switchCut_crossing_adj_out_out hx hy]; simp [hy]
  have hdisj : Disjoint ((noncrossingGraph H c).neighborFinset x ∩ U)
      ((crossingGraph H c).neighborFinset x \ U) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    exact (Finset.mem_sdiff.mp hy2).2 (Finset.mem_inter.mp hy1).2
  rw [hsplit, Finset.card_union_of_disjoint hdisj]

lemma switchCut_degree_out_unchanged {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (c : W → Bool) (U : Finset W)
    {x : W} (hx : x ∉ U)
    (hnoF : ∀ u ∈ U, ¬ (crossingGraph H c).Adj x u)
    (hnoN : ∀ u ∈ U, ¬ (noncrossingGraph H c).Adj x u) :
    (crossingGraph H (switchCut c U)).degree x = (crossingGraph H c).degree x := by
  rw [switchCut_degree_out H c U hx]
  have h1 : (noncrossingGraph H c).neighborFinset x ∩ U = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro y hy
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hy
    exact hnoN y hy.2 hy.1
  have h2 : (crossingGraph H c).neighborFinset x \ U = (crossingGraph H c).neighborFinset x := by
    ext y
    simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, and_iff_left_iff_imp]
    intro hadj hyU
    exact hnoF y hyU hadj
  rw [h1, h2, Finset.card_empty, zero_add, SimpleGraph.card_neighborFinset_eq_degree]

lemma isMaxCut_switchCut_of_boundary_le {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {c : W → Bool}
    (hmax : IsMaxCut H c) (U : Finset W)
    (hle : ∑ x ∈ U, ((crossingGraph H c).neighborFinset x \ U).card ≤
      ∑ x ∈ U, ((noncrossingGraph H c).neighborFinset x \ U).card) :
    IsMaxCut H (switchCut c U) := by
  have hloss := switchCut_cutSize_loss_boundary H c U
  have hle' : (∑ x ∈ U, (((crossingGraph H c).neighborFinset x \ U).card : ℤ)) ≤
      ∑ x ∈ U, (((noncrossingGraph H c).neighborFinset x \ U).card : ℤ) := by
    exact_mod_cast hle
  have hmax_le : cutSize H (switchCut c U) ≤ cutSize H c := hmax (switchCut c U)
  have heq : cutSize H (switchCut c U) = cutSize H c := by omega
  intro c'
  rw [heq]
  exact hmax c'

lemma not_boundary_lt_of_isMaxCut {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {c : W → Bool}
    (hmax : IsMaxCut H c) (U : Finset W)
    (hlt : ∑ x ∈ U, ((crossingGraph H c).neighborFinset x \ U).card <
      ∑ x ∈ U, ((noncrossingGraph H c).neighborFinset x \ U).card) :
    False := by
  have hloss := switchCut_cutSize_loss_boundary H c U
  have hlt' : (∑ x ∈ U, (((crossingGraph H c).neighborFinset x \ U).card : ℤ)) <
      ∑ x ∈ U, (((noncrossingGraph H c).neighborFinset x \ U).card : ℤ) := by
    exact_mod_cast hlt
  have hmax_le : cutSize H (switchCut c U) ≤ cutSize H c := hmax (switchCut c U)
  omega

/-- Exterior crossing neighbors of a middle triple are high (`F.degree = 3`), distinct from each
other, and cubic (`H.degree = 3`). -/
lemma middleTriple_ext_props {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {c : W → Bool}
    (htf : H.CliqueFree 3)
    (hdeg : ∀ x, H.degree x = 2 ∨ H.degree x = 3)
    (hports : ∀ p q, H.degree p = 2 → H.degree q = 2 → ¬ H.Adj p q)
    (hnoleaf : ∀ c' : W → Bool, IsMaxCut H c' → ∀ x, 2 ≤ (crossingGraph H c').degree x)
    (hmax : IsMaxCut H c)
    {x r y a b : W} (hmid : IsMiddleTriple H c x r y)
    (hxa : (crossingGraph H c).Adj x a) (har : a ≠ r)
    (hyb : (crossingGraph H c).Adj y b) (hbr : b ≠ r) :
    (crossingGraph H c).degree a = 3 ∧ (crossingGraph H c).degree b = 3 ∧
    H.degree a = 3 ∧ H.degree b = 3 ∧
    (noncrossingGraph H c).degree a = 0 ∧ (noncrossingGraph H c).degree b = 0 ∧
    a ≠ b ∧ c x = c y ∧ c a = c r ∧ c b = c r ∧ c x ≠ c r := by
  obtain ⟨hxy, hrH, hxH, hyH, hxF, hrF, hyF, hxr, hry⟩ := hmid
  have hc_xr : c x ≠ c r := hxr.2
  have hc_ry : c r ≠ c y := hry.2
  have hc_xa : c x ≠ c a := hxa.2
  have hc_yb : c y ≠ c b := hyb.2
  have hc_xy : c x = c y := bool_eq_of_ne_ne hc_xr hc_ry
  have hc_ar : c a = c r := bool_eq_of_ne_ne hc_xa.symm hc_xr
  have hc_br : c b = c r := bool_eq_of_ne_ne hc_yb.symm hc_ry.symm
  have haF3 : (crossingGraph H c).degree a = 3 := by
    have ha_ge := hnoleaf c hmax a
    have ha_le : (crossingGraph H c).degree a ≤ 3 := by
      have := degree_crossing_add_noncrossing H c a
      rcases hdeg a with h | h <;> omega
    by_contra hne3
    have haF2 : (crossingGraph H c).degree a = 2 := by omega
    have hay : a ≠ y := fun h => hc_xa (by rw [h, hc_xy])
    exact maxCut_noleaf_no_four_path htf hdeg hports hnoleaf hmax har hay hxy
      ((crossingGraph H c).symm.symm _ _ hxa) hxr hry haF2 hxF hrF hyF
  have hbF3 : (crossingGraph H c).degree b = 3 := by
    have hb_ge := hnoleaf c hmax b
    have hb_le : (crossingGraph H c).degree b ≤ 3 := by
      have := degree_crossing_add_noncrossing H c b
      rcases hdeg b with h | h <;> omega
    by_contra hne3
    have hbF2 : (crossingGraph H c).degree b = 2 := by omega
    have hbx : b ≠ x := fun h => hc_yb (by rw [h, hc_xy])
    exact maxCut_noleaf_no_four_path htf hdeg hports hnoleaf hmax hbr hbx hxy.symm
      ((crossingGraph H c).symm.symm _ _ hyb) ((crossingGraph H c).symm.symm _ _ hry)
      ((crossingGraph H c).symm.symm _ _ hxr) hbF2 hyF hrF hxF
  obtain ⟨haH, haN⟩ := noleaf_high_is_ordinary hdeg haF3
  obtain ⟨hbH, hbN⟩ := noleaf_high_is_ordinary hdeg hbF3
  have hab : a ≠ b := by
    intro heq
    subst heq
    let U : Finset W := {x, r, y, a}
    have hxr_ne : x ≠ r := (crossingGraph H c).ne_of_adj hxr
    have hry_ne : r ≠ y := (crossingGraph H c).ne_of_adj hry
    have hxa_ne : x ≠ a := (crossingGraph H c).ne_of_adj hxa
    have hya_ne : y ≠ a := (crossingGraph H c).ne_of_adj hyb
    have hnb_x : (crossingGraph H c).neighborFinset x = {r, a} :=
      neighborFinset_eq_pair_of_deg_two hxF har.symm hxr hxa
    have hnb_r : (crossingGraph H c).neighborFinset r = {x, y} :=
      neighborFinset_eq_pair_of_deg_two hrF hxy ((crossingGraph H c).symm.symm _ _ hxr) hry
    have hnb_y : (crossingGraph H c).neighborFinset y = {r, a} :=
      neighborFinset_eq_pair_of_deg_two hyF har.symm ((crossingGraph H c).symm.symm _ _ hry) hyb
    have hF_x : ((crossingGraph H c).neighborFinset x \ U).card = 0 := by
      rw [hnb_x, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
      intro z hz; simp only [U, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
    have hF_r : ((crossingGraph H c).neighborFinset r \ U).card = 0 := by
      rw [hnb_r, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
      intro z hz; simp only [U, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
    have hF_y : ((crossingGraph H c).neighborFinset y \ U).card = 0 := by
      rw [hnb_y, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
      intro z hz; simp only [U, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
    have hF_a : ((crossingGraph H c).neighborFinset a \ U).card ≤ 1 := by
      have hsub : ({x, y} : Finset W) ⊆ (crossingGraph H c).neighborFinset a ∩ U := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
        rcases hz with rfl | rfl
        · exact ⟨(crossingGraph H c).symm.symm _ _ hxa, by simp [U]⟩
        · exact ⟨(crossingGraph H c).symm.symm _ _ hyb, by simp [U]⟩
      have h2 : 2 ≤ ((crossingGraph H c).neighborFinset a ∩ U).card := by
        calc 2 = ({x, y} : Finset W).card := (Finset.card_pair hxy).symm
          _ ≤ _ := Finset.card_le_card hsub
      have hpart := Finset.card_inter_add_card_sdiff ((crossingGraph H c).neighborFinset a) U
      rw [SimpleGraph.card_neighborFinset_eq_degree, haF3] at hpart
      omega
    obtain ⟨mx, hmx, _, _, _⟩ := noleaf_low_ordinary_exists_mate hdeg (hnoleaf c hmax) hxH hxF
    obtain ⟨my, hmy, _, _, _⟩ := noleaf_low_ordinary_exists_mate hdeg (hnoleaf c hmax) hyH hyF
    have hmx_not : mx ∉ U := by
      simp only [U, Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨(noncrossingGraph H c).ne_of_adj hmx |>.symm,
        fun h => hc_xr (hmx.2.trans (h ▸ rfl)),
        fun h => not_adj_of_cliqueFree_three htf hxr.1 hry.1 (h ▸ hmx.1),
        fun h => hc_xa (hmx.2.trans (h ▸ rfl))⟩
    have hmy_not : my ∉ U := by
      simp only [U, Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h => not_adj_of_cliqueFree_three htf hxr.1 hry.1 (H.symm.symm _ _ (h ▸ hmy.1)),
        fun h => hc_ry.symm (hmy.2.trans (h ▸ rfl)),
        (noncrossingGraph H c).ne_of_adj hmy |>.symm,
        fun h => hc_yb (hmy.2.trans (h ▸ rfl))⟩
    have hN_x : 1 ≤ ((noncrossingGraph H c).neighborFinset x \ U).card :=
      Finset.card_pos.mpr ⟨mx, Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hmx, hmx_not⟩⟩
    have hN_y : 1 ≤ ((noncrossingGraph H c).neighborFinset y \ U).card :=
      Finset.card_pos.mpr ⟨my, Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hmy, hmy_not⟩⟩
    have h1 : x ∉ ({r, y, a} : Finset W) := by simp [hxr_ne, hxy, hxa_ne]
    have h2 : r ∉ ({y, a} : Finset W) := by simp [hry_ne, har.symm]
    have hsum_eq : ∀ f : W → ℕ, ∑ z ∈ U, f z = f x + f r + f y + f a := by
      intro f
      change ∑ z ∈ insert x (insert r ({y, a} : Finset W)), f z = _
      rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_pair hya_ne]
      omega
    have hsumF : ∑ z ∈ U, ((crossingGraph H c).neighborFinset z \ U).card ≤ 1 := by
      rw [hsum_eq]; omega
    have hsumN : 2 ≤ ∑ z ∈ U, ((noncrossingGraph H c).neighborFinset z \ U).card := by
      rw [hsum_eq]; omega
    exact not_boundary_lt_of_isMaxCut hmax U (by omega)
  exact ⟨haF3, hbF3, haH, hbH, haN, hbN, hab, hc_xy, hc_ar, hc_br, hc_xr⟩

/-- Switching a middle triple `U = {x, r, y}` is a zero-loss move, producing another maximum cut
in which `x - r - y` remains a middle triple with exterior crossing neighbors equal to the former
noncrossing mates `mx, my` of `x, y`. -/
lemma switch_middleTriple_isMaxCut {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {c : W → Bool}
    (htf : H.CliqueFree 3)
    (hdeg : ∀ x, H.degree x = 2 ∨ H.degree x = 3)
    (hports : ∀ p q, H.degree p = 2 → H.degree q = 2 → ¬ H.Adj p q)
    (hnoleaf : ∀ c' : W → Bool, IsMaxCut H c' → ∀ x, 2 ≤ (crossingGraph H c').degree x)
    (hmax : IsMaxCut H c)
    {x r y a b mx my : W} (hmid : IsMiddleTriple H c x r y)
    (hxa : (crossingGraph H c).Adj x a) (har : a ≠ r)
    (hyb : (crossingGraph H c).Adj y b) (hbr : b ≠ r)
    (hmx : (noncrossingGraph H c).Adj x mx) (hmy : (noncrossingGraph H c).Adj y my) :
    IsMaxCut H (switchCut c {x, r, y}) ∧
    IsMiddleTriple H (switchCut c {x, r, y}) x r y ∧
    (crossingGraph H (switchCut c {x, r, y})).Adj x mx ∧
    (crossingGraph H (switchCut c {x, r, y})).Adj y my ∧
    mx ≠ r ∧ my ≠ r ∧ mx ≠ my ∧
    (crossingGraph H (switchCut c {x, r, y})).degree a = 2 ∧
    (crossingGraph H (switchCut c {x, r, y})).degree b = 2 ∧
    (crossingGraph H (switchCut c {x, r, y})).degree mx = 3 ∧
    (crossingGraph H (switchCut c {x, r, y})).degree my = 3 := by
  obtain ⟨haF3, hbF3, haH, hbH, haN, hbN, hab, hc_xy, hc_ar, hc_br, hc_xr⟩ :=
    middleTriple_ext_props htf hdeg hports hnoleaf hmax hmid hxa har hyb hbr
  obtain ⟨hxy, hrH, hxH, hyH, hxF, hrF, hyF, hxr, hry⟩ := hmid
  let U : Finset W := {x, r, y}
  have hxr_ne : x ≠ r := (crossingGraph H c).ne_of_adj hxr
  have hry_ne : r ≠ y := (crossingGraph H c).ne_of_adj hry
  have hsub : ∀ z, H.degree z ≤ 3 := fun z => by rcases hdeg z with h | h <;> omega
  have hmx_not : mx ∉ U := by
    simp only [U, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨(noncrossingGraph H c).ne_of_adj hmx |>.symm,
      fun h => hc_xr (hmx.2.trans (h ▸ rfl)),
      fun h => not_adj_of_cliqueFree_three htf hxr.1 hry.1 (h ▸ hmx.1)⟩
  have hmy_not : my ∉ U := by
    simp only [U, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => not_adj_of_cliqueFree_three htf hxr.1 hry.1 (H.symm.symm _ _ (h ▸ hmy.1)),
      fun h => hc_xr (hc_xy.trans (hmy.2.trans (h ▸ rfl))),
      (noncrossingGraph H c).ne_of_adj hmy |>.symm⟩
  have ha_not : a ∉ U := by
    simp only [U, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨(crossingGraph H c).ne_of_adj hxa |>.symm, har,
      fun h => hc_xr (hc_xy.trans (h ▸ hc_ar))⟩
  have hb_not : b ∉ U := by
    simp only [U, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hc_xr (h ▸ hc_br), hbr, (crossingGraph H c).ne_of_adj hyb |>.symm⟩
  have hnb_x : (crossingGraph H c).neighborFinset x = {r, a} :=
    neighborFinset_eq_pair_of_deg_two hxF har.symm hxr hxa
  have hnb_r : (crossingGraph H c).neighborFinset r = {x, y} :=
    neighborFinset_eq_pair_of_deg_two hrF hxy ((crossingGraph H c).symm.symm _ _ hxr) hry
  have hnb_y : (crossingGraph H c).neighborFinset y = {r, b} :=
    neighborFinset_eq_pair_of_deg_two hyF hbr.symm ((crossingGraph H c).symm.symm _ _ hry) hyb
  have hF_x : ((crossingGraph H c).neighborFinset x \ U).card = 1 := by
    have heq : (crossingGraph H c).neighborFinset x \ U = {a} := by
      rw [hnb_x]; ext z
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hz⟩
        · exact (hz (by simp [U])).elim
        · rfl
      · rintro rfl; exact ⟨Or.inr rfl, ha_not⟩
    rw [heq, Finset.card_singleton]
  have hF_r : ((crossingGraph H c).neighborFinset r \ U).card = 0 := by
    rw [hnb_r, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
    intro z hz; simp only [U, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
  have hF_y : ((crossingGraph H c).neighborFinset y \ U).card = 1 := by
    have heq : (crossingGraph H c).neighborFinset y \ U = {b} := by
      rw [hnb_y]; ext z
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hz⟩
        · exact (hz (by simp [U])).elim
        · rfl
      · rintro rfl; exact ⟨Or.inr rfl, hb_not⟩
    rw [heq, Finset.card_singleton]
  have hN_x : 1 ≤ ((noncrossingGraph H c).neighborFinset x \ U).card :=
    Finset.card_pos.mpr ⟨mx, Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hmx, hmx_not⟩⟩
  have hN_y : 1 ≤ ((noncrossingGraph H c).neighborFinset y \ U).card :=
    Finset.card_pos.mpr ⟨my, Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hmy, hmy_not⟩⟩
  have h1 : x ∉ ({r, y} : Finset W) := by simp [hxr_ne, hxy]
  have hsum_eq : ∀ f : W → ℕ, ∑ z ∈ U, f z = f x + f r + f y := by
    intro f
    change ∑ z ∈ insert x ({r, y} : Finset W), f z = _
    rw [Finset.sum_insert h1, Finset.sum_pair hry_ne]
    omega
  have hmax' : IsMaxCut H (switchCut c U) := by
    apply isMaxCut_switchCut_of_boundary_le hmax U
    rw [hsum_eq, hsum_eq]
    omega
  have hx_in : x ∈ U := by simp [U]
  have hr_in : r ∈ U := by simp [U]
  have hy_in : y ∈ U := by simp [U]
  have hxF' : (crossingGraph H (switchCut c U)).degree x = 2 := by
    rw [switchCut_degree_in H c U hx_in]
    have h1' : (crossingGraph H c).neighborFinset x ∩ U = {r} := by
      rw [hnb_x]; ext z
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hz⟩
        · rfl
        · exact (ha_not hz).elim
      · rintro rfl; exact ⟨Or.inl rfl, hr_in⟩
    have h2' : (noncrossingGraph H c).neighborFinset x \ U = {mx} := by
      ext z
      simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      constructor
      · rintro ⟨hz, _⟩; exact maxCut_noncrossing_matching hsub hmax hz hmx
      · rintro rfl; exact ⟨hmx, hmx_not⟩
    rw [h1', h2', Finset.card_singleton, Finset.card_singleton]
  have hrF' : (crossingGraph H (switchCut c U)).degree r = 2 :=
    (noleaf_port_nc_deg_zero (hnoleaf _ hmax') hrH).1
  have hyF' : (crossingGraph H (switchCut c U)).degree y = 2 := by
    rw [switchCut_degree_in H c U hy_in]
    have h1' : (crossingGraph H c).neighborFinset y ∩ U = {r} := by
      rw [hnb_y]; ext z
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hz⟩
        · rfl
        · exact (hb_not hz).elim
      · rintro rfl; exact ⟨Or.inl rfl, hr_in⟩
    have h2' : (noncrossingGraph H c).neighborFinset y \ U = {my} := by
      ext z
      simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      constructor
      · rintro ⟨hz, _⟩; exact maxCut_noncrossing_matching hsub hmax hz hmy
      · rintro rfl; exact ⟨hmy, hmy_not⟩
    rw [h1', h2', Finset.card_singleton, Finset.card_singleton]
  have hmid' : IsMiddleTriple H (switchCut c U) x r y :=
    ⟨hxy, hrH, hxH, hyH, hxF', hrF', hyF',
      (switchCut_crossing_adj_in_in hx_in hr_in).mpr hxr,
      (switchCut_crossing_adj_in_in hr_in hy_in).mpr hry⟩
  have haF' : (crossingGraph H (switchCut c U)).degree a = 2 := by
    rw [switchCut_degree_out H c U ha_not]
    have hN0 : ((noncrossingGraph H c).neighborFinset a ∩ U).card = 0 := by
      have h := Finset.card_le_card (Finset.inter_subset_left (s₁ := (noncrossingGraph H c).neighborFinset a) (s₂ := U))
      rw [SimpleGraph.card_neighborFinset_eq_degree, haN] at h; omega
    have hF1 : (crossingGraph H c).neighborFinset a ∩ U = {x} := by
      ext z
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      constructor
      · rintro ⟨hz, hzU⟩
        simp only [U, Finset.mem_insert, Finset.mem_singleton] at hzU
        rcases hzU with rfl | rfl | rfl
        · rfl
        · exact (hz.2 hc_ar).elim
        · have hyz : a ∈ ({r, b} : Finset W) :=
            hnb_y ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr ((crossingGraph H c).symm.symm _ _ hz)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hyz
          rcases hyz with rfl | rfl
          · exact (har rfl).elim
          · exact (hab rfl).elim
      · rintro rfl; exact ⟨(crossingGraph H c).symm.symm _ _ hxa, hx_in⟩
    have hpart := Finset.card_inter_add_card_sdiff ((crossingGraph H c).neighborFinset a) U
    rw [SimpleGraph.card_neighborFinset_eq_degree, haF3, hF1, Finset.card_singleton] at hpart
    omega
  have hbF' : (crossingGraph H (switchCut c U)).degree b = 2 := by
    rw [switchCut_degree_out H c U hb_not]
    have hN0 : ((noncrossingGraph H c).neighborFinset b ∩ U).card = 0 := by
      have h := Finset.card_le_card (Finset.inter_subset_left (s₁ := (noncrossingGraph H c).neighborFinset b) (s₂ := U))
      rw [SimpleGraph.card_neighborFinset_eq_degree, hbN] at h; omega
    have hF1 : (crossingGraph H c).neighborFinset b ∩ U = {y} := by
      ext z
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      constructor
      · rintro ⟨hz, hzU⟩
        simp only [U, Finset.mem_insert, Finset.mem_singleton] at hzU
        rcases hzU with rfl | rfl | rfl
        · have hxz : b ∈ ({r, a} : Finset W) :=
            hnb_x ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr ((crossingGraph H c).symm.symm _ _ hz)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxz
          rcases hxz with rfl | rfl
          · exact (hbr rfl).elim
          · exact (hab rfl).elim
        · exact (hz.2 hc_br).elim
        · rfl
      · rintro rfl; exact ⟨(crossingGraph H c).symm.symm _ _ hyb, hy_in⟩
    have hpart := Finset.card_inter_add_card_sdiff ((crossingGraph H c).neighborFinset b) U
    rw [SimpleGraph.card_neighborFinset_eq_degree, hbF3, hF1, Finset.card_singleton] at hpart
    omega
  have hmx_r : mx ≠ r := fun h => hmx_not (h ▸ hr_in)
  have hmy_r : my ≠ r := fun h => hmy_not (h ▸ hr_in)
  have hmx_adj' : (crossingGraph H (switchCut c U)).Adj x mx :=
    (switchCut_crossing_adj_in_out hx_in hmx_not).mpr hmx
  have hmy_adj' : (crossingGraph H (switchCut c U)).Adj y my :=
    (switchCut_crossing_adj_in_out hy_in hmy_not).mpr hmy
  obtain ⟨hmxF', hmyF', _, _, _, _, hmx_my, _, _, _, _⟩ :=
    middleTriple_ext_props htf hdeg hports hnoleaf hmax' hmid' hmx_adj' hmx_r hmy_adj' hmy_r
  exact ⟨hmax', hmid', hmx_adj', hmy_adj', hmx_r, hmy_r, hmx_my, haF', hbF', hmxF', hmyF'⟩

end DeletedCubicHelpers

/-! ## 5. Proposition 5.1 (`prop:antipodal`): Antipodal Two-Port Crossing Hexagon -/

section AntipodalHexagon

private lemma bool_eq_or_eq {a b c : Bool} (h : b ≠ c) : a = b ∨ a = c := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- One-vertex test graph `L` on `Option {u : W // u ∉ Hex}`: `F[E]` plus a new vertex `none`
adjacent to `p` and `q`. -/
private def oneVertexTestGraph {W : Type*} [DecidableEq W]
    (F : SimpleGraph W) (Hex : Finset W) (p q : W) :
    SimpleGraph (Option {u : W // u ∉ Hex}) where
  Adj u v :=
    match u, v with
    | some a, some b => F.Adj a.1 b.1
    | none, some b => b.1 = p ∨ b.1 = q
    | some a, none => a.1 = p ∨ a.1 = q
    | none, none => False
  symm := ⟨fun u v h => by
    cases u with
    | none =>
      cases v with
      | none => exact h
      | some _ => exact h
    | some _ =>
      cases v with
      | none => exact h
      | some _ => exact F.symm.symm _ _ h⟩
  loopless := ⟨fun u h => by
    cases u with
    | none => exact h
    | some a => exact F.loopless.irrefl _ h⟩

private instance instDecidableRelOneVertexTestGraph {W : Type*} [DecidableEq W]
    (F : SimpleGraph W) [DecidableRel F.Adj] (Hex : Finset W) (p q : W) :
    DecidableRel (oneVertexTestGraph F Hex p q).Adj := fun u v => by
  cases u <;> cases v <;> unfold oneVertexTestGraph <;> dsimp <;> infer_instance

/-- Bipartition coloring of `oneVertexTestGraph`. -/
private def oneVertexCut {W : Type*} (c : W → Bool) (r : W) (Hex : Finset W) :
    Option {u : W // u ∉ Hex} → Bool
  | none => c r
  | some u => c u.1

/-- Bundled structural data for an antipodal two-port crossing hexagon `r - x - a - w - b - y - r`. -/
private structure AntipodalHexData {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V)
    (c : {x : V | x ≠ v} → Bool) (x r y a b w : {x : V | x ≠ v}) where
  p : {x : V | x ≠ v}
  q : {x : V | x ≠ v}
  cm : {x : V | x ≠ v}
  dm : {x : V | x ≠ v}
  haF3 : (crossingGraph (G.induce {x : V | x ≠ v}) c).degree a = 3
  hbF3 : (crossingGraph (G.induce {x : V | x ≠ v}) c).degree b = 3
  hwF2 : (crossingGraph (G.induce {x : V | x ≠ v}) c).degree w = 2
  haH : (G.induce {x : V | x ≠ v}).degree a = 3
  hbH : (G.induce {x : V | x ≠ v}).degree b = 3
  haN : (noncrossingGraph (G.induce {x : V | x ≠ v}) c).degree a = 0
  hbN : (noncrossingGraph (G.induce {x : V | x ≠ v}) c).degree b = 0
  hrN0 : (noncrossingGraph (G.induce {x : V | x ≠ v}) c).degree r = 0
  hwN0 : (noncrossingGraph (G.induce {x : V | x ≠ v}) c).degree w = 0
  hHex6 : ({r, x, a, w, b, y} : Finset {x : V | x ≠ v}).card = 6
  hc_xy : c x = c y
  hc_wx : c w = c x
  hc_ar : c a = c r
  hc_br : c b = c r
  hc_xr : c x ≠ c r
  hap : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj a p
  hpx : p ≠ x
  hpw : p ≠ w
  hnb_a : (crossingGraph (G.induce {x : V | x ≠ v}) c).neighborFinset a = {x, w, p}
  hbq : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj b q
  hqy : q ≠ y
  hqw : q ≠ w
  hnb_b : (crossingGraph (G.induce {x : V | x ≠ v}) c).neighborFinset b = {y, w, q}
  hcm : (noncrossingGraph (G.induce {x : V | x ≠ v}) c).Adj x cm
  hdm : (noncrossingGraph (G.induce {x : V | x ≠ v}) c).Adj y dm
  hcm_dm : cm ≠ dm
  hp_not : p ∉ ({r, x, a, w, b, y} : Finset {x : V | x ≠ v})
  hq_not : q ∉ ({r, x, a, w, b, y} : Finset {x : V | x ≠ v})
  hcm_not : cm ∉ ({r, x, a, w, b, y} : Finset {x : V | x ≠ v})
  hdm_not : dm ∉ ({r, x, a, w, b, y} : Finset {x : V | x ≠ v})
  hpq : p ≠ q
  hp_cm : p ≠ cm
  hq_dm : q ≠ dm
  hpH : (G.induce {x : V | x ≠ v}).degree p = 3
  hqH : (G.induce {x : V | x ≠ v}).degree q = 3
  hc_px : c p = c x
  hc_qx : c q = c x
  hc_cm : c cm = c x
  hc_dm : c dm = c x
  hp_not_dm : p ≠ dm → (crossingGraph (G.induce {x : V | x ≠ v}) c).degree p = 3
  hq_not_cm : q ≠ cm → (crossingGraph (G.induce {x : V | x ≠ v}) c).degree q = 3
  hp_eq_dm : p = dm → (crossingGraph (G.induce {x : V | x ≠ v}) c).degree p = 2 ∧
    ∀ t, (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj p t → t ≠ a →
      (crossingGraph (G.induce {x : V | x ≠ v}) c).degree t = 3 ∨
      (G.induce {x : V | x ≠ v}).degree t = 2
  hq_eq_cm : q = cm → (crossingGraph (G.induce {x : V | x ≠ v}) c).degree q = 2 ∧
    ∀ s, (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj q s → s ≠ b →
      (crossingGraph (G.induce {x : V | x ≠ v}) c).degree s = 3 ∨
      (G.induce {x : V | x ≠ v}).degree s = 2
  hk3 : 3 ≤ k12IsolationNumber G

/-- Helper: if `p` is low ordinary adjacent in `F` to `a` (which is high with `F`-neighbors `{x, w, p}`
where `r - x - a - w` is a path with `r, w` ports, `x` low ordinary with mate `cm ≠ p`), then any
other `F`-neighbor `t ≠ a` of `p` is either high or a port. -/
private lemma antipodal_overlap_ext_high_or_port {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (htf : H.CliqueFree 3)
    (hdeg : ∀ z, H.degree z = 2 ∨ H.degree z = 3)
    (hports : ∀ p₁ p₂, H.degree p₁ = 2 → H.degree p₂ = 2 → ¬ H.Adj p₁ p₂)
    (hnoleaf : ∀ c' : W → Bool, IsMaxCut H c' → ∀ z, 2 ≤ (crossingGraph H c').degree z)
    {c : W → Bool} (hmax : IsMaxCut H c)
    {r x a w p cm : W}
    (hrH : H.degree r = 2) (hwH : H.degree w = 2)
    (hxF : (crossingGraph H c).degree x = 2)
    (haF3 : (crossingGraph H c).degree a = 3)
    (haN0 : (noncrossingGraph H c).degree a = 0)
    (hpH : H.degree p = 3) (hpF2 : (crossingGraph H c).degree p = 2)
    (hxr : (crossingGraph H c).Adj x r) (hxa : (crossingGraph H c).Adj x a)
    (hwa : (crossingGraph H c).Adj w a) (hap : (crossingGraph H c).Adj a p)
    (har : a ≠ r) (hwr : w ≠ r) (hwx : w ≠ x) (hpx : p ≠ x) (hpw : p ≠ w)
    (hpr : p ≠ r) (hp_cm : p ≠ cm)
    (hnb_x : (crossingGraph H c).neighborFinset x = {r, a})
    (hnb_a : (crossingGraph H c).neighborFinset a = {x, w, p})
    (hcm : (noncrossingGraph H c).Adj x cm)
    (hc_xr : c x ≠ c r) (hc_px : c p = c x) (hc_cm : c cm = c x) :
    ∀ t, (crossingGraph H c).Adj p t → t ≠ a →
      (crossingGraph H c).degree t = 3 ∨ H.degree t = 2 := by
  set F := crossingGraph H c
  set N := noncrossingGraph H c
  have hsub : ∀ z, H.degree z ≤ 3 := fun z => by rcases hdeg z with h | h <;> omega
  intro t hpt hta
  by_contra hbad
  push Not at hbad
  have htH : H.degree t = 3 := by rcases hdeg t with h2 | h3; exact (hbad.2 h2).elim; exact h3
  have hbad1 : F.degree t ≠ 3 := hbad.1
  have htF2 : F.degree t = 2 := by
    have h1 : 2 ≤ F.degree t := hnoleaf c hmax t
    have h2 : F.degree t + N.degree t = H.degree t := degree_crossing_add_noncrossing H c t
    omega
  have hpt_ne : p ≠ t := F.ne_of_adj hpt
  have hloss0 : (∑ z ∈ ({p, t} : Finset W), switchSlack H c z) -
      2 * (edgeCountIn F {p, t} : ℤ) + 2 * (edgeCountIn N {p, t} : ℤ) = 0 := by
    rw [Finset.sum_pair hpt_ne, edgeCountIn_pair F hpt_ne, edgeCountIn_pair N hpt_ne,
      if_pos hpt, if_neg (fun h : N.Adj p t => hpt.2 h.2)]
    have hsp : F.degree p + N.degree p = H.degree p := degree_crossing_add_noncrossing H c p
    have hst : F.degree t + N.degree t = H.degree t := degree_crossing_add_noncrossing H c t
    have hpF2' : F.degree p = 2 := hpF2
    unfold switchSlack
    change ((F.degree p : ℤ) - (N.degree p : ℤ)) + ((F.degree t : ℤ) - (N.degree t : ℤ)) - 2 * 1 + 2 * 0 = 0
    omega
  have hmax_pt : IsMaxCut H (switchCut c {p, t}) :=
    isMaxCut_switchCut_of_loss_eq_zero hmax hloss0
  have hc_tr : c t = c r := bool_eq_of_ne_ne hpt.2.symm (hc_px.symm ▸ hc_xr)
  have htr : t ≠ r := fun h => by rw [h] at htH; omega
  have htx : t ≠ x := fun h => hc_xr (h ▸ hc_tr)
  have htw : t ≠ w := fun h => by rw [h] at htH; omega
  have hr_not : r ∉ ({p, t} : Finset W) := by simp [hpr.symm, htr.symm]
  have hx_not : x ∉ ({p, t} : Finset W) := by simp [hpx.symm, htx.symm]
  have ha_not : a ∉ ({p, t} : Finset W) := by simp [(F.ne_of_adj hap), hta.symm]
  have hw_not : w ∉ ({p, t} : Finset W) := by simp [hpw.symm, htw.symm]
  have hrF' : (crossingGraph H (switchCut c {p, t})).degree r = 2 :=
    (noleaf_port_nc_deg_zero (hnoleaf _ hmax_pt) hrH).1
  have hwF' : (crossingGraph H (switchCut c {p, t})).degree w = 2 :=
    (noleaf_port_nc_deg_zero (hnoleaf _ hmax_pt) hwH).1
  have hxF' : (crossingGraph H (switchCut c {p, t})).degree x = 2 := by
    rw [switchCut_degree_out_unchanged H c {p, t} hx_not]
    · exact hxF
    · intro u hu hxu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      have hu_mem : u ∈ ({r, a} : Finset W) := hnb_x ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr hxu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem
      rcases hu with hu1 | hu1 <;> rcases hu_mem with hu2 | hu2
      · exact hpr (hu1.symm.trans hu2)
      · exact (F.ne_of_adj hap) (hu2.symm.trans hu1)
      · exact htr (hu1.symm.trans hu2)
      · exact hta (hu1.symm.trans hu2)
    · intro u hu hxu
      have hucm : u = cm := maxCut_noncrossing_matching hsub hmax hxu hcm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with hu1 | hu1
      · exact hp_cm (hu1.symm.trans hucm)
      · exact hc_xr (hc_cm.symm.trans ((hu1.symm.trans hucm) ▸ hc_tr))
  have haF' : (crossingGraph H (switchCut c {p, t})).degree a = 2 := by
    rw [switchCut_degree_out H c {p, t} ha_not]
    have hN0 : (N.neighborFinset a ∩ {p, t}).card = 0 := by
      have h := Finset.card_le_card (Finset.inter_subset_left (s₁ := N.neighborFinset a) (s₂ := {p, t}))
      rw [SimpleGraph.card_neighborFinset_eq_degree, haN0] at h; omega
    have hF1 : F.neighborFinset a ∩ {p, t} = {p} := by
      rw [hnb_a]; ext z
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h1 | h1 | h1, h2 | h2⟩
        · exact (hpx (h2.symm.trans h1)).elim
        · exact (htx (h2.symm.trans h1)).elim
        · exact (hpw (h2.symm.trans h1)).elim
        · exact (htw (h2.symm.trans h1)).elim
        · exact h1
        · exact (hpt_ne (h1.symm.trans h2)).elim
      · intro hz; exact ⟨Or.inr (Or.inr hz), Or.inl hz⟩
    have hpart := Finset.card_inter_add_card_sdiff (F.neighborFinset a) {p, t}
    rw [SimpleGraph.card_neighborFinset_eq_degree, haF3, hF1, Finset.card_singleton] at hpart
    change (N.neighborFinset a ∩ {p, t}).card + (F.neighborFinset a \ {p, t}).card = 2
    omega
  exact maxCut_noleaf_no_four_path htf hdeg hports hnoleaf hmax_pt
    har.symm hwr.symm hwx.symm
    ((switchCut_crossing_adj_out_out hr_not hx_not).mpr (F.symm.symm _ _ hxr))
    ((switchCut_crossing_adj_out_out hx_not ha_not).mpr hxa)
    ((switchCut_crossing_adj_out_out ha_not hw_not).mpr (F.symm.symm _ _ hwa))
    hrF' hxF' haF' hwF'

/-- Basic structural properties of an antipodal two-port crossing hexagon `r - x - a - w - b - y - r`. -/
private lemma antipodal_hexagon_basics {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (htfG : G.CliqueFree 3) (hcubicG : G.IsRegularOfDegree 3)
    (htight : 4 * k12IsolationNumber G = Fintype.card V)
    (v : V)
    (hnoleaf : ∀ c' : {x : V | x ≠ v} → Bool, IsMaxCut (G.induce {x : V | x ≠ v}) c' →
      ∀ x, 2 ≤ (crossingGraph (G.induce {x : V | x ≠ v}) c').degree x)
    {c : {x : V | x ≠ v} → Bool}
    (hmax : IsMaxCut (G.induce {x : V | x ≠ v}) c)
    {x r y a b w : {x : V | x ≠ v}}
    (hmid : IsMiddleTriple (G.induce {x : V | x ≠ v}) c x r y)
    (hxa : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj x a) (har : a ≠ r)
    (hyb : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj y b) (hbr : b ≠ r)
    (hab : a ≠ b) (hwr : w ≠ r) (hwH : (G.induce {x : V | x ≠ v}).degree w = 2)
    (hwa : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj w a)
    (hwb : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj w b) :
    Nonempty (AntipodalHexData G v c x r y a b w) := by
  set H := G.induce {x : V | x ≠ v}
  set F := crossingGraph H c
  set N := noncrossingGraph H c
  set Hex : Finset {x : V | x ≠ v} := {r, x, a, w, b, y}
  have htf : H.CliqueFree 3 := induce_ne_cliqueFree_three htfG v
  have hdeg : ∀ z, H.degree z = 2 ∨ H.degree z = 3 := induce_ne_degree_two_or_three hcubicG v
  have hsub : ∀ z, H.degree z ≤ 3 := induce_ne_subcubic hcubicG v
  have hports : ∀ p₁ p₂, H.degree p₁ = 2 → H.degree p₂ = 2 → ¬ H.Adj p₁ p₂ :=
    induce_ne_ports_indep htfG hcubicG v
  obtain ⟨haF3, hbF3, haH, hbH, haN, hbN, _, hc_xy, hc_ar, hc_br, hc_xr⟩ :=
    middleTriple_ext_props htf hdeg hports hnoleaf hmax hmid hxa har hyb hbr
  obtain ⟨hxy, hrH, hxH, hyH, hxF, hrF, hyF, hxr, hry⟩ := hmid
  have hwH' : H.degree w = 2 := hwH
  have haN' : N.degree a = 0 := haN
  have hbN' : N.degree b = 0 := hbN
  obtain ⟨hrF2, hrN0⟩ := noleaf_port_nc_deg_zero (hnoleaf c hmax) hrH
  obtain ⟨hwF2, hwN0⟩ := noleaf_port_nc_deg_zero (hnoleaf c hmax) hwH
  have hrN0' : N.degree r = 0 := hrN0
  have hwN0' : N.degree w = 0 := hwN0
  have hc_wx : c w = c x := bool_eq_of_ne_ne hwa.2 (hc_ar.symm ▸ hc_xr.symm)
  have hwx : w ≠ x := fun h => by rw [h] at hwH; omega
  have hwy : w ≠ y := fun h => by rw [h] at hwH; omega
  have h1 : r ∉ ({x, a, w, b, y} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hc_xr (h ▸ rfl), har.symm, hwr.symm, hbr.symm,
      fun h => hc_xr (hc_xy.trans (h ▸ rfl))⟩
  have h2 : x ∉ ({a, w, b, y} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨F.ne_of_adj hxa, hwx.symm, fun h => hc_xr (h ▸ hc_br), hxy⟩
  have h3 : a ∉ ({w, b, y} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨(F.ne_of_adj hwa).symm, hab, fun h => hc_xr (hc_xy.trans (h ▸ hc_ar))⟩
  have h4 : w ∉ ({b, y} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨F.ne_of_adj hwb, hwy⟩
  have h5 : b ≠ y := (F.ne_of_adj hyb).symm
  have hHex6 : Hex.card = 6 := by
    change (insert r (insert x (insert a (insert w ({b, y} : Finset _))))).card = 6
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_insert_of_notMem h3, Finset.card_insert_of_notMem h4, Finset.card_pair h5]
  obtain ⟨p, hap, hpx, hpw⟩ := exists_third_neighbor_of_deg_three haF3 (a := x) (b := w)
  obtain ⟨q, hbq, hqy, hqw⟩ := exists_third_neighbor_of_deg_three hbF3 (a := y) (b := w)
  have hnb_a : F.neighborFinset a = {x, w, p} :=
    neighborFinset_eq_triple_of_deg_three haF3 hwx.symm hpx.symm hpw.symm
      (F.symm.symm _ _ hxa) (F.symm.symm _ _ hwa) hap
  have hnb_b : F.neighborFinset b = {y, w, q} :=
    neighborFinset_eq_triple_of_deg_three hbF3 hwy.symm hqy.symm hqw.symm
      (F.symm.symm _ _ hyb) (F.symm.symm _ _ hwb) hbq
  have hnb_x : F.neighborFinset x = {r, a} :=
    neighborFinset_eq_pair_of_deg_two hxF har.symm hxr hxa
  have hnb_r : F.neighborFinset r = {x, y} :=
    neighborFinset_eq_pair_of_deg_two hrF hxy (F.symm.symm _ _ hxr) hry
  have hnb_w : F.neighborFinset w = {a, b} :=
    neighborFinset_eq_pair_of_deg_two hwF2 hab hwa hwb
  have hnb_y : F.neighborFinset y = {r, b} :=
    neighborFinset_eq_pair_of_deg_two hyF hbr.symm (F.symm.symm _ _ hry) hyb
  have hc_px : c p = c x := bool_eq_of_ne_ne hap.2.symm (hc_ar.symm ▸ hc_xr.symm)
  have hc_qx : c q = c x := bool_eq_of_ne_ne hbq.2.symm (hc_br.symm ▸ hc_xr.symm)
  obtain ⟨cm, hcm, hcmH, hcmF, _⟩ := noleaf_low_ordinary_exists_mate hdeg (hnoleaf c hmax) hxH hxF
  obtain ⟨dm, hdm, hdmH, hdmF, _⟩ := noleaf_low_ordinary_exists_mate hdeg (hnoleaf c hmax) hyH hyF
  have hc_cm : c cm = c x := hcm.2.symm
  have hc_dm : c dm = c x := hdm.2.symm.trans hc_xy.symm
  have hcm_dm : cm ≠ dm := fun heq =>
    hxy (maxCut_noncrossing_matching hsub hmax (N.symm.symm _ _ hcm) (heq ▸ N.symm.symm _ _ hdm))
  have hpy : p ≠ y := by
    intro heq
    have ha_in_y : a ∈ ({r, b} : Finset _) :=
      hnb_y ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr (heq ▸ F.symm.symm _ _ hap)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in_y
    rcases ha_in_y with h | h; exact har h; exact hab h
  have hqx : q ≠ x := by
    intro heq
    have hb_in_x : b ∈ ({r, a} : Finset _) :=
      hnb_x ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr (heq ▸ F.symm.symm _ _ hbq)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb_in_x
    rcases hb_in_x with h | h; exact hbr h; exact hab h.symm
  have hp_not : p ∉ Hex := by
    simp only [Hex, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hc_xr (hc_px.symm.trans (h ▸ rfl)), hpx,
      fun h => hc_xr (hc_px.symm.trans (h ▸ hc_ar)), hpw,
      fun h => hc_xr (hc_px.symm.trans (h ▸ hc_br)), hpy⟩
  have hq_not : q ∉ Hex := by
    simp only [Hex, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hc_xr (hc_qx.symm.trans (h ▸ rfl)), hqx,
      fun h => hc_xr (hc_qx.symm.trans (h ▸ hc_ar)), hqw,
      fun h => hc_xr (hc_qx.symm.trans (h ▸ hc_br)), hqy⟩
  have hcm_not : cm ∉ Hex := by
    simp only [Hex, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hc_xr (hc_cm.symm.trans (h ▸ rfl)), (N.ne_of_adj hcm).symm,
      fun h => hc_xr (hc_cm.symm.trans (h ▸ hc_ar)),
      fun h => by rw [h] at hcmH; omega,
      fun h => hc_xr (hc_cm.symm.trans (h ▸ hc_br)),
      fun h => not_adj_of_cliqueFree_three htf hxr.1 hry.1 (h ▸ hcm.1)⟩
  have hdm_not : dm ∉ Hex := by
    simp only [Hex, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hc_xr (hc_dm.symm.trans (h ▸ rfl)),
      fun h => not_adj_of_cliqueFree_three htf hxr.1 hry.1 (H.symm.symm _ _ (h ▸ hdm.1)),
      fun h => hc_xr (hc_dm.symm.trans (h ▸ hc_ar)),
      fun h => by rw [h] at hdmH; omega,
      fun h => hc_xr (hc_dm.symm.trans (h ▸ hc_br)), (N.ne_of_adj hdm).symm⟩
  have hp_cm : p ≠ cm := fun h => not_adj_of_cliqueFree_three htf hxa.1 hap.1 (h ▸ hcm.1)
  have hq_dm : q ≠ dm := fun h => not_adj_of_cliqueFree_three htf hyb.1 hbq.1 (h ▸ hdm.1)
  have hmaxHex : IsMaxCut H (switchCut c Hex) := by
    apply isMaxCut_switchCut_of_boundary_le hmax Hex
    have hF_r : (F.neighborFinset r \ Hex).card = 0 := by
      rw [hnb_r, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hz | hz <;> simp [hz, Hex]
    have hF_x : (F.neighborFinset x \ Hex).card = 0 := by
      rw [hnb_x, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hz | hz <;> simp [hz, Hex]
    have hF_w : (F.neighborFinset w \ Hex).card = 0 := by
      rw [hnb_w, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hz | hz <;> simp [hz, Hex]
    have hF_y : (F.neighborFinset y \ Hex).card = 0 := by
      rw [hnb_y, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hz | hz <;> simp [hz, Hex]
    have hF_a : (F.neighborFinset a \ Hex).card = 1 := by
      have heq : F.neighborFinset a \ Hex = {p} := by
        rw [hnb_a]; ext z
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hz | hz | hz, hnot⟩
          · exact (hnot (hz ▸ by simp [Hex])).elim
          · exact (hnot (hz ▸ by simp [Hex])).elim
          · exact hz
        · intro hz; exact ⟨Or.inr (Or.inr hz), hz ▸ hp_not⟩
      rw [heq, Finset.card_singleton]
    have hF_b : (F.neighborFinset b \ Hex).card = 1 := by
      have heq : F.neighborFinset b \ Hex = {q} := by
        rw [hnb_b]; ext z
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hz | hz | hz, hnot⟩
          · exact (hnot (hz ▸ by simp [Hex])).elim
          · exact (hnot (hz ▸ by simp [Hex])).elim
          · exact hz
        · intro hz; exact ⟨Or.inr (Or.inr hz), hz ▸ hq_not⟩
      rw [heq, Finset.card_singleton]
    have hN_x : 1 ≤ (N.neighborFinset x \ Hex).card :=
      Finset.card_pos.mpr ⟨cm, Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hcm, hcm_not⟩⟩
    have hN_y : 1 ≤ (N.neighborFinset y \ Hex).card :=
      Finset.card_pos.mpr ⟨dm, Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hdm, hdm_not⟩⟩
    have hsum_eq : ∀ f : {x : V | x ≠ v} → ℕ,
        ∑ z ∈ Hex, f z = f r + f x + f a + f w + f b + f y := by
      intro f
      change ∑ z ∈ insert r (insert x (insert a (insert w ({b, y} : Finset _)))), f z = _
      rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
        Finset.sum_insert h4, Finset.sum_pair h5]
      omega
    change ∑ z ∈ Hex, (F.neighborFinset z \ Hex).card ≤ ∑ z ∈ Hex, (N.neighborFinset z \ Hex).card
    rw [hsum_eq, hsum_eq]
    omega
  have hN_in_Hex : ∀ z, z ∉ Hex → ∀ u ∈ Hex, N.Adj z u → (u = x ∧ z = cm) ∨ (u = y ∧ z = dm) := by
    intro z _ u hu hzu
    simp only [Hex, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with hu | hu | hu | hu | hu | hu
    · have : 1 ≤ N.degree r := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨z, (SimpleGraph.mem_neighborFinset _ _ _).mpr (hu ▸ N.symm.symm _ _ hzu)⟩
      omega
    · exact Or.inl ⟨hu, maxCut_noncrossing_matching hsub hmax (hu ▸ N.symm.symm _ _ hzu) hcm⟩
    · have : 1 ≤ N.degree a := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨z, (SimpleGraph.mem_neighborFinset _ _ _).mpr (hu ▸ N.symm.symm _ _ hzu)⟩
      omega
    · have : 1 ≤ N.degree w := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨z, (SimpleGraph.mem_neighborFinset _ _ _).mpr (hu ▸ N.symm.symm _ _ hzu)⟩
      omega
    · have : 1 ≤ N.degree b := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨z, (SimpleGraph.mem_neighborFinset _ _ _).mpr (hu ▸ N.symm.symm _ _ hzu)⟩
      omega
    · exact Or.inr ⟨hu, maxCut_noncrossing_matching hsub hmax (hu ▸ N.symm.symm _ _ hzu) hdm⟩
  have hpq : p ≠ q := by
    intro heq
    have hdeg_p' : (crossingGraph H (switchCut c Hex)).degree p =
        (N.neighborFinset p ∩ Hex).card + (F.neighborFinset p \ Hex).card :=
      switchCut_degree_out H c Hex hp_not
    have hN0 : (N.neighborFinset p ∩ Hex).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro u hu; rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hu
      rcases hN_in_Hex p hp_not u hu.2 hu.1 with ⟨_, h'⟩ | ⟨_, h'⟩
      · exact hp_cm h'
      · exact hq_dm (heq.symm.trans h')
    have hF2 : 2 ≤ (F.neighborFinset p ∩ Hex).card := by
      have hsub2 : ({a, b} : Finset _) ⊆ F.neighborFinset p ∩ Hex := by
        intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
        rcases hu with hu | hu
        · exact ⟨hu ▸ F.symm.symm _ _ hap, hu ▸ by simp [Hex]⟩
        · exact ⟨hu ▸ F.symm.symm _ _ (heq ▸ hbq), hu ▸ by simp [Hex]⟩
      calc 2 = ({a, b} : Finset _).card := (Finset.card_pair hab).symm
        _ ≤ _ := Finset.card_le_card hsub2
    have hpart := Finset.card_inter_add_card_sdiff (F.neighborFinset p) Hex
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hpart
    have hF_le : F.degree p ≤ 3 := by
      have h1 : F.degree p + N.degree p = H.degree p := degree_crossing_add_noncrossing H c p
      have h2 := hsub p; omega
    have hge2 : 2 ≤ (crossingGraph H (switchCut c Hex)).degree p := hnoleaf _ hmaxHex p
    omega
  have hp_not_dm : p ≠ dm → F.degree p = 3 := by
    intro hne
    have hdeg_p' : (crossingGraph H (switchCut c Hex)).degree p =
        (N.neighborFinset p ∩ Hex).card + (F.neighborFinset p \ Hex).card :=
      switchCut_degree_out H c Hex hp_not
    have hN0 : (N.neighborFinset p ∩ Hex).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro u hu; rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hu
      rcases hN_in_Hex p hp_not u hu.2 hu.1 with ⟨_, h'⟩ | ⟨_, h'⟩
      · exact hp_cm h'
      · exact hne h'
    have hF1 : 1 ≤ (F.neighborFinset p ∩ Hex).card :=
      Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr (F.symm.symm _ _ hap), by simp [Hex]⟩⟩
    have hpart := Finset.card_inter_add_card_sdiff (F.neighborFinset p) Hex
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hpart
    have hF_le : F.degree p ≤ 3 := by
      have h1 : F.degree p + N.degree p = H.degree p := degree_crossing_add_noncrossing H c p
      have h2 := hsub p; omega
    have hge2 : 2 ≤ (crossingGraph H (switchCut c Hex)).degree p := hnoleaf _ hmaxHex p
    omega
  have hq_not_cm : q ≠ cm → F.degree q = 3 := by
    intro hne
    have hdeg_q' : (crossingGraph H (switchCut c Hex)).degree q =
        (N.neighborFinset q ∩ Hex).card + (F.neighborFinset q \ Hex).card :=
      switchCut_degree_out H c Hex hq_not
    have hN0 : (N.neighborFinset q ∩ Hex).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro u hu; rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hu
      rcases hN_in_Hex q hq_not u hu.2 hu.1 with ⟨_, h'⟩ | ⟨_, h'⟩
      · exact hne h'
      · exact hq_dm h'
    have hF1 : 1 ≤ (F.neighborFinset q ∩ Hex).card :=
      Finset.card_pos.mpr ⟨b, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr (F.symm.symm _ _ hbq), by simp [Hex]⟩⟩
    have hpart := Finset.card_inter_add_card_sdiff (F.neighborFinset q) Hex
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hpart
    have hF_le : F.degree q ≤ 3 := by
      have h1 : F.degree q + N.degree q = H.degree q := degree_crossing_add_noncrossing H c q
      have h2 := hsub q; omega
    have hge2 : 2 ≤ (crossingGraph H (switchCut c Hex)).degree q := hnoleaf _ hmaxHex q
    omega
  have hpH : H.degree p = 3 := by
    by_cases h : p = dm
    · exact h ▸ hdmH
    · exact (noleaf_high_is_ordinary hdeg (hp_not_dm h)).1
  have hqH : H.degree q = 3 := by
    by_cases h : q = cm
    · exact h ▸ hcmH
    · exact (noleaf_high_is_ordinary hdeg (hq_not_cm h)).1
  have hp_eq_dm : p = dm → F.degree p = 2 ∧ ∀ t, F.Adj p t → t ≠ a → F.degree t = 3 ∨ H.degree t = 2 := by
    intro heq
    have hpF2 : F.degree p = 2 := heq ▸ hdmF
    refine ⟨hpF2, antipodal_overlap_ext_high_or_port htf hdeg hports hnoleaf hmax
      hrH hwH hxF haF3 haN hpH hpF2 hxr hxa hwa hap har hwr hwx hpx hpw
      (fun h => hp_not (h ▸ by simp [Hex])) hp_cm hnb_x hnb_a hcm hc_xr hc_px hc_cm⟩
  have hq_eq_cm : q = cm → F.degree q = 2 ∧ ∀ s, F.Adj q s → s ≠ b → F.degree s = 3 ∨ H.degree s = 2 := by
    intro heq
    have hqF2 : F.degree q = 2 := heq ▸ hcmF
    refine ⟨hqF2, antipodal_overlap_ext_high_or_port htf hdeg hports hnoleaf hmax
      hrH hwH hyF hbF3 hbN hqH hqF2 (F.symm.symm _ _ hry) hyb hwb hbq hbr hwr hwy hqy hqw
      (fun h => hq_not (h ▸ by simp [Hex])) hq_dm hnb_y hnb_b hdm
      (hc_xy ▸ hc_xr) (hc_qx.trans hc_xy) (hc_dm.trans hc_xy)⟩
  have hk3 : 3 ≤ k12IsolationNumber G := by
    have hcardW := induce_ne_card v
    have hdisj : Disjoint Hex ({p, q} : Finset _) := by
      rw [Finset.disjoint_right]; intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hz | hz <;> exact hz ▸ ‹_›
    have hle : (Hex ∪ {p, q}).card ≤ Fintype.card {a : V | a ≠ v} := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj, hHex6, Finset.card_pair hpq] at hle
    omega
  exact ⟨⟨p, q, cm, dm, haF3, hbF3, hwF2, haH, hbH, haN, hbN, hrN0, hwN0, hHex6,
    hc_xy, hc_wx, hc_ar, hc_br, hc_xr, hap, hpx, hpw, hnb_a, hbq, hqy, hqw, hnb_b,
    hcm, hdm, hcm_dm, hp_not, hq_not, hcm_not, hdm_not, hpq, hp_cm, hq_dm, hpH, hqH,
    hc_px, hc_qx, hc_cm, hc_dm, hp_not_dm, hq_not_cm, hp_eq_dm, hq_eq_cm, hk3⟩⟩

/-- Basic graph properties of the one-vertex test graph `L`. -/
private lemma oneVertexTest_graph_props {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (htfG : G.CliqueFree 3) (hcubicG : G.IsRegularOfDegree 3)
    (htight : 4 * k12IsolationNumber G = Fintype.card V)
    (v : V)
    (hconnH : (G.induce {x : V | x ≠ v}).Connected)
    (hnoleaf : ∀ c' : {x : V | x ≠ v} → Bool, IsMaxCut (G.induce {x : V | x ≠ v}) c' →
      ∀ x, 2 ≤ (crossingGraph (G.induce {x : V | x ≠ v}) c').degree x)
    {c : {x : V | x ≠ v} → Bool}
    (hmax : IsMaxCut (G.induce {x : V | x ≠ v}) c)
    {x r y a b w : {x : V | x ≠ v}}
    (hmid : IsMiddleTriple (G.induce {x : V | x ≠ v}) c x r y)
    (hxa : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj x a) (har : a ≠ r)
    (hyb : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj y b) (hbr : b ≠ r)
    (hab : a ≠ b) (hwa : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj w a)
    (hwb : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj w b)
    (D : AntipodalHexData G v c x r y a b w) :
    let H := G.induce {x : V | x ≠ v}
    let F := crossingGraph H c
    let Hex : Finset {x : V | x ≠ v} := {r, x, a, w, b, y}
    let E_type := {u : {a : V | a ≠ v} // u ∉ Hex}
    let L := oneVertexTestGraph F Hex D.p D.q
    (∀ u, u ∉ Hex → ∀ z ∈ Hex, F.Adj u z → (u = D.p ∧ z = a) ∨ (u = D.q ∧ z = b)) ∧
    (∀ u₁ u₂, L.Adj u₁ u₂ → oneVertexCut c r Hex u₁ ≠ oneVertexCut c r Hex u₂) ∧
    L.neighborFinset none = {some ⟨D.p, D.hp_not⟩, some ⟨D.q, D.hq_not⟩} ∧
    L.degree none = 2 ∧
    (∀ u : E_type, L.degree (some u) = F.degree u.1) ∧
    (∀ u : Option E_type, 2 ≤ L.degree u) ∧
    L.Connected ∧
    Fintype.card (Option E_type) = 4 * (k12IsolationNumber G - 2) + 2 ∧
    (∃ u : Option E_type, 3 ≤ L.degree u) := by
  classical
  set H := G.induce {x : V | x ≠ v}
  set F := crossingGraph H c
  set Hex : Finset {x : V | x ≠ v} := {r, x, a, w, b, y}
  set E_type := {u : {a : V | a ≠ v} // u ∉ Hex}
  set L := oneVertexTestGraph F Hex D.p D.q
  have htf : H.CliqueFree 3 := induce_ne_cliqueFree_three htfG v
  have hdeg : ∀ z, H.degree z = 2 ∨ H.degree z = 3 := induce_ne_degree_two_or_three hcubicG v
  have hports : ∀ p₁ p₂, H.degree p₁ = 2 → H.degree p₂ = 2 → ¬ H.Adj p₁ p₂ :=
    induce_ne_ports_indep htfG hcubicG v
  obtain ⟨hxy, _, _, _, hxF, hrF, hyF, hxr, hry⟩ := hmid
  have hnb_x : F.neighborFinset x = {r, a} := neighborFinset_eq_pair_of_deg_two hxF har.symm hxr hxa
  have hnb_r : F.neighborFinset r = {x, y} := neighborFinset_eq_pair_of_deg_two hrF hxy (F.symm.symm _ _ hxr) hry
  have hnb_w : F.neighborFinset w = {a, b} := neighborFinset_eq_pair_of_deg_two D.hwF2 hab hwa hwb
  have hnb_y : F.neighborFinset y = {r, b} := neighborFinset_eq_pair_of_deg_two hyF hbr.symm (F.symm.symm _ _ hry) hyb
  have hF_bridge : ∀ u, u ∉ Hex → ∀ z ∈ Hex, F.Adj u z → (u = D.p ∧ z = a) ∨ (u = D.q ∧ z = b) := by
    intro u hu z hz huz
    simp only [Hex, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with hz | hz | hz | hz | hz | hz
    · have : u ∈ ({x, y} : Finset _) := hnb_r ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr (hz ▸ F.symm.symm _ _ huz)
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h | h <;> exact (hu (h ▸ by simp [Hex])).elim
    · have : u ∈ ({r, a} : Finset _) := hnb_x ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr (hz ▸ F.symm.symm _ _ huz)
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h | h <;> exact (hu (h ▸ by simp [Hex])).elim
    · have : u ∈ ({x, w, D.p} : Finset _) := D.hnb_a ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr (hz ▸ F.symm.symm _ _ huz)
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h | h | h
      · exact (hu (h ▸ by simp [Hex])).elim
      · exact (hu (h ▸ by simp [Hex])).elim
      · exact Or.inl ⟨h, hz⟩
    · have : u ∈ ({a, b} : Finset _) := hnb_w ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr (hz ▸ F.symm.symm _ _ huz)
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h | h <;> exact (hu (h ▸ by simp [Hex])).elim
    · have : u ∈ ({y, w, D.q} : Finset _) := D.hnb_b ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr (hz ▸ F.symm.symm _ _ huz)
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h | h | h
      · exact (hu (h ▸ by simp [Hex])).elim
      · exact (hu (h ▸ by simp [Hex])).elim
      · exact Or.inr ⟨h, hz⟩
    · have : u ∈ ({r, b} : Finset _) := hnb_y ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr (hz ▸ F.symm.symm _ _ huz)
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h | h <;> exact (hu (h ▸ by simp [Hex])).elim
  have hLbip : ∀ u₁ u₂, L.Adj u₁ u₂ → oneVertexCut c r Hex u₁ ≠ oneVertexCut c r Hex u₂ := by
    intro u₁ u₂ h
    cases u₁ with
    | none =>
      cases u₂ with
      | none => exact h.elim
      | some a' =>
        rcases h with ha | ha
        · dsimp [oneVertexCut]; rw [ha, D.hc_px]; exact D.hc_xr.symm
        · dsimp [oneVertexCut]; rw [ha, D.hc_qx]; exact D.hc_xr.symm
    | some a' =>
      cases u₂ with
      | none =>
        rcases h with ha | ha
        · dsimp [oneVertexCut]; rw [ha, D.hc_px]; exact D.hc_xr
        · dsimp [oneVertexCut]; rw [ha, D.hc_qx]; exact D.hc_xr
      | some b' => exact h.2
  have hL_nb_none : L.neighborFinset none = {some ⟨D.p, D.hp_not⟩, some ⟨D.q, D.hq_not⟩} := by
    ext u
    rw [SimpleGraph.mem_neighborFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    cases u with
    | none => simp [L, oneVertexTestGraph]
    | some a' => simp only [L, oneVertexTestGraph, Option.some.injEq, Subtype.ext_iff]
  have hL_deg_none : L.degree none = 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hL_nb_none, Finset.card_pair]
    intro h; exact D.hpq (congrArg Subtype.val (Option.some.inj h))
  have hL_deg_some : ∀ u : E_type, L.degree (some u) = F.degree u.1 := by
    intro u
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hsplit : (F.neighborFinset u.1).card =
        (F.neighborFinset u.1 \ Hex).card + (F.neighborFinset u.1 ∩ Hex).card := by
      have := Finset.card_sdiff_add_card_inter (F.neighborFinset u.1) Hex; omega
    have hE_eq : (F.neighborFinset u.1 \ Hex).card =
        ((L.neighborFinset (some u)).filter (fun y => y.isSome = true)).card := by
      refine Finset.card_bij (fun z hz => some ⟨z, (Finset.mem_sdiff.mp hz).2⟩) ?_ ?_ ?_
      · intro z hz
        rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hz
        rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
        exact ⟨hz.1, rfl⟩
      · intro z₁ _ z₂ _ h; exact congrArg Subtype.val (Option.some.inj h)
      · intro y hy
        rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hy
        cases y with
        | none => simp at hy
        | some b' =>
          exact ⟨b'.1, Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hy.1, b'.2⟩, rfl⟩
    have hL_split : (L.neighborFinset (some u)).card =
        ((L.neighborFinset (some u)).filter (fun y => y.isSome = true)).card +
        ((L.neighborFinset (some u)).filter (fun y => y.isSome = false)).card := by
      have hdisj : Disjoint ((L.neighborFinset (some u)).filter (fun y => y.isSome = true))
          ((L.neighborFinset (some u)).filter (fun y => y.isSome = false)) := by
        rw [Finset.disjoint_left]; intro y h1 h2
        have a1 := (Finset.mem_filter.mp h1).2; have a2 := (Finset.mem_filter.mp h2).2
        rw [a1] at a2; exact absurd a2 (by decide)
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1; ext y; simp only [Finset.mem_union, Finset.mem_filter]
      cases y <;> simp
    have hnone_eq : ((L.neighborFinset (some u)).filter (fun y => y.isSome = false)).card =
        (F.neighborFinset u.1 ∩ Hex).card := by
      by_cases hup : u.1 = D.p
      · have h1 : (L.neighborFinset (some u)).filter (fun y => y.isSome = false) = {none} := by
          ext y; rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
          cases y with
          | none => simp [L, oneVertexTestGraph, hup]
          | some _ => simp
        have h2 : F.neighborFinset u.1 ∩ Hex = {a} := by
          ext z; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
          constructor
          · rintro ⟨hz, hzH⟩
            rcases hF_bridge u.1 u.2 z hzH hz with ⟨_, hza⟩ | ⟨h3, _⟩
            · exact hza
            · exact (D.hpq (hup.symm.trans h3)).elim
          · intro hz; exact ⟨hz ▸ hup ▸ F.symm.symm _ _ D.hap, hz ▸ by simp [Hex]⟩
        rw [h1, h2, Finset.card_singleton, Finset.card_singleton]
      · by_cases huq : u.1 = D.q
        · have h1 : (L.neighborFinset (some u)).filter (fun y => y.isSome = false) = {none} := by
            ext y; rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
            cases y with
            | none => simp [L, oneVertexTestGraph, huq]
            | some _ => simp
          have h2 : F.neighborFinset u.1 ∩ Hex = {b} := by
            ext z; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
            constructor
            · rintro ⟨hz, hzH⟩
              rcases hF_bridge u.1 u.2 z hzH hz with ⟨h3, _⟩ | ⟨_, hzb⟩
              · exact (D.hpq (h3.symm.trans huq)).elim
              · exact hzb
            · intro hz; exact ⟨hz ▸ huq ▸ F.symm.symm _ _ D.hbq, hz ▸ by simp [Hex]⟩
          rw [h1, h2, Finset.card_singleton, Finset.card_singleton]
        · have h1 : (L.neighborFinset (some u)).filter (fun y => y.isSome = false) = ∅ := by
            ext y; rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
            cases y with
            | none => simp [L, oneVertexTestGraph, hup, huq]
            | some _ => simp
          have h2 : F.neighborFinset u.1 ∩ Hex = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro z hz; rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hz
            rcases hF_bridge u.1 u.2 z hz.2 hz.1 with ⟨h3, _⟩ | ⟨h3, _⟩
            · exact hup h3
            · exact huq h3
          rw [h1, h2, Finset.card_empty, Finset.card_empty]
    omega
  have hL_min : ∀ u : Option E_type, 2 ≤ L.degree u := by
    intro u; cases u with
    | none => rw [hL_deg_none]
    | some a' => rw [hL_deg_some a']; exact hnoleaf c hmax a'.1
  have hL_conn : L.Connected := by
    have hF_conn : F.Connected := (maxCut_connected_iff hmax).mp hconnH
    have : Nonempty (Option E_type) := ⟨none⟩
    let φ : {a : V | a ≠ v} → Option E_type :=
      fun z => if hz : z ∈ Hex then none else some ⟨z, hz⟩
    have hstep : ∀ u₁ u₂, F.Adj u₁ u₂ → L.Reachable (φ u₁) (φ u₂) := by
      intro u₁ u₂ hadj
      by_cases h1 : u₁ ∈ Hex <;> by_cases h2 : u₂ ∈ Hex
      · simp only [φ, h1, h2, ↓reduceDIte]; exact SimpleGraph.Reachable.refl none
      · simp only [φ, h1, h2, ↓reduceDIte]
        apply SimpleGraph.Adj.reachable
        rcases hF_bridge u₂ h2 u₁ h1 (F.symm.symm _ _ hadj) with ⟨h, _⟩ | ⟨h, _⟩
        · exact Or.inl h
        · exact Or.inr h
      · simp only [φ, h1, h2, ↓reduceDIte]
        apply SimpleGraph.Adj.reachable
        rcases hF_bridge u₁ h1 u₂ h2 hadj with ⟨h, _⟩ | ⟨h, _⟩
        · exact Or.inl h
        · exact Or.inr h
      · simp only [φ, h1, h2, ↓reduceDIte]; exact SimpleGraph.Adj.reachable hadj
    refine ⟨fun u₁ u₂ => ?_⟩
    have hrep : ∀ u : Option E_type, ∃ z : {a : V | a ≠ v}, φ z = u := by
      intro u; cases u with
      | none => exact ⟨r, by simp [φ, Hex]⟩
      | some a' => exact ⟨a'.1, by simp [φ, a'.2]⟩
    obtain ⟨z₁, rfl⟩ := hrep u₁
    obtain ⟨z₂, rfl⟩ := hrep u₂
    obtain ⟨walk⟩ := hF_conn.preconnected z₁ z₂
    induction walk with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons hadj _ ih => exact (hstep _ _ hadj).trans ih
  have hcardL : Fintype.card (Option E_type) = 4 * (k12IsolationNumber G - 2) + 2 := by
    have hcardW := induce_ne_card v
    have hcardE : Fintype.card E_type = (Finset.univ \ Hex).card := by
      rw [Fintype.card_subtype]; congr 1; ext z; simp
    have hk3 := D.hk3
    rw [Fintype.card_option, hcardE, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, D.hHex6]
    omega
  have hL_max : ∃ u : Option E_type, 3 ≤ L.degree u := by
    by_contra hno
    push Not at hno
    have hreg : ∀ u : Option E_type, L.degree u = 2 := fun u => by have := hL_min u; have := hno u; omega
    obtain ⟨h3, e, hadj⟩ := cycle_exists_ordering hL_conn hreg
    let n := Fintype.card (Option E_type)
    have hk3 := D.hk3
    have hn6 : 6 ≤ n := by omega
    let i0 := e.symm none
    let idx : ℕ → Fin n := fun j => ⟨(i0.val + j) % n, Nat.mod_lt _ (by omega)⟩
    have hidx_inj : ∀ j₁ j₂, j₁ < n → j₂ < n → idx j₁ = idx j₂ → j₁ = j₂ := by
      intro j₁ j₂ hj1 hj2 heq
      have hval := congrArg Fin.val heq; dsimp [idx] at hval
      have hi0 : i0.val < n := i0.isLt
      by_cases h1 : i0.val + j₁ < n <;> by_cases h2 : i0.val + j₂ < n
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval; omega
      · have hmod2 : (i0.val + j₂) % n = i0.val + j₂ - n := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [Nat.mod_eq_of_lt h1, hmod2] at hval; omega
      · have hmod1 : (i0.val + j₁) % n = i0.val + j₁ - n := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod1, Nat.mod_eq_of_lt h2] at hval; omega
      · have hmod1 : (i0.val + j₁) % n = i0.val + j₁ - n := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have hmod2 : (i0.val + j₂) % n = i0.val + j₂ - n := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod1, hmod2] at hval; omega
    have hidx_adj : ∀ j, L.Adj (e (idx j)) (e (idx (j + 1))) := by
      intro j
      have h := hadj (idx j)
      have heq : (⟨((idx j).val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = idx (j + 1) := by
        apply Fin.ext; dsimp [idx]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      rwa [heq] at h
    have hidx0 : e (idx 0) = none := by
      have : idx 0 = i0 := Fin.ext (by dsimp [idx]; rw [Nat.mod_eq_of_lt i0.isLt])
      rw [this, e.apply_symm_apply]
    have hne_none : ∀ j, 1 ≤ j → j < n → e (idx j) ≠ none := by
      intro j hj1 hjn heq
      have h0 : idx j = idx 0 := e.injective (heq.trans hidx0.symm)
      have := hidx_inj j 0 hjn (by omega) h0; omega
    obtain ⟨v1, hv1⟩ := Option.ne_none_iff_exists'.mp (hne_none 1 (by omega) (by omega))
    obtain ⟨v2, hv2⟩ := Option.ne_none_iff_exists'.mp (hne_none 2 (by omega) (by omega))
    obtain ⟨v3, hv3⟩ := Option.ne_none_iff_exists'.mp (hne_none 3 (by omega) (by omega))
    obtain ⟨v4, hv4⟩ := Option.ne_none_iff_exists'.mp (hne_none 4 (by omega) (by omega))
    have h12 : F.Adj v1.1 v2.1 := by have := hidx_adj 1; rw [hv1, hv2] at this; exact this
    have h23 : F.Adj v2.1 v3.1 := by have := hidx_adj 2; rw [hv2, hv3] at this; exact this
    have h34 : F.Adj v3.1 v4.1 := by have := hidx_adj 3; rw [hv3, hv4] at this; exact this
    have h13 : v1.1 ≠ v3.1 := fun h => by
      have h' : idx 1 = idx 3 := e.injective (hv1.trans (by rw [Subtype.ext h, ← hv3]))
      have := hidx_inj 1 3 (by omega) (by omega) h'; omega
    have h14 : v1.1 ≠ v4.1 := fun h => by
      have h' : idx 1 = idx 4 := e.injective (hv1.trans (by rw [Subtype.ext h, ← hv4]))
      have := hidx_inj 1 4 (by omega) (by omega) h'; omega
    have h24 : v2.1 ≠ v4.1 := fun h => by
      have h' : idx 2 = idx 4 := e.injective (hv2.trans (by rw [Subtype.ext h, ← hv4]))
      have := hidx_inj 2 4 (by omega) (by omega) h'; omega
    exact maxCut_noleaf_no_four_path htf hdeg hports hnoleaf hmax h13 h14 h24 h12 h23 h34
      (by rw [← hL_deg_some v1]; exact hreg (some v1))
      (by rw [← hL_deg_some v2]; exact hreg (some v2))
      (by rw [← hL_deg_some v3]; exact hreg (some v3))
      (by rw [← hL_deg_some v4]; exact hreg (some v4))
  exact ⟨hF_bridge, hLbip, hL_nb_none, hL_deg_none, hL_deg_some, hL_min, hL_conn, hcardL, hL_max⟩

/-- If `ι₁(G) ≤ ι₁(H)`, the one-vertex test graph `L` must have at least 2 HY-charged components. -/
private lemma oneVertexTest_hyCharged_ge_two
    (hHY : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      H.Connected → (∀ v : Fin n, 2 ≤ H.degree v) → (∃ v : Fin n, 3 ≤ H.degree v) →
      (∀ C₁ C₂ : (lowSubgraph H).ConnectedComponent,
        4 ≤ (lowCompVerts H C₁).card → 4 ≤ (lowCompVerts H C₂).card → C₁ = C₂) →
      2 * totalDominationNumber H ≤ n + hyChargedCount H)
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcubicG : G.IsRegularOfDegree 3)
    (v : V)
    (hge : k12IsolationNumber G ≤ k12IsolationNumber (G.induce {x : V | x ≠ v}))
    {c : {x : V | x ≠ v} → Bool}
    (hmax : IsMaxCut (G.induce {x : V | x ≠ v}) c)
    {x r y a b w : {x : V | x ≠ v}}
    (hmid : IsMiddleTriple (G.induce {x : V | x ≠ v}) c x r y)
    (hxa : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj x a) (har : a ≠ r)
    (hyb : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj y b) (hbr : b ≠ r)
    (hwa : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj w a)
    (D : AntipodalHexData G v c x r y a b w)
    (hF_bridge : ∀ u, u ∉ ({r, x, a, w, b, y} : Finset _) → ∀ z ∈ ({r, x, a, w, b, y} : Finset _),
      (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj u z → (u = D.p ∧ z = a) ∨ (u = D.q ∧ z = b))
    (hLbip : ∀ u₁ u₂ : Option {u : {a : V | a ≠ v} // u ∉ ({r, x, a, w, b, y} : Finset _)},
      (oneVertexTestGraph (crossingGraph (G.induce {x : V | x ≠ v}) c) {r, x, a, w, b, y} D.p D.q).Adj u₁ u₂ →
      oneVertexCut c r {r, x, a, w, b, y} u₁ ≠ oneVertexCut c r {r, x, a, w, b, y} u₂)
    (hL_min : ∀ u, 2 ≤ (oneVertexTestGraph (crossingGraph (G.induce {x : V | x ≠ v}) c) {r, x, a, w, b, y} D.p D.q).degree u)
    (hL_conn : (oneVertexTestGraph (crossingGraph (G.induce {x : V | x ≠ v}) c) {r, x, a, w, b, y} D.p D.q).Connected)
    (hcardL : Fintype.card (Option {u : {a : V | a ≠ v} // u ∉ ({r, x, a, w, b, y} : Finset _)}) =
      4 * (k12IsolationNumber G - 2) + 2)
    (hL_max : ∃ u, 3 ≤ (oneVertexTestGraph (crossingGraph (G.induce {x : V | x ≠ v}) c) {r, x, a, w, b, y} D.p D.q).degree u)
    (hL_atMostOne : ∀ C₁ C₂ : (lowSubgraph (oneVertexTestGraph (crossingGraph (G.induce {x : V | x ≠ v}) c) {r, x, a, w, b, y} D.p D.q)).ConnectedComponent,
      4 ≤ (lowCompVerts (oneVertexTestGraph (crossingGraph (G.induce {x : V | x ≠ v}) c) {r, x, a, w, b, y} D.p D.q) C₁).card →
      4 ≤ (lowCompVerts (oneVertexTestGraph (crossingGraph (G.induce {x : V | x ≠ v}) c) {r, x, a, w, b, y} D.p D.q) C₂).card →
      C₁ = C₂) :
    2 ≤ hyChargedCount (oneVertexTestGraph (crossingGraph (G.induce {x : V | x ≠ v}) c) {r, x, a, w, b, y} D.p D.q) := by
  classical
  set H := G.induce {x : V | x ≠ v}
  set F := crossingGraph H c
  set N := noncrossingGraph H c
  set Hex : Finset {x : V | x ≠ v} := {r, x, a, w, b, y}
  set E_type := {u : {a : V | a ≠ v} // u ∉ Hex}
  set L := oneVertexTestGraph F Hex D.p D.q
  set cL := oneVertexCut c r Hex
  have hdeg : ∀ z, H.degree z = 2 ∨ H.degree z = 3 := induce_ne_degree_two_or_three hcubicG v
  have hsub : ∀ z, H.degree z ≤ 3 := induce_ne_subcubic hcubicG v
  obtain ⟨_, hrH, _, _, hxF, _, hyF, hxr, hry⟩ := hmid
  have hnb_x : F.neighborFinset x = {r, a} := neighborFinset_eq_pair_of_deg_two hxF har.symm hxr hxa
  have hnb_y : F.neighborFinset y = {r, b} := neighborFinset_eq_pair_of_deg_two hyF hbr.symm (F.symm.symm _ _ hry) hyb
  have hk3 := D.hk3
  have haN0 : N.degree a = 0 := D.haN
  have hbN0 : N.degree b = 0 := D.hbN
  have hwF2 : F.degree w = 2 := D.hwF2
  have hwN0 : N.degree w = 0 := D.hwN0
  have hrH' : H.degree r = 2 := hrH
  have hwH2 : H.degree w = 2 := by
    have hsum : F.degree w + N.degree w = H.degree w := degree_crossing_add_noncrossing H c w; omega
  by_contra hlt
  have hle1 : hyChargedCount L ≤ 1 := by
    change ¬ 2 ≤ hyChargedCount L at hlt; omega
  have hhy : 2 * totalDominationNumber L ≤ Fintype.card (Option E_type) + hyChargedCount L :=
    hy_bound_of_connected hHY hL_conn hL_min hL_max hL_atMostOne
  rw [hcardL] at hhy
  have htd_le : totalDominationNumber L ≤ 2 * (k12IsolationNumber G - 2) + 1 := by omega
  obtain ⟨TD, hTDcard, hTD⟩ := exists_totalDominationNumber_card_eq (G := L) (hasNoIsolated_of_two_le_degree hL_min)
  let DW := TD.filter (fun u => cL u = c x)
  let DB := TD.filter (fun u => cL u = c r)
  have hD_part : DW.card + DB.card = TD.card := by
    have hdisj : Disjoint DW DB := by
      rw [Finset.disjoint_left]; intro u h1 h2
      have a1 := (Finset.mem_filter.mp h1).2; have a2 := (Finset.mem_filter.mp h2).2
      exact D.hc_xr (a1.symm.trans a2)
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext u; simp only [Finset.mem_union, Finset.mem_filter, DW, DB]
    constructor
    · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
    · intro hu; rcases bool_eq_or_eq D.hc_xr (a := cL u) with h1 | h2
      · exact Or.inl ⟨hu, h1⟩
      · exact Or.inr ⟨hu, h2⟩
  rcases le_or_gt DW.card (k12IsolationNumber G - 2) with hW_le | hW_gt
  · have hnone_not : none ∉ DW := fun hmem => D.hc_xr ((Finset.mem_filter.mp hmem).2).symm
    obtain ⟨d0, hd0D, hd0_adj⟩ := hTD none
    cases d0 with
    | none => exact hd0_adj.elim
    | some d0E =>
      let S : Finset {a : V | a ≠ v} := DW.biUnion (fun u => match u with | none => ∅ | some u' => {u'.1})
      have hS_mem : ∀ z, z ∈ S ↔ ∃ hz : z ∉ Hex, some ⟨z, hz⟩ ∈ DW := by
        intro z; simp only [S, Finset.mem_biUnion]
        constructor
        · rintro ⟨u, hu, hzu⟩
          cases u with
          | none => simp at hzu
          | some u' => rw [Finset.mem_singleton] at hzu; subst hzu; exact ⟨u'.2, hu⟩
        · rintro ⟨hz, hmem⟩; exact ⟨some ⟨z, hz⟩, hmem, Finset.mem_singleton_self z⟩
      have hS_card : S.card ≤ DW.card := by
        have hsub_img : S ⊆ DW.image (fun u => match u with | none => r | some u' => u'.1) := by
          intro z hz; obtain ⟨hzHex, hmem⟩ := (hS_mem z).mp hz
          exact Finset.mem_image.mpr ⟨some ⟨z, hzHex⟩, hmem, rfl⟩
        exact (Finset.card_le_card hsub_img).trans Finset.card_image_le
      have hcov_black_E : ∀ z : {a : V | a ≠ v}, z ∉ Hex → c z = c r → ∃ s ∈ S, H.Adj s z := by
        intro z hzHex hcz
        obtain ⟨d, hdD, hdz⟩ := hTD (some ⟨z, hzHex⟩)
        have hcd : cL d = c x := bool_eq_of_ne_ne (hLbip d _ hdz) (by dsimp [cL, oneVertexCut]; rw [hcz]; exact D.hc_xr.symm)
        have hdW : d ∈ DW := Finset.mem_filter.mpr ⟨hdD, hcd⟩
        cases d with
        | none => exact (hnone_not hdW).elim
        | some dE => exact ⟨dE.1, (hS_mem dE.1).mpr ⟨dE.2, hdW⟩, hdz.1⟩
      have hd0_in_S : d0E.1 ∈ S := by
        have hcd0 : cL (some d0E) = c x := bool_eq_of_ne_ne (hLbip _ _ hd0_adj) D.hc_xr.symm
        exact (hS_mem d0E.1).mpr ⟨d0E.2, Finset.mem_filter.mpr ⟨hd0D, hcd0⟩⟩
      rcases hd0_adj with hp_eq | hq_eq
      · let S' := insert y S
        have hS'_iso : IsK12IsolatingSet H S' := by
          have hall_white : ∀ z, (z ∉ S' ∧ ∀ s ∈ S', ¬ H.Adj s z) → c z = c x := by
            intro z ⟨_, hno⟩
            rcases bool_eq_or_eq D.hc_xr (a := c z) with hzx | hcz
            · exact hzx
            · exfalso
              by_cases hzHex : z ∈ Hex
              · simp only [Hex, Finset.mem_insert, Finset.mem_singleton] at hzHex
                rcases hzHex with hz | hz | hz | hz | hz | hz
                · exact hno y (Finset.mem_insert_self y S) (by rw [hz]; exact H.symm.symm _ _ hry.1)
                · exact D.hc_xr (by rw [← hz]; exact hcz)
                · exact hno D.p (Finset.mem_insert_of_mem (hp_eq ▸ hd0_in_S)) (by rw [hz]; exact H.symm.symm _ _ D.hap.1)
                · exact D.hc_xr (D.hc_wx.symm.trans (by rw [← hz]; exact hcz))
                · exact hno y (Finset.mem_insert_self y S) (by rw [hz]; exact hyb.1)
                · exact D.hc_xr (D.hc_xy.trans (by rw [← hz]; exact hcz))
              · obtain ⟨s, hsS, hsz⟩ := hcov_black_E z hzHex hcz
                exact hno s (Finset.mem_insert_of_mem hsS) hsz
          intro u hu u1 u2 h1 h2 hu1 hu2
          exact maxCut_noncrossing_matching hsub hmax
            ⟨hu1, (hall_white u hu).trans (hall_white u1 h1).symm⟩
            ⟨hu2, (hall_white u hu).trans (hall_white u2 h2).symm⟩
        have hle_H := k12IsolationNumber_le hS'_iso
        have hcS' : S'.card ≤ S.card + 1 := Finset.card_insert_le y S
        omega
      · let S' := insert x S
        have hS'_iso : IsK12IsolatingSet H S' := by
          have hall_white : ∀ z, (z ∉ S' ∧ ∀ s ∈ S', ¬ H.Adj s z) → c z = c x := by
            intro z ⟨_, hno⟩
            rcases bool_eq_or_eq D.hc_xr (a := c z) with hzx | hcz
            · exact hzx
            · exfalso
              by_cases hzHex : z ∈ Hex
              · simp only [Hex, Finset.mem_insert, Finset.mem_singleton] at hzHex
                rcases hzHex with hz | hz | hz | hz | hz | hz
                · exact hno x (Finset.mem_insert_self x S) (by rw [hz]; exact hxr.1)
                · exact D.hc_xr (by rw [← hz]; exact hcz)
                · exact hno x (Finset.mem_insert_self x S) (by rw [hz]; exact hxa.1)
                · exact D.hc_xr (D.hc_wx.symm.trans (by rw [← hz]; exact hcz))
                · exact hno D.q (Finset.mem_insert_of_mem (hq_eq ▸ hd0_in_S)) (by rw [hz]; exact H.symm.symm _ _ D.hbq.1)
                · exact D.hc_xr (D.hc_xy.trans (by rw [← hz]; exact hcz))
              · obtain ⟨s, hsS, hsz⟩ := hcov_black_E z hzHex hcz
                exact hno s (Finset.mem_insert_of_mem hsS) hsz
          intro u hu u1 u2 h1 h2 hu1 hu2
          exact maxCut_noncrossing_matching hsub hmax
            ⟨hu1, (hall_white u hu).trans (hall_white u1 h1).symm⟩
            ⟨hu2, (hall_white u hu).trans (hall_white u2 h2).symm⟩
        have hle_H := k12IsolationNumber_le hS'_iso
        have hcS' : S'.card ≤ S.card + 1 := Finset.card_insert_le x S
        omega
  · have hB_le : DB.card ≤ k12IsolationNumber G - 2 := by omega
    let S0 : Finset {a : V | a ≠ v} :=
      (DB.erase none).biUnion (fun u => match u with | none => ∅ | some u' => {u'.1})
    have hS0_mem : ∀ z, z ∈ S0 ↔ ∃ hz : z ∉ Hex, some ⟨z, hz⟩ ∈ DB := by
      intro z; simp only [S0, Finset.mem_biUnion, Finset.mem_erase]
      constructor
      · rintro ⟨u, ⟨_, hu⟩, hzu⟩
        cases u with
        | none => simp at hzu
        | some u' => rw [Finset.mem_singleton] at hzu; subst hzu; exact ⟨u'.2, hu⟩
      · rintro ⟨hz, hmem⟩
        exact ⟨some ⟨z, hz⟩, ⟨Option.some_ne_none _, hmem⟩, Finset.mem_singleton_self z⟩
    have hS0_card : S0.card ≤ (DB.erase none).card := by
      have hsub_img : S0 ⊆ (DB.erase none).image (fun u => match u with | none => r | some u' => u'.1) := by
        intro z hz; obtain ⟨hzHex, hmem⟩ := (hS0_mem z).mp hz
        exact Finset.mem_image.mpr ⟨some ⟨z, hzHex⟩, Finset.mem_erase.mpr ⟨Option.some_ne_none _, hmem⟩, rfl⟩
      exact (Finset.card_le_card hsub_img).trans Finset.card_image_le
    by_cases hnoneB : none ∈ DB
    · let S' := insert a (insert b S0)
      have hS'_iso : IsK12IsolatingSet H S' := by
        have hall_black : ∀ z, (z ∉ S' ∧ ∀ s ∈ S', ¬ H.Adj s z) → c z = c r := by
          intro z ⟨_, hno⟩
          rcases bool_eq_or_eq D.hc_xr (a := c z) with hcz | hzr
          · exfalso
            by_cases hzHex : z ∈ Hex
            · simp only [Hex, Finset.mem_insert, Finset.mem_singleton] at hzHex
              rcases hzHex with hz | hz | hz | hz | hz | hz
              · exact D.hc_xr (by rw [← hz]; exact hcz.symm)
              · exact hno a (Finset.mem_insert_self a _) (by rw [hz]; exact H.symm.symm _ _ hxa.1)
              · exact D.hc_xr (by rw [← D.hc_ar, ← hz]; exact hcz.symm)
              · exact hno a (Finset.mem_insert_self a _) (by rw [hz]; exact H.symm.symm _ _ hwa.1)
              · exact D.hc_xr (by rw [← D.hc_br, ← hz]; exact hcz.symm)
              · exact hno b (Finset.mem_insert_of_mem (Finset.mem_insert_self b _)) (by rw [hz]; exact H.symm.symm _ _ hyb.1)
            · by_cases hzp : z = D.p
              · exact hno a (Finset.mem_insert_self a _) (by rw [hzp]; exact D.hap.1)
              · by_cases hzq : z = D.q
                · exact hno b (Finset.mem_insert_of_mem (Finset.mem_insert_self b _)) (by rw [hzq]; exact D.hbq.1)
                · obtain ⟨d, hdD, hdz⟩ := hTD (some ⟨z, hzHex⟩)
                  have hcd : cL d = c r := bool_eq_of_ne_ne (hLbip d _ hdz) (by dsimp [cL, oneVertexCut]; rw [hcz]; exact D.hc_xr)
                  have hdB : d ∈ DB := Finset.mem_filter.mpr ⟨hdD, hcd⟩
                  cases d with
                  | none => rcases hdz with h1 | h1; exact hzp h1; exact hzq h1
                  | some dE =>
                    exact hno dE.1 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                      ((hS0_mem dE.1).mpr ⟨dE.2, hdB⟩))) hdz.1
          · exact hzr
        intro u hu u1 u2 h1 h2 hu1 hu2
        exact maxCut_noncrossing_matching hsub hmax
          ⟨hu1, (hall_black u hu).trans (hall_black u1 h1).symm⟩
          ⟨hu2, (hall_black u hu).trans (hall_black u2 h2).symm⟩
      have hle_H := k12IsolationNumber_le hS'_iso
      have hcard_er : (DB.erase none).card = DB.card - 1 := Finset.card_erase_of_mem hnoneB
      have hDB_pos : 1 ≤ DB.card := Finset.card_pos.mpr ⟨none, hnoneB⟩
      have hcS' : S'.card ≤ S0.card + 2 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
      omega
    · let SG : Finset V := insert v (S0.map ⟨Subtype.val, Subtype.val_injective⟩)
      have hSG_iso : IsK12IsolatingSet G SG := by
        have hv_ne : ∀ z : V, (z ∉ SG ∧ ∀ s ∈ SG, ¬ G.Adj s z) → z ≠ v := fun z hz hzv =>
          hz.1 (hzv ▸ Finset.mem_insert_self v _)
        have hnot_port : ∀ z : {a : V | a ≠ v}, (z.1 ∉ SG ∧ ∀ s ∈ SG, ¬ G.Adj s z.1) → H.degree z = 3 := by
          intro z hz
          rcases hdeg z with h2 | h3
          · exact (hz.2 v (Finset.mem_insert_self v _) ((induce_ne_degree_eq_two_iff hcubicG v z).mp h2)).elim
          · exact h3
        have hwhiteE_cov : ∀ z : {a : V | a ≠ v}, z ∉ Hex → c z = c x → ∃ s ∈ SG, G.Adj s z.1 := by
          intro z hzHex hcz
          obtain ⟨d, hdD, hdz⟩ := hTD (some ⟨z, hzHex⟩)
          have hcd : cL d = c r := bool_eq_of_ne_ne (hLbip d _ hdz) (by dsimp [cL, oneVertexCut]; rw [hcz]; exact D.hc_xr)
          have hdB : d ∈ DB := Finset.mem_filter.mpr ⟨hdD, hcd⟩
          cases d with
          | none => exact (hnoneB hdB).elim
          | some dE =>
            exact ⟨dE.1.1, Finset.mem_insert_of_mem (Finset.mem_map.mpr
              ⟨dE.1, (hS0_mem dE.1).mpr ⟨dE.2, hdB⟩, rfl⟩), hdz.1⟩
        intro u0 hu0 x0 y0 hx0 hy0 hux huy
        let u : {a : V | a ≠ v} := ⟨u0, hv_ne u0 hu0⟩
        let x1 : {a : V | a ≠ v} := ⟨x0, hv_ne x0 hx0⟩
        let y1 : {a : V | a ≠ v} := ⟨y0, hv_ne y0 hy0⟩
        have huH : H.Adj u x1 := hux
        have huH2 : H.Adj u y1 := huy
        have hres_ne_whiteE : ∀ z : {a : V | a ≠ v},
            (z.1 ∉ SG ∧ ∀ s ∈ SG, ¬ G.Adj s z.1) → z ∉ Hex → c z = c r := by
          intro z hz hzHex
          rcases bool_eq_or_eq D.hc_xr (a := c z) with hcz | hzr
          · obtain ⟨s, hs, hsz⟩ := hwhiteE_cov z hzHex hcz; exact (hz.2 s hs hsz).elim
          · exact hzr
        have hres_not_rw : ∀ z : {a : V | a ≠ v},
            (z.1 ∉ SG ∧ ∀ s ∈ SG, ¬ G.Adj s z.1) → z ≠ r ∧ z ≠ w := by
          intro z hz
          have hz3 := hnot_port z hz
          exact ⟨fun h => by rw [h] at hz3; omega, fun h => by rw [h] at hz3; omega⟩
        suffices hEq : x1 = y1 from congrArg Subtype.val hEq
        by_cases huHex : u ∈ Hex
        · simp only [Hex, Finset.mem_insert, Finset.mem_singleton] at huHex
          rcases huHex with hur | hux_eq | hua | huw | hub | huy_eq
          · exact ((hres_not_rw u hu0).1 hur).elim
          · have honly : ∀ z : {a : V | a ≠ v}, (z.1 ∉ SG ∧ ∀ s ∈ SG, ¬ G.Adj s z.1) → H.Adj x z → z = a := by
              intro z hz hxz
              have hmem : z ∈ H.neighborFinset x := (SimpleGraph.mem_neighborFinset _ _ _).mpr hxz
              rw [← neighborFinset_crossing_union_noncrossing H c x, hnb_x, Finset.mem_union] at hmem
              rcases hmem with hF | hN
              · simp only [Finset.mem_insert, Finset.mem_singleton] at hF
                rcases hF with hzr | hza
                · exact ((hres_not_rw z hz).1 hzr).elim
                · exact hza
              · have hzcm : z = D.cm := maxCut_noncrossing_matching hsub hmax
                  ((SimpleGraph.mem_neighborFinset _ _ _).mp hN) D.hcm
                exact (D.hc_xr (D.hc_cm.symm.trans (hzcm ▸ hres_ne_whiteE z hz (hzcm ▸ D.hcm_not)))).elim
            exact (honly x1 hx0 (hux_eq ▸ huH)).trans (honly y1 hy0 (hux_eq ▸ huH2)).symm
          · have honly : ∀ z : {a : V | a ≠ v}, (z.1 ∉ SG ∧ ∀ s ∈ SG, ¬ G.Adj s z.1) → H.Adj a z → z = x := by
              intro z hz haz
              have hmem : z ∈ H.neighborFinset a := (SimpleGraph.mem_neighborFinset _ _ _).mpr haz
              rw [← neighborFinset_crossing_union_noncrossing H c a, D.hnb_a, Finset.mem_union] at hmem
              rcases hmem with hF | hN
              · simp only [Finset.mem_insert, Finset.mem_singleton] at hF
                rcases hF with hzx | hzw | hzp
                · exact hzx
                · exact ((hres_not_rw z hz).2 hzw).elim
                · exact (D.hc_xr (D.hc_px.symm.trans (hzp ▸ hres_ne_whiteE z hz (hzp ▸ D.hp_not)))).elim
              · have h1 : 1 ≤ N.degree a := by
                  rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨z, hN⟩
                omega
            exact (honly x1 hx0 (hua ▸ huH)).trans (honly y1 hy0 (hua ▸ huH2)).symm
          · exact ((hres_not_rw u hu0).2 huw).elim
          · have honly : ∀ z : {a : V | a ≠ v}, (z.1 ∉ SG ∧ ∀ s ∈ SG, ¬ G.Adj s z.1) → H.Adj b z → z = y := by
              intro z hz hbz
              have hmem : z ∈ H.neighborFinset b := (SimpleGraph.mem_neighborFinset _ _ _).mpr hbz
              rw [← neighborFinset_crossing_union_noncrossing H c b, D.hnb_b, Finset.mem_union] at hmem
              rcases hmem with hF | hN
              · simp only [Finset.mem_insert, Finset.mem_singleton] at hF
                rcases hF with hzy | hzw | hzq
                · exact hzy
                · exact ((hres_not_rw z hz).2 hzw).elim
                · exact (D.hc_xr (D.hc_qx.symm.trans (hzq ▸ hres_ne_whiteE z hz (hzq ▸ D.hq_not)))).elim
              · have h1 : 1 ≤ N.degree b := by
                  rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨z, hN⟩
                omega
            exact (honly x1 hx0 (hub ▸ huH)).trans (honly y1 hy0 (hub ▸ huH2)).symm
          · have honly : ∀ z : {a : V | a ≠ v}, (z.1 ∉ SG ∧ ∀ s ∈ SG, ¬ G.Adj s z.1) → H.Adj y z → z = b := by
              intro z hz hyz
              have hmem : z ∈ H.neighborFinset y := (SimpleGraph.mem_neighborFinset _ _ _).mpr hyz
              rw [← neighborFinset_crossing_union_noncrossing H c y, hnb_y, Finset.mem_union] at hmem
              rcases hmem with hF | hN
              · simp only [Finset.mem_insert, Finset.mem_singleton] at hF
                rcases hF with hzr | hzb
                · exact ((hres_not_rw z hz).1 hzr).elim
                · exact hzb
              · have hzdm : z = D.dm := maxCut_noncrossing_matching hsub hmax
                  ((SimpleGraph.mem_neighborFinset _ _ _).mp hN) D.hdm
                exact (D.hc_xr (D.hc_dm.symm.trans (hzdm ▸ hres_ne_whiteE z hz (hzdm ▸ D.hdm_not)))).elim
            exact (honly x1 hx0 (huy_eq ▸ huH)).trans (honly y1 hy0 (huy_eq ▸ huH2)).symm
        · have hcu : c u = c r := hres_ne_whiteE u hu0 huHex
          have hcz_r : ∀ z : {a : V | a ≠ v}, (z.1 ∉ SG ∧ ∀ s ∈ SG, ¬ G.Adj s z.1) → H.Adj u z → c z = c r := by
            intro z hz huz
            by_cases hzHex : z ∈ Hex
            · simp only [Hex, Finset.mem_insert, Finset.mem_singleton] at hzHex
              rcases hzHex with hzr | hzx | hza | hzw | hzb | hzy
              · exact ((hres_not_rw z hz).1 hzr).elim
              · exfalso
                have hadjF : F.Adj u x := ⟨hzx ▸ huz, by rw [hcu]; exact D.hc_xr.symm⟩
                rcases hF_bridge u huHex x (by simp [Hex]) hadjF with ⟨_, hbad⟩ | ⟨_, hbad⟩
                · exact F.ne_of_adj hxa hbad
                · exact D.hc_xr (hbad ▸ D.hc_br)
              · exact hza ▸ D.hc_ar
              · exact ((hres_not_rw z hz).2 hzw).elim
              · exact hzb ▸ D.hc_br
              · exfalso
                have hadjF : F.Adj u y := ⟨hzy ▸ huz, by rw [hcu, ← D.hc_xy]; exact D.hc_xr.symm⟩
                rcases hF_bridge u huHex y (by simp [Hex]) hadjF with ⟨_, hbad⟩ | ⟨_, hbad⟩
                · exact D.hc_xr (D.hc_xy.trans (hbad ▸ D.hc_ar))
                · exact F.ne_of_adj hyb hbad
            · exact hres_ne_whiteE z hz hzHex
          exact maxCut_noncrossing_matching hsub hmax
            ⟨huH, hcu.trans (hcz_r x1 hx0 huH).symm⟩
            ⟨huH2, hcu.trans (hcz_r y1 hy0 huH2).symm⟩
      have hle_G := k12IsolationNumber_le hSG_iso
      have hc_er : (DB.erase none).card ≤ DB.card := Finset.card_erase_le
      have hcSG : SG.card ≤ S0.card + 1 := by
        calc SG.card ≤ (S0.map ⟨Subtype.val, Subtype.val_injective⟩).card + 1 := Finset.card_insert_le _ _
          _ = S0.card + 1 := by rw [Finset.card_map]
      omega

/-- Result structure of the one-vertex test for an antipodal two-port crossing hexagon. -/
private structure AntipodalOneVertexData {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V)
    (c : {x : V | x ≠ v} → Bool) (x r y a b w : {x : V | x ≠ v}) where
  p : {x : V | x ≠ v}
  q : {x : V | x ≠ v}
  t : {x : V | x ≠ v}
  s : {x : V | x ≠ v}
  lam : {x : V | x ≠ v}
  X : {x : V | x ≠ v}
  Y : {x : V | x ≠ v}
  hap : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj a p
  hpx : p ≠ x
  hpw : p ≠ w
  hnb_a : (crossingGraph (G.induce {x : V | x ≠ v}) c).neighborFinset a = {x, w, p}
  hbq : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj b q
  hqy : q ≠ y
  hqw : q ≠ w
  hnb_b : (crossingGraph (G.induce {x : V | x ≠ v}) c).neighborFinset b = {y, w, q}
  hyp : (noncrossingGraph (G.induce {x : V | x ≠ v}) c).Adj y p
  hxq : (noncrossingGraph (G.induce {x : V | x ≠ v}) c).Adj x q
  hp_not : p ∉ ({r, x, a, w, b, y} : Finset {x : V | x ≠ v})
  hq_not : q ∉ ({r, x, a, w, b, y} : Finset {x : V | x ≠ v})
  hpq : p ≠ q
  hpF2 : (crossingGraph (G.induce {x : V | x ≠ v}) c).degree p = 2
  hqF2 : (crossingGraph (G.induce {x : V | x ≠ v}) c).degree q = 2
  hpH : (G.induce {x : V | x ≠ v}).degree p = 3
  hqH : (G.induce {x : V | x ≠ v}).degree q = 3
  hpt : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj p t
  hta : t ≠ a
  htF3 : (crossingGraph (G.induce {x : V | x ≠ v}) c).degree t = 3
  hqs : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj q s
  hsb : s ≠ b
  hsF3 : (crossingGraph (G.induce {x : V | x ≠ v}) c).degree s = 3
  hlamH : (G.induce {x : V | x ≠ v}).degree lam = 2
  hlam_r : lam ≠ r
  hlam_w : lam ≠ w
  hmid_lam : IsMiddleTriple (G.induce {x : V | x ≠ v}) c X lam Y
  hX_not : X ∉ ({r, x, a, w, b, y} : Finset {x : V | x ≠ v})
  hY_not : Y ∉ ({r, x, a, w, b, y} : Finset {x : V | x ≠ v})
  hlam_not : lam ∉ ({r, x, a, w, b, y} : Finset {x : V | x ≠ v})
  hX_ne_p : X ≠ p
  hX_ne_q : X ≠ q
  hY_ne_p : Y ≠ p
  hY_ne_q : Y ≠ q
  hlam_ne_p : lam ≠ p
  hlam_ne_q : lam ≠ q
  hHex6 : ({r, x, a, w, b, y} : Finset {x : V | x ≠ v}).card = 6
  hk3 : 3 ≤ k12IsolationNumber G

/-- One-vertex test for an antipodal two-port crossing hexagon. -/
private lemma antipodal_one_vertex_test
    (hHY : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      H.Connected → (∀ v : Fin n, 2 ≤ H.degree v) → (∃ v : Fin n, 3 ≤ H.degree v) →
      (∀ C₁ C₂ : (lowSubgraph H).ConnectedComponent,
        4 ≤ (lowCompVerts H C₁).card → 4 ≤ (lowCompVerts H C₂).card → C₁ = C₂) →
      2 * totalDominationNumber H ≤ n + hyChargedCount H)
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (htfG : G.CliqueFree 3) (hcubicG : G.IsRegularOfDegree 3)
    (htight : 4 * k12IsolationNumber G = Fintype.card V)
    (v : V)
    (hconnH : (G.induce {x : V | x ≠ v}).Connected)
    (hnoleaf : ∀ c' : {x : V | x ≠ v} → Bool, IsMaxCut (G.induce {x : V | x ≠ v}) c' →
      ∀ x, 2 ≤ (crossingGraph (G.induce {x : V | x ≠ v}) c').degree x)
    (hge : k12IsolationNumber G ≤ k12IsolationNumber (G.induce {x : V | x ≠ v}))
    {c : {x : V | x ≠ v} → Bool}
    (hmax : IsMaxCut (G.induce {x : V | x ≠ v}) c)
    {x r y a b w : {x : V | x ≠ v}}
    (hmid : IsMiddleTriple (G.induce {x : V | x ≠ v}) c x r y)
    (hxa : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj x a) (har : a ≠ r)
    (hyb : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj y b) (hbr : b ≠ r)
    (hab : a ≠ b) (hwr : w ≠ r) (hwH : (G.induce {x : V | x ≠ v}).degree w = 2)
    (hwa : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj w a)
    (hwb : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj w b) :
    Nonempty (AntipodalOneVertexData G v c x r y a b w) := by
  classical
  obtain ⟨D⟩ := antipodal_hexagon_basics G htfG hcubicG htight v hnoleaf hmax hmid
    hxa har hyb hbr hab hwr hwH hwa hwb
  obtain ⟨hF_bridge, hLbip, hL_nb_none, hL_deg_none, hL_deg_some, hL_min, hL_conn, hcardL, hL_max⟩ :=
    oneVertexTest_graph_props G htfG hcubicG htight v hconnH hnoleaf hmax hmid hxa har hyb hbr hab hwa hwb D
  set H := G.induce {x : V | x ≠ v}
  set F := crossingGraph H c
  set Hex : Finset {x : V | x ≠ v} := {r, x, a, w, b, y}
  set E_type := {u : {a : V | a ≠ v} // u ∉ Hex}
  set L := oneVertexTestGraph F Hex D.p D.q
  have htf : H.CliqueFree 3 := induce_ne_cliqueFree_three htfG v
  have hdeg : ∀ z, H.degree z = 2 ∨ H.degree z = 3 := induce_ne_degree_two_or_three hcubicG v
  have hsub : ∀ z, H.degree z ≤ 3 := induce_ne_subcubic hcubicG v
  have hports : ∀ p₁ p₂, H.degree p₁ = 2 → H.degree p₂ = 2 → ¬ H.Adj p₁ p₂ :=
    induce_ne_ports_indep htfG hcubicG v
  have ⟨_, hrH, hxH, hyH, _, _, _, _, _⟩ := hmid
  obtain ⟨lam, hlamH, hlam_r, hlam_w, hports_all⟩ := exists_unique_third_port hcubicG v hrH hwH hwr.symm
  have hlam_not : lam ∉ Hex := by
    simp only [Hex, Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨hlam_r, fun h => absurd ((h ▸ hlamH : H.degree x = 2).symm.trans hxH) (by decide),
      fun h => absurd ((h ▸ hlamH : H.degree a = 2).symm.trans D.haH) (by decide), hlam_w,
      fun h => absurd ((h ▸ hlamH : H.degree b = 2).symm.trans D.hbH) (by decide),
      fun h => absurd ((h ▸ hlamH : H.degree y = 2).symm.trans hyH) (by decide)⟩
  let pE : E_type := ⟨D.p, D.hp_not⟩
  let qE : E_type := ⟨D.q, D.hq_not⟩
  let lamE : E_type := ⟨lam, hlam_not⟩
  have hcomp_eq_of_mem : ∀ {A B : (lowSubgraph L).ConnectedComponent} {u : Option E_type},
      u ∈ lowCompVerts L A → u ∈ lowCompVerts L B → A = B := by
    intro A B u hA hB
    exact ((mem_lowCompVerts L A u).mp hA).2.symm.trans ((mem_lowCompVerts L B u).mp hB).2
  have hge4_has_none : ∀ C : (lowSubgraph L).ConnectedComponent,
      4 ≤ (lowCompVerts L C).card → none ∈ lowCompVerts L C := by
    intro C hcard4
    by_contra hno_none
    obtain ⟨_, path, _, _, hpinj, hpmem, hpadj, _, _, _, _, _⟩ :=
      lowComp_is_path hL_conn hL_min hL_max C
    have hsome : ∀ i : Fin (lowCompVerts L C).card, ∃ u : E_type, path i = some u := by
      intro i; cases hp : path i with
      | none => exact (hno_none ((hpmem none).mpr ⟨i, hp⟩)).elim
      | some u => exact ⟨u, rfl⟩
    obtain ⟨u0, hu0⟩ := hsome ⟨0, by omega⟩
    obtain ⟨u1, hu1⟩ := hsome ⟨1, by omega⟩
    obtain ⟨u2, hu2⟩ := hsome ⟨2, by omega⟩
    obtain ⟨u3, hu3⟩ := hsome ⟨3, by omega⟩
    have h01 : F.Adj u0.1 u1.1 := by
      have := (hpadj ⟨0, by omega⟩ ⟨1, by omega⟩).mpr (Or.inl rfl); rw [hu0, hu1] at this; exact this
    have h12 : F.Adj u1.1 u2.1 := by
      have := (hpadj ⟨1, by omega⟩ ⟨2, by omega⟩).mpr (Or.inl rfl); rw [hu1, hu2] at this; exact this
    have h23 : F.Adj u2.1 u3.1 := by
      have := (hpadj ⟨2, by omega⟩ ⟨3, by omega⟩).mpr (Or.inl rfl); rw [hu2, hu3] at this; exact this
    have h02 : u0.1 ≠ u2.1 := by
      intro heq
      have := congrArg Fin.val (hpinj (hu0.trans (by rw [Subtype.ext heq, ← hu2]))); dsimp at this; omega
    have h13 : u1.1 ≠ u3.1 := by
      intro heq
      have := congrArg Fin.val (hpinj (hu1.trans (by rw [Subtype.ext heq, ← hu3]))); dsimp at this; omega
    have hd0 : F.degree u0.1 = 2 := by rw [← hL_deg_some u0]; exact lowCompVerts_degree_eq_two ((hpmem _).mpr ⟨⟨0, by omega⟩, hu0⟩)
    have hd1 : F.degree u1.1 = 2 := by rw [← hL_deg_some u1]; exact lowCompVerts_degree_eq_two ((hpmem _).mpr ⟨⟨1, by omega⟩, hu1⟩)
    have hd2 : F.degree u2.1 = 2 := by rw [← hL_deg_some u2]; exact lowCompVerts_degree_eq_two ((hpmem _).mpr ⟨⟨2, by omega⟩, hu2⟩)
    have hd3 : F.degree u3.1 = 2 := by rw [← hL_deg_some u3]; exact lowCompVerts_degree_eq_two ((hpmem _).mpr ⟨⟨3, by omega⟩, hu3⟩)
    have hport_eq_lam : ∀ u : E_type, H.degree u.1 = 2 → u.1 = lam := by
      intro u huH
      rcases hports_all u.1 huH with h | h | h
      · exact (u.2 (h ▸ by simp [Hex])).elim
      · exact (u.2 (h ▸ by simp [Hex])).elim
      · exact h
    have ht1 := maxCut_noleaf_triple_type htf hdeg hports hnoleaf hmax h02 h01 h12 hd0 hd1 hd2
    have ht2 := maxCut_noleaf_triple_type htf hdeg hports hnoleaf hmax h13 h12 h23 hd1 hd2 hd3
    rcases ht1 with ⟨_, _, hH2⟩ | ⟨hH0, _, hH2⟩
    · rcases ht2 with ⟨_, hH2', _⟩ | ⟨hH1, _, hH3⟩
      · omega
      · exact h13 ((hport_eq_lam u1 hH1).trans (hport_eq_lam u3 hH3).symm)
    · exact h02 ((hport_eq_lam u0 hH0).trans (hport_eq_lam u2 hH2).symm)
  have hL_atMostOne : ∀ C₁ C₂ : (lowSubgraph L).ConnectedComponent,
      4 ≤ (lowCompVerts L C₁).card → 4 ≤ (lowCompVerts L C₂).card → C₁ = C₂ :=
    fun C₁ C₂ h1 h2 => hcomp_eq_of_mem (hge4_has_none C₁ h1) (hge4_has_none C₂ h2)
  have hch_ge2 := oneVertexTest_hyCharged_ge_two hHY G hcubicG v hge hmax hmid hxa har hyb hbr hwa D
    hF_bridge hLbip hL_min hL_conn hcardL hL_max hL_atMostOne
  have hch_ge2' : 2 ≤ hyChargedCount L := hch_ge2
  rw [hyChargedCount_eq_card_filter] at hch_ge2'
  obtain ⟨C1, hC1, C2, hC2, hCne⟩ := Finset.one_lt_card.mp
    (by omega : 1 < ((componentFinset (lowSubgraph L)).filter (IsChargedLowComp L)).card)
  have hL_deg_some' : ∀ u : E_type, L.degree (some u) = F.degree u.1 := hL_deg_some
  have hC1_ch : IsChargedLowComp L C1 := (Finset.mem_filter.mp hC1).2
  have hC2_ch : IsChargedLowComp L C2 := (Finset.mem_filter.mp hC2).2
  have havoid_none : ∀ C : (lowSubgraph L).ConnectedComponent,
      IsChargedLowComp L C → none ∉ lowCompVerts L C →
      some lamE ∈ lowCompVerts L C ∧
      ∃ X Y : {a : V | a ≠ v}, IsMiddleTriple H c X lam Y ∧ X ∉ Hex ∧ Y ∉ Hex := by
    intro C hch hno_none
    obtain ⟨_, path, _, _, hpinj, hpmem, hpadj, _, _, _, _, _⟩ :=
      lowComp_is_path hL_conn hL_min hL_max C
    have hk3_path : 3 ≤ (lowCompVerts L C).card := by unfold IsChargedLowComp at hch; omega
    have hsome : ∀ i : Fin (lowCompVerts L C).card, ∃ u : E_type, path i = some u := by
      intro i; cases hp : path i with
      | none => exact (hno_none ((hpmem none).mpr ⟨i, hp⟩)).elim
      | some u => exact ⟨u, rfl⟩
    obtain ⟨u0, hu0⟩ := hsome ⟨0, by omega⟩
    obtain ⟨u1, hu1⟩ := hsome ⟨1, by omega⟩
    obtain ⟨u2, hu2⟩ := hsome ⟨2, by omega⟩
    have h01 : F.Adj u0.1 u1.1 := by have := (hpadj ⟨0, by omega⟩ ⟨1, by omega⟩).mpr (Or.inl rfl); rw [hu0, hu1] at this; exact this
    have h12 : F.Adj u1.1 u2.1 := by have := (hpadj ⟨1, by omega⟩ ⟨2, by omega⟩).mpr (Or.inl rfl); rw [hu1, hu2] at this; exact this
    have h02 : u0.1 ≠ u2.1 := by
      intro heq
      have := congrArg Fin.val (hpinj (hu0.trans (by rw [Subtype.ext heq, ← hu2]))); dsimp at this; omega
    have hd0 : F.degree u0.1 = 2 := by rw [← hL_deg_some u0]; exact lowCompVerts_degree_eq_two ((hpmem _).mpr ⟨⟨0, by omega⟩, hu0⟩)
    have hd1 : F.degree u1.1 = 2 := by rw [← hL_deg_some u1]; exact lowCompVerts_degree_eq_two ((hpmem _).mpr ⟨⟨1, by omega⟩, hu1⟩)
    have hd2 : F.degree u2.1 = 2 := by rw [← hL_deg_some u2]; exact lowCompVerts_degree_eq_two ((hpmem _).mpr ⟨⟨2, by omega⟩, hu2⟩)
    rcases maxCut_noleaf_triple_type htf hdeg hports hnoleaf hmax h02 h01 h12 hd0 hd1 hd2 with
      ⟨hH0, hH1, hH2⟩ | ⟨hH0, _, hH2⟩
    · have hu1_lam : u1.1 = lam := by
        rcases hports_all u1.1 hH1 with h | h | h
        · exact (u1.2 (h ▸ by simp [Hex])).elim
        · exact (u1.2 (h ▸ by simp [Hex])).elim
        · exact h
      have hlam_in : some lamE ∈ lowCompVerts L C := by
        rw [hpmem]; refine ⟨⟨1, by omega⟩, ?_⟩; rw [hu1]; congr 1; exact Subtype.ext hu1_lam
      exact ⟨hlam_in, u0.1, u2.1,
        ⟨h02, hu1_lam ▸ hH1, hH0, hH2, hd0, hu1_lam ▸ hd1, hd2, hu1_lam ▸ h01, hu1_lam ▸ h12⟩, u0.2, u2.2⟩
    · exfalso
      have h0_lam : u0.1 = lam := by
        rcases hports_all u0.1 hH0 with h | h | h
        · exact (u0.2 (h ▸ by simp [Hex])).elim
        · exact (u0.2 (h ▸ by simp [Hex])).elim
        · exact h
      have h2_lam : u2.1 = lam := by
        rcases hports_all u2.1 hH2 with h | h | h
        · exact (u2.2 (h ▸ by simp [Hex])).elim
        · exact (u2.2 (h ▸ by simp [Hex])).elim
        · exact h
      exact h02 (h0_lam.trans h2_lam.symm)
  have hpair : ∃ C0 C1' : (lowSubgraph L).ConnectedComponent,
      IsChargedLowComp L C0 ∧ IsChargedLowComp L C1' ∧
      none ∈ lowCompVerts L C0 ∧ none ∉ lowCompVerts L C1' ∧ C0 ≠ C1' := by
    by_cases h1 : none ∈ lowCompVerts L C1
    · exact ⟨C1, C2, hC1_ch, hC2_ch, h1, fun h2 => hCne (hcomp_eq_of_mem h1 h2), hCne⟩
    · by_cases h2 : none ∈ lowCompVerts L C2
      · exact ⟨C2, C1, hC2_ch, hC1_ch, h2, h1, hCne.symm⟩
      · exact (hCne (hcomp_eq_of_mem (havoid_none C1 hC1_ch h1).1 (havoid_none C2 hC2_ch h2).1)).elim
  obtain ⟨C0, C1', hC0_ch, hC1'_ch, hnone_C0, hnone_not_C1', hC01_ne⟩ := hpair
  obtain ⟨hlam_C1', X, Y, hmid_lam, hX_not, hY_not⟩ := havoid_none C1' hC1'_ch hnone_not_C1'
  have hlam_not_C0 : some lamE ∉ lowCompVerts L C0 := fun h => hC01_ne (hcomp_eq_of_mem h hlam_C1')
  have hC0_closed : ∀ u v' : Option E_type, u ∈ lowCompVerts L C0 → L.Adj u v' → L.degree v' = 2 →
      v' ∈ lowCompVerts L C0 := by
    intro u v' hu hadj hdv
    obtain ⟨hdu, hcomp⟩ := (mem_lowCompVerts L C0 u).mp hu
    rw [mem_lowCompVerts]; refine ⟨hdv, ?_⟩; rw [← hcomp]
    exact (SimpleGraph.ConnectedComponent.eq.mpr
      (Adj.reachable (show (lowSubgraph L).Adj ⟨u, hdu⟩ ⟨v', hdv⟩ from hadj))).symm
  have hC0_card3 : 3 ≤ (lowCompVerts L C0).card := by
    have hpos : 0 < (lowCompVerts L C0).card := Finset.card_pos.mpr ⟨none, hnone_C0⟩
    unfold IsChargedLowComp at hC0_ch
    omega
  have hnot_both_high : ∀ (hp3 : F.degree D.p = 3) (hq3 : F.degree D.q = 3), False := by
    intro hp3 hq3
    have hsub1 : lowCompVerts L C0 ⊆ {none} := by
      intro z hz
      obtain ⟨_, hcz⟩ := (mem_lowCompVerts L C0 z).mp hz
      obtain ⟨_, hcn⟩ := (mem_lowCompVerts L C0 none).mp hnone_C0
      obtain ⟨walk⟩ := SimpleGraph.ConnectedComponent.exact (hcn.trans hcz.symm)
      cases walk with
      | nil => simp
      | @cons _ b' _ hadj _ =>
        exfalso
        have hb_mem : b'.1 ∈ L.neighborFinset none := (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj
        rw [hL_nb_none] at hb_mem; simp only [Finset.mem_insert, Finset.mem_singleton] at hb_mem
        have hb_deg : L.degree b'.1 = 2 := b'.2
        rcases hb_mem with h | h
        · rw [h, hL_deg_some' pE] at hb_deg; dsimp only [pE] at hb_deg; omega
        · rw [h, hL_deg_some' qE] at hb_deg; dsimp only [qE] at hb_deg; omega
    have := Finset.card_le_card hsub1; simp at this; omega
  have hp_low : F.degree D.p = 2 := by
    by_contra hpne2
    have hpF3 : F.degree D.p = 3 := by
      have h1 : 2 ≤ F.degree D.p := hnoleaf c hmax D.p
      have h2 : F.degree D.p + (noncrossingGraph H c).degree D.p = H.degree D.p :=
        degree_crossing_add_noncrossing H c D.p
      have h3 : H.degree D.p = 3 := D.hpH; omega
    have hq_low : F.degree D.q = 2 := by
      by_contra hqne2
      have hqF3 : F.degree D.q = 3 := by
        have h1 : 2 ≤ F.degree D.q := hnoleaf c hmax D.q
        have h2 : F.degree D.q + (noncrossingGraph H c).degree D.q = H.degree D.q :=
          degree_crossing_add_noncrossing H c D.q
        have h3 : H.degree D.q = 3 := D.hqH; omega
      exact hnot_both_high hpF3 hqF3
    have hq_cm' : D.q = D.cm := by
      by_contra hne; have h3 : F.degree D.q = 3 := D.hq_not_cm hne; omega
    have hq_in_C0 : some qE ∈ lowCompVerts L C0 :=
      hC0_closed none (some qE) hnone_C0 (Or.inr rfl) (by rw [hL_deg_some qE]; exact hq_low)
    obtain ⟨s, hqs, hsb⟩ := exists_other_neighbor_of_deg_two hq_low (a := b)
    have hs_not : s ∉ Hex := fun hsH => by
      rcases hF_bridge D.q D.hq_not s hsH hqs with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact D.hpq h1.symm
      · exact hsb h2
    have hs_low : F.degree s = 2 := by
      by_contra hsne2
      have hsF3 : F.degree s = 3 := by
        have h1 : 2 ≤ F.degree s := hnoleaf c hmax s
        have h2 : F.degree s + (noncrossingGraph H c).degree s = H.degree s :=
          degree_crossing_add_noncrossing H c s
        have h3 := hsub s; omega
      have hsub2 : lowCompVerts L C0 ⊆ {none, some qE} := by
        intro z hz
        obtain ⟨_, hcz⟩ := (mem_lowCompVerts L C0 z).mp hz
        obtain ⟨_, hcn⟩ := (mem_lowCompVerts L C0 none).mp hnone_C0
        obtain ⟨walk⟩ := SimpleGraph.ConnectedComponent.exact (hcn.trans hcz.symm)
        suffices h : ∀ {u1 u2 : {x : Option E_type | L.degree x = 2}} (w' : (lowSubgraph L).Walk u1 u2),
            (u1.1 = none ∨ u1.1 = some qE) → (u2.1 = none ∨ u2.1 = some qE) by
          rcases h walk (Or.inl rfl) with h1 | h1
          · exact Finset.mem_insert.mpr (Or.inl h1)
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h1))
        intro u1 u2 w'; induction w' with
        | nil => exact id
        | @cons a' b' _ hadj _ ih =>
          intro ha'; apply ih
          have hLadj : L.Adj a'.1 b'.1 := hadj
          rcases ha' with ha0 | haq
          · have hb_mem : b'.1 ∈ L.neighborFinset none := (SimpleGraph.mem_neighborFinset _ _ _).mpr (ha0 ▸ hLadj)
            rw [hL_nb_none] at hb_mem; simp only [Finset.mem_insert, Finset.mem_singleton] at hb_mem
            rcases hb_mem with h | h
            · exfalso; have hbd : L.degree b'.1 = 2 := b'.2; rw [h, hL_deg_some' pE] at hbd; dsimp only [pE] at hbd; omega
            · exact Or.inr h
          · cases hb_eq : b'.1 with
            | none => exact Or.inl rfl
            | some bE =>
              exfalso
              have hqb : F.Adj D.q bE.1 := by rw [haq, hb_eq] at hLadj; exact hLadj
              have hnb_q : F.neighborFinset D.q = {b, s} :=
                neighborFinset_eq_pair_of_deg_two hq_low hsb.symm (F.symm.symm _ _ D.hbq) hqs
              have hb_mem : bE.1 ∈ ({b, s} : Finset _) := hnb_q ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr hqb
              simp only [Finset.mem_insert, Finset.mem_singleton] at hb_mem
              rcases hb_mem with h1 | h1
              · exact bE.2 (h1 ▸ by simp [Hex])
              · have hbd : L.degree b'.1 = 2 := b'.2; rw [hb_eq, hL_deg_some' bE, h1] at hbd; omega
      have hcard_le := (Finset.card_le_card hsub2).trans Finset.card_le_two; omega
    rcases (D.hq_eq_cm hq_cm').2 s hqs hsb with hs3 | hsH2
    · have hs3' : F.degree s = 3 := hs3; omega
    · have hs_lam : s = lam := by
        rcases hports_all s hsH2 with h | h | h
        · exact (hs_not (h ▸ by simp [Hex])).elim
        · exact (hs_not (h ▸ by simp [Hex])).elim
        · exact h
      have h1 := hC0_closed (some qE) (some ⟨s, hs_not⟩) hq_in_C0 hqs (by rw [hL_deg_some]; exact hs_low)
      exact hlam_not_C0 ((show (some ⟨s, hs_not⟩ : Option E_type) = some lamE by congr 1; exact Subtype.ext hs_lam) ▸ h1)
  have hq_low : F.degree D.q = 2 := by
    by_contra hqne2
    have hqF3 : F.degree D.q = 3 := by
      have h1 : 2 ≤ F.degree D.q := hnoleaf c hmax D.q
      have h2 : F.degree D.q + (noncrossingGraph H c).degree D.q = H.degree D.q :=
        degree_crossing_add_noncrossing H c D.q
      have h3 : H.degree D.q = 3 := D.hqH; omega
    have hp_dm' : D.p = D.dm := by
      by_contra hne; have h3 : F.degree D.p = 3 := D.hp_not_dm hne; omega
    have hp_in_C0 : some pE ∈ lowCompVerts L C0 :=
      hC0_closed none (some pE) hnone_C0 (Or.inl rfl) (by rw [hL_deg_some pE]; exact hp_low)
    obtain ⟨t, hpt, hta⟩ := exists_other_neighbor_of_deg_two hp_low (a := a)
    have ht_not : t ∉ Hex := fun htH => by
      rcases hF_bridge D.p D.hp_not t htH hpt with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hta h2
      · exact D.hpq h1
    have ht_low : F.degree t = 2 := by
      by_contra htne2
      have htF3 : F.degree t = 3 := by
        have h1 : 2 ≤ F.degree t := hnoleaf c hmax t
        have h2 : F.degree t + (noncrossingGraph H c).degree t = H.degree t :=
          degree_crossing_add_noncrossing H c t
        have h3 := hsub t; omega
      have hsub2 : lowCompVerts L C0 ⊆ {none, some pE} := by
        intro z hz
        obtain ⟨_, hcz⟩ := (mem_lowCompVerts L C0 z).mp hz
        obtain ⟨_, hcn⟩ := (mem_lowCompVerts L C0 none).mp hnone_C0
        obtain ⟨walk⟩ := SimpleGraph.ConnectedComponent.exact (hcn.trans hcz.symm)
        suffices h : ∀ {u1 u2 : {x : Option E_type | L.degree x = 2}} (w' : (lowSubgraph L).Walk u1 u2),
            (u1.1 = none ∨ u1.1 = some pE) → (u2.1 = none ∨ u2.1 = some pE) by
          rcases h walk (Or.inl rfl) with h1 | h1
          · exact Finset.mem_insert.mpr (Or.inl h1)
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h1))
        intro u1 u2 w'; induction w' with
        | nil => exact id
        | @cons a' b' _ hadj _ ih =>
          intro ha'; apply ih
          have hLadj : L.Adj a'.1 b'.1 := hadj
          rcases ha' with ha0 | hap'
          · have hb_mem : b'.1 ∈ L.neighborFinset none := (SimpleGraph.mem_neighborFinset _ _ _).mpr (ha0 ▸ hLadj)
            rw [hL_nb_none] at hb_mem; simp only [Finset.mem_insert, Finset.mem_singleton] at hb_mem
            rcases hb_mem with h | h
            · exact Or.inr h
            · exfalso; have hbd : L.degree b'.1 = 2 := b'.2; rw [h, hL_deg_some' qE] at hbd; dsimp only [qE] at hbd; omega
          · cases hb_eq : b'.1 with
            | none => exact Or.inl rfl
            | some bE =>
              exfalso
              have hpb : F.Adj D.p bE.1 := by rw [hap', hb_eq] at hLadj; exact hLadj
              have hnb_p : F.neighborFinset D.p = {a, t} :=
                neighborFinset_eq_pair_of_deg_two hp_low hta.symm (F.symm.symm _ _ D.hap) hpt
              have hb_mem : bE.1 ∈ ({a, t} : Finset _) := hnb_p ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr hpb
              simp only [Finset.mem_insert, Finset.mem_singleton] at hb_mem
              rcases hb_mem with h1 | h1
              · exact bE.2 (h1 ▸ by simp [Hex])
              · have hbd : L.degree b'.1 = 2 := b'.2; rw [hb_eq, hL_deg_some' bE, h1] at hbd; omega
      have hcard_le := (Finset.card_le_card hsub2).trans Finset.card_le_two; omega
    rcases (D.hp_eq_dm hp_dm').2 t hpt hta with ht3 | htH2
    · have ht3' : F.degree t = 3 := ht3; omega
    · have ht_lam : t = lam := by
        rcases hports_all t htH2 with h | h | h
        · exact (ht_not (h ▸ by simp [Hex])).elim
        · exact (ht_not (h ▸ by simp [Hex])).elim
        · exact h
      have h1 := hC0_closed (some pE) (some ⟨t, ht_not⟩) hp_in_C0 hpt (by rw [hL_deg_some]; exact ht_low)
      exact hlam_not_C0 ((show (some ⟨t, ht_not⟩ : Option E_type) = some lamE by congr 1; exact Subtype.ext ht_lam) ▸ h1)
  have hp_dm : D.p = D.dm := by
    by_contra hne; have h3 : F.degree D.p = 3 := D.hp_not_dm hne; omega
  have hq_cm : D.q = D.cm := by
    by_contra hne; have h3 : F.degree D.q = 3 := D.hq_not_cm hne; omega
  obtain ⟨t, hpt, hta⟩ := exists_other_neighbor_of_deg_two hp_low (a := a)
  obtain ⟨s, hqs, hsb⟩ := exists_other_neighbor_of_deg_two hq_low (a := b)
  have ht_not : t ∉ Hex := fun htH => by
    rcases hF_bridge D.p D.hp_not t htH hpt with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hta h2
    · exact D.hpq h1
  have hs_not : s ∉ Hex := fun hsH => by
    rcases hF_bridge D.q D.hq_not s hsH hqs with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact D.hpq h1.symm
    · exact hsb h2
  have hp_in_C0 : some pE ∈ lowCompVerts L C0 :=
    hC0_closed none (some pE) hnone_C0 (Or.inl rfl) (by rw [hL_deg_some pE]; exact hp_low)
  have hq_in_C0 : some qE ∈ lowCompVerts L C0 :=
    hC0_closed none (some qE) hnone_C0 (Or.inr rfl) (by rw [hL_deg_some qE]; exact hq_low)
  have htF3 : F.degree t = 3 := by
    rcases (D.hp_eq_dm hp_dm).2 t hpt hta with h3 | h2
    · exact h3
    · exfalso
      have ht_lam : t = lam := by
        rcases hports_all t h2 with h | h | h
        · exact (ht_not (h ▸ by simp [Hex])).elim
        · exact (ht_not (h ▸ by simp [Hex])).elim
        · exact h
      have h1 := hC0_closed (some pE) (some ⟨t, ht_not⟩) hp_in_C0 hpt
        (by rw [hL_deg_some]; exact (noleaf_port_nc_deg_zero (hnoleaf c hmax) h2).1)
      exact hlam_not_C0 ((show (some ⟨t, ht_not⟩ : Option E_type) = some lamE by congr 1; exact Subtype.ext ht_lam) ▸ h1)
  have hsF3 : F.degree s = 3 := by
    rcases (D.hq_eq_cm hq_cm).2 s hqs hsb with h3 | h2
    · exact h3
    · exfalso
      have hs_lam : s = lam := by
        rcases hports_all s h2 with h | h | h
        · exact (hs_not (h ▸ by simp [Hex])).elim
        · exact (hs_not (h ▸ by simp [Hex])).elim
        · exact h
      have h1 := hC0_closed (some qE) (some ⟨s, hs_not⟩) hq_in_C0 hqs
        (by rw [hL_deg_some]; exact (noleaf_port_nc_deg_zero (hnoleaf c hmax) h2).1)
      exact hlam_not_C0 ((show (some ⟨s, hs_not⟩ : Option E_type) = some lamE by congr 1; exact Subtype.ext hs_lam) ▸ h1)
  have hX_ne_p : X ≠ D.p := fun h => hlam_not_C0
    (hC0_closed (some pE) (some lamE) hp_in_C0 (show F.Adj D.p lam from h ▸ hmid_lam.2.2.2.2.2.2.2.1)
      (by rw [hL_deg_some]; exact hmid_lam.2.2.2.2.2.1))
  have hX_ne_q : X ≠ D.q := fun h => hlam_not_C0
    (hC0_closed (some qE) (some lamE) hq_in_C0 (show F.Adj D.q lam from h ▸ hmid_lam.2.2.2.2.2.2.2.1)
      (by rw [hL_deg_some]; exact hmid_lam.2.2.2.2.2.1))
  have hY_ne_p : Y ≠ D.p := fun h => hlam_not_C0
    (hC0_closed (some pE) (some lamE) hp_in_C0 (show F.Adj D.p lam from F.symm.symm _ _ (h ▸ hmid_lam.2.2.2.2.2.2.2.2))
      (by rw [hL_deg_some]; exact hmid_lam.2.2.2.2.2.1))
  have hY_ne_q : Y ≠ D.q := fun h => hlam_not_C0
    (hC0_closed (some qE) (some lamE) hq_in_C0 (show F.Adj D.q lam from F.symm.symm _ _ (h ▸ hmid_lam.2.2.2.2.2.2.2.2))
      (by rw [hL_deg_some]; exact hmid_lam.2.2.2.2.2.1))
  have hlam_ne_p : lam ≠ D.p := fun h => absurd ((h ▸ hlamH).symm.trans D.hpH) (by decide)
  have hlam_ne_q : lam ≠ D.q := fun h => absurd ((h ▸ hlamH).symm.trans D.hqH) (by decide)
  exact ⟨⟨D.p, D.q, t, s, lam, X, Y, D.hap, D.hpx, D.hpw, D.hnb_a, D.hbq, D.hqy, D.hqw, D.hnb_b,
    hp_dm ▸ D.hdm, hq_cm ▸ D.hcm, D.hp_not, D.hq_not, D.hpq, hp_low, hq_low, D.hpH, D.hqH,
    hpt, hta, htF3, hqs, hsb, hsF3, hlamH, hlam_r, hlam_w, hmid_lam,
    hX_not, hY_not, hlam_not, hX_ne_p, hX_ne_q, hY_ne_p, hY_ne_q, hlam_ne_p, hlam_ne_q,
    D.hHex6, D.hk3⟩⟩

/-- Non-bipartite TDS lift for `tripleQuotientGraph`: any TDS `D*` of `tripleQuotientGraph K x r y a b`
lifts to a TDS `D` of `K` with `D.card ≤ D*.card + 2`. -/
private lemma nonbip_triple_quotient_lift {W : Type*} [Fintype W] [DecidableEq W]
    {K : SimpleGraph W} [DecidableRel K.Adj]
    {x r y a b : W}
    (hxr : K.Adj x r) (hry : K.Adj r y)
    (hxa : K.Adj x a) (hyb : K.Adj y b)
    (ha_not : a ∉ ({x, r, y, b} : Finset W))
    {Dstar : Finset {v : W // v ∉ ({x, r, y, b} : Finset W)}}
    (hDstar : IsTotalDominatingSet (tripleQuotientGraph K x r y a b) Dstar) :
    ∃ D : Finset W, IsTotalDominatingSet K D ∧ D.card ≤ Dstar.card + 2 := by
  let qK : {v : W // v ∉ ({x, r, y, b} : Finset W)} := ⟨a, ha_not⟩
  obtain ⟨d0, hd0_mem, hd0_adj⟩ := hDstar qK
  have hd0_ne_a : d0.1 ≠ a := fun h => hd0_adj.1 (Subtype.ext h)
  have hd0_ab : K.Adj d0.1 a ∨ K.Adj d0.1 b := by
    have h := hd0_adj.2
    rw [if_neg hd0_ne_a, if_pos rfl] at h
    exact h
  let arm : W := if K.Adj d0.1 a then y else x
  have harm_r : K.Adj arm r := by
    dsimp [arm]; split_ifs
    · exact K.symm.symm _ _ hry
    · exact hxr
  have harm_cov : (K.Adj d0.1 a ∧ K.Adj arm b) ∨ (K.Adj d0.1 b ∧ K.Adj arm a) := by
    dsimp [arm]; split_ifs with h
    · exact Or.inl ⟨h, hyb⟩
    · rcases hd0_ab with h1 | h2
      · exact (h h1).elim
      · exact Or.inr ⟨h2, hxa⟩
  by_cases hq_in : qK ∈ Dstar
  · let D : Finset W := insert b (insert arm (Dstar.image Subtype.val))
    refine ⟨D, ?_, ?_⟩
    · intro z
      by_cases hzx : z = x
      · subst hzx; exact ⟨a, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨qK, hq_in, rfl⟩)), K.symm.symm _ _ hxa⟩
      · by_cases hzy : z = y
        · subst hzy; exact ⟨b, Finset.mem_insert_self b _, K.symm.symm _ _ hyb⟩
        · by_cases hzr : z = r
          · subst hzr; exact ⟨arm, Finset.mem_insert_of_mem (Finset.mem_insert_self arm _), harm_r⟩
          · by_cases hza : z = a
            · subst hza
              rcases harm_cov with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact ⟨d0.1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                  (Finset.mem_image.mpr ⟨d0, hd0_mem, rfl⟩)), h1⟩
              · exact ⟨arm, Finset.mem_insert_of_mem (Finset.mem_insert_self arm _), h2⟩
            · by_cases hzb : z = b
              · subst hzb
                rcases harm_cov with ⟨_, h2⟩ | ⟨h1, _⟩
                · exact ⟨arm, Finset.mem_insert_of_mem (Finset.mem_insert_self arm _), h2⟩
                · exact ⟨d0.1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                    (Finset.mem_image.mpr ⟨d0, hd0_mem, rfl⟩)), h1⟩
              · have hz_not : z ∉ ({x, r, y, b} : Finset W) := by simp [hzx, hzr, hzy, hzb]
                obtain ⟨d, hd_mem, hdz⟩ := hDstar ⟨z, hz_not⟩
                have h := hdz.2
                by_cases hda : d.1 = a
                · rw [if_pos hda] at h
                  rcases h with h1 | h2
                  · exact ⟨a, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                      (Finset.mem_image.mpr ⟨qK, hq_in, rfl⟩)), h1⟩
                  · exact ⟨b, Finset.mem_insert_self b _, h2⟩
                · rw [if_neg hda, if_neg hza] at h
                  exact ⟨d.1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                    (Finset.mem_image.mpr ⟨d, hd_mem, rfl⟩)), h⟩
    · calc D.card ≤ (insert arm (Dstar.image Subtype.val)).card + 1 := Finset.card_insert_le _ _
        _ ≤ (Dstar.image Subtype.val).card + 2 := by
            have := Finset.card_insert_le arm (Dstar.image Subtype.val); omega
        _ ≤ Dstar.card + 2 := Nat.add_le_add_right Finset.card_image_le 2
  · let D : Finset W := insert r (insert arm (Dstar.image Subtype.val))
    refine ⟨D, ?_, ?_⟩
    · intro z
      by_cases hzx : z = x
      · subst hzx; exact ⟨r, Finset.mem_insert_self r _, K.symm.symm _ _ hxr⟩
      · by_cases hzy : z = y
        · subst hzy; exact ⟨r, Finset.mem_insert_self r _, hry⟩
        · by_cases hzr : z = r
          · subst hzr; exact ⟨arm, Finset.mem_insert_of_mem (Finset.mem_insert_self arm _), harm_r⟩
          · by_cases hza : z = a
            · subst hza
              rcases harm_cov with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact ⟨d0.1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                  (Finset.mem_image.mpr ⟨d0, hd0_mem, rfl⟩)), h1⟩
              · exact ⟨arm, Finset.mem_insert_of_mem (Finset.mem_insert_self arm _), h2⟩
            · by_cases hzb : z = b
              · subst hzb
                rcases harm_cov with ⟨_, h2⟩ | ⟨h1, _⟩
                · exact ⟨arm, Finset.mem_insert_of_mem (Finset.mem_insert_self arm _), h2⟩
                · exact ⟨d0.1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                    (Finset.mem_image.mpr ⟨d0, hd0_mem, rfl⟩)), h1⟩
              · have hz_not : z ∉ ({x, r, y, b} : Finset W) := by simp [hzx, hzr, hzy, hzb]
                obtain ⟨d, hd_mem, hdz⟩ := hDstar ⟨z, hz_not⟩
                have hda : d.1 ≠ a := fun h => hq_in ((Subtype.ext h : d = qK) ▸ hd_mem)
                have h := hdz.2
                rw [if_neg hda, if_neg hza] at h
                exact ⟨d.1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                  (Finset.mem_image.mpr ⟨d, hd_mem, rfl⟩)), h⟩
    · calc D.card ≤ (insert arm (Dstar.image Subtype.val)).card + 1 := Finset.card_insert_le _ _
        _ ≤ (Dstar.image Subtype.val).card + 2 := by
            have := Finset.card_insert_le arm (Dstar.image Subtype.val); omega
        _ ≤ Dstar.card + 2 := Nat.add_le_add_right Finset.card_image_le 2

end AntipodalHexagon


section AntipodalDoubleDiamond

private lemma finset_sum_insert_le {α : Type*} [DecidableEq α] (a : α) (s : Finset α) (f : α → ℕ) :
    ∑ x ∈ insert a s, f x ≤ f a + ∑ x ∈ s, f x := by
  by_cases h : a ∈ s
  · rw [Finset.insert_eq_of_mem h]; omega
  · rw [Finset.sum_insert h]

/-- Switching any vertex set `U` disjoint from `Hex ∪ {p, q}` into another maximum cut preserves
the antipodal hexagon and all four exterior edges, forcing `t, s ∉ U`, `F'.degree t = F'.degree s = 3`,
and `F'.degree X = F'.degree Y = 2`. -/
private lemma antipodal_switch_preserves_hex
    (hHY : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      H.Connected → (∀ v : Fin n, 2 ≤ H.degree v) → (∃ v : Fin n, 3 ≤ H.degree v) →
      (∀ C₁ C₂ : (lowSubgraph H).ConnectedComponent,
        4 ≤ (lowCompVerts H C₁).card → 4 ≤ (lowCompVerts H C₂).card → C₁ = C₂) →
      2 * totalDominationNumber H ≤ n + hyChargedCount H)
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (htfG : G.CliqueFree 3) (hcubicG : G.IsRegularOfDegree 3)
    (htight : 4 * k12IsolationNumber G = Fintype.card V)
    (v : V)
    (hconnH : (G.induce {x : V | x ≠ v}).Connected)
    (hnoleaf : ∀ c' : {x : V | x ≠ v} → Bool,
      IsMaxCut (G.induce {x : V | x ≠ v}) c' →
      ∀ x, 2 ≤ (crossingGraph (G.induce {x : V | x ≠ v}) c').degree x)
    (hge : k12IsolationNumber G ≤ k12IsolationNumber (G.induce {x : V | x ≠ v}))
    {c : {x : V | x ≠ v} → Bool} (hmax : IsMaxCut (G.induce {x : V | x ≠ v}) c)
    {x r y a b w : {x : V | x ≠ v}}
    (hmid : IsMiddleTriple (G.induce {x : V | x ≠ v}) c x r y)
    (hxa : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj x a) (har : a ≠ r)
    (hyb : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj y b) (hbr : b ≠ r)
    (hwH : (G.induce {x : V | x ≠ v}).degree w = 2) (hwr : w ≠ r)
    (hwa : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj w a)
    (hwb : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj w b)
    (O : AntipodalOneVertexData G v c x r y a b w)
    {U : Finset {x : V | x ≠ v}}
    (hmax' : IsMaxCut (G.induce {x : V | x ≠ v}) (switchCut c U))
    (hdisj : Disjoint U ({r, x, a, w, b, y, O.p, O.q} : Finset {x : V | x ≠ v})) :
    O.t ∉ U ∧ O.s ∉ U ∧
    (crossingGraph (G.induce {x : V | x ≠ v}) (switchCut c U)).degree O.t = 3 ∧
    (crossingGraph (G.induce {x : V | x ≠ v}) (switchCut c U)).degree O.s = 3 ∧
    (crossingGraph (G.induce {x : V | x ≠ v}) (switchCut c U)).degree O.X = 2 ∧
    (crossingGraph (G.induce {x : V | x ≠ v}) (switchCut c U)).degree O.Y = 2 := by
  classical
  set H := G.induce {x : V | x ≠ v}
  set F := crossingGraph H c
  set N := noncrossingGraph H c
  set c' := switchCut c U
  set F' := crossingGraph H c'
  set N' := noncrossingGraph H c'
  have hsub : ∀ z, H.degree z ≤ 3 := induce_ne_subcubic hcubicG v
  have hnot_mem : ∀ z ∈ ({r, x, a, w, b, y, O.p, O.q} : Finset _), z ∉ U :=
    fun z hz hU => (Finset.disjoint_left.mp hdisj) hU hz
  have hrU : r ∉ U := hnot_mem r (by simp)
  have hxU : x ∉ U := hnot_mem x (by simp)
  have haU : a ∉ U := hnot_mem a (by simp)
  have hwU : w ∉ U := hnot_mem w (by simp)
  have hbU : b ∉ U := hnot_mem b (by simp)
  have hyU : y ∉ U := hnot_mem y (by simp)
  have hpU : O.p ∉ U := hnot_mem O.p (by simp)
  have hqU : O.q ∉ U := hnot_mem O.q (by simp)
  have ⟨hxy, hrH, hxH, hyH, hxF, hrF, hyF, hxr, hry⟩ := hmid
  have hc_xy : c x = c y := bool_eq_of_ne_ne hxr.2 hry.2
  have hc_px : c O.p = c x := O.hyp.2.symm.trans hc_xy.symm
  have hc_qx : c O.q = c x := O.hxq.2.symm
  have htU : O.t ∉ U := by
    intro ht
    have hpy' : N'.Adj O.p y := ⟨H.symm.symm _ _ O.hyp.1, by simp [c', switchCut, hpU, hyU, O.hyp.2]⟩
    have hpt' : N'.Adj O.p O.t := (switchCut_noncrossing_adj_out_in hpU ht).mpr O.hpt
    have hyt : y ≠ O.t := fun h => O.hpt.2 (hc_px.trans (hc_xy.trans (h ▸ rfl)))
    have hNge2 : 2 ≤ N'.degree O.p := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hsub2 : ({y, O.t} : Finset _) ⊆ N'.neighborFinset O.p := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [SimpleGraph.mem_neighborFinset]
        rcases hz with rfl | rfl; exact hpy'; exact hpt'
      calc 2 = ({y, O.t} : Finset _).card := (Finset.card_pair hyt).symm
        _ ≤ (N'.neighborFinset O.p).card := Finset.card_le_card hsub2
    have hsum : F'.degree O.p + N'.degree O.p = H.degree O.p := degree_crossing_add_noncrossing H c' O.p
    have hge2 : 2 ≤ F'.degree O.p := hnoleaf c' hmax' O.p
    have hpH : H.degree O.p = 3 := O.hpH
    omega
  have hsU : O.s ∉ U := by
    intro hs
    have hqx' : N'.Adj O.q x := ⟨H.symm.symm _ _ O.hxq.1, by simp [c', switchCut, hqU, hxU, O.hxq.2]⟩
    have hqs' : N'.Adj O.q O.s := (switchCut_noncrossing_adj_out_in hqU hs).mpr O.hqs
    have hxs : x ≠ O.s := fun h => O.hqs.2 (hc_qx.trans (h ▸ rfl))
    have hNge2 : 2 ≤ N'.degree O.q := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hsub2 : ({x, O.s} : Finset _) ⊆ N'.neighborFinset O.q := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [SimpleGraph.mem_neighborFinset]
        rcases hz with rfl | rfl; exact hqx'; exact hqs'
      calc 2 = ({x, O.s} : Finset _).card := (Finset.card_pair hxs).symm
        _ ≤ (N'.neighborFinset O.q).card := Finset.card_le_card hsub2
    have hsum : F'.degree O.q + N'.degree O.q = H.degree O.q := degree_crossing_add_noncrossing H c' O.q
    have hge2 : 2 ≤ F'.degree O.q := hnoleaf c' hmax' O.q
    have hqH : H.degree O.q = 3 := O.hqH
    omega
  have hnb_x_F : F.neighborFinset x = {r, a} := neighborFinset_eq_pair_of_deg_two hxF har.symm hxr hxa
  have hnb_y_F : F.neighborFinset y = {r, b} := neighborFinset_eq_pair_of_deg_two hyF hbr.symm (F.symm.symm _ _ hry) hyb
  have hnb_x_N : N.neighborFinset x = {O.q} := by
    ext z; rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    exact ⟨fun hz => maxCut_noncrossing_matching hsub hmax hz O.hxq, fun h => h ▸ O.hxq⟩
  have hnb_y_N : N.neighborFinset y = {O.p} := by
    ext z; rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    exact ⟨fun hz => maxCut_noncrossing_matching hsub hmax hz O.hyp, fun h => h ▸ O.hyp⟩
  have hxF' : F'.degree x = 2 := by
    rw [switchCut_degree_out_unchanged H c U hxU
      (fun u hu hxu => by
        have hm : u ∈ F.neighborFinset x := (SimpleGraph.mem_neighborFinset _ _ _).mpr hxu
        rw [hnb_x_F] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl; exact hrU hu; exact haU hu)
      (fun u hu hxu => by
        have hm : u ∈ N.neighborFinset x := (SimpleGraph.mem_neighborFinset _ _ _).mpr hxu
        rw [hnb_x_N, Finset.mem_singleton] at hm; exact hqU (hm ▸ hu))]
    exact hxF
  have hyF' : F'.degree y = 2 := by
    rw [switchCut_degree_out_unchanged H c U hyU
      (fun u hu hyu => by
        have hm : u ∈ F.neighborFinset y := (SimpleGraph.mem_neighborFinset _ _ _).mpr hyu
        rw [hnb_y_F] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl; exact hrU hu; exact hbU hu)
      (fun u hu hyu => by
        have hm : u ∈ N.neighborFinset y := (SimpleGraph.mem_neighborFinset _ _ _).mpr hyu
        rw [hnb_y_N, Finset.mem_singleton] at hm; exact hpU (hm ▸ hu))]
    exact hyF
  have hrF' : F'.degree r = 2 := (noleaf_port_nc_deg_zero (hnoleaf c' hmax') hrH).1
  have hxr' : F'.Adj x r := (switchCut_crossing_adj_out_out hxU hrU).mpr hxr
  have hry' : F'.Adj r y := (switchCut_crossing_adj_out_out hrU hyU).mpr hry
  have hxa' : F'.Adj x a := (switchCut_crossing_adj_out_out hxU haU).mpr hxa
  have hyb' : F'.Adj y b := (switchCut_crossing_adj_out_out hyU hbU).mpr hyb
  have hwa' : F'.Adj w a := (switchCut_crossing_adj_out_out hwU haU).mpr hwa
  have hwb' : F'.Adj w b := (switchCut_crossing_adj_out_out hwU hbU).mpr hwb
  have hmid' : IsMiddleTriple H c' x r y := ⟨hxy, hrH, hxH, hyH, hxF', hrF', hyF', hxr', hry'⟩
  have hab : a ≠ b :=
    (middleTriple_ext_props (induce_ne_cliqueFree_three htfG v)
      (induce_ne_degree_two_or_three hcubicG v) (induce_ne_ports_indep htfG hcubicG v)
      hnoleaf hmax hmid hxa har hyb hbr).2.2.2.2.2.2.1
  obtain ⟨O'⟩ := antipodal_one_vertex_test hHY G htfG hcubicG htight v hconnH hnoleaf hge hmax'
    hmid' hxa' har hyb' hbr hab hwr hwH hwa' hwb'
  have hap' : F'.Adj a O.p := (switchCut_crossing_adj_out_out haU hpU).mpr O.hap
  have hbq' : F'.Adj b O.q := (switchCut_crossing_adj_out_out hbU hqU).mpr O.hbq
  have hp_eq : O'.p = O.p := by
    have hmem : O.p ∈ F'.neighborFinset a := (SimpleGraph.mem_neighborFinset _ _ _).mpr hap'
    rw [O'.hnb_a] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h
    · exact (O.hpx h).elim
    · exact (O.hpw h).elim
    · exact h.symm
  have hq_eq : O'.q = O.q := by
    have hmem : O.q ∈ F'.neighborFinset b := (SimpleGraph.mem_neighborFinset _ _ _).mpr hbq'
    rw [O'.hnb_b] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h
    · exact (O.hqy h).elim
    · exact (O.hqw h).elim
    · exact h.symm
  have hpt' : F'.Adj O.p O.t := (switchCut_crossing_adj_out_out hpU htU).mpr O.hpt
  have hqs' : F'.Adj O.q O.s := (switchCut_crossing_adj_out_out hqU hsU).mpr O.hqs
  have hnb_p' : F'.neighborFinset O'.p = {a, O'.t} :=
    neighborFinset_eq_pair_of_deg_two O'.hpF2 O'.hta.symm (F'.symm.symm _ _ O'.hap) O'.hpt
  have hnb_q' : F'.neighborFinset O'.q = {b, O'.s} :=
    neighborFinset_eq_pair_of_deg_two O'.hqF2 O'.hsb.symm (F'.symm.symm _ _ O'.hbq) O'.hqs
  have ht_eq : O'.t = O.t := by
    have hmem : O.t ∈ F'.neighborFinset O'.p := by rw [hp_eq, SimpleGraph.mem_neighborFinset]; exact hpt'
    rw [hnb_p'] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · exact (O.hta h).elim
    · exact h.symm
  have hs_eq : O'.s = O.s := by
    have hmem : O.s ∈ F'.neighborFinset O'.q := by rw [hq_eq, SimpleGraph.mem_neighborFinset]; exact hqs'
    rw [hnb_q'] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · exact (O.hsb h).elim
    · exact h.symm
  have hlam_eq : O'.lam = O.lam := by
    obtain ⟨p3, _, _, _, hp3_all⟩ := exists_unique_third_port hcubicG v hrH hwH hwr.symm
    have h1 : O'.lam = p3 := by
      rcases hp3_all O'.lam O'.hlamH with h | h | h
      · exact (O'.hlam_r h).elim
      · exact (O'.hlam_w h).elim
      · exact h
    have h2 : O.lam = p3 := by
      rcases hp3_all O.lam O.hlamH with h | h | h
      · exact (O.hlam_r h).elim
      · exact (O.hlam_w h).elim
      · exact h
    exact h1.trans h2.symm
  have hnb_lam_H : H.neighborFinset O.lam = {O.X, O.Y} :=
    neighborFinset_eq_pair_of_deg_two O.hlamH O.hmid_lam.1
      (H.symm.symm _ _ O.hmid_lam.2.2.2.2.2.2.2.1.1) O.hmid_lam.2.2.2.2.2.2.2.2.1
  have hnb_lam_H' : H.neighborFinset O.lam = {O'.X, O'.Y} := by
    rw [← hlam_eq]
    exact neighborFinset_eq_pair_of_deg_two O'.hlamH O'.hmid_lam.1
      (H.symm.symm _ _ O'.hmid_lam.2.2.2.2.2.2.2.1.1) O'.hmid_lam.2.2.2.2.2.2.2.2.1
  have hX_mem : O.X ∈ ({O'.X, O'.Y} : Finset _) := by rw [← hnb_lam_H', hnb_lam_H]; simp
  have hY_mem : O.Y ∈ ({O'.X, O'.Y} : Finset _) := by rw [← hnb_lam_H', hnb_lam_H]; simp
  have hXF' : F'.degree O.X = 2 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hX_mem
    rcases hX_mem with h | h
    · rw [h]; exact O'.hmid_lam.2.2.2.2.1
    · rw [h]; exact O'.hmid_lam.2.2.2.2.2.2.1
  have hYF' : F'.degree O.Y = 2 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hY_mem
    rcases hY_mem with h | h
    · rw [h]; exact O'.hmid_lam.2.2.2.2.1
    · rw [h]; exact O'.hmid_lam.2.2.2.2.2.2.1
  exact ⟨htU, hsU, by rw [← ht_eq]; exact O'.htF3, by rw [← hs_eq]; exact O'.hsF3, hXF', hYF'⟩

/-- Core-exterior data for the third middle triple `O.X - O.lam - O.Y` in the double-diamond
reduction of `prop:antipodal`. -/
private structure AntipodalCoreExtData {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V)
    (c : {x : V | x ≠ v} → Bool) (x r y a b w : {x : V | x ≠ v})
    (O : AntipodalOneVertexData G v c x r y a b w) where
  A : {x : V | x ≠ v}
  B : {x : V | x ≠ v}
  hXA : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj O.X A
  hAl : A ≠ O.lam
  hYB : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj O.Y B
  hBl : B ≠ O.lam
  hAF3 : (crossingGraph (G.induce {x : V | x ≠ v}) c).degree A = 3
  hBF3 : (crossingGraph (G.induce {x : V | x ≠ v}) c).degree B = 3
  hAB : A ≠ B
  hA_not : A ∉ ({r, x, a, w, b, y, O.p, O.q} : Finset {x : V | x ≠ v})
  hB_not : B ∉ ({r, x, a, w, b, y, O.p, O.q} : Finset {x : V | x ≠ v})
  ht_not : O.t ∉ ({r, x, a, w, b, y, O.p, O.q} : Finset {x : V | x ≠ v})
  hs_not : O.s ∉ ({r, x, a, w, b, y, O.p, O.q} : Finset {x : V | x ≠ v})
  hAt : A ≠ O.t
  hAs : A ≠ O.s
  hBt : B ≠ O.t
  hBs : B ≠ O.s
  hcommon_high : ∀ u, (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj A u →
    (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj B u →
    u ∉ ({r, x, a, w, b, y, O.p, O.q} : Finset {x : V | x ≠ v}) ∧
    u ∉ ({O.X, O.lam, O.Y, A, B} : Finset {x : V | x ≠ v}) ∧
    (crossingGraph (G.induce {x : V | x ≠ v}) c).degree u = 3
  hcommon_uniq : ∀ u u',
    (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj A u →
    (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj B u →
    (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj A u' →
    (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj B u' → u = u'
  hcommon_third_high : ∀ u h,
    (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj A u →
    (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj B u →
    (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj u h →
    h ≠ A → h ≠ B → h ∉ ({r, x, a, w, b, y, O.p, O.q} : Finset {x : V | x ≠ v}) →
    (crossingGraph (G.induce {x : V | x ≠ v}) c).degree h = 3

/-- Helper: membership in `{r, x, a, w, b, y, p, q}` splits cleanly into `Hex ∪ {p, q}`. -/
private lemma mem_E0_iff {W : Type*} [DecidableEq W] {r x a w b y p q z : W} :
    z ∈ ({r, x, a, w, b, y, p, q} : Finset W) ↔
    z ∈ ({r, x, a, w, b, y} : Finset W) ∨ z = p ∨ z = q := by
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro ((rfl | rfl | rfl | rfl | rfl | rfl) | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))

/-- Helper: crossing bridge lemma for `AntipodalOneVertexData`. -/
private lemma antipodal_F_bridge
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (htfG : G.CliqueFree 3) (hcubicG : G.IsRegularOfDegree 3) (v : V)
    (hnoleaf : ∀ c' : {x : V | x ≠ v} → Bool,
      IsMaxCut (G.induce {x : V | x ≠ v}) c' →
      ∀ x, 2 ≤ (crossingGraph (G.induce {x : V | x ≠ v}) c').degree x)
    {c : {x : V | x ≠ v} → Bool} (hmax : IsMaxCut (G.induce {x : V | x ≠ v}) c)
    {x r y a b w : {x : V | x ≠ v}}
    (hmid : IsMiddleTriple (G.induce {x : V | x ≠ v}) c x r y)
    (hxa : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj x a) (har : a ≠ r)
    (hyb : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj y b) (hbr : b ≠ r)
    (hwH : (G.induce {x : V | x ≠ v}).degree w = 2)
    (hwa : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj w a)
    (hwb : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj w b)
    (O : AntipodalOneVertexData G v c x r y a b w) :
    ∀ z, z ∉ ({r, x, a, w, b, y} : Finset _) → ∀ u ∈ ({r, x, a, w, b, y} : Finset _),
      (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj z u →
      (z = O.p ∧ u = a) ∨ (z = O.q ∧ u = b) := by
  set H := G.induce {x : V | x ≠ v}
  set F := crossingGraph H c
  have htf : H.CliqueFree 3 := induce_ne_cliqueFree_three htfG v
  have hdeg : ∀ z, H.degree z = 2 ∨ H.degree z = 3 := induce_ne_degree_two_or_three hcubicG v
  have hports : ∀ p1 p2, H.degree p1 = 2 → H.degree p2 = 2 → ¬ H.Adj p1 p2 :=
    induce_ne_ports_indep htfG hcubicG v
  have ⟨hxy, _, _, _, hxF, hrF, hyF, hxr, hry⟩ := hmid
  have hab : a ≠ b := (middleTriple_ext_props htf hdeg hports hnoleaf hmax hmid hxa har hyb hbr).2.2.2.2.2.2.1
  have hnb_r : F.neighborFinset r = {x, y} :=
    neighborFinset_eq_pair_of_deg_two hrF hxy (F.symm.symm _ _ hxr) hry
  have hnb_x : F.neighborFinset x = {r, a} := neighborFinset_eq_pair_of_deg_two hxF har.symm hxr hxa
  have hnb_y : F.neighborFinset y = {r, b} :=
    neighborFinset_eq_pair_of_deg_two hyF hbr.symm (F.symm.symm _ _ hry) hyb
  have hnb_w : F.neighborFinset w = {a, b} :=
    neighborFinset_eq_pair_of_deg_two (noleaf_port_nc_deg_zero (hnoleaf c hmax) hwH).1 hab hwa hwb
  intro z hz u hu hzu
  have hmem : z ∈ F.neighborFinset u := (SimpleGraph.mem_neighborFinset _ _ _).mpr (F.symm.symm _ _ hzu)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hnb_r] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl <;> exact (hz (by simp)).elim
  · rw [hnb_x] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl <;> exact (hz (by simp)).elim
  · rw [O.hnb_a] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact (hz (by simp)).elim
    · exact (hz (by simp)).elim
    · exact Or.inl ⟨rfl, rfl⟩
  · rw [hnb_w] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl <;> exact (hz (by simp)).elim
  · rw [O.hnb_b] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact (hz (by simp)).elim
    · exact (hz (by simp)).elim
    · exact Or.inr ⟨rfl, rfl⟩
  · rw [hnb_y] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl <;> exact (hz (by simp)).elim

/-- In a leaf-free maximum cut, any ordinary (degree-3 in `H`) common crossing neighbor `u`
of the two exterior crossing neighbors `A, B` of a middle triple `X - lam - Y` must have
crossing degree `3` (otherwise switching `{X, lam, Y, A, B, u}` strictly improves the cut). -/
private lemma middle_ext_common_ordinary_high {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {c : W → Bool}
    (htf : H.CliqueFree 3)
    (hdeg : ∀ z, H.degree z = 2 ∨ H.degree z = 3)
    (hports : ∀ p1 p2, H.degree p1 = 2 → H.degree p2 = 2 → ¬ H.Adj p1 p2)
    (hnoleaf : ∀ c' : W → Bool, IsMaxCut H c' → ∀ z, 2 ≤ (crossingGraph H c').degree z)
    (hmax : IsMaxCut H c)
    {X lam Y A B u : W}
    (hmid : IsMiddleTriple H c X lam Y)
    (hXA : (crossingGraph H c).Adj X A) (hAl : A ≠ lam)
    (hYB : (crossingGraph H c).Adj Y B) (hBl : B ≠ lam)
    (hAu : (crossingGraph H c).Adj A u) (hBu : (crossingGraph H c).Adj B u)
    (huH3 : H.degree u = 3) :
    (crossingGraph H c).degree u = 3 := by
  classical
  set F := crossingGraph H c
  set N := noncrossingGraph H c
  have hsub : ∀ z, H.degree z ≤ 3 := fun z => by rcases hdeg z with h | h <;> omega
  have ⟨hXY, hlamH, hXH, hYH, hXF, hlamF, hYF, hXlam, hlamY⟩ := hmid
  obtain ⟨hAF3, hBF3, _, _, hAN0_raw, hBN0_raw, hAB, _, hcAl, _, _⟩ :=
    middleTriple_ext_props htf hdeg hports hnoleaf hmax hmid hXA hAl hYB hBl
  have hAN0 : N.degree A = 0 := hAN0_raw
  have hBN0 : N.degree B = 0 := hBN0_raw
  have hlamN0 : N.degree lam = 0 := (noleaf_port_nc_deg_zero (hnoleaf c hmax) hlamH).2
  have hnb_X : F.neighborFinset X = {lam, A} := neighborFinset_eq_pair_of_deg_two hXF hAl.symm hXlam hXA
  have hnb_Y : F.neighborFinset Y = {lam, B} :=
    neighborFinset_eq_pair_of_deg_two hYF hBl.symm (F.symm.symm _ _ hlamY) hYB
  have hnb_lam : F.neighborFinset lam = {X, Y} :=
    neighborFinset_eq_pair_of_deg_two hlamF hXY (F.symm.symm _ _ hXlam) hlamY
  have hu_ne_X : u ≠ X := fun h => by
    have h1 : B ∈ F.neighborFinset X := (SimpleGraph.mem_neighborFinset _ _ _).mpr (F.symm.symm _ _ (h ▸ hBu))
    rw [hnb_X] at h1; simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with hB | hB; exact hBl hB; exact hAB hB.symm
  have hu_ne_Y : u ≠ Y := fun h => by
    have h1 : A ∈ F.neighborFinset Y := (SimpleGraph.mem_neighborFinset _ _ _).mpr (F.symm.symm _ _ (h ▸ hAu))
    rw [hnb_Y] at h1; simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with hA | hA; exact hAl hA; exact hAB hA
  have hu_ne_lam : u ≠ lam := fun h => hAu.2 (hcAl.trans (h ▸ rfl))
  have hu_5 : u ∉ ({X, lam, Y, A, B} : Finset W) := by
    simp [hu_ne_X, hu_ne_lam, hu_ne_Y, (F.ne_of_adj hAu).symm, (F.ne_of_adj hBu).symm]
  obtain ⟨mX, hmX, _, _, _⟩ := noleaf_low_ordinary_exists_mate hdeg (hnoleaf c hmax) hXH hXF
  obtain ⟨mY, hmY, _, _, _⟩ := noleaf_low_ordinary_exists_mate hdeg (hnoleaf c hmax) hYH hYF
  have hmX_not5 : mX ∉ ({X, lam, Y, A, B} : Finset W) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨(N.ne_of_adj hmX).symm, ?_, ?_, ?_, ?_⟩
    · intro h; exact absurd (by rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨X, (SimpleGraph.mem_neighborFinset _ _ _).mpr (N.symm.symm _ _ (h ▸ hmX))⟩ : 0 < N.degree lam) (by omega)
    · intro h; exact not_adj_of_cliqueFree_three htf hXlam.1 hlamY.1 (h ▸ hmX.1)
    · intro h; exact absurd (by rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨X, (SimpleGraph.mem_neighborFinset _ _ _).mpr (N.symm.symm _ _ (h ▸ hmX))⟩ : 0 < N.degree A) (by omega)
    · intro h; exact absurd (by rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨X, (SimpleGraph.mem_neighborFinset _ _ _).mpr (N.symm.symm _ _ (h ▸ hmX))⟩ : 0 < N.degree B) (by omega)
  have hmY_not5 : mY ∉ ({X, lam, Y, A, B} : Finset W) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_, (N.ne_of_adj hmY).symm, ?_, ?_⟩
    · intro h; exact not_adj_of_cliqueFree_three htf hXlam.1 hlamY.1 (H.symm.symm _ _ (h ▸ hmY.1))
    · intro h; exact absurd (by rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨Y, (SimpleGraph.mem_neighborFinset _ _ _).mpr (N.symm.symm _ _ (h ▸ hmY))⟩ : 0 < N.degree lam) (by omega)
    · intro h; exact absurd (by rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨Y, (SimpleGraph.mem_neighborFinset _ _ _).mpr (N.symm.symm _ _ (h ▸ hmY))⟩ : 0 < N.degree A) (by omega)
    · intro h; exact absurd (by rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨Y, (SimpleGraph.mem_neighborFinset _ _ _).mpr (N.symm.symm _ _ (h ▸ hmY))⟩ : 0 < N.degree B) (by omega)
  by_contra hu_ne3
  have hu_ne3' : F.degree u ≠ 3 := hu_ne3
  have huF2 : F.degree u = 2 := by
    have h1 : 2 ≤ F.degree u := hnoleaf c hmax u
    have h2 : F.degree u + N.degree u = H.degree u := degree_crossing_add_noncrossing H c u
    have h3 := hsub u; omega
  obtain ⟨mu, hmu, _, _, _⟩ := noleaf_low_ordinary_exists_mate hdeg (hnoleaf c hmax) huH3 huF2
  let U : Finset W := {X, lam, Y, A, B, u}
  have hX_out : (F.neighborFinset X \ U).card = 0 := by
    rw [hnb_X, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp [U]
  have hlam_out : (F.neighborFinset lam \ U).card = 0 := by
    rw [hnb_lam, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp [U]
  have hY_out : (F.neighborFinset Y \ U).card = 0 := by
    rw [hnb_Y, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp [U]
  have hu_out : (F.neighborFinset u \ U).card = 0 := by
    have hnb_u : F.neighborFinset u = {A, B} :=
      neighborFinset_eq_pair_of_deg_two huF2 hAB (F.symm.symm _ _ hAu) (F.symm.symm _ _ hBu)
    rw [hnb_u, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp [U]
  have hA_out : (F.neighborFinset A \ U).card ≤ 1 := by
    have hsubA : ({X, u} : Finset _) ⊆ F.neighborFinset A ∩ U := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
      rcases hz with rfl | rfl
      · exact ⟨F.symm.symm _ _ hXA, by simp [U]⟩
      · exact ⟨hAu, by simp [U]⟩
    have hge2 : 2 ≤ (F.neighborFinset A ∩ U).card := by
      calc 2 = ({X, u} : Finset _).card := (Finset.card_pair hu_ne_X.symm).symm
        _ ≤ (F.neighborFinset A ∩ U).card := Finset.card_le_card hsubA
    have hsplit := Finset.card_sdiff_add_card_inter (F.neighborFinset A) U
    rw [SimpleGraph.card_neighborFinset_eq_degree, hAF3] at hsplit; omega
  have hB_out : (F.neighborFinset B \ U).card ≤ 1 := by
    have hsubB : ({Y, u} : Finset _) ⊆ F.neighborFinset B ∩ U := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
      rcases hz with rfl | rfl
      · exact ⟨F.symm.symm _ _ hYB, by simp [U]⟩
      · exact ⟨hBu, by simp [U]⟩
    have hge2 : 2 ≤ (F.neighborFinset B ∩ U).card := by
      calc 2 = ({Y, u} : Finset _).card := (Finset.card_pair hu_ne_Y.symm).symm
        _ ≤ (F.neighborFinset B ∩ U).card := Finset.card_le_card hsubB
    have hsplit := Finset.card_sdiff_add_card_inter (F.neighborFinset B) U
    rw [SimpleGraph.card_neighborFinset_eq_degree, hBF3] at hsplit; omega
  have hF_bd : ∑ z ∈ U, (F.neighborFinset z \ U).card ≤ 2 := by
    have h1 := finset_sum_insert_le (a := X) (s := {lam, Y, A, B, u}) (f := fun z => (F.neighborFinset z \ U).card)
    have h2 := finset_sum_insert_le (a := lam) (s := {Y, A, B, u}) (f := fun z => (F.neighborFinset z \ U).card)
    have h3 := finset_sum_insert_le (a := Y) (s := {A, B, u}) (f := fun z => (F.neighborFinset z \ U).card)
    have h4 := finset_sum_insert_le (a := A) (s := {B, u}) (f := fun z => (F.neighborFinset z \ U).card)
    have h5 := finset_sum_insert_le (a := B) (s := {u}) (f := fun z => (F.neighborFinset z \ U).card)
    rw [Finset.sum_singleton] at h5
    change ∑ z ∈ insert X {lam, Y, A, B, u}, _ ≤ 2; omega
  have hmX_notU : mX ∉ U := fun h => by
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h | h | h | h
    · exact hmX_not5 (by rw [h]; simp)
    · exact hmX_not5 (by rw [h]; simp)
    · exact hmX_not5 (by rw [h]; simp)
    · exact hmX_not5 (by rw [h]; simp)
    · exact hmX_not5 (by rw [h]; simp)
    · exact not_adj_of_cliqueFree_three htf hXA.1 hAu.1 (h ▸ hmX.1)
  have hmY_notU : mY ∉ U := fun h => by
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h | h | h | h
    · exact hmY_not5 (by rw [h]; simp)
    · exact hmY_not5 (by rw [h]; simp)
    · exact hmY_not5 (by rw [h]; simp)
    · exact hmY_not5 (by rw [h]; simp)
    · exact hmY_not5 (by rw [h]; simp)
    · exact not_adj_of_cliqueFree_three htf hYB.1 hBu.1 (h ▸ hmY.1)
  have hmu_notU : mu ∉ U := fun h => by
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h | h | h | h
    · exact not_adj_of_cliqueFree_three htf hXA.1 hAu.1 (H.symm.symm _ _ (h ▸ hmu.1))
    · exact absurd (by rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨u, (SimpleGraph.mem_neighborFinset _ _ _).mpr (N.symm.symm _ _ (h ▸ hmu))⟩ : 0 < N.degree lam) (by omega)
    · exact not_adj_of_cliqueFree_three htf hYB.1 hBu.1 (H.symm.symm _ _ (h ▸ hmu.1))
    · exact absurd (by rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨u, (SimpleGraph.mem_neighborFinset _ _ _).mpr (N.symm.symm _ _ (h ▸ hmu))⟩ : 0 < N.degree A) (by omega)
    · exact absurd (by rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨u, (SimpleGraph.mem_neighborFinset _ _ _).mpr (N.symm.symm _ _ (h ▸ hmu))⟩ : 0 < N.degree B) (by omega)
    · exact N.ne_of_adj hmu h.symm
  have hN_bd : 3 ≤ ∑ z ∈ U, (N.neighborFinset z \ U).card := by
    have hsub3 : ({X, Y, u} : Finset _) ⊆ U := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> simp [U]
    have hge3 := Finset.sum_le_sum_of_subset (f := fun z => (N.neighborFinset z \ U).card) hsub3
    rw [Finset.sum_insert (by simp [hXY, hu_ne_X.symm]), Finset.sum_insert (by simp [hu_ne_Y.symm]), Finset.sum_singleton] at hge3
    have h1 : 1 ≤ (N.neighborFinset X \ U).card :=
      Finset.card_pos.mpr ⟨mX, Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hmX, hmX_notU⟩⟩
    have h2 : 1 ≤ (N.neighborFinset Y \ U).card :=
      Finset.card_pos.mpr ⟨mY, Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hmY, hmY_notU⟩⟩
    have h3 : 1 ≤ (N.neighborFinset u \ U).card :=
      Finset.card_pos.mpr ⟨mu, Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hmu, hmu_notU⟩⟩
    omega
  exact not_boundary_lt_of_isMaxCut (H := H) hmax U
    (lt_of_le_of_lt hF_bd (lt_of_lt_of_le (by decide : 2 < 3) hN_bd))

/-- Step (3) of `antipodal_core_ext_props`: the third neighbor `h` of a common crossing neighbor `u`
of `A, B` outside `E0` must be high (`F.degree h = 3`). -/
private lemma antipodal_common_third_high_aux
    (hHY : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      H.Connected → (∀ v : Fin n, 2 ≤ H.degree v) → (∃ v : Fin n, 3 ≤ H.degree v) →
      (∀ C₁ C₂ : (lowSubgraph H).ConnectedComponent,
        4 ≤ (lowCompVerts H C₁).card → 4 ≤ (lowCompVerts H C₂).card → C₁ = C₂) →
      2 * totalDominationNumber H ≤ n + hyChargedCount H)
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (htfG : G.CliqueFree 3) (hcubicG : G.IsRegularOfDegree 3)
    (htight : 4 * k12IsolationNumber G = Fintype.card V)
    (v : V)
    (hconnH : (G.induce {x : V | x ≠ v}).Connected)
    (hnoleaf : ∀ c' : {x : V | x ≠ v} → Bool,
      IsMaxCut (G.induce {x : V | x ≠ v}) c' →
      ∀ x, 2 ≤ (crossingGraph (G.induce {x : V | x ≠ v}) c').degree x)
    (hge : k12IsolationNumber G ≤ k12IsolationNumber (G.induce {x : V | x ≠ v}))
    {c : {x : V | x ≠ v} → Bool} (hmax : IsMaxCut (G.induce {x : V | x ≠ v}) c)
    {x r y a b w : {x : V | x ≠ v}}
    (hmid : IsMiddleTriple (G.induce {x : V | x ≠ v}) c x r y)
    (hxa : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj x a) (har : a ≠ r)
    (hyb : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj y b) (hbr : b ≠ r)
    (hwH : (G.induce {x : V | x ≠ v}).degree w = 2) (hwr : w ≠ r)
    (hwa : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj w a)
    (hwb : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj w b)
    (O : AntipodalOneVertexData G v c x r y a b w)
    {A B u h : {x : V | x ≠ v}}
    (hXA : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj O.X A) (hAl : A ≠ O.lam)
    (hYB : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj O.Y B) (hBl : B ≠ O.lam)
    (hA_not : A ∉ ({r, x, a, w, b, y, O.p, O.q} : Finset {x : V | x ≠ v}))
    (hB_not : B ∉ ({r, x, a, w, b, y, O.p, O.q} : Finset {x : V | x ≠ v}))
    (hAu : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj A u)
    (hBu : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj B u)
    (hu_E0 : u ∉ ({r, x, a, w, b, y, O.p, O.q} : Finset {x : V | x ≠ v}))
    (hu_5 : u ∉ ({O.X, O.lam, O.Y, A, B} : Finset {x : V | x ≠ v}))
    (huF3 : (crossingGraph (G.induce {x : V | x ≠ v}) c).degree u = 3)
    (huh : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj u h)
    (hhA : h ≠ A) (hhB : h ≠ B)
    (hhE0 : h ∉ ({r, x, a, w, b, y, O.p, O.q} : Finset {x : V | x ≠ v})) :
    (crossingGraph (G.induce {x : V | x ≠ v}) c).degree h = 3 := by
  classical
  set H := G.induce {x : V | x ≠ v}
  set F := crossingGraph H c
  set N := noncrossingGraph H c
  set E0 : Finset {x : V | x ≠ v} := {r, x, a, w, b, y, O.p, O.q}
  have htf : H.CliqueFree 3 := induce_ne_cliqueFree_three htfG v
  have hdeg : ∀ z, H.degree z = 2 ∨ H.degree z = 3 := induce_ne_degree_two_or_three hcubicG v
  have hsub : ∀ z, H.degree z ≤ 3 := induce_ne_subcubic hcubicG v
  have hports : ∀ p1 p2, H.degree p1 = 2 → H.degree p2 = 2 → ¬ H.Adj p1 p2 :=
    induce_ne_ports_indep htfG hcubicG v
  have ⟨hXY, hlamH, hXH, hYH, hXF, hlamF, hYF, hXlam, hlamY⟩ := O.hmid_lam
  obtain ⟨hAF3, hBF3, _, _, hAN0_raw, hBN0_raw, hAB, hcXY, hcAl, _, hcXl⟩ :=
    middleTriple_ext_props htf hdeg hports hnoleaf hmax O.hmid_lam hXA hAl hYB hBl
  have hAN0 : N.degree A = 0 := hAN0_raw
  have hBN0 : N.degree B = 0 := hBN0_raw
  have hlamN0 : N.degree O.lam = 0 := (noleaf_port_nc_deg_zero (hnoleaf c hmax) hlamH).2
  have huN0 : N.degree u = 0 := by
    have huF3' : F.degree u = 3 := huF3
    have hsum : F.degree u + N.degree u = H.degree u := degree_crossing_add_noncrossing H c u
    have hle := hsub u; omega
  have hX_not_E0 : O.X ∉ E0 := fun e => by
    rcases mem_E0_iff.mp e with h1 | h1 | h1
    · exact O.hX_not h1
    · exact O.hX_ne_p h1
    · exact O.hX_ne_q h1
  have hY_not_E0 : O.Y ∉ E0 := fun e => by
    rcases mem_E0_iff.mp e with h1 | h1 | h1
    · exact O.hY_not h1
    · exact O.hY_ne_p h1
    · exact O.hY_ne_q h1
  have hlam_not_E0 : O.lam ∉ E0 := fun e => by
    rcases mem_E0_iff.mp e with h1 | h1 | h1
    · exact O.hlam_not h1
    · exact O.hlam_ne_p h1
    · exact O.hlam_ne_q h1
  have hnb_X : F.neighborFinset O.X = {O.lam, A} := neighborFinset_eq_pair_of_deg_two hXF hAl.symm hXlam hXA
  have hnb_Y : F.neighborFinset O.Y = {O.lam, B} :=
    neighborFinset_eq_pair_of_deg_two hYF hBl.symm (F.symm.symm _ _ hlamY) hYB
  have hnb_lam : F.neighborFinset O.lam = {O.X, O.Y} :=
    neighborFinset_eq_pair_of_deg_two hlamF hXY (F.symm.symm _ _ hXlam) hlamY
  obtain ⟨mX, hmX, _, _, _⟩ := noleaf_low_ordinary_exists_mate hdeg (hnoleaf c hmax) hXH hXF
  obtain ⟨mY, hmY, _, _, _⟩ := noleaf_low_ordinary_exists_mate hdeg (hnoleaf c hmax) hYH hYF
  have hmX_not5 : mX ∉ ({O.X, O.lam, O.Y, A, B} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨(N.ne_of_adj hmX).symm, ?_, ?_, ?_, ?_⟩
    · intro e; exact absurd (by rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨O.X, (SimpleGraph.mem_neighborFinset _ _ _).mpr (N.symm.symm _ _ (e ▸ hmX))⟩ : 0 < N.degree O.lam) (by omega)
    · intro e; exact not_adj_of_cliqueFree_three htf hXlam.1 hlamY.1 (e ▸ hmX.1)
    · intro e; exact absurd (by rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨O.X, (SimpleGraph.mem_neighborFinset _ _ _).mpr (N.symm.symm _ _ (e ▸ hmX))⟩ : 0 < N.degree A) (by omega)
    · intro e; exact absurd (by rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨O.X, (SimpleGraph.mem_neighborFinset _ _ _).mpr (N.symm.symm _ _ (e ▸ hmX))⟩ : 0 < N.degree B) (by omega)
  have hmY_not5 : mY ∉ ({O.X, O.lam, O.Y, A, B} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_, (N.ne_of_adj hmY).symm, ?_, ?_⟩
    · intro e; exact not_adj_of_cliqueFree_three htf hXlam.1 hlamY.1 (H.symm.symm _ _ (e ▸ hmY.1))
    · intro e; exact absurd (by rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨O.Y, (SimpleGraph.mem_neighborFinset _ _ _).mpr (N.symm.symm _ _ (e ▸ hmY))⟩ : 0 < N.degree O.lam) (by omega)
    · intro e; exact absurd (by rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨O.Y, (SimpleGraph.mem_neighborFinset _ _ _).mpr (N.symm.symm _ _ (e ▸ hmY))⟩ : 0 < N.degree A) (by omega)
    · intro e; exact absurd (by rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨O.Y, (SimpleGraph.mem_neighborFinset _ _ _).mpr (N.symm.symm _ _ (e ▸ hmY))⟩ : 0 < N.degree B) (by omega)
  have hports_all : ∀ z, H.degree z = 2 → z = r ∨ z = w ∨ z = O.lam := by
    obtain ⟨p3, _, _, _, hp3_all⟩ := exists_unique_third_port hcubicG v hmid.2.1 hwH hwr.symm
    have hlam3 : O.lam = p3 := by
      rcases hp3_all O.lam hlamH with e | e | e
      · exact (O.hlam_r e).elim
      · exact (O.hlam_w e).elim
      · exact e
    intro z hz; rw [hlam3]; exact hp3_all z hz
  by_contra hh_ne3
  have hh_ne3' : F.degree h ≠ 3 := hh_ne3
  have hhF2 : F.degree h = 2 := by
    have h1 : 2 ≤ F.degree h := hnoleaf c hmax h
    have h2 : F.degree h + N.degree h = H.degree h := degree_crossing_add_noncrossing H c h
    have h3 := hsub h; omega
  have hc_uX : c u = c O.X := bool_eq_of_ne_ne hAu.2.symm (by rw [hcAl]; exact hcXl.symm)
  have hc_hl : c h = c O.lam := bool_eq_of_ne_ne huh.2.symm (by rw [hc_uX]; exact hcXl)
  have hh_ne_X : h ≠ O.X := fun e => hcXl (by rw [← e]; exact hc_hl)
  have hh_ne_Y : h ≠ O.Y := fun e => hcXl (hcXY.trans (by rw [← e]; exact hc_hl))
  have hh_ne_lam : h ≠ O.lam := fun e => by
    have hmem : u ∈ F.neighborFinset O.lam := (SimpleGraph.mem_neighborFinset _ _ _).mpr (F.symm.symm _ _ (e ▸ huh))
    rw [hnb_lam] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h1 <;> exact hu_5 (by rw [h1]; simp)
  have hhH3 : H.degree h = 3 := by
    rcases hdeg h with hh2 | hh3
    · exfalso; rcases hports_all h hh2 with e | e | e
      · exact hhE0 (by rw [e]; simp [E0])
      · exact hhE0 (by rw [e]; simp [E0])
      · exact hh_ne_lam e
    · exact hh3
  obtain ⟨mh, hmh, _, _, _⟩ := noleaf_low_ordinary_exists_mate hdeg (hnoleaf c hmax) hhH3 hhF2
  let U : Finset _ := {O.X, O.lam, O.Y, A, B, u, h}
  have hdisjU : Disjoint U E0 := by
    rw [Finset.disjoint_left]; intro z hz
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hX_not_E0
    · exact hlam_not_E0
    · exact hY_not_E0
    · exact hA_not
    · exact hB_not
    · exact hu_E0
    · exact hhE0
  have hX_out : (F.neighborFinset O.X \ U).card = 0 := by
    rw [hnb_X, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp [U]
  have hlam_out : (F.neighborFinset O.lam \ U).card = 0 := by
    rw [hnb_lam, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp [U]
  have hY_out : (F.neighborFinset O.Y \ U).card = 0 := by
    rw [hnb_Y, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp [U]
  have hA_out : (F.neighborFinset A \ U).card ≤ 1 := by
    have hsubA : ({O.X, u} : Finset _) ⊆ F.neighborFinset A ∩ U := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
      rcases hz with rfl | rfl
      · exact ⟨F.symm.symm _ _ hXA, by simp [U]⟩
      · exact ⟨hAu, by simp [U]⟩
    have hXu : O.X ≠ u := fun e => hu_5 (by rw [← e]; simp)
    have hge2 : 2 ≤ (F.neighborFinset A ∩ U).card := by
      calc 2 = ({O.X, u} : Finset _).card := (Finset.card_pair hXu).symm
        _ ≤ (F.neighborFinset A ∩ U).card := Finset.card_le_card hsubA
    have hsplit := Finset.card_sdiff_add_card_inter (F.neighborFinset A) U
    rw [SimpleGraph.card_neighborFinset_eq_degree, hAF3] at hsplit; omega
  have hB_out : (F.neighborFinset B \ U).card ≤ 1 := by
    have hsubB : ({O.Y, u} : Finset _) ⊆ F.neighborFinset B ∩ U := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
      rcases hz with rfl | rfl
      · exact ⟨F.symm.symm _ _ hYB, by simp [U]⟩
      · exact ⟨hBu, by simp [U]⟩
    have hYu : O.Y ≠ u := fun e => hu_5 (by rw [← e]; simp)
    have hge2 : 2 ≤ (F.neighborFinset B ∩ U).card := by
      calc 2 = ({O.Y, u} : Finset _).card := (Finset.card_pair hYu).symm
        _ ≤ (F.neighborFinset B ∩ U).card := Finset.card_le_card hsubB
    have hsplit := Finset.card_sdiff_add_card_inter (F.neighborFinset B) U
    rw [SimpleGraph.card_neighborFinset_eq_degree, hBF3] at hsplit; omega
  have hu_out : (F.neighborFinset u \ U).card = 0 := by
    have hnbu : F.neighborFinset u = {A, B, h} :=
      neighborFinset_eq_triple_of_deg_three huF3 hAB hhA.symm hhB.symm (F.symm.symm _ _ hAu) (F.symm.symm _ _ hBu) huh
    rw [hnbu, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> simp [U]
  have hh_out : (F.neighborFinset h \ U).card ≤ 1 := by
    have h1 : 1 ≤ (F.neighborFinset h ∩ U).card :=
      Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr (F.symm.symm _ _ huh), by simp [U]⟩⟩
    have hsplit := Finset.card_sdiff_add_card_inter (F.neighborFinset h) U
    rw [SimpleGraph.card_neighborFinset_eq_degree, hhF2] at hsplit; omega
  have hF_bd : ∑ z ∈ U, (F.neighborFinset z \ U).card ≤ 3 := by
    have h1 := finset_sum_insert_le (a := O.X) (s := {O.lam, O.Y, A, B, u, h}) (f := fun z => (F.neighborFinset z \ U).card)
    have h2 := finset_sum_insert_le (a := O.lam) (s := {O.Y, A, B, u, h}) (f := fun z => (F.neighborFinset z \ U).card)
    have h3 := finset_sum_insert_le (a := O.Y) (s := {A, B, u, h}) (f := fun z => (F.neighborFinset z \ U).card)
    have h4 := finset_sum_insert_le (a := A) (s := {B, u, h}) (f := fun z => (F.neighborFinset z \ U).card)
    have h5 := finset_sum_insert_le (a := B) (s := {u, h}) (f := fun z => (F.neighborFinset z \ U).card)
    have h6 := finset_sum_insert_le (a := u) (s := {h}) (f := fun z => (F.neighborFinset z \ U).card)
    rw [Finset.sum_singleton] at h6
    change ∑ z ∈ insert O.X {O.lam, O.Y, A, B, u, h}, _ ≤ 3; omega
  have hmX_notU : mX ∉ U := fun e => by
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at e
    rcases e with e | e | e | e | e | e | e
    · exact hmX_not5 (by rw [e]; simp)
    · exact hmX_not5 (by rw [e]; simp)
    · exact hmX_not5 (by rw [e]; simp)
    · exact hmX_not5 (by rw [e]; simp)
    · exact hmX_not5 (by rw [e]; simp)
    · exact absurd (by rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨O.X, (SimpleGraph.mem_neighborFinset _ _ _).mpr (N.symm.symm _ _ (e ▸ hmX))⟩ : 0 < N.degree u) (by omega)
    · exact hcXl (hmX.2.trans (by rw [e]; exact hc_hl))
  have hmY_notU : mY ∉ U := fun e => by
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at e
    rcases e with e | e | e | e | e | e | e
    · exact hmY_not5 (by rw [e]; simp)
    · exact hmY_not5 (by rw [e]; simp)
    · exact hmY_not5 (by rw [e]; simp)
    · exact hmY_not5 (by rw [e]; simp)
    · exact hmY_not5 (by rw [e]; simp)
    · exact absurd (by rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨O.Y, (SimpleGraph.mem_neighborFinset _ _ _).mpr (N.symm.symm _ _ (e ▸ hmY))⟩ : 0 < N.degree u) (by omega)
    · exact hcXl (hcXY.trans (hmY.2.trans (by rw [e]; exact hc_hl)))
  have hmh_notU : mh ∉ U := fun e => by
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at e
    rcases e with e | e | e | e | e | e | e
    · exact hcXl ((show c O.X = c h from by rw [← e]; exact hmh.2.symm).trans hc_hl)
    · exact absurd (by rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨h, (SimpleGraph.mem_neighborFinset _ _ _).mpr (N.symm.symm _ _ (e ▸ hmh))⟩ : 0 < N.degree O.lam) (by omega)
    · exact hcXl (hcXY.trans ((show c O.Y = c h from by rw [← e]; exact hmh.2.symm).trans hc_hl))
    · exact absurd (by rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨h, (SimpleGraph.mem_neighborFinset _ _ _).mpr (N.symm.symm _ _ (e ▸ hmh))⟩ : 0 < N.degree A) (by omega)
    · exact absurd (by rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨h, (SimpleGraph.mem_neighborFinset _ _ _).mpr (N.symm.symm _ _ (e ▸ hmh))⟩ : 0 < N.degree B) (by omega)
    · exact hcXl (hc_uX.symm.trans ((show c u = c h from by rw [← e]; exact hmh.2.symm).trans hc_hl))
    · exact N.ne_of_adj hmh e.symm
  have hN_bd : 3 ≤ ∑ z ∈ U, (N.neighborFinset z \ U).card := by
    have hsub3 : ({O.X, O.Y, h} : Finset _) ⊆ U := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> simp [U]
    have hge3 := Finset.sum_le_sum_of_subset (f := fun z => (N.neighborFinset z \ U).card) hsub3
    rw [Finset.sum_insert (by simp [hXY, hh_ne_X.symm]), Finset.sum_insert (by simp [hh_ne_Y.symm]), Finset.sum_singleton] at hge3
    have h1 : 1 ≤ (N.neighborFinset O.X \ U).card :=
      Finset.card_pos.mpr ⟨mX, Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hmX, hmX_notU⟩⟩
    have h2 : 1 ≤ (N.neighborFinset O.Y \ U).card :=
      Finset.card_pos.mpr ⟨mY, Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hmY, hmY_notU⟩⟩
    have h3 : 1 ≤ (N.neighborFinset h \ U).card :=
      Finset.card_pos.mpr ⟨mh, Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hmh, hmh_notU⟩⟩
    omega
  have hmaxU : IsMaxCut H (switchCut c U) := isMaxCut_switchCut_of_boundary_le (H := H) hmax U (hF_bd.trans hN_bd)
  have hpresU := antipodal_switch_preserves_hex hHY htfG hcubicG htight v hconnH hnoleaf hge
    hmax hmid hxa har hyb hbr hwH hwr hwa hwb O hmaxU hdisjU
  have hXF_ge3 : 3 ≤ (crossingGraph H (switchCut c U)).degree O.X := by
    rw [switchCut_degree_in H c U (by simp [U] : O.X ∈ U)]
    have h1 : ((crossingGraph H c).neighborFinset O.X ∩ U).card = 2 := by
      rw [show (crossingGraph H c).neighborFinset O.X = {O.lam, A} from hnb_X,
        Finset.inter_eq_left.mpr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> simp [U])]
      exact Finset.card_pair hAl.symm
    have h2 : 1 ≤ ((noncrossingGraph H c).neighborFinset O.X \ U).card :=
      Finset.card_pos.mpr ⟨mX, Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hmX, hmX_notU⟩⟩
    omega
  have hXF2 : (crossingGraph H (switchCut c U)).degree O.X = 2 := hpresU.2.2.2.2.1; omega

/-- Steps (1)–(3) of the double-diamond quotient in `prop:antipodal`. -/
private lemma antipodal_core_ext_props
    (hHY : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      H.Connected → (∀ v : Fin n, 2 ≤ H.degree v) → (∃ v : Fin n, 3 ≤ H.degree v) →
      (∀ C₁ C₂ : (lowSubgraph H).ConnectedComponent,
        4 ≤ (lowCompVerts H C₁).card → 4 ≤ (lowCompVerts H C₂).card → C₁ = C₂) →
      2 * totalDominationNumber H ≤ n + hyChargedCount H)
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (htfG : G.CliqueFree 3) (hcubicG : G.IsRegularOfDegree 3)
    (htight : 4 * k12IsolationNumber G = Fintype.card V)
    (v : V)
    (hconnH : (G.induce {x : V | x ≠ v}).Connected)
    (hnoleaf : ∀ c' : {x : V | x ≠ v} → Bool,
      IsMaxCut (G.induce {x : V | x ≠ v}) c' →
      ∀ x, 2 ≤ (crossingGraph (G.induce {x : V | x ≠ v}) c').degree x)
    (hge : k12IsolationNumber G ≤ k12IsolationNumber (G.induce {x : V | x ≠ v}))
    {c : {x : V | x ≠ v} → Bool} (hmax : IsMaxCut (G.induce {x : V | x ≠ v}) c)
    {x r y a b w : {x : V | x ≠ v}}
    (hmid : IsMiddleTriple (G.induce {x : V | x ≠ v}) c x r y)
    (hxa : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj x a) (har : a ≠ r)
    (hyb : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj y b) (hbr : b ≠ r)
    (hwH : (G.induce {x : V | x ≠ v}).degree w = 2) (hwr : w ≠ r)
    (hwa : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj w a)
    (hwb : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj w b)
    (O : AntipodalOneVertexData G v c x r y a b w) :
    Nonempty (AntipodalCoreExtData G v c x r y a b w O) := by
  classical
  set H := G.induce {x : V | x ≠ v}
  set F := crossingGraph H c
  set N := noncrossingGraph H c
  set Hex : Finset {x : V | x ≠ v} := {r, x, a, w, b, y}
  set E0 : Finset {x : V | x ≠ v} := {r, x, a, w, b, y, O.p, O.q}
  have htf : H.CliqueFree 3 := induce_ne_cliqueFree_three htfG v
  have hdeg : ∀ z, H.degree z = 2 ∨ H.degree z = 3 := induce_ne_degree_two_or_three hcubicG v
  have hsub : ∀ z, H.degree z ≤ 3 := induce_ne_subcubic hcubicG v
  have hports : ∀ p1 p2, H.degree p1 = 2 → H.degree p2 = 2 → ¬ H.Adj p1 p2 :=
    induce_ne_ports_indep htfG hcubicG v
  have hF_bridge := antipodal_F_bridge htfG hcubicG v hnoleaf hmax hmid hxa har hyb hbr hwH hwa hwb O
  have ⟨hXY, hlamH, hXH, hYH, hXF, hlamF, hYF, hXlam, hlamY⟩ := O.hmid_lam
  obtain ⟨A, hXA, hAl⟩ := exists_other_neighbor_of_deg_two hXF (a := O.lam)
  obtain ⟨B, hYB, hBl⟩ := exists_other_neighbor_of_deg_two hYF (a := O.lam)
  obtain ⟨hAF3, hBF3, _, _, hAN0_raw, hBN0_raw, hAB, _, hcAl, _, _⟩ :=
    middleTriple_ext_props htf hdeg hports hnoleaf hmax O.hmid_lam hXA hAl hYB hBl
  have hAN0 : N.degree A = 0 := hAN0_raw
  have hBN0 : N.degree B = 0 := hBN0_raw
  have hlamN0 : N.degree O.lam = 0 := (noleaf_port_nc_deg_zero (hnoleaf c hmax) hlamH).2
  have hX_not_E0 : O.X ∉ E0 := fun h => by
    rcases mem_E0_iff.mp h with h1 | h1 | h1
    · exact O.hX_not h1
    · exact O.hX_ne_p h1
    · exact O.hX_ne_q h1
  have hY_not_E0 : O.Y ∉ E0 := fun h => by
    rcases mem_E0_iff.mp h with h1 | h1 | h1
    · exact O.hY_not h1
    · exact O.hY_ne_p h1
    · exact O.hY_ne_q h1
  have hlam_not_E0 : O.lam ∉ E0 := fun h => by
    rcases mem_E0_iff.mp h with h1 | h1 | h1
    · exact O.hlam_not h1
    · exact O.hlam_ne_p h1
    · exact O.hlam_ne_q h1
  have hnot_E0_of_F_deg3 : ∀ z, z ∉ Hex → F.degree z = 3 → z ∉ E0 := fun z hzHex hz3 hE0 => by
    rcases mem_E0_iff.mp hE0 with h1 | rfl | rfl
    · exact hzHex h1
    · have hp2 : F.degree O.p = 2 := O.hpF2; omega
    · have hq2 : F.degree O.q = 2 := O.hqF2; omega
  have hA_not_Hex : A ∉ Hex := fun hA => by
    rcases hF_bridge O.X O.hX_not A hA hXA with ⟨h, _⟩ | ⟨h, _⟩
    · exact O.hX_ne_p h
    · exact O.hX_ne_q h
  have hB_not_Hex : B ∉ Hex := fun hB => by
    rcases hF_bridge O.Y O.hY_not B hB hYB with ⟨h, _⟩ | ⟨h, _⟩
    · exact O.hY_ne_p h
    · exact O.hY_ne_q h
  have hA_not : A ∉ E0 := hnot_E0_of_F_deg3 A hA_not_Hex hAF3
  have hB_not : B ∉ E0 := hnot_E0_of_F_deg3 B hB_not_Hex hBF3
  have ht_not_Hex : O.t ∉ Hex := fun ht => by
    rcases hF_bridge O.p O.hp_not O.t ht O.hpt with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact O.hta h2
    · exact O.hpq h1
  have hs_not_Hex : O.s ∉ Hex := fun hs => by
    rcases hF_bridge O.q O.hq_not O.s hs O.hqs with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact O.hpq h1.symm
    · exact O.hsb h2
  have ht_not : O.t ∉ E0 := hnot_E0_of_F_deg3 O.t ht_not_Hex O.htF3
  have hs_not : O.s ∉ E0 := hnot_E0_of_F_deg3 O.s hs_not_Hex O.hsF3
  obtain ⟨mX, hmX, _, _, _⟩ := noleaf_low_ordinary_exists_mate hdeg (hnoleaf c hmax) hXH hXF
  obtain ⟨mY, hmY, _, _, _⟩ := noleaf_low_ordinary_exists_mate hdeg (hnoleaf c hmax) hYH hYF
  obtain ⟨hsw_max, _, _, _, _, _, _, hswA2, hswB2, _, _⟩ :=
    switch_middleTriple_isMaxCut htf hdeg hports hnoleaf hmax O.hmid_lam hXA hAl hYB hBl hmX hmY
  have hdisj3 : Disjoint ({O.X, O.lam, O.Y} : Finset _) E0 := by
    rw [Finset.disjoint_left]; intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact hX_not_E0
    · exact hlam_not_E0
    · exact hY_not_E0
  obtain ⟨_, _, hpres_t3, hpres_s3, _, _⟩ := antipodal_switch_preserves_hex hHY htfG hcubicG htight v
    hconnH hnoleaf hge hmax hmid hxa har hyb hbr hwH hwr hwa hwb O hsw_max hdisj3
  have hswA2' : (crossingGraph H (switchCut c {O.X, O.lam, O.Y})).degree A = 2 := hswA2
  have hswB2' : (crossingGraph H (switchCut c {O.X, O.lam, O.Y})).degree B = 2 := hswB2
  have hpres_t3' : (crossingGraph H (switchCut c {O.X, O.lam, O.Y})).degree O.t = 3 := hpres_t3
  have hpres_s3' : (crossingGraph H (switchCut c {O.X, O.lam, O.Y})).degree O.s = 3 := hpres_s3
  have hAt : A ≠ O.t := fun h => by rw [h] at hswA2'; omega
  have hAs : A ≠ O.s := fun h => by rw [h] at hswA2'; omega
  have hBt : B ≠ O.t := fun h => by rw [h] at hswB2'; omega
  have hBs : B ≠ O.s := fun h => by rw [h] at hswB2'; omega
  have hnb_X : F.neighborFinset O.X = {O.lam, A} := neighborFinset_eq_pair_of_deg_two hXF hAl.symm hXlam hXA
  have hnb_Y : F.neighborFinset O.Y = {O.lam, B} :=
    neighborFinset_eq_pair_of_deg_two hYF hBl.symm (F.symm.symm _ _ hlamY) hYB
  have hnb_lam : F.neighborFinset O.lam = {O.X, O.Y} :=
    neighborFinset_eq_pair_of_deg_two hlamF hXY (F.symm.symm _ _ hXlam) hlamY
  have hnb_p : F.neighborFinset O.p = {a, O.t} :=
    neighborFinset_eq_pair_of_deg_two O.hpF2 O.hta.symm (F.symm.symm _ _ O.hap) O.hpt
  have hnb_q : F.neighborFinset O.q = {b, O.s} :=
    neighborFinset_eq_pair_of_deg_two O.hqF2 O.hsb.symm (F.symm.symm _ _ O.hbq) O.hqs
  have hcommon_loc : ∀ u, F.Adj A u → F.Adj B u → u ∉ E0 ∧ u ∉ ({O.X, O.lam, O.Y, A, B} : Finset _) := by
    intro u hAu hBu
    have hu_not_Hex : u ∉ Hex := fun hu => by
      rcases hF_bridge A hA_not_Hex u hu hAu with ⟨h, _⟩ | ⟨h, _⟩
      · exact hA_not (by rw [h]; simp [E0])
      · exact hA_not (by rw [h]; simp [E0])
    have hu_ne_p : u ≠ O.p := fun h => by
      have h1 : A ∈ F.neighborFinset O.p := (SimpleGraph.mem_neighborFinset _ _ _).mpr (F.symm.symm _ _ (h ▸ hAu))
      rw [hnb_p] at h1; simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with hA | hA
      · exact hA_not_Hex (by rw [hA]; simp [Hex])
      · exact hAt hA
    have hu_ne_q : u ≠ O.q := fun h => by
      have h1 : A ∈ F.neighborFinset O.q := (SimpleGraph.mem_neighborFinset _ _ _).mpr (F.symm.symm _ _ (h ▸ hAu))
      rw [hnb_q] at h1; simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with hA | hA
      · exact hA_not_Hex (by rw [hA]; simp [Hex])
      · exact hAs hA
    have hu_not_E0 : u ∉ E0 := fun h => by
      rcases mem_E0_iff.mp h with h1 | h1 | h1
      · exact hu_not_Hex h1
      · exact hu_ne_p h1
      · exact hu_ne_q h1
    have hu_ne_X : u ≠ O.X := fun h => by
      have h1 : B ∈ F.neighborFinset O.X := (SimpleGraph.mem_neighborFinset _ _ _).mpr (F.symm.symm _ _ (h ▸ hBu))
      rw [hnb_X] at h1; simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with hB | hB; exact hBl hB; exact hAB hB.symm
    have hu_ne_Y : u ≠ O.Y := fun h => by
      have h1 : A ∈ F.neighborFinset O.Y := (SimpleGraph.mem_neighborFinset _ _ _).mpr (F.symm.symm _ _ (h ▸ hAu))
      rw [hnb_Y] at h1; simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with hA | hA; exact hAl hA; exact hAB hA
    have hu_ne_lam : u ≠ O.lam := fun h => hAu.2 (hcAl.trans (h ▸ rfl))
    exact ⟨hu_not_E0, by simp [hu_ne_X, hu_ne_lam, hu_ne_Y, (F.ne_of_adj hAu).symm, (F.ne_of_adj hBu).symm]⟩
  have hmX_not5 : mX ∉ ({O.X, O.lam, O.Y, A, B} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨(N.ne_of_adj hmX).symm, ?_, ?_, ?_, ?_⟩
    · intro h; exact absurd (by rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨O.X, (SimpleGraph.mem_neighborFinset _ _ _).mpr (N.symm.symm _ _ (h ▸ hmX))⟩ : 0 < N.degree O.lam) (by omega)
    · intro h; exact not_adj_of_cliqueFree_three htf hXlam.1 hlamY.1 (h ▸ hmX.1)
    · intro h; exact absurd (by rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨O.X, (SimpleGraph.mem_neighborFinset _ _ _).mpr (N.symm.symm _ _ (h ▸ hmX))⟩ : 0 < N.degree A) (by omega)
    · intro h; exact absurd (by rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨O.X, (SimpleGraph.mem_neighborFinset _ _ _).mpr (N.symm.symm _ _ (h ▸ hmX))⟩ : 0 < N.degree B) (by omega)
  have hmY_not5 : mY ∉ ({O.X, O.lam, O.Y, A, B} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_, (N.ne_of_adj hmY).symm, ?_, ?_⟩
    · intro h; exact not_adj_of_cliqueFree_three htf hXlam.1 hlamY.1 (H.symm.symm _ _ (h ▸ hmY.1))
    · intro h; exact absurd (by rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨O.Y, (SimpleGraph.mem_neighborFinset _ _ _).mpr (N.symm.symm _ _ (h ▸ hmY))⟩ : 0 < N.degree O.lam) (by omega)
    · intro h; exact absurd (by rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨O.Y, (SimpleGraph.mem_neighborFinset _ _ _).mpr (N.symm.symm _ _ (h ▸ hmY))⟩ : 0 < N.degree A) (by omega)
    · intro h; exact absurd (by rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨O.Y, (SimpleGraph.mem_neighborFinset _ _ _).mpr (N.symm.symm _ _ (h ▸ hmY))⟩ : 0 < N.degree B) (by omega)
  have hports_all : ∀ z, H.degree z = 2 → z = r ∨ z = w ∨ z = O.lam := by
    obtain ⟨p3, _, _, _, hp3_all⟩ := exists_unique_third_port hcubicG v hmid.2.1 hwH hwr.symm
    have hlam3 : O.lam = p3 := by
      rcases hp3_all O.lam hlamH with h | h | h
      · exact (O.hlam_r h).elim
      · exact (O.hlam_w h).elim
      · exact h
    intro z hz; rw [hlam3]; exact hp3_all z hz
  have hcommon_high : ∀ u, F.Adj A u → F.Adj B u → u ∉ E0 ∧ u ∉ ({O.X, O.lam, O.Y, A, B} : Finset _) ∧ F.degree u = 3 := by
    intro u hAu hBu
    obtain ⟨hu_E0, hu_5⟩ := hcommon_loc u hAu hBu
    have huH3 : H.degree u = 3 := by
      rcases hdeg u with hu2 | hu3
      · exfalso; rcases hports_all u hu2 with h | h | h
        · exact hu_E0 (by rw [h]; simp [E0])
        · exact hu_E0 (by rw [h]; simp [E0])
        · exact hu_5 (by rw [h]; simp)
      · exact hu3
    exact ⟨hu_E0, hu_5, middle_ext_common_ordinary_high htf hdeg hports hnoleaf hmax O.hmid_lam hXA hAl hYB hBl hAu hBu huH3⟩
  have hcommon_uniq : ∀ u u', F.Adj A u → F.Adj B u → F.Adj A u' → F.Adj B u' → u = u' := by
    intro u u' hAu hBu hAu' hBu'
    by_contra huu'
    obtain ⟨hu_E0, hu_5, huF3⟩ := hcommon_high u hAu hBu
    obtain ⟨hu'_E0, hu'_5, hu'F3⟩ := hcommon_high u' hAu' hBu'
    have huN0 : N.degree u = 0 := by
      have hsum : F.degree u + N.degree u = H.degree u := degree_crossing_add_noncrossing H c u
      have hle := hsub u; omega
    have hu'N0 : N.degree u' = 0 := by
      have hsum : F.degree u' + N.degree u' = H.degree u' := degree_crossing_add_noncrossing H c u'
      have hle := hsub u'; omega
    let U : Finset _ := {O.X, O.lam, O.Y, A, B, u, u'}
    have hdisjU : Disjoint U E0 := by
      rw [Finset.disjoint_left]; intro z hz
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hX_not_E0
      · exact hlam_not_E0
      · exact hY_not_E0
      · exact hA_not
      · exact hB_not
      · exact hu_E0
      · exact hu'_E0
    have hX_out : (F.neighborFinset O.X \ U).card = 0 := by
      rw [hnb_X, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> simp [U]
    have hlam_out : (F.neighborFinset O.lam \ U).card = 0 := by
      rw [hnb_lam, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> simp [U]
    have hY_out : (F.neighborFinset O.Y \ U).card = 0 := by
      rw [hnb_Y, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> simp [U]
    have hA_out : (F.neighborFinset A \ U).card = 0 := by
      have hXu : O.X ≠ u := fun h => hu_5 (by rw [← h]; simp)
      have hXu' : O.X ≠ u' := fun h => hu'_5 (by rw [← h]; simp)
      have hnbA : F.neighborFinset A = {O.X, u, u'} :=
        neighborFinset_eq_triple_of_deg_three hAF3 hXu hXu' huu' (F.symm.symm _ _ hXA) hAu hAu'
      rw [hnbA, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> simp [U]
    have hB_out : (F.neighborFinset B \ U).card = 0 := by
      have hYu : O.Y ≠ u := fun h => hu_5 (by rw [← h]; simp)
      have hYu' : O.Y ≠ u' := fun h => hu'_5 (by rw [← h]; simp)
      have hnbB : F.neighborFinset B = {O.Y, u, u'} :=
        neighborFinset_eq_triple_of_deg_three hBF3 hYu hYu' huu' (F.symm.symm _ _ hYB) hBu hBu'
      rw [hnbB, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> simp [U]
    have hu_out : (F.neighborFinset u \ U).card ≤ 1 := by
      have hsubu : ({A, B} : Finset _) ⊆ F.neighborFinset u ∩ U := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
        rcases hz with rfl | rfl
        · exact ⟨F.symm.symm _ _ hAu, by simp [U]⟩
        · exact ⟨F.symm.symm _ _ hBu, by simp [U]⟩
      have hge2 : 2 ≤ (F.neighborFinset u ∩ U).card := by
        calc 2 = ({A, B} : Finset _).card := (Finset.card_pair hAB).symm
          _ ≤ (F.neighborFinset u ∩ U).card := Finset.card_le_card hsubu
      have hsplit := Finset.card_sdiff_add_card_inter (F.neighborFinset u) U
      rw [SimpleGraph.card_neighborFinset_eq_degree, huF3] at hsplit; omega
    have hu'_out : (F.neighborFinset u' \ U).card ≤ 1 := by
      have hsubu : ({A, B} : Finset _) ⊆ F.neighborFinset u' ∩ U := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
        rcases hz with rfl | rfl
        · exact ⟨F.symm.symm _ _ hAu', by simp [U]⟩
        · exact ⟨F.symm.symm _ _ hBu', by simp [U]⟩
      have hge2 : 2 ≤ (F.neighborFinset u' ∩ U).card := by
        calc 2 = ({A, B} : Finset _).card := (Finset.card_pair hAB).symm
          _ ≤ (F.neighborFinset u' ∩ U).card := Finset.card_le_card hsubu
      have hsplit := Finset.card_sdiff_add_card_inter (F.neighborFinset u') U
      rw [SimpleGraph.card_neighborFinset_eq_degree, hu'F3] at hsplit; omega
    have hF_bd : ∑ z ∈ U, (F.neighborFinset z \ U).card ≤ 2 := by
      have h1 := finset_sum_insert_le (a := O.X) (s := {O.lam, O.Y, A, B, u, u'}) (f := fun z => (F.neighborFinset z \ U).card)
      have h2 := finset_sum_insert_le (a := O.lam) (s := {O.Y, A, B, u, u'}) (f := fun z => (F.neighborFinset z \ U).card)
      have h3 := finset_sum_insert_le (a := O.Y) (s := {A, B, u, u'}) (f := fun z => (F.neighborFinset z \ U).card)
      have h4 := finset_sum_insert_le (a := A) (s := {B, u, u'}) (f := fun z => (F.neighborFinset z \ U).card)
      have h5 := finset_sum_insert_le (a := B) (s := {u, u'}) (f := fun z => (F.neighborFinset z \ U).card)
      have h6 := finset_sum_insert_le (a := u) (s := {u'}) (f := fun z => (F.neighborFinset z \ U).card)
      rw [Finset.sum_singleton] at h6
      change ∑ z ∈ insert O.X {O.lam, O.Y, A, B, u, u'}, _ ≤ 2; omega
    have hmX_notU : mX ∉ U := fun h => by
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h | h | h | h | h | h
      · exact hmX_not5 (by rw [h]; simp)
      · exact hmX_not5 (by rw [h]; simp)
      · exact hmX_not5 (by rw [h]; simp)
      · exact hmX_not5 (by rw [h]; simp)
      · exact hmX_not5 (by rw [h]; simp)
      · exact absurd (by rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨O.X, (SimpleGraph.mem_neighborFinset _ _ _).mpr (N.symm.symm _ _ (h ▸ hmX))⟩ : 0 < N.degree u) (by omega)
      · exact absurd (by rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨O.X, (SimpleGraph.mem_neighborFinset _ _ _).mpr (N.symm.symm _ _ (h ▸ hmX))⟩ : 0 < N.degree u') (by omega)
    have hmY_notU : mY ∉ U := fun h => by
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h | h | h | h | h | h
      · exact hmY_not5 (by rw [h]; simp)
      · exact hmY_not5 (by rw [h]; simp)
      · exact hmY_not5 (by rw [h]; simp)
      · exact hmY_not5 (by rw [h]; simp)
      · exact hmY_not5 (by rw [h]; simp)
      · exact absurd (by rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨O.Y, (SimpleGraph.mem_neighborFinset _ _ _).mpr (N.symm.symm _ _ (h ▸ hmY))⟩ : 0 < N.degree u) (by omega)
      · exact absurd (by rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨O.Y, (SimpleGraph.mem_neighborFinset _ _ _).mpr (N.symm.symm _ _ (h ▸ hmY))⟩ : 0 < N.degree u') (by omega)
    have hN_bd : 2 ≤ ∑ z ∈ U, (N.neighborFinset z \ U).card := by
      have hsub2 : ({O.X, O.Y} : Finset _) ⊆ U := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> simp [U]
      have hge2 := Finset.sum_le_sum_of_subset (f := fun z => (N.neighborFinset z \ U).card) hsub2
      rw [Finset.sum_pair hXY] at hge2
      have h1 : 1 ≤ (N.neighborFinset O.X \ U).card :=
        Finset.card_pos.mpr ⟨mX, Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hmX, hmX_notU⟩⟩
      have h2 : 1 ≤ (N.neighborFinset O.Y \ U).card :=
        Finset.card_pos.mpr ⟨mY, Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hmY, hmY_notU⟩⟩
      omega
    have hmaxU : IsMaxCut H (switchCut c U) := isMaxCut_switchCut_of_boundary_le (H := H) hmax U (hF_bd.trans hN_bd)
    have hpresU := antipodal_switch_preserves_hex hHY htfG hcubicG htight v hconnH hnoleaf hge
      hmax hmid hxa har hyb hbr hwH hwr hwa hwb O hmaxU hdisjU
    have hXF_ge3 : 3 ≤ (crossingGraph H (switchCut c U)).degree O.X := by
      rw [switchCut_degree_in H c U (by simp [U] : O.X ∈ U)]
      have h1 : ((crossingGraph H c).neighborFinset O.X ∩ U).card = 2 := by
        rw [show (crossingGraph H c).neighborFinset O.X = {O.lam, A} from hnb_X,
          Finset.inter_eq_left.mpr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> simp [U])]
        exact Finset.card_pair hAl.symm
      have h2 : 1 ≤ ((noncrossingGraph H c).neighborFinset O.X \ U).card :=
        Finset.card_pos.mpr ⟨mX, Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hmX, hmX_notU⟩⟩
      omega
    have hXF2 : (crossingGraph H (switchCut c U)).degree O.X = 2 := hpresU.2.2.2.2.1; omega
  have hcommon_third_high : ∀ u h, F.Adj A u → F.Adj B u → F.Adj u h → h ≠ A → h ≠ B → h ∉ E0 → F.degree h = 3 := by
    intro u h hAu hBu huh hhA hhB hhE0
    obtain ⟨hu_E0, hu_5, huF3⟩ := hcommon_high u hAu hBu
    exact antipodal_common_third_high_aux hHY htfG hcubicG htight v hconnH hnoleaf hge hmax hmid
      hxa har hyb hbr hwH hwr hwa hwb O hXA hAl hYB hBl hA_not hB_not hAu hBu hu_E0 hu_5 huF3 huh hhA hhB hhE0
  exact ⟨⟨A, B, hXA, hAl, hYB, hBl, hAF3, hBF3, hAB, hA_not, hB_not, ht_not, hs_not,
    hAt, hAs, hBt, hBs, hcommon_high, hcommon_uniq, hcommon_third_high⟩⟩

/-- Generic degree formula for vertices `u ≠ A` in `tripleQuotientGraph K X lam Y A B`. -/
private lemma tripleQuotientGraph_deg_ne {U : Type*} [Fintype U] [DecidableEq U]
    {K : SimpleGraph U} [DecidableRel K.Adj] {X lam Y A B : U}
    [DecidableRel (tripleQuotientGraph K X lam Y A B).Adj]
    (hnbX : K.neighborFinset X = {lam, A})
    (hnblam : K.neighborFinset lam = {X, Y})
    (hnbY : K.neighborFinset Y = {lam, B})
    (hAnot : A ∉ ({X, lam, Y, B} : Finset U))
    (u : {w : U // w ∉ ({X, lam, Y, B} : Finset U)}) (huA : u.1 ≠ A) :
    (tripleQuotientGraph K X lam Y A B).degree u =
      K.degree u.1 - (if K.Adj u.1 A ∧ K.Adj u.1 B then 1 else 0) := by
  let Kstar := tripleQuotientGraph K X lam Y A B
  change Kstar.degree u = K.degree u.1 - (if K.Adj u.1 A ∧ K.Adj u.1 B then 1 else 0)
  have hu_not5 : u.1 ∉ ({X, lam, Y, A, B} : Finset U) := by
    have h := u.2; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h ⊢
    exact ⟨h.1, h.2.1, h.2.2.1, huA, h.2.2.2⟩
  have hnuX : ¬ K.Adj u.1 X := fun h => by
    have hm : u.1 ∈ K.neighborFinset X := (SimpleGraph.mem_neighborFinset _ _ _).mpr (K.symm.symm _ _ h)
    rw [hnbX] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h1 | h1 <;> exact hu_not5 (by rw [h1]; simp)
  have hnul : ¬ K.Adj u.1 lam := fun h => by
    have hm : u.1 ∈ K.neighborFinset lam := (SimpleGraph.mem_neighborFinset _ _ _).mpr (K.symm.symm _ _ h)
    rw [hnblam] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h1 | h1 <;> exact hu_not5 (by rw [h1]; simp)
  have hnuY : ¬ K.Adj u.1 Y := fun h => by
    have hm : u.1 ∈ K.neighborFinset Y := (SimpleGraph.mem_neighborFinset _ _ _).mpr (K.symm.symm _ _ h)
    rw [hnbY] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h1 | h1 <;> exact hu_not5 (by rw [h1]; simp)
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases hboth : K.Adj u.1 A ∧ K.Adj u.1 B
  · rw [if_pos hboth]
    have hBij : (Kstar.neighborFinset u).image Subtype.val = (K.neighborFinset u.1).erase B := by
      ext w; simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset, Finset.mem_erase]
      constructor
      · rintro ⟨w', huw', rfl⟩
        have hwB : w'.1 ≠ B := fun h => w'.2 (by rw [h]; simp)
        refine ⟨hwB, ?_⟩
        have h := huw'.2; rw [if_neg huA] at h
        by_cases hwA : w'.1 = A
        · rw [hwA]; exact hboth.1
        · rw [if_neg hwA] at h; exact h
      · rintro ⟨hwB, huw⟩
        have hw_not4 : w ∉ ({X, lam, Y, B} : Finset U) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => hnuX (h ▸ huw), fun h => hnul (h ▸ huw), fun h => hnuY (h ▸ huw), hwB⟩
        refine ⟨⟨w, hw_not4⟩, ⟨fun h => K.ne_of_adj huw (congrArg Subtype.val h), ?_⟩, rfl⟩
        rw [if_neg huA]
        by_cases hwA : w = A
        · rw [if_pos hwA]; exact Or.inl (hwA ▸ huw)
        · rw [if_neg hwA]; exact huw
    rw [← Finset.card_image_of_injective (Kstar.neighborFinset u) Subtype.val_injective, hBij,
      Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr hboth.2)]
  · rw [if_neg hboth, Nat.sub_zero]
    by_cases huB : K.Adj u.1 B
    · have huA_not : ¬ K.Adj u.1 A := fun h => hboth ⟨h, huB⟩
      have hBij : (Kstar.neighborFinset u).image Subtype.val = insert A ((K.neighborFinset u.1).erase B) := by
        ext w; simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨w', huw', rfl⟩
          have h := huw'.2; rw [if_neg huA] at h
          by_cases hwA : w'.1 = A
          · exact Or.inl hwA
          · rw [if_neg hwA] at h
            exact Or.inr ⟨fun hb => w'.2 (by rw [hb]; simp), h⟩
        · rintro (hwA_eq | ⟨hwB, huw⟩)
          · refine ⟨⟨A, hAnot⟩, ⟨fun h => huA (congrArg Subtype.val h), ?_⟩, hwA_eq.symm⟩
            rw [if_neg huA, if_pos rfl]; exact Or.inr huB
          · have hw_not4 : w ∉ ({X, lam, Y, B} : Finset U) := by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h => hnuX (h ▸ huw), fun h => hnul (h ▸ huw), fun h => hnuY (h ▸ huw), hwB⟩
            have hwA : w ≠ A := fun h => huA_not (h ▸ huw)
            exact ⟨⟨w, hw_not4⟩, ⟨fun h => K.ne_of_adj huw (congrArg Subtype.val h), by rw [if_neg huA, if_neg hwA]; exact huw⟩, rfl⟩
      have hA_not_er : A ∉ (K.neighborFinset u.1).erase B := fun h =>
        huA_not ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase h))
      rw [← Finset.card_image_of_injective (Kstar.neighborFinset u) Subtype.val_injective, hBij,
        Finset.card_insert_of_notMem hA_not_er,
        Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr huB)]
      have hpos : 1 ≤ (K.neighborFinset u.1).card :=
        Finset.card_pos.mpr ⟨B, (SimpleGraph.mem_neighborFinset _ _ _).mpr huB⟩
      omega
    · have hBij : (Kstar.neighborFinset u).image Subtype.val = K.neighborFinset u.1 := by
        ext w; simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨w', huw', rfl⟩
          have h := huw'.2; rw [if_neg huA] at h
          by_cases hwA : w'.1 = A
          · rw [if_pos hwA] at h; rw [hwA]
            rcases h with h1 | h2; exact h1; exact (huB h2).elim
          · rw [if_neg hwA] at h; exact h
        · intro huw
          have hw_not4 : w ∉ ({X, lam, Y, B} : Finset U) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h => hnuX (h ▸ huw), fun h => hnul (h ▸ huw), fun h => hnuY (h ▸ huw), fun h => huB (h ▸ huw)⟩
          refine ⟨⟨w, hw_not4⟩, ⟨fun h => K.ne_of_adj huw (congrArg Subtype.val h), ?_⟩, rfl⟩
          rw [if_neg huA]
          by_cases hwA : w = A
          · rw [if_pos hwA]; exact Or.inl (hwA ▸ huw)
          · rw [if_neg hwA]; exact huw
      rw [← Finset.card_image_of_injective (Kstar.neighborFinset u) Subtype.val_injective, hBij]

/-- Generic lower bound on the degree of the merged vertex `⟨A, hAnot⟩` in `tripleQuotientGraph`. -/
private lemma tripleQuotientGraph_deg_merged_ge {U : Type*} [Fintype U] [DecidableEq U]
    {K : SimpleGraph U} [DecidableRel K.Adj] {X lam Y A B : U}
    [DecidableRel (tripleQuotientGraph K X lam Y A B).Adj]
    (hnoAB : ¬ K.Adj A B)
    (hAnotY : ¬ K.Adj A Y) (hBnotX : ¬ K.Adj B X)
    (hAl : ¬ K.Adj A lam) (hBl : ¬ K.Adj B lam)
    (qK : {w : U // w ∉ ({X, lam, Y, B} : Finset U)}) (hqKA : qK.1 = A) :
    ((K.neighborFinset A).erase X ∪ (K.neighborFinset B).erase Y).card ≤
      (tripleQuotientGraph K X lam Y A B).degree qK := by
  let Kstar := tripleQuotientGraph K X lam Y A B
  change ((K.neighborFinset A).erase X ∪ (K.neighborFinset B).erase Y).card ≤ Kstar.degree qK
  let SA := (K.neighborFinset A).erase X
  let SB := (K.neighborFinset B).erase Y
  have hsub_img : SA ∪ SB ⊆ (Kstar.neighborFinset qK).image Subtype.val := by
    intro u hu
    have hu_not4 : u ∉ ({X, lam, Y, B} : Finset U) ∧ u ≠ A := by
      rcases Finset.mem_union.mp hu with hA | hB
      · have huX : u ≠ X := (Finset.mem_erase.mp hA).1
        have hAu : K.Adj A u := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_erase.mp hA).2
        refine ⟨?_, (K.ne_of_adj hAu).symm⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨huX, fun h => hAl (h ▸ hAu), fun h => hAnotY (h ▸ hAu), fun h => hnoAB (h ▸ hAu)⟩
      · have huY : u ≠ Y := (Finset.mem_erase.mp hB).1
        have hBu : K.Adj B u := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_erase.mp hB).2
        refine ⟨?_, fun h => hnoAB (K.symm.symm _ _ (h ▸ hBu))⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hBnotX (h ▸ hBu), fun h => hBl (h ▸ hBu), huY, (K.ne_of_adj hBu).symm⟩
    refine Finset.mem_image.mpr ⟨⟨u, hu_not4.1⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr ?_, rfl⟩
    refine ⟨fun h => hu_not4.2 ((congrArg Subtype.val h).symm.trans hqKA), ?_⟩
    rw [if_pos hqKA]
    rcases Finset.mem_union.mp hu with hA | hB
    · exact Or.inl ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_erase.mp hA).2)
    · exact Or.inr ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_erase.mp hB).2)
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  calc (SA ∪ SB).card ≤ ((Kstar.neighborFinset qK).image Subtype.val).card := Finset.card_le_card hsub_img
    _ ≤ (Kstar.neighborFinset qK).card := Finset.card_image_le

/-- Generic projection of walks from `K` to `tripleQuotientGraph K X lam Y A B`. -/
private lemma tripleQuotientGraph_walk_reachable {U : Type*} [Fintype U] [DecidableEq U]
    {K : SimpleGraph U} [DecidableRel K.Adj] {X lam Y A B : U}
    (hnbX : K.neighborFinset X = {lam, A})
    (hnblam : K.neighborFinset lam = {X, Y})
    (hnbY : K.neighborFinset Y = {lam, B})
    (hAnot : A ∉ ({X, lam, Y, B} : Finset U))
    {u1 u2 : U} (wk : K.Walk u1 u2) :
    (tripleQuotientGraph K X lam Y A B).Reachable
      (if h1 : u1 ∈ ({X, lam, Y, B} : Finset U) then ⟨A, hAnot⟩ else ⟨u1, h1⟩)
      (if h2 : u2 ∈ ({X, lam, Y, B} : Finset U) then ⟨A, hAnot⟩ else ⟨u2, h2⟩) := by
  set Kstar := tripleQuotientGraph K X lam Y A B
  let qK : {w : U // w ∉ ({X, lam, Y, B} : Finset U)} := ⟨A, hAnot⟩
  have hfrom_in : ∀ w1 w2, w1 ∈ ({X, lam, Y, B} : Finset U) →
      (h2 : w2 ∉ ({X, lam, Y, B} : Finset U)) → K.Adj w1 w2 →
      Kstar.Reachable qK ⟨w2, h2⟩ := by
    intro w1 w2 h1 h2 huv
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with h1 | h1 | h1 | h1
    · have hm : w2 ∈ K.neighborFinset X := (SimpleGraph.mem_neighborFinset _ _ _).mpr (by rw [← h1]; exact huv)
      rw [hnbX] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact (h2 (by simp)).elim
      · exact SimpleGraph.Reachable.refl qK
    · have hm : w2 ∈ K.neighborFinset lam := (SimpleGraph.mem_neighborFinset _ _ _).mpr (by rw [← h1]; exact huv)
      rw [hnblam] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl <;> exact (h2 (by simp)).elim
    · have hm : w2 ∈ K.neighborFinset Y := (SimpleGraph.mem_neighborFinset _ _ _).mpr (by rw [← h1]; exact huv)
      rw [hnbY] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl <;> exact (h2 (by simp)).elim
    · by_cases hw2A : w2 = A
      · subst hw2A; exact SimpleGraph.Reachable.refl qK
      · apply SimpleGraph.Adj.reachable
        refine ⟨fun h => hw2A (congrArg Subtype.val h).symm, ?_⟩
        dsimp [qK]; rw [if_pos rfl]; exact Or.inr (by rw [← h1]; exact huv)
  induction wk with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons w1 w2 _ huv _ ih =>
    have hstep : Kstar.Reachable
        (if h1 : w1 ∈ ({X, lam, Y, B} : Finset U) then qK else ⟨w1, h1⟩)
        (if h2 : w2 ∈ ({X, lam, Y, B} : Finset U) then qK else ⟨w2, h2⟩) := by
      by_cases h1 : w1 ∈ ({X, lam, Y, B} : Finset U) <;>
      by_cases h2 : w2 ∈ ({X, lam, Y, B} : Finset U)
      · simp only [h1, h2, ↓reduceDIte]; exact SimpleGraph.Reachable.refl qK
      · simp only [h1, h2, ↓reduceDIte]; exact hfrom_in w1 w2 h1 h2 huv
      · simp only [h1, h2, ↓reduceDIte]; exact (hfrom_in w2 w1 h2 h1 (K.symm.symm _ _ huv)).symm
      · simp only [h1, h2, ↓reduceDIte]
        apply SimpleGraph.Adj.reachable
        refine ⟨fun h => K.ne_of_adj huv (congrArg Subtype.val h), ?_⟩
        by_cases h1A : w1 = A
        · subst h1A; rw [if_pos rfl]; exact Or.inl huv
        · by_cases h2A : w2 = A
          · subst h2A; rw [if_neg h1A, if_pos rfl]; exact Or.inl huv
          · rw [if_neg h1A, if_neg h2A]; exact huv
    exact hstep.trans ih

/-- Generic double-diamond graph `attachZ (attachZ F0 {t}) {Sum.inl s}` and its degree formulas. -/
private abbrev doubleDiamond {W : Type*} [DecidableEq W] (F0 : SimpleGraph W) (t s : W) :
    SimpleGraph ((W ⊕ Fin 4) ⊕ Fin 4) :=
  attachZ (attachZ F0 {t}) {Sum.inl s}

private lemma doubleDiamond_degrees {W : Type*} [Fintype W] [DecidableEq W]
    (F0 : SimpleGraph W) [DecidableRel F0.Adj] (t s : W)
    [DecidableRel (doubleDiamond F0 t s).Adj] :
    (∀ z : W, (doubleDiamond F0 t s).degree (Sum.inl (Sum.inl z)) =
      F0.degree z + (if z = t then 1 else 0) + (if z = s then 1 else 0)) ∧
    (doubleDiamond F0 t s).degree (Sum.inl (Sum.inr 0)) = 3 ∧
    (doubleDiamond F0 t s).degree (Sum.inl (Sum.inr 1)) = 3 ∧
    (doubleDiamond F0 t s).degree (Sum.inl (Sum.inr 2)) = 3 ∧
    (doubleDiamond F0 t s).degree (Sum.inl (Sum.inr 3)) = 2 ∧
    (doubleDiamond F0 t s).degree (Sum.inr 0) = 3 ∧
    (doubleDiamond F0 t s).degree (Sum.inr 1) = 3 ∧
    (doubleDiamond F0 t s).degree (Sum.inr 2) = 3 ∧
    (doubleDiamond F0 t s).degree (Sum.inr 3) = 2 := by
  classical
  let K1 := attachZ F0 {t}
  refine ⟨fun z => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : (doubleDiamond F0 t s).degree (Sum.inl (Sum.inl z)) = K1.degree (Sum.inl z) +
        if (Sum.inl z : W ⊕ Fin 4) ∈ ({Sum.inl s} : Finset _) then 1 else 0 := by
      convert attachZ_degree_inl K1 {Sum.inl s} (Sum.inl z)
    have h2 : K1.degree (Sum.inl z) = F0.degree z + if z ∈ ({t} : Finset _) then 1 else 0 := by
      convert attachZ_degree_inl F0 {t} z
    rw [h1, h2]; simp only [Finset.mem_singleton, Sum.inl.injEq]
  · have h1 : (doubleDiamond F0 t s).degree (Sum.inl (Sum.inr 0)) = K1.degree (Sum.inr 0) +
        if (Sum.inr 0 : W ⊕ Fin 4) ∈ ({Sum.inl s} : Finset _) then 1 else 0 := by
      convert attachZ_degree_inl K1 {Sum.inl s} (Sum.inr 0)
    have h2 : K1.degree (Sum.inr 0) = ({t} : Finset W).card + 2 := by convert attachZ_degree_inr_zero F0 {t}
    rw [h1, h2]; simp
  · have h1 : (doubleDiamond F0 t s).degree (Sum.inl (Sum.inr 1)) = K1.degree (Sum.inr 1) +
        if (Sum.inr 1 : W ⊕ Fin 4) ∈ ({Sum.inl s} : Finset _) then 1 else 0 := by
      convert attachZ_degree_inl K1 {Sum.inl s} (Sum.inr 1)
    have h2 : K1.degree (Sum.inr 1) = 3 := by convert attachZ_degree_inr_one F0 {t}
    rw [h1, h2]; simp
  · have h1 : (doubleDiamond F0 t s).degree (Sum.inl (Sum.inr 2)) = K1.degree (Sum.inr 2) +
        if (Sum.inr 2 : W ⊕ Fin 4) ∈ ({Sum.inl s} : Finset _) then 1 else 0 := by
      convert attachZ_degree_inl K1 {Sum.inl s} (Sum.inr 2)
    have h2 : K1.degree (Sum.inr 2) = 3 := by convert attachZ_degree_inr_two F0 {t}
    rw [h1, h2]; simp
  · have h1 : (doubleDiamond F0 t s).degree (Sum.inl (Sum.inr 3)) = K1.degree (Sum.inr 3) +
        if (Sum.inr 3 : W ⊕ Fin 4) ∈ ({Sum.inl s} : Finset _) then 1 else 0 := by
      convert attachZ_degree_inl K1 {Sum.inl s} (Sum.inr 3)
    have h2 : K1.degree (Sum.inr 3) = 2 := by convert attachZ_degree_inr_three F0 {t}
    rw [h1, h2]; simp
  · have h1 : (doubleDiamond F0 t s).degree (Sum.inr 0) = ({Sum.inl s} : Finset (W ⊕ Fin 4)).card + 2 := by
      convert attachZ_degree_inr_zero K1 {Sum.inl s}
    rw [h1]; simp
  · convert attachZ_degree_inr_one K1 {Sum.inl s}
  · convert attachZ_degree_inr_two K1 {Sum.inl s}
  · convert attachZ_degree_inr_three K1 {Sum.inl s}

/-- Every TDS of `doubleDiamond F0 t s` uses at least 2 vertices in each of the two 4-vertex diamonds. -/
private lemma doubleDiamond_tds_bounds {W : Type*} [Fintype W] [DecidableEq W]
    {F0 : SimpleGraph W} {t s : W} {DK : Finset ((W ⊕ Fin 4) ⊕ Fin 4)}
    (hDK : IsTotalDominatingSet (doubleDiamond F0 t s) DK) :
    2 ≤ (DK.filter fun u => u.isRight = true).card ∧
    2 ≤ (DK ∩ ({Sum.inl (Sum.inr 0), Sum.inl (Sum.inr 1), Sum.inl (Sum.inr 2), Sum.inl (Sum.inr 3)} :
      Finset ((W ⊕ Fin 4) ⊕ Fin 4))).card := by
  refine ⟨attachZ_tds_right_card_ge_two hDK, ?_⟩
  refine (normalize_tds_diamond_gadget
    (H := doubleDiamond F0 t s)
    (z₀ := Sum.inl (Sum.inr 0)) (z₁ := Sum.inl (Sum.inr 1))
    (z₂ := Sum.inl (Sum.inr 2)) (z₃ := Sum.inl (Sum.inr 3))
    (by simp [doubleDiamond, attachZ]) (by simp [doubleDiamond, attachZ]) (by simp [doubleDiamond, attachZ])
    (by simp [doubleDiamond, attachZ]) (by simp [doubleDiamond, attachZ]) (by simp [doubleDiamond, attachZ])
    (fun u hu => by cases u with | inr _ => simp [doubleDiamond, attachZ] at hu | inl x1 => cases x1 with | inl _ => simp [doubleDiamond, attachZ] at hu | inr j => fin_cases j <;> simp)
    (fun u hu => by cases u with | inr _ => simp [doubleDiamond, attachZ] at hu | inl x1 => cases x1 with | inl _ => simp [doubleDiamond, attachZ] at hu | inr j => fin_cases j <;> simp)
    (fun u hu => by cases u with | inr _ => simp [doubleDiamond, attachZ] at hu | inl x1 => cases x1 with | inl _ => simp [doubleDiamond, attachZ] at hu | inr j => fin_cases j <;> simp [doubleDiamond, attachZ] at hu ⊢)
    hDK).1

/-- Generic no-low-triple check on the triple quotient of `doubleDiamond F0 t s`. -/
private lemma doubleDiamond_quotient_nolow {W : Type*} [Fintype W] [DecidableEq W]
    {F0 : SimpleGraph W} [DecidableRel F0.Adj] {t s X lam Y A B : W}
    [DecidableRel (doubleDiamond F0 t s).Adj]
    [DecidableRel (tripleQuotientGraph (doubleDiamond F0 t s)
      (Sum.inl (Sum.inl X)) (Sum.inl (Sum.inl lam)) (Sum.inl (Sum.inl Y))
      (Sum.inl (Sum.inl A)) (Sum.inl (Sum.inl B))).Adj]
    (hAt : A ≠ t) (hAs : A ≠ s) (hBt : B ≠ t) (hBs : B ≠ s)
    (hnbX : (doubleDiamond F0 t s).neighborFinset (Sum.inl (Sum.inl X)) = {Sum.inl (Sum.inl lam), Sum.inl (Sum.inl A)})
    (hnblam : (doubleDiamond F0 t s).neighborFinset (Sum.inl (Sum.inl lam)) = {Sum.inl (Sum.inl X), Sum.inl (Sum.inl Y)})
    (hnbY : (doubleDiamond F0 t s).neighborFinset (Sum.inl (Sum.inl Y)) = {Sum.inl (Sum.inl lam), Sum.inl (Sum.inl B)})
    (hAnot : (Sum.inl (Sum.inl A) : (W ⊕ Fin 4) ⊕ Fin 4) ∉
      ({Sum.inl (Sum.inl X), Sum.inl (Sum.inl lam), Sum.inl (Sum.inl Y), Sum.inl (Sum.inl B)} : Finset _))
    (hqK_ge3 : ∀ qK : {w // w ∉ ({Sum.inl (Sum.inl X), Sum.inl (Sum.inl lam), Sum.inl (Sum.inl Y), Sum.inl (Sum.inl B)} : Finset ((W ⊕ Fin 4) ⊕ Fin 4))},
      qK.1 = Sum.inl (Sum.inl A) →
      3 ≤ (tripleQuotientGraph (doubleDiamond F0 t s) (Sum.inl (Sum.inl X)) (Sum.inl (Sum.inl lam)) (Sum.inl (Sum.inl Y)) (Sum.inl (Sum.inl A)) (Sum.inl (Sum.inl B))).degree qK)
    (hcommon_third : ∀ m h : W, F0.Adj A m → F0.Adj B m → F0.Adj m h → h ≠ A → h ≠ B →
      F0.degree h + (if h = t then 1 else 0) + (if h = s then 1 else 0) = 3 ∧ ¬ F0.Adj h A)
    (hcore_nolow : ∀ z u1 u2 : W, z ≠ lam → u1 ≠ lam → u2 ≠ lam → u1 ≠ u2 →
      F0.Adj z u1 → F0.Adj z u2 →
      F0.degree z + (if z = t then 1 else 0) + (if z = s then 1 else 0) = 2 →
      F0.degree u1 + (if u1 = t then 1 else 0) + (if u1 = s then 1 else 0) = 2 →
      F0.degree u2 + (if u2 = t then 1 else 0) + (if u2 = s then 1 else 0) = 2 → False) :
    ∀ z, (tripleQuotientGraph (doubleDiamond F0 t s) (Sum.inl (Sum.inl X)) (Sum.inl (Sum.inl lam)) (Sum.inl (Sum.inl Y)) (Sum.inl (Sum.inl A)) (Sum.inl (Sum.inl B))).degree z = 2 →
      ∀ u1 u2,
        (tripleQuotientGraph (doubleDiamond F0 t s) (Sum.inl (Sum.inl X)) (Sum.inl (Sum.inl lam)) (Sum.inl (Sum.inl Y)) (Sum.inl (Sum.inl A)) (Sum.inl (Sum.inl B))).Adj z u1 →
        (tripleQuotientGraph (doubleDiamond F0 t s) (Sum.inl (Sum.inl X)) (Sum.inl (Sum.inl lam)) (Sum.inl (Sum.inl Y)) (Sum.inl (Sum.inl A)) (Sum.inl (Sum.inl B))).Adj z u2 →
        (tripleQuotientGraph (doubleDiamond F0 t s) (Sum.inl (Sum.inl X)) (Sum.inl (Sum.inl lam)) (Sum.inl (Sum.inl Y)) (Sum.inl (Sum.inl A)) (Sum.inl (Sum.inl B))).degree u1 = 2 →
        (tripleQuotientGraph (doubleDiamond F0 t s) (Sum.inl (Sum.inl X)) (Sum.inl (Sum.inl lam)) (Sum.inl (Sum.inl Y)) (Sum.inl (Sum.inl A)) (Sum.inl (Sum.inl B))).degree u2 = 2 →
        u1 = u2 := by
  let K := doubleDiamond F0 t s
  let eC : W → (W ⊕ Fin 4) ⊕ Fin 4 := fun z => Sum.inl (Sum.inl z)
  let X_K := eC X; let lam_K := eC lam; let Y_K := eC Y; let A_K := eC A; let B_K := eC B
  let Kstar := tripleQuotientGraph K X_K lam_K Y_K A_K B_K
  have hqK_ge3' : ∀ qK : {w // w ∉ ({X_K, lam_K, Y_K, B_K} : Finset _)}, qK.1 = A_K → 3 ≤ Kstar.degree qK := hqK_ge3
  obtain ⟨hK_core, hK_in0_raw, hK_in1_raw, hK_in2_raw, _, hK_out0_raw, hK_out1_raw, hK_out2_raw, _⟩ :=
    doubleDiamond_degrees F0 t s
  have hK_in0 : K.degree (Sum.inl (Sum.inr 0)) = 3 := hK_in0_raw
  have hK_in1 : K.degree (Sum.inl (Sum.inr 1)) = 3 := hK_in1_raw
  have hK_in2 : K.degree (Sum.inl (Sum.inr 2)) = 3 := hK_in2_raw
  have hK_out0 : K.degree (Sum.inr 0) = 3 := hK_out0_raw
  have hK_out1 : K.degree (Sum.inr 1) = 3 := hK_out1_raw
  have hK_out2 : K.degree (Sum.inr 2) = 3 := hK_out2_raw
  have hKstar_deg_ne : ∀ u : {w // w ∉ ({X_K, lam_K, Y_K, B_K} : Finset _)}, u.1 ≠ A_K →
      Kstar.degree u = K.degree u.1 - (if K.Adj u.1 A_K ∧ K.Adj u.1 B_K then 1 else 0) :=
    tripleQuotientGraph_deg_ne hnbX hnblam hnbY hAnot
  have hK_AB_not_diam : ∀ u, (K.Adj A_K u ∨ K.Adj B_K u) → ∃ z : W, u = eC z := by
    intro u hu
    cases u with
    | inr i =>
      rcases hu with h | h
      · exact (hAs (Sum.inl.inj (Finset.mem_singleton.mp h.1))).elim
      · exact (hBs (Sum.inl.inj (Finset.mem_singleton.mp h.1))).elim
    | inl u1 =>
      cases u1 with
      | inl z => exact ⟨z, rfl⟩
      | inr i =>
        rcases hu with h | h
        · exact (hAt (Finset.mem_singleton.mp h.1)).elim
        · exact (hBt (Finset.mem_singleton.mp h.1)).elim
  have hKstar_in0_deg : ∀ hi : (Sum.inl (Sum.inr 0) : (W ⊕ Fin 4) ⊕ Fin 4) ∉ ({X_K, lam_K, Y_K, B_K} : Finset _),
      Kstar.degree ⟨Sum.inl (Sum.inr 0), hi⟩ = 3 := fun hi => by
    rw [hKstar_deg_ne ⟨Sum.inl (Sum.inr 0), hi⟩ (by simp [A_K, eC]),
      if_neg (fun h => hAt (Finset.mem_singleton.mp h.1.1)), Nat.sub_zero, hK_in0]
  have hKstar_out0_deg : ∀ ho : (Sum.inr 0 : (W ⊕ Fin 4) ⊕ Fin 4) ∉ ({X_K, lam_K, Y_K, B_K} : Finset _),
      Kstar.degree ⟨Sum.inr 0, ho⟩ = 3 := fun ho => by
    rw [hKstar_deg_ne ⟨Sum.inr 0, ho⟩ (by simp [A_K, eC]),
      if_neg (fun h => hAs (Sum.inl.inj (Finset.mem_singleton.mp h.1.1))), Nat.sub_zero, hK_out0]
  have hnot_deg2_special : ∀ m : {w // w ∉ ({X_K, lam_K, Y_K, B_K} : Finset _)},
      Kstar.degree m = 2 → (∀ m', Kstar.Adj m m' → Kstar.degree m' = 2 → False) ∨
      (∃ mC : W, m.1 = eC mC ∧ ¬ (K.Adj m.1 A_K ∧ K.Adj m.1 B_K) ∧
        F0.degree mC + (if mC = t then 1 else 0) + (if mC = s then 1 else 0) = 2) := by
    intro m hm2
    have hmA : m.1 ≠ A_K := fun h => by have := hqK_ge3' m h; omega
    by_cases hboth : K.Adj m.1 A_K ∧ K.Adj m.1 B_K
    · left; intro m' hmm' hm'2
      have hm'A : m'.1 ≠ A_K := fun h => by have := hqK_ge3' m' h; omega
      have hKmm' : K.Adj m.1 m'.1 := by
        have h := hmm'.2; rw [if_neg hmA, if_neg hm'A] at h; exact h
      obtain ⟨mC, hmC⟩ := hK_AB_not_diam m.1 (Or.inl (K.symm.symm _ _ hboth.1))
      have hm'B : m'.1 ≠ B_K := fun h => m'.2 (by rw [h]; simp)
      cases hm'1 : m'.1 with
      | inr j =>
        have hj0 : j = 0 := by rw [hmC, hm'1] at hKmm'; exact hKmm'.2
        have hdeg_eq : Kstar.degree m' = 3 := by
          have heq : m' = ⟨Sum.inr 0, hj0 ▸ hm'1 ▸ m'.2⟩ := Subtype.ext (hm'1.trans (congrArg Sum.inr hj0))
          rw [heq]; exact hKstar_out0_deg _
        omega
      | inl x' =>
        cases x' with
        | inr j =>
          have hj0 : j = 0 := by rw [hmC, hm'1] at hKmm'; exact hKmm'.2
          have hdeg_eq : Kstar.degree m' = 3 := by
            have heq : m' = ⟨Sum.inl (Sum.inr 0), hj0 ▸ hm'1 ▸ m'.2⟩ := Subtype.ext (hm'1.trans (congrArg (fun q => Sum.inl (Sum.inr q)) hj0))
            rw [heq]; exact hKstar_in0_deg _
          omega
        | inl hC =>
          have hAm : F0.Adj A mC := by rw [hmC] at hboth; exact F0.symm.symm _ _ hboth.1
          have hBm : F0.Adj B mC := by rw [hmC] at hboth; exact F0.symm.symm _ _ hboth.2
          have hmh : F0.Adj mC hC := by rw [hmC, hm'1] at hKmm'; exact hKmm'
          have hhA : hC ≠ A := fun h => hm'A (hm'1.trans (congrArg eC h))
          have hhB : hC ≠ B := fun h => hm'B (hm'1.trans (congrArg eC h))
          obtain ⟨hh3, hnot_hA⟩ := hcommon_third mC hC hAm hBm hmh hhA hhB
          have hnot_hAK : ¬ K.Adj m'.1 A_K := by rw [hm'1]; exact hnot_hA
          rw [hKstar_deg_ne m' hm'A, if_neg (fun h => hnot_hAK h.1), Nat.sub_zero, hm'1, hK_core hC, hh3] at hm'2
          omega
    · cases hm1 : m.1 with
      | inr j =>
        left; intro m' hmm' hm'2
        have hj3 : j = 3 := by
          rw [hKstar_deg_ne m hmA, if_neg hboth, Nat.sub_zero, hm1] at hm2
          fin_cases j
          · change K.degree (Sum.inr 0) = 2 at hm2; rw [hK_out0] at hm2; omega
          · change K.degree (Sum.inr 1) = 2 at hm2; rw [hK_out1] at hm2; omega
          · change K.degree (Sum.inr 2) = 2 at hm2; rw [hK_out2] at hm2; omega
          · rfl
        have hm'A : m'.1 ≠ A_K := fun h => by have := hqK_ge3' m' h; omega
        have hKmm' : K.Adj (Sum.inr 3) m'.1 := by
          have h := hmm'.2; rw [if_neg hmA, if_neg hm'A, hm1, hj3] at h; exact h
        cases hm'1 : m'.1 with
        | inl _ => rw [hm'1] at hKmm'; exact absurd hKmm'.2 (by decide)
        | inr i =>
          rw [hm'1] at hKmm'
          have hi12 : i = 1 ∨ i = 2 := by fin_cases i <;> simp [K, attachZ] at hKmm' ⊢
          rw [hKstar_deg_ne m' hm'A, if_neg (fun h => by
            have h1 := h.1; rw [hm'1] at h1; exact hAs (Sum.inl.inj (Finset.mem_singleton.mp h1.1))),
            Nat.sub_zero, hm'1] at hm'2
          rcases hi12 with rfl | rfl
          · rw [hK_out1] at hm'2; omega
          · rw [hK_out2] at hm'2; omega
      | inl x1 =>
        cases x1 with
        | inr j =>
          left; intro m' hmm' hm'2
          have hj3 : j = 3 := by
            rw [hKstar_deg_ne m hmA, if_neg hboth, Nat.sub_zero, hm1] at hm2
            fin_cases j
            · change K.degree (Sum.inl (Sum.inr 0)) = 2 at hm2; rw [hK_in0] at hm2; omega
            · change K.degree (Sum.inl (Sum.inr 1)) = 2 at hm2; rw [hK_in1] at hm2; omega
            · change K.degree (Sum.inl (Sum.inr 2)) = 2 at hm2; rw [hK_in2] at hm2; omega
            · rfl
          have hm'A : m'.1 ≠ A_K := fun h => by have := hqK_ge3' m' h; omega
          have hKmm' : K.Adj (Sum.inl (Sum.inr 3)) m'.1 := by
            have h := hmm'.2; rw [if_neg hmA, if_neg hm'A, hm1, hj3] at h; exact h
          cases hm'1 : m'.1 with
          | inr _ => rw [hm'1] at hKmm'; exact absurd hKmm'.1 (by simp)
          | inl x' =>
            cases x' with
            | inl _ => rw [hm'1] at hKmm'; exact absurd hKmm'.2 (by decide)
            | inr i =>
              rw [hm'1] at hKmm'
              have hi12 : i = 1 ∨ i = 2 := by fin_cases i <;> simp [K, attachZ] at hKmm' ⊢
              rw [hKstar_deg_ne m' hm'A, if_neg (fun h => by
                have h1 := h.1; rw [hm'1] at h1; exact hAt (Finset.mem_singleton.mp h1.1)),
                Nat.sub_zero, hm'1] at hm'2
              rcases hi12 with rfl | rfl
              · rw [hK_in1] at hm'2; omega
              · rw [hK_in2] at hm'2; omega
        | inl mC =>
          right
          refine ⟨mC, rfl, by rw [← hm1]; exact hboth, ?_⟩
          rw [hKstar_deg_ne m hmA, if_neg hboth, Nat.sub_zero, hm1, hK_core mC] at hm2
          exact hm2
  intro z hz2 u1 u2 hzu1 hzu2 hu1_2 hu2_2
  rcases hnot_deg2_special z hz2 with hno | ⟨zC, hzC, _, hzF2⟩
  · exact (hno u1 hzu1 hu1_2).elim
  rcases hnot_deg2_special u1 hu1_2 with hno | ⟨u1C, hu1C, _, hu1F2⟩
  · exact (hno z (Kstar.symm.symm _ _ hzu1) hz2).elim
  rcases hnot_deg2_special u2 hu2_2 with hno | ⟨u2C, hu2C, _, hu2F2⟩
  · exact (hno z (Kstar.symm.symm _ _ hzu2) hz2).elim
  by_contra hne
  have hz2' : Kstar.degree z = 2 := hz2
  have hu1_2' : Kstar.degree u1 = 2 := hu1_2
  have hu2_2' : Kstar.degree u2 = 2 := hu2_2
  have hzA : z.1 ≠ A_K := fun h => by have := hqK_ge3' z h; omega
  have hu1A : u1.1 ≠ A_K := fun h => by have := hqK_ge3' u1 h; omega
  have hu2A : u2.1 ≠ A_K := fun h => by have := hqK_ge3' u2 h; omega
  have hzu1F : F0.Adj zC u1C := by
    have h := hzu1.2; rw [if_neg hzA, if_neg hu1A, hzC, hu1C] at h; exact h
  have hzu2F : F0.Adj zC u2C := by
    have h := hzu2.2; rw [if_neg hzA, if_neg hu2A, hzC, hu2C] at h; exact h
  have hu12_ne : u1C ≠ u2C := fun h => hne (Subtype.ext (hu1C.trans ((congrArg eC h).trans hu2C.symm)))
  have hz_lam : zC ≠ lam := fun h => z.2 (by rw [hzC, h]; simp [eC])
  have hu1_lam : u1C ≠ lam := fun h => u1.2 (by rw [hu1C, h]; simp [eC])
  have hu2_lam : u2C ≠ lam := fun h => u2.2 (by rw [hu2C, h]; simp [eC])
  exact hcore_nolow zC u1C u2C hz_lam hu1_lam hu2_lam hu12_ne hzu1F hzu2F hzF2 hu1F2 hu2F2

/-- Helper for `antipodal_double_diamond_core_dom`: degree preservation and diamond reachability
for the core graph `F_core = F.induce {z | z ∉ E0}` and `doubleDiamond F_core tC sC`. -/
private lemma antipodal_core_deg_and_reach
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (htfG : G.CliqueFree 3) (hcubicG : G.IsRegularOfDegree 3) (v : V)
    (hconnH : (G.induce {x : V | x ≠ v}).Connected)
    (hnoleaf : ∀ c' : {x : V | x ≠ v} → Bool,
      IsMaxCut (G.induce {x : V | x ≠ v}) c' →
      ∀ x, 2 ≤ (crossingGraph (G.induce {x : V | x ≠ v}) c').degree x)
    {c : {x : V | x ≠ v} → Bool} (hmax : IsMaxCut (G.induce {x : V | x ≠ v}) c)
    {x r y a b w : {x : V | x ≠ v}}
    (hmid : IsMiddleTriple (G.induce {x : V | x ≠ v}) c x r y)
    (hxa : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj x a) (har : a ≠ r)
    (hyb : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj y b) (hbr : b ≠ r)
    (hwH : (G.induce {x : V | x ≠ v}).degree w = 2)
    (hwa : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj w a)
    (hwb : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj w b)
    (O : AntipodalOneVertexData G v c x r y a b w)
    (CE : AntipodalCoreExtData G v c x r y a b w O)
    [DecidableRel ((crossingGraph (G.induce {x : V | x ≠ v}) c).induce {z | z ∉ ({r, x, a, w, b, y, O.p, O.q} : Finset {a : V | a ≠ v})}).Adj] :
    let E0 : Finset {a : V | a ≠ v} := {r, x, a, w, b, y, O.p, O.q}
    let F := crossingGraph (G.induce {x : V | x ≠ v}) c
    let CoreVert := {z : {a : V | a ≠ v} // z ∉ E0}
    let F_core : SimpleGraph CoreVert := F.induce {z | z ∉ E0}
    let tC : CoreVert := ⟨O.t, CE.ht_not⟩
    let sC : CoreVert := ⟨O.s, CE.hs_not⟩
    (∀ z : CoreVert, F_core.degree z + (if z = tC then 1 else 0) + (if z = sC then 1 else 0) = F.degree z.1) ∧
    (∀ w0 : (CoreVert ⊕ Fin 4) ⊕ Fin 4,
      (doubleDiamond F_core tC sC).Reachable w0 (Sum.inl (Sum.inr 0)) ∨
      (doubleDiamond F_core tC sC).Reachable w0 (Sum.inr 0)) := by
  classical
  intro E0 F CoreVert F_core tC sC
  set Hex : Finset {x : V | x ≠ v} := {r, x, a, w, b, y}
  have hF_bridge := antipodal_F_bridge htfG hcubicG v hnoleaf hmax hmid hxa har hyb hbr hwH hwa hwb O
  have hnb_p : F.neighborFinset O.p = {a, O.t} :=
    neighborFinset_eq_pair_of_deg_two O.hpF2 O.hta.symm (F.symm.symm _ _ O.hap) O.hpt
  have hnb_q : F.neighborFinset O.q = {b, O.s} :=
    neighborFinset_eq_pair_of_deg_two O.hqF2 O.hsb.symm (F.symm.symm _ _ O.hbq) O.hqs
  have hno_edge_to_Hex : ∀ z, z ∉ E0 → ∀ u ∈ Hex, ¬ F.Adj z u := fun z hzE0 u hu hzu => by
    have hzHex : z ∉ Hex := fun h => hzE0 (mem_E0_iff.mpr (Or.inl h))
    rcases hF_bridge z hzHex u hu hzu with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hzE0 (mem_E0_iff.mpr (Or.inr (Or.inl h1)))
    · exact hzE0 (mem_E0_iff.mpr (Or.inr (Or.inr h1)))
  constructor
  · intro z
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hsplit : F.neighborFinset z.1 =
        ((F_core.neighborFinset z).map ⟨Subtype.val, Subtype.val_injective⟩ ∪
        (if z = tC then {O.p} else ∅)) ∪ (if z = sC then {O.q} else ∅) := by
      ext u
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_union, Finset.mem_map]
      constructor
      · intro hzu
        by_cases huE0 : u ∈ E0
        · rcases mem_E0_iff.mp huE0 with huHex | rfl | rfl
          · exact (hno_edge_to_Hex z.1 z.2 u huHex hzu).elim
          · left; right
            have hzt : z = tC := by
              have hmem : z.1 ∈ F.neighborFinset O.p := (SimpleGraph.mem_neighborFinset _ _ _).mpr (F.symm.symm _ _ hzu)
              rw [hnb_p] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with h1 | h1; exact (z.2 (by rw [h1]; simp [E0])).elim; exact Subtype.ext h1
            rw [if_pos hzt]; exact Finset.mem_singleton_self O.p
          · right
            have hzs : z = sC := by
              have hmem : z.1 ∈ F.neighborFinset O.q := (SimpleGraph.mem_neighborFinset _ _ _).mpr (F.symm.symm _ _ hzu)
              rw [hnb_q] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with h1 | h1; exact (z.2 (by rw [h1]; simp [E0])).elim; exact Subtype.ext h1
            rw [if_pos hzs]; exact Finset.mem_singleton_self O.q
        · left; left; exact ⟨⟨u, huE0⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hzu, rfl⟩
      · rintro ((⟨uC, huC, rfl⟩ | hp) | hq)
        · exact (SimpleGraph.mem_neighborFinset F_core z uC).mp huC
        · split_ifs at hp with hzt
          · rw [Finset.mem_singleton.mp hp, hzt]; exact F.symm.symm _ _ O.hpt
          · simp at hp
        · split_ifs at hq with hzs
          · rw [Finset.mem_singleton.mp hq, hzs]; exact F.symm.symm _ _ O.hqs
          · simp at hq
    have hdisj1 : Disjoint ((F_core.neighborFinset z).map ⟨Subtype.val, Subtype.val_injective⟩)
        (if z = tC then ({O.p} : Finset _) else ∅) := by
      rw [Finset.disjoint_left]; intro u h1 h2
      obtain ⟨uC, _, rfl⟩ := Finset.mem_map.mp h1
      split_ifs at h2 with h
      · exact uC.2 (by rw [show uC.1 = O.p from Finset.mem_singleton.mp h2]; simp [E0])
      · simp at h2
    have hdisj2 : Disjoint ((F_core.neighborFinset z).map ⟨Subtype.val, Subtype.val_injective⟩ ∪
        (if z = tC then ({O.p} : Finset _) else ∅)) (if z = sC then ({O.q} : Finset _) else ∅) := by
      rw [Finset.disjoint_left]; intro u h1 h2
      split_ifs at h2 with h
      · rw [Finset.mem_singleton.mp h2] at h1
        rcases Finset.mem_union.mp h1 with h1a | h1b
        · obtain ⟨uC, _, huq⟩ := Finset.mem_map.mp h1a
          exact uC.2 (by rw [show uC.1 = O.q from huq]; simp [E0])
        · split_ifs at h1b with ht'
          · exact O.hpq (Finset.mem_singleton.mp h1b).symm
          · simp at h1b
      · simp at h2
    rw [hsplit, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1, Finset.card_map]
    split_ifs <;> simp
  · intro w0
    let K := doubleDiamond F_core tC sC
    cases w0 with
    | inr i =>
      right; fin_cases i
      · exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable (by simp [attachZ])
      · exact SimpleGraph.Adj.reachable (by simp [attachZ])
      · exact (SimpleGraph.Adj.reachable (show K.Adj (Sum.inr 3) (Sum.inr 1) by simp [K, attachZ])).trans
          (SimpleGraph.Adj.reachable (by simp [K, attachZ]))
    | inl w1 =>
      cases w1 with
      | inr i =>
        left; fin_cases i
        · exact SimpleGraph.Reachable.refl _
        · exact SimpleGraph.Adj.reachable (by simp [attachZ])
        · exact SimpleGraph.Adj.reachable (by simp [attachZ])
        · exact (SimpleGraph.Adj.reachable (show K.Adj (Sum.inl (Sum.inr 3)) (Sum.inl (Sum.inr 1)) by simp [K, attachZ])).trans
            (SimpleGraph.Adj.reachable (by simp [K, attachZ]))
      | inl z0 =>
        have hFconn : F.Connected := (maxCut_connected_iff hmax).mp hconnH
        obtain ⟨wk⟩ := hFconn.preconnected z0.1 O.p
        have hcore_reach : ∀ {a0 b0 : {a : V | a ≠ v}} (ha0 : a0 ∉ E0), b0 ∈ E0 → F.Walk a0 b0 →
            F_core.Reachable ⟨a0, ha0⟩ tC ∨ F_core.Reachable ⟨a0, ha0⟩ sC := by
          intro a0 b0 ha0 hb0 wk'
          induction wk' with
          | nil => exact (ha0 hb0).elim
          | @cons x0 y0 _ hxy' _ ih =>
            by_cases hy0 : y0 ∈ E0
            · rcases mem_E0_iff.mp hy0 with hyHex | rfl | rfl
              · exact (hno_edge_to_Hex x0 ha0 y0 hyHex hxy').elim
              · left
                have hxt : x0 = O.t := by
                  have hm : x0 ∈ F.neighborFinset O.p := (SimpleGraph.mem_neighborFinset _ _ _).mpr (F.symm.symm _ _ hxy')
                  rw [hnb_p] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                  rcases hm with h1 | h1; exact (ha0 (by rw [h1]; simp [E0])).elim; exact h1
                rw [show (⟨x0, ha0⟩ : CoreVert) = tC from Subtype.ext hxt]
              · right
                have hxs : x0 = O.s := by
                  have hm : x0 ∈ F.neighborFinset O.q := (SimpleGraph.mem_neighborFinset _ _ _).mpr (F.symm.symm _ _ hxy')
                  rw [hnb_q] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                  rcases hm with h1 | h1; exact (ha0 (by rw [h1]; simp [E0])).elim; exact h1
                rw [show (⟨x0, ha0⟩ : CoreVert) = sC from Subtype.ext hxs]
            · rcases ih hy0 hb0 with h1 | h2
              · exact Or.inl ((SimpleGraph.Adj.reachable (show F_core.Adj ⟨x0, ha0⟩ ⟨y0, hy0⟩ from hxy')).trans h1)
              · exact Or.inr ((SimpleGraph.Adj.reachable (show F_core.Adj ⟨x0, ha0⟩ ⟨y0, hy0⟩ from hxy')).trans h2)
        have hlift : ∀ {c1 c2 : CoreVert}, F_core.Reachable c1 c2 → K.Reachable (Sum.inl (Sum.inl c1)) (Sum.inl (Sum.inl c2)) := by
          intro c1 c2 ⟨w'⟩; induction w' with
          | nil => exact SimpleGraph.Reachable.refl _
          | cons h _ ih => exact (SimpleGraph.Adj.reachable (show K.Adj (Sum.inl (Sum.inl _)) (Sum.inl (Sum.inl _)) from h)).trans ih
        rcases hcore_reach z0.2 (by simp [E0]) wk with ht | hs
        · exact Or.inl ((hlift ht).trans (SimpleGraph.Adj.reachable (by simp [K, attachZ])))
        · exact Or.inr ((hlift hs).trans (SimpleGraph.Adj.reachable (by simp [K, attachZ])))

/-- Abstract double-diamond core domination bound on any graph `F0 : SimpleGraph W` of order
`4*m - 1` (`1 ≤ m`) with a degree-2 triple `X - lam - Y` whose exterior neighbors `A, B` satisfy
the double-diamond quotient hypotheses. -/
private lemma doubleDiamond_quotient_core_dom_abstract
    (hHY : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      H.Connected → (∀ v : Fin n, 2 ≤ H.degree v) → (∃ v : Fin n, 3 ≤ H.degree v) →
      (∀ C₁ C₂ : (lowSubgraph H).ConnectedComponent,
        4 ≤ (lowCompVerts H C₁).card → 4 ≤ (lowCompVerts H C₂).card → C₁ = C₂) →
      2 * totalDominationNumber H ≤ n + hyChargedCount H)
    {W : Type*} [Fintype W] [DecidableEq W]
    {F0 : SimpleGraph W} [DecidableRel F0.Adj] {t s X lam Y A B : W} {m : ℕ}
    (hm : 1 ≤ m) (hcard : Fintype.card W = 4 * m - 1)
    (hXlam : F0.Adj X lam) (hlamY : F0.Adj lam Y) (hXA : F0.Adj X A) (hYB : F0.Adj Y B)
    (hXY : X ≠ Y) (hAl : A ≠ lam) (hBl : B ≠ lam) (hAB : A ≠ B)
    (hAt : A ≠ t) (hAs : A ≠ s) (hBt : B ≠ t) (hBs : B ≠ s)
    (hnoAB : ¬ F0.Adj A B) (hAnotY : ¬ F0.Adj A Y) (hBnotX : ¬ F0.Adj B X)
    (hAl_adj : ¬ F0.Adj A lam) (hBl_adj : ¬ F0.Adj B lam)
    (hAY : A ≠ Y) (hXB : X ≠ B)
    (hdeg_min : ∀ z : W, 2 ≤ F0.degree z + (if z = t then 1 else 0) + (if z = s then 1 else 0))
    (hXdeg : F0.degree X + (if X = t then 1 else 0) + (if X = s then 1 else 0) = 2)
    (hlamdeg : F0.degree lam + (if lam = t then 1 else 0) + (if lam = s then 1 else 0) = 2)
    (hYdeg : F0.degree Y + (if Y = t then 1 else 0) + (if Y = s then 1 else 0) = 2)
    (hAdeg : F0.degree A + (if A = t then 1 else 0) + (if A = s then 1 else 0) = 3)
    (hBdeg : F0.degree B + (if B = t then 1 else 0) + (if B = s then 1 else 0) = 3)
    (hcommon_high : ∀ z : W, F0.Adj A z → F0.Adj B z →
      F0.degree z + (if z = t then 1 else 0) + (if z = s then 1 else 0) = 3)
    (hcommon_uniq : ∀ z1 z2 : W, F0.Adj A z1 → F0.Adj B z1 → F0.Adj A z2 → F0.Adj B z2 → z1 = z2)
    (hcommon_third : ∀ u h : W, F0.Adj A u → F0.Adj B u → F0.Adj u h → h ≠ A → h ≠ B →
      F0.degree h + (if h = t then 1 else 0) + (if h = s then 1 else 0) = 3 ∧ ¬ F0.Adj h A)
    (hcore_nolow : ∀ z u1 u2 : W, z ≠ lam → u1 ≠ lam → u2 ≠ lam → u1 ≠ u2 →
      F0.Adj z u1 → F0.Adj z u2 →
      F0.degree z + (if z = t then 1 else 0) + (if z = s then 1 else 0) = 2 →
      F0.degree u1 + (if u1 = t then 1 else 0) + (if u1 = s then 1 else 0) = 2 →
      F0.degree u2 + (if u2 = t then 1 else 0) + (if u2 = s then 1 else 0) = 2 → False)
    (hreach_diam : ∀ w0 : (W ⊕ Fin 4) ⊕ Fin 4,
      (doubleDiamond F0 t s).Reachable w0 (Sum.inl (Sum.inr 0)) ∨
      (doubleDiamond F0 t s).Reachable w0 (Sum.inr 0)) :
    ∃ D_core : Finset W, D_core.card ≤ 2 * m - 1 ∧
      ∀ z : W, z ≠ t → z ≠ s → ∃ d ∈ D_core, F0.Adj d z := by
  classical
  let K := doubleDiamond F0 t s
  let eC : W → (W ⊕ Fin 4) ⊕ Fin 4 := fun z => Sum.inl (Sum.inl z)
  let X_K := eC X; let lam_K := eC lam; let Y_K := eC Y; let A_K := eC A; let B_K := eC B
  have heC_inj : Function.Injective eC := fun _ _ h => Sum.inl.inj (Sum.inl.inj h)
  obtain ⟨hK_core, hK_in0_raw, hK_in1_raw, hK_in2_raw, hK_in3_raw,
    hK_out0_raw, hK_out1_raw, hK_out2_raw, hK_out3_raw⟩ := doubleDiamond_degrees F0 t s
  have hK_in0 : K.degree (Sum.inl (Sum.inr 0)) = 3 := hK_in0_raw
  have hK_in1 : K.degree (Sum.inl (Sum.inr 1)) = 3 := hK_in1_raw
  have hK_in2 : K.degree (Sum.inl (Sum.inr 2)) = 3 := hK_in2_raw
  have hK_in3 : K.degree (Sum.inl (Sum.inr 3)) = 2 := hK_in3_raw
  have hK_out0 : K.degree (Sum.inr 0) = 3 := hK_out0_raw
  have hK_out1 : K.degree (Sum.inr 1) = 3 := hK_out1_raw
  have hK_out2 : K.degree (Sum.inr 2) = 3 := hK_out2_raw
  have hK_out3 : K.degree (Sum.inr 3) = 2 := hK_out3_raw
  have hK_Xlam : K.Adj X_K lam_K := hXlam
  have hK_lamY : K.Adj lam_K Y_K := hlamY
  have hK_XA : K.Adj X_K A_K := hXA
  have hK_YB : K.Adj Y_K B_K := hYB
  have hK_A_not : A_K ∉ ({X_K, lam_K, Y_K, B_K} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => F0.ne_of_adj hXA (heC_inj h).symm, fun h => hAl (heC_inj h),
      fun h => hAY (heC_inj h), fun h => hAB (heC_inj h)⟩
  have hK_nb_X : K.neighborFinset X_K = {lam_K, A_K} :=
    neighborFinset_eq_pair_of_deg_two ((hK_core X).trans hXdeg)
      (fun h => hAl (heC_inj h).symm) hK_Xlam hK_XA
  have hK_nb_lam : K.neighborFinset lam_K = {X_K, Y_K} :=
    neighborFinset_eq_pair_of_deg_two ((hK_core lam).trans hlamdeg)
      (fun h => hXY (heC_inj h)) (K.symm.symm _ _ hK_Xlam) hK_lamY
  have hK_nb_Y : K.neighborFinset Y_K = {lam_K, B_K} :=
    neighborFinset_eq_pair_of_deg_two ((hK_core Y).trans hYdeg)
      (fun h => hBl (heC_inj h).symm) (K.symm.symm _ _ hK_lamY) hK_YB
  let Kstar := tripleQuotientGraph K X_K lam_K Y_K A_K B_K
  have hK_AB_not_diam : ∀ u, (K.Adj A_K u ∨ K.Adj B_K u) → ∃ z : W, u = eC z := by
    intro u hu
    cases u with
    | inr i =>
      rcases hu with h | h
      · exact (hAs (Sum.inl.inj (Finset.mem_singleton.mp h.1))).elim
      · exact (hBs (Sum.inl.inj (Finset.mem_singleton.mp h.1))).elim
    | inl u1 =>
      cases u1 with
      | inl z => exact ⟨z, rfl⟩
      | inr i =>
        rcases hu with h | h
        · exact (hAt (Finset.mem_singleton.mp h.1)).elim
        · exact (hBt (Finset.mem_singleton.mp h.1)).elim
  have hqK_ge3 : ∀ qK : {w // w ∉ ({X_K, lam_K, Y_K, B_K} : Finset _)}, qK.1 = A_K → 3 ≤ Kstar.degree qK := by
    intro qK hqKA
    let SA := (K.neighborFinset A_K).erase X_K
    let SB := (K.neighborFinset B_K).erase Y_K
    have hge : (SA ∪ SB).card ≤ Kstar.degree qK := tripleQuotientGraph_deg_merged_ge
      (K := K) (X := X_K) (lam := lam_K) (Y := Y_K) (A := A_K) (B := B_K)
      hnoAB hAnotY hBnotX hAl_adj hBl_adj qK hqKA
    have hSA : SA.card = 2 := by
      rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr (K.symm.symm _ _ hK_XA)),
        SimpleGraph.card_neighborFinset_eq_degree, hK_core A, hAdeg]
    have hSB : SB.card = 2 := by
      rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr (K.symm.symm _ _ hK_YB)),
        SimpleGraph.card_neighborFinset_eq_degree, hK_core B, hBdeg]
    have hinter : (SA ∩ SB).card ≤ 1 := by
      rw [Finset.card_le_one]; intro u1 hu1 u2 hu2
      have h1A : K.Adj A_K u1 := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase (Finset.mem_inter.mp hu1).1)
      have h1B : K.Adj B_K u1 := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase (Finset.mem_inter.mp hu1).2)
      have h2A : K.Adj A_K u2 := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase (Finset.mem_inter.mp hu2).1)
      have h2B : K.Adj B_K u2 := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase (Finset.mem_inter.mp hu2).2)
      obtain ⟨z1, rfl⟩ := hK_AB_not_diam u1 (Or.inl h1A)
      obtain ⟨z2, rfl⟩ := hK_AB_not_diam u2 (Or.inl h2A)
      exact congrArg eC (hcommon_uniq z1 z2 h1A h1B h2A h2B)
    have hcu := Finset.card_union_add_card_inter SA SB; omega
  have hKstar_deg_ne : ∀ u : {w // w ∉ ({X_K, lam_K, Y_K, B_K} : Finset _)}, u.1 ≠ A_K →
      Kstar.degree u = K.degree u.1 - (if K.Adj u.1 A_K ∧ K.Adj u.1 B_K then 1 else 0) :=
    tripleQuotientGraph_deg_ne hK_nb_X hK_nb_lam hK_nb_Y hK_A_not
  have hKstar_min : ∀ u, 2 ≤ Kstar.degree u := by
    intro u
    by_cases huA : u.1 = A_K
    · have := hqK_ge3 u huA; omega
    · rw [hKstar_deg_ne u huA]
      by_cases hboth : K.Adj u.1 A_K ∧ K.Adj u.1 B_K
      · rw [if_pos hboth]
        obtain ⟨z, hz⟩ := hK_AB_not_diam u.1 (Or.inl (K.symm.symm _ _ hboth.1))
        have hAu : F0.Adj A z := by rw [hz] at hboth; exact F0.symm.symm _ _ hboth.1
        have hBu : F0.Adj B z := by rw [hz] at hboth; exact F0.symm.symm _ _ hboth.2
        rw [hz, hK_core z, hcommon_high z hAu hBu]
      · rw [if_neg hboth, Nat.sub_zero]
        cases hu1 : u.1 with
        | inr i => fin_cases i <;> [change 2 ≤ K.degree (Sum.inr 0); change 2 ≤ K.degree (Sum.inr 1); change 2 ≤ K.degree (Sum.inr 2); change 2 ≤ K.degree (Sum.inr 3)] <;> omega
        | inl x1 =>
          cases x1 with
          | inl z => rw [hK_core z]; exact hdeg_min z
          | inr i => fin_cases i <;> [change 2 ≤ K.degree (Sum.inl (Sum.inr 0)); change 2 ≤ K.degree (Sum.inl (Sum.inr 1)); change 2 ≤ K.degree (Sum.inl (Sum.inr 2)); change 2 ≤ K.degree (Sum.inl (Sum.inr 3))] <;> omega
  have hnolow : ∀ z, Kstar.degree z = 2 → ∀ u1 u2, Kstar.Adj z u1 → Kstar.Adj z u2 →
      Kstar.degree u1 = 2 → Kstar.degree u2 = 2 → u1 = u2 :=
    doubleDiamond_quotient_nolow hAt hAs hBt hBs hK_nb_X hK_nb_lam hK_nb_Y hK_A_not hqK_ge3 hcommon_third hcore_nolow
  have hcomp_hi : ∀ C : Kstar.ConnectedComponent, ∃ u ∈ C.supp, 3 ≤ Kstar.degree u := by
    intro C
    obtain ⟨u0, hu0⟩ := C.exists_rep
    have hin0_not : (Sum.inl (Sum.inr 0) : (W ⊕ Fin 4) ⊕ Fin 4) ∉ ({X_K, lam_K, Y_K, B_K} : Finset _) := by simp [X_K, lam_K, Y_K, B_K, eC]
    have hout0_not : (Sum.inr 0 : (W ⊕ Fin 4) ⊕ Fin 4) ∉ ({X_K, lam_K, Y_K, B_K} : Finset _) := by simp [X_K, lam_K, Y_K, B_K, eC]
    have hin0_deg : Kstar.degree ⟨Sum.inl (Sum.inr 0), hin0_not⟩ = 3 := by
      rw [hKstar_deg_ne ⟨Sum.inl (Sum.inr 0), hin0_not⟩ (by simp [A_K, eC]),
        if_neg (fun h => hAt (Finset.mem_singleton.mp h.1.1)), Nat.sub_zero, hK_in0]
    have hout0_deg : Kstar.degree ⟨Sum.inr 0, hout0_not⟩ = 3 := by
      rw [hKstar_deg_ne ⟨Sum.inr 0, hout0_not⟩ (by simp [A_K, eC]),
        if_neg (fun h => hAs (Sum.inl.inj (Finset.mem_singleton.mp h.1.1))), Nat.sub_zero, hK_out0]
    rcases hreach_diam u0.1 with hreach | hreach
    · obtain ⟨wk⟩ := hreach
      have hr := tripleQuotientGraph_walk_reachable hK_nb_X hK_nb_lam hK_nb_Y hK_A_not wk
      rw [dif_neg u0.2, dif_neg hin0_not] at hr
      refine ⟨⟨Sum.inl (Sum.inr 0), hin0_not⟩, ?_, by rw [hin0_deg]⟩
      change Kstar.connectedComponentMk _ = C
      rw [← hu0]; exact SimpleGraph.ConnectedComponent.sound hr.symm
    · obtain ⟨wk⟩ := hreach
      have hr := tripleQuotientGraph_walk_reachable hK_nb_X hK_nb_lam hK_nb_Y hK_A_not wk
      rw [dif_neg u0.2, dif_neg hout0_not] at hr
      refine ⟨⟨Sum.inr 0, hout0_not⟩, ?_, by rw [hout0_deg]⟩
      change Kstar.connectedComponentMk _ = C
      rw [← hu0]; exact SimpleGraph.ConnectedComponent.sound hr.symm
  have hcard_Kstar : Fintype.card {w // w ∉ ({X_K, lam_K, Y_K, B_K} : Finset _)} = 4 * m + 3 := by
    have hsub4 : ({X_K, lam_K, Y_K, B_K} : Finset _).card = 4 := by
      have hXl : X_K ≠ lam_K := fun h => F0.ne_of_adj hXlam (heC_inj h)
      have hXY' : X_K ≠ Y_K := fun h => hXY (heC_inj h)
      have hXB' : X_K ≠ B_K := fun h => hXB (heC_inj h)
      have hlY : lam_K ≠ Y_K := fun h => F0.ne_of_adj hlamY (heC_inj h)
      have hlB : lam_K ≠ B_K := fun h => hBl (heC_inj h).symm
      have hYB' : Y_K ≠ B_K := fun h => F0.ne_of_adj hYB (heC_inj h)
      rw [Finset.card_insert_of_notMem (by simp [hXl, hXY', hXB']),
        Finset.card_insert_of_notMem (by simp [hlY, hlB]),
        Finset.card_pair hYB']
    have hcomp : Fintype.card {w // w ∉ ({X_K, lam_K, Y_K, B_K} : Finset _)} =
        (Finset.univ \ ({X_K, lam_K, Y_K, B_K} : Finset _)).card := by
      rw [Fintype.card_subtype]; congr 1; ext z; simp
    rw [hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hsub4,
      Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, hcard]; omega
  have hhy : 2 * totalDominationNumber Kstar ≤ Fintype.card {w // w ∉ ({X_K, lam_K, Y_K, B_K} : Finset _)} :=
    hy_bound_components_no_low_triple hHY hKstar_min hcomp_hi hnolow
  rw [hcard_Kstar] at hhy
  obtain ⟨Dstar, hDstar_card, hDstar⟩ := exists_totalDominationNumber_card_eq (G := Kstar)
    (hasNoIsolated_of_two_le_degree hKstar_min)
  obtain ⟨DK, hDK, hDK_card⟩ := nonbip_triple_quotient_lift hK_Xlam hK_lamY hK_XA hK_YB hK_A_not hDstar
  obtain ⟨hge_out, hge_in⟩ := doubleDiamond_tds_bounds hDK
  let Zin : Finset ((W ⊕ Fin 4) ⊕ Fin 4) :=
    {Sum.inl (Sum.inr 0), Sum.inl (Sum.inr 1), Sum.inl (Sum.inr 2), Sum.inl (Sum.inr 3)}
  let D_core : Finset W := Finset.univ.filter fun z => eC z ∈ DK
  have hD_core_card : D_core.card ≤ 2 * m - 1 := by
    let P1 := D_core.map ⟨eC, heC_inj⟩
    let P2 := DK ∩ Zin
    let P3 := DK.filter fun u => u.isRight = true
    have hd12 : Disjoint P1 P2 := by
      rw [Finset.disjoint_left]; intro u h1 h2
      obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp h1
      have := (Finset.mem_inter.mp h2).2; simp [Zin, eC] at this
    have hd12_3 : Disjoint (P1 ∪ P2) P3 := by
      rw [Finset.disjoint_left]; intro u h1 h2
      have hr := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with h1a | h1b
      · obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp h1a; simp [eC] at hr
      · have := (Finset.mem_inter.mp h1b).2; simp only [Zin, Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl | rfl <;> simp at hr
    have hsubDK : P1 ∪ P2 ∪ P3 ⊆ DK := by
      intro u hu; rcases Finset.mem_union.mp hu with hu12 | hu3
      · rcases Finset.mem_union.mp hu12 with hu1 | hu2
        · obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hu1; exact (Finset.mem_filter.mp hz).2
        · exact (Finset.mem_inter.mp hu2).1
      · exact (Finset.mem_filter.mp hu3).1
    have hle := Finset.card_le_card hsubDK
    rw [Finset.card_union_of_disjoint hd12_3, Finset.card_union_of_disjoint hd12, Finset.card_map] at hle
    have hP2 : 2 ≤ P2.card := hge_in
    have hP3 : 2 ≤ P3.card := hge_out
    omega
  refine ⟨D_core, hD_core_card, fun z hzt hzs => ?_⟩
  obtain ⟨u, huDK, huz⟩ := hDK (eC z)
  cases u with
  | inr _ => exact (hzs (Sum.inl.inj (Finset.mem_singleton.mp huz.1))).elim
  | inl x1 =>
    cases x1 with
    | inr _ => exact (hzt (Finset.mem_singleton.mp huz.1)).elim
    | inl d => exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ d, huDK⟩, huz⟩

/-- Double-diamond core domination bound: produces `D_core ⊆ Core` of size `≤ 2*(k-2) - 1`
dominating every core vertex except possibly `O.t` and `O.s`. -/
private lemma antipodal_double_diamond_core_dom
    (hHY : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      H.Connected → (∀ v : Fin n, 2 ≤ H.degree v) → (∃ v : Fin n, 3 ≤ H.degree v) →
      (∀ C₁ C₂ : (lowSubgraph H).ConnectedComponent,
        4 ≤ (lowCompVerts H C₁).card → 4 ≤ (lowCompVerts H C₂).card → C₁ = C₂) →
      2 * totalDominationNumber H ≤ n + hyChargedCount H)
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (htfG : G.CliqueFree 3) (hcubicG : G.IsRegularOfDegree 3)
    (htight : 4 * k12IsolationNumber G = Fintype.card V)
    (v : V)
    (hconnH : (G.induce {x : V | x ≠ v}).Connected)
    (hnoleaf : ∀ c' : {x : V | x ≠ v} → Bool,
      IsMaxCut (G.induce {x : V | x ≠ v}) c' →
      ∀ x, 2 ≤ (crossingGraph (G.induce {x : V | x ≠ v}) c').degree x)
    {c : {x : V | x ≠ v} → Bool} (hmax : IsMaxCut (G.induce {x : V | x ≠ v}) c)
    {x r y a b w : {x : V | x ≠ v}}
    (hmid : IsMiddleTriple (G.induce {x : V | x ≠ v}) c x r y)
    (hxa : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj x a) (har : a ≠ r)
    (hyb : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj y b) (hbr : b ≠ r)
    (hwH : (G.induce {x : V | x ≠ v}).degree w = 2) (hwr : w ≠ r)
    (hwa : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj w a)
    (hwb : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj w b)
    (O : AntipodalOneVertexData G v c x r y a b w)
    (CE : AntipodalCoreExtData G v c x r y a b w O) :
    ∃ D_core : Finset {z : {a : V | a ≠ v} // z ∉ ({r, x, a, w, b, y, O.p, O.q} : Finset {a : V | a ≠ v})},
      D_core.card ≤ 2 * (k12IsolationNumber G - 2) - 1 ∧
      ∀ z : {z : {a : V | a ≠ v} // z ∉ ({r, x, a, w, b, y, O.p, O.q} : Finset {a : V | a ≠ v})},
        z.1 ≠ O.t → z.1 ≠ O.s → ∃ d ∈ D_core,
        (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj d.1 z.1 := by
  classical
  set H := G.induce {x : V | x ≠ v}
  set F := crossingGraph H c
  set Hex : Finset {x : V | x ≠ v} := {r, x, a, w, b, y}
  set E0 : Finset {x : V | x ≠ v} := {r, x, a, w, b, y, O.p, O.q}
  have htf : H.CliqueFree 3 := induce_ne_cliqueFree_three htfG v
  have hdeg : ∀ z, H.degree z = 2 ∨ H.degree z = 3 := induce_ne_degree_two_or_three hcubicG v
  have hports : ∀ p1 p2, H.degree p1 = 2 → H.degree p2 = 2 → ¬ H.Adj p1 p2 :=
    induce_ne_ports_indep htfG hcubicG v
  have ⟨hXY, hlamH, _, _, hXF, hlamF, hYF, hXlam, hlamY⟩ := O.hmid_lam
  have hE0_card : E0.card = 8 := by
    have heq : E0 = insert O.p (insert O.q Hex) := by
      ext z
      rw [show (z ∈ E0) ↔ (z ∈ Hex ∨ z = O.p ∨ z = O.q) from mem_E0_iff]
      simp only [Finset.mem_insert]
      constructor
      · rintro (h | h | h); exact Or.inr (Or.inr h); exact Or.inl h; exact Or.inr (Or.inl h)
      · rintro (h | h | h); exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact Or.inl h
    have hp_not_qHex : O.p ∉ insert O.q Hex := by
      rw [Finset.mem_insert]; rintro (h | h); exact O.hpq h; exact O.hp_not h
    rw [heq, Finset.card_insert_of_notMem hp_not_qHex, Finset.card_insert_of_notMem O.hq_not, O.hHex6]
  set CoreVert := {z : {a : V | a ≠ v} // z ∉ E0}
  have hcard_core : Fintype.card CoreVert = 4 * (k12IsolationNumber G - 2) - 1 := by
    have hHcard : Fintype.card {a : V | a ≠ v} = 4 * k12IsolationNumber G - 1 := by
      have h1 := induce_ne_card v; omega
    have hcomp : Fintype.card CoreVert = (Finset.univ \ E0).card := by
      rw [Fintype.card_subtype]; congr 1; ext z; simp
    rw [hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ E0), Finset.card_univ, hHcard, hE0_card]
    have hk3 := O.hk3; omega
  have hX_E0 : O.X ∉ E0 := fun h => by
    rcases mem_E0_iff.mp h with h1 | h1 | h1; exact O.hX_not h1; exact O.hX_ne_p h1; exact O.hX_ne_q h1
  have hY_E0 : O.Y ∉ E0 := fun h => by
    rcases mem_E0_iff.mp h with h1 | h1 | h1; exact O.hY_not h1; exact O.hY_ne_p h1; exact O.hY_ne_q h1
  have hlam_E0 : O.lam ∉ E0 := fun h => by
    rcases mem_E0_iff.mp h with h1 | h1 | h1; exact O.hlam_not h1; exact O.hlam_ne_p h1; exact O.hlam_ne_q h1
  let F_core : SimpleGraph CoreVert := F.induce {z | z ∉ E0}
  let tC : CoreVert := ⟨O.t, CE.ht_not⟩
  let sC : CoreVert := ⟨O.s, CE.hs_not⟩
  let XC : CoreVert := ⟨O.X, hX_E0⟩
  let lamC : CoreVert := ⟨O.lam, hlam_E0⟩
  let YC : CoreVert := ⟨O.Y, hY_E0⟩
  let AC : CoreVert := ⟨CE.A, CE.hA_not⟩
  let BC : CoreVert := ⟨CE.B, CE.hB_not⟩
  obtain ⟨hF_core_deg, hreach_diam⟩ := antipodal_core_deg_and_reach htfG hcubicG v hconnH hnoleaf
    hmax hmid hxa har hyb hbr hwH hwa hwb O CE
  have hcAl : c CE.A = c O.lam := bool_eq_of_ne_ne CE.hXA.2.symm hXlam.2
  have hcBl : c CE.B = c O.lam := bool_eq_of_ne_ne CE.hYB.2.symm hlamY.2.symm
  have hcXY : c O.X = c O.Y := bool_eq_of_ne_ne hXlam.2 hlamY.2
  have hnbX : F.neighborFinset O.X = {O.lam, CE.A} := neighborFinset_eq_pair_of_deg_two hXF CE.hAl.symm hXlam CE.hXA
  have hnbY : F.neighborFinset O.Y = {O.lam, CE.B} :=
    neighborFinset_eq_pair_of_deg_two hYF CE.hBl.symm (F.symm.symm _ _ hlamY) CE.hYB
  obtain ⟨D_core, hD_card, hD_cov⟩ := doubleDiamond_quotient_core_dom_abstract hHY
    (F0 := F_core) (t := tC) (s := sC) (X := XC) (lam := lamC) (Y := YC) (A := AC) (B := BC)
    (m := k12IsolationNumber G - 2) (by have := O.hk3; omega) hcard_core
    hXlam hlamY CE.hXA CE.hYB
    (fun h => hXY (congrArg Subtype.val h)) (fun h => CE.hAl (congrArg Subtype.val h))
    (fun h => CE.hBl (congrArg Subtype.val h)) (fun h => CE.hAB (congrArg Subtype.val h))
    (fun h => CE.hAt (congrArg Subtype.val h)) (fun h => CE.hAs (congrArg Subtype.val h))
    (fun h => CE.hBt (congrArg Subtype.val h)) (fun h => CE.hBs (congrArg Subtype.val h))
    (fun h => h.2 (hcAl.trans hcBl.symm))
    (fun h => by
      have hm : CE.A ∈ F.neighborFinset O.Y := (SimpleGraph.mem_neighborFinset _ _ _).mpr (F.symm.symm _ _ h)
      rw [hnbY] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h1; exact CE.hAl h1; exact CE.hAB h1)
    (fun h => by
      have hm : CE.B ∈ F.neighborFinset O.X := (SimpleGraph.mem_neighborFinset _ _ _).mpr (F.symm.symm _ _ h)
      rw [hnbX] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h1; exact CE.hBl h1; exact CE.hAB h1.symm)
    (fun h => h.2 hcAl) (fun h => h.2 hcBl)
    (fun h => hXlam.2 (hcXY.trans (by have hAY : CE.A = O.Y := congrArg Subtype.val h; rw [← hAY]; exact hcAl)))
    (fun h => hXlam.2 (by have hXB : O.X = CE.B := congrArg Subtype.val h; rw [hXB]; exact hcBl))
    (fun z => by rw [hF_core_deg z]; exact hnoleaf c hmax z.1)
    ((hF_core_deg XC).trans hXF) ((hF_core_deg lamC).trans hlamF) ((hF_core_deg YC).trans hYF)
    ((hF_core_deg AC).trans CE.hAF3) ((hF_core_deg BC).trans CE.hBF3)
    (fun z hAz hBz => (hF_core_deg z).trans (CE.hcommon_high z.1 hAz hBz).2.2)
    (fun z1 z2 h1A h1B h2A h2B => Subtype.ext (CE.hcommon_uniq z1.1 z2.1 h1A h1B h2A h2B))
    (fun u h hAu hBu huh hhA hhB =>
      ⟨(hF_core_deg h).trans (CE.hcommon_third_high u.1 h.1 hAu hBu huh
        (fun e => hhA (Subtype.ext e)) (fun e => hhB (Subtype.ext e)) h.2),
       fun hhA_adj => hhA_adj.2 (bool_eq_of_ne_ne huh.2.symm hAu.2.symm)⟩)
    (fun z u1 u2 hz_l hu1_l hu2_l hu12 hzu1 hzu2 hz2 hu1_2 hu2_2 => by
      rw [hF_core_deg z] at hz2; rw [hF_core_deg u1] at hu1_2; rw [hF_core_deg u2] at hu2_2
      have htype := maxCut_noleaf_triple_type htf hdeg hports hnoleaf hmax
        (fun e => hu12 (Subtype.ext e)) (F.symm.symm _ _ hzu1) hzu2 hu1_2 hz2 hu2_2
      have hnot_port : ∀ m : CoreVert, m ≠ lamC → H.degree m.1 ≠ 2 := fun m hml h2 => by
        obtain ⟨p3, _, _, _, hp3_all⟩ := exists_unique_third_port hcubicG v hmid.2.1 hwH hwr.symm
        have hlam3 : O.lam = p3 := by
          rcases hp3_all O.lam hlamH with e | e | e
          · exact (O.hlam_r e).elim
          · exact (O.hlam_w e).elim
          · exact e
        rcases hp3_all m.1 h2 with e | e | e
        · exact m.2 (by rw [e]; simp [E0])
        · exact m.2 (by rw [e]; simp [E0])
        · exact hml (Subtype.ext (e.trans hlam3.symm))
      rcases htype with ⟨_, h2, _⟩ | ⟨h2, _, _⟩
      · exact hnot_port z hz_l h2
      · exact hnot_port u1 hu1_l h2)
    hreach_diam
  exact ⟨D_core, hD_card, fun z hzt hzs => hD_cov z (fun e => hzt (congrArg Subtype.val e)) (fun e => hzs (congrArg Subtype.val e))⟩

/-- Final isolation step for `prop:antipodal`: taking `{p, q}` together with the smaller color half
of `D_core` isolates `H` in size `≤ k - 1`. -/
private lemma antipodal_isolate_from_core_dom
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (htfG : G.CliqueFree 3) (hcubicG : G.IsRegularOfDegree 3) (v : V)
    (hnoleaf : ∀ c' : {x : V | x ≠ v} → Bool,
      IsMaxCut (G.induce {x : V | x ≠ v}) c' →
      ∀ x, 2 ≤ (crossingGraph (G.induce {x : V | x ≠ v}) c').degree x)
    (hge : k12IsolationNumber G ≤ k12IsolationNumber (G.induce {x : V | x ≠ v}))
    {c : {x : V | x ≠ v} → Bool} (hmax : IsMaxCut (G.induce {x : V | x ≠ v}) c)
    {x r y a b w : {x : V | x ≠ v}}
    (hmid : IsMiddleTriple (G.induce {x : V | x ≠ v}) c x r y)
    (hxa : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj x a) (har : a ≠ r)
    (hyb : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj y b) (hbr : b ≠ r)
    (hwH : (G.induce {x : V | x ≠ v}).degree w = 2)
    (hwa : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj w a)
    (hwb : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj w b)
    (O : AntipodalOneVertexData G v c x r y a b w)
    (D_core : Finset {z : {a : V | a ≠ v} // z ∉ ({r, x, a, w, b, y, O.p, O.q} : Finset {a : V | a ≠ v})})
    (hD_card : D_core.card ≤ 2 * (k12IsolationNumber G - 2) - 1)
    (hD_cov : ∀ z : {z : {a : V | a ≠ v} // z ∉ ({r, x, a, w, b, y, O.p, O.q} : Finset {a : V | a ≠ v})},
      z.1 ≠ O.t → z.1 ≠ O.s → ∃ d ∈ D_core,
      (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj d.1 z.1) : False := by
  classical
  set H := G.induce {x : V | x ≠ v}
  let E0 : Finset {x : V | x ≠ v} := {r, x, a, w, b, y, O.p, O.q}
  have htf : H.CliqueFree 3 := induce_ne_cliqueFree_three htfG v
  have hdeg : ∀ z, H.degree z = 2 ∨ H.degree z = 3 := induce_ne_degree_two_or_three hcubicG v
  have hsub : ∀ z, H.degree z ≤ 3 := induce_ne_subcubic hcubicG v
  have hports : ∀ p1 p2, H.degree p1 = 2 → H.degree p2 = 2 → ¬ H.Adj p1 p2 :=
    induce_ne_ports_indep htfG hcubicG v
  have ⟨hxy, hrH, _, _, _, _, _, hxr, hry⟩ := hmid
  have hab : a ≠ b := (middleTriple_ext_props htf hdeg hports hnoleaf hmax hmid hxa har hyb hbr).2.2.2.2.2.2.1
  let DW := D_core.filter (fun z => c z.1 = c x)
  let DB := D_core.filter (fun z => c z.1 = c r)
  have hpart : DW.card + DB.card = D_core.card := by
    have hdisj : Disjoint DW DB := by
      rw [Finset.disjoint_left]; intro z h1 h2
      exact hxr.2 ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [← Finset.card_union_of_disjoint hdisj]; congr 1; ext z
    simp only [Finset.mem_union, Finset.mem_filter, DW, DB]
    constructor
    · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
    · intro hz; rcases bool_eq_or_eq hxr.2 (a := c z.1) with h1 | h2
      · exact Or.inl ⟨hz, h1⟩
      · exact Or.inr ⟨hz, h2⟩
  have hE0_res_isolated : ∀ S : Finset {a : V | a ≠ v}, O.p ∈ S → O.q ∈ S →
      ∀ u, (u ∉ S ∧ ∀ s ∈ S, ¬ H.Adj s u) → u ∈ E0 →
      ∀ u1, (u1 ∉ S ∧ ∀ s ∈ S, ¬ H.Adj s u1) → ¬ H.Adj u u1 := by
    intro S hpS hqS u ⟨huS, hno⟩ huE0 u1 ⟨_, hno1⟩ huu1
    have hnb_r_H : H.neighborFinset r = {x, y} :=
      neighborFinset_eq_pair_of_deg_two hrH hxy (H.symm.symm _ _ hxr.1) hry.1
    have hnb_w_H : H.neighborFinset w = {a, b} :=
      neighborFinset_eq_pair_of_deg_two hwH hab hwa.1 hwb.1
    simp only [E0, Finset.mem_insert, Finset.mem_singleton] at huE0
    rcases huE0 with hu | hu | hu | hu | hu | hu | hu | hu
    · have hm : u1 ∈ H.neighborFinset r := (SimpleGraph.mem_neighborFinset _ _ _).mpr (hu ▸ huu1)
      rw [hnb_r_H] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact hno1 O.q hqS (H.symm.symm _ _ O.hxq.1)
      · exact hno1 O.p hpS (H.symm.symm _ _ O.hyp.1)
    · exact hno O.q hqS (by rw [hu]; exact H.symm.symm _ _ O.hxq.1)
    · exact hno O.p hpS (by rw [hu]; exact H.symm.symm _ _ O.hap.1)
    · have hm : u1 ∈ H.neighborFinset w := (SimpleGraph.mem_neighborFinset _ _ _).mpr (hu ▸ huu1)
      rw [hnb_w_H] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact hno1 O.p hpS (H.symm.symm _ _ O.hap.1)
      · exact hno1 O.q hqS (H.symm.symm _ _ O.hbq.1)
    · exact hno O.q hqS (by rw [hu]; exact H.symm.symm _ _ O.hbq.1)
    · exact hno O.p hpS (by rw [hu]; exact H.symm.symm _ _ O.hyp.1)
    · exact huS (hu ▸ hpS)
    · exact huS (hu ▸ hqS)
  have hc_xy : c x = c y := bool_eq_of_ne_ne hxr.2 hry.2
  have hc_px : c O.p = c x := O.hyp.2.symm.trans hc_xy.symm
  have hc_qx : c O.q = c x := O.hxq.2.symm
  have hc_tr : c O.t = c r := bool_eq_of_ne_ne O.hpt.2.symm (by rw [hc_px]; exact hxr.2)
  have hc_sr : c O.s = c r := bool_eq_of_ne_ne O.hqs.2.symm (by rw [hc_qx]; exact hxr.2)
  rcases le_or_gt DW.card (k12IsolationNumber G - 3) with hW_le | hW_gt
  · let S := insert O.p (insert O.q (DW.image Subtype.val))
    have hS_iso : IsK12IsolatingSet H S := by
      have hpS : O.p ∈ S := Finset.mem_insert_self O.p _
      have hqS : O.q ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self O.q _)
      have hcore_white : ∀ z, z ∉ E0 → (z ∉ S ∧ ∀ s ∈ S, ¬ H.Adj s z) → c z = c x := by
        intro z hzE0 ⟨_, hno⟩
        rcases bool_eq_or_eq hxr.2 (a := c z) with hzx | hzr
        · exact hzx
        · exfalso
          by_cases hzt : z = O.t
          · exact hno O.p hpS (hzt ▸ O.hpt.1)
          · by_cases hzs : z = O.s
            · exact hno O.q hqS (hzs ▸ O.hqs.1)
            · obtain ⟨d, hdCore, hdz⟩ := hD_cov ⟨z, hzE0⟩ hzt hzs
              have hcd : c d.1 = c x := bool_eq_of_ne_ne hdz.2 (by rw [hzr]; exact hxr.2.symm)
              have hdS : d.1 ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨hdCore, hcd⟩, rfl⟩))
              exact hno d.1 hdS hdz.1
      intro u hu u1 u2 h1 h2 hu1 hu2
      have huE0 : u ∉ E0 := fun h => hE0_res_isolated S hpS hqS u hu h u1 h1 hu1
      have hu1E0 : u1 ∉ E0 := fun h => hE0_res_isolated S hpS hqS u1 h1 h u hu (H.symm.symm _ _ hu1)
      have hu2E0 : u2 ∉ E0 := fun h => hE0_res_isolated S hpS hqS u2 h2 h u hu (H.symm.symm _ _ hu2)
      exact maxCut_noncrossing_matching hsub hmax
        ⟨hu1, (hcore_white u huE0 hu).trans (hcore_white u1 hu1E0 h1).symm⟩
        ⟨hu2, (hcore_white u huE0 hu).trans (hcore_white u2 hu2E0 h2).symm⟩
    have hleH := k12IsolationNumber_le hS_iso
    have hcS : S.card ≤ DW.card + 2 := by
      calc S.card ≤ (insert O.q (DW.image Subtype.val)).card + 1 := Finset.card_insert_le _ _
        _ ≤ (DW.image Subtype.val).card + 2 := by have := Finset.card_insert_le O.q (DW.image Subtype.val); omega
        _ ≤ DW.card + 2 := Nat.add_le_add_right Finset.card_image_le 2
    have hk3 := O.hk3; omega
  · have hB_le : DB.card ≤ k12IsolationNumber G - 3 := by have hk3 := O.hk3; omega
    let S := insert O.p (insert O.q (DB.image Subtype.val))
    have hS_iso : IsK12IsolatingSet H S := by
      have hpS : O.p ∈ S := Finset.mem_insert_self O.p _
      have hqS : O.q ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self O.q _)
      have hcore_black : ∀ z, z ∉ E0 → (z ∉ S ∧ ∀ s ∈ S, ¬ H.Adj s z) → c z = c r := by
        intro z hzE0 ⟨_, hno⟩
        rcases bool_eq_or_eq hxr.2 (a := c z) with hzx | hzr
        · exfalso
          have hzt : z ≠ O.t := fun h => hxr.2 (hzx.symm.trans (h ▸ hc_tr))
          have hzs : z ≠ O.s := fun h => hxr.2 (hzx.symm.trans (h ▸ hc_sr))
          obtain ⟨d, hdCore, hdz⟩ := hD_cov ⟨z, hzE0⟩ hzt hzs
          have hcd : c d.1 = c r := bool_eq_of_ne_ne hdz.2 (by rw [hzx]; exact hxr.2)
          have hdS : d.1 ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨hdCore, hcd⟩, rfl⟩))
          exact hno d.1 hdS hdz.1
        · exact hzr
      intro u hu u1 u2 h1 h2 hu1 hu2
      have huE0 : u ∉ E0 := fun h => hE0_res_isolated S hpS hqS u hu h u1 h1 hu1
      have hu1E0 : u1 ∉ E0 := fun h => hE0_res_isolated S hpS hqS u1 h1 h u hu (H.symm.symm _ _ hu1)
      have hu2E0 : u2 ∉ E0 := fun h => hE0_res_isolated S hpS hqS u2 h2 h u hu (H.symm.symm _ _ hu2)
      exact maxCut_noncrossing_matching hsub hmax
        ⟨hu1, (hcore_black u huE0 hu).trans (hcore_black u1 hu1E0 h1).symm⟩
        ⟨hu2, (hcore_black u huE0 hu).trans (hcore_black u2 hu2E0 h2).symm⟩
    have hleH := k12IsolationNumber_le hS_iso
    have hcS : S.card ≤ DB.card + 2 := by
      calc S.card ≤ (insert O.q (DB.image Subtype.val)).card + 1 := Finset.card_insert_le _ _
        _ ≤ (DB.image Subtype.val).card + 2 := by have := Finset.card_insert_le O.q (DB.image Subtype.val); omega
        _ ≤ DB.card + 2 := Nat.add_le_add_right Finset.card_image_le 2
    have hk3 := O.hk3; omega

end AntipodalDoubleDiamond

/-- **Proposition 5.1 (`prop:antipodal`, Antipodal Two-Port Crossing Hexagon):**
Under the standing leaf-free hypothesis on `H = G - v`, if some maximum cut `c` of `H` contains a
middle triple `x - r - y` with exterior crossing neighbors `a, b` and a second port `w ≠ r`
adjacent in `crossingGraph H c` to both `a` and `b`, then
`k12IsolationNumber H ≤ k12IsolationNumber G - 1`. -/
theorem antipodal_two_port_hexagon
    (hHY : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      H.Connected → (∀ v : Fin n, 2 ≤ H.degree v) → (∃ v : Fin n, 3 ≤ H.degree v) →
      (∀ C₁ C₂ : (lowSubgraph H).ConnectedComponent,
        4 ≤ (lowCompVerts H C₁).card → 4 ≤ (lowCompVerts H C₂).card → C₁ = C₂) →
      2 * totalDominationNumber H ≤ n + hyChargedCount H)
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (_hconnG : G.Connected) (htfG : G.CliqueFree 3) (hcubicG : G.IsRegularOfDegree 3)
    (htight : 4 * k12IsolationNumber G = Fintype.card V)
    (v : V)
    (hconnH : (G.induce {x : V | x ≠ v}).Connected)
    (hnoleaf : ∀ c' : {x : V | x ≠ v} → Bool,
      IsMaxCut (G.induce {x : V | x ≠ v}) c' →
      ∀ x, 2 ≤ (crossingGraph (G.induce {x : V | x ≠ v}) c').degree x)
    {c : {x : V | x ≠ v} → Bool} (hmax : IsMaxCut (G.induce {x : V | x ≠ v}) c)
    {x r y a b w : {x : V | x ≠ v}}
    (hmid : IsMiddleTriple (G.induce {x : V | x ≠ v}) c x r y)
    (hxa : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj x a) (har : a ≠ r)
    (hyb : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj y b) (hbr : b ≠ r)
    (hwH : (G.induce {x : V | x ≠ v}).degree w = 2) (hwr : w ≠ r)
    (hwa : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj w a)
    (hwb : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj w b) :
    k12IsolationNumber (G.induce {x : V | x ≠ v}) ≤ k12IsolationNumber G - 1 := by
  by_contra hlt
  have hk2 : 2 ≤ k12IsolationNumber G := two_le_k12IsolationNumber_of_tight htfG hcubicG htight v
  have hge : k12IsolationNumber G ≤ k12IsolationNumber (G.induce {x : V | x ≠ v}) := by omega
  have hab : a ≠ b :=
    (middleTriple_ext_props (induce_ne_cliqueFree_three htfG v)
      (induce_ne_degree_two_or_three hcubicG v) (induce_ne_ports_indep htfG hcubicG v)
      hnoleaf hmax hmid hxa har hyb hbr).2.2.2.2.2.2.1
  obtain ⟨O⟩ := antipodal_one_vertex_test hHY G htfG hcubicG htight v hconnH hnoleaf hge
    hmax hmid hxa har hyb hbr hab hwr hwH hwa hwb
  obtain ⟨CE⟩ := antipodal_core_ext_props hHY htfG hcubicG htight v hconnH hnoleaf hge
    hmax hmid hxa har hyb hbr hwH hwr hwa hwb O
  obtain ⟨D_core, hD_card, hD_cov⟩ := antipodal_double_diamond_core_dom hHY htfG hcubicG htight v
    hconnH hnoleaf hmax hmid hxa har hyb hbr hwH hwr hwa hwb O CE
  exact antipodal_isolate_from_core_dom htfG hcubicG v hnoleaf hge hmax hmid hxa har hyb hbr
    hwH hwa hwb O D_core hD_card hD_cov

/-! ## Section 5.2: Disjoint Exterior Pairs and No-Endport Consequence (`lem:disjoint-ext`) -/

section DisjointExtAndQuotients

private lemma switchCut_degree_in_add {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (c : W → Bool) (U : Finset W)
    {x : W} (hx : x ∈ U) :
    (crossingGraph H (switchCut c U)).degree x + ((crossingGraph H c).neighborFinset x \ U).card =
      (crossingGraph H c).degree x + ((noncrossingGraph H c).neighborFinset x \ U).card := by
  have h1 := switchCut_degree_in H c U hx
  have h2 := Finset.card_inter_add_card_sdiff ((crossingGraph H c).neighborFinset x) U
  rw [SimpleGraph.card_neighborFinset_eq_degree] at h2
  omega

private lemma switchCut_degree_out_add {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (c : W → Bool) (U : Finset W)
    {x : W} (hx : x ∉ U) :
    (crossingGraph H (switchCut c U)).degree x + ((crossingGraph H c).neighborFinset x ∩ U).card =
      (crossingGraph H c).degree x + ((noncrossingGraph H c).neighborFinset x ∩ U).card := by
  have h1 := switchCut_degree_out H c U hx
  have h2 := Finset.card_inter_add_card_sdiff ((crossingGraph H c).neighborFinset x) U
  rw [SimpleGraph.card_neighborFinset_eq_degree] at h2
  omega

/-- In a leaf-free maximum cut, the port center `r` of a middle triple `x - r - y` shares no
`H`-neighbor with any other port `w ≠ r`. -/
private lemma middleTriple_port_no_shared_neighbor {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {c : W → Bool}
    (htf : H.CliqueFree 3)
    (hdeg : ∀ z, H.degree z = 2 ∨ H.degree z = 3)
    (hports : ∀ p1 p2, H.degree p1 = 2 → H.degree p2 = 2 → ¬ H.Adj p1 p2)
    (hnoleaf : ∀ c' : W → Bool, IsMaxCut H c' → ∀ z, 2 ≤ (crossingGraph H c').degree z)
    (hmax : IsMaxCut H c)
    {x r y : W} (hmid : IsMiddleTriple H c x r y)
    {w : W} (hwH : H.degree w = 2) (hwr : w ≠ r) :
    ∀ u : W, ¬ (H.Adj r u ∧ H.Adj w u) := by
  have ⟨hxy, hrH, hxH, hyH, hxF, hrF, hyF, hxr, hry⟩ := hmid
  obtain ⟨a, hxa, har⟩ := exists_other_neighbor_of_deg_two (a := r) hxF
  obtain ⟨b, hyb, hbr⟩ := exists_other_neighbor_of_deg_two (a := r) hyF
  obtain ⟨_, _, haH, hbH, _, _, _, _, _, _, _⟩ :=
    middleTriple_ext_props htf hdeg hports hnoleaf hmax hmid hxa har hyb hbr
  obtain ⟨mx, hmx, hmxH, _, _⟩ := noleaf_low_ordinary_exists_mate hdeg (hnoleaf c hmax) hxH hxF
  obtain ⟨my, hmy, hmyH, _, _⟩ := noleaf_low_ordinary_exists_mate hdeg (hnoleaf c hmax) hyH hyF
  have hnbH_r : H.neighborFinset r = {x, y} :=
    neighborFinset_eq_pair_of_deg_two hrH hxy (H.symm.symm _ _ hxr.1) hry.1
  have hnbH_x : H.neighborFinset x = {r, a, mx} := by
    have hrmx : r ≠ mx := fun h => by rw [h] at hrH; omega
    have hamx : a ≠ mx := fun h => hxa.2 (hmx.2.trans (h ▸ rfl))
    exact neighborFinset_eq_triple_of_deg_three hxH har.symm hrmx hamx hxr.1 hxa.1 hmx.1
  have hnbH_y : H.neighborFinset y = {r, b, my} := by
    have hrmy : r ≠ my := fun h => by rw [h] at hrH; omega
    have hbmy : b ≠ my := fun h => hyb.2 (hmy.2.trans (h ▸ rfl))
    exact neighborFinset_eq_triple_of_deg_three hyH hbr.symm hrmy hbmy
      (H.symm.symm _ _ hry.1) hyb.1 hmy.1
  intro u ⟨hru, hwu⟩
  have hu_mem : u ∈ H.neighborFinset r := (SimpleGraph.mem_neighborFinset _ _ _).mpr hru
  rw [hnbH_r] at hu_mem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem
  rcases hu_mem with hux | huy
  · rw [hux] at hwu
    have hw_mem : w ∈ H.neighborFinset x := (SimpleGraph.mem_neighborFinset _ _ _).mpr (H.symm.symm _ _ hwu)
    rw [hnbH_x] at hw_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw_mem
    rcases hw_mem with hwr' | hwa' | hwmx'
    · exact hwr hwr'
    · rw [hwa'] at hwH; omega
    · rw [hwmx'] at hwH; omega
  · rw [huy] at hwu
    have hw_mem : w ∈ H.neighborFinset y := (SimpleGraph.mem_neighborFinset _ _ _).mpr (H.symm.symm _ _ hwu)
    rw [hnbH_y] at hw_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw_mem
    rcases hw_mem with hwr' | hwb' | hwmy'
    · exact hwr hwr'
    · rw [hwb'] at hwH; omega
    · rw [hwmy'] at hwH; omega

/-- Helper for `lem:disjoint-ext(a)`: if middle triples `x - r - y` and `X - R - Y` (`r ≠ R`) share
exterior crossing neighbor `a` (adjacent to `x` and `X`), then `y` is noncrossing-mated to `X`. -/
private lemma shared_ext_forces_cross_mate {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {c : W → Bool}
    (htf : H.CliqueFree 3)
    (hdeg : ∀ z, H.degree z = 2 ∨ H.degree z = 3)
    (hports : ∀ p1 p2, H.degree p1 = 2 → H.degree p2 = 2 → ¬ H.Adj p1 p2)
    (hnoleaf : ∀ c' : W → Bool, IsMaxCut H c' → ∀ z, 2 ≤ (crossingGraph H c').degree z)
    (hmax : IsMaxCut H c)
    {x r y X R Y a : W}
    (hmid1 : IsMiddleTriple H c x r y) (hmid2 : IsMiddleTriple H c X R Y) (hrR : r ≠ R)
    (hxa : (crossingGraph H c).Adj x a) (har : a ≠ r)
    (hXa : (crossingGraph H c).Adj X a) (haR : a ≠ R) :
    (noncrossingGraph H c).Adj y X := by
  let F := crossingGraph H c
  let N := noncrossingGraph H c
  have ⟨hxy, hrH, hxH, hyH, hxF, hrF, hyF, hxr, hry⟩ := hmid1
  have ⟨hXY, hRH, hXH, hYH, hXF, hRF, hYF, hXR, hRY⟩ := hmid2
  obtain ⟨b, hyb, hbr⟩ := exists_other_neighbor_of_deg_two (a := r) hyF
  obtain ⟨B, hYB, hBR⟩ := exists_other_neighbor_of_deg_two (a := R) hYF
  obtain ⟨haF3, _, haH, _, _, _, _, hcxy, hcar, _, hcxr⟩ :=
    middleTriple_ext_props htf hdeg hports hnoleaf hmax hmid1 hxa har hyb hbr
  obtain ⟨_, _, _, _, _, _, _, _, hcaR, _, hcXR⟩ :=
    middleTriple_ext_props htf hdeg hports hnoleaf hmax hmid2 hXa haR hYB hBR
  obtain ⟨mx, hmx, _, _, _⟩ := noleaf_low_ordinary_exists_mate hdeg (hnoleaf c hmax) hxH hxF
  obtain ⟨my, hmy, _, _, _⟩ := noleaf_low_ordinary_exists_mate hdeg (hnoleaf c hmax) hyH hyF
  have hcrR : c r = c R := hcar.symm.trans hcaR
  have hno_share := middleTriple_port_no_shared_neighbor htf hdeg hports hnoleaf hmax hmid1 hRH hrR.symm
  have hXx : X ≠ x := fun h => hno_share x ⟨H.symm.symm _ _ hxr.1, h ▸ H.symm.symm _ _ hXR.1⟩
  have hXy : X ≠ y := fun h => hno_share y ⟨hry.1, h ▸ H.symm.symm _ _ hXR.1⟩
  let U : Finset W := {x, r, y}
  have hR_not : R ∉ U := by
    simp only [U, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hcxr (h ▸ hcrR.symm), hrR.symm, fun h => hcxr (hcxy.trans (h ▸ hcrR.symm))⟩
  have hX_not : X ∉ U := by
    simp only [U, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hXx, fun h => hcXR (h ▸ hcrR), hXy⟩
  have ha_not : a ∉ U := by
    simp only [U, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hxa.2 (h ▸ rfl), har, fun h => hcxr (hcxy.trans (h ▸ hcar))⟩
  obtain ⟨hmax1, _, _, _, _, _, _, haF1, _, _, _⟩ :=
    switch_middleTriple_isMaxCut htf hdeg hports hnoleaf hmax hmid1 hxa har hyb hbr hmx hmy
  let c1 := switchCut c U
  let F1 := crossingGraph H c1
  have hF1_RX : F1.Adj R X := (switchCut_crossing_adj_out_out hR_not hX_not).mpr (F.symm.symm _ _ hXR)
  have hF1_Xa : F1.Adj X a := (switchCut_crossing_adj_out_out hX_not ha_not).mpr hXa
  have hRF1 : F1.degree R = 2 := by
    have h1 := hnoleaf c1 hmax1 R
    have h2 := degree_crossing_add_noncrossing H c1 R
    change F1.degree R + (noncrossingGraph H c1).degree R = H.degree R at h2
    change 2 ≤ F1.degree R at h1
    omega
  have hXF1_3 : F1.degree X = 3 := by
    have h1 := hnoleaf c1 hmax1 X
    have h2 := degree_crossing_add_noncrossing H c1 X
    change F1.degree X + (noncrossingGraph H c1).degree X = H.degree X at h2
    change 2 ≤ F1.degree X at h1
    by_contra hne3
    have hXF1_2 : F1.degree X = 2 := by omega
    have htype := maxCut_noleaf_triple_type htf hdeg hports hnoleaf hmax1 haR.symm hF1_RX hF1_Xa
      hRF1 hXF1_2 haF1
    rcases htype with ⟨_, hX2, _⟩ | ⟨_, _, ha2⟩ <;> omega
  have hdegX := switchCut_degree_out_add H c U hX_not
  have hXF_eq : F.degree X = 2 := hXF
  have hN_pos : 1 ≤ (N.neighborFinset X ∩ U).card := by
    change F1.degree X + (F.neighborFinset X ∩ U).card =
      F.degree X + (N.neighborFinset X ∩ U).card at hdegX
    omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hN_pos
  have hzN : N.Adj X z := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hz).1
  have hzU : z ∈ U := (Finset.mem_inter.mp hz).2
  simp only [U, Finset.mem_insert, Finset.mem_singleton] at hzU
  rcases hzU with hzx | hzr | hzy
  · rw [hzx] at hzN
    exact (not_adj_of_cliqueFree_three htf hxa.1 (H.symm.symm _ _ hXa.1) (H.symm.symm _ _ hzN.1)).elim
  · rw [hzr] at hzN
    have hrN0 := (noleaf_port_nc_deg_zero (hnoleaf c hmax) hrH).2
    have hpos : 0 < N.degree r := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨X, (SimpleGraph.mem_neighborFinset _ _ _).mpr (N.symm.symm _ _ hzN)⟩
    change N.degree r = 0 at hrN0
    omega
  · rw [hzy] at hzN
    exact N.symm.symm _ _ hzN

end DisjointExtAndQuotients

/-- **Lemma 5.2 (`lem:disjoint-ext`, Disjoint Exterior Pairs and No-Endport Consequence):**
Under the standing leaf-free hypothesis and `k12IsolationNumber G ≤ k12IsolationNumber H`:
- (a) In any maximum cut `c` of `H`, the exterior crossing neighbors of any two middle triples with
  distinct port centers `r ≠ R` are disjoint (`a ≠ A`).
- (b) If some maximum cut `c` of `H` has two middle triples with distinct port centers `r ≠ R`,
  then no two distinct ports share a neighbor in `H`; consequently no maximum cut `c'` of `H`
  has an endport triple. -/
theorem disjoint_ext_pairs_and_no_endport
    (hHY : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      H.Connected → (∀ v : Fin n, 2 ≤ H.degree v) → (∃ v : Fin n, 3 ≤ H.degree v) →
      (∀ C₁ C₂ : (lowSubgraph H).ConnectedComponent,
        4 ≤ (lowCompVerts H C₁).card → 4 ≤ (lowCompVerts H C₂).card → C₁ = C₂) →
      2 * totalDominationNumber H ≤ n + hyChargedCount H)
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconnG : G.Connected) (htfG : G.CliqueFree 3) (hcubicG : G.IsRegularOfDegree 3)
    (htight : 4 * k12IsolationNumber G = Fintype.card V)
    (v : V)
    (hconnH : (G.induce {x : V | x ≠ v}).Connected)
    (hnoleaf : ∀ c' : {x : V | x ≠ v} → Bool,
      IsMaxCut (G.induce {x : V | x ≠ v}) c' →
      ∀ x, 2 ≤ (crossingGraph (G.induce {x : V | x ≠ v}) c').degree x)
    (hge : k12IsolationNumber G ≤ k12IsolationNumber (G.induce {x : V | x ≠ v})) :
    (∀ (c : {x : V | x ≠ v} → Bool), IsMaxCut (G.induce {x : V | x ≠ v}) c →
      ∀ {x r y X R Y a A : {x : V | x ≠ v}},
        IsMiddleTriple (G.induce {x : V | x ≠ v}) c x r y →
        IsMiddleTriple (G.induce {x : V | x ≠ v}) c X R Y →
        r ≠ R →
        (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj x a → a ≠ r →
        (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj X A → A ≠ R →
        a ≠ A) ∧
    ((∃ (c : {x : V | x ≠ v} → Bool), IsMaxCut (G.induce {x : V | x ≠ v}) c ∧
      ∃ x r y X R Y,
        IsMiddleTriple (G.induce {x : V | x ≠ v}) c x r y ∧
        IsMiddleTriple (G.induce {x : V | x ≠ v}) c X R Y ∧ r ≠ R) →
      (∀ p q u : {x : V | x ≠ v},
        (G.induce {x : V | x ≠ v}).degree p = 2 →
        (G.induce {x : V | x ≠ v}).degree q = 2 →
        p ≠ q → ¬ ((G.induce {x : V | x ≠ v}).Adj p u ∧ (G.induce {x : V | x ≠ v}).Adj q u)) ∧
      (∀ (c' : {x : V | x ≠ v} → Bool), IsMaxCut (G.induce {x : V | x ≠ v}) c' →
        ∀ p u q, ¬ IsEndportTriple (G.induce {x : V | x ≠ v}) c' p u q)) := by
  have htf := induce_ne_cliqueFree_three htfG v
  have hdeg := induce_ne_degree_two_or_three hcubicG v
  have hports := induce_ne_ports_indep htfG hcubicG v
  have hk2 : 2 ≤ k12IsolationNumber G := two_le_k12IsolationNumber_of_tight htfG hcubicG htight v
  constructor
  · intro c hmax x r y X R Y a A hmid1 hmid2 hrR hxa har hXA hAR heq
    subst heq
    have ⟨_, hrH, hxH, hyH, _, _, hyF, hxr, hry⟩ := hmid1
    have ⟨_, hRH, hXH, hYH, _, _, _, hXR, hRY⟩ := hmid2
    have hmyX : (noncrossingGraph (G.induce {x : V | x ≠ v}) c).Adj y X :=
      shared_ext_forces_cross_mate htf hdeg hports hnoleaf hmax hmid1 hmid2 hrR hxa har hXA hAR
    have hmxY : (noncrossingGraph (G.induce {x : V | x ≠ v}) c).Adj x Y :=
      (noncrossingGraph (G.induce {x : V | x ≠ v}) c).symm.symm _ _
        (shared_ext_forces_cross_mate htf hdeg hports hnoleaf hmax hmid2 hmid1 hrR.symm hXA hAR hxa har)
    obtain ⟨b, hyb, hbr⟩ := exists_other_neighbor_of_deg_two (a := r) hyF
    obtain ⟨hmax1, hmid1', hxY, hyX, hYr, hXr, _, _, _, _, _⟩ :=
      switch_middleTriple_isMaxCut htf hdeg hports hnoleaf hmax hmid1 hxa har hyb hbr hmxY hmyX
    have hno_share := middleTriple_port_no_shared_neighbor htf hdeg hports hnoleaf hmax hmid1 hRH hrR.symm
    have hR_not : R ∉ ({x, r, y} : Finset {x : V | x ≠ v}) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => by rw [← h] at hxH; omega, hrR.symm, fun h => by rw [← h] at hyH; omega⟩
    have hX_not : X ∉ ({x, r, y} : Finset {x : V | x ≠ v}) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h => hno_share x ⟨(G.induce {x : V | x ≠ v}).symm.symm _ _ hxr.1,
        h ▸ (G.induce {x : V | x ≠ v}).symm.symm _ _ hXR.1⟩,
        fun h => by rw [h] at hXH; omega,
        fun h => hno_share y ⟨hry.1, h ▸ (G.induce {x : V | x ≠ v}).symm.symm _ _ hXR.1⟩⟩
    have hY_not : Y ∉ ({x, r, y} : Finset {x : V | x ≠ v}) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h => hno_share x ⟨(G.induce {x : V | x ≠ v}).symm.symm _ _ hxr.1, h ▸ hRY.1⟩,
        fun h => by rw [h] at hYH; omega,
        fun h => hno_share y ⟨hry.1, h ▸ hRY.1⟩⟩
    have hRY1 : (crossingGraph (G.induce {x : V | x ≠ v}) (switchCut c {x, r, y})).Adj R Y :=
      (switchCut_crossing_adj_out_out hR_not hY_not).mpr hRY
    have hRX1 : (crossingGraph (G.induce {x : V | x ≠ v}) (switchCut c {x, r, y})).Adj R X :=
      (switchCut_crossing_adj_out_out hR_not hX_not).mpr
        ((crossingGraph (G.induce {x : V | x ≠ v}) c).symm.symm _ _ hXR)
    have hlt := antipodal_two_port_hexagon hHY hconnG htfG hcubicG htight v hconnH hnoleaf
      hmax1 hmid1' hxY hYr hyX hXr hRH hrR.symm hRY1 hRX1
    omega
  · rintro ⟨c, hmax, x, r, y, X, R, Y, hmid1, hmid2, hrR⟩
    have hno_r : ∀ {w}, (G.induce {x : V | x ≠ v}).degree w = 2 → w ≠ r →
        ∀ u, ¬ ((G.induce {x : V | x ≠ v}).Adj r u ∧ (G.induce {x : V | x ≠ v}).Adj w u) :=
      fun {w} hw hwr => middleTriple_port_no_shared_neighbor htf hdeg hports hnoleaf hmax hmid1 hw hwr
    have hno_R : ∀ {w}, (G.induce {x : V | x ≠ v}).degree w = 2 → w ≠ R →
        ∀ u, ¬ ((G.induce {x : V | x ≠ v}).Adj R u ∧ (G.induce {x : V | x ≠ v}).Adj w u) :=
      fun {w} hw hwR => middleTriple_port_no_shared_neighbor htf hdeg hports hnoleaf hmax hmid2 hw hwR
    obtain ⟨t, _, _, _, ht_all⟩ :=
      exists_unique_third_port hcubicG v hmid1.2.1 hmid2.2.1 hrR
    have hno_share : ∀ p q u : {x : V | x ≠ v},
        (G.induce {x : V | x ≠ v}).degree p = 2 →
        (G.induce {x : V | x ≠ v}).degree q = 2 →
        p ≠ q → ¬ ((G.induce {x : V | x ≠ v}).Adj p u ∧ (G.induce {x : V | x ≠ v}).Adj q u) := by
      intro p q u hp hq hpq ⟨hpu, hqu⟩
      rcases ht_all p hp with rfl | rfl | rfl
      · exact hno_r hq hpq.symm u ⟨hpu, hqu⟩
      · exact hno_R hq hpq.symm u ⟨hpu, hqu⟩
      · rcases ht_all q hq with rfl | rfl | rfl
        · exact hno_r hp hpq u ⟨hqu, hpu⟩
        · exact hno_R hp hpq u ⟨hqu, hpu⟩
        · exact hpq rfl
    refine ⟨hno_share, ?_⟩
    intro c' _ p u q hend
    exact hno_share p q u hend.2.1 hend.2.2.2.1 hend.1
      ⟨hend.2.2.2.2.2.2.2.1.1, (G.induce {x : V | x ≠ v}).symm.symm _ _ hend.2.2.2.2.2.2.2.2.1⟩

section QuotientsAndZeroLowTriples

/-- If a maximum cut `c` of `H = G - v` has neither a middle triple nor an endport triple,
then `k12IsolationNumber H ≤ k12IsolationNumber G - 1`. -/
private lemma zero_low_triples_solve
    (hHY : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      H.Connected → (∀ v : Fin n, 2 ≤ H.degree v) → (∃ v : Fin n, 3 ≤ H.degree v) →
      (∀ C₁ C₂ : (lowSubgraph H).ConnectedComponent,
        4 ≤ (lowCompVerts H C₁).card → 4 ≤ (lowCompVerts H C₂).card → C₁ = C₂) →
      2 * totalDominationNumber H ≤ n + hyChargedCount H)
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (htfG : G.CliqueFree 3) (hcubicG : G.IsRegularOfDegree 3)
    (htight : 4 * k12IsolationNumber G = Fintype.card V)
    (v : V)
    (hconnH : (G.induce {x : V | x ≠ v}).Connected)
    (hnoleaf : ∀ c' : {x : V | x ≠ v} → Bool,
      IsMaxCut (G.induce {x : V | x ≠ v}) c' →
      ∀ x, 2 ≤ (crossingGraph (G.induce {x : V | x ≠ v}) c').degree x)
    {c : {x : V | x ≠ v} → Bool} (hmax : IsMaxCut (G.induce {x : V | x ≠ v}) c)
    (hnomid : ∀ x r y, ¬ IsMiddleTriple (G.induce {x : V | x ≠ v}) c x r y)
    (hnoend : ∀ p u q, ¬ IsEndportTriple (G.induce {x : V | x ≠ v}) c p u q) :
    k12IsolationNumber (G.induce {x : V | x ≠ v}) ≤ k12IsolationNumber G - 1 := by
  let H := G.induce {x : V | x ≠ v}
  let F := crossingGraph H c
  have htf := induce_ne_cliqueFree_three htfG v
  have hdeg := induce_ne_degree_two_or_three hcubicG v
  have hsub := induce_ne_subcubic hcubicG v
  have hports := induce_ne_ports_indep htfG hcubicG v
  have hk2 : 2 ≤ k12IsolationNumber G := two_le_k12IsolationNumber_of_tight htfG hcubicG htight v
  have hcardW : Fintype.card {x : V | x ≠ v} = 4 * k12IsolationNumber G - 1 := by
    have := induce_ne_card v; omega
  have hconnF : F.Connected := (maxCut_connected_iff hmax).mp hconnH
  have hminF : ∀ x, 2 ≤ F.degree x := hnoleaf c hmax
  have hodd : Fintype.card {x : V | x ≠ v} % 2 = 1 := by omega
  have hmaxF : ∃ x, 3 ≤ F.degree x :=
    bipartite_odd_card_exists_deg_ge_three (c := c) (fun _ _ h => h.2) hminF hodd
  have hnolowF : ∀ m, F.degree m = 2 → ∀ u w, F.Adj m u → F.Adj m w →
      F.degree u = 2 → F.degree w = 2 → u = w := by
    intro m hm u w hmu hmw hdu hdw
    by_contra huw
    have htype := maxCut_noleaf_triple_type htf hdeg hports hnoleaf hmax huw
      (F.symm.symm _ _ hmu) hmw hdu hm hdw
    rcases htype with ⟨hu3, hm2, hw3⟩ | ⟨hu2, hm3, hw2⟩
    · exact hnomid u m w ⟨huw, hm2, hu3, hw3, hdu, hm, hdw, F.symm.symm _ _ hmu, hmw⟩
    · exact hnoend u m w ⟨huw, hu2, hm3, hw2, hdu, hm, hdw, F.symm.symm _ _ hmu, hmw⟩
  have hch0 : hyChargedCount F = 0 := hyChargedCount_eq_zero_of_no_low_triple hnolowF
  have hhy := hy_bound_of_connected hHY hconnF hminF hmaxF
    (fun C₁ _ h4 => absurd h4 (by have := lowCompVerts_card_le_two_of_no_low_triple hnolowF C₁; omega))
  rw [hch0, Nat.add_zero, hcardW] at hhy
  obtain ⟨D, hD_card, hD_tds⟩ :=
    exists_totalDominationNumber_card_eq (G := F) (hasNoIsolated_of_two_le_degree hminF)
  have h2 := two_mul_k12IsolationNumber_le_of_tds hsub hmax hD_tds
  omega

/-- Abstract single-triple bipartite quotient dichotomy. -/
private lemma bipartite_single_quotient_tds_or_low_triple
    (hHY : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      H.Connected → (∀ v : Fin n, 2 ≤ H.degree v) → (∃ v : Fin n, 3 ≤ H.degree v) →
      (∀ C₁ C₂ : (lowSubgraph H).ConnectedComponent,
        4 ≤ (lowCompVerts H C₁).card → 4 ≤ (lowCompVerts H C₂).card → C₁ = C₂) →
      2 * totalDominationNumber H ≤ n + hyChargedCount H)
    {W : Type*} [Fintype W] [DecidableEq W]
    {F : SimpleGraph W} [DecidableRel F.Adj] {c : W → Bool}
    (hbip : ∀ u w, F.Adj u w → c u ≠ c w)
    (hconn : F.Connected) (hmin : ∀ u, 2 ≤ F.degree u)
    {k : ℕ} (hk2 : 2 ≤ k) (hcard : Fintype.card W = 4 * k - 1)
    {x r y a b : W}
    (hxy : x ≠ y) (hxr : F.Adj x r) (hry : F.Adj r y)
    (hdx : F.degree x = 2) (hdr : F.degree r = 2) (hdy : F.degree y = 2)
    (hxa : F.Adj x a) (har : a ≠ r) (hyb : F.Adj y b) (hbr : b ≠ r) (hab : a ≠ b)
    (hda : F.degree a = 3) (hdb : F.degree b = 3)
    (hcomm_hi : ∀ u, F.Adj a u → F.Adj b u → F.degree u = 3)
    (hcomm_uniq : ∀ u1 u2, F.Adj a u1 → F.Adj b u1 → F.Adj a u2 → F.Adj b u2 → u1 = u2) :
    (∃ D : Finset W, (∀ u, ∃ d ∈ D, F.Adj d u) ∧ D.card ≤ 2 * k - 1) ∨
    (∃ u1 u2 u3 : W,
      u1 ∉ ({x, r, y, a, b} : Finset W) ∧
      u2 ∉ ({x, r, y, a, b} : Finset W) ∧
      u3 ∉ ({x, r, y, a, b} : Finset W) ∧
      u1 ≠ u3 ∧ F.Adj u1 u2 ∧ F.Adj u2 u3 ∧
      F.degree u1 - (if F.Adj u1 a ∧ F.Adj u1 b then 1 else 0) = 2 ∧
      F.degree u2 - (if F.Adj u2 a ∧ F.Adj u2 b then 1 else 0) = 2 ∧
      F.degree u3 - (if F.Adj u3 a ∧ F.Adj u3 b then 1 else 0) = 2) := by
  let J := tripleQuotientGraph F x r y a b
  have hcxr : c x ≠ c r := hbip x r hxr
  have hcry : c r ≠ c y := hbip r y hry
  have hcxy : c x = c y := bool_eq_of_ne_ne hcxr hcry
  have hcar : c a = c r := bool_eq_of_ne_ne (hbip x a hxa).symm hcxr
  have hcbr : c b = c r := bool_eq_of_ne_ne (hbip y b hyb).symm hcry.symm
  have hcab : c a = c b := hcar.trans hcbr.symm
  have ha_not : a ∉ ({x, r, y, b} : Finset W) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hbip x a hxa (h ▸ rfl), har, fun h => hcxr (hcxy.trans (h ▸ hcar)), hab⟩
  have hnbX : F.neighborFinset x = {r, a} := neighborFinset_eq_pair_of_deg_two hdx har.symm hxr hxa
  have hnbr : F.neighborFinset r = {x, y} :=
    neighborFinset_eq_pair_of_deg_two hdr hxy (F.symm.symm _ _ hxr) hry
  have hnbY : F.neighborFinset y = {r, b} :=
    neighborFinset_eq_pair_of_deg_two hdy hbr.symm (F.symm.symm _ _ hry) hyb
  let q : {w : W // w ∉ ({x, r, y, b} : Finset W)} := ⟨a, ha_not⟩
  have hq_deg : 3 ≤ J.degree q := by
    have hnoAB : ¬ F.Adj a b := fun h => hbip a b h hcab
    have hAnotY : ¬ F.Adj a y := fun h => by
      have hm : a ∈ F.neighborFinset y := (SimpleGraph.mem_neighborFinset _ _ _).mpr (F.symm.symm _ _ h)
      rw [hnbY] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h1; exact har h1; exact hab h1
    have hBnotX : ¬ F.Adj b x := fun h => by
      have hm : b ∈ F.neighborFinset x := (SimpleGraph.mem_neighborFinset _ _ _).mpr (F.symm.symm _ _ h)
      rw [hnbX] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h1; exact hbr h1; exact hab h1.symm
    have hAl : ¬ F.Adj a r := fun h => hbip a r h hcar
    have hBl : ¬ F.Adj b r := fun h => hbip b r h hcbr
    have hge := tripleQuotientGraph_deg_merged_ge hnoAB hAnotY hBnotX hAl hBl q rfl
    let SA := (F.neighborFinset a).erase x
    let SB := (F.neighborFinset b).erase y
    have hSA : SA.card = 2 := by
      rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr (F.symm.symm _ _ hxa)),
        SimpleGraph.card_neighborFinset_eq_degree, hda]
    have hSB : SB.card = 2 := by
      rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr (F.symm.symm _ _ hyb)),
        SimpleGraph.card_neighborFinset_eq_degree, hdb]
    have hinter : (SA ∩ SB).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro u1 hu1 u2 hu2
      have h1a : F.Adj a u1 := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase (Finset.mem_inter.mp hu1).1)
      have h1b : F.Adj b u1 := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase (Finset.mem_inter.mp hu1).2)
      have h2a : F.Adj a u2 := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase (Finset.mem_inter.mp hu2).1)
      have h2b : F.Adj b u2 := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase (Finset.mem_inter.mp hu2).2)
      exact hcomm_uniq u1 u2 h1a h1b h2a h2b
    have hunion := Finset.card_union_add_card_inter SA SB
    change (SA ∪ SB).card ≤ J.degree q at hge
    omega
  have hdeg_ne : ∀ u : {w : W // w ∉ ({x, r, y, b} : Finset W)}, u.1 ≠ a →
      J.degree u = F.degree u.1 - (if F.Adj u.1 a ∧ F.Adj u.1 b then 1 else 0) :=
    fun u hu => tripleQuotientGraph_deg_ne hnbX hnbr hnbY ha_not u hu
  have hminJ : ∀ u, 2 ≤ J.degree u := by
    intro u
    by_cases hua : u.1 = a
    · have hqu : u = q := Subtype.ext hua; rw [hqu]; omega
    · rw [hdeg_ne u hua]
      by_cases hb : F.Adj u.1 a ∧ F.Adj u.1 b
      · rw [if_pos hb]
        have h3 := hcomm_hi u.1 (F.symm.symm _ _ hb.1) (F.symm.symm _ _ hb.2)
        omega
      · rw [if_neg hb]; have := hmin u.1; omega
  by_cases hlow : ∃ m u w : {w : W // w ∉ ({x, r, y, b} : Finset W)},
      J.degree m = 2 ∧ J.Adj m u ∧ J.Adj m w ∧ J.degree u = 2 ∧ J.degree w = 2 ∧ u ≠ w
  · right
    obtain ⟨m, u, w, hdm, hmu, hmw, hdu, hdw, huw⟩ := hlow
    have hma : m.1 ≠ a := fun h => by have : m = q := Subtype.ext h; rw [this] at hdm; omega
    have hua : u.1 ≠ a := fun h => by have : u = q := Subtype.ext h; rw [this] at hdu; omega
    have hwa : w.1 ≠ a := fun h => by have : w = q := Subtype.ext h; rw [this] at hdw; omega
    have hmem5 : ∀ z : {w : W // w ∉ ({x, r, y, b} : Finset W)}, z.1 ≠ a →
        z.1 ∉ ({x, r, y, a, b} : Finset W) := by
      intro z hza
      have hz := z.2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz ⊢
      exact ⟨hz.1, hz.2.1, hz.2.2.1, hza, hz.2.2.2⟩
    have hF_um : F.Adj u.1 m.1 := by
      have h := (J.symm.symm _ _ hmu).2
      rw [if_neg hua, if_neg hma] at h; exact h
    have hF_mw : F.Adj m.1 w.1 := by
      have h := hmw.2
      rw [if_neg hma, if_neg hwa] at h; exact h
    refine ⟨u.1, m.1, w.1, hmem5 u hua, hmem5 m hma, hmem5 w hwa,
      fun h => huw (Subtype.ext h), hF_um, hF_mw, ?_, ?_, ?_⟩
    · rw [← hdeg_ne u hua]; exact hdu
    · rw [← hdeg_ne m hma]; exact hdm
    · rw [← hdeg_ne w hwa]; exact hdw
  · left
    have hconnJ : J.Connected :=
      tripleQuotientGraph_connected hbip hconn hxr hry hxy hdx hdr hdy hxa hyb har hbr hab
    have hcardJ : Fintype.card {w : W // w ∉ ({x, r, y, b} : Finset W)} = 4 * k - 5 := by
      have hc := tripleQuotientGraph_card hbip hxr hry hxy hxa hyb har hbr hab
      omega
    have hnolowJ : ∀ m, J.degree m = 2 → ∀ u w, J.Adj m u → J.Adj m w →
        J.degree u = 2 → J.degree w = 2 → u = w := by
      intro m hdm u w hmu hmw hdu hdw
      by_contra huw
      exact hlow ⟨m, u, w, hdm, hmu, hmw, hdu, hdw, huw⟩
    have hch0 : hyChargedCount J = 0 := hyChargedCount_eq_zero_of_no_low_triple hnolowJ
    have hhy := hy_bound_of_connected hHY hconnJ hminJ ⟨q, hq_deg⟩
      (fun C₁ _ h4 => absurd h4 (by have := lowCompVerts_card_le_two_of_no_low_triple hnolowJ C₁; omega))
    rw [hch0, Nat.add_zero, hcardJ] at hhy
    obtain ⟨DJ, hDJ_card, hDJ_tds⟩ :=
      exists_totalDominationNumber_card_eq (G := J) (hasNoIsolated_of_two_le_degree hminJ)
    obtain ⟨DF, hDF_tds, hDF_card, _, _⟩ :=
      bipartite_triple_quotient_lift hbip hxr hry hxa hyb har hab hDJ_tds
    refine ⟨DF, hDF_tds, ?_⟩
    omega

/-- Abstract double-triple bipartite quotient dichotomy. -/
private lemma bipartite_double_quotient_tds_or_low_triple
    (hHY : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      H.Connected → (∀ v : Fin n, 2 ≤ H.degree v) → (∃ v : Fin n, 3 ≤ H.degree v) →
      (∀ C₁ C₂ : (lowSubgraph H).ConnectedComponent,
        4 ≤ (lowCompVerts H C₁).card → 4 ≤ (lowCompVerts H C₂).card → C₁ = C₂) →
      2 * totalDominationNumber H ≤ n + hyChargedCount H)
    {W : Type*} [Fintype W] [DecidableEq W]
    {F : SimpleGraph W} [DecidableRel F.Adj] {c : W → Bool}
    (hbip : ∀ u w, F.Adj u w → c u ≠ c w)
    (hconn : F.Connected) (hmin : ∀ u, 2 ≤ F.degree u)
    {k : ℕ} (hcard : Fintype.card W = 4 * k - 1)
    {x r y a b X s Y A B : W}
    (hxy : x ≠ y) (hxr : F.Adj x r) (hry : F.Adj r y)
    (hdx : F.degree x = 2) (hdr : F.degree r = 2) (hdy : F.degree y = 2)
    (hxa : F.Adj x a) (har : a ≠ r) (hyb : F.Adj y b) (hbr : b ≠ r) (hab : a ≠ b)
    (hda : F.degree a = 3) (hdb : F.degree b = 3)
    (hXY : X ≠ Y) (hXs : F.Adj X s) (hsY : F.Adj s Y)
    (hdX : F.degree X = 2) (hds : F.degree s = 2) (hdY : F.degree Y = 2)
    (hXA : F.Adj X A) (hAs : A ≠ s) (hYB : F.Adj Y B) (hBs : B ≠ s) (hAB : A ≠ B)
    (hdA : F.degree A = 3) (hdB : F.degree B = 3)
    (hcrs : c r = c s)
    (hdisj : Disjoint ({x, r, y, a, b} : Finset W) ({X, s, Y, A, B} : Finset W))
    (hno_ab : ∀ u, ¬ (F.Adj a u ∧ F.Adj b u))
    (hAB_hi : ∀ u, F.Adj A u → F.Adj B u → F.degree u = 3)
    (hAB_uniq : ∀ u1 u2, F.Adj A u1 → F.Adj B u1 → F.Adj A u2 → F.Adj B u2 → u1 = u2) :
    (∃ D : Finset W, (∀ u, ∃ d ∈ D, F.Adj d u) ∧ D.card ≤ 2 * k - 1) ∨
    (∃ u1 u2 u3 : W,
      u1 ∉ ({x, r, y, a, b} : Finset W) ∧ u1 ∉ ({X, s, Y, A, B} : Finset W) ∧
      u2 ∉ ({x, r, y, a, b} : Finset W) ∧ u2 ∉ ({X, s, Y, A, B} : Finset W) ∧
      u3 ∉ ({x, r, y, a, b} : Finset W) ∧ u3 ∉ ({X, s, Y, A, B} : Finset W) ∧
      u1 ≠ u3 ∧ F.Adj u1 u2 ∧ F.Adj u2 u3 ∧
      F.degree u1 - (if F.Adj u1 A ∧ F.Adj u1 B then 1 else 0) = 2 ∧
      F.degree u2 - (if F.Adj u2 A ∧ F.Adj u2 B then 1 else 0) = 2 ∧
      F.degree u3 - (if F.Adj u3 A ∧ F.Adj u3 B then 1 else 0) = 2) := by
  have hcxr : c x ≠ c r := hbip x r hxr
  have hcry : c r ≠ c y := hbip r y hry
  have hcxy : c x = c y := bool_eq_of_ne_ne hcxr hcry
  have hcar : c a = c r := bool_eq_of_ne_ne (hbip x a hxa).symm hcxr
  have hcbr : c b = c r := bool_eq_of_ne_ne (hbip y b hyb).symm hcry.symm
  have hcab : c a = c b := hcar.trans hcbr.symm
  have hcXs : c X ≠ c s := hbip X s hXs
  have hcsY : c s ≠ c Y := hbip s Y hsY
  have hcXY : c X = c Y := bool_eq_of_ne_ne hcXs hcsY
  have hcAs : c A = c s := bool_eq_of_ne_ne (hbip X A hXA).symm hcXs
  have hcBs : c B = c s := bool_eq_of_ne_ne (hbip Y B hYB).symm hcsY.symm
  have hcAa : c A = c a := by rw [hcAs, ← hcrs, hcar]
  have hcBa : c B = c a := by rw [hcBs, ← hcrs, hcar]
  have h5_1 : ({x, r, y, a, b} : Finset W).card = 5 := by
    have hxr_ne : x ≠ r := F.ne_of_adj hxr
    have hxa_ne : x ≠ a := F.ne_of_adj hxa
    have hxb_ne : x ≠ b := fun h => hcxr (by rw [h, hcbr])
    have hry_ne : r ≠ y := F.ne_of_adj hry
    have hya_ne : y ≠ a := fun h => hcxr (by rw [hcxy, h, hcar])
    have hyb_ne : y ≠ b := F.ne_of_adj hyb
    rw [Finset.card_insert_of_notMem (by simp [hxr_ne, hxy, hxa_ne, hxb_ne]),
      Finset.card_insert_of_notMem (by simp [hry_ne, har.symm, hbr.symm]),
      Finset.card_insert_of_notMem (by simp [hya_ne, hyb_ne]),
      Finset.card_pair hab]
  have h5_2 : ({X, s, Y, A, B} : Finset W).card = 5 := by
    have hXs_ne : X ≠ s := F.ne_of_adj hXs
    have hXA_ne : X ≠ A := F.ne_of_adj hXA
    have hXB_ne : X ≠ B := fun h => hcXs (by rw [h, hcBs])
    have hsY_ne : s ≠ Y := F.ne_of_adj hsY
    have hYA_ne : Y ≠ A := fun h => hcXs (by rw [hcXY, h, hcAs])
    have hYB_ne : Y ≠ B := F.ne_of_adj hYB
    rw [Finset.card_insert_of_notMem (by simp [hXs_ne, hXY, hXA_ne, hXB_ne]),
      Finset.card_insert_of_notMem (by simp [hsY_ne, hAs.symm, hBs.symm]),
      Finset.card_insert_of_notMem (by simp [hYA_ne, hYB_ne]),
      Finset.card_pair hAB]
  have hk3 : 3 ≤ k := by
    have h10 : 10 ≤ Fintype.card W := by
      have hu := Finset.card_le_card (Finset.subset_univ (({x, r, y, a, b} : Finset W) ∪ {X, s, Y, A, B}))
      rw [Finset.card_union_of_disjoint hdisj, h5_1, h5_2, Finset.card_univ] at hu
      omega
    omega
  let J1 := tripleQuotientGraph F x r y a b
  let c1 : {w : W // w ∉ ({x, r, y, b} : Finset W)} → Bool := fun u => c u.1
  have hbip1 : ∀ u w, J1.Adj u w → c1 u ≠ c1 w :=
    fun _ _ h => tripleQuotientGraph_bipartite hbip hcab h
  have hconn1 : J1.Connected :=
    tripleQuotientGraph_connected hbip hconn hxr hry hxy hdx hdr hdy hxa hyb har hbr hab
  have hcard1 : Fintype.card {w : W // w ∉ ({x, r, y, b} : Finset W)} = 4 * k - 5 := by
    have hc := tripleQuotientGraph_card hbip hxr hry hxy hxa hyb har hbr hab
    omega
  have ha_not : a ∉ ({x, r, y, b} : Finset W) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hbip x a hxa (h ▸ rfl), har, fun h => hcxr (hcxy.trans (h ▸ hcar)), hab⟩
  have hnbx : F.neighborFinset x = {r, a} := neighborFinset_eq_pair_of_deg_two hdx har.symm hxr hxa
  have hnbr : F.neighborFinset r = {x, y} :=
    neighborFinset_eq_pair_of_deg_two hdr hxy (F.symm.symm _ _ hxr) hry
  have hnby : F.neighborFinset y = {r, b} :=
    neighborFinset_eq_pair_of_deg_two hdy hbr.symm (F.symm.symm _ _ hry) hyb
  let q1 : {w : W // w ∉ ({x, r, y, b} : Finset W)} := ⟨a, ha_not⟩
  have hq1_deg : 4 ≤ J1.degree q1 := by
    have hnoab : ¬ F.Adj a b := fun h => hbip a b h hcab
    have haY : ¬ F.Adj a y := fun h => by
      have hm : a ∈ F.neighborFinset y := (SimpleGraph.mem_neighborFinset _ _ _).mpr (F.symm.symm _ _ h)
      rw [hnby] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h1; exact har h1; exact hab h1
    have hbX : ¬ F.Adj b x := fun h => by
      have hm : b ∈ F.neighborFinset x := (SimpleGraph.mem_neighborFinset _ _ _).mpr (F.symm.symm _ _ h)
      rw [hnbx] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h1; exact hbr h1; exact hab h1.symm
    have hge := tripleQuotientGraph_deg_merged_ge hnoab haY hbX
      (fun h => hbip a r h hcar) (fun h => hbip b r h hcbr) q1 rfl
    let Sa := (F.neighborFinset a).erase x
    let Sb := (F.neighborFinset b).erase y
    have hSa : Sa.card = 2 := by
      rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr (F.symm.symm _ _ hxa)),
        SimpleGraph.card_neighborFinset_eq_degree, hda]
    have hSb : Sb.card = 2 := by
      rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr (F.symm.symm _ _ hyb)),
        SimpleGraph.card_neighborFinset_eq_degree, hdb]
    have hdisj_ab : Disjoint Sa Sb := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      exact hno_ab u ⟨(SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase hu1),
        (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase hu2)⟩
    rw [Finset.card_union_of_disjoint hdisj_ab, hSa, hSb] at hge
    exact hge
  have hJ1_deg_ne : ∀ u : {w : W // w ∉ ({x, r, y, b} : Finset W)}, u.1 ≠ a →
      J1.degree u = F.degree u.1 := by
    intro u hua
    rw [tripleQuotientGraph_deg_ne hnbx hnbr hnby ha_not u hua]
    have hno : ¬ (F.Adj u.1 a ∧ F.Adj u.1 b) := fun ⟨h1, h2⟩ =>
      hno_ab u.1 ⟨F.symm.symm _ _ h1, F.symm.symm _ _ h2⟩
    rw [if_neg hno, Nat.sub_zero]
  have hmin1 : ∀ u, 2 ≤ J1.degree u := by
    intro u
    by_cases hua : u.1 = a
    · have : u = q1 := Subtype.ext hua; rw [this]; omega
    · rw [hJ1_deg_ne u hua]; exact hmin u.1
  have hnot4_of_mem2 : ∀ z, z ∈ ({X, s, Y, A, B} : Finset W) →
      z ∉ ({x, r, y, b} : Finset W) ∧ z ≠ a := by
    intro z hz
    have hnot5 : z ∉ ({x, r, y, a, b} : Finset W) := Finset.disjoint_right.mp hdisj hz
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot5 ⊢
    exact ⟨⟨hnot5.1, hnot5.2.1, hnot5.2.2.1, hnot5.2.2.2.2⟩, hnot5.2.2.2.1⟩
  have hX1_p := hnot4_of_mem2 X (by simp)
  have hs1_p := hnot4_of_mem2 s (by simp)
  have hY1_p := hnot4_of_mem2 Y (by simp)
  have hA1_p := hnot4_of_mem2 A (by simp)
  have hB1_p := hnot4_of_mem2 B (by simp)
  let X1 : {w : W // w ∉ ({x, r, y, b} : Finset W)} := ⟨X, hX1_p.1⟩
  let s1 : {w : W // w ∉ ({x, r, y, b} : Finset W)} := ⟨s, hs1_p.1⟩
  let Y1 : {w : W // w ∉ ({x, r, y, b} : Finset W)} := ⟨Y, hY1_p.1⟩
  let A1 : {w : W // w ∉ ({x, r, y, b} : Finset W)} := ⟨A, hA1_p.1⟩
  let B1 : {w : W // w ∉ ({x, r, y, b} : Finset W)} := ⟨B, hB1_p.1⟩
  have hJ1_adj_A1 : ∀ u, J1.Adj A1 u ↔ F.Adj A u.1 := by
    intro u
    constructor
    · intro h
      have hne : u.1 ≠ a := fun hua => hbip1 A1 u h (by dsimp [c1, A1]; rw [hua, hcAa])
      have h2 := h.2; rw [if_neg hA1_p.2, if_neg hne] at h2; exact h2
    · intro h
      have hne : u.1 ≠ a := fun hua => hbip A u.1 h (by rw [hua, hcAa])
      refine ⟨fun heq => F.ne_of_adj h (congrArg Subtype.val heq), ?_⟩
      rw [if_neg hA1_p.2, if_neg hne]; exact h
  have hJ1_adj_B1 : ∀ u, J1.Adj B1 u ↔ F.Adj B u.1 := by
    intro u
    constructor
    · intro h
      have hne : u.1 ≠ a := fun hua => hbip1 B1 u h (by dsimp [c1, B1]; rw [hua, hcBa])
      have h2 := h.2; rw [if_neg hB1_p.2, if_neg hne] at h2; exact h2
    · intro h
      have hne : u.1 ≠ a := fun hua => hbip B u.1 h (by rw [hua, hcBa])
      refine ⟨fun heq => F.ne_of_adj h (congrArg Subtype.val heq), ?_⟩
      rw [if_neg hB1_p.2, if_neg hne]; exact h
  have hJ1_Xs : J1.Adj X1 s1 := ⟨fun h => F.ne_of_adj hXs (congrArg Subtype.val h),
    by rw [if_neg hX1_p.2, if_neg hs1_p.2]; exact hXs⟩
  have hJ1_sY : J1.Adj s1 Y1 := ⟨fun h => F.ne_of_adj hsY (congrArg Subtype.val h),
    by rw [if_neg hs1_p.2, if_neg hY1_p.2]; exact hsY⟩
  have hJ1_XA : J1.Adj X1 A1 := ⟨fun h => F.ne_of_adj hXA (congrArg Subtype.val h),
    by rw [if_neg hX1_p.2, if_neg hA1_p.2]; exact hXA⟩
  have hJ1_YB : J1.Adj Y1 B1 := ⟨fun h => F.ne_of_adj hYB (congrArg Subtype.val h),
    by rw [if_neg hY1_p.2, if_neg hB1_p.2]; exact hYB⟩
  have hJ1_dX : J1.degree X1 = 2 := (hJ1_deg_ne X1 hX1_p.2).trans hdX
  have hJ1_ds : J1.degree s1 = 2 := (hJ1_deg_ne s1 hs1_p.2).trans hds
  have hJ1_dY : J1.degree Y1 = 2 := (hJ1_deg_ne Y1 hY1_p.2).trans hdY
  have hJ1_dA : J1.degree A1 = 3 := (hJ1_deg_ne A1 hA1_p.2).trans hdA
  have hJ1_dB : J1.degree B1 = 3 := (hJ1_deg_ne B1 hB1_p.2).trans hdB
  have hJ1_comm_hi : ∀ u, J1.Adj A1 u → J1.Adj B1 u → J1.degree u = 3 := by
    intro u h1 h2
    have h1' := (hJ1_adj_A1 u).mp h1
    have h2' := (hJ1_adj_B1 u).mp h2
    have hua : u.1 ≠ a := fun h => hbip A u.1 h1' (by rw [h, hcAa])
    rw [hJ1_deg_ne u hua]
    exact hAB_hi u.1 h1' h2'
  have hJ1_comm_uniq : ∀ u1 u2, J1.Adj A1 u1 → J1.Adj B1 u1 →
      J1.Adj A1 u2 → J1.Adj B1 u2 → u1 = u2 := by
    intro u1 u2 h1A h1B h2A h2B
    exact Subtype.ext (hAB_uniq u1.1 u2.1 ((hJ1_adj_A1 u1).mp h1A) ((hJ1_adj_B1 u1).mp h1B)
      ((hJ1_adj_A1 u2).mp h2A) ((hJ1_adj_B1 u2).mp h2B))
  have hcard1' : Fintype.card {w : W // w ∉ ({x, r, y, b} : Finset W)} = 4 * (k - 1) - 1 := by omega
  have hres := bipartite_single_quotient_tds_or_low_triple hHY hbip1 hconn1 hmin1
    (k := k - 1) (by omega) hcard1'
    (fun h => hXY (congrArg Subtype.val h)) hJ1_Xs hJ1_sY
    hJ1_dX hJ1_ds hJ1_dY hJ1_XA (fun h => hAs (congrArg Subtype.val h))
    hJ1_YB (fun h => hBs (congrArg Subtype.val h)) (fun h => hAB (congrArg Subtype.val h))
    hJ1_dA hJ1_dB hJ1_comm_hi hJ1_comm_uniq
  rcases hres with ⟨D1, hD1_tds, hD1_card⟩ | ⟨u1, u2, u3, hu1_n, hu2_n, hu3_n, hu13, h12, h23, hd1, hd2, hd3⟩
  · left
    obtain ⟨DF, hDF_tds, hDF_card, _, _⟩ :=
      bipartite_triple_quotient_lift hbip hxr hry hxa hyb har hab hD1_tds
    refine ⟨DF, hDF_tds, ?_⟩
    omega
  · right
    have hnot_q1 : ∀ u : {w : W // w ∉ ({x, r, y, b} : Finset W)},
        J1.degree u - (if J1.Adj u A1 ∧ J1.Adj u B1 then 1 else 0) = 2 → u.1 ≠ a := by
      intro u hd hua
      have huq : u = q1 := Subtype.ext hua
      rw [huq] at hd
      split_ifs at hd <;> omega
    have hu1_a := hnot_q1 u1 hd1
    have hu2_a := hnot_q1 u2 hd2
    have hu3_a := hnot_q1 u3 hd3
    have hnot5_1 : ∀ u : {w : W // w ∉ ({x, r, y, b} : Finset W)}, u.1 ≠ a →
        u.1 ∉ ({x, r, y, a, b} : Finset W) := by
      intro u hua
      have h := u.2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h ⊢
      exact ⟨h.1, h.2.1, h.2.2.1, hua, h.2.2.2⟩
    have hnot5_2 : ∀ u : {w : W // w ∉ ({x, r, y, b} : Finset W)},
        u ∉ ({X1, s1, Y1, A1, B1} : Finset _) → u.1 ∉ ({X, s, Y, A, B} : Finset W) := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu ⊢
      exact ⟨fun h => hu.1 (Subtype.ext h), fun h => hu.2.1 (Subtype.ext h),
        fun h => hu.2.2.1 (Subtype.ext h), fun h => hu.2.2.2.1 (Subtype.ext h),
        fun h => hu.2.2.2.2 (Subtype.ext h)⟩
    have hF12 : F.Adj u1.1 u2.1 := by have h := h12.2; rw [if_neg hu1_a, if_neg hu2_a] at h; exact h
    have hF23 : F.Adj u2.1 u3.1 := by have h := h23.2; rw [if_neg hu2_a, if_neg hu3_a] at h; exact h
    have hdeg_tr : ∀ u : {w : W // w ∉ ({x, r, y, b} : Finset W)}, u.1 ≠ a →
        J1.degree u - (if J1.Adj u A1 ∧ J1.Adj u B1 then 1 else 0) = 2 →
        F.degree u.1 - (if F.Adj u.1 A ∧ F.Adj u.1 B then 1 else 0) = 2 := by
      intro u hua hd
      rw [hJ1_deg_ne u hua] at hd
      have hiff : (J1.Adj u A1 ∧ J1.Adj u B1) ↔ (F.Adj u.1 A ∧ F.Adj u.1 B) := by
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨F.symm.symm _ _ ((hJ1_adj_A1 u).mp (J1.symm.symm _ _ h1)),
            F.symm.symm _ _ ((hJ1_adj_B1 u).mp (J1.symm.symm _ _ h2))⟩
        · rintro ⟨h1, h2⟩
          exact ⟨J1.symm.symm _ _ ((hJ1_adj_A1 u).mpr (F.symm.symm _ _ h1)),
            J1.symm.symm _ _ ((hJ1_adj_B1 u).mpr (F.symm.symm _ _ h2))⟩
      by_cases h : F.Adj u.1 A ∧ F.Adj u.1 B
      · rw [if_pos (hiff.mpr h)] at hd; rw [if_pos h]; exact hd
      · rw [if_neg (fun hh => h (hiff.mp hh))] at hd; rw [if_neg h]; exact hd
    exact ⟨u1.1, u2.1, u3.1,
      hnot5_1 u1 hu1_a, hnot5_2 u1 hu1_n,
      hnot5_1 u2 hu2_a, hnot5_2 u2 hu2_n,
      hnot5_1 u3 hu3_a, hnot5_2 u3 hu3_n,
      fun h => hu13 (Subtype.ext h), hF12, hF23,
      hdeg_tr u1 hu1_a hd1, hdeg_tr u2 hu2_a hd2, hdeg_tr u3 hu3_a hd3⟩

end QuotientsAndZeroLowTriples

/-! ## Section 5.3: Mated Pair of Middle Triples (`prop:mated`) -/

section MatedMiddleTriples

private lemma isMiddleTriple_symm {W : Type*} {H : SimpleGraph W} [Fintype W] [DecidableEq W]
    [DecidableRel H.Adj] {c : W → Bool} {x r y : W}
    (h : IsMiddleTriple H c x r y) : IsMiddleTriple H c y r x :=
  ⟨h.1.symm, h.2.1, h.2.2.2.1, h.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.1,
    (crossingGraph H c).symm.symm _ _ h.2.2.2.2.2.2.2.2,
    (crossingGraph H c).symm.symm _ _ h.2.2.2.2.2.2.2.1⟩

private lemma not_middle_of_high_neighbor {W : Type*} {H : SimpleGraph W} [Fintype W] [DecidableEq W]
    [DecidableRel H.Adj] {c : W → Bool} {p z : W}
    (hpz : (crossingGraph H c).Adj p z) (hz3 : (crossingGraph H c).degree z = 3) :
    ∀ x' y', ¬ IsMiddleTriple H c x' p y' := by
  intro x' y' hmid
  have ⟨hx'y', _, _, _, hx'F, hpF, hy'F, hx'p, hpy'⟩ := hmid
  have hnb : (crossingGraph H c).neighborFinset p = {x', y'} :=
    neighborFinset_eq_pair_of_deg_two hpF hx'y' ((crossingGraph H c).symm.symm _ _ hx'p) hpy'
  have hz_mem : z ∈ (crossingGraph H c).neighborFinset p :=
    (SimpleGraph.mem_neighborFinset _ _ _).mpr hpz
  rw [hnb] at hz_mem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz_mem
  rcases hz_mem with hzx | hzy
  · rw [hzx] at hz3; omega
  · rw [hzy] at hz3; omega

/-- Under `k ≤ ι₁(H)`, any common crossing neighbor `u` of the exterior pair `{A, B}` of a middle
triple `X - s - Y` is ordinary (`H.degree u = 3`) and high (`F.degree u = 3`). -/
private lemma middle_ext_common_high_of_hge
    (hHY : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      H.Connected → (∀ v : Fin n, 2 ≤ H.degree v) → (∃ v : Fin n, 3 ≤ H.degree v) →
      (∀ C₁ C₂ : (lowSubgraph H).ConnectedComponent,
        4 ≤ (lowCompVerts H C₁).card → 4 ≤ (lowCompVerts H C₂).card → C₁ = C₂) →
      2 * totalDominationNumber H ≤ n + hyChargedCount H)
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconnG : G.Connected) (htfG : G.CliqueFree 3) (hcubicG : G.IsRegularOfDegree 3)
    (htight : 4 * k12IsolationNumber G = Fintype.card V)
    (v : V)
    (hconnH : (G.induce {x : V | x ≠ v}).Connected)
    (hnoleaf : ∀ c' : {x : V | x ≠ v} → Bool,
      IsMaxCut (G.induce {x : V | x ≠ v}) c' →
      ∀ x, 2 ≤ (crossingGraph (G.induce {x : V | x ≠ v}) c').degree x)
    (hge : k12IsolationNumber G ≤ k12IsolationNumber (G.induce {x : V | x ≠ v}))
    {c : {x : V | x ≠ v} → Bool} (hmax : IsMaxCut (G.induce {x : V | x ≠ v}) c)
    {X s Y A B u : {x : V | x ≠ v}}
    (hmid : IsMiddleTriple (G.induce {x : V | x ≠ v}) c X s Y)
    (hXA : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj X A) (hAs : A ≠ s)
    (hYB : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj Y B) (hBs : B ≠ s)
    (hAu : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj A u)
    (hBu : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj B u) :
    (G.induce {x : V | x ≠ v}).degree u = 3 ∧
      (crossingGraph (G.induce {x : V | x ≠ v}) c).degree u = 3 := by
  have htf := induce_ne_cliqueFree_three htfG v
  have hdeg := induce_ne_degree_two_or_three hcubicG v
  have hports := induce_ne_ports_indep htfG hcubicG v
  have hk2 : 2 ≤ k12IsolationNumber G := two_le_k12IsolationNumber_of_tight htfG hcubicG htight v
  obtain ⟨_, _, _, _, _, _, _, _, hcAs, _, _⟩ :=
    middleTriple_ext_props htf hdeg hports hnoleaf hmax hmid hXA hAs hYB hBs
  have hus : u ≠ s := fun h => hAu.2 (hcAs.trans (h ▸ rfl))
  have huH3 : (G.induce {x : V | x ≠ v}).degree u = 3 := by
    rcases hdeg u with hu2 | hu3
    · exfalso
      have hlt := antipodal_two_port_hexagon hHY hconnG htfG hcubicG htight v hconnH hnoleaf
        hmax hmid hXA hAs hYB hBs hu2 hus
        ((crossingGraph (G.induce {x : V | x ≠ v}) c).symm.symm _ _ hAu)
        ((crossingGraph (G.induce {x : V | x ≠ v}) c).symm.symm _ _ hBu)
      omega
    · exact hu3
  exact ⟨huH3, middle_ext_common_ordinary_high htf hdeg hports hnoleaf hmax hmid hXA hAs hYB hBs
    hAu hBu huH3⟩

/-- Two middle triples with distinct same-color port centers `r ≠ s` have completely disjoint
5-vertex blocks `{x, r, y, a, b}` and `{X, s, Y, A, B}` under `k ≤ ι₁(H)`. -/
private lemma mated_blocks_disjoint
    (hHY : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      H.Connected → (∀ v : Fin n, 2 ≤ H.degree v) → (∃ v : Fin n, 3 ≤ H.degree v) →
      (∀ C₁ C₂ : (lowSubgraph H).ConnectedComponent,
        4 ≤ (lowCompVerts H C₁).card → 4 ≤ (lowCompVerts H C₂).card → C₁ = C₂) →
      2 * totalDominationNumber H ≤ n + hyChargedCount H)
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconnG : G.Connected) (htfG : G.CliqueFree 3) (hcubicG : G.IsRegularOfDegree 3)
    (htight : 4 * k12IsolationNumber G = Fintype.card V)
    (v : V)
    (hconnH : (G.induce {x : V | x ≠ v}).Connected)
    (hnoleaf : ∀ c' : {x : V | x ≠ v} → Bool,
      IsMaxCut (G.induce {x : V | x ≠ v}) c' →
      ∀ x, 2 ≤ (crossingGraph (G.induce {x : V | x ≠ v}) c').degree x)
    (hge : k12IsolationNumber G ≤ k12IsolationNumber (G.induce {x : V | x ≠ v}))
    {c : {x : V | x ≠ v} → Bool} (hmax : IsMaxCut (G.induce {x : V | x ≠ v}) c)
    {x r y a b X s Y A B : {x : V | x ≠ v}}
    (hmid1 : IsMiddleTriple (G.induce {x : V | x ≠ v}) c x r y)
    (hmid2 : IsMiddleTriple (G.induce {x : V | x ≠ v}) c X s Y) (hrs : r ≠ s)
    (hxa : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj x a) (har : a ≠ r)
    (hyb : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj y b) (hbr : b ≠ r)
    (hXA : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj X A) (hAs : A ≠ s)
    (hYB : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj Y B) (hBs : B ≠ s)
    (hcrs : c r = c s) :
    Disjoint ({x, r, y, a, b} : Finset {x : V | x ≠ v})
      ({X, s, Y, A, B} : Finset {x : V | x ≠ v}) := by
  let H := G.induce {x : V | x ≠ v}
  have ⟨_, hrH, _, _, _, _, _, hxr, hry⟩ := hmid1
  have ⟨_, hsH, _, _, _, _, _, hXs, hsY⟩ := hmid2
  have htf := induce_ne_cliqueFree_three htfG v
  have hdeg := induce_ne_degree_two_or_three hcubicG v
  have hports := induce_ne_ports_indep htfG hcubicG v
  obtain ⟨hdisj_ext, hno_end_imp⟩ :=
    disjoint_ext_pairs_and_no_endport hHY hconnG htfG hcubicG htight v hconnH hnoleaf hge
  obtain ⟨hno_share, _⟩ := hno_end_imp ⟨c, hmax, x, r, y, X, s, Y, hmid1, hmid2, hrs⟩
  obtain ⟨_, _, haH, hbH, _, _, _, hcxy, hcar, hcbr, hcxr⟩ :=
    middleTriple_ext_props htf hdeg hports hnoleaf hmax hmid1 hxa har hyb hbr
  obtain ⟨_, _, hAH, hBH, _, _, _, hcXY, hcAs, hcBs, hcXs⟩ :=
    middleTriple_ext_props htf hdeg hports hnoleaf hmax hmid2 hXA hAs hYB hBs
  have haA : a ≠ A := hdisj_ext c hmax hmid1 hmid2 hrs hxa har hXA hAs
  have haB : a ≠ B := hdisj_ext c hmax hmid1 (isMiddleTriple_symm hmid2) hrs hxa har hYB hBs
  have hbA : b ≠ A := hdisj_ext c hmax (isMiddleTriple_symm hmid1) hmid2 hrs hyb hbr hXA hAs
  have hbB : b ≠ B :=
    hdisj_ext c hmax (isMiddleTriple_symm hmid1) (isMiddleTriple_symm hmid2) hrs hyb hbr hYB hBs
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
  rcases hz1 with hzx | hzr | hzy | hza | hzb <;> rcases hz2 with hzX | hzs | hzY | hzA | hzB
  · exact hno_share r s x hrH hsH hrs ⟨H.symm.symm _ _ hxr.1, (hzx.symm.trans hzX) ▸ H.symm.symm _ _ hXs.1⟩
  · exact hcxr ((hzx.symm.trans hzs) ▸ hcrs.symm)
  · exact hno_share r s x hrH hsH hrs ⟨H.symm.symm _ _ hxr.1, (hzx.symm.trans hzY) ▸ hsY.1⟩
  · exact hcxr (by rw [hzx.symm.trans hzA, hcAs, ← hcrs])
  · exact hcxr (by rw [hzx.symm.trans hzB, hcBs, ← hcrs])
  · exact hcXs ((hzr.symm.trans hzX) ▸ hcrs)
  · exact hrs (hzr.symm.trans hzs)
  · exact hcXs (hcXY.trans ((hzr.symm.trans hzY) ▸ hcrs))
  · have h := hzr.symm.trans hzA; rw [h] at hrH; omega
  · have h := hzr.symm.trans hzB; rw [h] at hrH; omega
  · exact hno_share r s y hrH hsH hrs ⟨hry.1, (hzy.symm.trans hzX) ▸ H.symm.symm _ _ hXs.1⟩
  · exact hcxr (hcxy.trans ((hzy.symm.trans hzs) ▸ hcrs.symm))
  · exact hno_share r s y hrH hsH hrs ⟨hry.1, (hzy.symm.trans hzY) ▸ hsY.1⟩
  · exact hcxr (hcxy.trans (by rw [hzy.symm.trans hzA, hcAs, ← hcrs]))
  · exact hcxr (hcxy.trans (by rw [hzy.symm.trans hzB, hcBs, ← hcrs]))
  · exact hcXs (by rw [← hza.symm.trans hzX, hcar, hcrs])
  · have h := hza.symm.trans hzs; rw [← h] at hsH; omega
  · exact hcXs (hcXY.trans (by rw [← hza.symm.trans hzY, hcar, hcrs]))
  · exact haA (hza.symm.trans hzA)
  · exact haB (hza.symm.trans hzB)
  · exact hcXs (by rw [← hzb.symm.trans hzX, hcbr, hcrs])
  · have h := hzb.symm.trans hzs; rw [← h] at hsH; omega
  · exact hcXs (hcXY.trans (by rw [← hzb.symm.trans hzY, hcbr, hcrs]))
  · exact hbA (hzb.symm.trans hzA)
  · exact hbB (hzb.symm.trans hzB)

/-- **Singleton Test (from `prop:mated`):**
Under `k ≤ ι₁(H)`, if `c` has two middle triples `x - r - y` (exterior `a, b`) and `X - s - Y`
(exterior `A, B`) with `r ≠ s`, inter-arm mate `N.Adj x X`, and third port `t` NOT becoming a
middle center after switching `{x, r, y}`, then `A` and `B` have NO common crossing neighbor in `c`. -/
private lemma mated_singleton_test
    (hHY : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      H.Connected → (∀ v : Fin n, 2 ≤ H.degree v) → (∃ v : Fin n, 3 ≤ H.degree v) →
      (∀ C₁ C₂ : (lowSubgraph H).ConnectedComponent,
        4 ≤ (lowCompVerts H C₁).card → 4 ≤ (lowCompVerts H C₂).card → C₁ = C₂) →
      2 * totalDominationNumber H ≤ n + hyChargedCount H)
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconnG : G.Connected) (htfG : G.CliqueFree 3) (hcubicG : G.IsRegularOfDegree 3)
    (htight : 4 * k12IsolationNumber G = Fintype.card V)
    (v : V)
    (hconnH : (G.induce {x : V | x ≠ v}).Connected)
    (hnoleaf : ∀ c' : {x : V | x ≠ v} → Bool,
      IsMaxCut (G.induce {x : V | x ≠ v}) c' →
      ∀ x, 2 ≤ (crossingGraph (G.induce {x : V | x ≠ v}) c').degree x)
    (hge : k12IsolationNumber G ≤ k12IsolationNumber (G.induce {x : V | x ≠ v}))
    {c : {x : V | x ≠ v} → Bool} (hmax : IsMaxCut (G.induce {x : V | x ≠ v}) c)
    {x r y a b X s Y A B t : {x : V | x ≠ v}}
    (hmid1 : IsMiddleTriple (G.induce {x : V | x ≠ v}) c x r y)
    (hmid2 : IsMiddleTriple (G.induce {x : V | x ≠ v}) c X s Y) (hrs : r ≠ s)
    (hxa : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj x a) (har : a ≠ r)
    (hyb : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj y b) (hbr : b ≠ r)
    (hXA : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj X A) (hAs : A ≠ s)
    (hYB : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj Y B) (hBs : B ≠ s)
    (hxX : (noncrossingGraph (G.induce {x : V | x ≠ v}) c).Adj x X)
    (ht_all : ∀ p, (G.induce {x : V | x ≠ v}).degree p = 2 → p = r ∨ p = s ∨ p = t)
    (ht_not_mid1 : ∀ x' y', ¬ IsMiddleTriple (G.induce {x : V | x ≠ v}) (switchCut c {x, r, y}) x' t y') :
    ∀ u, ¬ ((crossingGraph (G.induce {x : V | x ≠ v}) c).Adj A u ∧
      (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj B u) := by
  let H := G.induce {x : V | x ≠ v}
  let F := crossingGraph H c
  let N := noncrossingGraph H c
  have hge' : k12IsolationNumber G ≤ k12IsolationNumber H := hge
  have ⟨hxy, hrH, hxH, hyH, hxF, hrF, hyF, hxr, hry⟩ := hmid1
  have ⟨hXY, hsH, hXH, hYH, hXF, hsF, hYF, hXs, hsY⟩ := hmid2
  have htf := induce_ne_cliqueFree_three htfG v
  have hdeg := induce_ne_degree_two_or_three hcubicG v
  have hsub := induce_ne_subcubic hcubicG v
  have hports := induce_ne_ports_indep htfG hcubicG v
  have hk2 : 2 ≤ k12IsolationNumber G := two_le_k12IsolationNumber_of_tight htfG hcubicG htight v
  have hcardW : Fintype.card {x : V | x ≠ v} = 4 * k12IsolationNumber G - 1 := by
    have := induce_ne_card v; omega
  obtain ⟨_, hno_end_imp⟩ :=
    disjoint_ext_pairs_and_no_endport hHY hconnG htfG hcubicG htight v hconnH hnoleaf hge
  obtain ⟨_, hno_end⟩ := hno_end_imp ⟨c, hmax, x, r, y, X, s, Y, hmid1, hmid2, hrs⟩
  obtain ⟨_, _, _, _, _, _, _, hcxy, hcar, hcbr, hcxr⟩ :=
    middleTriple_ext_props htf hdeg hports hnoleaf hmax hmid1 hxa har hyb hbr
  obtain ⟨hAF3, _, _, _, hAN0, _, _, hcXY, hcAs, hcBs, hcXs⟩ :=
    middleTriple_ext_props htf hdeg hports hnoleaf hmax hmid2 hXA hAs hYB hBs
  have hcrs : c r = c s := bool_eq_of_ne_ne hcxr.symm (hxX.2.symm ▸ hcXs)
  have hdisj := mated_blocks_disjoint hHY hconnG htfG hcubicG htight v hconnH hnoleaf hge
    hmax hmid1 hmid2 hrs hxa har hyb hbr hXA hAs hYB hBs hcrs
  obtain ⟨d, hdN, hdH, hdF, _⟩ :=
    noleaf_low_ordinary_exists_mate hdeg (hnoleaf c hmax) hyH hyF
  let U1 : Finset {x : V | x ≠ v} := {x, r, y}
  obtain ⟨hmax1, hmid1', hF1_xX, hF1_yd, hXr, hdr, hXd, _, _, hXF1_3, hdF1_3⟩ :=
    switch_middleTriple_isMaxCut htf hdeg hports hnoleaf hmax hmid1 hxa har hyb hbr hxX hdN
  let c1 := switchCut c U1
  let F1 := crossingGraph H c1
  have ⟨_, _, _, _, hxF1, hrF1, hyF1, hxr1, hry1⟩ := hmid1'
  have hnot_U1 : ∀ z, z ∈ ({X, s, Y, A, B} : Finset {x : V | x ≠ v}) → z ∉ U1 := by
    intro z hz hmem
    refine Finset.disjoint_right.mp hdisj hz ?_
    simp only [U1, Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
    rcases hmem with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  have hX_not : X ∉ U1 := hnot_U1 X (by simp)
  have hs_not : s ∉ U1 := hnot_U1 s (by simp)
  have hY_not : Y ∉ U1 := hnot_U1 Y (by simp)
  have hA_not : A ∉ U1 := hnot_U1 A (by simp)
  have hF1_sX : F1.Adj s X :=
    (switchCut_crossing_adj_out_out hs_not hX_not).mpr (F.symm.symm _ _ hXs)
  have hF1_sY : F1.Adj s Y := (switchCut_crossing_adj_out_out hs_not hY_not).mpr hsY
  have hF1_XA : F1.Adj X A := (switchCut_crossing_adj_out_out hX_not hA_not).mpr hXA
  have hdY : d ≠ Y := by
    intro hEq
    have hF1_sd : F1.Adj s d := hEq ▸ hF1_sY
    have hlt := antipodal_two_port_hexagon hHY hconnG htfG hcubicG htight v hconnH hnoleaf
      hmax1 hmid1' hF1_xX hXr hF1_yd hdr hsH hrs.symm hF1_sX hF1_sd
    omega
  have hnbF1_X : F1.neighborFinset X = {s, A, x} := by
    have hsx : s ≠ x := fun h => hs_not (by rw [h]; simp [U1])
    have hAx : A ≠ x := fun h => hA_not (by rw [h]; simp [U1])
    exact neighborFinset_eq_triple_of_deg_three hXF1_3 hAs.symm hsx hAx
      (F1.symm.symm _ _ hF1_sX) hF1_XA (F1.symm.symm _ _ hF1_xX)
  have hH_nbs : H.neighborFinset s = {X, Y} :=
    neighborFinset_eq_pair_of_deg_two hsH hXY (H.symm.symm _ _ hXs.1) hsY.1
  have hF1_nbx : F1.neighborFinset x = {r, X} :=
    neighborFinset_eq_pair_of_deg_two hxF1 hXr.symm hxr1 hF1_xX
  have hcomm_eq_A : ∀ u, F1.Adj X u → F1.Adj d u → u = A := by
    intro u hXu hdu
    have hu_mem : u ∈ F1.neighborFinset X := (SimpleGraph.mem_neighborFinset _ _ _).mpr hXu
    rw [hnbF1_X] at hu_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem
    rcases hu_mem with hu | hu | hu
    · exfalso
      rw [hu] at hdu
      have hd_mem : d ∈ H.neighborFinset s :=
        (SimpleGraph.mem_neighborFinset _ _ _).mpr (H.symm.symm _ _ hdu.1)
      rw [hH_nbs] at hd_mem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd_mem
      rcases hd_mem with h | h
      · exact hXd h.symm
      · exact hdY h
    · exact hu
    · exfalso
      rw [hu] at hdu
      have hd_mem : d ∈ F1.neighborFinset x :=
        (SimpleGraph.mem_neighborFinset _ _ _).mpr (F1.symm.symm _ _ hdu)
      rw [hF1_nbx] at hd_mem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd_mem
      rcases hd_mem with h | h
      · exact hdr h
      · exact hXd h.symm
  have hA_no_H_U1 : ∀ z ∈ U1, ¬ H.Adj A z := by
    intro z hz hAz
    by_cases hcz : c A = c z
    · have hpos : 0 < N.degree A := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨z, (SimpleGraph.mem_neighborFinset _ _ _).mpr ⟨hAz, hcz⟩⟩
      change N.degree A = 0 at hAN0
      omega
    · have hF_Az : F.Adj A z := ⟨hAz, hcz⟩
      simp only [U1, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hzx | hzr | hzy
      · rw [hzx] at hF_Az
        have hnb_x : F.neighborFinset x = {r, a} :=
          neighborFinset_eq_pair_of_deg_two hxF har.symm hxr hxa
        have hAm : A ∈ F.neighborFinset x :=
          (SimpleGraph.mem_neighborFinset _ _ _).mpr (F.symm.symm _ _ hF_Az)
        rw [hnb_x] at hAm; simp only [Finset.mem_insert, Finset.mem_singleton] at hAm
        rcases hAm with h | h <;>
          exact Finset.disjoint_left.mp hdisj (show A ∈ ({x, r, y, a, b} : Finset _) by rw [h]; simp) (by simp)
      · rw [hzr] at hcz
        exact hcz (hcAs.trans hcrs.symm)
      · rw [hzy] at hF_Az
        have hnb_y : F.neighborFinset y = {r, b} :=
          neighborFinset_eq_pair_of_deg_two hyF hbr.symm (F.symm.symm _ _ hry) hyb
        have hAm : A ∈ F.neighborFinset y :=
          (SimpleGraph.mem_neighborFinset _ _ _).mpr (F.symm.symm _ _ hF_Az)
        rw [hnb_y] at hAm; simp only [Finset.mem_insert, Finset.mem_singleton] at hAm
        rcases hAm with h | h <;>
          exact Finset.disjoint_left.mp hdisj (show A ∈ ({x, r, y, a, b} : Finset _) by rw [h]; simp) (by simp)
  have hAF1_3 : F1.degree A = 3 := by
    have hF0 : ∀ z ∈ U1, ¬ F.Adj A z := fun z hz h => hA_no_H_U1 z hz h.1
    have hN0 : ∀ z ∈ U1, ¬ N.Adj A z := fun z hz h => hA_no_H_U1 z hz h.1
    change (crossingGraph H (switchCut c U1)).degree A = 3
    rw [switchCut_degree_out_unchanged H c U1 hA_not hF0 hN0]
    exact hAF3
  have hF1_A_to_F : ∀ z, F1.Adj A z → F.Adj A z ∧ z ∉ U1 := by
    intro z hAz
    have hz_not : z ∉ U1 := fun hz => hA_no_H_U1 z hz hAz.1
    have hF_Az : F.Adj A z := by
      refine ⟨hAz.1, ?_⟩
      have hne := hAz.2
      simp only [c1, switchCut, hA_not, hz_not, ↓reduceIte] at hne
      exact hne
    exact ⟨hF_Az, hz_not⟩
  have hconnF1 : F1.Connected := (maxCut_connected_iff hmax1).mp hconnH
  have hres := bipartite_single_quotient_tds_or_low_triple hHY
    (F := F1) (c := c1) (fun _ _ h => h.2) hconnF1 (hnoleaf c1 hmax1) hk2 hcardW
    hxy hxr1 hry1 hxF1 hrF1 hyF1 hF1_xX hXr hF1_yd hdr hXd hXF1_3 hdF1_3
    (fun u h1 h2 => by rw [hcomm_eq_A u h1 h2]; exact hAF1_3)
    (fun u1 u2 h1X h1d h2X h2d => (hcomm_eq_A u1 h1X h1d).trans (hcomm_eq_A u2 h2X h2d).symm)
  rcases hres with ⟨D, hD_tds, hD_card⟩ | ⟨u1, u2, u3, hu1_n, hu2_n, hu3_n, hu13, h12, h23, hd1, hd2, hd3⟩
  · exfalso
    have h2 := two_mul_k12IsolationNumber_le_of_tds hsub hmax1 hD_tds
    omega
  have hnot_s_mid1 : ∀ x' y', ¬ IsMiddleTriple H c1 x' s y' :=
    not_middle_of_high_neighbor hF1_sX hXF1_3
  have hA_in : u1 = A ∨ u2 = A ∨ u3 = A := by
    by_contra hnone
    push Not at hnone
    have hF1_d : ∀ u, u ≠ A → F1.degree u - (if F1.Adj u X ∧ F1.Adj u d then 1 else 0) = 2 →
        F1.degree u = 2 := by
      intro u huA hd
      have hno : ¬ (F1.Adj u X ∧ F1.Adj u d) := fun ⟨h1, h2⟩ =>
        huA (hcomm_eq_A u (F1.symm.symm _ _ h1) (F1.symm.symm _ _ h2))
      rw [if_neg hno, Nat.sub_zero] at hd
      exact hd
    have h1 := hF1_d u1 hnone.1 hd1
    have h2 := hF1_d u2 hnone.2.1 hd2
    have h3 := hF1_d u3 hnone.2.2 hd3
    have htype := maxCut_noleaf_triple_type htf hdeg hports hnoleaf hmax1 hu13 h12 h23 h1 h2 h3
    rcases htype with ⟨h1H, h2H, h3H⟩ | ⟨h1H, h2H, h3H⟩
    · have hmid_u : IsMiddleTriple H c1 u1 u2 u3 := ⟨hu13, h2H, h1H, h3H, h1, h2, h3, h12, h23⟩
      rcases ht_all u2 h2H with rfl | rfl | rfl
      · exact hu2_n (by simp)
      · exact hnot_s_mid1 u1 u3 hmid_u
      · exact ht_not_mid1 u1 u3 hmid_u
    · exact hno_end c1 hmax1 u1 u2 u3 ⟨hu13, h1H, h2H, h3H, h1, h2, h3, h12, h23⟩
  have hA_both : F1.Adj A X ∧ F1.Adj A d := by
    have hchk : ∀ u, u = A → F1.degree u - (if F1.Adj u X ∧ F1.Adj u d then 1 else 0) = 2 →
        F1.Adj A X ∧ F1.Adj A d := by
      intro u hu hd
      rw [hu] at hd
      by_cases hb : F1.Adj A X ∧ F1.Adj A d
      · exact hb
      · rw [if_neg hb, Nat.sub_zero] at hd; omega
    rcases hA_in with h | h | h
    · exact hchk u1 h hd1
    · exact hchk u2 h hd2
    · exact hchk u3 h hd3
  have hu2_ne_A : u2 ≠ A := by
    intro hu2A
    have hsub4 : ({X, d, u1, u3} : Finset {x : V | x ≠ v}) ⊆ F1.neighborFinset A := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [SimpleGraph.mem_neighborFinset]
      rcases hz with rfl | rfl | rfl | rfl
      · exact hA_both.1
      · exact hA_both.2
      · exact F1.symm.symm _ _ (hu2A ▸ h12)
      · exact hu2A ▸ h23
    have hcard4 : ({X, d, u1, u3} : Finset {x : V | x ≠ v}).card = 4 := by
      have hXu1 : X ≠ u1 := fun h => hu1_n (by rw [← h]; simp)
      have hXu3 : X ≠ u3 := fun h => hu3_n (by rw [← h]; simp)
      have hdu1 : d ≠ u1 := fun h => hu1_n (by rw [← h]; simp)
      have hdu3 : d ≠ u3 := fun h => hu3_n (by rw [← h]; simp)
      rw [Finset.card_insert_of_notMem (by simp [hXd, hXu1, hXu3]),
        Finset.card_insert_of_notMem (by simp [hdu1, hdu3]),
        Finset.card_pair hu13]
    have hle := Finset.card_le_card hsub4
    rw [hcard4, SimpleGraph.card_neighborFinset_eq_degree, hAF1_3] at hle
    omega
  have hF1_Au2 : F1.Adj A u2 := by
    rcases hA_in with rfl | h | rfl
    · exact h12
    · exact (hu2_ne_A h).elim
    · exact F1.symm.symm _ _ h23
  have hu2_F1_2 : F1.degree u2 = 2 := by
    have hno : ¬ (F1.Adj u2 X ∧ F1.Adj u2 d) := fun ⟨h1, h2⟩ =>
      hu2_ne_A (hcomm_eq_A u2 (F1.symm.symm _ _ h1) (F1.symm.symm _ _ h2))
    rw [if_neg hno, Nat.sub_zero] at hd2
    exact hd2
  obtain ⟨hF_Au2, hu2_not_U1⟩ := hF1_A_to_F u2 hF1_Au2
  obtain ⟨hF_Ad, _⟩ := hF1_A_to_F d hA_both.2
  have hu2_F_2 : F.degree u2 = 2 := by
    have hcu2 : c u2 = c x :=
      bool_eq_of_ne_ne (F.symm.symm _ _ hF_Au2).2 (by rw [hcAs, ← hcrs]; exact hcxr.symm)
    have hF_inter0 : (F.neighborFinset u2 ∩ U1).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro z hz
      have hzF : F.Adj u2 z := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hz).1
      have hzU : z ∈ U1 := (Finset.mem_inter.mp hz).2
      simp only [U1, Finset.mem_insert, Finset.mem_singleton] at hzU
      rcases hzU with hzx | hzr | hzy
      · rw [hzx] at hzF; exact hzF.2 hcu2
      · rw [hzr] at hzF
        have hnb_r : F.neighborFinset r = {x, y} :=
          neighborFinset_eq_pair_of_deg_two hrF hxy (F.symm.symm _ _ hxr) hry
        have hm : u2 ∈ F.neighborFinset r := (SimpleGraph.mem_neighborFinset _ _ _).mpr (F.symm.symm _ _ hzF)
        rw [hnb_r] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h <;> exact hu2_not_U1 (by rw [h]; simp [U1])
      · rw [hzy] at hzF; exact hzF.2 (hcu2.trans hcxy)
    have hdeg_out := switchCut_degree_out_add H c U1 hu2_not_U1
    have hge2 := hnoleaf c hmax u2
    change 2 ≤ F.degree u2 at hge2
    change F1.degree u2 + (F.neighborFinset u2 ∩ U1).card =
      F.degree u2 + (N.neighborFinset u2 ∩ U1).card at hdeg_out
    omega
  have hnbF_A : F.neighborFinset A = {X, d, u2} := by
    have hXu2 : X ≠ u2 := fun h => hu2_n (by rw [← h]; simp)
    have hdu2 : d ≠ u2 := fun h => hu2_n (by rw [← h]; simp)
    exact neighborFinset_eq_triple_of_deg_three hAF3 hXd hXu2 hdu2
      (F.symm.symm _ _ hXA) hF_Ad hF_Au2
  intro u ⟨hAu, hBu⟩
  have ⟨_, huF3⟩ := middle_ext_common_high_of_hge hHY hconnG htfG hcubicG htight v hconnH hnoleaf
    hge hmax hmid2 hXA hAs hYB hBs hAu hBu
  have hu_mem : u ∈ F.neighborFinset A := (SimpleGraph.mem_neighborFinset _ _ _).mpr hAu
  rw [hnbF_A] at hu_mem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem
  rcases hu_mem with huX | hud | huu2
  · rw [huX] at huF3; omega
  · rw [hud] at huF3; omega
  · rw [huu2] at huF3; change F.degree u2 = 3 at huF3; omega

/-- Simultaneous reduction when neither `{a, b}` nor `{A, B}` has a common crossing neighbor. -/
private lemma mated_simultaneous_zero_common
    (hHY : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      H.Connected → (∀ v : Fin n, 2 ≤ H.degree v) → (∃ v : Fin n, 3 ≤ H.degree v) →
      (∀ C₁ C₂ : (lowSubgraph H).ConnectedComponent,
        4 ≤ (lowCompVerts H C₁).card → 4 ≤ (lowCompVerts H C₂).card → C₁ = C₂) →
      2 * totalDominationNumber H ≤ n + hyChargedCount H)
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconnG : G.Connected) (htfG : G.CliqueFree 3) (hcubicG : G.IsRegularOfDegree 3)
    (htight : 4 * k12IsolationNumber G = Fintype.card V)
    (v : V)
    (hconnH : (G.induce {x : V | x ≠ v}).Connected)
    (hnoleaf : ∀ c' : {x : V | x ≠ v} → Bool,
      IsMaxCut (G.induce {x : V | x ≠ v}) c' →
      ∀ x, 2 ≤ (crossingGraph (G.induce {x : V | x ≠ v}) c').degree x)
    (hge : k12IsolationNumber G ≤ k12IsolationNumber (G.induce {x : V | x ≠ v}))
    {c : {x : V | x ≠ v} → Bool} (hmax : IsMaxCut (G.induce {x : V | x ≠ v}) c)
    {x r y a b X s Y A B : {x : V | x ≠ v}}
    (hmid1 : IsMiddleTriple (G.induce {x : V | x ≠ v}) c x r y)
    (hmid2 : IsMiddleTriple (G.induce {x : V | x ≠ v}) c X s Y) (hrs : r ≠ s)
    (hnot3 : ∀ {p x' y'}, p ≠ r → p ≠ s → ¬ IsMiddleTriple (G.induce {x : V | x ≠ v}) c x' p y')
    (hxa : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj x a) (har : a ≠ r)
    (hyb : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj y b) (hbr : b ≠ r)
    (hXA : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj X A) (hAs : A ≠ s)
    (hYB : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj Y B) (hBs : B ≠ s)
    (hcrs : c r = c s)
    (hno_ab : ∀ u, ¬ ((crossingGraph (G.induce {x : V | x ≠ v}) c).Adj a u ∧
      (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj b u))
    (hno_AB : ∀ u, ¬ ((crossingGraph (G.induce {x : V | x ≠ v}) c).Adj A u ∧
      (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj B u)) :
    False := by
  let H := G.induce {x : V | x ≠ v}
  let F := crossingGraph H c
  have hge' : k12IsolationNumber G ≤ k12IsolationNumber H := hge
  have hk2 : 2 ≤ k12IsolationNumber G := two_le_k12IsolationNumber_of_tight htfG hcubicG htight v
  have ⟨hxy, _, _, _, hxF, hrF, hyF, hxr, hry⟩ := hmid1
  have ⟨hXY, _, _, _, hXF, hsF, hYF, hXs, hsY⟩ := hmid2
  have htf := induce_ne_cliqueFree_three htfG v
  have hdeg := induce_ne_degree_two_or_three hcubicG v
  have hsub := induce_ne_subcubic hcubicG v
  have hports := induce_ne_ports_indep htfG hcubicG v
  have hcardW : Fintype.card {x : V | x ≠ v} = 4 * k12IsolationNumber G - 1 := by
    have := induce_ne_card v; omega
  obtain ⟨_, hno_end_imp⟩ :=
    disjoint_ext_pairs_and_no_endport hHY hconnG htfG hcubicG htight v hconnH hnoleaf hge
  obtain ⟨_, hno_end⟩ := hno_end_imp ⟨c, hmax, x, r, y, X, s, Y, hmid1, hmid2, hrs⟩
  obtain ⟨haF3, hbF3, _, _, _, _, hab, _, _, _, _⟩ :=
    middleTriple_ext_props htf hdeg hports hnoleaf hmax hmid1 hxa har hyb hbr
  obtain ⟨hAF3, hBF3, _, _, _, _, hAB, _, _, _, _⟩ :=
    middleTriple_ext_props htf hdeg hports hnoleaf hmax hmid2 hXA hAs hYB hBs
  have hdisj := mated_blocks_disjoint hHY hconnG htfG hcubicG htight v hconnH hnoleaf hge
    hmax hmid1 hmid2 hrs hxa har hyb hbr hXA hAs hYB hBs hcrs
  have hres := bipartite_double_quotient_tds_or_low_triple hHY
    (F := F) (c := c) (fun _ _ h => h.2) ((maxCut_connected_iff hmax).mp hconnH) (hnoleaf c hmax)
    hcardW hxy hxr hry hxF hrF hyF hxa har hyb hbr hab haF3 hbF3
    hXY hXs hsY hXF hsF hYF hXA hAs hYB hBs hAB hAF3 hBF3
    hcrs hdisj hno_ab
    (fun u h1 h2 => (hno_AB u ⟨h1, h2⟩).elim)
    (fun u1 _ h1 h2 _ _ => (hno_AB u1 ⟨h1, h2⟩).elim)
  rcases hres with ⟨D, hD_tds, hD_card⟩ | ⟨u1, u2, u3, _, _, hu2_1, hu2_2, _, _, hu13, h12, h23, hd1, hd2, hd3⟩
  · have h2 := two_mul_k12IsolationNumber_le_of_tds hsub hmax hD_tds
    omega
  · have hsimp : ∀ u, F.degree u - (if F.Adj u A ∧ F.Adj u B then 1 else 0) = 2 → F.degree u = 2 := by
      intro u hd
      have hno : ¬ (F.Adj u A ∧ F.Adj u B) := fun ⟨h1, h2⟩ =>
        hno_AB u ⟨F.symm.symm _ _ h1, F.symm.symm _ _ h2⟩
      rw [if_neg hno, Nat.sub_zero] at hd; exact hd
    have h1 := hsimp u1 hd1
    have h2 := hsimp u2 hd2
    have h3 := hsimp u3 hd3
    have htype := maxCut_noleaf_triple_type htf hdeg hports hnoleaf hmax hu13 h12 h23 h1 h2 h3
    rcases htype with ⟨h1H, h2H, h3H⟩ | ⟨h1H, h2H, h3H⟩
    · have hu2r : u2 ≠ r := fun h => hu2_1 (by rw [h]; simp)
      have hu2s : u2 ≠ s := fun h => hu2_2 (by rw [h]; simp)
      exact hnot3 hu2r hu2s ⟨hu13, h2H, h1H, h3H, h1, h2, h3, h12, h23⟩
    · exact hno_end c hmax u1 u2 u3 ⟨hu13, h1H, h2H, h3H, h1, h2, h3, h12, h23⟩

/-- Subcase 2a of `prop:mated`: when `{a, b}` has no common crossing neighbor, `{A, B}` has at most
one common crossing neighbor, and third port `t` is crossing-adjacent to `h ∈ {a, b}`. -/
private lemma mated_subcase_unique_common
    (hHY : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      H.Connected → (∀ v : Fin n, 2 ≤ H.degree v) → (∃ v : Fin n, 3 ≤ H.degree v) →
      (∀ C₁ C₂ : (lowSubgraph H).ConnectedComponent,
        4 ≤ (lowCompVerts H C₁).card → 4 ≤ (lowCompVerts H C₂).card → C₁ = C₂) →
      2 * totalDominationNumber H ≤ n + hyChargedCount H)
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconnG : G.Connected) (htfG : G.CliqueFree 3) (hcubicG : G.IsRegularOfDegree 3)
    (htight : 4 * k12IsolationNumber G = Fintype.card V)
    (v : V)
    (hconnH : (G.induce {x : V | x ≠ v}).Connected)
    (hnoleaf : ∀ c' : {x : V | x ≠ v} → Bool,
      IsMaxCut (G.induce {x : V | x ≠ v}) c' →
      ∀ x, 2 ≤ (crossingGraph (G.induce {x : V | x ≠ v}) c').degree x)
    (hge : k12IsolationNumber G ≤ k12IsolationNumber (G.induce {x : V | x ≠ v}))
    {c : {x : V | x ≠ v} → Bool} (hmax : IsMaxCut (G.induce {x : V | x ≠ v}) c)
    {x r y a b X s Y A B t h : {x : V | x ≠ v}}
    (hmid1 : IsMiddleTriple (G.induce {x : V | x ≠ v}) c x r y)
    (hmid2 : IsMiddleTriple (G.induce {x : V | x ≠ v}) c X s Y) (hrs : r ≠ s)
    (hnot3 : ∀ {p x' y'}, p ≠ r → p ≠ s → ¬ IsMiddleTriple (G.induce {x : V | x ≠ v}) c x' p y')
    (hxa : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj x a) (har : a ≠ r)
    (hyb : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj y b) (hbr : b ≠ r)
    (hXA : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj X A) (hAs : A ≠ s)
    (hYB : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj Y B) (hBs : B ≠ s)
    (hxX : (noncrossingGraph (G.induce {x : V | x ≠ v}) c).Adj x X)
    (htH : (G.induce {x : V | x ≠ v}).degree t = 2)
    (ht_all : ∀ p, (G.induce {x : V | x ≠ v}).degree p = 2 → p = r ∨ p = s ∨ p = t)
    (hh_ab : h = a ∨ h = b)
    (hth : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj t h)
    (hno_ab : ∀ u, ¬ ((crossingGraph (G.induce {x : V | x ≠ v}) c).Adj a u ∧
      (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj b u))
    (hAB_uniq : ∀ u1 u2,
      (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj A u1 →
      (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj B u1 →
      (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj A u2 →
      (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj B u2 → u1 = u2) :
    False := by
  let H := G.induce {x : V | x ≠ v}
  let F := crossingGraph H c
  let N := noncrossingGraph H c
  have hge' : k12IsolationNumber G ≤ k12IsolationNumber H := hge
  have ⟨hxy, hrH, hxH, hyH, hxF, hrF, hyF, hxr, hry⟩ := hmid1
  have ⟨hXY, hsH, hXH, hYH, hXF, hsF, hYF, hXs, hsY⟩ := hmid2
  have htf := induce_ne_cliqueFree_three htfG v
  have hdeg := induce_ne_degree_two_or_three hcubicG v
  have hsub := induce_ne_subcubic hcubicG v
  have hports := induce_ne_ports_indep htfG hcubicG v
  have hk2 : 2 ≤ k12IsolationNumber G := two_le_k12IsolationNumber_of_tight htfG hcubicG htight v
  have hcardW : Fintype.card {x : V | x ≠ v} = 4 * k12IsolationNumber G - 1 := by
    have := induce_ne_card v; omega
  obtain ⟨_, hno_end_imp⟩ :=
    disjoint_ext_pairs_and_no_endport hHY hconnG htfG hcubicG htight v hconnH hnoleaf hge
  obtain ⟨_, hno_end⟩ := hno_end_imp ⟨c, hmax, x, r, y, X, s, Y, hmid1, hmid2, hrs⟩
  obtain ⟨haF3, hbF3, _, _, haN0, hbN0, hab, hcxy, hcar, hcbr, hcxr⟩ :=
    middleTriple_ext_props htf hdeg hports hnoleaf hmax hmid1 hxa har hyb hbr
  obtain ⟨hAF3, hBF3, _, _, hAN0, hBN0, hAB, hcXY, hcAs, hcBs, hcXs⟩ :=
    middleTriple_ext_props htf hdeg hports hnoleaf hmax hmid2 hXA hAs hYB hBs
  have hcrs : c r = c s := bool_eq_of_ne_ne hcxr.symm (hxX.2.symm ▸ hcXs)
  have hdisj := mated_blocks_disjoint hHY hconnG htfG hcubicG htight v hconnH hnoleaf hge
    hmax hmid1 hmid2 hrs hxa har hyb hbr hXA hAs hYB hBs hcrs
  have hAB_hi : ∀ u, F.Adj A u → F.Adj B u → F.degree u = 3 :=
    fun u h1 h2 => (middle_ext_common_high_of_hge hHY hconnG htfG hcubicG htight v hconnH hnoleaf
      hge hmax hmid2 hXA hAs hYB hBs h1 h2).2
  have hres := bipartite_double_quotient_tds_or_low_triple hHY
    (F := F) (c := c) (fun _ _ h => h.2) ((maxCut_connected_iff hmax).mp hconnH) (hnoleaf c hmax)
    hcardW hxy hxr hry hxF hrF hyF hxa har hyb hbr hab haF3 hbF3
    hXY hXs hsY hXF hsF hYF hXA hAs hYB hBs hAB hAF3 hBF3
    hcrs hdisj hno_ab hAB_hi hAB_uniq
  rcases hres with ⟨D, hD_tds, hD_card⟩ |
      ⟨u1, u2, u3, hu1_1, hu1_2, hu2_1, hu2_2, hu3_1, hu3_2, hu13, h12, h23, hd1, hd2, hd3⟩
  · have h2 := two_mul_k12IsolationNumber_le_of_tds hsub hmax hD_tds
    omega
  have hsome_comm : (F.Adj A u1 ∧ F.Adj B u1) ∨ (F.Adj A u2 ∧ F.Adj B u2) ∨ (F.Adj A u3 ∧ F.Adj B u3) := by
    by_contra hnone
    push Not at hnone
    have hsimp : ∀ u, (F.Adj A u → ¬ F.Adj B u) →
        F.degree u - (if F.Adj u A ∧ F.Adj u B then 1 else 0) = 2 → F.degree u = 2 := by
      intro u hnu hd
      have hno : ¬ (F.Adj u A ∧ F.Adj u B) := fun ⟨h1, h2⟩ =>
        hnu (F.symm.symm _ _ h1) (F.symm.symm _ _ h2)
      rw [if_neg hno, Nat.sub_zero] at hd; exact hd
    have h1 := hsimp u1 hnone.1 hd1
    have h2 := hsimp u2 hnone.2.1 hd2
    have h3 := hsimp u3 hnone.2.2 hd3
    have htype := maxCut_noleaf_triple_type htf hdeg hports hnoleaf hmax hu13 h12 h23 h1 h2 h3
    rcases htype with ⟨h1H, h2H, h3H⟩ | ⟨h1H, h2H, h3H⟩
    · exact hnot3 (fun hEq => hu2_1 (by rw [hEq]; simp)) (fun hEq => hu2_2 (by rw [hEq]; simp))
        ⟨hu13, h2H, h1H, h3H, h1, h2, h3, h12, h23⟩
    · exact hno_end c hmax u1 u2 u3 ⟨hu13, h1H, h2H, h3H, h1, h2, h3, h12, h23⟩
  have hu2_not_comm : ¬ (F.Adj A u2 ∧ F.Adj B u2) := by
    rintro ⟨hAu2, hBu2⟩
    have hu2F3 := hAB_hi u2 hAu2 hBu2
    have hsub4 : ({A, B, u1, u3} : Finset {x : V | x ≠ v}) ⊆ F.neighborFinset u2 := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [SimpleGraph.mem_neighborFinset]
      rcases hz with rfl | rfl | rfl | rfl
      · exact F.symm.symm _ _ hAu2
      · exact F.symm.symm _ _ hBu2
      · exact F.symm.symm _ _ h12
      · exact h23
    have hcard4 : ({A, B, u1, u3} : Finset {x : V | x ≠ v}).card = 4 := by
      have hAu1 : A ≠ u1 := fun hEq => hu1_2 (by rw [← hEq]; simp)
      have hAu3 : A ≠ u3 := fun hEq => hu3_2 (by rw [← hEq]; simp)
      have hBu1 : B ≠ u1 := fun hEq => hu1_2 (by rw [← hEq]; simp)
      have hBu3 : B ≠ u3 := fun hEq => hu3_2 (by rw [← hEq]; simp)
      rw [Finset.card_insert_of_notMem (by simp [hAB, hAu1, hAu3]),
        Finset.card_insert_of_notMem (by simp [hBu1, hBu3]),
        Finset.card_pair hu13]
    have hle := Finset.card_le_card hsub4
    rw [hcard4, SimpleGraph.card_neighborFinset_eq_degree, hu2F3] at hle
    omega
  obtain ⟨u, hu_1, hu_2, hAu, hBu, huw⟩ : ∃ u,
      u ∉ ({x, r, y, a, b} : Finset {x : V | x ≠ v}) ∧
      u ∉ ({X, s, Y, A, B} : Finset {x : V | x ≠ v}) ∧
      F.Adj A u ∧ F.Adj B u ∧ F.Adj u u2 := by
    rcases hsome_comm with ⟨h1, h2⟩ | h0 | ⟨h1, h2⟩
    · exact ⟨u1, hu1_1, hu1_2, h1, h2, h12⟩
    · exact (hu2_not_comm h0).elim
    · exact ⟨u3, hu3_1, hu3_2, h1, h2, F.symm.symm _ _ h23⟩
  have hu2_F2 : F.degree u2 = 2 := by
    have hno : ¬ (F.Adj u2 A ∧ F.Adj u2 B) := fun ⟨h1, h2⟩ =>
      hu2_not_comm ⟨F.symm.symm _ _ h1, F.symm.symm _ _ h2⟩
    rw [if_neg hno, Nat.sub_zero] at hd2; exact hd2
  have hu_hi := middle_ext_common_high_of_hge hHY hconnG htfG hcubicG htight v hconnH hnoleaf
    hge hmax hmid2 hXA hAs hYB hBs hAu hBu
  have huN0 : N.degree u = 0 := (noleaf_high_is_ordinary hdeg hu_hi.2).2
  have hcu2 : c u2 = c s := bool_eq_of_ne_ne huw.2.symm (by rw [← hcAs]; exact hAu.2.symm)
  have hch_r : c h = c r := by rcases hh_ab with rfl | rfl; exact hcar; exact hcbr
  have hct_ne_s : c t ≠ c s := by rw [← hcrs, ← hch_r]; exact hth.2
  have hu2_t : u2 ≠ t := fun hEq => hct_ne_s (hEq ▸ hcu2)
  have hu2_r : u2 ≠ r := fun hEq => hu2_1 (by rw [hEq]; simp)
  have hu2_s : u2 ≠ s := fun hEq => hu2_2 (by rw [hEq]; simp)
  have hu2_H3 : H.degree u2 = 3 := by
    rcases hdeg u2 with hw2 | hw3
    · rcases ht_all u2 hw2 with h1 | h2 | h3
      · exact (hu2_r h1).elim
      · exact (hu2_s h2).elim
      · exact (hu2_t h3).elim
    · exact hw3
  obtain ⟨mw, hmwN, _, _, _⟩ := noleaf_low_ordinary_exists_mate hdeg (hnoleaf c hmax) hu2_H3 hu2_F2
  obtain ⟨mY, hmYN, _, _, _⟩ := noleaf_low_ordinary_exists_mate hdeg (hnoleaf c hmax) hYH hYF
  let U : Finset {x : V | x ≠ v} := {X, s, Y, A, B, u, u2}
  have hu2_u : u2 ≠ u := (F.ne_of_adj huw).symm
  have hX_nb : F.neighborFinset X = {s, A} := neighborFinset_eq_pair_of_deg_two hXF hAs.symm hXs hXA
  have hs_nb : F.neighborFinset s = {X, Y} :=
    neighborFinset_eq_pair_of_deg_two hsF hXY (F.symm.symm _ _ hXs) hsY
  have hY_nb : F.neighborFinset Y = {s, B} :=
    neighborFinset_eq_pair_of_deg_two hYF hBs.symm (F.symm.symm _ _ hsY) hYB
  have hu_nb : F.neighborFinset u = {A, B, u2} := by
    have hAu2 : A ≠ u2 := fun hEq => hu2_2 (by rw [← hEq]; simp)
    have hBu2 : B ≠ u2 := fun hEq => hu2_2 (by rw [← hEq]; simp)
    exact neighborFinset_eq_triple_of_deg_three hu_hi.2 hAB hAu2 hBu2
      (F.symm.symm _ _ hAu) (F.symm.symm _ _ hBu) huw
  have hF_X0 : (F.neighborFinset X \ U).card = 0 := by
    rw [hX_nb, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp [U]
  have hF_s0 : (F.neighborFinset s \ U).card = 0 := by
    rw [hs_nb, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp [U]
  have hF_Y0 : (F.neighborFinset Y \ U).card = 0 := by
    rw [hY_nb, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp [U]
  have hF_u0 : (F.neighborFinset u \ U).card = 0 := by
    rw [hu_nb, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> simp [U]
  have hF_A1 : (F.neighborFinset A \ U).card ≤ 1 := by
    have hXu : X ≠ u := fun hEq => hu_2 (by rw [← hEq]; simp)
    have hsub2 : ({X, u} : Finset _) ⊆ F.neighborFinset A ∩ U := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
      rcases hz with rfl | rfl
      · exact ⟨F.symm.symm _ _ hXA, by simp [U]⟩
      · exact ⟨hAu, by simp [U]⟩
    have h2 : 2 ≤ (F.neighborFinset A ∩ U).card := by
      calc 2 = ({X, u} : Finset _).card := (Finset.card_pair hXu).symm
        _ ≤ _ := Finset.card_le_card hsub2
    have hp := Finset.card_inter_add_card_sdiff (F.neighborFinset A) U
    rw [SimpleGraph.card_neighborFinset_eq_degree, hAF3] at hp; omega
  have hF_B1 : (F.neighborFinset B \ U).card ≤ 1 := by
    have hYu : Y ≠ u := fun hEq => hu_2 (by rw [← hEq]; simp)
    have hsub2 : ({Y, u} : Finset _) ⊆ F.neighborFinset B ∩ U := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
      rcases hz with rfl | rfl
      · exact ⟨F.symm.symm _ _ hYB, by simp [U]⟩
      · exact ⟨hBu, by simp [U]⟩
    have h2 : 2 ≤ (F.neighborFinset B ∩ U).card := by
      calc 2 = ({Y, u} : Finset _).card := (Finset.card_pair hYu).symm
        _ ≤ _ := Finset.card_le_card hsub2
    have hp := Finset.card_inter_add_card_sdiff (F.neighborFinset B) U
    rw [SimpleGraph.card_neighborFinset_eq_degree, hBF3] at hp; omega
  have hF_u2_1 : (F.neighborFinset u2 \ U).card ≤ 1 := by
    have h1 : 1 ≤ (F.neighborFinset u2 ∩ U).card :=
      Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr (F.symm.symm _ _ huw), by simp [U]⟩⟩
    have hp := Finset.card_inter_add_card_sdiff (F.neighborFinset u2) U
    rw [SimpleGraph.card_neighborFinset_eq_degree, hu2_F2] at hp; omega
  have hX_n : X ∉ ({s, Y, A, B, u, u2} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨F.ne_of_adj hXs, hXY, F.ne_of_adj hXA,
      fun hEq => hcXs (by rw [hEq, hcBs]), fun hEq => hu_2 (by rw [← hEq]; simp),
      fun hEq => hu2_2 (by rw [← hEq]; simp)⟩
  have hs_n : s ∉ ({Y, A, B, u, u2} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨F.ne_of_adj hsY, hAs.symm, hBs.symm, fun hEq => hu_2 (by rw [← hEq]; simp), hu2_s.symm⟩
  have hY_n : Y ∉ ({A, B, u, u2} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun hEq => hcXs (hcXY.trans (by rw [hEq, hcAs])), F.ne_of_adj hYB,
      fun hEq => hu_2 (by rw [← hEq]; simp), fun hEq => hu2_2 (by rw [← hEq]; simp)⟩
  have hA_n : A ∉ ({B, u, u2} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hAB, fun hEq => hu_2 (by rw [← hEq]; simp), fun hEq => hu2_2 (by rw [← hEq]; simp)⟩
  have hB_n : B ∉ ({u, u2} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun hEq => hu_2 (by rw [← hEq]; simp), fun hEq => hu2_2 (by rw [← hEq]; simp)⟩
  have hsum_U : ∀ f : {x : V | x ≠ v} → ℕ,
      ∑ z ∈ U, f z = f X + f s + f Y + f A + f B + f u + f u2 := by
    intro f
    change ∑ z ∈ insert X (insert s (insert Y (insert A (insert B ({u, u2} : Finset _))))), f z = _
    rw [Finset.sum_insert hX_n, Finset.sum_insert hs_n, Finset.sum_insert hY_n,
      Finset.sum_insert hA_n, Finset.sum_insert hB_n, Finset.sum_pair hu2_u.symm]
    omega
  have hnot_U_of_block1 : ∀ z, z ∈ ({x, r, y, a, b} : Finset {x : V | x ≠ v}) → z ∉ U := by
    intro z hz hmem
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Finset.disjoint_left.mp hdisj hz (by simp)
    · exact Finset.disjoint_left.mp hdisj hz (by simp)
    · exact Finset.disjoint_left.mp hdisj hz (by simp)
    · exact Finset.disjoint_left.mp hdisj hz (by simp)
    · exact Finset.disjoint_left.mp hdisj hz (by simp)
    · exact hu_1 hz
    · exact hu2_1 hz
  have hx_not_U : x ∉ U := hnot_U_of_block1 x (by simp)
  have hr_not_U : r ∉ U := hnot_U_of_block1 r (by simp)
  have ha_not_U : a ∉ U := hnot_U_of_block1 a (by simp)
  have hb_not_U : b ∉ U := hnot_U_of_block1 b (by simp)
  have hmY_not_U : mY ∉ U := by
    simp only [U, Finset.mem_insert, Finset.mem_singleton, not_or]
    have hcmY : c mY = c X := hmYN.2.symm.trans hcXY.symm
    refine ⟨fun hEq => not_adj_of_cliqueFree_three htf hXs.1 hsY.1 (H.symm.symm _ _ (hEq ▸ hmYN.1)),
      fun hEq => hcXs (hcmY.symm.trans (hEq ▸ rfl)),
      (N.ne_of_adj hmYN).symm,
      fun hEq => hcXs (hcmY.symm.trans (by rw [hEq, hcAs])),
      fun hEq => hcXs (hcmY.symm.trans (by rw [hEq, hcBs])),
      fun hEq => by
        have hpos : 0 < N.degree u := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨Y, (SimpleGraph.mem_neighborFinset _ _ _).mpr (hEq ▸ N.symm.symm _ _ hmYN)⟩
        omega,
      fun hEq => hcXs (hcmY.symm.trans (by rw [hEq, hcu2]))⟩
  have hmw_not_U : mw ∉ U := by
    have hsN0 : N.degree s = 0 := (noleaf_port_nc_deg_zero (hnoleaf c hmax) hsH).2
    have hAN0' : N.degree A = 0 := hAN0
    have hBN0' : N.degree B = 0 := hBN0
    have hpos_of_eq : ∀ z, mw = z → N.degree z = 0 → False := fun z hz hz0 => by
      have hpos : 0 < N.degree z := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨u2, (SimpleGraph.mem_neighborFinset _ _ _).mpr (hz ▸ N.symm.symm _ _ hmwN)⟩
      omega
    simp only [U, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun hEq => hcXs (by rw [← hEq, ← hmwN.2, hcu2]),
      fun hEq => hpos_of_eq s hEq hsN0,
      fun hEq => hcXs (hcXY.trans (by rw [← hEq, ← hmwN.2, hcu2])),
      fun hEq => hpos_of_eq A hEq hAN0',
      fun hEq => hpos_of_eq B hEq hBN0',
      fun hEq => hpos_of_eq u hEq huN0,
      (N.ne_of_adj hmwN).symm⟩
  have hN_X1 : 1 ≤ (N.neighborFinset X \ U).card :=
    Finset.card_pos.mpr ⟨x, Finset.mem_sdiff.mpr
      ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr (N.symm.symm _ _ hxX), hx_not_U⟩⟩
  have hN_Y1 : 1 ≤ (N.neighborFinset Y \ U).card :=
    Finset.card_pos.mpr ⟨mY, Finset.mem_sdiff.mpr
      ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hmYN, hmY_not_U⟩⟩
  have hN_u2_1 : 1 ≤ (N.neighborFinset u2 \ U).card :=
    Finset.card_pos.mpr ⟨mw, Finset.mem_sdiff.mpr
      ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hmwN, hmw_not_U⟩⟩
  have hbd_le : ∑ z ∈ U, (F.neighborFinset z \ U).card ≤
      ∑ z ∈ U, (N.neighborFinset z \ U).card := by
    rw [hsum_U, hsum_U]; omega
  have hmax' : IsMaxCut H (switchCut c U) := isMaxCut_switchCut_of_boundary_le hmax U hbd_le
  let c' := switchCut c U
  let F' := crossingGraph H c'
  have hXF'_3 : F'.degree X = 3 := by
    have hdegX := switchCut_degree_in_add H c U (x := X) (by simp [U])
    have hXF_eq : F.degree X = 2 := hXF
    have hle : F'.degree X ≤ 3 := by
      have := degree_crossing_add_noncrossing H c' X
      change F'.degree X + (noncrossingGraph H c').degree X = H.degree X at this
      have hXH' : H.degree X = 3 := hXH
      omega
    change F'.degree X + (F.neighborFinset X \ U).card =
      F.degree X + (N.neighborFinset X \ U).card at hdegX
    omega
  have hF'_sX : F'.Adj s X :=
    (switchCut_crossing_adj_in_in (by simp [U]) (by simp [U])).mpr (F.symm.symm _ _ hXs)
  have hnot_s' : ∀ x' y', ¬ IsMiddleTriple H c' x' s y' :=
    not_middle_of_high_neighbor hF'_sX hXF'_3
  have hxF'_3 : F'.degree x = 3 := by
    have hnb_x : F.neighborFinset x = {r, a} := neighborFinset_eq_pair_of_deg_two hxF har.symm hxr hxa
    have hF_x_inter : (F.neighborFinset x ∩ U).card = 0 := by
      rw [hnb_x, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro z hz; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz.1 with rfl | rfl
      · exact hr_not_U hz.2
      · exact ha_not_U hz.2
    have hN_x_inter : 1 ≤ (N.neighborFinset x ∩ U).card :=
      Finset.card_pos.mpr ⟨X, Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hxX, by simp [U]⟩⟩
    have hdegx := switchCut_degree_out_add H c U hx_not_U
    have hxF_eq : F.degree x = 2 := hxF
    have hle : F'.degree x ≤ 3 := by
      have := degree_crossing_add_noncrossing H c' x
      change F'.degree x + (noncrossingGraph H c').degree x = H.degree x at this
      have hxH' : H.degree x = 3 := hxH
      omega
    change F'.degree x + (F.neighborFinset x ∩ U).card =
      F.degree x + (N.neighborFinset x ∩ U).card at hdegx
    omega
  have hF'_rx : F'.Adj r x :=
    (switchCut_crossing_adj_out_out hr_not_U hx_not_U).mpr (F.symm.symm _ _ hxr)
  have hnot_r' : ∀ x' y', ¬ IsMiddleTriple H c' x' r y' :=
    not_middle_of_high_neighbor hF'_rx hxF'_3
  have hh_not_U : h ∉ U := by rcases hh_ab with rfl | rfl; exact ha_not_U; exact hb_not_U
  have hhF3 : F.degree h = 3 := by rcases hh_ab with rfl | rfl; exact haF3; exact hbF3
  have hhN0 : N.degree h = 0 := by rcases hh_ab with rfl | rfl; exact haN0; exact hbN0
  have ht_not_U : t ∉ U := by
    simp only [U, Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun hEq => by rw [← hEq] at hXH; omega,
      fun hEq => hct_ne_s (hEq ▸ rfl),
      fun hEq => by rw [← hEq] at hYH; omega,
      fun hEq => hct_ne_s (hEq ▸ hcAs),
      fun hEq => hct_ne_s (hEq ▸ hcBs),
      fun hEq => by have := hu_hi.1; rw [← hEq] at this; omega,
      hu2_t.symm⟩
  have hhF'_3 : F'.degree h = 3 := by
    have hF0 : ∀ z ∈ U, ¬ F.Adj h z := by
      intro z hz hhz
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h1 | h1 | h1 | h1 | h1 | h1 | h1
      · rw [h1] at hhz
        have hm : h ∈ F.neighborFinset X := (SimpleGraph.mem_neighborFinset _ _ _).mpr (F.symm.symm _ _ hhz)
        rw [hX_nb] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h2 | h2 <;> exact hh_not_U (by rw [h2]; simp [U])
      · rw [h1] at hhz; exact hhz.2 (hch_r.trans hcrs)
      · rw [h1] at hhz
        have hm : h ∈ F.neighborFinset Y := (SimpleGraph.mem_neighborFinset _ _ _).mpr (F.symm.symm _ _ hhz)
        rw [hY_nb] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h2 | h2 <;> exact hh_not_U (by rw [h2]; simp [U])
      · rw [h1] at hhz; exact hhz.2 (hch_r.trans (hcrs.trans hcAs.symm))
      · rw [h1] at hhz; exact hhz.2 (hch_r.trans (hcrs.trans hcBs.symm))
      · rw [h1] at hhz
        have hm : h ∈ F.neighborFinset u := (SimpleGraph.mem_neighborFinset _ _ _).mpr (F.symm.symm _ _ hhz)
        rw [hu_nb] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h2 | h2 | h2 <;> exact hh_not_U (by rw [h2]; simp [U])
      · rw [h1] at hhz; exact hhz.2 (hch_r.trans (hcrs.trans hcu2.symm))
    have hN0 : ∀ z ∈ U, ¬ N.Adj h z := fun z _ hhz => by
      have hpos : 0 < N.degree h := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨z, (SimpleGraph.mem_neighborFinset _ _ _).mpr hhz⟩
      omega
    change (crossingGraph H (switchCut c U)).degree h = 3
    rw [switchCut_degree_out_unchanged H c U hh_not_U hF0 hN0]
    exact hhF3
  have hF'_th : F'.Adj t h := (switchCut_crossing_adj_out_out ht_not_U hh_not_U).mpr hth
  have hnot_t' : ∀ x' y', ¬ IsMiddleTriple H c' x' t y' :=
    not_middle_of_high_neighbor hF'_th hhF'_3
  have hnomid' : ∀ x' p y', ¬ IsMiddleTriple H c' x' p y' := by
    intro x' p y' hmid
    rcases ht_all p hmid.2.1 with rfl | rfl | rfl
    · exact hnot_r' x' y' hmid
    · exact hnot_s' x' y' hmid
    · exact hnot_t' x' y' hmid
  have hlt := zero_low_triples_solve hHY htfG hcubicG htight v hconnH hnoleaf
    hmax' hnomid' (hno_end c' hmax')
  omega

/-- Oriented Subcase 2b of `prop:mated`. -/
private lemma mated_subcase_two_common_oriented
    (hHY : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      H.Connected → (∀ v : Fin n, 2 ≤ H.degree v) → (∃ v : Fin n, 3 ≤ H.degree v) →
      (∀ C₁ C₂ : (lowSubgraph H).ConnectedComponent,
        4 ≤ (lowCompVerts H C₁).card → 4 ≤ (lowCompVerts H C₂).card → C₁ = C₂) →
      2 * totalDominationNumber H ≤ n + hyChargedCount H)
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconnG : G.Connected) (htfG : G.CliqueFree 3) (hcubicG : G.IsRegularOfDegree 3)
    (htight : 4 * k12IsolationNumber G = Fintype.card V)
    (v : V)
    (hconnH : (G.induce {x : V | x ≠ v}).Connected)
    (hnoleaf : ∀ c' : {x : V | x ≠ v} → Bool,
      IsMaxCut (G.induce {x : V | x ≠ v}) c' →
      ∀ x, 2 ≤ (crossingGraph (G.induce {x : V | x ≠ v}) c').degree x)
    (hge : k12IsolationNumber G ≤ k12IsolationNumber (G.induce {x : V | x ≠ v}))
    {c : {x : V | x ≠ v} → Bool} (hmax : IsMaxCut (G.induce {x : V | x ≠ v}) c)
    {x r y a b X s Y A B t h j u u' : {x : V | x ≠ v}}
    (hmid1 : IsMiddleTriple (G.induce {x : V | x ≠ v}) c x r y)
    (hmid2 : IsMiddleTriple (G.induce {x : V | x ≠ v}) c X s Y) (hrs : r ≠ s)
    (hxa : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj x a) (har : a ≠ r)
    (hyb : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj y b) (hbr : b ≠ r)
    (hXA : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj X A) (hAs : A ≠ s)
    (hYB : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj Y B) (hBs : B ≠ s)
    (hxX : (noncrossingGraph (G.induce {x : V | x ≠ v}) c).Adj x X)
    (htH : (G.induce {x : V | x ≠ v}).degree t = 2) (htr : t ≠ r) (hts : t ≠ s)
    (ht_all : ∀ p, (G.induce {x : V | x ≠ v}).degree p = 2 → p = r ∨ p = s ∨ p = t)
    (hh_ab : h = a ∨ h = b)
    (hth : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj t h)
    (htj : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj t j)
    (hjH3 : (G.induce {x : V | x ≠ v}).degree j = 3)
    (hjF2 : (crossingGraph (G.induce {x : V | x ≠ v}) c).degree j = 2)
    (hAu : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj A u)
    (hBu : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj B u)
    (hAu' : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj A u')
    (hBu' : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj B u')
    (huu' : u ≠ u')
    (huh : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj u h)
    (hju_not : ¬ (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj j u)
    (hju'_not : ¬ (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj j u') :
    False := by
  let H := G.induce {x : V | x ≠ v}
  let F := crossingGraph H c
  let N := noncrossingGraph H c
  have ⟨hxy, hrH, hxH, hyH, hxF, hrF, hyF, hxr, hry⟩ := hmid1
  have ⟨hXY, hsH, hXH, hYH, hXF, hsF, hYF, hXs, hsY⟩ := hmid2
  have htf := induce_ne_cliqueFree_three htfG v
  have hdeg := induce_ne_degree_two_or_three hcubicG v
  have hports := induce_ne_ports_indep htfG hcubicG v
  have hk2 : 2 ≤ k12IsolationNumber G := two_le_k12IsolationNumber_of_tight htfG hcubicG htight v
  obtain ⟨hdisj_ext, _⟩ :=
    disjoint_ext_pairs_and_no_endport hHY hconnG htfG hcubicG htight v hconnH hnoleaf hge
  obtain ⟨haF3, hbF3, haH, hbH, _, _, _, hcxy, hcar, hcbr, hcxr⟩ :=
    middleTriple_ext_props htf hdeg hports hnoleaf hmax hmid1 hxa har hyb hbr
  obtain ⟨hAF3, hBF3, _, _, _, _, hAB, hcXY, hcAs, hcBs, hcXs⟩ :=
    middleTriple_ext_props htf hdeg hports hnoleaf hmax hmid2 hXA hAs hYB hBs
  have hcrs : c r = c s := bool_eq_of_ne_ne hcxr.symm (hxX.2.symm ▸ hcXs)
  have hdisj := mated_blocks_disjoint hHY hconnG htfG hcubicG htight v hconnH hnoleaf hge
    hmax hmid1 hmid2 hrs hxa har hyb hbr hXA hAs hYB hBs hcrs
  have hu_hi := middle_ext_common_high_of_hge hHY hconnG htfG hcubicG htight v hconnH hnoleaf
    hge hmax hmid2 hXA hAs hYB hBs hAu hBu
  have hu'_hi := middle_ext_common_high_of_hge hHY hconnG htfG hcubicG htight v hconnH hnoleaf
    hge hmax hmid2 hXA hAs hYB hBs hAu' hBu'
  have hhF3 : F.degree h = 3 := by rcases hh_ab with rfl | rfl; exact haF3; exact hbF3
  have hhH3 : H.degree h = 3 := by rcases hh_ab with rfl | rfl; exact haH; exact hbH
  have hch_r : c h = c r := by rcases hh_ab with rfl | rfl; exact hcar; exact hcbr
  have hct_x : c t = c x := bool_eq_of_ne_ne hth.2 (hch_r ▸ hcxr.symm)
  have hcj_r : c j = c r := bool_eq_of_ne_ne htj.2.symm (hct_x ▸ hcxr)
  have hjF2' : F.degree j = 2 := hjF2
  have hhj : h ≠ j := fun hEq => by rw [hEq] at hhF3; omega
  obtain ⟨d, hdN, _, _, _⟩ := noleaf_low_ordinary_exists_mate hdeg (hnoleaf c hmax) hyH hyF
  let U1 : Finset {x : V | x ≠ v} := {x, r, y}
  obtain ⟨hmax1, hmid1', hF1_xX, hF1_yd, hXr, hdr, hXd, haF1_2, hbF1_2, hXF1_3, _⟩ :=
    switch_middleTriple_isMaxCut htf hdeg hports hnoleaf hmax hmid1 hxa har hyb hbr hxX hdN
  let c1 := switchCut c U1
  let F1 := crossingGraph H c1
  let N1 := noncrossingGraph H c1
  have hnot_U1_of2 : ∀ z, z ∈ ({X, s, Y, A, B} : Finset {x : V | x ≠ v}) → z ∉ U1 := by
    intro z hz hmem
    refine Finset.disjoint_right.mp hdisj hz ?_
    simp only [U1, Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
    rcases hmem with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  have hX_not : X ∉ U1 := hnot_U1_of2 X (by simp)
  have hs_not : s ∉ U1 := hnot_U1_of2 s (by simp)
  have hY_not : Y ∉ U1 := hnot_U1_of2 Y (by simp)
  have hA_not : A ∉ U1 := hnot_U1_of2 A (by simp)
  have hB_not : B ∉ U1 := hnot_U1_of2 B (by simp)
  have hF1_sX : F1.Adj s X :=
    (switchCut_crossing_adj_out_out hs_not hX_not).mpr (F.symm.symm _ _ hXs)
  have hF1_sY : F1.Adj s Y := (switchCut_crossing_adj_out_out hs_not hY_not).mpr hsY
  have hdY : d ≠ Y := by
    intro hEq
    have hlt := antipodal_two_port_hexagon hHY hconnG htfG hcubicG htight v hconnH hnoleaf
      hmax1 hmid1' hF1_xX hXr hF1_yd hdr hsH hrs.symm hF1_sX (hEq ▸ hF1_sY)
    omega
  have hnbx : F.neighborFinset x = {r, a} := neighborFinset_eq_pair_of_deg_two hxF har.symm hxr hxa
  have hnby : F.neighborFinset y = {r, b} :=
    neighborFinset_eq_pair_of_deg_two hyF hbr.symm (F.symm.symm _ _ hry) hyb
  have hrH' : H.degree r = 2 := hrH
  have htH' : H.degree t = 2 := htH
  have hsH' : H.degree s = 2 := hsH
  have hxH' : H.degree x = 3 := hxH
  have hXH' : H.degree X = 3 := hXH
  have hh_not : h ∉ U1 := by
    simp only [U1, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun hEq => hcxr (hEq ▸ hch_r), fun hEq => by rw [hEq] at hhH3; omega,
      fun hEq => hcxr (hcxy.trans (hEq ▸ hch_r))⟩
  have ht_not : t ∉ U1 := by
    simp only [U1, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun hEq => by rw [← hEq] at hxH; omega, htr, fun hEq => by rw [← hEq] at hyH; omega⟩
  have hj_not : j ∉ U1 := by
    simp only [U1, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun hEq => hcxr (hEq ▸ hcj_r), fun hEq => by rw [hEq] at hjH3; omega,
      fun hEq => hcxr (hcxy.trans (hEq ▸ hcj_r))⟩
  have hcomm_not_U1 : ∀ w, F.Adj A w → H.degree w = 3 → w ∉ U1 := by
    intro w hAw hwH3
    simp only [U1, Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun hEq => ?_, fun hEq => by rw [hEq] at hwH3; omega, fun hEq => ?_⟩
    · have hm : A ∈ F.neighborFinset x := (SimpleGraph.mem_neighborFinset _ _ _).mpr (hEq ▸ F.symm.symm _ _ hAw)
      rw [hnbx] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h1 <;>
        exact Finset.disjoint_left.mp hdisj (show A ∈ ({x, r, y, a, b} : Finset _) by rw [h1]; simp) (by simp)
    · have hm : A ∈ F.neighborFinset y := (SimpleGraph.mem_neighborFinset _ _ _).mpr (hEq ▸ F.symm.symm _ _ hAw)
      rw [hnby] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h1 <;>
        exact Finset.disjoint_left.mp hdisj (show A ∈ ({x, r, y, a, b} : Finset _) by rw [h1]; simp) (by simp)
  have hu_not : u ∉ U1 := hcomm_not_U1 u hAu hu_hi.1
  have hu'_not : u' ∉ U1 := hcomm_not_U1 u' hAu' hu'_hi.1
  have hjF1_2 : F1.degree j = 2 := by
    have hF0 : ∀ z ∈ U1, ¬ F.Adj j z := by
      intro z hz hfz
      simp only [U1, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h1 | h1 | h1
      · rw [h1] at hfz
        have hm : j ∈ F.neighborFinset x := (SimpleGraph.mem_neighborFinset _ _ _).mpr (F.symm.symm _ _ hfz)
        rw [hnbx] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h2 | h2
        · rw [h2] at hjH3; omega
        · rw [h2] at hjF2; omega
      · rw [h1] at hfz; exact hfz.2 hcj_r
      · rw [h1] at hfz
        have hm : j ∈ F.neighborFinset y := (SimpleGraph.mem_neighborFinset _ _ _).mpr (F.symm.symm _ _ hfz)
        rw [hnby] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h2 | h2
        · rw [h2] at hjH3; omega
        · rw [h2] at hjF2; omega
    have hN0 : ∀ z ∈ U1, ¬ N.Adj j z := by
      intro z hz hnz
      simp only [U1, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h1 | h1 | h1
      · rw [h1] at hnz; exact hcxr (hnz.2.symm.trans hcj_r)
      · rw [h1] at hnz
        have hrN0 : N.degree r = 0 := (noleaf_port_nc_deg_zero (hnoleaf c hmax) hrH).2
        have hpos : 0 < N.degree r := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨j, (SimpleGraph.mem_neighborFinset _ _ _).mpr (N.symm.symm _ _ hnz)⟩
        omega
      · rw [h1] at hnz; exact hcxr (hcxy.trans (hnz.2.symm.trans hcj_r))
    change (crossingGraph H (switchCut c U1)).degree j = 2
    rw [switchCut_degree_out_unchanged H c U1 hj_not hF0 hN0]
    exact hjF2
  have hhF1_2 : F1.degree h = 2 := by rcases hh_ab with rfl | rfl; exact haF1_2; exact hbF1_2
  have htF1_2 : F1.degree t = 2 := by
    have h1 := hnoleaf c1 hmax1 t
    have h2 := degree_crossing_add_noncrossing H c1 t
    change 2 ≤ F1.degree t at h1
    change F1.degree t + (noncrossingGraph H c1).degree t = H.degree t at h2
    omega
  have hmid_t1 : IsMiddleTriple H c1 h t j :=
    ⟨hhj, htH, hhH3, hjH3, hhF1_2, htF1_2, hjF1_2,
      (switchCut_crossing_adj_out_out hh_not ht_not).mpr (F.symm.symm _ _ hth),
      (switchCut_crossing_adj_out_out ht_not hj_not).mpr htj⟩
  obtain ⟨J', hjJ', hJ't⟩ := exists_other_neighbor_of_deg_two (a := t) hjF2
  have hJ'_ne_u : J' ≠ u := fun hEq => hju_not (hEq ▸ hjJ')
  have hJ'_ne_u' : J' ≠ u' := fun hEq => hju'_not (hEq ▸ hjJ')
  have hJ'_not : J' ∉ U1 := by
    simp only [U1, Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun hEq => ?_, fun hEq => hjJ'.2 (hcj_r.trans (hEq ▸ rfl)), fun hEq => ?_⟩
    · have hm : j ∈ F.neighborFinset x := (SimpleGraph.mem_neighborFinset _ _ _).mpr (hEq ▸ F.symm.symm _ _ hjJ')
      rw [hnbx] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h1
      · rw [h1] at hjH3; omega
      · rw [h1] at hjF2; omega
    · have hm : j ∈ F.neighborFinset y := (SimpleGraph.mem_neighborFinset _ _ _).mpr (hEq ▸ F.symm.symm _ _ hjJ')
      rw [hnby] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h1
      · rw [h1] at hjH3; omega
      · rw [h1] at hjF2; omega
  have hF1_hu : F1.Adj h u := (switchCut_crossing_adj_out_out hh_not hu_not).mpr (F.symm.symm _ _ huh)
  have hF1_jJ' : F1.Adj j J' := (switchCut_crossing_adj_out_out hj_not hJ'_not).mpr hjJ'
  have hut : u ≠ t := fun hEq => by rw [hEq] at hu_hi; omega
  have hnot_s1 : ∀ x' y', ¬ IsMiddleTriple H c1 x' s y' :=
    not_middle_of_high_neighbor hF1_sX hXF1_3
  have hnot3_c1 : ∀ {p x' y'}, p ≠ t → p ≠ r → ¬ IsMiddleTriple H c1 x' p y' := by
    intro p x' y' hpt hpr hmid
    rcases ht_all p hmid.2.1 with rfl | rfl | rfl
    · exact hpr rfl
    · exact hnot_s1 x' y' hmid
    · exact hpt rfl
  have hc1_tr : c1 t = c1 r := by
    have hr_in : r ∈ U1 := by simp [U1]
    simp only [c1, switchCut, ht_not, hr_in, ↓reduceIte]
    rw [hct_x]
    cases hcx : c x <;> cases hcr : c r <;> first | rfl | exact (hcxr (hcx.trans hcr.symm)).elim
  have hh_mem1 : h ∈ ({x, r, y, a, b} : Finset _) := by
    rcases hh_ab with hh | hh <;> rw [hh] <;> simp
  have hAh : A ≠ h := fun hEq => Finset.disjoint_left.mp hdisj (hEq ▸ hh_mem1) (by simp)
  have hBh : B ≠ h := fun hEq => Finset.disjoint_left.mp hdisj (hEq ▸ hh_mem1) (by simp)
  have hF1_nb_u : F1.neighborFinset u = {A, B, h} := by
    have hF1_uA : F1.Adj u A := (switchCut_crossing_adj_out_out hu_not hA_not).mpr (F.symm.symm _ _ hAu)
    have hF1_uB : F1.Adj u B := (switchCut_crossing_adj_out_out hu_not hB_not).mpr (F.symm.symm _ _ hBu)
    have huF1_3 : F1.degree u = 3 :=
      (middleTriple_ext_props htf hdeg hports hnoleaf hmax1 hmid_t1 hF1_hu hut hF1_jJ' hJ't).1
    exact neighborFinset_eq_triple_of_deg_three huF1_3 hAB hAh hBh hF1_uA hF1_uB (F1.symm.symm _ _ hF1_hu)
  have hnbX : F.neighborFinset X = {s, A} := neighborFinset_eq_pair_of_deg_two hXF hAs.symm hXs hXA
  have hnbY : F.neighborFinset Y = {s, B} :=
    neighborFinset_eq_pair_of_deg_two hYF hBs.symm (F.symm.symm _ _ hsY) hYB
  have hF1_nb_A : F1.neighborFinset A = {X, u, u'} := by
    have hF1_AX : F1.Adj A X := (switchCut_crossing_adj_out_out hA_not hX_not).mpr (F.symm.symm _ _ hXA)
    have hF1_Au : F1.Adj A u := (switchCut_crossing_adj_out_out hA_not hu_not).mpr hAu
    have hF1_Au' : F1.Adj A u' := (switchCut_crossing_adj_out_out hA_not hu'_not).mpr hAu'
    have hXu : X ≠ u := fun hEq => by
      have hm : B ∈ F.neighborFinset X := (SimpleGraph.mem_neighborFinset _ _ _).mpr (hEq ▸ F.symm.symm _ _ hBu)
      rw [hnbX] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h1; exact hBs h1; exact hAB h1.symm
    have hXu' : X ≠ u' := fun hEq => by
      have hm : B ∈ F.neighborFinset X := (SimpleGraph.mem_neighborFinset _ _ _).mpr (hEq ▸ F.symm.symm _ _ hBu')
      rw [hnbX] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h1; exact hBs h1; exact hAB h1.symm
    have hAF1_3 : F1.degree A = 3 := by
      have hle : F1.degree A ≤ 3 := by
        have := degree_crossing_add_noncrossing H c1 A
        change F1.degree A + (noncrossingGraph H c1).degree A = H.degree A at this
        have hdegA : H.degree A = 2 ∨ H.degree A = 3 := hdeg A
        rcases hdegA with h1 | h1 <;> omega
      have hge3 : 3 ≤ F1.degree A := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hsub3 : ({X, u, u'} : Finset _) ⊆ F1.neighborFinset A := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rw [SimpleGraph.mem_neighborFinset]
          rcases hz with rfl | rfl | rfl
          · exact hF1_AX
          · exact hF1_Au
          · exact hF1_Au'
        have hc3 : ({X, u, u'} : Finset _).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hXu, hXu']), Finset.card_pair huu']
        calc 3 = ({X, u, u'} : Finset _).card := hc3.symm
          _ ≤ _ := Finset.card_le_card hsub3
      omega
    exact neighborFinset_eq_triple_of_deg_three hAF1_3 hXu hXu' huu' hF1_AX hF1_Au hF1_Au'
  have hF1_nb_B : F1.neighborFinset B = {Y, u, u'} := by
    have hF1_BY : F1.Adj B Y := (switchCut_crossing_adj_out_out hB_not hY_not).mpr (F.symm.symm _ _ hYB)
    have hF1_Bu : F1.Adj B u := (switchCut_crossing_adj_out_out hB_not hu_not).mpr hBu
    have hF1_Bu' : F1.Adj B u' := (switchCut_crossing_adj_out_out hB_not hu'_not).mpr hBu'
    have hYu : Y ≠ u := fun hEq => by
      have hm : A ∈ F.neighborFinset Y := (SimpleGraph.mem_neighborFinset _ _ _).mpr (hEq ▸ F.symm.symm _ _ hAu)
      rw [hnbY] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h1; exact hAs h1; exact hAB h1
    have hYu' : Y ≠ u' := fun hEq => by
      have hm : A ∈ F.neighborFinset Y := (SimpleGraph.mem_neighborFinset _ _ _).mpr (hEq ▸ F.symm.symm _ _ hAu')
      rw [hnbY] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h1; exact hAs h1; exact hAB h1
    have hBF1_3 : F1.degree B = 3 := by
      have hle : F1.degree B ≤ 3 := by
        have := degree_crossing_add_noncrossing H c1 B
        change F1.degree B + (noncrossingGraph H c1).degree B = H.degree B at this
        have hdegB : H.degree B = 2 ∨ H.degree B = 3 := hdeg B
        rcases hdegB with h1 | h1 <;> omega
      have hge3 : 3 ≤ F1.degree B := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hsub3 : ({Y, u, u'} : Finset _) ⊆ F1.neighborFinset B := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rw [SimpleGraph.mem_neighborFinset]
          rcases hz with rfl | rfl | rfl
          · exact hF1_BY
          · exact hF1_Bu
          · exact hF1_Bu'
        have hc3 : ({Y, u, u'} : Finset _).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hYu, hYu']), Finset.card_pair huu']
        calc 3 = ({Y, u, u'} : Finset _).card := hc3.symm
          _ ≤ _ := Finset.card_le_card hsub3
      omega
    exact neighborFinset_eq_triple_of_deg_three hBF1_3 hYu hYu' huu' hF1_BY hF1_Bu hF1_Bu'
  have hYF1_2 : F1.degree Y = 2 := by
    have hF0 : ∀ z ∈ U1, ¬ F.Adj Y z := by
      intro z hz hYz
      have hm : z ∈ F.neighborFinset Y := (SimpleGraph.mem_neighborFinset _ _ _).mpr hYz
      rw [hnbY] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl; exact hs_not hz; exact hB_not hz
    have hN0 : ∀ z ∈ U1, ¬ N.Adj Y z := by
      intro z hz hYz
      simp only [U1, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h1 | h1 | h1
      · rw [h1] at hYz
        exact hXY (maxCut_noncrossing_matching (induce_ne_subcubic hcubicG v) hmax hxX (N.symm.symm _ _ hYz))
      · rw [h1] at hYz; exact hcXs (hcXY.trans (hYz.2.trans hcrs))
      · rw [h1] at hYz
        exact hdY (maxCut_noncrossing_matching (induce_ne_subcubic hcubicG v) hmax hdN (N.symm.symm _ _ hYz))
    change (crossingGraph H (switchCut c U1)).degree Y = 2
    rw [switchCut_degree_out_unchanged H c U1 hY_not hF0 hN0]
    exact hYF
  have hno_uJ' : ∀ z, ¬ (F1.Adj u z ∧ F1.Adj J' z) := by
    intro z ⟨huz, hJ'z⟩
    have hz_mem : z ∈ F1.neighborFinset u := (SimpleGraph.mem_neighborFinset _ _ _).mpr huz
    rw [hF1_nb_u] at hz_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz_mem
    rcases hz_mem with hz | hz | hz
    · rw [hz] at hJ'z
      have hJ'm : J' ∈ F1.neighborFinset A := (SimpleGraph.mem_neighborFinset _ _ _).mpr (F1.symm.symm _ _ hJ'z)
      rw [hF1_nb_A] at hJ'm; simp only [Finset.mem_insert, Finset.mem_singleton] at hJ'm
      rcases hJ'm with h1 | h1 | h1
      · exact hdisj_ext c1 hmax1 hmid1' (isMiddleTriple_symm hmid_t1) htr.symm hF1_xX hXr hF1_jJ' hJ't h1.symm
      · exact hJ'_ne_u h1
      · exact hJ'_ne_u' h1
    · rw [hz] at hJ'z
      have hJ'm : J' ∈ F1.neighborFinset B := (SimpleGraph.mem_neighborFinset _ _ _).mpr (F1.symm.symm _ _ hJ'z)
      rw [hF1_nb_B] at hJ'm; simp only [Finset.mem_insert, Finset.mem_singleton] at hJ'm
      rcases hJ'm with h1 | h1 | h1
      · have hJ'F1_3 := (middleTriple_ext_props htf hdeg hports hnoleaf hmax1 hmid_t1 hF1_hu hut hF1_jJ' hJ't).2.1
        change F1.degree J' = 3 at hJ'F1_3
        rw [h1] at hJ'F1_3; omega
      · exact hJ'_ne_u h1
      · exact hJ'_ne_u' h1
    · rw [hz] at hJ'z
      have hnbh : F1.neighborFinset h = {t, u} :=
        neighborFinset_eq_pair_of_deg_two hhF1_2 hut.symm hmid_t1.2.2.2.2.2.2.2.1 hF1_hu
      have hJ'm : J' ∈ F1.neighborFinset h := (SimpleGraph.mem_neighborFinset _ _ _).mpr (F1.symm.symm _ _ hJ'z)
      rw [hnbh] at hJ'm; simp only [Finset.mem_insert, Finset.mem_singleton] at hJ'm
      rcases hJ'm with h1 | h1
      · exact hJ't h1
      · exact hJ'_ne_u h1
  have hs_not_mid_htj : ∀ x' y', ¬ IsMiddleTriple H (switchCut c1 {h, t, j}) x' s y' := by
    let Uhtj : Finset {x : V | x ≠ v} := {h, t, j}
    have hs_nU : s ∉ Uhtj := by
      have hjH3' : H.degree j = 3 := hjH3
      simp only [Uhtj, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun hEq => by rw [hEq] at hsH'; omega, hts.symm, fun hEq => by rw [hEq] at hsH'; omega⟩
    have hX_nU : X ∉ Uhtj := by
      simp only [Uhtj, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun hEq => hcXs (by rw [hEq, hch_r, hcrs]),
        fun hEq => by rw [hEq] at hXH'; omega,
        fun hEq => hcXs (by rw [hEq, hcj_r, hcrs])⟩
    have hnbF1_X : F1.neighborFinset X = {s, A, x} := by
      have hsx : s ≠ x := fun hEq => hs_not (by rw [hEq]; simp [U1])
      have hAx : A ≠ x := fun hEq => hA_not (by rw [hEq]; simp [U1])
      exact neighborFinset_eq_triple_of_deg_three hXF1_3 hAs.symm hsx hAx
        (F1.symm.symm _ _ hF1_sX) ((switchCut_crossing_adj_out_out hX_not hA_not).mpr hXA)
        (F1.symm.symm _ _ hF1_xX)
    have hA_nU : A ∉ Uhtj := by
      have hAF3' : F.degree A = 3 := hAF3
      simp only [Uhtj, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hAh, fun hEq => by
          have h1 := degree_crossing_add_noncrossing H c t
          change F.degree t + N.degree t = H.degree t at h1
          rw [hEq] at hAF3'; omega,
        fun hEq => by rw [hEq] at hAF3'; omega⟩
    have hx_nU : x ∉ Uhtj := by
      simp only [Uhtj, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun hEq => hcxr (hEq ▸ hch_r), fun hEq => by rw [hEq] at hxH; omega,
        fun hEq => hcxr (hEq ▸ hcj_r)⟩
    have hXN1_0 : N1.degree X = 0 := (noleaf_high_is_ordinary hdeg hXF1_3).2
    have hF1_0 : ∀ z ∈ Uhtj, ¬ F1.Adj X z := by
      intro z hz hXz
      have hm : z ∈ F1.neighborFinset X := (SimpleGraph.mem_neighborFinset _ _ _).mpr hXz
      rw [hnbF1_X] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · exact hs_nU hz
      · exact hA_nU hz
      · exact hx_nU hz
    have hN1_0 : ∀ z ∈ Uhtj, ¬ N1.Adj X z := fun z _ hXz => by
      have hpos : 0 < N1.degree X := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨z, (SimpleGraph.mem_neighborFinset _ _ _).mpr hXz⟩
      omega
    have hXF_htj : (crossingGraph H (switchCut c1 Uhtj)).degree X = 3 := by
      rw [switchCut_degree_out_unchanged H c1 Uhtj hX_nU hF1_0 hN1_0]
      exact hXF1_3
    exact not_middle_of_high_neighbor ((switchCut_crossing_adj_out_out hs_nU hX_nU).mpr hF1_sX) hXF_htj
  have ht_all_tr : ∀ p, H.degree p = 2 → p = t ∨ p = r ∨ p = s := by
    intro p hp; rcases ht_all p hp with rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl
  rcases hh_ab with hh | hh
  · have hN1_hx : N1.Adj h x :=
      (switchCut_noncrossing_adj_out_in hh_not (by simp [U1])).mpr (hh ▸ F.symm.symm _ _ hxa)
    have hno_Xd := mated_singleton_test hHY hconnG htfG hcubicG htight v hconnH hnoleaf hge
      hmax1 hmid_t1 hmid1' htr hF1_hu hut hF1_jJ' hJ't hF1_xX hXr hF1_yd hdr hN1_hx
      ht_all_tr hs_not_mid_htj
    exact mated_simultaneous_zero_common hHY hconnG htfG hcubicG htight v hconnH hnoleaf hge
      hmax1 hmid_t1 hmid1' htr hnot3_c1 hF1_hu hut hF1_jJ' hJ't hF1_xX hXr hF1_yd hdr
      hc1_tr hno_uJ' hno_Xd
  · have hN1_hy : N1.Adj h y :=
      (switchCut_noncrossing_adj_out_in hh_not (by simp [U1])).mpr (hh ▸ F.symm.symm _ _ hyb)
    have hno_dX := mated_singleton_test hHY hconnG htfG hcubicG htight v hconnH hnoleaf hge
      hmax1 hmid_t1 (isMiddleTriple_symm hmid1') htr hF1_hu hut hF1_jJ' hJ't hF1_yd hdr hF1_xX hXr hN1_hy
      ht_all_tr hs_not_mid_htj
    exact mated_simultaneous_zero_common hHY hconnG htfG hcubicG htight v hconnH hnoleaf hge
      hmax1 hmid_t1 (isMiddleTriple_symm hmid1') htr hnot3_c1 hF1_hu hut hF1_jJ' hJ't hF1_yd hdr hF1_xX hXr
      hc1_tr hno_uJ' hno_dX

/-- Subcase 2b of `prop:mated`. -/
private lemma mated_subcase_two_common
    (hHY : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      H.Connected → (∀ v : Fin n, 2 ≤ H.degree v) → (∃ v : Fin n, 3 ≤ H.degree v) →
      (∀ C₁ C₂ : (lowSubgraph H).ConnectedComponent,
        4 ≤ (lowCompVerts H C₁).card → 4 ≤ (lowCompVerts H C₂).card → C₁ = C₂) →
      2 * totalDominationNumber H ≤ n + hyChargedCount H)
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconnG : G.Connected) (htfG : G.CliqueFree 3) (hcubicG : G.IsRegularOfDegree 3)
    (htight : 4 * k12IsolationNumber G = Fintype.card V)
    (v : V)
    (hconnH : (G.induce {x : V | x ≠ v}).Connected)
    (hnoleaf : ∀ c' : {x : V | x ≠ v} → Bool,
      IsMaxCut (G.induce {x : V | x ≠ v}) c' →
      ∀ x, 2 ≤ (crossingGraph (G.induce {x : V | x ≠ v}) c').degree x)
    (hge : k12IsolationNumber G ≤ k12IsolationNumber (G.induce {x : V | x ≠ v}))
    {c : {x : V | x ≠ v} → Bool} (hmax : IsMaxCut (G.induce {x : V | x ≠ v}) c)
    {x r y a b X s Y A B t h j u u' : {x : V | x ≠ v}}
    (hmid1 : IsMiddleTriple (G.induce {x : V | x ≠ v}) c x r y)
    (hmid2 : IsMiddleTriple (G.induce {x : V | x ≠ v}) c X s Y) (hrs : r ≠ s)
    (hxa : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj x a) (har : a ≠ r)
    (hyb : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj y b) (hbr : b ≠ r)
    (hXA : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj X A) (hAs : A ≠ s)
    (hYB : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj Y B) (hBs : B ≠ s)
    (hxX : (noncrossingGraph (G.induce {x : V | x ≠ v}) c).Adj x X)
    (htH : (G.induce {x : V | x ≠ v}).degree t = 2) (htr : t ≠ r) (hts : t ≠ s)
    (ht_all : ∀ p, (G.induce {x : V | x ≠ v}).degree p = 2 → p = r ∨ p = s ∨ p = t)
    (hh_ab : h = a ∨ h = b)
    (hth : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj t h)
    (htj : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj t j)
    (hjH3 : (G.induce {x : V | x ≠ v}).degree j = 3)
    (hjF2 : (crossingGraph (G.induce {x : V | x ≠ v}) c).degree j = 2)
    (hAu : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj A u)
    (hBu : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj B u)
    (hAu' : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj A u')
    (hBu' : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj B u')
    (huu' : u ≠ u') :
    False := by
  let H := G.induce {x : V | x ≠ v}
  let F := crossingGraph H c
  let N := noncrossingGraph H c
  have ⟨hxy, hrH, hxH, hyH, hxF, hrF, hyF, hxr, hry⟩ := hmid1
  have ⟨hXY, hsH, hXH, hYH, hXF, hsF, hYF, hXs, hsY⟩ := hmid2
  have htf := induce_ne_cliqueFree_three htfG v
  have hdeg := induce_ne_degree_two_or_three hcubicG v
  have hports := induce_ne_ports_indep htfG hcubicG v
  have hk2 : 2 ≤ k12IsolationNumber G := two_le_k12IsolationNumber_of_tight htfG hcubicG htight v
  obtain ⟨_, hno_end_imp⟩ :=
    disjoint_ext_pairs_and_no_endport hHY hconnG htfG hcubicG htight v hconnH hnoleaf hge
  obtain ⟨_, hno_end⟩ := hno_end_imp ⟨c, hmax, x, r, y, X, s, Y, hmid1, hmid2, hrs⟩
  obtain ⟨haF3, hbF3, _, _, haN0, hbN0, _, _, hcar, hcbr, hcxr⟩ :=
    middleTriple_ext_props htf hdeg hports hnoleaf hmax hmid1 hxa har hyb hbr
  obtain ⟨hAF3, hBF3, _, _, hAN0, hBN0, hAB, hcXY, hcAs, hcBs, hcXs⟩ :=
    middleTriple_ext_props htf hdeg hports hnoleaf hmax hmid2 hXA hAs hYB hBs
  have hcrs : c r = c s := bool_eq_of_ne_ne hcxr.symm (hxX.2.symm ▸ hcXs)
  have hdisj := mated_blocks_disjoint hHY hconnG htfG hcubicG htight v hconnH hnoleaf hge
    hmax hmid1 hmid2 hrs hxa har hyb hbr hXA hAs hYB hBs hcrs
  have hu_hi := middle_ext_common_high_of_hge hHY hconnG htfG hcubicG htight v hconnH hnoleaf
    hge hmax hmid2 hXA hAs hYB hBs hAu hBu
  have hu'_hi := middle_ext_common_high_of_hge hHY hconnG htfG hcubicG htight v hconnH hnoleaf
    hge hmax hmid2 hXA hAs hYB hBs hAu' hBu'
  have huN0 : N.degree u = 0 := (noleaf_high_is_ordinary hdeg hu_hi.2).2
  have hu'N0 : N.degree u' = 0 := (noleaf_high_is_ordinary hdeg hu'_hi.2).2
  have hhF3 : F.degree h = 3 := by rcases hh_ab with rfl | rfl; exact haF3; exact hbF3
  have hhN0 : N.degree h = 0 := by rcases hh_ab with rfl | rfl; exact haN0; exact hbN0
  have hch_r : c h = c r := by rcases hh_ab with rfl | rfl; exact hcar; exact hcbr
  have hct_x : c t = c x := bool_eq_of_ne_ne hth.2 (hch_r ▸ hcxr.symm)
  have hcj_r : c j = c r := bool_eq_of_ne_ne htj.2.symm (hct_x ▸ hcxr)
  have hnbX : F.neighborFinset X = {s, A} := neighborFinset_eq_pair_of_deg_two hXF hAs.symm hXs hXA
  have hnbY : F.neighborFinset Y = {s, B} :=
    neighborFinset_eq_pair_of_deg_two hYF hBs.symm (F.symm.symm _ _ hsY) hYB
  have hnbs : F.neighborFinset s = {X, Y} :=
    neighborFinset_eq_pair_of_deg_two hsF hXY (F.symm.symm _ _ hXs) hsY
  have hnbx : F.neighborFinset x = {r, a} := neighborFinset_eq_pair_of_deg_two hxF har.symm hxr hxa
  have hcomm_not2 : ∀ w, F.Adj A w → F.Adj B w → w ∉ ({X, s, Y, A, B} : Finset _) := by
    intro w hAw hBw
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun hEq => ?_, fun hEq => hAw.2 (hcAs.trans (hEq ▸ rfl)),
      fun hEq => ?_, (F.ne_of_adj hAw).symm, (F.ne_of_adj hBw).symm⟩
    · have hm : B ∈ F.neighborFinset X := (SimpleGraph.mem_neighborFinset _ _ _).mpr (hEq ▸ F.symm.symm _ _ hBw)
      rw [hnbX] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h1; exact hBs h1; exact hAB h1.symm
    · have hm : A ∈ F.neighborFinset Y := (SimpleGraph.mem_neighborFinset _ _ _).mpr (hEq ▸ F.symm.symm _ _ hAw)
      rw [hnbY] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h1; exact hAs h1; exact hAB h1
  have hu_n2 := hcomm_not2 u hAu hBu
  have hu'_n2 := hcomm_not2 u' hAu' hBu'
  have hcomm_not_x : ∀ w, F.Adj A w → w ≠ x := fun w hAw hEq => by
    have hm : A ∈ F.neighborFinset x := (SimpleGraph.mem_neighborFinset _ _ _).mpr (hEq ▸ F.symm.symm _ _ hAw)
    rw [hnbx] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h1 | h1 <;>
      exact Finset.disjoint_left.mp hdisj (show A ∈ ({x, r, y, a, b} : Finset _) by rw [h1]; simp) (by simp)
  let U0 : Finset {x : V | x ≠ v} := {X, s, Y, A, B, u, u'}
  have hX_n : X ∉ ({s, Y, A, B, u, u'} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨F.ne_of_adj hXs, hXY, F.ne_of_adj hXA,
      fun hEq => hcXs (by rw [hEq, hcBs]), fun hEq => hu_n2 (by rw [← hEq]; simp),
      fun hEq => hu'_n2 (by rw [← hEq]; simp)⟩
  have hs_n : s ∉ ({Y, A, B, u, u'} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨F.ne_of_adj hsY, hAs.symm, hBs.symm,
      fun hEq => hu_n2 (by rw [← hEq]; simp), fun hEq => hu'_n2 (by rw [← hEq]; simp)⟩
  have hY_n : Y ∉ ({A, B, u, u'} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun hEq => hcXs (hcXY.trans (by rw [hEq, hcAs])), F.ne_of_adj hYB,
      fun hEq => hu_n2 (by rw [← hEq]; simp), fun hEq => hu'_n2 (by rw [← hEq]; simp)⟩
  have hA_n : A ∉ ({B, u, u'} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hAB, fun hEq => hu_n2 (by rw [← hEq]; simp), fun hEq => hu'_n2 (by rw [← hEq]; simp)⟩
  have hB_n : B ∉ ({u, u'} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun hEq => hu_n2 (by rw [← hEq]; simp), fun hEq => hu'_n2 (by rw [← hEq]; simp)⟩
  have hsum_U0 : ∀ f : {x : V | x ≠ v} → ℕ,
      ∑ z ∈ U0, f z = f X + f s + f Y + f A + f B + f u + f u' := by
    intro f
    change ∑ z ∈ insert X (insert s (insert Y (insert A (insert B ({u, u'} : Finset _))))), f z = _
    rw [Finset.sum_insert hX_n, Finset.sum_insert hs_n, Finset.sum_insert hY_n,
      Finset.sum_insert hA_n, Finset.sum_insert hB_n, Finset.sum_pair huu']
    omega
  have hnbA : F.neighborFinset A = {X, u, u'} :=
    neighborFinset_eq_triple_of_deg_three hAF3 (fun hEq => hu_n2 (by rw [← hEq]; simp))
      (fun hEq => hu'_n2 (by rw [← hEq]; simp)) huu' (F.symm.symm _ _ hXA) hAu hAu'
  have hnbB : F.neighborFinset B = {Y, u, u'} :=
    neighborFinset_eq_triple_of_deg_three hBF3 (fun hEq => hu_n2 (by rw [← hEq]; simp))
      (fun hEq => hu'_n2 (by rw [← hEq]; simp)) huu' (F.symm.symm _ _ hYB) hBu hBu'
  have hF_X0 : (F.neighborFinset X \ U0).card = 0 := by
    rw [hnbX, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp [U0]
  have hF_s0 : (F.neighborFinset s \ U0).card = 0 := by
    rw [hnbs, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp [U0]
  have hF_Y0 : (F.neighborFinset Y \ U0).card = 0 := by
    rw [hnbY, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp [U0]
  have hF_A0 : (F.neighborFinset A \ U0).card = 0 := by
    rw [hnbA, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> simp [U0]
  have hF_B0 : (F.neighborFinset B \ U0).card = 0 := by
    rw [hnbB, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> simp [U0]
  have hF_u1 : (F.neighborFinset u \ U0).card ≤ 1 := by
    have hsub2 : ({A, B} : Finset _) ⊆ F.neighborFinset u ∩ U0 := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
      rcases hz with rfl | rfl
      · exact ⟨F.symm.symm _ _ hAu, by simp [U0]⟩
      · exact ⟨F.symm.symm _ _ hBu, by simp [U0]⟩
    have h2 : 2 ≤ (F.neighborFinset u ∩ U0).card := by
      calc 2 = ({A, B} : Finset _).card := (Finset.card_pair hAB).symm
        _ ≤ _ := Finset.card_le_card hsub2
    have hp := Finset.card_inter_add_card_sdiff (F.neighborFinset u) U0
    rw [SimpleGraph.card_neighborFinset_eq_degree, hu_hi.2] at hp; omega
  have hF_u'1 : (F.neighborFinset u' \ U0).card ≤ 1 := by
    have hsub2 : ({A, B} : Finset _) ⊆ F.neighborFinset u' ∩ U0 := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
      rcases hz with rfl | rfl
      · exact ⟨F.symm.symm _ _ hAu', by simp [U0]⟩
      · exact ⟨F.symm.symm _ _ hBu', by simp [U0]⟩
    have h2 : 2 ≤ (F.neighborFinset u' ∩ U0).card := by
      calc 2 = ({A, B} : Finset _).card := (Finset.card_pair hAB).symm
        _ ≤ _ := Finset.card_le_card hsub2
    have hp := Finset.card_inter_add_card_sdiff (F.neighborFinset u') U0
    rw [SimpleGraph.card_neighborFinset_eq_degree, hu'_hi.2] at hp; omega
  obtain ⟨mY, hmYN, _, _, _⟩ := noleaf_low_ordinary_exists_mate hdeg (hnoleaf c hmax) hYH hYF
  have hx_not_U0 : x ∉ U0 := by
    have hx_mem : x ∈ ({x, r, y, a, b} : Finset _) := by simp
    simp only [U0, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun hEq => Finset.disjoint_left.mp hdisj hx_mem (by rw [hEq]; simp),
      fun hEq => Finset.disjoint_left.mp hdisj hx_mem (by rw [hEq]; simp),
      fun hEq => Finset.disjoint_left.mp hdisj hx_mem (by rw [hEq]; simp),
      fun hEq => Finset.disjoint_left.mp hdisj hx_mem (by rw [hEq]; simp),
      fun hEq => Finset.disjoint_left.mp hdisj hx_mem (by rw [hEq]; simp),
      (hcomm_not_x u hAu).symm, (hcomm_not_x u' hAu').symm⟩
  have hmY_not_U0 : mY ∉ U0 := by
    have hcmY : c mY = c X := hmYN.2.symm.trans hcXY.symm
    have hpos_of_eq : ∀ z, mY = z → N.degree z = 0 → False := fun z hz hz0 => by
      have hpos : 0 < N.degree z := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨Y, (SimpleGraph.mem_neighborFinset _ _ _).mpr (hz ▸ N.symm.symm _ _ hmYN)⟩
      omega
    simp only [U0, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun hEq => not_adj_of_cliqueFree_three htf hXs.1 hsY.1 (H.symm.symm _ _ (hEq ▸ hmYN.1)),
      fun hEq => hcXs (hcmY.symm.trans (hEq ▸ rfl)),
      (N.ne_of_adj hmYN).symm,
      fun hEq => hcXs (hcmY.symm.trans (by rw [hEq, hcAs])),
      fun hEq => hcXs (hcmY.symm.trans (by rw [hEq, hcBs])),
      fun hEq => hpos_of_eq u hEq huN0,
      fun hEq => hpos_of_eq u' hEq hu'N0⟩
  have hN_X1 : 1 ≤ (N.neighborFinset X \ U0).card :=
    Finset.card_pos.mpr ⟨x, Finset.mem_sdiff.mpr
      ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr (N.symm.symm _ _ hxX), hx_not_U0⟩⟩
  have hN_Y1 : 1 ≤ (N.neighborFinset Y \ U0).card :=
    Finset.card_pos.mpr ⟨mY, Finset.mem_sdiff.mpr
      ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hmYN, hmY_not_U0⟩⟩
  have hbd_le : ∑ z ∈ U0, (F.neighborFinset z \ U0).card ≤
      ∑ z ∈ U0, (N.neighborFinset z \ U0).card := by
    rw [hsum_U0, hsum_U0]; omega
  have hmax'' : IsMaxCut H (switchCut c U0) := isMaxCut_switchCut_of_boundary_le hmax U0 hbd_le
  let c'' := switchCut c U0
  let F'' := crossingGraph H c''
  have hj_not_U0 : j ∉ U0 := by
    simp only [U0, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun hEq => hcXs (by rw [← hEq, hcj_r, hcrs]),
      fun hEq => by rw [hEq] at hjH3; omega,
      fun hEq => hcXs (hcXY.trans (by rw [← hEq, hcj_r, hcrs])),
      fun hEq => by rw [hEq] at hjF2; omega,
      fun hEq => by rw [hEq] at hjF2; omega,
      fun hEq => hAu.2 (hcAs.trans (by rw [← hcrs, ← hcj_r, hEq])),
      fun hEq => hAu'.2 (hcAs.trans (by rw [← hcrs, ← hcj_r, hEq]))⟩
  have hj_N_U0 : (N.neighborFinset j ∩ U0).card = 0 := by
    have hsN0 : N.degree s = 0 := (noleaf_port_nc_deg_zero (hnoleaf c hmax) hsH).2
    have hAN0' : N.degree A = 0 := hAN0
    have hBN0' : N.degree B = 0 := hBN0
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro z hz
    have hzN : N.Adj j z := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hz).1
    have hzU : z ∈ U0 := (Finset.mem_inter.mp hz).2
    have hpos : 0 < N.degree z := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨j, (SimpleGraph.mem_neighborFinset _ _ _).mpr (N.symm.symm _ _ hzN)⟩
    simp only [U0, Finset.mem_insert, Finset.mem_singleton] at hzU
    rcases hzU with h1 | h1 | h1 | h1 | h1 | h1 | h1
    · rw [h1] at hzN; exact hcXs (hzN.2.symm.trans (hcj_r.trans hcrs))
    · rw [h1] at hpos; omega
    · rw [h1] at hzN; exact hcXs (hcXY.trans (hzN.2.symm.trans (hcj_r.trans hcrs)))
    · rw [h1] at hpos; omega
    · rw [h1] at hpos; omega
    · rw [h1] at hpos; omega
    · rw [h1] at hpos; omega
  have hj_F_U0 : (F.neighborFinset j ∩ U0).card = 0 := by
    have hdegj := switchCut_degree_out_add H c U0 hj_not_U0
    have hge2 := hnoleaf c'' hmax'' j
    have hjF2' : F.degree j = 2 := hjF2
    change 2 ≤ F''.degree j at hge2
    change F''.degree j + (F.neighborFinset j ∩ U0).card =
      F.degree j + (N.neighborFinset j ∩ U0).card at hdegj
    omega
  have hju_not : ¬ F.Adj j u := fun hju => by
    have hpos : 0 < (F.neighborFinset j ∩ U0).card :=
      Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hju, by simp [U0]⟩⟩
    omega
  have hju'_not : ¬ F.Adj j u' := fun hju' => by
    have hpos : 0 < (F.neighborFinset j ∩ U0).card :=
      Finset.card_pos.mpr ⟨u', Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hju', by simp [U0]⟩⟩
    omega
  have hr_not_U0 : r ∉ U0 := by
    have hr_mem : r ∈ ({x, r, y, a, b} : Finset _) := by simp
    simp only [U0, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun hEq => Finset.disjoint_left.mp hdisj hr_mem (by rw [hEq]; simp),
      hrs,
      fun hEq => Finset.disjoint_left.mp hdisj hr_mem (by rw [hEq]; simp),
      fun hEq => Finset.disjoint_left.mp hdisj hr_mem (by rw [hEq]; simp),
      fun hEq => Finset.disjoint_left.mp hdisj hr_mem (by rw [hEq]; simp),
      fun hEq => by rw [hEq] at hrH; have := hu_hi.1; omega,
      fun hEq => by rw [hEq] at hrH; have := hu'_hi.1; omega⟩
  have ha_not_U0 : a ∉ U0 := by
    have ha_mem : a ∈ ({x, r, y, a, b} : Finset _) := by simp
    simp only [U0, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun hEq => Finset.disjoint_left.mp hdisj ha_mem (by rw [hEq]; simp),
      fun hEq => Finset.disjoint_left.mp hdisj ha_mem (by rw [hEq]; simp),
      fun hEq => Finset.disjoint_left.mp hdisj ha_mem (by rw [hEq]; simp),
      fun hEq => Finset.disjoint_left.mp hdisj ha_mem (by rw [hEq]; simp),
      fun hEq => Finset.disjoint_left.mp hdisj ha_mem (by rw [hEq]; simp),
      fun hEq => hAu.2 (hcAs.trans (by rw [← hcrs, ← hcar, hEq])),
      fun hEq => hAu'.2 (hcAs.trans (by rw [← hcrs, ← hcar, hEq]))⟩
  have hb_not_U0 : b ∉ U0 := by
    have hb_mem : b ∈ ({x, r, y, a, b} : Finset _) := by simp
    simp only [U0, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun hEq => Finset.disjoint_left.mp hdisj hb_mem (by rw [hEq]; simp),
      fun hEq => Finset.disjoint_left.mp hdisj hb_mem (by rw [hEq]; simp),
      fun hEq => Finset.disjoint_left.mp hdisj hb_mem (by rw [hEq]; simp),
      fun hEq => Finset.disjoint_left.mp hdisj hb_mem (by rw [hEq]; simp),
      fun hEq => Finset.disjoint_left.mp hdisj hb_mem (by rw [hEq]; simp),
      fun hEq => hAu.2 (hcAs.trans (by rw [← hcrs, ← hcbr, hEq])),
      fun hEq => hAu'.2 (hcAs.trans (by rw [← hcrs, ← hcbr, hEq]))⟩
  have hh_not_U0 : h ∉ U0 := by rcases hh_ab with rfl | rfl; exact ha_not_U0; exact hb_not_U0
  have ht_not_U0 : t ∉ U0 := by
    simp only [U0, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun hEq => by rw [← hEq] at hXH; omega,
      hts,
      fun hEq => by rw [← hEq] at hYH; omega,
      fun hEq => hcxr (hct_x.symm.trans (hEq ▸ hcAs.trans hcrs.symm)),
      fun hEq => hcxr (hct_x.symm.trans (hEq ▸ hcBs.trans hcrs.symm)),
      fun hEq => by rw [← hEq] at hu_hi; omega,
      fun hEq => by rw [← hEq] at hu'_hi; omega⟩
  have hh_adj_uu' : F.Adj u h ∨ F.Adj u' h := by
    by_contra hneither
    push Not at hneither
    have hXF''_3 : F''.degree X = 3 := by
      have hdegX := switchCut_degree_in_add H c U0 (x := X) (by simp [U0])
      have hXF_eq : F.degree X = 2 := hXF
      have hle : F''.degree X ≤ 3 := by
        have := degree_crossing_add_noncrossing H c'' X
        change F''.degree X + (noncrossingGraph H c'').degree X = H.degree X at this
        have hXH' : H.degree X = 3 := hXH
        omega
      change F''.degree X + (F.neighborFinset X \ U0).card =
        F.degree X + (N.neighborFinset X \ U0).card at hdegX
      omega
    have hxF''_3 : F''.degree x = 3 := by
      have hF_x_inter : (F.neighborFinset x ∩ U0).card = 0 := by
        rw [hnbx, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro z hz; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz.1 with rfl | rfl; exact hr_not_U0 hz.2; exact ha_not_U0 hz.2
      have hN_x_inter : 1 ≤ (N.neighborFinset x ∩ U0).card :=
        Finset.card_pos.mpr ⟨X, Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hxX, by simp [U0]⟩⟩
      have hdegx := switchCut_degree_out_add H c U0 hx_not_U0
      have hxF_eq : F.degree x = 2 := hxF
      have hle : F''.degree x ≤ 3 := by
        have := degree_crossing_add_noncrossing H c'' x
        change F''.degree x + (noncrossingGraph H c'').degree x = H.degree x at this
        have hxH' : H.degree x = 3 := hxH
        omega
      change F''.degree x + (F.neighborFinset x ∩ U0).card =
        F.degree x + (N.neighborFinset x ∩ U0).card at hdegx
      omega
    have hhF''_3 : F''.degree h = 3 := by
      have hF0 : ∀ z ∈ U0, ¬ F.Adj h z := by
        intro z hz hhz
        simp only [U0, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with h1 | h1 | h1 | h1 | h1 | h1 | h1
        · rw [h1] at hhz
          have hm : h ∈ F.neighborFinset X := (SimpleGraph.mem_neighborFinset _ _ _).mpr (F.symm.symm _ _ hhz)
          rw [hnbX] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h2 | h2 <;> exact hh_not_U0 (by rw [h2]; simp [U0])
        · rw [h1] at hhz; exact hhz.2 (hch_r.trans hcrs)
        · rw [h1] at hhz
          have hm : h ∈ F.neighborFinset Y := (SimpleGraph.mem_neighborFinset _ _ _).mpr (F.symm.symm _ _ hhz)
          rw [hnbY] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h2 | h2 <;> exact hh_not_U0 (by rw [h2]; simp [U0])
        · rw [h1] at hhz; exact hhz.2 (hch_r.trans (hcrs.trans hcAs.symm))
        · rw [h1] at hhz; exact hhz.2 (hch_r.trans (hcrs.trans hcBs.symm))
        · rw [h1] at hhz; exact hneither.1 (F.symm.symm _ _ hhz)
        · rw [h1] at hhz; exact hneither.2 (F.symm.symm _ _ hhz)
      have hN0 : ∀ z ∈ U0, ¬ N.Adj h z := fun z _ hhz => by
        have hpos : 0 < N.degree h := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨z, (SimpleGraph.mem_neighborFinset _ _ _).mpr hhz⟩
        omega
      change (crossingGraph H (switchCut c U0)).degree h = 3
      rw [switchCut_degree_out_unchanged H c U0 hh_not_U0 hF0 hN0]
      exact hhF3
    have hnomid'' : ∀ x' p y', ¬ IsMiddleTriple H c'' x' p y' := by
      intro x' p y' hmid
      rcases ht_all p hmid.2.1 with rfl | rfl | rfl
      · exact not_middle_of_high_neighbor
          ((switchCut_crossing_adj_out_out hr_not_U0 hx_not_U0).mpr (F.symm.symm _ _ hxr))
          hxF''_3 x' y' hmid
      · exact not_middle_of_high_neighbor
          ((switchCut_crossing_adj_in_in (by simp [U0]) (by simp [U0])).mpr (F.symm.symm _ _ hXs))
          hXF''_3 x' y' hmid
      · exact not_middle_of_high_neighbor
          ((switchCut_crossing_adj_out_out ht_not_U0 hh_not_U0).mpr hth)
          hhF''_3 x' y' hmid
    have hlt := zero_low_triples_solve hHY htfG hcubicG htight v hconnH hnoleaf
      hmax'' hnomid'' (hno_end c'' hmax'')
    omega
  rcases hh_adj_uu' with huh | hu'h
  · exact mated_subcase_two_common_oriented hHY hconnG htfG hcubicG htight v hconnH hnoleaf hge
      hmax hmid1 hmid2 hrs hxa har hyb hbr hXA hAs hYB hBs hxX htH htr hts ht_all hh_ab hth htj
      hjH3 hjF2 hAu hBu hAu' hBu' huu' huh hju_not hju'_not
  · exact mated_subcase_two_common_oriented hHY hconnG htfG hcubicG htight v hconnH hnoleaf hge
      hmax hmid1 hmid2 hrs hxa har hyb hbr hXA hAs hYB hBs hxX htH htr hts ht_all hh_ab hth htj
      hjH3 hjF2 hAu' hBu' hAu hBu huu'.symm hu'h hju'_not hju_not

/-- Case 2 of `prop:mated`: flipping `{x, r, y}` activates the third port `t` as a middle center. -/
private lemma mated_flip_activates_t_case
    (hHY : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      H.Connected → (∀ v : Fin n, 2 ≤ H.degree v) → (∃ v : Fin n, 3 ≤ H.degree v) →
      (∀ C₁ C₂ : (lowSubgraph H).ConnectedComponent,
        4 ≤ (lowCompVerts H C₁).card → 4 ≤ (lowCompVerts H C₂).card → C₁ = C₂) →
      2 * totalDominationNumber H ≤ n + hyChargedCount H)
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconnG : G.Connected) (htfG : G.CliqueFree 3) (hcubicG : G.IsRegularOfDegree 3)
    (htight : 4 * k12IsolationNumber G = Fintype.card V)
    (v : V)
    (hconnH : (G.induce {x : V | x ≠ v}).Connected)
    (hnoleaf : ∀ c' : {x : V | x ≠ v} → Bool,
      IsMaxCut (G.induce {x : V | x ≠ v}) c' →
      ∀ x, 2 ≤ (crossingGraph (G.induce {x : V | x ≠ v}) c').degree x)
    (hge : k12IsolationNumber G ≤ k12IsolationNumber (G.induce {x : V | x ≠ v}))
    {c : {x : V | x ≠ v} → Bool} (hmax : IsMaxCut (G.induce {x : V | x ≠ v}) c)
    {x r y a b X s Y A B t : {x : V | x ≠ v}}
    (hmid1 : IsMiddleTriple (G.induce {x : V | x ≠ v}) c x r y)
    (hmid2 : IsMiddleTriple (G.induce {x : V | x ≠ v}) c X s Y) (hrs : r ≠ s)
    (hnot3 : ∀ {p x' y'}, p ≠ r → p ≠ s → ¬ IsMiddleTriple (G.induce {x : V | x ≠ v}) c x' p y')
    (hxa : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj x a) (har : a ≠ r)
    (hyb : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj y b) (hbr : b ≠ r)
    (hXA : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj X A) (hAs : A ≠ s)
    (hYB : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj Y B) (hBs : B ≠ s)
    (hxX : (noncrossingGraph (G.induce {x : V | x ≠ v}) c).Adj x X)
    (htH : (G.induce {x : V | x ≠ v}).degree t = 2) (htr : t ≠ r) (hts : t ≠ s)
    (ht_all : ∀ p, (G.induce {x : V | x ≠ v}).degree p = 2 → p = r ∨ p = s ∨ p = t)
    {x' y' : {x : V | x ≠ v}}
    (ht_mid1 : IsMiddleTriple (G.induce {x : V | x ≠ v}) (switchCut c {x, r, y}) x' t y') :
    False := by
  let H := G.induce {x : V | x ≠ v}
  let F := crossingGraph H c
  let N := noncrossingGraph H c
  let U1 : Finset {x : V | x ≠ v} := {x, r, y}
  let c1 := switchCut c U1
  let F1 := crossingGraph H c1
  have ⟨hxy, hrH, hxH, hyH, hxF, hrF, hyF, hxr, hry⟩ := hmid1
  have ⟨hXY, hsH, hXH, hYH, hXF, hsF, hYF, hXs, hsY⟩ := hmid2
  have ⟨hx'y', _, hx'H, hy'H, hx'F1, _, hy'F1, hx't1, hty'1⟩ := ht_mid1
  have htf := induce_ne_cliqueFree_three htfG v
  have hdeg := induce_ne_degree_two_or_three hcubicG v
  have hports := induce_ne_ports_indep htfG hcubicG v
  have hk2 : 2 ≤ k12IsolationNumber G := two_le_k12IsolationNumber_of_tight htfG hcubicG htight v
  obtain ⟨_, hno_end_imp⟩ :=
    disjoint_ext_pairs_and_no_endport hHY hconnG htfG hcubicG htight v hconnH hnoleaf hge
  obtain ⟨hno_share, _⟩ := hno_end_imp ⟨c, hmax, x, r, y, X, s, Y, hmid1, hmid2, hrs⟩
  obtain ⟨haF3, hbF3, _, _, haN0, hbN0, _, _, _, _, hcxr⟩ :=
    middleTriple_ext_props htf hdeg hports hnoleaf hmax hmid1 hxa har hyb hbr
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hcXs⟩ :=
    middleTriple_ext_props htf hdeg hports hnoleaf hmax hmid2 hXA hAs hYB hBs
  have hcrs : c r = c s := bool_eq_of_ne_ne hcxr.symm (hxX.2.symm ▸ hcXs)
  have hdisj := mated_blocks_disjoint hHY hconnG htfG hcubicG htight v hconnH hnoleaf hge
    hmax hmid1 hmid2 hrs hxa har hyb hbr hXA hAs hYB hBs hcrs
  have ht_not : t ∉ U1 := by
    simp only [U1, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun hEq => by rw [← hEq] at hxH; omega, htr, fun hEq => by rw [← hEq] at hyH; omega⟩
  have h_arm_not : ∀ z, F1.Adj t z → z ∉ U1 := by
    intro z htz hzU
    simp only [U1, Finset.mem_insert, Finset.mem_singleton] at hzU
    rcases hzU with hzx | hzr | hzy
    · rw [hzx] at htz; exact hno_share r t x hrH htH htr.symm ⟨H.symm.symm _ _ hxr.1, htz.1⟩
    · rw [hzr] at htz; exact hports t r htH hrH htz.1
    · rw [hzy] at htz; exact hno_share r t y hrH htH htr.symm ⟨hry.1, htz.1⟩
  have hx'_not : x' ∉ U1 := h_arm_not x' (F1.symm.symm _ _ hx't1)
  have hy'_not : y' ∉ U1 := h_arm_not y' hty'1
  have hF_tx' : F.Adj t x' :=
    (switchCut_crossing_adj_out_out ht_not hx'_not).mp (F1.symm.symm _ _ hx't1)
  have hF_ty' : F.Adj t y' :=
    (switchCut_crossing_adj_out_out ht_not hy'_not).mp hty'1
  have hnbx : F.neighborFinset x = {r, a} := neighborFinset_eq_pair_of_deg_two hxF har.symm hxr hxa
  have hnbr : F.neighborFinset r = {x, y} :=
    neighborFinset_eq_pair_of_deg_two hrF hxy (F.symm.symm _ _ hxr) hry
  have hnby : F.neighborFinset y = {r, b} :=
    neighborFinset_eq_pair_of_deg_two hyF hbr.symm (F.symm.symm _ _ hry) hyb
  have hdrop_mem_ab : ∀ z, z ∉ U1 → F.degree z = 3 → F1.degree z = 2 → z = a ∨ z = b := by
    intro z hz_not hzF3 hzF1_2
    have hdegz := switchCut_degree_out_add H c U1 hz_not
    have hpos : 1 ≤ (F.neighborFinset z ∩ U1).card := by
      change F1.degree z + (F.neighborFinset z ∩ U1).card =
        F.degree z + (N.neighborFinset z ∩ U1).card at hdegz
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    have hzw : F.Adj z w := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hw).1
    have hwU : w ∈ U1 := (Finset.mem_inter.mp hw).2
    simp only [U1, Finset.mem_insert, Finset.mem_singleton] at hwU
    rcases hwU with hwx | hwr | hwy
    · rw [hwx] at hzw
      have hm : z ∈ F.neighborFinset x := (SimpleGraph.mem_neighborFinset _ _ _).mpr (F.symm.symm _ _ hzw)
      rw [hnbx] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h1
      · exact (hz_not (by rw [h1]; simp [U1])).elim
      · exact Or.inl h1
    · rw [hwr] at hzw
      have hm : z ∈ F.neighborFinset r := (SimpleGraph.mem_neighborFinset _ _ _).mpr (F.symm.symm _ _ hzw)
      rw [hnbr] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h1 <;> exact (hz_not (by rw [h1]; simp [U1])).elim
    · rw [hwy] at hzw
      have hm : z ∈ F.neighborFinset y := (SimpleGraph.mem_neighborFinset _ _ _).mpr (F.symm.symm _ _ hzw)
      rw [hnby] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h1
      · exact (hz_not (by rw [h1]; simp [U1])).elim
      · exact Or.inr h1
  have htF2 : F.degree t = 2 := by
    have h1 := hnoleaf c hmax t
    have h2 := degree_crossing_add_noncrossing H c t
    have htH' : H.degree t = 2 := htH
    change 2 ≤ F.degree t at h1
    change F.degree t + N.degree t = H.degree t at h2
    omega
  have hx'_cases : F.degree x' = 2 ∨ F.degree x' = 3 := by
    have h1 := hnoleaf c hmax x'
    have h2 := degree_crossing_add_noncrossing H c x'
    have hx'H' : H.degree x' = 3 := hx'H
    change 2 ≤ F.degree x' at h1
    change F.degree x' + N.degree x' = H.degree x' at h2
    omega
  have hy'_cases : F.degree y' = 2 ∨ F.degree y' = 3 := by
    have h1 := hnoleaf c hmax y'
    have h2 := degree_crossing_add_noncrossing H c y'
    have hy'H' : H.degree y' = 3 := hy'H
    change 2 ≤ F.degree y' at h1
    change F.degree y' + N.degree y' = H.degree y' at h2
    omega
  obtain ⟨h, j, hh_ab, hth, htj, hjH3, hjF2⟩ : ∃ h j,
      (h = a ∨ h = b) ∧ F.Adj t h ∧ F.Adj t j ∧ H.degree j = 3 ∧ F.degree j = 2 := by
    rcases hx'_cases with hx'2 | hx'3 <;> rcases hy'_cases with hy'2 | hy'3
    · exfalso
      exact hnot3 htr hts ⟨hx'y', htH, hx'H, hy'H, hx'2, htF2, hy'2, F.symm.symm _ _ hF_tx', hF_ty'⟩
    · exact ⟨y', x', hdrop_mem_ab y' hy'_not hy'3 hy'F1, hF_ty', hF_tx', hx'H, hx'2⟩
    · exact ⟨x', y', hdrop_mem_ab x' hx'_not hx'3 hx'F1, hF_tx', hF_ty', hy'H, hy'2⟩
    · exfalso
      have hx'ab := hdrop_mem_ab x' hx'_not hx'3 hx'F1
      have hy'ab := hdrop_mem_ab y' hy'_not hy'3 hy'F1
      have htab : F.Adj t a ∧ F.Adj t b := by
        rcases hx'ab with rfl | rfl <;> rcases hy'ab with rfl | rfl
        · exact (hx'y' rfl).elim
        · exact ⟨hF_tx', hF_ty'⟩
        · exact ⟨hF_ty', hF_tx'⟩
        · exact (hx'y' rfl).elim
      have hlt := antipodal_two_port_hexagon hHY hconnG htfG hcubicG htight v hconnH hnoleaf
        hmax hmid1 hxa har hyb hbr htH htr htab.1 htab.2
      omega
  have ht_not_mid2 : ∀ x'' y'', ¬ IsMiddleTriple H (switchCut c {X, s, Y}) x'' t y'' := by
    let U2 : Finset {x : V | x ≠ v} := {X, s, Y}
    have ht_n2 : t ∉ U2 := by
      simp only [U2, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun hEq => by rw [← hEq] at hXH; omega, hts, fun hEq => by rw [← hEq] at hYH; omega⟩
    have hh_n2 : h ∉ U2 := by
      intro hm
      have hmem1 : h ∈ ({x, r, y, a, b} : Finset _) := by
        rcases hh_ab with rfl | rfl <;> simp
      have hmem2 : h ∈ ({X, s, Y, A, B} : Finset _) := by
        simp only [U2, Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
      exact Finset.disjoint_left.mp hdisj hmem1 hmem2
    have hhF3 : F.degree h = 3 := by rcases hh_ab with rfl | rfl; exact haF3; exact hbF3
    have hhN0 : N.degree h = 0 := by rcases hh_ab with rfl | rfl; exact haN0; exact hbN0
    have hnbX : F.neighborFinset X = {s, A} := neighborFinset_eq_pair_of_deg_two hXF hAs.symm hXs hXA
    have hnbs : F.neighborFinset s = {X, Y} :=
      neighborFinset_eq_pair_of_deg_two hsF hXY (F.symm.symm _ _ hXs) hsY
    have hnbY : F.neighborFinset Y = {s, B} :=
      neighborFinset_eq_pair_of_deg_two hYF hBs.symm (F.symm.symm _ _ hsY) hYB
    have hmem1_h : h ∈ ({x, r, y, a, b} : Finset _) := by rcases hh_ab with rfl | rfl <;> simp
    have hF0 : ∀ z ∈ U2, ¬ F.Adj h z := by
      intro z hz hhz
      simp only [U2, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h1 | h1 | h1
      · rw [h1] at hhz
        have hm : h ∈ F.neighborFinset X := (SimpleGraph.mem_neighborFinset _ _ _).mpr (F.symm.symm _ _ hhz)
        rw [hnbX] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h2 | h2 <;> exact Finset.disjoint_left.mp hdisj hmem1_h (by rw [h2]; simp)
      · rw [h1] at hhz
        have hm : h ∈ F.neighborFinset s := (SimpleGraph.mem_neighborFinset _ _ _).mpr (F.symm.symm _ _ hhz)
        rw [hnbs] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h2 | h2 <;> exact hh_n2 (by rw [h2]; simp [U2])
      · rw [h1] at hhz
        have hm : h ∈ F.neighborFinset Y := (SimpleGraph.mem_neighborFinset _ _ _).mpr (F.symm.symm _ _ hhz)
        rw [hnbY] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h2 | h2 <;> exact Finset.disjoint_left.mp hdisj hmem1_h (by rw [h2]; simp)
    have hN0 : ∀ z ∈ U2, ¬ N.Adj h z := fun z _ hhz => by
      have hpos : 0 < N.degree h := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨z, (SimpleGraph.mem_neighborFinset _ _ _).mpr hhz⟩
      omega
    have hhF2_3 : (crossingGraph H (switchCut c U2)).degree h = 3 := by
      rw [switchCut_degree_out_unchanged H c U2 hh_n2 hF0 hN0]; exact hhF3
    exact not_middle_of_high_neighbor ((switchCut_crossing_adj_out_out ht_n2 hh_n2).mpr hth) hhF2_3
  have ht_all_sr : ∀ p, H.degree p = 2 → p = s ∨ p = r ∨ p = t := by
    intro p hp; rcases ht_all p hp with rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
  have hno_ab := mated_singleton_test hHY hconnG htfG hcubicG htight v hconnH hnoleaf hge
    hmax hmid2 hmid1 hrs.symm hXA hAs hYB hBs hxa har hyb hbr (N.symm.symm _ _ hxX)
    ht_all_sr ht_not_mid2
  by_cases htwo : ∃ u u', F.Adj A u ∧ F.Adj B u ∧ F.Adj A u' ∧ F.Adj B u' ∧ u ≠ u'
  · obtain ⟨u, u', hAu, hBu, hAu', hBu', huu'⟩ := htwo
    exact mated_subcase_two_common hHY hconnG htfG hcubicG htight v hconnH hnoleaf hge
      hmax hmid1 hmid2 hrs hxa har hyb hbr hXA hAs hYB hBs hxX htH htr hts ht_all hh_ab hth htj
      hjH3 hjF2 hAu hBu hAu' hBu' huu'
  · push Not at htwo
    exact mated_subcase_unique_common hHY hconnG htfG hcubicG htight v hconnH hnoleaf hge
      hmax hmid1 hmid2 hrs hnot3 hxa har hyb hbr hXA hAs hYB hBs hxX htH ht_all hh_ab hth
      hno_ab (fun u1 u2 h1A h1B h2A h2B => htwo u1 u2 h1A h1B h2A h2B)

end MatedMiddleTriples

/-- **Proposition 5.3 (`prop:mated`, Mated Pair of Middle Triples):**
Under the standing leaf-free hypothesis on `H = G - v`, if some maximum cut `c` of `H` has exactly
two middle triples `x - r - y` and `X - s - Y` (`r ≠ s`, with the third port not being a middle
center in `c`) joined by an inter-arm noncrossing edge `(noncrossingGraph H c).Adj x X`, then
`k12IsolationNumber H ≤ k12IsolationNumber G - 1`. -/
theorem mated_pair_of_middle_triples
    (hHY : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      H.Connected → (∀ v : Fin n, 2 ≤ H.degree v) → (∃ v : Fin n, 3 ≤ H.degree v) →
      (∀ C₁ C₂ : (lowSubgraph H).ConnectedComponent,
        4 ≤ (lowCompVerts H C₁).card → 4 ≤ (lowCompVerts H C₂).card → C₁ = C₂) →
      2 * totalDominationNumber H ≤ n + hyChargedCount H)
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconnG : G.Connected) (htfG : G.CliqueFree 3) (hcubicG : G.IsRegularOfDegree 3)
    (htight : 4 * k12IsolationNumber G = Fintype.card V)
    (v : V)
    (hconnH : (G.induce {x : V | x ≠ v}).Connected)
    (hnoleaf : ∀ c' : {x : V | x ≠ v} → Bool,
      IsMaxCut (G.induce {x : V | x ≠ v}) c' →
      ∀ x, 2 ≤ (crossingGraph (G.induce {x : V | x ≠ v}) c').degree x)
    {c : {x : V | x ≠ v} → Bool} (hmax : IsMaxCut (G.induce {x : V | x ≠ v}) c)
    {x r y X s Y : {x : V | x ≠ v}}
    (hmid1 : IsMiddleTriple (G.induce {x : V | x ≠ v}) c x r y)
    (hmid2 : IsMiddleTriple (G.induce {x : V | x ≠ v}) c X s Y)
    (hrs : r ≠ s)
    (hnot3 : ∀ {p x' y'}, p ≠ r → p ≠ s → ¬ IsMiddleTriple (G.induce {x : V | x ≠ v}) c x' p y')
    (hxX : (noncrossingGraph (G.induce {x : V | x ≠ v}) c).Adj x X) :
    k12IsolationNumber (G.induce {x : V | x ≠ v}) ≤ k12IsolationNumber G - 1 := by
  by_contra hlt
  have hk2 : 2 ≤ k12IsolationNumber G := two_le_k12IsolationNumber_of_tight htfG hcubicG htight v
  have hge : k12IsolationNumber G ≤ k12IsolationNumber (G.induce {x : V | x ≠ v}) := by omega
  let H := G.induce {x : V | x ≠ v}
  let N := noncrossingGraph H c
  have ⟨_, hrH, _, _, hxF, _, hyF, hxr, _⟩ := hmid1
  have ⟨_, hsH, _, _, hXF, _, hYF, hXs, _⟩ := hmid2
  obtain ⟨t, htH, htr, hts, ht_all⟩ := exists_unique_third_port hcubicG v hrH hsH hrs
  obtain ⟨a, hxa, har⟩ := exists_other_neighbor_of_deg_two (a := r) hxF
  obtain ⟨b, hyb, hbr⟩ := exists_other_neighbor_of_deg_two (a := r) hyF
  obtain ⟨A, hXA, hAs⟩ := exists_other_neighbor_of_deg_two (a := s) hXF
  obtain ⟨B, hYB, hBs⟩ := exists_other_neighbor_of_deg_two (a := s) hYF
  have hcrs : c r = c s := bool_eq_of_ne_ne hxr.2.symm (hxX.2.symm ▸ hXs.2)
  by_cases hact1 : ∃ x' y', IsMiddleTriple H (switchCut c {x, r, y}) x' t y'
  · obtain ⟨x', y', ht_mid1⟩ := hact1
    exact mated_flip_activates_t_case hHY hconnG htfG hcubicG htight v hconnH hnoleaf hge
      hmax hmid1 hmid2 hrs hnot3 hxa har hyb hbr hXA hAs hYB hBs hxX htH htr hts ht_all ht_mid1
  · by_cases hact2 : ∃ x' y', IsMiddleTriple H (switchCut c {X, s, Y}) x' t y'
    · obtain ⟨x', y', ht_mid2⟩ := hact2
      have hnot3' : ∀ {p x' y'}, p ≠ s → p ≠ r → ¬ IsMiddleTriple H c x' p y' :=
        fun hps hpr => hnot3 hpr hps
      have ht_all' : ∀ p, H.degree p = 2 → p = s ∨ p = r ∨ p = t := by
        intro p hp; rcases ht_all p hp with rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr rfl)
      exact mated_flip_activates_t_case hHY hconnG htfG hcubicG htight v hconnH hnoleaf hge
        hmax hmid2 hmid1 hrs.symm hnot3' hXA hAs hYB hBs hxa har hyb hbr (N.symm.symm _ _ hxX)
        htH hts htr ht_all' ht_mid2
    · push Not at hact1 hact2
      have hno_AB := mated_singleton_test hHY hconnG htfG hcubicG htight v hconnH hnoleaf hge
        hmax hmid1 hmid2 hrs hxa har hyb hbr hXA hAs hYB hBs hxX ht_all hact1
      have ht_all' : ∀ p, H.degree p = 2 → p = s ∨ p = r ∨ p = t := by
        intro p hp; rcases ht_all p hp with rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr rfl)
      have hno_ab := mated_singleton_test hHY hconnG htfG hcubicG htight v hconnH hnoleaf hge
        hmax hmid2 hmid1 hrs.symm hXA hAs hYB hBs hxa har hyb hbr (N.symm.symm _ _ hxX)
        ht_all' hact2
      exact mated_simultaneous_zero_common hHY hconnG htfG hcubicG htight v hconnH hnoleaf hge
        hmax hmid1 hmid2 hrs hnot3 hxa har hyb hbr hXA hAs hYB hBs hcrs hno_ab hno_AB

/-- Corollary of Proposition 5.3: under `k12IsolationNumber G ≤ k12IsolationNumber H`, in any
maximum cut `c` of `H` with exactly two middle triples `x - r - y` and `X - s - Y` (`r ≠ s`),
there is no inter-arm noncrossing edge between `x` and `X`. -/
theorem no_two_middles_mated
    (hHY : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      H.Connected → (∀ v : Fin n, 2 ≤ H.degree v) → (∃ v : Fin n, 3 ≤ H.degree v) →
      (∀ C₁ C₂ : (lowSubgraph H).ConnectedComponent,
        4 ≤ (lowCompVerts H C₁).card → 4 ≤ (lowCompVerts H C₂).card → C₁ = C₂) →
      2 * totalDominationNumber H ≤ n + hyChargedCount H)
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconnG : G.Connected) (htfG : G.CliqueFree 3) (hcubicG : G.IsRegularOfDegree 3)
    (htight : 4 * k12IsolationNumber G = Fintype.card V)
    (v : V)
    (hconnH : (G.induce {x : V | x ≠ v}).Connected)
    (hnoleaf : ∀ c' : {x : V | x ≠ v} → Bool,
      IsMaxCut (G.induce {x : V | x ≠ v}) c' →
      ∀ x, 2 ≤ (crossingGraph (G.induce {x : V | x ≠ v}) c').degree x)
    (hge : k12IsolationNumber G ≤ k12IsolationNumber (G.induce {x : V | x ≠ v}))
    {c : {x : V | x ≠ v} → Bool} (hmax : IsMaxCut (G.induce {x : V | x ≠ v}) c)
    {x r y X s Y : {x : V | x ≠ v}}
    (hmid1 : IsMiddleTriple (G.induce {x : V | x ≠ v}) c x r y)
    (hmid2 : IsMiddleTriple (G.induce {x : V | x ≠ v}) c X s Y)
    (hrs : r ≠ s)
    (hnot3 : ∀ {p x' y'}, p ≠ r → p ≠ s → ¬ IsMiddleTriple (G.induce {x : V | x ≠ v}) c x' p y') :
    ¬ (noncrossingGraph (G.induce {x : V | x ≠ v}) c).Adj x X := by
  intro hxX
  have hk2 : 2 ≤ k12IsolationNumber G := two_le_k12IsolationNumber_of_tight htfG hcubicG htight v
  have hlt := mated_pair_of_middle_triples hHY hconnG htfG hcubicG htight v hconnH hnoleaf
    hmax hmid1 hmid2 hrs hnot3 hxX
  omega
