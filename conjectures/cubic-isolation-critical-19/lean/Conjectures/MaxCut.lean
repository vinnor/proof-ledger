import Conjectures.Spec
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Sym.Sym2
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic

set_option autoImplicit false

open SimpleGraph

/-!
# Section 2: Maximum-Cut Preliminaries, Crossing Leaves, and Quotients

Formalization of Section 2 (`sec:prelim`) of `paper.tex`:
1. Cuts, `crossingGraph`, `noncrossingGraph`, `cutSize`, `IsMaxCut`, `switchCut`, `switchSlack`,
   `edgeCountIn`, and the switch loss formula.
2. Lemma 2.1 (`lem:maxcut-basic`): basic degree bounds, noncrossing matching, component
   preservation, and total-domination to `K_{1,2}`-isolation bridge.
3. Lemma 2.2 (`lem:leaf-switch`): crossing-leaf structure, leaf-deleted crossing graph `F'`,
   no all-cubic 3-path of degree-2 vertices in `F'`, and isolation bridge from `F'`.
4. Lemma 2.3 (`lem:noleaf-base`): no-leaf path restriction (low triples are middle or endport;
   no 4-vertex low path) and bipartite low-triple quotient lift.
-/

/-! ## 1. Cuts, Crossing Graph, Noncrossing Graph, Max Cuts, and Switching -/

/-- The bipartite spanning subgraph of `X` consisting of all edges crossing cut `c`. -/
def crossingGraph {V : Type*} (X : SimpleGraph V) (c : V → Bool) : SimpleGraph V where
  Adj u v := X.Adj u v ∧ c u ≠ c v
  symm := ⟨fun _ _ ⟨h, hc⟩ => ⟨X.symm.symm _ _ h, hc.symm⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => X.loopless.irrefl _ h⟩

instance instDecidableRelCrossingGraph {V : Type*} (X : SimpleGraph V) [DecidableRel X.Adj]
    (c : V → Bool) : DecidableRel (crossingGraph X c).Adj := fun u v => by
  dsimp [crossingGraph]
  infer_instance

/-- The spanning subgraph of `X` consisting of all noncrossing (same-side) edges under cut `c`. -/
def noncrossingGraph {V : Type*} (X : SimpleGraph V) (c : V → Bool) : SimpleGraph V where
  Adj u v := X.Adj u v ∧ c u = c v
  symm := ⟨fun _ _ ⟨h, hc⟩ => ⟨X.symm.symm _ _ h, hc.symm⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => X.loopless.irrefl _ h⟩

instance instDecidableRelNoncrossingGraph {V : Type*} (X : SimpleGraph V) [DecidableRel X.Adj]
    (c : V → Bool) : DecidableRel (noncrossingGraph X c).Adj := fun u v => by
  dsimp [noncrossingGraph]
  infer_instance

@[simp]
lemma crossingGraph_adj {V : Type*} (X : SimpleGraph V) (c : V → Bool) (u v : V) :
    (crossingGraph X c).Adj u v ↔ X.Adj u v ∧ c u ≠ c v := Iff.rfl

@[simp]
lemma noncrossingGraph_adj {V : Type*} (X : SimpleGraph V) (c : V → Bool) (u v : V) :
    (noncrossingGraph X c).Adj u v ↔ X.Adj u v ∧ c u = c v := Iff.rfl

lemma crossingGraph_le {V : Type*} (X : SimpleGraph V) (c : V → Bool) :
    crossingGraph X c ≤ X := fun _ _ h => h.1

lemma noncrossingGraph_le {V : Type*} (X : SimpleGraph V) (c : V → Bool) :
    noncrossingGraph X c ≤ X := fun _ _ h => h.1

lemma crossingGraph_bipartite {V : Type*} (X : SimpleGraph V) (c : V → Bool) {u v : V}
    (h : (crossingGraph X c).Adj u v) : c u ≠ c v := h.2

lemma neighborFinset_crossing_disjoint_noncrossing {V : Type*} [Fintype V] [DecidableEq V]
    (X : SimpleGraph V) [DecidableRel X.Adj] (c : V → Bool) (x : V) :
    Disjoint ((crossingGraph X c).neighborFinset x) ((noncrossingGraph X c).neighborFinset x) := by
  rw [Finset.disjoint_left]
  intro y hy1 hy2
  rw [SimpleGraph.mem_neighborFinset] at hy1 hy2
  exact hy1.2 hy2.2

lemma neighborFinset_crossing_union_noncrossing {V : Type*} [Fintype V] [DecidableEq V]
    (X : SimpleGraph V) [DecidableRel X.Adj] (c : V → Bool) (x : V) :
    (crossingGraph X c).neighborFinset x ∪ (noncrossingGraph X c).neighborFinset x =
      X.neighborFinset x := by
  ext y
  simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset, crossingGraph_adj,
    noncrossingGraph_adj]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro h
    by_cases hc : c x = c y
    · exact Or.inr ⟨h, hc⟩
    · exact Or.inl ⟨h, hc⟩

lemma degree_crossing_add_noncrossing {V : Type*} [Fintype V] [DecidableEq V]
    (X : SimpleGraph V) [DecidableRel X.Adj] (c : V → Bool) (x : V) :
    (crossingGraph X c).degree x + (noncrossingGraph X c).degree x = X.degree x := by
  simp only [← SimpleGraph.card_neighborFinset_eq_degree]
  rw [← Finset.card_union_of_disjoint (neighborFinset_crossing_disjoint_noncrossing X c x),
    neighborFinset_crossing_union_noncrossing]

/-- The number of crossing edges of cut `c` in `X`. -/
def cutSize {V : Type*} [Fintype V] [DecidableEq V]
    (X : SimpleGraph V) [DecidableRel X.Adj] (c : V → Bool) : ℕ :=
  ((crossingGraph X c).edgeFinset).card

lemma two_mul_cutSize {V : Type*} [Fintype V] [DecidableEq V]
    (X : SimpleGraph V) [DecidableRel X.Adj] (c : V → Bool) :
    2 * cutSize X c = ∑ v : V, (crossingGraph X c).degree v := by
  unfold cutSize
  exact (SimpleGraph.sum_degrees_eq_twice_card_edges (crossingGraph X c)).symm

/-- `c` is a maximum cut of `X` if no cut has strictly more crossing edges. -/
def IsMaxCut {V : Type*} [Fintype V] [DecidableEq V]
    (X : SimpleGraph V) [DecidableRel X.Adj] (c : V → Bool) : Prop :=
  ∀ c' : V → Bool, cutSize X c' ≤ cutSize X c

/-- Every finite simple graph admits a maximum cut. -/
lemma exists_isMaxCut {V : Type*} [Fintype V] [DecidableEq V]
    (X : SimpleGraph V) [DecidableRel X.Adj] :
    ∃ c : V → Bool, IsMaxCut X c := by
  have hne : (Finset.univ : Finset (V → Bool)).Nonempty := ⟨fun _ => false, Finset.mem_univ _⟩
  obtain ⟨c, _, hc⟩ := Finset.exists_max_image (Finset.univ : Finset (V → Bool)) (cutSize X) hne
  exact ⟨c, fun c' => hc c' (Finset.mem_univ c')⟩

/-- Switching the colors of all vertices in `U`. -/
def switchCut {V : Type*} [DecidableEq V] (c : V → Bool) (U : Finset V) : V → Bool :=
  fun x => if x ∈ U then !(c x) else c x

/-- The switch slack `sl(x) = d_F(x) - d_nc(x)` of a vertex `x` under cut `c`. -/
def switchSlack {V : Type*} [Fintype V] [DecidableEq V]
    (X : SimpleGraph V) [DecidableRel X.Adj] (c : V → Bool) (x : V) : ℤ :=
  ((crossingGraph X c).degree x : ℤ) - ((noncrossingGraph X c).degree x : ℤ)

/-- The number of edges of `G` with both endpoints in `U`. -/
def edgeCountIn {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) : ℕ :=
  (G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ U)).card

lemma two_mul_edgeCountIn {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    2 * edgeCountIn G U = ∑ u ∈ U, ((G.neighborFinset u) ∩ U).card := by
  let H : SimpleGraph {x : V // x ∈ U} := G.induce (U : Set V)
  have hcard : edgeCountIn G U = H.edgeFinset.card := by
    unfold edgeCountIn
    symm
    refine Finset.card_bij (fun e _ => e.map Subtype.val) ?_ ?_ ?_
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeSet] at he
        refine ⟨?_, ?_⟩
        · rw [Sym2.map_mk, SimpleGraph.mem_edgeSet]
          exact he
        · intro w hw
          rw [Sym2.map_mk, Sym2.mem_iff] at hw
          rcases hw with rfl | rfl
          · exact u.2
          · exact v.2
    · intro e₁ _ e₂ _ heq
      exact Sym2.map.injective Subtype.val_injective heq
    · intro e he
      rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
      obtain ⟨hadj, hmem⟩ := he
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeSet] at hadj
        have hu : u ∈ U := hmem u (Sym2.mem_mk_left u v)
        have hv : v ∈ U := hmem v (Sym2.mem_mk_right u v)
        refine ⟨s(⟨u, hu⟩, ⟨v, hv⟩), ?_, rfl⟩
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        exact hadj
  have hdeg : ∀ u : {x : V // x ∈ U}, H.degree u = ((G.neighborFinset u.1) ∩ U).card := by
    intro u
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
    · intro v hv
      rw [SimpleGraph.mem_neighborFinset] at hv
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
      exact ⟨hv, v.2⟩
    · intro v₁ _ v₂ _ heq
      exact Subtype.ext heq
    · intro v hv
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hv
      refine ⟨⟨v, hv.2⟩, ?_, rfl⟩
      rw [SimpleGraph.mem_neighborFinset]
      exact hv.1
  calc
    2 * edgeCountIn G U = 2 * H.edgeFinset.card := by rw [hcard]
    _ = ∑ u : {x : V // x ∈ U}, H.degree u := (SimpleGraph.sum_degrees_eq_twice_card_edges H).symm
    _ = ∑ u : {x : V // x ∈ U}, ((G.neighborFinset u.1) ∩ U).card := by
        refine Finset.sum_congr rfl fun u _ => hdeg u
    _ = ∑ u ∈ U, ((G.neighborFinset u) ∩ U).card := by
        simpa using Finset.sum_coe_sort U (fun u => ((G.neighborFinset u) ∩ U).card)

lemma edgeCountIn_eq_zero_of_indep {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V)
    (hind : ∀ u ∈ U, ∀ v ∈ U, ¬ G.Adj u v) :
    edgeCountIn G U = 0 := by
  have h2 := two_mul_edgeCountIn G U
  have hzero : ∑ u ∈ U, ((G.neighborFinset u) ∩ U).card = 0 := by
    refine Finset.sum_eq_zero fun u hu => ?_
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro v hv
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hv
    exact hind u hu v hv.2 hv.1
  omega

lemma edgeCountIn_singleton {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    edgeCountIn G {x} = 0 := by
  apply edgeCountIn_eq_zero_of_indep
  intro u hu v hv hadj
  rw [Finset.mem_singleton] at hu hv
  subst hu; subst hv
  exact G.loopless.irrefl _ hadj

lemma edgeCountIn_pair {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x y : V} (hxy : x ≠ y) :
    edgeCountIn G {x, y} = if G.Adj x y then 1 else 0 := by
  have h2 := two_mul_edgeCountIn G {x, y}
  rw [Finset.sum_pair hxy] at h2
  have hx : ((G.neighborFinset x) ∩ {x, y}).card = if G.Adj x y then 1 else 0 := by
    by_cases hadj : G.Adj x y
    · rw [if_pos hadj]
      have heq : (G.neighborFinset x) ∩ {x, y} = {y} := by
        ext z
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hz, rfl | rfl⟩
          · exact (G.loopless.irrefl _ hz).elim
          · rfl
        · rintro rfl
          exact ⟨hadj, Or.inr rfl⟩
      rw [heq, Finset.card_singleton]
    · rw [if_neg hadj]
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro z hz
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
        Finset.mem_singleton] at hz
      rcases hz.2 with rfl | rfl
      · exact G.loopless.irrefl _ hz.1
      · exact hadj hz.1
  have hy : ((G.neighborFinset y) ∩ {x, y}).card = if G.Adj x y then 1 else 0 := by
    by_cases hadj : G.Adj x y
    · rw [if_pos hadj]
      have heq : (G.neighborFinset y) ∩ {x, y} = {x} := by
        ext z
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hz, rfl | rfl⟩
          · rfl
          · exact (G.loopless.irrefl _ hz).elim
        · rintro rfl
          exact ⟨G.symm.symm _ _ hadj, Or.inl rfl⟩
      rw [heq, Finset.card_singleton]
    · rw [if_neg hadj]
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro z hz
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
        Finset.mem_singleton] at hz
      rcases hz.2 with rfl | rfl
      · exact hadj (G.symm.symm _ _ hz.1)
      · exact G.loopless.irrefl _ hz.1
  omega

/-- Auxiliary double-counting of edges between `U` and `Uᶜ`. -/
private lemma sum_boundary_edges_symm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    ∑ x ∈ Finset.univ \ U, ((G.neighborFinset x) ∩ U).card =
      ∑ x ∈ U, ((G.neighborFinset x) \ U).card := by
  have h1 : ∀ x : V, ((G.neighborFinset x) ∩ U).card =
      ∑ y ∈ U, if G.Adj x y then 1 else 0 := by
    intro x
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext y
    simp [Finset.mem_inter, SimpleGraph.mem_neighborFinset, and_comm]
  have h2 : ∀ x : V, ((G.neighborFinset x) \ U).card =
      ∑ y ∈ Finset.univ \ U, if G.Adj x y then 1 else 0 := by
    intro x
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext y
    simp [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, and_comm]
  calc
    ∑ x ∈ Finset.univ \ U, ((G.neighborFinset x) ∩ U).card
      = ∑ x ∈ Finset.univ \ U, ∑ y ∈ U, if G.Adj x y then 1 else 0 := by
          refine Finset.sum_congr rfl fun x _ => h1 x
    _ = ∑ y ∈ U, ∑ x ∈ Finset.univ \ U, if G.Adj x y then 1 else 0 := Finset.sum_comm
    _ = ∑ y ∈ U, ∑ x ∈ Finset.univ \ U, if G.Adj y x then 1 else 0 := by
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
          simp [SimpleGraph.adj_comm]
    _ = ∑ y ∈ U, ((G.neighborFinset y) \ U).card := by
          refine Finset.sum_congr rfl fun y _ => (h2 y).symm

/-- Exact boundary form of the switch loss: crossing edges leaving `U` minus noncrossing edges
leaving `U`. -/
lemma switchCut_cutSize_loss_boundary {V : Type*} [Fintype V] [DecidableEq V]
    (X : SimpleGraph V) [DecidableRel X.Adj] (c : V → Bool) (U : Finset V) :
    (cutSize X c : ℤ) - (cutSize X (switchCut c U) : ℤ) =
      (∑ x ∈ U, (((crossingGraph X c).neighborFinset x \ U).card : ℤ)) -
      (∑ x ∈ U, (((noncrossingGraph X c).neighborFinset x \ U).card : ℤ)) := by
  let F := crossingGraph X c
  let N := noncrossingGraph X c
  let F' := crossingGraph X (switchCut c U)
  have hdeg_in : ∀ x ∈ U,
      (F'.degree x : ℤ) = ((F.neighborFinset x ∩ U).card : ℤ) +
        ((N.neighborFinset x \ U).card : ℤ) := by
    intro x hx
    have hsplit : F'.neighborFinset x = (F.neighborFinset x ∩ U) ∪ (N.neighborFinset x \ U) := by
      ext y
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
        SimpleGraph.mem_neighborFinset, F', F, N, crossingGraph_adj, noncrossingGraph_adj,
        switchCut]
      by_cases hy : y ∈ U
      · simp [hx, hy]
      · simp [hx, hy]
    have hdisj : Disjoint (F.neighborFinset x ∩ U) (N.neighborFinset x \ U) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      exact (Finset.mem_sdiff.mp hy2).2 (Finset.mem_inter.mp hy1).2
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hsplit, Finset.card_union_of_disjoint hdisj]
    push_cast
    rfl
  have hdeg_out : ∀ x ∈ Finset.univ \ U,
      (F'.degree x : ℤ) = ((N.neighborFinset x ∩ U).card : ℤ) +
        ((F.neighborFinset x \ U).card : ℤ) := by
    intro x hx
    have hx' : x ∉ U := (Finset.mem_sdiff.mp hx).2
    have hsplit : F'.neighborFinset x = (N.neighborFinset x ∩ U) ∪ (F.neighborFinset x \ U) := by
      ext y
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
        SimpleGraph.mem_neighborFinset, F', F, N, crossingGraph_adj, noncrossingGraph_adj,
        switchCut]
      by_cases hy : y ∈ U
      · simp [hx', hy]
      · simp [hx', hy]
    have hdisj : Disjoint (N.neighborFinset x ∩ U) (F.neighborFinset x \ U) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      exact (Finset.mem_sdiff.mp hy2).2 (Finset.mem_inter.mp hy1).2
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hsplit, Finset.card_union_of_disjoint hdisj]
    push_cast
    rfl
  have hdeg_split : ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (x : V),
      (G.degree x : ℤ) = ((G.neighborFinset x ∩ U).card : ℤ) + ((G.neighborFinset x \ U).card : ℤ) := by
    intro G _ x
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have h := Finset.card_inter_add_card_sdiff (G.neighborFinset x) U
    omega
  have h2F : (2 : ℤ) * (cutSize X c : ℤ) = ∑ x : V, (F.degree x : ℤ) := by
    have := two_mul_cutSize X c
    exact_mod_cast this
  have h2F' : (2 : ℤ) * (cutSize X (switchCut c U) : ℤ) = ∑ x : V, (F'.degree x : ℤ) := by
    have := two_mul_cutSize X (switchCut c U)
    exact_mod_cast this
  have hpart : ∀ f : V → ℤ, ∑ x : V, f x = (∑ x ∈ U, f x) + ∑ x ∈ Finset.univ \ U, f x := by
    intro f
    rw [← Finset.sum_union Finset.disjoint_sdiff]
    congr 1
    ext x
    simp
  have hdiff_in : (∑ x ∈ U, (F.degree x : ℤ)) - (∑ x ∈ U, (F'.degree x : ℤ)) =
      (∑ x ∈ U, ((F.neighborFinset x \ U).card : ℤ)) -
      (∑ x ∈ U, ((N.neighborFinset x \ U).card : ℤ)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [hdeg_split F x, hdeg_in x hx]
    ring
  have hdiff_out : (∑ x ∈ Finset.univ \ U, (F.degree x : ℤ)) -
      (∑ x ∈ Finset.univ \ U, (F'.degree x : ℤ)) =
      (∑ x ∈ Finset.univ \ U, ((F.neighborFinset x ∩ U).card : ℤ)) -
      (∑ x ∈ Finset.univ \ U, ((N.neighborFinset x ∩ U).card : ℤ)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [hdeg_split F x, hdeg_out x hx]
    ring
  have hsymF : (∑ x ∈ Finset.univ \ U, ((F.neighborFinset x ∩ U).card : ℤ)) =
      ∑ x ∈ U, ((F.neighborFinset x \ U).card : ℤ) := by
    exact_mod_cast sum_boundary_edges_symm F U
  have hsymN : (∑ x ∈ Finset.univ \ U, ((N.neighborFinset x ∩ U).card : ℤ)) =
      ∑ x ∈ U, ((N.neighborFinset x \ U).card : ℤ) := by
    exact_mod_cast sum_boundary_edges_symm N U
  have h2diff : (2 : ℤ) * ((cutSize X c : ℤ) - (cutSize X (switchCut c U) : ℤ)) =
      (2 : ℤ) * ((∑ x ∈ U, ((F.neighborFinset x \ U).card : ℤ)) -
        (∑ x ∈ U, ((N.neighborFinset x \ U).card : ℤ))) := by
    have hA : (2 : ℤ) * ((cutSize X c : ℤ) - (cutSize X (switchCut c U) : ℤ)) =
        ((∑ x ∈ U, (F.degree x : ℤ)) - (∑ x ∈ U, (F'.degree x : ℤ))) +
        ((∑ x ∈ Finset.univ \ U, (F.degree x : ℤ)) -
          (∑ x ∈ Finset.univ \ U, (F'.degree x : ℤ))) := by
      have h1 := hpart (fun x => (F.degree x : ℤ))
      have h2 := hpart (fun x => (F'.degree x : ℤ))
      linarith
    rw [hA, hdiff_in, hdiff_out, hsymF, hsymN]
    ring
  linarith

/-- Switch Loss Formula:
`cutSize(c) - cutSize(switchCut c U) = ∑_{x ∈ U} sl(x) - 2 e_F(U) + 2 e_nc(U)`. -/
theorem switchCut_cutSize_loss {V : Type*} [Fintype V] [DecidableEq V]
    (X : SimpleGraph V) [DecidableRel X.Adj] (c : V → Bool) (U : Finset V) :
    (cutSize X c : ℤ) - (cutSize X (switchCut c U) : ℤ) =
      (∑ x ∈ U, switchSlack X c x) -
      2 * (edgeCountIn (crossingGraph X c) U : ℤ) +
      2 * (edgeCountIn (noncrossingGraph X c) U : ℤ) := by
  let F := crossingGraph X c
  let N := noncrossingGraph X c
  have hbound := switchCut_cutSize_loss_boundary X c U
  have hsplit : ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
      (∑ x ∈ U, ((G.neighborFinset x \ U).card : ℤ)) =
        (∑ x ∈ U, (G.degree x : ℤ)) - 2 * (edgeCountIn G U : ℤ) := by
    intro G _
    have h2 : (2 : ℤ) * (edgeCountIn G U : ℤ) =
        ∑ x ∈ U, ((G.neighborFinset x ∩ U).card : ℤ) := by
      exact_mod_cast two_mul_edgeCountIn G U
    rw [h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have := Finset.card_inter_add_card_sdiff (G.neighborFinset x) U
    omega
  rw [hbound, hsplit F, hsplit N]
  have hsl : ∑ x ∈ U, switchSlack X c x =
      (∑ x ∈ U, (F.degree x : ℤ)) - ∑ x ∈ U, (N.degree x : ℤ) := by
    unfold switchSlack
    rw [Finset.sum_sub_distrib]
  linarith

/-- Corollary of the Switch Loss Formula: in a maximum cut, every subset `U` has nonnegative loss. -/
lemma isMaxCut_switchLoss_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {X : SimpleGraph V} [DecidableRel X.Adj] {c : V → Bool}
    (hmax : IsMaxCut X c) (U : Finset V) :
    0 ≤ (∑ x ∈ U, switchSlack X c x) -
      2 * (edgeCountIn (crossingGraph X c) U : ℤ) +
      2 * (edgeCountIn (noncrossingGraph X c) U : ℤ) := by
  rw [← switchCut_cutSize_loss X c U]
  have hle : cutSize X (switchCut c U) ≤ cutSize X c := hmax (switchCut c U)
  omega

/-- Switching a zero-loss subset of a maximum cut produces another maximum cut. -/
lemma isMaxCut_switchCut_of_loss_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {X : SimpleGraph V} [DecidableRel X.Adj] {c : V → Bool}
    (hmax : IsMaxCut X c) {U : Finset V}
    (hzero : (∑ x ∈ U, switchSlack X c x) -
      2 * (edgeCountIn (crossingGraph X c) U : ℤ) +
      2 * (edgeCountIn (noncrossingGraph X c) U : ℤ) = 0) :
    IsMaxCut X (switchCut c U) := by
  have hloss := switchCut_cutSize_loss X c U
  have heq : cutSize X (switchCut c U) = cutSize X c := by omega
  intro c'
  rw [heq]
  exact hmax c'

/-- Singleton switch specialization: every vertex has nonnegative switch slack in a maximum cut. -/
lemma isMaxCut_switchSlack_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {X : SimpleGraph V} [DecidableRel X.Adj] {c : V → Bool}
    (hmax : IsMaxCut X c) (x : V) :
    0 ≤ switchSlack X c x := by
  have h := isMaxCut_switchLoss_nonneg hmax {x}
  simp only [Finset.sum_singleton, edgeCountIn_singleton, Nat.cast_zero, mul_zero, sub_zero,
    add_zero] at h
  exact h

/-! ## 2. Lemma 2.1 (`lem:maxcut-basic`): Basic Maximum-Cut Properties -/

/-- Lemma 2.1(a)–(b): degree and slack bounds in a maximum cut. -/
lemma maxCut_noncrossing_le_crossing {V : Type*} [Fintype V] [DecidableEq V]
    {X : SimpleGraph V} [DecidableRel X.Adj] {c : V → Bool}
    (hmax : IsMaxCut X c) (x : V) :
    (noncrossingGraph X c).degree x ≤ (crossingGraph X c).degree x := by
  have h := isMaxCut_switchSlack_nonneg hmax x
  unfold switchSlack at h
  omega

lemma maxCut_basic_degree {V : Type*} [Fintype V] [DecidableEq V]
    {X : SimpleGraph V} [DecidableRel X.Adj] {c : V → Bool}
    (hmax : IsMaxCut X c) (x : V) :
    (noncrossingGraph X c).degree x ≤ (crossingGraph X c).degree x ∧
      (X.degree x = 3 → (crossingGraph X c).degree x ∈ ({2, 3} : Finset ℕ) ∧
        (noncrossingGraph X c).degree x ≤ 1) ∧
      (X.degree x = 2 → (crossingGraph X c).degree x ∈ ({1, 2} : Finset ℕ) ∧
        (noncrossingGraph X c).degree x ≤ 1) := by
  have hle := maxCut_noncrossing_le_crossing hmax x
  have hsum := degree_crossing_add_noncrossing X c x
  refine ⟨hle, ?_, ?_⟩
  · intro h3
    refine ⟨?_, by omega⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · intro h2
    refine ⟨?_, by omega⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega

lemma maxCut_noncrossing_deg_le_one {V : Type*} [Fintype V] [DecidableEq V]
    {X : SimpleGraph V} [DecidableRel X.Adj] {c : V → Bool}
    (hsub : ∀ x, X.degree x ≤ 3) (hmax : IsMaxCut X c) (x : V) :
    (noncrossingGraph X c).degree x ≤ 1 := by
  have hle := maxCut_noncrossing_le_crossing hmax x
  have hsum := degree_crossing_add_noncrossing X c x
  have h3 := hsub x
  omega

/-- Lemma 2.1(a): in a maximum cut of a subcubic graph, the noncrossing edges form a matching. -/
lemma maxCut_noncrossing_matching {V : Type*} [Fintype V] [DecidableEq V]
    {X : SimpleGraph V} [DecidableRel X.Adj] {c : V → Bool}
    (hsub : ∀ x, X.degree x ≤ 3) (hmax : IsMaxCut X c)
    {u x y : V}
    (hux : (noncrossingGraph X c).Adj u x) (huy : (noncrossingGraph X c).Adj u y) :
    x = y := by
  by_contra hne
  have hdeg := maxCut_noncrossing_deg_le_one hsub hmax u
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg
  have hsub2 : ({x, y} : Finset V) ⊆ (noncrossingGraph X c).neighborFinset u := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [SimpleGraph.mem_neighborFinset]
    rcases hz with rfl | rfl
    · exact hux
    · exact huy
  have hcard : 2 ≤ ((noncrossingGraph X c).neighborFinset u).card := by
    calc 2 = ({x, y} : Finset V).card := (Finset.card_pair hne).symm
      _ ≤ ((noncrossingGraph X c).neighborFinset u).card := Finset.card_le_card hsub2
  omega

private lemma exists_edge_leaving_of_walk {V : Type*} {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) (P : V → Prop) [DecidablePred P]
    (hu : P u) (hv : ¬ P v) :
    ∃ x y : V, P x ∧ ¬ P y ∧ G.Adj x y := by
  induction p with
  | nil => exact (hv hu).elim
  | @cons a b c hab p' ih =>
    by_cases hb : P b
    · exact ih hb hv
    · exact ⟨a, b, hu, hb, hab⟩

/-- Lemma 2.1(c): in a maximum cut, the crossing graph has the exact same connected components as `X`. -/
theorem maxCut_same_components {V : Type*} [Fintype V] [DecidableEq V]
    {X : SimpleGraph V} [DecidableRel X.Adj] {c : V → Bool}
    (hmax : IsMaxCut X c) (u v : V) :
    X.Reachable u v ↔ (crossingGraph X c).Reachable u v := by
  constructor
  · intro hreach
    by_contra hnot
    let _ : DecidablePred (fun w : V => (crossingGraph X c).Reachable u w) := Classical.decPred _
    obtain ⟨p⟩ := hreach
    obtain ⟨x, y, hx, hy, hxy⟩ := exists_edge_leaving_of_walk p
      (fun w => (crossingGraph X c).Reachable u w) (SimpleGraph.Reachable.refl u) hnot
    let U : Finset V := Finset.univ.filter (fun w => (crossingGraph X c).Reachable u w)
    have hFzero : ∑ a ∈ U, (((crossingGraph X c).neighborFinset a \ U).card : ℤ) = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      have haR : (crossingGraph X c).Reachable u a := (Finset.mem_filter.mp ha).2
      have hemp : (crossingGraph X c).neighborFinset a \ U = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro b hb
        rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hb
        apply hb.2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, haR.trans hb.1.reachable⟩
      rw [hemp, Finset.card_empty, Nat.cast_zero]
    have hnc : (noncrossingGraph X c).Adj x y := by
      refine ⟨hxy, ?_⟩
      by_contra hne
      exact hy (hx.trans (SimpleGraph.Adj.reachable ⟨hxy, hne⟩))
    have hxU : x ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
    have hyU : y ∉ U := fun h => hy (Finset.mem_filter.mp h).2
    have hyMem : y ∈ (noncrossingGraph X c).neighborFinset x \ U :=
      Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hnc, hyU⟩
    have hNpos : (1 : ℤ) ≤ ∑ a ∈ U, (((noncrossingGraph X c).neighborFinset a \ U).card : ℤ) := by
      have h1 : (1 : ℤ) ≤ (((noncrossingGraph X c).neighborFinset x \ U).card : ℤ) := by
        have := Finset.card_pos.mpr ⟨y, hyMem⟩
        omega
      have hle : (((noncrossingGraph X c).neighborFinset x \ U).card : ℤ) ≤
          ∑ a ∈ U, (((noncrossingGraph X c).neighborFinset a \ U).card : ℤ) :=
        Finset.single_le_sum (f := fun a => (((noncrossingGraph X c).neighborFinset a \ U).card : ℤ))
          (fun _ _ => Nat.cast_nonneg _) hxU
      omega
    have hloss := switchCut_cutSize_loss_boundary X c U
    have hle := hmax (switchCut c U)
    omega
  · intro hreach
    exact hreach.mono (crossingGraph_le X c)

lemma maxCut_connected_iff {V : Type*} [Fintype V] [DecidableEq V]
    {X : SimpleGraph V} [DecidableRel X.Adj] {c : V → Bool}
    (hmax : IsMaxCut X c) :
    X.Connected ↔ (crossingGraph X c).Connected := by
  constructor
  · intro h
    have : Nonempty V := h.nonempty
    exact ⟨fun u v => (maxCut_same_components hmax u v).mp (h.preconnected u v)⟩
  · intro h
    have : Nonempty V := h.nonempty
    exact ⟨fun u v => (maxCut_same_components hmax u v).mpr (h.preconnected u v)⟩

/-- Lemma 2.1(d): each color class of a total dominating set of `crossingGraph X c`
is a `K_{1,2}`-isolating set of `X`. -/
theorem maxCut_tds_colorClass_isolating {V : Type*} [Fintype V] [DecidableEq V]
    {X : SimpleGraph V} [DecidableRel X.Adj] {c : V → Bool}
    (hsub : ∀ x, X.degree x ≤ 3) (hmax : IsMaxCut X c)
    {D : Finset V} (hD : ∀ x : V, ∃ y ∈ D, (crossingGraph X c).Adj y x)
    (b : Bool) :
    IsK12IsolatingSet X (D.filter (fun y => c y = b)) := by
  set S := D.filter (fun y => c y = b)
  have hcol : ∀ z : V, (z ∉ S ∧ ∀ s ∈ S, ¬ X.Adj s z) → c z = b := by
    intro z ⟨_, hno⟩
    by_contra hne
    obtain ⟨d, hdD, hdz⟩ := hD z
    have hcd : c d = b := by
      have hdz2 : c d ≠ c z := hdz.2
      cases hcb : b <;> cases hcz : c z <;> cases hcd' : c d <;> simp_all
    exact hno d (Finset.mem_filter.mpr ⟨hdD, hcd⟩) hdz.1
  intro u hu x y hx hy hux huy
  have hcu : c u = b := hcol u hu
  have hcx : c x = b := hcol x hx
  have hcy : c y = b := hcol y hy
  exact maxCut_noncrossing_matching hsub hmax ⟨hux, hcu.trans hcx.symm⟩ ⟨huy, hcu.trans hcy.symm⟩

/-- Corollary of Lemma 2.1(d): `2 * ι₁(X) ≤ |D|` for any total dominating set `D` of the
crossing graph of a maximum cut. -/
theorem two_mul_k12IsolationNumber_le_of_tds {V : Type*} [Fintype V] [DecidableEq V]
    {X : SimpleGraph V} [DecidableRel X.Adj] {c : V → Bool}
    (hsub : ∀ x, X.degree x ≤ 3) (hmax : IsMaxCut X c)
    {D : Finset V} (hD : ∀ x : V, ∃ y ∈ D, (crossingGraph X c).Adj y x) :
    2 * k12IsolationNumber X ≤ D.card := by
  have h1 := k12IsolationNumber_le (maxCut_tds_colorClass_isolating hsub hmax hD true)
  have h2 := k12IsolationNumber_le (maxCut_tds_colorClass_isolating hsub hmax hD false)
  have hsum : (D.filter (fun y => c y = true)).card +
      (D.filter (fun y => c y = false)).card = D.card := by
    have hdisj : Disjoint (D.filter (fun y => c y = true)) (D.filter (fun y => c y = false)) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      have h1' := (Finset.mem_filter.mp hy1).2
      have h2' := (Finset.mem_filter.mp hy2).2
      simp [h1'] at h2'
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext y
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
    · intro hy
      cases hcy : c y
      · exact Or.inr ⟨hy, rfl⟩
      · exact Or.inl ⟨hy, rfl⟩
  omega

/-! ## 3. Lemma 2.2 (`lem:leaf-switch`): Crossing-Leaf Switching Lemma -/

/-- The set of crossing leaves (vertices of degree 1 in `crossingGraph X c`). -/
def crossingLeaves {V : Type*} [Fintype V] [DecidableEq V]
    (X : SimpleGraph V) [DecidableRel X.Adj] (c : V → Bool) : Finset V :=
  Finset.univ.filter (fun x => (crossingGraph X c).degree x = 1)

/-- The crossing graph after deleting all crossing leaves: `F' = F - L`. -/
def leafDeletedCrossingGraph {V : Type*} [Fintype V] [DecidableEq V]
    (X : SimpleGraph V) [DecidableRel X.Adj] (c : V → Bool) :
    SimpleGraph {x : V // x ∉ crossingLeaves X c} :=
  (crossingGraph X c).induce {x : V | x ∉ crossingLeaves X c}

instance instDecidableRelLeafDeletedCrossingGraph {V : Type*} [Fintype V] [DecidableEq V]
    (X : SimpleGraph V) [DecidableRel X.Adj] (c : V → Bool) :
    DecidableRel (leafDeletedCrossingGraph X c).Adj := fun u v => by
  dsimp [leafDeletedCrossingGraph]
  infer_instance

/-- Helper: triangle-freeness rules out a 3-cycle `u - v - w - u`. -/
lemma not_adj_of_cliqueFree_three {V : Type*} {X : SimpleGraph V}
    (htf : X.CliqueFree 3) {u v w : V} (huv : X.Adj u v) (hvw : X.Adj v w) :
    ¬ X.Adj u w := by
  intro huw
  classical
  have huv_ne : u ≠ v := X.ne_of_adj huv
  have hvw_ne : v ≠ w := X.ne_of_adj hvw
  have huw_ne : u ≠ w := X.ne_of_adj huw
  have hcl : X.IsNClique 3 ({u, v, w} : Finset V) := by
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact (hab rfl).elim
      · exact huv
      · exact huw
      · exact X.symm.symm _ _ huv
      · exact (hab rfl).elim
      · exact hvw
      · exact X.symm.symm _ _ huw
      · exact X.symm.symm _ _ hvw
      · exact (hab rfl).elim
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hvw_ne]
      · simp [huv_ne, huw_ne]
  exact htf {u, v, w} hcl

/-- Helper: every vertex of `X` with degree 2 or 3 has `X.degree x ≤ 3`. -/
private lemma subcubic_of_deg_two_or_three {V : Type*} [Fintype V] [DecidableEq V]
    {X : SimpleGraph V} [DecidableRel X.Adj]
    (hdeg : ∀ x, X.degree x = 2 ∨ X.degree x = 3) :
    ∀ x, X.degree x ≤ 3 := fun x => by rcases hdeg x with h | h <;> omega

/-- Lemma 2.2(a), part 1: every crossing leaf is a port (`X.degree = 2`) with `nc`-degree 1. -/
lemma leaf_is_port {V : Type*} [Fintype V] [DecidableEq V]
    {X : SimpleGraph V} [DecidableRel X.Adj] {c : V → Bool}
    (hdeg : ∀ x, X.degree x = 2 ∨ X.degree x = 3) (hmax : IsMaxCut X c)
    {l : V} (hl : l ∈ crossingLeaves X c) :
    X.degree l = 2 ∧ (crossingGraph X c).degree l = 1 ∧ (noncrossingGraph X c).degree l = 1 := by
  have hl1 : (crossingGraph X c).degree l = 1 := (Finset.mem_filter.mp hl).2
  have hsum := degree_crossing_add_noncrossing X c l
  have hle := maxCut_noncrossing_le_crossing hmax l
  rcases hdeg l with h2 | h3
  · exact ⟨h2, hl1, by omega⟩
  · omega

/-- Lemma 2.2(a), part 2: the unique crossing neighbor `a_ℓ` of a crossing leaf `ℓ` is cubic
with crossing degree 3 (and noncrossing degree 0). -/
lemma leaf_crossing_neighbor_deg {V : Type*} [Fintype V] [DecidableEq V]
    {X : SimpleGraph V} [DecidableRel X.Adj] {c : V → Bool}
    (hdeg : ∀ x, X.degree x = 2 ∨ X.degree x = 3)
    (hports : ∀ p q, X.degree p = 2 → X.degree q = 2 → ¬ X.Adj p q)
    (hmax : IsMaxCut X c)
    {l a : V} (hl : l ∈ crossingLeaves X c) (hla : (crossingGraph X c).Adj l a) :
    X.degree a = 3 ∧ (crossingGraph X c).degree a = 3 ∧ (noncrossingGraph X c).degree a = 0 := by
  obtain ⟨hlX, hlF, hlN⟩ := leaf_is_port hdeg hmax hl
  have haX : X.degree a = 3 := by
    rcases hdeg a with h2 | h3
    · exact (hports l a hlX h2 hla.1).elim
    · exact h3
  have haBasic := (maxCut_basic_degree hmax a).2.1 haX
  have haSum := degree_crossing_add_noncrossing X c a
  have haF3 : (crossingGraph X c).degree a = 3 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at haBasic
    rcases haBasic.1 with h2 | h3
    · exfalso
      have hne : l ≠ a := (crossingGraph X c).ne_of_adj hla
      have hloss := isMaxCut_switchLoss_nonneg hmax {l, a}
      rw [Finset.sum_pair hne, edgeCountIn_pair (crossingGraph X c) hne,
        edgeCountIn_pair (noncrossingGraph X c) hne, if_pos hla] at hloss
      have hnotnc : ¬ (noncrossingGraph X c).Adj l a := fun h => hla.2 h.2
      rw [if_neg hnotnc] at hloss
      have hsl_l : switchSlack X c l = 0 := by unfold switchSlack; omega
      have hsl_a : switchSlack X c a = 1 := by unfold switchSlack; omega
      omega
    · exact h3
  exact ⟨haX, haF3, by omega⟩

/-- Lemma 2.2(a), part 3: the unique noncrossing neighbor `b_ℓ` of a crossing leaf `ℓ` is cubic
with crossing degree 2 and noncrossing degree 1. -/
lemma leaf_noncrossing_neighbor_deg {V : Type*} [Fintype V] [DecidableEq V]
    {X : SimpleGraph V} [DecidableRel X.Adj] {c : V → Bool}
    (hdeg : ∀ x, X.degree x = 2 ∨ X.degree x = 3)
    (hports : ∀ p q, X.degree p = 2 → X.degree q = 2 → ¬ X.Adj p q)
    (hmax : IsMaxCut X c)
    {l b : V} (hl : l ∈ crossingLeaves X c) (hlb : (noncrossingGraph X c).Adj l b) :
    X.degree b = 3 ∧ (crossingGraph X c).degree b = 2 ∧ (noncrossingGraph X c).degree b = 1 := by
  obtain ⟨hlX, _, _⟩ := leaf_is_port hdeg hmax hl
  have hbX : X.degree b = 3 := by
    rcases hdeg b with h2 | h3
    · exact (hports l b hlX h2 hlb.1).elim
    · exact h3
  have hbNle : (noncrossingGraph X c).degree b ≤ 1 :=
    maxCut_noncrossing_deg_le_one (subcubic_of_deg_two_or_three hdeg) hmax b
  have hbNge : 1 ≤ (noncrossingGraph X c).degree b := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr
      ⟨l, (SimpleGraph.mem_neighborFinset _ _ _).mpr ((noncrossingGraph X c).symm.symm _ _ hlb)⟩
  have hbSum := degree_crossing_add_noncrossing X c b
  exact ⟨hbX, by omega, by omega⟩

/-- Lemma 2.2(a), part 4: two distinct crossing leaves cannot share a crossing neighbor. -/
lemma leaf_crossing_neighbor_unique {V : Type*} [Fintype V] [DecidableEq V]
    {X : SimpleGraph V} [DecidableRel X.Adj] {c : V → Bool}
    (hdeg : ∀ x, X.degree x = 2 ∨ X.degree x = 3)
    (hports : ∀ p q, X.degree p = 2 → X.degree q = 2 → ¬ X.Adj p q)
    (hmax : IsMaxCut X c)
    {l₁ l₂ a : V} (hl₁ : l₁ ∈ crossingLeaves X c) (hl₂ : l₂ ∈ crossingLeaves X c)
    (h1 : (crossingGraph X c).Adj l₁ a) (h2 : (crossingGraph X c).Adj l₂ a) :
    l₁ = l₂ := by
  by_contra hne
  obtain ⟨hl₁X, hl₁F, hl₁N⟩ := leaf_is_port hdeg hmax hl₁
  obtain ⟨hl₂X, hl₂F, hl₂N⟩ := leaf_is_port hdeg hmax hl₂
  obtain ⟨haX, haF, haN⟩ := leaf_crossing_neighbor_deg hdeg hports hmax hl₁ h1
  have h1a : l₁ ≠ a := (crossingGraph X c).ne_of_adj h1
  have h2a : l₂ ≠ a := (crossingGraph X c).ne_of_adj h2
  have hnot12 : ¬ X.Adj l₁ l₂ := hports l₁ l₂ hl₁X hl₂X
  let U : Finset V := {l₁, l₂, a}
  have hsum_sl : ∑ x ∈ U, switchSlack X c x = 3 := by
    have hmem1 : l₁ ∉ ({l₂, a} : Finset V) := by simp [hne, h1a]
    rw [Finset.sum_insert hmem1, Finset.sum_pair h2a]
    unfold switchSlack
    omega
  have hF_edges : edgeCountIn (crossingGraph X c) U = 2 := by
    have h2e := two_mul_edgeCountIn (crossingGraph X c) U
    have hmem1 : l₁ ∉ ({l₂, a} : Finset V) := by simp [hne, h1a]
    rw [Finset.sum_insert hmem1, Finset.sum_pair h2a] at h2e
    have hc1 : (((crossingGraph X c).neighborFinset l₁) ∩ U).card = 1 := by
      have heq : (crossingGraph X c).neighborFinset l₁ ∩ U = {a} := by
        ext z
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, U, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hz, rfl | rfl | rfl⟩
          · exact ((crossingGraph X c).loopless.irrefl _ hz).elim
          · exact (hnot12 hz.1).elim
          · rfl
        · rintro rfl
          exact ⟨h1, Or.inr (Or.inr rfl)⟩
      rw [heq, Finset.card_singleton]
    have hc2 : (((crossingGraph X c).neighborFinset l₂) ∩ U).card = 1 := by
      have heq : (crossingGraph X c).neighborFinset l₂ ∩ U = {a} := by
        ext z
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, U, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hz, rfl | rfl | rfl⟩
          · exact (hnot12 (X.symm.symm _ _ hz.1)).elim
          · exact ((crossingGraph X c).loopless.irrefl _ hz).elim
          · rfl
        · rintro rfl
          exact ⟨h2, Or.inr (Or.inr rfl)⟩
      rw [heq, Finset.card_singleton]
    have hca : (((crossingGraph X c).neighborFinset a) ∩ U).card = 2 := by
      have heq : (crossingGraph X c).neighborFinset a ∩ U = {l₁, l₂} := by
        ext z
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, U, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hz, rfl | rfl | rfl⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact ((crossingGraph X c).loopless.irrefl _ hz).elim
        · rintro (rfl | rfl)
          · exact ⟨(crossingGraph X c).symm.symm _ _ h1, Or.inl rfl⟩
          · exact ⟨(crossingGraph X c).symm.symm _ _ h2, Or.inr (Or.inl rfl)⟩
      rw [heq, Finset.card_pair hne]
    omega
  have hN_edges : edgeCountIn (noncrossingGraph X c) U = 0 := by
    apply edgeCountIn_eq_zero_of_indep
    have hno_a : ∀ z, ¬ (noncrossingGraph X c).Adj a z := by
      intro z hz
      have hpos : 0 < (noncrossingGraph X c).degree a := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨z, (SimpleGraph.mem_neighborFinset _ _ _).mpr hz⟩
      omega
    intro u hu v hv hadj
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact (noncrossingGraph X c).loopless.irrefl _ hadj
    · exact hnot12 hadj.1
    · exact hno_a _ ((noncrossingGraph X c).symm.symm _ _ hadj)
    · exact hnot12 (X.symm.symm _ _ hadj.1)
    · exact (noncrossingGraph X c).loopless.irrefl _ hadj
    · exact hno_a _ ((noncrossingGraph X c).symm.symm _ _ hadj)
    · exact hno_a _ hadj
    · exact hno_a _ hadj
    · exact hno_a _ hadj
  have hloss := isMaxCut_switchLoss_nonneg hmax U
  rw [hsum_sl, hF_edges, hN_edges] at hloss
  omega

/-- Lemma 2.2(a), part 5: leaf-neighbor pairs `{a_ℓ, b_ℓ}` are pairwise disjoint across leaves,
and `a_ℓ ≠ b_{ℓ'}` for all leaves `ℓ, ℓ'`. -/
lemma leaf_neighbor_pairs_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    {X : SimpleGraph V} [DecidableRel X.Adj] {c : V → Bool}
    (hdeg : ∀ x, X.degree x = 2 ∨ X.degree x = 3)
    (hports : ∀ p q, X.degree p = 2 → X.degree q = 2 → ¬ X.Adj p q)
    (hmax : IsMaxCut X c)
    {l₁ l₂ a₁ b₁ a₂ b₂ : V}
    (hl₁ : l₁ ∈ crossingLeaves X c) (hl₂ : l₂ ∈ crossingLeaves X c)
    (ha₁ : (crossingGraph X c).Adj l₁ a₁) (hb₁ : (noncrossingGraph X c).Adj l₁ b₁)
    (ha₂ : (crossingGraph X c).Adj l₂ a₂) (hb₂ : (noncrossingGraph X c).Adj l₂ b₂) :
    a₁ ≠ b₂ ∧ (l₁ ≠ l₂ → a₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧ a₁ ≠ b₂ ∧ b₁ ≠ a₂) := by
  have ha₁_deg := leaf_crossing_neighbor_deg hdeg hports hmax hl₁ ha₁
  have ha₂_deg := leaf_crossing_neighbor_deg hdeg hports hmax hl₂ ha₂
  have hb₁_deg := leaf_noncrossing_neighbor_deg hdeg hports hmax hl₁ hb₁
  have hb₂_deg := leaf_noncrossing_neighbor_deg hdeg hports hmax hl₂ hb₂
  have hab12 : a₁ ≠ b₂ := by
    intro heq
    subst heq
    omega
  refine ⟨hab12, fun hne => ⟨?_, ?_, hab12, ?_⟩⟩
  · intro heq
    subst heq
    exact hne (leaf_crossing_neighbor_unique hdeg hports hmax hl₁ hl₂ ha₁ ha₂)
  · intro heq
    subst heq
    exact hne (maxCut_noncrossing_matching (subcubic_of_deg_two_or_three hdeg) hmax
      ((noncrossingGraph X c).symm.symm _ _ hb₁) ((noncrossingGraph X c).symm.symm _ _ hb₂))
  · intro heq
    subst heq
    omega

/-- Helper: expressing the degree of `x` in `leafDeletedCrossingGraph X c` as its crossing degree
minus the number of crossing-leaf neighbors. -/
lemma leafDeleted_degree_eq {V : Type*} [Fintype V] [DecidableEq V]
    (X : SimpleGraph V) [DecidableRel X.Adj] (c : V → Bool)
    (x : {v : V // v ∉ crossingLeaves X c}) :
    (leafDeletedCrossingGraph X c).degree x =
      ((crossingGraph X c).neighborFinset x.1 \ crossingLeaves X c).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
  · intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset]
    exact ⟨hy, y.2⟩
  · intro y₁ _ y₂ _ heq
    exact Subtype.ext heq
  · intro y hy
    rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hy
    refine ⟨⟨y, hy.2⟩, ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset]
    exact hy.1

/-- Lemma 2.2(a), part 6: every vertex in `F' = F - L` has degree at least 2, and every `a_ℓ`
and `b_ℓ` lies in `F'` with degree exactly 2. -/
lemma leafDeleted_min_degree_two {V : Type*} [Fintype V] [DecidableEq V]
    {X : SimpleGraph V} [DecidableRel X.Adj] {c : V → Bool}
    (hdeg : ∀ x, X.degree x = 2 ∨ X.degree x = 3)
    (hports : ∀ p q, X.degree p = 2 → X.degree q = 2 → ¬ X.Adj p q)
    (hmax : IsMaxCut X c)
    (x : {v : V // v ∉ crossingLeaves X c}) :
    2 ≤ (leafDeletedCrossingGraph X c).degree x := by
  rw [leafDeleted_degree_eq]
  have hsplit := Finset.card_inter_add_card_sdiff
    ((crossingGraph X c).neighborFinset x.1) (crossingLeaves X c)
  rw [SimpleGraph.card_neighborFinset_eq_degree] at hsplit
  by_cases hex : ∃ l ∈ crossingLeaves X c, (crossingGraph X c).Adj l x.1
  · obtain ⟨l, hl, hlx⟩ := hex
    have hx_deg := leaf_crossing_neighbor_deg hdeg hports hmax hl hlx
    have hinter : ((crossingGraph X c).neighborFinset x.1 ∩ crossingLeaves X c) = {l} := by
      ext y
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      constructor
      · rintro ⟨hxy, hyL⟩
        exact leaf_crossing_neighbor_unique hdeg hports hmax hyL hl
          ((crossingGraph X c).symm.symm _ _ hxy) hlx
      · rintro rfl
        exact ⟨(crossingGraph X c).symm.symm _ _ hlx, hl⟩
    rw [hinter, Finset.card_singleton] at hsplit
    omega
  · push Not at hex
    have hemp : (crossingGraph X c).neighborFinset x.1 ∩ crossingLeaves X c = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro y hy
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hy
      exact hex y hy.2 ((crossingGraph X c).symm.symm _ _ hy.1)
    rw [hemp, Finset.card_empty] at hsplit
    have hnot1 : (crossingGraph X c).degree x.1 ≠ 1 := by
      intro h1
      exact x.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ x.1, h1⟩)
    have hge1 : 1 ≤ (crossingGraph X c).degree x.1 := by
      have hbasic := maxCut_basic_degree hmax x.1
      rcases hdeg x.1 with h2 | h3
      · have := (hbasic.2.2 h2).1
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        omega
      · have := (hbasic.2.1 h3).1
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        omega
    omega

lemma leaf_neighbors_not_leaf_and_deg_two {V : Type*} [Fintype V] [DecidableEq V]
    {X : SimpleGraph V} [DecidableRel X.Adj] {c : V → Bool}
    (hdeg : ∀ x, X.degree x = 2 ∨ X.degree x = 3)
    (hports : ∀ p q, X.degree p = 2 → X.degree q = 2 → ¬ X.Adj p q)
    (hmax : IsMaxCut X c)
    {l a b : V} (hl : l ∈ crossingLeaves X c)
    (hla : (crossingGraph X c).Adj l a) (hlb : (noncrossingGraph X c).Adj l b) :
    ∃ (ha : a ∉ crossingLeaves X c) (hb : b ∉ crossingLeaves X c),
      (leafDeletedCrossingGraph X c).degree ⟨a, ha⟩ = 2 ∧
      (leafDeletedCrossingGraph X c).degree ⟨b, hb⟩ = 2 := by
  have ha_deg := leaf_crossing_neighbor_deg hdeg hports hmax hl hla
  have hb_deg := leaf_noncrossing_neighbor_deg hdeg hports hmax hl hlb
  have ha : a ∉ crossingLeaves X c := by
    intro hmem
    have := (Finset.mem_filter.mp hmem).2
    omega
  have hb : b ∉ crossingLeaves X c := by
    intro hmem
    have := (Finset.mem_filter.mp hmem).2
    omega
  refine ⟨ha, hb, ?_, ?_⟩
  · rw [leafDeleted_degree_eq]
    dsimp only
    have hsplit := Finset.card_inter_add_card_sdiff
      ((crossingGraph X c).neighborFinset a) (crossingLeaves X c)
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hsplit
    have hinter : (crossingGraph X c).neighborFinset a ∩ crossingLeaves X c = {l} := by
      ext y
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      constructor
      · rintro ⟨hay, hyL⟩
        exact leaf_crossing_neighbor_unique hdeg hports hmax hyL hl
          ((crossingGraph X c).symm.symm _ _ hay) hla
      · rintro rfl
        exact ⟨(crossingGraph X c).symm.symm _ _ hla, hl⟩
    rw [hinter, Finset.card_singleton] at hsplit
    omega
  · rw [leafDeleted_degree_eq]
    dsimp only
    have hsplit := Finset.card_inter_add_card_sdiff
      ((crossingGraph X c).neighborFinset b) (crossingLeaves X c)
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hsplit
    have hemp : (crossingGraph X c).neighborFinset b ∩ crossingLeaves X c = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro y hy
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hy
      have hy_deg := leaf_crossing_neighbor_deg hdeg hports hmax hy.2
        ((crossingGraph X c).symm.symm _ _ hy.1)
      omega
    rw [hemp, Finset.card_empty] at hsplit
    omega

/-- Helper: every interior vertex of a simple path has degree at least 2. -/
private lemma two_le_degree_of_mem_path_interior {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b z : V} {p : G.Walk a b} (hp : p.IsPath)
    (hz : z ∈ p.support) (hza : z ≠ a) (hzb : z ≠ b) :
    2 ≤ G.degree z := by
  induction p with
  | nil =>
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    exact (hza hz).elim
  | @cons u v w huv q ih =>
    have hq : q.IsPath := hp.of_cons
    have hu_not : u ∉ q.support := by
      have hnd : (u :: q.support).Nodup := hp.support_nodup
      exact (List.nodup_cons.mp hnd).1
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hzq
    · exact (hza rfl).elim
    · by_cases hzv : z = v
      · subst hzv
        cases q with
        | nil => exact (hzb rfl).elim
        | @cons _ w' _ hvw' q' =>
          have huw' : u ≠ w' := by
            intro heq
            subst heq
            apply hu_not
            simp [SimpleGraph.Walk.support_cons]
          have hsub : ({u, w'} : Finset V) ⊆ G.neighborFinset z := by
            intro t ht
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rw [SimpleGraph.mem_neighborFinset]
            rcases ht with rfl | rfl
            · exact G.symm.symm _ _ huv
            · exact hvw'
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          calc 2 = ({u, w'} : Finset V).card := (Finset.card_pair huw').symm
            _ ≤ (G.neighborFinset z).card := Finset.card_le_card hsub
      · exact ih hq hzq hzv hzb

/-- Helper: lift a walk whose support stays in a predicate `P` to reachability in the
induced subgraph. -/
private lemma liftReachableToInduce {V : Type*} {G : SimpleGraph V} {P : V → Prop}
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
    exact hstep.reachable.trans (ih hq)

/-- Lemma 2.2(a), part 7: `F' = F - L` has the exact same connected components as `X`
restricted to `V(F')`. -/
theorem leafDeleted_reachable_iff {V : Type*} [Fintype V] [DecidableEq V]
    {X : SimpleGraph V} [DecidableRel X.Adj] {c : V → Bool}
    (hmax : IsMaxCut X c)
    (u v : {x : V // x ∉ crossingLeaves X c}) :
    (leafDeletedCrossingGraph X c).Reachable u v ↔ X.Reachable u.1 v.1 := by
  constructor
  · intro h
    obtain ⟨p⟩ := h
    have hF : (crossingGraph X c).Reachable u.1 v.1 :=
      ⟨p.map (SimpleGraph.Embedding.induce {x : V | x ∉ crossingLeaves X c}).toHom⟩
    exact hF.mono (crossingGraph_le X c)
  · intro hX
    have hF : (crossingGraph X c).Reachable u.1 v.1 := (maxCut_same_components hmax u.1 v.1).mp hX
    obtain ⟨p0⟩ := hF
    let q := p0.toPath
    have hsup : ∀ z ∈ q.1.support, z ∉ crossingLeaves X c := by
      intro z hz hleaf
      by_cases hzu : z = u.1
      · exact u.2 (hzu ▸ hleaf)
      · by_cases hzv : z = v.1
        · exact v.2 (hzv ▸ hleaf)
        · have h2 := two_le_degree_of_mem_path_interior q.2 hz hzu hzv
          have h1 := (Finset.mem_filter.mp hleaf).2
          omega
    exact liftReachableToInduce q.1 hsup

/-- Lemma 2.2(a), part 8: if `X` is connected, then `F' = F - L` is connected. -/
theorem leafDeleted_connected {V : Type*} [Fintype V] [DecidableEq V]
    {X : SimpleGraph V} [DecidableRel X.Adj] {c : V → Bool}
    (hdeg : ∀ x, X.degree x = 2 ∨ X.degree x = 3)
    (hports : ∀ p q, X.degree p = 2 → X.degree q = 2 → ¬ X.Adj p q)
    (hmax : IsMaxCut X c) (hconn : X.Connected) :
    (leafDeletedCrossingGraph X c).Connected := by
  have : Nonempty {x : V // x ∉ crossingLeaves X c} := by
    obtain ⟨x⟩ := hconn.nonempty
    by_cases hx : x ∈ crossingLeaves X c
    · have h1 := (Finset.mem_filter.mp hx).2
      rw [← SimpleGraph.card_neighborFinset_eq_degree] at h1
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < ((crossingGraph X c).neighborFinset x).card)
      rw [SimpleGraph.mem_neighborFinset] at ha
      have ha_deg := leaf_crossing_neighbor_deg hdeg hports hmax hx ha
      refine ⟨⟨a, fun haL => ?_⟩⟩
      have := (Finset.mem_filter.mp haL).2
      omega
    · exact ⟨⟨x, hx⟩⟩
  exact ⟨fun u v => (leafDeleted_reachable_iff hmax u v).mpr (hconn.preconnected u.1 v.1)⟩

/-- Lemma 2.2(b): every 3-vertex path of degree-2 vertices in `F' = F - L` contains a port
outside `L` (i.e., a vertex of `X`-degree 2 outside `L`). -/
theorem leafDeleted_three_path_has_port {V : Type*} [Fintype V] [DecidableEq V]
    {X : SimpleGraph V} [DecidableRel X.Adj] {c : V → Bool}
    (htf : X.CliqueFree 3)
    (hdeg : ∀ x, X.degree x = 2 ∨ X.degree x = 3)
    (hports : ∀ p q, X.degree p = 2 → X.degree q = 2 → ¬ X.Adj p q)
    (hmax : IsMaxCut X c)
    {x y z : {v : V // v ∉ crossingLeaves X c}}
    (hxz : x ≠ z)
    (hxy : (leafDeletedCrossingGraph X c).Adj x y)
    (hyz : (leafDeletedCrossingGraph X c).Adj y z)
    (hdx : (leafDeletedCrossingGraph X c).degree x = 2)
    (hdy : (leafDeletedCrossingGraph X c).degree y = 2)
    (hdz : (leafDeletedCrossingGraph X c).degree z = 2) :
    X.degree x.1 = 2 ∨ X.degree y.1 = 2 ∨ X.degree z.1 = 2 := by
  by_contra hno
  push Not at hno
  have hx3 : X.degree x.1 = 3 := by rcases hdeg x.1 with h | h; exact (hno.1 h).elim; exact h
  have hy3 : X.degree y.1 = 3 := by rcases hdeg y.1 with h | h; exact (hno.2.1 h).elim; exact h
  have hz3 : X.degree z.1 = 3 := by rcases hdeg z.1 with h | h; exact (hno.2.2 h).elim; exact h
  let F := crossingGraph X c
  let N := noncrossingGraph X c
  let L := crossingLeaves X c
  have hxyF : F.Adj x.1 y.1 := hxy
  have hyzF : F.Adj y.1 z.1 := hyz
  have hxy_ne : x.1 ≠ y.1 := F.ne_of_adj hxyF
  have hyz_ne : y.1 ≠ z.1 := F.ne_of_adj hyzF
  have hxz_ne : x.1 ≠ z.1 := fun h => hxz (Subtype.ext h)
  have hnotxz : ¬ X.Adj x.1 z.1 := not_adj_of_cliqueFree_three htf hxyF.1 hyzF.1
  let Y : Finset V := {x.1, y.1, z.1}
  let La : Finset V := L.filter (fun l => ∃ u ∈ Y, F.Adj l u)
  let U : Finset V := Y ∪ La
  have hdisj : Disjoint Y La := by
    rw [Finset.disjoint_left]
    intro u hu huL
    have huLeaf : u ∈ L := (Finset.mem_filter.mp huL).1
    simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact x.2 huLeaf
    · exact y.2 huLeaf
    · exact z.2 huLeaf
  let Ya : Finset V := Y.filter (fun u => ∃ l ∈ L, F.Adj l u)
  have hcard_eq : La.card = Ya.card := by
    have hex_uniq : ∀ l ∈ La, ∃! u, u ∈ Ya ∧ F.Adj l u := by
      intro l hl
      obtain ⟨hlL, u, huY, hlu⟩ := Finset.mem_filter.mp hl
      refine ⟨u, ⟨Finset.mem_filter.mpr ⟨huY, l, hlL, hlu⟩, hlu⟩, ?_⟩
      intro v ⟨_, hlv⟩
      have h1 : (F.neighborFinset l).card = 1 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]
        exact (Finset.mem_filter.mp hlL).2
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
      have huw : u = w := Finset.mem_singleton.mp (hw ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr hlu)
      have hvw : v = w := Finset.mem_singleton.mp (hw ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr hlv)
      exact hvw.trans huw.symm
    have hsurj : ∀ u ∈ Ya, ∃! l, l ∈ La ∧ F.Adj l u := by
      intro u hu
      obtain ⟨huY, l, hlL, hlu⟩ := Finset.mem_filter.mp hu
      refine ⟨l, ⟨Finset.mem_filter.mpr ⟨hlL, u, huY, hlu⟩, hlu⟩, ?_⟩
      intro l' ⟨hl'La, hl'u⟩
      exact leaf_crossing_neighbor_unique hdeg hports hmax (Finset.mem_filter.mp hl'La).1 hlL hl'u hlu
    classical
    refine Finset.card_bij (fun l hl => (hex_uniq l hl).choose) ?_ ?_ ?_
    · intro l hl
      exact (hex_uniq l hl).choose_spec.1.1
    · intro l₁ hl₁ l₂ hl₂ heq
      have h1 := (hex_uniq l₁ hl₁).choose_spec.1.2
      have h2 := (hex_uniq l₂ hl₂).choose_spec.1.2
      rw [← heq] at h2
      exact leaf_crossing_neighbor_unique hdeg hports hmax
        (Finset.mem_filter.mp hl₁).1 (Finset.mem_filter.mp hl₂).1 h1 h2
    · intro u hu
      obtain ⟨l, ⟨hlLa, hlu⟩, _⟩ := hsurj u hu
      refine ⟨l, hlLa, ?_⟩
      exact ((hex_uniq l hlLa).choose_spec.2 u ⟨hu, hlu⟩).symm
  have hsl_La : ∑ l ∈ La, switchSlack X c l = 0 := by
    refine Finset.sum_eq_zero fun l hl => ?_
    obtain ⟨_, hlF, hlN⟩ := leaf_is_port hdeg hmax (Finset.mem_filter.mp hl).1
    unfold switchSlack
    omega
  have hsl_Y_mem : ∀ u ∈ Y, switchSlack X c u = if u ∈ Ya then 3 else 1 := by
    intro u hu
    have huX : X.degree u = 3 := by
      simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> assumption
    have huF' : (F.neighborFinset u \ L).card = 2 := by
      simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hu
      dsimp only [F, L]
      rcases hu with rfl | rfl | rfl
      · rw [← leafDeleted_degree_eq X c x]; exact hdx
      · rw [← leafDeleted_degree_eq X c y]; exact hdy
      · rw [← leafDeleted_degree_eq X c z]; exact hdz
    by_cases huYa : u ∈ Ya
    · rw [if_pos huYa]
      obtain ⟨_, l, hlL, hlu⟩ := Finset.mem_filter.mp huYa
      obtain ⟨_, huF, huN⟩ := leaf_crossing_neighbor_deg hdeg hports hmax hlL hlu
      unfold switchSlack
      omega
    · rw [if_neg huYa]
      have hnoL : ∀ l ∈ L, ¬ F.Adj l u := by
        intro l hlL hlu
        exact huYa (Finset.mem_filter.mpr ⟨hu, l, hlL, hlu⟩)
      have hemp : F.neighborFinset u ∩ L = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro l hl
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hl
        exact hnoL l hl.2 (F.symm.symm _ _ hl.1)
      have hsplit := Finset.card_inter_add_card_sdiff (F.neighborFinset u) L
      rw [SimpleGraph.card_neighborFinset_eq_degree, hemp, Finset.card_empty, huF'] at hsplit
      dsimp only [F] at hsplit
      have hsum := degree_crossing_add_noncrossing X c u
      unfold switchSlack
      omega
  have hYcard : Y.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hyz_ne]
    · simp [hxy_ne, hxz_ne]
  have hsl_U : ∑ v ∈ U, switchSlack X c v = 3 + 2 * (La.card : ℤ) := by
    rw [Finset.sum_union hdisj, hsl_La, add_zero]
    have h1 : ∑ u ∈ Y, switchSlack X c u = ∑ u ∈ Y, ((1 : ℤ) + if u ∈ Ya then 2 else 0) := by
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [hsl_Y_mem u hu]
      split_ifs <;> norm_num
    rw [h1, Finset.sum_add_distrib, Finset.sum_const, hYcard, Finset.sum_ite_mem]
    have hinter : Y ∩ Ya = Ya := Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
    rw [hinter, Finset.sum_const, hcard_eq]
    simp
    ring
  have hF_edges : edgeCountIn F U = 2 + La.card := by
    have h2e := two_mul_edgeCountIn F U
    rw [Finset.sum_union hdisj] at h2e
    have hsum_La : ∑ l ∈ La, ((F.neighborFinset l) ∩ U).card = La.card := by
      have h1 : ∀ l ∈ La, ((F.neighborFinset l) ∩ U).card = 1 := by
        intro l hl
        obtain ⟨hlL, u, huY, hlu⟩ := Finset.mem_filter.mp hl
        have hdeg1 : (F.neighborFinset l).card = 1 := by
          rw [SimpleGraph.card_neighborFinset_eq_degree]
          exact (Finset.mem_filter.mp hlL).2
        have hle : ((F.neighborFinset l) ∩ U).card ≤ 1 := by
          calc ((F.neighborFinset l) ∩ U).card ≤ (F.neighborFinset l).card :=
                Finset.card_le_card Finset.inter_subset_left
            _ = 1 := hdeg1
        have hge : 1 ≤ ((F.neighborFinset l) ∩ U).card :=
          Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr
            ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hlu, Finset.mem_union_left _ huY⟩⟩
        omega
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
    have hsum_Y : ∑ u ∈ Y, ((F.neighborFinset u) ∩ U).card = 4 + La.card := by
      have hsplit_u : ∀ u ∈ Y, ((F.neighborFinset u) ∩ U).card =
          ((F.neighborFinset u) ∩ Y).card + ((F.neighborFinset u) ∩ La).card := by
        intro u _
        rw [Finset.inter_union_distrib_left]
        refine Finset.card_union_of_disjoint ?_
        exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj
      rw [Finset.sum_congr rfl hsplit_u, Finset.sum_add_distrib]
      have hYY : ∑ u ∈ Y, ((F.neighborFinset u) ∩ Y).card = 4 := by
        have hmem_x : x.1 ∉ ({y.1, z.1} : Finset V) := by simp [hxy_ne, hxz_ne]
        rw [Finset.sum_insert hmem_x, Finset.sum_pair hyz_ne]
        have hxY : F.neighborFinset x.1 ∩ Y = {y.1} := by
          ext w
          simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Y, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨hw, rfl | rfl | rfl⟩
            · exact (F.loopless.irrefl _ hw).elim
            · rfl
            · exact (hnotxz hw.1).elim
          · rintro rfl
            exact ⟨hxyF, Or.inr (Or.inl rfl)⟩
        have hyY : F.neighborFinset y.1 ∩ Y = {x.1, z.1} := by
          ext w
          simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Y, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨hw, rfl | rfl | rfl⟩
            · exact Or.inl rfl
            · exact (F.loopless.irrefl _ hw).elim
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨F.symm.symm _ _ hxyF, Or.inl rfl⟩
            · exact ⟨hyzF, Or.inr (Or.inr rfl)⟩
        have hzY : F.neighborFinset z.1 ∩ Y = {y.1} := by
          ext w
          simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Y, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨hw, rfl | rfl | rfl⟩
            · exact (hnotxz (X.symm.symm _ _ hw.1)).elim
            · rfl
            · exact (F.loopless.irrefl _ hw).elim
          · rintro rfl
            exact ⟨F.symm.symm _ _ hyzF, Or.inr (Or.inl rfl)⟩
        rw [hxY, hyY, hzY, Finset.card_singleton, Finset.card_pair hxz_ne]
        norm_num
      have hYLa : ∑ u ∈ Y, ((F.neighborFinset u) ∩ La).card = La.card := by
        have h1 : ∀ u ∈ Y, ((F.neighborFinset u) ∩ La).card = if u ∈ Ya then 1 else 0 := by
          intro u hu
          by_cases huYa : u ∈ Ya
          · rw [if_pos huYa]
            obtain ⟨_, l, hlL, hlu⟩ := Finset.mem_filter.mp huYa
            have heq : F.neighborFinset u ∩ La = {l} := by
              ext w
              simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
              constructor
              · rintro ⟨huw, hwLa⟩
                exact leaf_crossing_neighbor_unique hdeg hports hmax
                  (Finset.mem_filter.mp hwLa).1 hlL (F.symm.symm _ _ huw) hlu
              · rintro rfl
                exact ⟨F.symm.symm _ _ hlu, Finset.mem_filter.mpr ⟨hlL, u, hu, hlu⟩⟩
            rw [heq, Finset.card_singleton]
          · rw [if_neg huYa]
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro w hw
            rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
            exact huYa (Finset.mem_filter.mpr
              ⟨hu, w, (Finset.mem_filter.mp hw.2).1, F.symm.symm _ _ hw.1⟩)
        rw [Finset.sum_congr rfl h1, Finset.sum_ite_mem]
        have hinter : Y ∩ Ya = Ya := Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
        rw [hinter, Finset.sum_const, smul_eq_mul, mul_one, hcard_eq]
      rw [hYY, hYLa]
    omega
  have hN_edges : edgeCountIn N U = 0 := by
    apply edgeCountIn_eq_zero_of_indep
    have hno_La_Y : ∀ l ∈ La, ∀ v ∈ Y, ¬ N.Adj l v := by
      intro l hl v hv hlv
      obtain ⟨_, w, hwY, hlw⟩ := Finset.mem_filter.mp hl
      have hcwv : c w ≠ c v := by
        intro heq
        exact hlw.2 (hlv.2.trans heq.symm)
      have hcxz : c x.1 = c z.1 := by
        have h1 : c x.1 ≠ c y.1 := hxyF.2
        have h2 : c y.1 ≠ c z.1 := hyzF.2
        cases hx' : c x.1 <;> cases hy' : c y.1 <;> cases hz' : c z.1 <;> simp_all
      have hwv_adj : X.Adj w v := by
        simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hwY hv
        rcases hwY with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
        · exact (hcwv rfl).elim
        · exact hxyF.1
        · exact (hcwv hcxz).elim
        · exact X.symm.symm _ _ hxyF.1
        · exact (hcwv rfl).elim
        · exact hyzF.1
        · exact (hcwv hcxz.symm).elim
        · exact X.symm.symm _ _ hyzF.1
        · exact (hcwv rfl).elim
      exact not_adj_of_cliqueFree_three htf hlw.1 hwv_adj hlv.1
    intro u hu v hv hadj
    rcases Finset.mem_union.mp hu with huY | huLa <;>
      rcases Finset.mem_union.mp hv with hvY | hvLa
    · simp only [Y, Finset.mem_insert, Finset.mem_singleton] at huY hvY
      rcases huY with rfl | rfl | rfl <;> rcases hvY with rfl | rfl | rfl
      · exact N.loopless.irrefl _ hadj
      · exact hxyF.2 hadj.2
      · exact hnotxz hadj.1
      · exact hxyF.2 hadj.2.symm
      · exact N.loopless.irrefl _ hadj
      · exact hyzF.2 hadj.2
      · exact hnotxz (X.symm.symm _ _ hadj.1)
      · exact hyzF.2 hadj.2.symm
      · exact N.loopless.irrefl _ hadj
    · exact hno_La_Y v hvLa u huY (N.symm.symm _ _ hadj)
    · exact hno_La_Y u huLa v hvY hadj
    · have huP := (leaf_is_port hdeg hmax (Finset.mem_filter.mp huLa).1).1
      have hvP := (leaf_is_port hdeg hmax (Finset.mem_filter.mp hvLa).1).1
      exact hports u v huP hvP hadj.1
  have hloss := isMaxCut_switchLoss_nonneg hmax U
  rw [hsl_U, hF_edges, hN_edges] at hloss
  omega

/-- Lemma 2.2(c): each color class of a total dominating set of `F' = F - L` isolates `X`. -/
theorem leafDeleted_tds_colorClass_isolating {V : Type*} [Fintype V] [DecidableEq V]
    {X : SimpleGraph V} [DecidableRel X.Adj] {c : V → Bool}
    (hdeg : ∀ x, X.degree x = 2 ∨ X.degree x = 3)
    (hports : ∀ p q, X.degree p = 2 → X.degree q = 2 → ¬ X.Adj p q)
    (hmax : IsMaxCut X c)
    {D' : Finset {x : V // x ∉ crossingLeaves X c}}
    (hD' : ∀ x : {v : V // v ∉ crossingLeaves X c},
      ∃ y ∈ D', (leafDeletedCrossingGraph X c).Adj y x)
    (b : Bool) :
    IsK12IsolatingSet X ((D'.filter (fun x => c x.1 = b)).image Subtype.val) := by
  set S : Finset V := (D'.filter (fun x => c x.1 = b)).image Subtype.val
  have hcol_nonleaf : ∀ z : V, z ∉ crossingLeaves X c →
      (z ∉ S ∧ ∀ s ∈ S, ¬ X.Adj s z) → c z = b := by
    intro z hzL ⟨_, hno⟩
    by_contra hne
    obtain ⟨d, hdD', hdz⟩ := hD' ⟨z, hzL⟩
    have hcd : c d.1 = b := by
      have hdz2 : c d.1 ≠ c z := hdz.2
      cases hcb : b <;> cases hcz : c z <;> cases hcd' : c d.1 <;> simp_all
    have hdS : d.1 ∈ S := Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨hdD', hcd⟩, rfl⟩
    exact hno d.1 hdS hdz.1
  intro u hu x y hx hy hux huy
  by_cases huL : u ∈ crossingLeaves X c
  · by_contra hxy
    obtain ⟨huX, huF, huN⟩ := leaf_is_port hdeg hmax huL
    have hxX : X.degree x = 3 := by
      rcases hdeg x with h2 | h3
      · exact (hports u x huX h2 hux).elim
      · exact h3
    have hyX : X.degree y = 3 := by
      rcases hdeg y with h2 | h3
      · exact (hports u y huX h2 huy).elim
      · exact h3
    have hxNotL : x ∉ crossingLeaves X c := fun h => by
      have := (leaf_is_port hdeg hmax h).1; omega
    have hyNotL : y ∉ crossingLeaves X c := fun h => by
      have := (leaf_is_port hdeg hmax h).1; omega
    have hcx : c x = b := hcol_nonleaf x hxNotL hx
    have hcy : c y = b := hcol_nonleaf y hyNotL hy
    by_cases hcu : c u = b
    · exact hxy (maxCut_noncrossing_matching (subcubic_of_deg_two_or_three hdeg) hmax
        ⟨hux, hcu.trans hcx.symm⟩ ⟨huy, hcu.trans hcy.symm⟩)
    · have hsub : ({x, y} : Finset V) ⊆ (crossingGraph X c).neighborFinset u := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rw [SimpleGraph.mem_neighborFinset]
        rcases hw with rfl | rfl
        · exact ⟨hux, fun heq => hcu (heq.trans hcx)⟩
        · exact ⟨huy, fun heq => hcu (heq.trans hcy)⟩
      have h2 : 2 ≤ (crossingGraph X c).degree u := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        calc 2 = ({x, y} : Finset V).card := (Finset.card_pair hxy).symm
          _ ≤ ((crossingGraph X c).neighborFinset u).card := Finset.card_le_card hsub
      omega
  · have hcu : c u = b := hcol_nonleaf u huL hu
    by_cases hcx : c x = b
    · by_cases hcy : c y = b
      · exact maxCut_noncrossing_matching (subcubic_of_deg_two_or_three hdeg) hmax
          ⟨hux, hcu.trans hcx.symm⟩ ⟨huy, hcu.trans hcy.symm⟩
      · have hyL : y ∈ crossingLeaves X c := by
          by_contra hyNotL
          exact hcy (hcol_nonleaf y hyNotL hy)
        have hyuF : (crossingGraph X c).Adj y u :=
          ⟨X.symm.symm _ _ huy, fun heq => hcy (heq.trans hcu)⟩
        have huN0 := (leaf_crossing_neighbor_deg hdeg hports hmax hyL hyuF).2.2
        have hpos : 0 < (noncrossingGraph X c).degree u := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨x, (SimpleGraph.mem_neighborFinset _ _ _).mpr
            ⟨hux, hcu.trans hcx.symm⟩⟩
        omega
    · have hxL : x ∈ crossingLeaves X c := by
        by_contra hxNotL
        exact hcx (hcol_nonleaf x hxNotL hx)
      have hxuF : (crossingGraph X c).Adj x u :=
        ⟨X.symm.symm _ _ hux, fun heq => hcx (heq.trans hcu)⟩
      have huN0 := (leaf_crossing_neighbor_deg hdeg hports hmax hxL hxuF).2.2
      by_cases hcy : c y = b
      · have hpos : 0 < (noncrossingGraph X c).degree u := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨y, (SimpleGraph.mem_neighborFinset _ _ _).mpr
            ⟨huy, hcu.trans hcy.symm⟩⟩
        omega
      · have hyL : y ∈ crossingLeaves X c := by
          by_contra hyNotL
          exact hcy (hcol_nonleaf y hyNotL hy)
        have hyuF : (crossingGraph X c).Adj y u :=
          ⟨X.symm.symm _ _ huy, fun heq => hcy (heq.trans hcu)⟩
        exact leaf_crossing_neighbor_unique hdeg hports hmax hxL hyL hxuF hyuF

/-- Corollary of Lemma 2.2(c): `2 * ι₁(X) ≤ |D'|` for any total dominating set `D'` of `F' = F - L`. -/
theorem two_mul_k12IsolationNumber_le_of_leafDeleted_tds {V : Type*} [Fintype V] [DecidableEq V]
    {X : SimpleGraph V} [DecidableRel X.Adj] {c : V → Bool}
    (hdeg : ∀ x, X.degree x = 2 ∨ X.degree x = 3)
    (hports : ∀ p q, X.degree p = 2 → X.degree q = 2 → ¬ X.Adj p q)
    (hmax : IsMaxCut X c)
    {D' : Finset {x : V // x ∉ crossingLeaves X c}}
    (hD' : ∀ x : {v : V // v ∉ crossingLeaves X c},
      ∃ y ∈ D', (leafDeletedCrossingGraph X c).Adj y x) :
    2 * k12IsolationNumber X ≤ D'.card := by
  have h1 := k12IsolationNumber_le (leafDeleted_tds_colorClass_isolating hdeg hports hmax hD' true)
  have h2 := k12IsolationNumber_le (leafDeleted_tds_colorClass_isolating hdeg hports hmax hD' false)
  have hc1 : ((D'.filter (fun x => c x.1 = true)).image Subtype.val).card =
      (D'.filter (fun x => c x.1 = true)).card :=
    Finset.card_image_of_injective _ Subtype.val_injective
  have hc2 : ((D'.filter (fun x => c x.1 = false)).image Subtype.val).card =
      (D'.filter (fun x => c x.1 = false)).card :=
    Finset.card_image_of_injective _ Subtype.val_injective
  have hsum : (D'.filter (fun x => c x.1 = true)).card +
      (D'.filter (fun x => c x.1 = false)).card = D'.card := by
    have hdisj : Disjoint (D'.filter (fun x => c x.1 = true))
        (D'.filter (fun x => c x.1 = false)) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      have h1' := (Finset.mem_filter.mp hy1).2
      have h2' := (Finset.mem_filter.mp hy2).2
      simp [h1'] at h2'
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext y
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
    · intro hy
      cases hcy : c y.1
      · exact Or.inr ⟨hy, rfl⟩
      · exact Or.inl ⟨hy, rfl⟩
  omega

/-! ## 4. Lemma 2.3 (`lem:noleaf-base`): No-Leaf Path Restriction and Quotient Lemma -/

/-- Helper: if every vertex has crossing degree at least 2, then `crossingLeaves X c = ∅`
and `leafDeletedCrossingGraph X c` preserves all degrees. -/
private lemma leafDeleted_degree_of_noleaf {V : Type*} [Fintype V] [DecidableEq V]
    {X : SimpleGraph V} [DecidableRel X.Adj] {c : V → Bool}
    (hnoleaf : ∀ x : V, 2 ≤ (crossingGraph X c).degree x) (x : V) :
    ∃ hx : x ∉ crossingLeaves X c,
      (leafDeletedCrossingGraph X c).degree ⟨x, hx⟩ = (crossingGraph X c).degree x := by
  have hx : x ∉ crossingLeaves X c := by
    intro hmem
    have h1 := (Finset.mem_filter.mp hmem).2
    have h2 := hnoleaf x
    omega
  refine ⟨hx, ?_⟩
  rw [leafDeleted_degree_eq]
  dsimp only
  have hemp : crossingLeaves X c = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro y hy
    have h1 := (Finset.mem_filter.mp hy).2
    have h2 := hnoleaf y
    omega
  simp only [hemp, Finset.sdiff_empty, SimpleGraph.card_neighborFinset_eq_degree]

/-- Lemma 2.3(a), part 1: when every maximum cut is leaf-free, every 3-vertex low path in `F`
is either a middle (`3 - 2 - 3`) or an endport triple (`2 - 3 - 2`). -/
theorem maxCut_noleaf_triple_type {V : Type*} [Fintype V] [DecidableEq V]
    {X : SimpleGraph V} [DecidableRel X.Adj] {c : V → Bool}
    (htf : X.CliqueFree 3)
    (hdeg : ∀ x, X.degree x = 2 ∨ X.degree x = 3)
    (hports : ∀ p q, X.degree p = 2 → X.degree q = 2 → ¬ X.Adj p q)
    (hnoleaf : ∀ c' : V → Bool, IsMaxCut X c' → ∀ x, 2 ≤ (crossingGraph X c').degree x)
    (hmax : IsMaxCut X c)
    {x y z : V} (hxz : x ≠ z)
    (hxy : (crossingGraph X c).Adj x y) (hyz : (crossingGraph X c).Adj y z)
    (hdx : (crossingGraph X c).degree x = 2)
    (hdy : (crossingGraph X c).degree y = 2)
    (hdz : (crossingGraph X c).degree z = 2) :
    (X.degree x = 3 ∧ X.degree y = 2 ∧ X.degree z = 3) ∨
    (X.degree x = 2 ∧ X.degree y = 3 ∧ X.degree z = 2) := by
  obtain ⟨hxL, hxD⟩ := leafDeleted_degree_of_noleaf (hnoleaf c hmax) x
  obtain ⟨hyL, hyD⟩ := leafDeleted_degree_of_noleaf (hnoleaf c hmax) y
  obtain ⟨hzL, hzD⟩ := leafDeleted_degree_of_noleaf (hnoleaf c hmax) z
  have hport_exists := leafDeleted_three_path_has_port htf hdeg hports hmax
    (x := ⟨x, hxL⟩) (y := ⟨y, hyL⟩) (z := ⟨z, hzL⟩)
    (fun h => hxz (congrArg Subtype.val h)) hxy hyz
    (hxD.trans hdx) (hyD.trans hdy) (hzD.trans hdz)
  dsimp only at hport_exists
  have hforbid : ∀ p u w : V, p ≠ w →
      (crossingGraph X c).Adj p u → (crossingGraph X c).Adj u w →
      (crossingGraph X c).degree u = 2 → (crossingGraph X c).degree w = 2 →
      X.degree p = 2 → X.degree u = 3 → X.degree w = 3 → False := by
    intro p u w hpw hpu huw hdu hdw hp2 hu3 hw3
    have huw_ne : u ≠ w := (crossingGraph X c).ne_of_adj huw
    have hpu_ne : p ≠ u := (crossingGraph X c).ne_of_adj hpu
    have hsum_u := degree_crossing_add_noncrossing X c u
    have hsum_w := degree_crossing_add_noncrossing X c w
    have hloss0 : (∑ v ∈ ({u, w} : Finset V), switchSlack X c v) -
        2 * (edgeCountIn (crossingGraph X c) {u, w} : ℤ) +
        2 * (edgeCountIn (noncrossingGraph X c) {u, w} : ℤ) = 0 := by
      rw [Finset.sum_pair huw_ne, edgeCountIn_pair (crossingGraph X c) huw_ne,
        edgeCountIn_pair (noncrossingGraph X c) huw_ne, if_pos huw]
      have hnotnc : ¬ (noncrossingGraph X c).Adj u w := fun h => huw.2 h.2
      rw [if_neg hnotnc]
      unfold switchSlack
      omega
    have hmax' : IsMaxCut X (switchCut c {u, w}) :=
      isMaxCut_switchCut_of_loss_eq_zero hmax hloss0
    have hp_not : p ∉ ({u, w} : Finset V) := by simp [hpu_ne, hpw]
    have hnc' : (noncrossingGraph X (switchCut c {u, w})).Adj p u := by
      refine ⟨hpu.1, ?_⟩
      simp only [switchCut, hp_not, ↓reduceIte, Finset.mem_insert_self]
      have hne := hpu.2
      cases hcp : c p <;> cases hcu : c u <;> simp_all
    have hNge : 1 ≤ (noncrossingGraph X (switchCut c {u, w})).degree p := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨u, (SimpleGraph.mem_neighborFinset _ _ _).mpr hnc'⟩
    have hsum' := degree_crossing_add_noncrossing X (switchCut c {u, w}) p
    have hge2 := hnoleaf (switchCut c {u, w}) hmax' p
    omega
  rcases hdeg y with hy2 | hy3
  · left
    have hx3 : X.degree x = 3 := by
      rcases hdeg x with hx2 | hx3
      · exact (hports x y hx2 hy2 hxy.1).elim
      · exact hx3
    have hz3 : X.degree z = 3 := by
      rcases hdeg z with hz2 | hz3
      · exact (hports y z hy2 hz2 hyz.1).elim
      · exact hz3
    exact ⟨hx3, hy2, hz3⟩
  · right
    rcases hdeg x with hx2 | hx3 <;> rcases hdeg z with hz2 | hz3
    · exact ⟨hx2, hy3, hz2⟩
    · exact (hforbid x y z hxz hxy hyz hdy hdz hx2 hy3 hz3).elim
    · exact (hforbid z y x hxz.symm ((crossingGraph X c).symm.symm _ _ hyz)
        ((crossingGraph X c).symm.symm _ _ hxy) hdy hdx hz2 hy3 hx3).elim
    · rcases hport_exists with h | h | h <;> omega

/-- Lemma 2.3(a), part 2: when every maximum cut is leaf-free, there is no 4-vertex low path
`w - x - y - z` in `F`. -/
theorem maxCut_noleaf_no_four_path {V : Type*} [Fintype V] [DecidableEq V]
    {X : SimpleGraph V} [DecidableRel X.Adj] {c : V → Bool}
    (htf : X.CliqueFree 3)
    (hdeg : ∀ x, X.degree x = 2 ∨ X.degree x = 3)
    (hports : ∀ p q, X.degree p = 2 → X.degree q = 2 → ¬ X.Adj p q)
    (hnoleaf : ∀ c' : V → Bool, IsMaxCut X c' → ∀ x, 2 ≤ (crossingGraph X c').degree x)
    (hmax : IsMaxCut X c)
    {w x y z : V}
    (hwy : w ≠ y) (hwz : w ≠ z) (hxz : x ≠ z)
    (hwx : (crossingGraph X c).Adj w x)
    (hxy : (crossingGraph X c).Adj x y)
    (hyz : (crossingGraph X c).Adj y z)
    (hdw : (crossingGraph X c).degree w = 2)
    (hdx : (crossingGraph X c).degree x = 2)
    (hdy : (crossingGraph X c).degree y = 2)
    (hdz : (crossingGraph X c).degree z = 2) :
    False := by
  have hforbid4 : ∀ p a b d : V, p ≠ b → p ≠ d → a ≠ d →
      (crossingGraph X c).Adj p a →
      (crossingGraph X c).Adj a b →
      (crossingGraph X c).Adj b d →
      (crossingGraph X c).degree a = 2 →
      (crossingGraph X c).degree b = 2 →
      (crossingGraph X c).degree d = 2 →
      X.degree p = 2 → X.degree a = 3 → X.degree b = 2 → X.degree d = 3 → False := by
    intro p a b d hpb hpd had hpa hab hbd hda hdb hdd hp2 ha3 hb2 hd3
    have hpa_ne : p ≠ a := (crossingGraph X c).ne_of_adj hpa
    have hab_ne : a ≠ b := (crossingGraph X c).ne_of_adj hab
    have hbd_ne : b ≠ d := (crossingGraph X c).ne_of_adj hbd
    have hnotad : ¬ X.Adj a d := not_adj_of_cliqueFree_three htf hab.1 hbd.1
    let U : Finset V := {a, b, d}
    have hma : a ∉ ({b, d} : Finset V) := by simp [hab_ne, had]
    have hsum_sl : ∑ v ∈ U, switchSlack X c v = 4 := by
      rw [Finset.sum_insert hma, Finset.sum_pair hbd_ne]
      have hsa := degree_crossing_add_noncrossing X c a
      have hsb := degree_crossing_add_noncrossing X c b
      have hsd := degree_crossing_add_noncrossing X c d
      unfold switchSlack
      omega
    have hF_edges : edgeCountIn (crossingGraph X c) U = 2 := by
      have h2e := two_mul_edgeCountIn (crossingGraph X c) U
      rw [Finset.sum_insert hma, Finset.sum_pair hbd_ne] at h2e
      have hca : ((crossingGraph X c).neighborFinset a ∩ U).card = 1 := by
        have heq : (crossingGraph X c).neighborFinset a ∩ U = {b} := by
          ext v
          simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, U, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨hv, rfl | rfl | rfl⟩
            · exact ((crossingGraph X c).loopless.irrefl _ hv).elim
            · rfl
            · exact (hnotad hv.1).elim
          · rintro rfl
            exact ⟨hab, Or.inr (Or.inl rfl)⟩
        rw [heq, Finset.card_singleton]
      have hcb : ((crossingGraph X c).neighborFinset b ∩ U).card = 2 := by
        have heq : (crossingGraph X c).neighborFinset b ∩ U = {a, d} := by
          ext v
          simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, U, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨hv, rfl | rfl | rfl⟩
            · exact Or.inl rfl
            · exact ((crossingGraph X c).loopless.irrefl _ hv).elim
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨(crossingGraph X c).symm.symm _ _ hab, Or.inl rfl⟩
            · exact ⟨hbd, Or.inr (Or.inr rfl)⟩
        rw [heq, Finset.card_pair had]
      have hcd : ((crossingGraph X c).neighborFinset d ∩ U).card = 1 := by
        have heq : (crossingGraph X c).neighborFinset d ∩ U = {b} := by
          ext v
          simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, U, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨hv, rfl | rfl | rfl⟩
            · exact (hnotad (X.symm.symm _ _ hv.1)).elim
            · rfl
            · exact ((crossingGraph X c).loopless.irrefl _ hv).elim
          · rintro rfl
            exact ⟨(crossingGraph X c).symm.symm _ _ hbd, Or.inr (Or.inl rfl)⟩
        rw [heq, Finset.card_singleton]
      omega
    have hN_edges : edgeCountIn (noncrossingGraph X c) U = 0 := by
      apply edgeCountIn_eq_zero_of_indep
      intro u hu v hv hnc
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      · exact (noncrossingGraph X c).loopless.irrefl _ hnc
      · exact hab.2 hnc.2
      · exact hnotad hnc.1
      · exact hab.2 hnc.2.symm
      · exact (noncrossingGraph X c).loopless.irrefl _ hnc
      · exact hbd.2 hnc.2
      · exact hnotad (X.symm.symm _ _ hnc.1)
      · exact hbd.2 hnc.2.symm
      · exact (noncrossingGraph X c).loopless.irrefl _ hnc
    have hloss0 : (∑ v ∈ U, switchSlack X c v) -
        2 * (edgeCountIn (crossingGraph X c) U : ℤ) +
        2 * (edgeCountIn (noncrossingGraph X c) U : ℤ) = 0 := by
      rw [hsum_sl, hF_edges, hN_edges]
      norm_num
    have hmax' : IsMaxCut X (switchCut c U) := isMaxCut_switchCut_of_loss_eq_zero hmax hloss0
    have hp_not : p ∉ U := by simp [U, hpa_ne, hpb, hpd]
    have ha_in : a ∈ U := by simp [U]
    have hnc' : (noncrossingGraph X (switchCut c U)).Adj p a := by
      refine ⟨hpa.1, ?_⟩
      simp only [switchCut, hp_not, ha_in, ↓reduceIte]
      have hne := hpa.2
      cases hcp : c p <;> cases hca : c a <;> simp_all
    have hNge : 1 ≤ (noncrossingGraph X (switchCut c U)).degree p := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨a, (SimpleGraph.mem_neighborFinset _ _ _).mpr hnc'⟩
    have hsum' := degree_crossing_add_noncrossing X (switchCut c U) p
    have hge2 := hnoleaf (switchCut c U) hmax' p
    omega
  have ht1 := maxCut_noleaf_triple_type htf hdeg hports hnoleaf hmax hwy hwx hxy hdw hdx hdy
  have ht2 := maxCut_noleaf_triple_type htf hdeg hports hnoleaf hmax hxz hxy hyz hdx hdy hdz
  rcases ht1 with ⟨hw3, hx2, hy3⟩ | ⟨hw2, hx3, hy2⟩
  · rcases ht2 with ⟨hx3', _, _⟩ | ⟨_, _, hz2⟩
    · omega
    · exact hforbid4 z y x w hxz.symm hwz.symm hwy.symm
        ((crossingGraph X c).symm.symm _ _ hyz) ((crossingGraph X c).symm.symm _ _ hxy)
        ((crossingGraph X c).symm.symm _ _ hwx) hdy hdx hdw hz2 hy3 hx2 hw3
  · rcases ht2 with ⟨_, _, hz3⟩ | ⟨hx2', _, _⟩
    · exact hforbid4 w x y z hwy hwz hxz hwx hxy hyz hdx hdy hdz hw2 hx3 hy2 hz3
    · omega

/-- Combined statement of Lemma 2.3(a) (`lem:noleaf-base` part (a)): path restriction for
leaf-free graphs. -/
theorem maxCut_noleaf_path_restriction {V : Type*} [Fintype V] [DecidableEq V]
    {X : SimpleGraph V} [DecidableRel X.Adj] {c : V → Bool}
    (htf : X.CliqueFree 3)
    (hdeg : ∀ x, X.degree x = 2 ∨ X.degree x = 3)
    (hports : ∀ p q, X.degree p = 2 → X.degree q = 2 → ¬ X.Adj p q)
    (hnoleaf : ∀ c' : V → Bool, IsMaxCut X c' → ∀ x, 2 ≤ (crossingGraph X c').degree x)
    (hmax : IsMaxCut X c) :
    (∀ x y z : V, x ≠ z →
      (crossingGraph X c).Adj x y → (crossingGraph X c).Adj y z →
      (crossingGraph X c).degree x = 2 →
      (crossingGraph X c).degree y = 2 →
      (crossingGraph X c).degree z = 2 →
      (X.degree x = 3 ∧ X.degree y = 2 ∧ X.degree z = 3) ∨
      (X.degree x = 2 ∧ X.degree y = 3 ∧ X.degree z = 2)) ∧
    (∀ w x y z : V, w ≠ y → w ≠ z → x ≠ z →
      (crossingGraph X c).Adj w x → (crossingGraph X c).Adj x y → (crossingGraph X c).Adj y z →
      (crossingGraph X c).degree w = 2 → (crossingGraph X c).degree x = 2 →
      (crossingGraph X c).degree y = 2 → (crossingGraph X c).degree z = 2 → False) :=
  ⟨fun _ _ _ => maxCut_noleaf_triple_type htf hdeg hports hnoleaf hmax,
   fun _ _ _ _ => maxCut_noleaf_no_four_path htf hdeg hports hnoleaf hmax⟩

/-! ### Lemma 2.3(b): Bipartite Low-Triple Quotient and Total-Domination Lift -/

/-- The quotient graph `J` obtained from `F` by deleting `{x, r, y}` and identifying `a, b`
into the vertex `a` on `{v : V // v ∉ ({x, r, y, b} : Finset V)}`. -/
def tripleQuotientGraph {V : Type*} [DecidableEq V] (F : SimpleGraph V)
    (x r y a b : V) : SimpleGraph {v : V // v ∉ ({x, r, y, b} : Finset V)} where
  Adj u v :=
    u ≠ v ∧
    if u.1 = a then (F.Adj a v.1 ∨ F.Adj b v.1)
    else if v.1 = a then (F.Adj u.1 a ∨ F.Adj u.1 b)
    else F.Adj u.1 v.1
  symm := ⟨fun u v ⟨hne, h⟩ => by
    refine ⟨hne.symm, ?_⟩
    by_cases hu : u.1 = a
    · have hv : v.1 ≠ a := fun hv => hne (Subtype.ext (hu.trans hv.symm))
      rw [if_pos hu] at h
      rw [if_neg hv, if_pos hu]
      exact h.imp (F.symm.symm _ _) (F.symm.symm _ _)
    · by_cases hv : v.1 = a
      · rw [if_neg hu, if_pos hv] at h
        rw [if_pos hv]
        exact h.imp (F.symm.symm _ _) (F.symm.symm _ _)
      · rw [if_neg hu, if_neg hv] at h
        rw [if_neg hv, if_neg hu]
        exact F.symm.symm _ _ h⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

instance instDecidableRelTripleQuotientGraph {V : Type*} [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (x r y a b : V) :
    DecidableRel (tripleQuotientGraph F x r y a b).Adj := fun u v => by
  dsimp [tripleQuotientGraph]
  infer_instance

/-- The quotient graph `J` inherits the 2-coloring `c` when `c a = c b`. -/
lemma tripleQuotientGraph_bipartite {V : Type*} [DecidableEq V]
    {F : SimpleGraph V} {c : V → Bool}
    (hbip : ∀ u v, F.Adj u v → c u ≠ c v)
    {x r y a b : V} (hcab : c a = c b)
    {u v : {v : V // v ∉ ({x, r, y, b} : Finset V)}}
    (h : (tripleQuotientGraph F x r y a b).Adj u v) :
    c u.1 ≠ c v.1 := by
  obtain ⟨_, hadj⟩ := h
  by_cases hu : u.1 = a
  · rw [if_pos hu] at hadj
    rw [hu]
    rcases hadj with ha | hb
    · exact hbip a v.1 ha
    · rw [hcab]; exact hbip b v.1 hb
  · by_cases hv : v.1 = a
    · rw [if_neg hu, if_pos hv] at hadj
      rw [hv]
      rcases hadj with ha | hb
      · exact hbip u.1 a ha
      · rw [hcab]; exact hbip u.1 b hb
    · rw [if_neg hu, if_neg hv] at hadj
      exact hbip u.1 v.1 hadj

/-- Helper: color identities and distinctness of `{x, r, y, a, b}` in a bipartite low triple. -/
private lemma triple_colors_and_mem {V : Type*} [DecidableEq V]
    {F : SimpleGraph V} {c : V → Bool}
    (hbip : ∀ u v, F.Adj u v → c u ≠ c v)
    {x r y a b : V}
    (hxr : F.Adj x r) (hry : F.Adj r y)
    (hxa : F.Adj x a) (hyb : F.Adj y b)
    (har : a ≠ r) (hab : a ≠ b) :
    c x = c y ∧ c a = c r ∧ c b = c r ∧ c x ≠ c a ∧
      a ∉ ({x, r, y, b} : Finset V) := by
  have h1 : c x ≠ c r := hbip x r hxr
  have h2 : c r ≠ c y := hbip r y hry
  have h3 : c x ≠ c a := hbip x a hxa
  have h4 : c y ≠ c b := hbip y b hyb
  have hxy : c x = c y := by
    cases hx' : c x <;> cases hr' : c r <;> cases hy' : c y <;> simp_all
  have har_c : c a = c r := by
    cases hx' : c x <;> cases hr' : c r <;> cases ha' : c a <;> simp_all
  have hbr_c : c b = c r := by
    cases hy' : c y <;> cases hr' : c r <;> cases hb' : c b <;> simp_all
  have haMem : a ∉ ({x, r, y, b} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h => h3 (h ▸ rfl), har, fun h => h3 (hxy.trans (h ▸ rfl)), hab⟩
  exact ⟨hxy, har_c, hbr_c, h3, haMem⟩

/-- The quotient graph `J` has exactly `|V| - 4` vertices. -/
lemma tripleQuotientGraph_card {V : Type*} [Fintype V] [DecidableEq V]
    {F : SimpleGraph V} {c : V → Bool}
    (hbip : ∀ u v, F.Adj u v → c u ≠ c v)
    {x r y a b : V}
    (hxr : F.Adj x r) (hry : F.Adj r y) (hxy : x ≠ y)
    (hxa : F.Adj x a) (hyb : F.Adj y b)
    (har : a ≠ r) (hbr : b ≠ r) (hab : a ≠ b) :
    Fintype.card {v : V // v ∉ ({x, r, y, b} : Finset V)} + 4 = Fintype.card V := by
  obtain ⟨hcxy, hcar, hcbr, hcxca, _⟩ := triple_colors_and_mem hbip hxr hry hxa hyb har hab
  have hxr_ne : x ≠ r := F.ne_of_adj hxr
  have hry_ne : r ≠ y := F.ne_of_adj hry
  have hxb_ne : x ≠ b := fun h => hcxca (by rw [h, hcbr, ← hcar])
  have hyb_ne : y ≠ b := F.ne_of_adj hyb
  have h4 : ({x, r, y, b} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hyb_ne]
    · simp [hry_ne, hbr.symm]
    · simp [hxr_ne, hxy, hxb_ne]
  have hcard : Fintype.card {v : V // v ∉ ({x, r, y, b} : Finset V)} =
      (Finset.univ \ ({x, r, y, b} : Finset V)).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext v
    simp
  rw [hcard, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, h4]
  have hle : 4 ≤ Fintype.card V := by
    rw [← h4, ← Finset.card_univ]
    exact Finset.card_le_card (Finset.subset_univ _)
  omega

/-- If `F` is connected and `x - r - y` is a low triple (`F.degree = 2`) with distinct exterior
neighbors `a, b`, then the quotient graph `J` is connected. -/
theorem tripleQuotientGraph_connected {V : Type*} [Fintype V] [DecidableEq V]
    {F : SimpleGraph V} [DecidableRel F.Adj] {c : V → Bool}
    (hbip : ∀ u v, F.Adj u v → c u ≠ c v)
    (hconn : F.Connected)
    {x r y a b : V}
    (hxr : F.Adj x r) (hry : F.Adj r y) (hxy : x ≠ y)
    (hdx : F.degree x = 2) (hdr : F.degree r = 2) (hdy : F.degree y = 2)
    (hxa : F.Adj x a) (hyb : F.Adj y b)
    (har : a ≠ r) (hbr : b ≠ r) (hab : a ≠ b) :
    (tripleQuotientGraph F x r y a b).Connected := by
  obtain ⟨_, _, _, _, haMem⟩ := triple_colors_and_mem hbip hxr hry hxa hyb har hab
  let q : {v : V // v ∉ ({x, r, y, b} : Finset V)} := ⟨a, haMem⟩
  have : Nonempty {v : V // v ∉ ({x, r, y, b} : Finset V)} := ⟨q⟩
  let f : V → {v : V // v ∉ ({x, r, y, b} : Finset V)} :=
    fun v => if hv : v ∈ ({x, r, y, b} : Finset V) then q else ⟨v, hv⟩
  have hnb_x : F.neighborFinset x = {r, a} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [SimpleGraph.mem_neighborFinset]
      rcases hw with rfl | rfl
      · exact hxr
      · exact hxa
    · rw [Finset.card_pair har.symm, SimpleGraph.card_neighborFinset_eq_degree, hdx]
  have hnb_r : F.neighborFinset r = {x, y} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [SimpleGraph.mem_neighborFinset]
      rcases hw with rfl | rfl
      · exact F.symm.symm _ _ hxr
      · exact hry
    · rw [Finset.card_pair hxy, SimpleGraph.card_neighborFinset_eq_degree, hdr]
  have hnb_y : F.neighborFinset y = {r, b} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [SimpleGraph.mem_neighborFinset]
      rcases hw with rfl | rfl
      · exact F.symm.symm _ _ hry
      · exact hyb
    · rw [Finset.card_pair hbr.symm, SimpleGraph.card_neighborFinset_eq_degree, hdy]
  have hstep : ∀ u v : V, F.Adj u v → (tripleQuotientGraph F x r y a b).Reachable (f u) (f v) := by
    have hfrom_in : ∀ (u v : V), u ∈ ({x, r, y, b} : Finset V) →
        (hv : v ∉ ({x, r, y, b} : Finset V)) → F.Adj u v →
        (tripleQuotientGraph F x r y a b).Reachable q ⟨v, hv⟩ := by
      intro u v hu hv huv
      by_cases hva : v = a
      · subst hva; exact SimpleGraph.Reachable.refl q
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · have hvmem : v ∈ ({r, a} : Finset V) := hnb_x ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr huv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hvmem
          rcases hvmem with rfl | rfl
          · exact (hv (by simp)).elim
          · exact (hva rfl).elim
        · have hvmem : v ∈ ({x, y} : Finset V) := hnb_r ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr huv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hvmem
          rcases hvmem with rfl | rfl <;> exact (hv (by simp)).elim
        · have hvmem : v ∈ ({r, b} : Finset V) := hnb_y ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr huv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hvmem
          rcases hvmem with rfl | rfl <;> exact (hv (by simp)).elim
        · apply SimpleGraph.Adj.reachable
          refine ⟨fun heq => hva (congrArg Subtype.val heq).symm, ?_⟩
          simp only [q, ↓reduceIte]
          exact Or.inr huv
    intro u v huv
    by_cases hu : u ∈ ({x, r, y, b} : Finset V) <;> by_cases hv : v ∈ ({x, r, y, b} : Finset V)
    · simp only [f, hu, hv, ↓reduceDIte]
      exact SimpleGraph.Reachable.refl q
    · simp only [f, hu, hv, ↓reduceDIte]
      exact hfrom_in u v hu hv huv
    · simp only [f, hu, hv, ↓reduceDIte]
      exact (hfrom_in v u hv hu (F.symm.symm _ _ huv)).symm
    · simp only [f, hu, hv, ↓reduceDIte]
      apply SimpleGraph.Adj.reachable
      refine ⟨fun heq => F.ne_of_adj huv (congrArg Subtype.val heq), ?_⟩
      by_cases hua : u = a
      · subst hua; simp [huv]
      · by_cases hva : v = a
        · subst hva; simp [hua, huv]
        · simp [hua, hva, huv]
  refine ⟨fun u v => ?_⟩
  obtain ⟨p⟩ := hconn.preconnected u.1 v.1
  have hreach : ∀ {s t : V}, F.Walk s t →
      (tripleQuotientGraph F x r y a b).Reachable (f s) (f t) := by
    intro s t w
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons h _ ih => exact (hstep _ _ h).trans ih
  have hfu : f u.1 = u := by dsimp [f]; rw [dif_neg u.2]
  have hfv : f v.1 = v := by dsimp [f]; rw [dif_neg v.2]
  rw [← hfu, ← hfv]
  exact hreach p

/-- Lemma 2.3(b), same-color lift: the color class of `c a` in a total dominating set `D_J` of
`J` lifts at cost `+1` to a set of color `c a` covering every opposite-color vertex of `F`. -/
theorem bipartite_triple_quotient_lift_sameColor {V : Type*} [Fintype V] [DecidableEq V]
    {F : SimpleGraph V} [DecidableRel F.Adj] {c : V → Bool}
    (hbip : ∀ u v, F.Adj u v → c u ≠ c v)
    {x r y a b : V}
    (hxr : F.Adj x r) (hry : F.Adj r y)
    (hxa : F.Adj x a) (hyb : F.Adj y b)
    (har : a ≠ r) (hab : a ≠ b)
    {D_J : Finset {v : V // v ∉ ({x, r, y, b} : Finset V)}}
    (hD_J : ∀ u, ∃ d ∈ D_J, (tripleQuotientGraph F x r y a b).Adj d u) :
    ∃ D_B : Finset V,
      (∀ v ∈ D_B, c v = c a) ∧
      D_B.card ≤ (D_J.filter (fun u => c u.1 = c a)).card + 1 ∧
      (∀ v : V, c v ≠ c a → ∃ d ∈ D_B, F.Adj d v) := by
  obtain ⟨hcxy, hcar, hcbr, hcxca, haMem⟩ := triple_colors_and_mem hbip hxr hry hxa hyb har hab
  have hcab : c a = c b := hcar.trans hcbr.symm
  let q : {v : V // v ∉ ({x, r, y, b} : Finset V)} := ⟨a, haMem⟩
  let D_JB := D_J.filter (fun u => c u.1 = c a)
  by_cases hq : q ∈ D_JB
  · refine ⟨insert b (D_JB.image Subtype.val), ?_, ?_, ?_⟩
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hmem
      · exact hcab.symm
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hmem
        exact (Finset.mem_filter.mp hu).2
    · calc (insert b (D_JB.image Subtype.val)).card
          ≤ (D_JB.image Subtype.val).card + 1 := Finset.card_insert_le _ _
        _ ≤ D_JB.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
    · intro v hcv
      by_cases hvx : v = x
      · subst hvx
        refine ⟨a, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨q, hq, rfl⟩), F.symm.symm _ _ hxa⟩
      · by_cases hvy : v = y
        · subst hvy
          refine ⟨b, Finset.mem_insert_self b _, F.symm.symm _ _ hyb⟩
        · have hvMem : v ∉ ({x, r, y, b} : Finset V) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            refine ⟨hvx, fun h => hcv (h ▸ hcar.symm), hvy, fun h => hcv (h ▸ hcab.symm)⟩
          have hva : v ≠ a := fun h => hcv (h ▸ rfl)
          obtain ⟨d, hdJ, hdv⟩ := hD_J ⟨v, hvMem⟩
          have hcdv : c d.1 ≠ c v := tripleQuotientGraph_bipartite hbip hcab hdv
          have hcd : c d.1 = c a := by
            cases hca' : c a <;> cases hcv' : c v <;> cases hcd' : c d.1 <;> simp_all
          have hdB : d ∈ D_JB := Finset.mem_filter.mpr ⟨hdJ, hcd⟩
          obtain ⟨_, hadj⟩ := hdv
          by_cases hda : d.1 = a
          · rw [if_pos hda] at hadj
            rcases hadj with ha | hb
            · exact ⟨a, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨q, hq, rfl⟩), ha⟩
            · exact ⟨b, Finset.mem_insert_self b _, hb⟩
          · rw [if_neg hda, if_neg hva] at hadj
            exact ⟨d.1, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨d, hdB, rfl⟩), hadj⟩
  · refine ⟨insert r (D_JB.image Subtype.val), ?_, ?_, ?_⟩
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hmem
      · exact hcar.symm
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hmem
        exact (Finset.mem_filter.mp hu).2
    · calc (insert r (D_JB.image Subtype.val)).card
          ≤ (D_JB.image Subtype.val).card + 1 := Finset.card_insert_le _ _
        _ ≤ D_JB.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
    · intro v hcv
      by_cases hvx : v = x
      · subst hvx
        exact ⟨r, Finset.mem_insert_self r _, F.symm.symm _ _ hxr⟩
      · by_cases hvy : v = y
        · subst hvy
          exact ⟨r, Finset.mem_insert_self r _, hry⟩
        · have hvMem : v ∉ ({x, r, y, b} : Finset V) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            refine ⟨hvx, fun h => hcv (h ▸ hcar.symm), hvy, fun h => hcv (h ▸ hcab.symm)⟩
          have hva : v ≠ a := fun h => hcv (h ▸ rfl)
          obtain ⟨d, hdJ, hdv⟩ := hD_J ⟨v, hvMem⟩
          have hcdv : c d.1 ≠ c v := tripleQuotientGraph_bipartite hbip hcab hdv
          have hcd : c d.1 = c a := by
            cases hca' : c a <;> cases hcv' : c v <;> cases hcd' : c d.1 <;> simp_all
          have hdB : d ∈ D_JB := Finset.mem_filter.mpr ⟨hdJ, hcd⟩
          have hda : d.1 ≠ a := fun hda => hq ((Subtype.ext hda : d = q) ▸ hdB)
          obtain ⟨_, hadj⟩ := hdv
          rw [if_neg hda, if_neg hva] at hadj
          exact ⟨d.1, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨d, hdB, rfl⟩), hadj⟩

/-- Lemma 2.3(b), opposite-color lift: the opposite-color class of `D_J` lifts at cost `+1` to
an opposite-color set covering every `c a`-colored vertex of `F`. -/
theorem bipartite_triple_quotient_lift_oppColor {V : Type*} [Fintype V] [DecidableEq V]
    {F : SimpleGraph V} [DecidableRel F.Adj] {c : V → Bool}
    (hbip : ∀ u v, F.Adj u v → c u ≠ c v)
    {x r y a b : V}
    (hxr : F.Adj x r) (hry : F.Adj r y)
    (hxa : F.Adj x a) (hyb : F.Adj y b)
    (har : a ≠ r) (hab : a ≠ b)
    {D_J : Finset {v : V // v ∉ ({x, r, y, b} : Finset V)}}
    (hD_J : ∀ u, ∃ d ∈ D_J, (tripleQuotientGraph F x r y a b).Adj d u) :
    ∃ D_W : Finset V,
      (∀ v ∈ D_W, c v ≠ c a) ∧
      D_W.card ≤ (D_J.filter (fun u => c u.1 ≠ c a)).card + 1 ∧
      (∀ v : V, c v = c a → ∃ d ∈ D_W, F.Adj d v) := by
  obtain ⟨hcxy, hcar, hcbr, hcxca, haMem⟩ := triple_colors_and_mem hbip hxr hry hxa hyb har hab
  have hcab : c a = c b := hcar.trans hcbr.symm
  let q : {v : V // v ∉ ({x, r, y, b} : Finset V)} := ⟨a, haMem⟩
  let D_JW := D_J.filter (fun u => c u.1 ≠ c a)
  obtain ⟨d₀, hd₀J, hd₀q⟩ := hD_J q
  have hcd₀ : c d₀.1 ≠ c a := tripleQuotientGraph_bipartite hbip hcab hd₀q
  have hd₀W : d₀ ∈ D_JW := Finset.mem_filter.mpr ⟨hd₀J, hcd₀⟩
  have hd₀a : d₀.1 ≠ a := fun h => hcd₀ (h ▸ rfl)
  have hd₀_ab : F.Adj d₀.1 a ∨ F.Adj d₀.1 b := by
    obtain ⟨_, hadj⟩ := hd₀q
    rw [if_neg hd₀a, if_pos rfl] at hadj
    exact hadj
  have hother : ∀ v : V, c v = c a → v ≠ a → v ≠ b → v ≠ r →
      ∃ d ∈ D_JW, F.Adj d.1 v := by
    intro v hcv hva hvb hvr
    have hvMem : v ∉ ({x, r, y, b} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h => hcxca (h ▸ hcv), hvr, fun h => hcxca (hcxy.trans (h ▸ hcv)), hvb⟩
    obtain ⟨d, hdJ, hdv⟩ := hD_J ⟨v, hvMem⟩
    have hcdv : c d.1 ≠ c v := tripleQuotientGraph_bipartite hbip hcab hdv
    have hcd : c d.1 ≠ c a := hcv ▸ hcdv
    have hda : d.1 ≠ a := fun h => hcd (h ▸ rfl)
    obtain ⟨_, hadj⟩ := hdv
    rw [if_neg hda, if_neg hva] at hadj
    exact ⟨d, Finset.mem_filter.mpr ⟨hdJ, hcd⟩, hadj⟩
  rcases hd₀_ab with hd₀a_adj | hd₀b_adj
  · refine ⟨insert y (D_JW.image Subtype.val), ?_, ?_, ?_⟩
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hmem
      · exact hcxy ▸ hcxca
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hmem
        exact (Finset.mem_filter.mp hu).2
    · calc (insert y (D_JW.image Subtype.val)).card
          ≤ (D_JW.image Subtype.val).card + 1 := Finset.card_insert_le _ _
        _ ≤ D_JW.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
    · intro v hcv
      by_cases hva : v = a
      · subst hva
        exact ⟨d₀.1, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨d₀, hd₀W, rfl⟩), hd₀a_adj⟩
      · by_cases hvb : v = b
        · subst hvb
          exact ⟨y, Finset.mem_insert_self y _, hyb⟩
        · by_cases hvr : v = r
          · subst hvr
            exact ⟨y, Finset.mem_insert_self y _, F.symm.symm _ _ hry⟩
          · obtain ⟨d, hdW, hdv⟩ := hother v hcv hva hvb hvr
            exact ⟨d.1, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨d, hdW, rfl⟩), hdv⟩
  · refine ⟨insert x (D_JW.image Subtype.val), ?_, ?_, ?_⟩
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hmem
      · exact hcxca
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hmem
        exact (Finset.mem_filter.mp hu).2
    · calc (insert x (D_JW.image Subtype.val)).card
          ≤ (D_JW.image Subtype.val).card + 1 := Finset.card_insert_le _ _
        _ ≤ D_JW.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
    · intro v hcv
      by_cases hvb : v = b
      · subst hvb
        exact ⟨d₀.1, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨d₀, hd₀W, rfl⟩), hd₀b_adj⟩
      · by_cases hva : v = a
        · subst hva
          exact ⟨x, Finset.mem_insert_self x _, hxa⟩
        · by_cases hvr : v = r
          · subst hvr
            exact ⟨x, Finset.mem_insert_self x _, hxr⟩
          · obtain ⟨d, hdW, hdv⟩ := hother v hcv hva hvb hvr
            exact ⟨d.1, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨d, hdW, rfl⟩), hdv⟩

/-- Lemma 2.3(b) (`lem:noleaf-base` part (b)): any total dominating set `D_J` of the low-triple
quotient `J` lifts to a total dominating set `D_F` of `F` with `|D_F| ≤ |D_J| + 2` and each
color class growing by at most 1. -/
theorem bipartite_triple_quotient_lift {V : Type*} [Fintype V] [DecidableEq V]
    {F : SimpleGraph V} [DecidableRel F.Adj] {c : V → Bool}
    (hbip : ∀ u v, F.Adj u v → c u ≠ c v)
    {x r y a b : V}
    (hxr : F.Adj x r) (hry : F.Adj r y)
    (hxa : F.Adj x a) (hyb : F.Adj y b)
    (har : a ≠ r) (hab : a ≠ b)
    {D_J : Finset {v : V // v ∉ ({x, r, y, b} : Finset V)}}
    (hD_J : ∀ u, ∃ d ∈ D_J, (tripleQuotientGraph F x r y a b).Adj d u) :
    ∃ D_F : Finset V,
      (∀ v : V, ∃ d ∈ D_F, F.Adj d v) ∧
      D_F.card ≤ D_J.card + 2 ∧
      (D_F.filter (fun v => c v = c a)).card ≤ (D_J.filter (fun u => c u.1 = c a)).card + 1 ∧
      (D_F.filter (fun v => c v ≠ c a)).card ≤ (D_J.filter (fun u => c u.1 ≠ c a)).card + 1 := by
  obtain ⟨D_B, hBcol, hBcard, hBcov⟩ :=
    bipartite_triple_quotient_lift_sameColor hbip hxr hry hxa hyb har hab hD_J
  obtain ⟨D_W, hWcol, hWcard, hWcov⟩ :=
    bipartite_triple_quotient_lift_oppColor hbip hxr hry hxa hyb har hab hD_J
  refine ⟨D_B ∪ D_W, ?_, ?_, ?_, ?_⟩
  · intro v
    by_cases hcv : c v = c a
    · obtain ⟨d, hd, hdv⟩ := hWcov v hcv
      exact ⟨d, Finset.mem_union_right _ hd, hdv⟩
    · obtain ⟨d, hd, hdv⟩ := hBcov v hcv
      exact ⟨d, Finset.mem_union_left _ hd, hdv⟩
  · have hsum : (D_J.filter (fun u => c u.1 = c a)).card +
        (D_J.filter (fun u => c u.1 ≠ c a)).card = D_J.card := by
      have hdisj : Disjoint (D_J.filter (fun u => c u.1 = c a))
          (D_J.filter (fun u => c u.1 ≠ c a)) := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        exact (Finset.mem_filter.mp hu2).2 (Finset.mem_filter.mp hu1).2
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1
      ext u
      simp only [Finset.mem_union, Finset.mem_filter]
      by_cases h : c u.1 = c a <;> simp [h]
    have hunion : (D_B ∪ D_W).card ≤ D_B.card + D_W.card := Finset.card_union_le D_B D_W
    omega
  · have heq : (D_B ∪ D_W).filter (fun v => c v = c a) = D_B := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hB | hW, hcv⟩
        · exact hB
        · exact (hWcol v hW hcv).elim
      · intro hB
        exact ⟨Or.inl hB, hBcol v hB⟩
    rw [heq]
    exact hBcard
  · have heq : (D_B ∪ D_W).filter (fun v => c v ≠ c a) = D_W := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hB | hW, hcv⟩
        · exact (hcv (hBcol v hB)).elim
        · exact hW
      · intro hW
        exact ⟨Or.inr hW, hWcol v hW⟩
    rw [heq]
    exact hWcard
