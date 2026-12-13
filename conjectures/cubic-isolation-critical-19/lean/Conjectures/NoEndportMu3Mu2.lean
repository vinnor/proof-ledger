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
# Section 7 (`sec:noendport`): Endport-Free Minima `μ = 0`, `μ = 3`, and `μ = 2`

Formalization of `lem:disjoint-ext`, `no_endport_mu0`, `prop:mu3` (`no_endport_mu3`),
and `prop:mu2` (`no_endport_mu2`) from `paper.tex`.
-/

/-! ## 1. Public Definitions: Middle Triples and Endport Triples -/

/-- Cut `c` has a middle triple centered at port `r` if `r` has `H`-degree 2 and two distinct
cubic crossing neighbors `x, y` all of crossing degree 2. -/
def hasMiddleAt {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (c : V → Bool) (r : V) : Prop :=
  ∃ x y : V,
    x ≠ y ∧ H.degree r = 2 ∧ H.degree x = 3 ∧ H.degree y = 3 ∧
    (crossingGraph H c).degree x = 2 ∧ (crossingGraph H c).degree r = 2 ∧
    (crossingGraph H c).degree y = 2 ∧
    (crossingGraph H c).Adj x r ∧ (crossingGraph H c).Adj r y

instance instDecidableHasMiddleAt {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (c : V → Bool) (r : V) :
    Decidable (hasMiddleAt H c r) := by
  unfold hasMiddleAt
  infer_instance

/-- The number of ports `r` that are centers of middle triples in cut `c`. -/
def middleCount {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (c : V → Bool) : ℕ :=
  (Finset.univ.filter (fun r : V => hasMiddleAt H c r)).card

/-- Cut `c` has an endport triple `p - u - q` (`2 - 3 - 2` in `H`, all of crossing degree 2). -/
def hasEndport {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (c : V → Bool) : Prop :=
  ∃ p u q : V,
    p ≠ q ∧ H.degree p = 2 ∧ H.degree u = 3 ∧ H.degree q = 2 ∧
    (crossingGraph H c).degree p = 2 ∧ (crossingGraph H c).degree u = 2 ∧
    (crossingGraph H c).degree q = 2 ∧
    (crossingGraph H c).Adj p u ∧ (crossingGraph H c).Adj u q

instance instDecidableHasEndport {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (c : V → Bool) :
    Decidable (hasEndport H c) := by
  unfold hasEndport
  infer_instance

/-! ## 2. General Graph, HY Transport, and Switch-Loss Helpers -/

private lemma bool_eq_of_ne {a b c : Bool} (h1 : a ≠ b) (h2 : a ≠ c) : b = c := by
  cases a <;> cases b <;> cases c <;> simp_all

private lemma bool_not_ne_self (a : Bool) : (!a) ≠ a := by
  cases a <;> decide

private lemma bool_not_eq_of_ne {a b : Bool} (h : a ≠ b) : (!a) = b := by
  cases a <;> cases b <;> simp_all

private lemma bool_not_ne_not_of_ne {a b : Bool} (h : a ≠ b) : (!a) ≠ (!b) := by
  cases a <;> cases b <;> simp_all

/-- A bipartite graph of odd order with minimum degree `≥ 2` has a vertex of degree `≥ 3`. -/
private lemma exists_deg_ge_three_of_bipartite_odd {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj] {c : W → Bool}
    (hbip : ∀ u v : W, G.Adj u v → c u ≠ c v)
    (hodd : Fintype.card W % 2 = 1)
    (hmin : ∀ v : W, 2 ≤ G.degree v) :
    ∃ v : W, 3 ≤ G.degree v := by
  by_contra hno
  push Not at hno
  have hreg : ∀ v : W, G.degree v = 2 := fun v => le_antisymm (by have := hno v; omega) (hmin v)
  let T : Finset W := Finset.univ.filter (fun v => c v = true)
  let F : Finset W := Finset.univ.filter (fun v => c v = false)
  have hsum_eq : ∑ v ∈ T, G.degree v = ∑ v ∈ F, G.degree v := by
    have hT : ∀ v ∈ T, G.degree v = ∑ w ∈ F, if G.Adj v w then 1 else 0 := by
      intro v hv
      have hcv : c v = true := (Finset.mem_filter.mp hv).2
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.sum_boole, Nat.cast_id]
      congr 1
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, F, Finset.mem_univ, true_and]
      constructor
      · intro hadj
        have hne : c v ≠ c w := hbip v w hadj
        exact ⟨by cases hcw : c w <;> simp_all, hadj⟩
      · exact fun h => h.2
    have hF : ∀ w ∈ F, G.degree w = ∑ v ∈ T, if G.Adj v w then 1 else 0 := by
      intro w hw
      have hcw : c w = false := (Finset.mem_filter.mp hw).2
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.sum_boole, Nat.cast_id]
      congr 1
      ext v
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, T, Finset.mem_univ, true_and]
      constructor
      · intro hadj
        have hne : c w ≠ c v := hbip w v hadj
        exact ⟨by cases hcv : c v <;> simp_all, G.symm.symm _ _ hadj⟩
      · exact fun h => G.symm.symm _ _ h.2
    calc ∑ v ∈ T, G.degree v
        = ∑ v ∈ T, ∑ w ∈ F, if G.Adj v w then 1 else 0 := Finset.sum_congr rfl hT
      _ = ∑ w ∈ F, ∑ v ∈ T, if G.Adj v w then 1 else 0 := Finset.sum_comm
      _ = ∑ w ∈ F, G.degree w := Finset.sum_congr rfl (fun w hw => (hF w hw).symm)
  have hT2 : ∑ v ∈ T, G.degree v = 2 * T.card := by
    rw [Finset.sum_congr rfl (fun v _ => hreg v), Finset.sum_const, smul_eq_mul, mul_comm]
  have hF2 : ∑ v ∈ F, G.degree v = 2 * F.card := by
    rw [Finset.sum_congr rfl (fun v _ => hreg v), Finset.sum_const, smul_eq_mul, mul_comm]
  have hdisj : Disjoint T F := by
    rw [Finset.disjoint_left]
    intro v hvT hvF
    have h1 := (Finset.mem_filter.mp hvT).2
    have h2 := (Finset.mem_filter.mp hvF).2
    simp [h1] at h2
  have hunion : T ∪ F = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, T, F, Finset.mem_univ, true_and, iff_true]
    cases c v <;> simp
  have hcard : T.card + F.card = Fintype.card W := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  omega

/-- Transport the at-most-one-`P₄` Henning–Yeo bound from `Fin n` to an arbitrary finite type `W`
for graphs with no low triple (where every low component has order `≤ 2 < 4` and
`hyChargedCount = 0`). -/
private lemma hy_bound_any {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj]
    (hHY : ∀ (n : ℕ) (K : SimpleGraph (Fin n)) [DecidableRel K.Adj],
      K.Connected → (∀ v : Fin n, 2 ≤ K.degree v) → (∃ v : Fin n, 3 ≤ K.degree v) →
      (∀ C₁ C₂ : (lowSubgraph K).ConnectedComponent,
        4 ≤ (lowCompVerts K C₁).card → 4 ≤ (lowCompVerts K C₂).card → C₁ = C₂) →
      2 * totalDominationNumber K ≤ n + hyChargedCount K)
    (hconn : G.Connected)
    (hmin : ∀ v : W, 2 ≤ G.degree v)
    (hmax : ∃ v : W, 3 ≤ G.degree v)
    (hno : ∀ v : W, G.degree v = 2 →
      ∀ u w : W, G.Adj v u → G.Adj v w → G.degree u = 2 → G.degree w = 2 → u = w) :
    2 * totalDominationNumber G ≤ Fintype.card W := by
  let n := Fintype.card W
  let e : W ≃ Fin n := Fintype.equivFin W
  let K : SimpleGraph (Fin n) :=
    { Adj := fun i j => G.Adj (e.symm i) (e.symm j)
      symm := ⟨fun _ _ h => G.symm.symm _ _ h⟩
      loopless := ⟨fun _ h => G.loopless.irrefl _ h⟩ }
  let _ : DecidableRel K.Adj := fun i j => inferInstanceAs (Decidable (G.Adj (e.symm i) (e.symm j)))
  let iso : G ≃g K :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        change G.Adj (e.symm (e a)) (e.symm (e b)) ↔ G.Adj a b
        simp }
  have hKconn : K.Connected := by
    have : Nonempty (Fin n) := ⟨e hconn.nonempty.some⟩
    refine ⟨fun i j => ?_⟩
    obtain ⟨w⟩ := hconn.preconnected (e.symm i) (e.symm j)
    have hreach : K.Reachable (iso (e.symm i)) (iso (e.symm j)) := ⟨w.map iso.toHom⟩
    simpa [iso] using hreach
  have hKmin : ∀ i : Fin n, 2 ≤ K.degree i := by
    intro i
    have hdeg := iso.symm.degree_eq i
    have h1 := hmin (iso.symm i)
    omega
  have hKmax : ∃ i : Fin n, 3 ≤ K.degree i := by
    obtain ⟨v, hv⟩ := hmax
    refine ⟨iso v, ?_⟩
    have hdeg := iso.degree_eq v
    omega
  have hKno : ∀ v : Fin n, K.degree v = 2 →
      ∀ u w : Fin n, K.Adj v u → K.Adj v w → K.degree u = 2 → K.degree w = 2 → u = w := by
    intro v hdv u w hvu hvw hdu hdw
    have hv' : G.degree (iso.symm v) = 2 := by rw [iso.symm.degree_eq v]; exact hdv
    have hu' : G.degree (iso.symm u) = 2 := by rw [iso.symm.degree_eq u]; exact hdu
    have hw' : G.degree (iso.symm w) = 2 := by rw [iso.symm.degree_eq w]; exact hdw
    have heq := hno (iso.symm v) hv' (iso.symm u) (iso.symm w) hvu hvw hu' hw'
    exact iso.symm.injective heq
  have hKle2 : ∀ C : (lowSubgraph K).ConnectedComponent, (lowCompVerts K C).card ≤ 2 :=
    lowCompVerts_card_le_two_of_no_low_triple hKno
  have hKone : ∀ C₁ C₂ : (lowSubgraph K).ConnectedComponent,
      4 ≤ (lowCompVerts K C₁).card → 4 ≤ (lowCompVerts K C₂).card → C₁ = C₂ :=
    fun C₁ _ h4 => absurd h4 (by have := hKle2 C₁; omega)
  have hbound := hHY n K hKconn hKmin hKmax hKone
  have hhy0 : hyChargedCount G = 0 := hyChargedCount_eq_zero_of_no_low_triple hno
  rw [← totalDominationNumber_iso iso, ← hyChargedCount_iso iso, hhy0, add_zero] at hbound
  exact hbound

/-- Number of edges of `G` between two subsets `A` and `B`. -/
private def crossEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) : ℕ :=
  ∑ a ∈ A, ((G.neighborFinset a) ∩ B).card

private lemma crossEdges_comm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    crossEdges G A B = crossEdges G B A := by
  have h1 : ∀ a : V, ((G.neighborFinset a) ∩ B).card = ∑ b ∈ B, if G.Adj a b then 1 else 0 := by
    intro a
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1; ext b; simp [Finset.mem_inter, SimpleGraph.mem_neighborFinset, and_comm]
  have h2 : ∀ b : V, ((G.neighborFinset b) ∩ A).card = ∑ a ∈ A, if G.Adj a b then 1 else 0 := by
    intro b
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1; ext a; simp [Finset.mem_inter, SimpleGraph.mem_neighborFinset, and_comm,
      SimpleGraph.adj_comm]
  unfold crossEdges
  calc ∑ a ∈ A, ((G.neighborFinset a) ∩ B).card
      = ∑ a ∈ A, ∑ b ∈ B, if G.Adj a b then 1 else 0 := Finset.sum_congr rfl fun a _ => h1 a
    _ = ∑ b ∈ B, ∑ a ∈ A, if G.Adj a b then 1 else 0 := Finset.sum_comm
    _ = ∑ b ∈ B, ((G.neighborFinset b) ∩ A).card := Finset.sum_congr rfl fun b _ => (h2 b).symm

private lemma crossEdges_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V}
    (h : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) :
    crossEdges G A B = 0 := by
  unfold crossEdges
  refine Finset.sum_eq_zero fun a ha => ?_
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro b hb
  rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hb
  exact h a ha b hb.2 hb.1

private lemma crossEdges_union_right {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B C : Finset V) (hdisj : Disjoint B C) :
    crossEdges G A (B ∪ C) = crossEdges G A B + crossEdges G A C := by
  unfold crossEdges
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.inter_union_distrib_left]
  exact Finset.card_union_of_disjoint
    (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj)

private lemma crossEdges_union_left {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B C : Finset V) (hdisj : Disjoint A B) :
    crossEdges G (A ∪ B) C = crossEdges G A C + crossEdges G B C := by
  unfold crossEdges
  exact Finset.sum_union hdisj

private lemma edgeCountIn_union_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V} (hdisj : Disjoint A B) :
    edgeCountIn G (A ∪ B) = edgeCountIn G A + edgeCountIn G B + crossEdges G A B := by
  have hAB := two_mul_edgeCountIn G (A ∪ B)
  have hA := two_mul_edgeCountIn G A
  have hB := two_mul_edgeCountIn G B
  have hsplit : ∀ u : V, ((G.neighborFinset u) ∩ (A ∪ B)).card =
      ((G.neighborFinset u) ∩ A).card + ((G.neighborFinset u) ∩ B).card := by
    intro u
    rw [Finset.inter_union_distrib_left]
    exact Finset.card_union_of_disjoint
      (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj)
  rw [Finset.sum_union hdisj] at hAB
  rw [Finset.sum_congr rfl (fun u _ => hsplit u), Finset.sum_add_distrib] at hAB
  rw [Finset.sum_congr rfl (fun u _ => hsplit u), Finset.sum_add_distrib] at hAB
  have hcomm := crossEdges_comm G A B
  unfold crossEdges at hcomm ⊢
  omega

/-- The switch loss of flipping subset `U` in cut `c`. -/
private def switchLoss {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (c : V → Bool) (U : Finset V) : ℤ :=
  (∑ x ∈ U, switchSlack H c x) -
    2 * (edgeCountIn (crossingGraph H c) U : ℤ) +
    2 * (edgeCountIn (noncrossingGraph H c) U : ℤ)

private lemma switchLoss_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {c : V → Bool}
    (hmax : IsMaxCut H c) (U : Finset V) :
    0 ≤ switchLoss H c U :=
  isMaxCut_switchLoss_nonneg hmax U

private lemma isMaxCut_of_switchLoss_le_zero {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {c : V → Bool}
    (hmax : IsMaxCut H c) {U : Finset V} (hle : switchLoss H c U ≤ 0) :
    IsMaxCut H (switchCut c U) := by
  have hge := switchLoss_nonneg hmax U
  exact isMaxCut_switchCut_of_loss_eq_zero hmax (by unfold switchLoss at hle hge; omega)

private lemma switchLoss_singleton {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (c : V → Bool) (x : V) :
    switchLoss H c {x} = switchSlack H c x := by
  unfold switchLoss
  simp [edgeCountIn_singleton]

private lemma switchLoss_union_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (c : V → Bool) {A B : Finset V}
    (hdisj : Disjoint A B) :
    switchLoss H c (A ∪ B) =
      switchLoss H c A + switchLoss H c B -
      2 * (crossEdges (crossingGraph H c) A B : ℤ) +
      2 * (crossEdges (noncrossingGraph H c) A B : ℤ) := by
  unfold switchLoss
  rw [Finset.sum_union hdisj,
    edgeCountIn_union_disjoint (crossingGraph H c) hdisj,
    edgeCountIn_union_disjoint (noncrossingGraph H c) hdisj]
  push_cast
  ring

private lemma subcubic_of_deg23 {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj]
    (hdeg : ∀ x : V, H.degree x = 2 ∨ H.degree x = 3) :
    ∀ x : V, H.degree x ≤ 3 := fun x => by rcases hdeg x with h | h <;> omega

private lemma noncrossing_deg_eq_zero_of_crossing_deg_three {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {c : V → Bool}
    (hdeg : ∀ x : V, H.degree x = 2 ∨ H.degree x = 3)
    {v : V} (hvF : (crossingGraph H c).degree v = 3) :
    H.degree v = 3 ∧ (noncrossingGraph H c).degree v = 0 := by
  have hsum := degree_crossing_add_noncrossing H c v
  rcases hdeg v with h2 | h3 <;> omega

private lemma not_noncrossing_adj_of_deg_zero {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {c : V → Bool}
    {v : V} (hv : (noncrossingGraph H c).degree v = 0) (w : V) :
    ¬ (noncrossingGraph H c).Adj v w := by
  intro hadj
  have hpos : 0 < (noncrossingGraph H c).degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨w, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj⟩
  omega

/-- If `v ∉ U` and `v` has no `H`-neighbor in `U`, switching `U` preserves `v`'s crossing
neighborhood and crossing degree. -/
private lemma switchCut_neighborFinset_unchanged {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (c : V → Bool) (U : Finset V) {v : V}
    (hv : v ∉ U) (hno : ∀ u ∈ U, ¬ H.Adj v u) :
    (crossingGraph H (switchCut c U)).neighborFinset v = (crossingGraph H c).neighborFinset v ∧
    (crossingGraph H (switchCut c U)).degree v = (crossingGraph H c).degree v := by
  have hset : (crossingGraph H (switchCut c U)).neighborFinset v =
      (crossingGraph H c).neighborFinset v := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, crossingGraph_adj, switchCut, hv, ↓reduceIte]
    constructor
    · rintro ⟨hvw, hne⟩
      have hw : w ∉ U := fun hw => hno w hw hvw
      simp only [hw, ↓reduceIte] at hne
      exact ⟨hvw, hne⟩
    · rintro ⟨hvw, hne⟩
      have hw : w ∉ U := fun hw => hno w hw hvw
      simp only [hw, ↓reduceIte]
      exact ⟨hvw, hne⟩
  refine ⟨hset, ?_⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree, hset]

/-- If `v ∈ U` and all `H`-neighbors of `v` lie in `U`, switching `U` preserves `v`'s crossing
neighborhood and crossing degree. -/
private lemma switchCut_neighborFinset_inside {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (c : V → Bool) (U : Finset V) {v : V}
    (hv : v ∈ U) (hall : ∀ w : V, H.Adj v w → w ∈ U) :
    (crossingGraph H (switchCut c U)).neighborFinset v = (crossingGraph H c).neighborFinset v ∧
    (crossingGraph H (switchCut c U)).degree v = (crossingGraph H c).degree v := by
  have hset : (crossingGraph H (switchCut c U)).neighborFinset v =
      (crossingGraph H c).neighborFinset v := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, crossingGraph_adj, switchCut, hv, ↓reduceIte]
    constructor
    · rintro ⟨hvw, hne⟩
      have hw : w ∈ U := hall w hvw
      simp only [hw, ↓reduceIte] at hne
      exact ⟨hvw, fun heq => hne (by rw [heq])⟩
    · rintro ⟨hvw, hne⟩
      have hw : w ∈ U := hall w hvw
      simp only [hw, ↓reduceIte]
      exact ⟨hvw, bool_not_ne_not_of_ne hne⟩
  refine ⟨hset, ?_⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree, hset]

/-! ## 3. Case `μ = 0`: `no_endport_mu0` -/

/-- If a leaf-free maximum cut `c` of `H` has no endport triple and no middle triple, then
`ι₁(H) ≤ k - 1`. -/
theorem no_endport_mu0 {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ}
    (hHY : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Connected → (∀ v : Fin n, 2 ≤ G.degree v) → (∃ v : Fin n, 3 ≤ G.degree v) →
      (∀ C₁ C₂ : (lowSubgraph G).ConnectedComponent,
        4 ≤ (lowCompVerts G C₁).card → 4 ≤ (lowCompVerts G C₂).card → C₁ = C₂) →
      2 * totalDominationNumber G ≤ n + hyChargedCount G)
    (hcard : Fintype.card V = 4 * k - 1)
    (hconn : H.Connected)
    (htf : H.CliqueFree 3)
    (hdeg : ∀ x : V, H.degree x = 2 ∨ H.degree x = 3)
    (hports : ∀ p q : V, H.degree p = 2 → H.degree q = 2 → ¬ H.Adj p q)
    (hnoleaf : ∀ c' : V → Bool, IsMaxCut H c' → ∀ x : V, 2 ≤ (crossingGraph H c').degree x)
    {c : V → Bool} (hmax : IsMaxCut H c)
    (hnoend : ¬ hasEndport H c) (hmu0 : middleCount H c = 0) :
    k12IsolationNumber H ≤ k - 1 := by
  let F := crossingGraph H c
  have hFconn : F.Connected := (maxCut_connected_iff hmax).mp hconn
  have hFmin : ∀ v : V, 2 ≤ F.degree v := hnoleaf c hmax
  have hk1 : 1 ≤ k := by
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hconn.nonempty
    omega
  have hodd : Fintype.card V % 2 = 1 := by omega
  have hFmax : ∃ v : V, 3 ≤ F.degree v :=
    exists_deg_ge_three_of_bipartite_odd (fun _ _ h => h.2) hodd hFmin
  have hno_triple : ∀ v : V, F.degree v = 2 →
      ∀ u w : V, F.Adj v u → F.Adj v w → F.degree u = 2 → F.degree w = 2 → u = w := by
    intro v hdv u w hvu hvw hdu hdw
    by_contra hne
    rcases maxCut_noleaf_triple_type htf hdeg hports hnoleaf hmax hne (F.symm.symm _ _ hvu) hvw
        hdu hdv hdw with ⟨hu3, hv2, hw3⟩ | ⟨hu2, hv3, hw2⟩
    · have hmid : hasMiddleAt H c v :=
        ⟨u, w, hne, hv2, hu3, hw3, hdu, hdv, hdw, F.symm.symm _ _ hvu, hvw⟩
      have hpos : 0 < middleCount H c :=
        Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hmid⟩⟩
      omega
    · exact hnoend ⟨u, v, w, hne, hu2, hv3, hw2, hdu, hdv, hdw, F.symm.symm _ _ hvu, hvw⟩
  have hbound := hy_bound_any hHY hFconn hFmin hFmax hno_triple
  rw [hcard] at hbound
  obtain ⟨D, hDcard, hD⟩ := exists_totalDominationNumber_card_eq (hasNoIsolated_of_two_le_degree hFmin)
  have hiso := two_mul_k12IsolationNumber_le_of_tds (subcubic_of_deg23 hdeg) hmax hD
  omega

/-! ## 4. Middle Block Structure and Lemma `lem:disjoint-ext` -/

/-- Complete structural data for a middle triple `x - r - y` in a leaf-free maximum cut `c`,
with exterior high crossing neighbors `a, b` and noncrossing mates `mx, my`. -/
private structure MiddleData {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (c : V → Bool) where
  r : V
  x : V
  y : V
  a : V
  b : V
  mx : V
  my : V
  hxy : x ≠ y
  hr2 : H.degree r = 2
  hx3 : H.degree x = 3
  hy3 : H.degree y = 3
  hdx : (crossingGraph H c).degree x = 2
  hdr : (crossingGraph H c).degree r = 2
  hdy : (crossingGraph H c).degree y = 2
  hxr : (crossingGraph H c).Adj x r
  hry : (crossingGraph H c).Adj r y
  hxa : (crossingGraph H c).Adj x a
  hyb : (crossingGraph H c).Adj y b
  har : a ≠ r
  hbr : b ≠ r
  hab : a ≠ b
  haH : H.degree a = 3
  hbH : H.degree b = 3
  haF : (crossingGraph H c).degree a = 3
  hbF : (crossingGraph H c).degree b = 3
  hxmx : (noncrossingGraph H c).Adj x mx
  hymy : (noncrossingGraph H c).Adj y my
  hmxH : H.degree mx = 3
  hmyH : H.degree my = 3
  hmxF : (crossingGraph H c).degree mx = 2
  hmyF : (crossingGraph H c).degree my = 2
  hmxmy : mx ≠ my

namespace MiddleData

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {H : SimpleGraph V} [DecidableRel H.Adj] {c : V → Bool}

private def block (m : MiddleData H c) : Finset V := {m.x, m.r, m.y, m.a, m.b}

private def triple (m : MiddleData H c) : Finset V := {m.x, m.r, m.y}

private lemma cx_eq_cy (m : MiddleData H c) : c m.x = c m.y :=
  bool_eq_of_ne m.hxr.2.symm m.hry.2

private lemma ca_eq_cr (m : MiddleData H c) : c m.a = c m.r :=
  bool_eq_of_ne m.hxa.2 m.hxr.2

private lemma cb_eq_cr (m : MiddleData H c) : c m.b = c m.r :=
  bool_eq_of_ne m.hyb.2 m.hry.2.symm

private lemma cmx_eq_cx (m : MiddleData H c) : c m.mx = c m.x := m.hxmx.2.symm
private lemma cmy_eq_cx (m : MiddleData H c) : c m.my = c m.x := m.hymy.2.symm.trans m.cx_eq_cy.symm

private lemma hxr_ne (m : MiddleData H c) : m.x ≠ m.r := (crossingGraph H c).ne_of_adj m.hxr
private lemma hry_ne (m : MiddleData H c) : m.r ≠ m.y := (crossingGraph H c).ne_of_adj m.hry
private lemma hxa_ne (m : MiddleData H c) : m.x ≠ m.a := (crossingGraph H c).ne_of_adj m.hxa
private lemma hxb_ne (m : MiddleData H c) : m.x ≠ m.b := fun h => m.hxr.2 (by rw [h, m.cb_eq_cr])
private lemma hya_ne (m : MiddleData H c) : m.y ≠ m.a := fun h => m.hry.2 (by rw [h, m.ca_eq_cr])
private lemma hyb_ne (m : MiddleData H c) : m.y ≠ m.b := (crossingGraph H c).ne_of_adj m.hyb

private lemma nr_zero (m : MiddleData H c) : (noncrossingGraph H c).degree m.r = 0 := by
  have := degree_crossing_add_noncrossing H c m.r; have := m.hr2; have := m.hdr; omega

private lemma na_zero (m : MiddleData H c) : (noncrossingGraph H c).degree m.a = 0 := by
  have := degree_crossing_add_noncrossing H c m.a; have := m.haH; have := m.haF; omega

private lemma nb_zero (m : MiddleData H c) : (noncrossingGraph H c).degree m.b = 0 := by
  have := degree_crossing_add_noncrossing H c m.b; have := m.hbH; have := m.hbF; omega

private lemma nx_one (m : MiddleData H c) : (noncrossingGraph H c).degree m.x = 1 := by
  have := degree_crossing_add_noncrossing H c m.x; have := m.hx3; have := m.hdx; omega

private lemma ny_one (m : MiddleData H c) : (noncrossingGraph H c).degree m.y = 1 := by
  have := degree_crossing_add_noncrossing H c m.y; have := m.hy3; have := m.hdy; omega

private lemma nmx_one (m : MiddleData H c) : (noncrossingGraph H c).degree m.mx = 1 := by
  have := degree_crossing_add_noncrossing H c m.mx; have := m.hmxH; have := m.hmxF; omega

private lemma nmy_one (m : MiddleData H c) : (noncrossingGraph H c).degree m.my = 1 := by
  have := degree_crossing_add_noncrossing H c m.my; have := m.hmyH; have := m.hmyF; omega

private lemma neighborFinset_F_r (m : MiddleData H c) :
    (crossingGraph H c).neighborFinset m.r = {m.x, m.y} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rw [SimpleGraph.mem_neighborFinset]
    rcases hw with rfl | rfl
    · exact (crossingGraph H c).symm.symm _ _ m.hxr
    · exact m.hry
  · rw [Finset.card_pair m.hxy, SimpleGraph.card_neighborFinset_eq_degree, m.hdr]

private lemma neighborFinset_H_r (m : MiddleData H c) :
    H.neighborFinset m.r = {m.x, m.y} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rw [SimpleGraph.mem_neighborFinset]
    rcases hw with rfl | rfl
    · exact H.symm.symm _ _ m.hxr.1
    · exact m.hry.1
  · rw [Finset.card_pair m.hxy, SimpleGraph.card_neighborFinset_eq_degree, m.hr2]

private lemma neighborFinset_F_x (m : MiddleData H c) :
    (crossingGraph H c).neighborFinset m.x = {m.r, m.a} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rw [SimpleGraph.mem_neighborFinset]
    rcases hw with rfl | rfl
    · exact m.hxr
    · exact m.hxa
  · rw [Finset.card_pair m.har.symm, SimpleGraph.card_neighborFinset_eq_degree, m.hdx]

private lemma neighborFinset_F_y (m : MiddleData H c) :
    (crossingGraph H c).neighborFinset m.y = {m.r, m.b} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rw [SimpleGraph.mem_neighborFinset]
    rcases hw with rfl | rfl
    · exact (crossingGraph H c).symm.symm _ _ m.hry
    · exact m.hyb
  · rw [Finset.card_pair m.hbr.symm, SimpleGraph.card_neighborFinset_eq_degree, m.hdy]

private lemma neighborFinset_N_x (m : MiddleData H c) :
    (noncrossingGraph H c).neighborFinset m.x = {m.mx} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro w hw
    rw [Finset.mem_singleton] at hw; subst hw
    exact (SimpleGraph.mem_neighborFinset _ _ _).mpr m.hxmx
  · rw [Finset.card_singleton, SimpleGraph.card_neighborFinset_eq_degree, m.nx_one]

private lemma neighborFinset_N_y (m : MiddleData H c) :
    (noncrossingGraph H c).neighborFinset m.y = {m.my} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro w hw
    rw [Finset.mem_singleton] at hw; subst hw
    exact (SimpleGraph.mem_neighborFinset _ _ _).mpr m.hymy
  · rw [Finset.card_singleton, SimpleGraph.card_neighborFinset_eq_degree, m.ny_one]

private lemma neighborFinset_H_x (m : MiddleData H c) :
    H.neighborFinset m.x = {m.r, m.a, m.mx} := by
  rw [← neighborFinset_crossing_union_noncrossing H c m.x,
    m.neighborFinset_F_x, m.neighborFinset_N_x]
  ext w; simp

private lemma neighborFinset_H_y (m : MiddleData H c) :
    H.neighborFinset m.y = {m.r, m.b, m.my} := by
  rw [← neighborFinset_crossing_union_noncrossing H c m.y,
    m.neighborFinset_F_y, m.neighborFinset_N_y]
  ext w; simp

private lemma mx_not_mem_block (m : MiddleData H c) (htf : H.CliqueFree 3) :
    m.mx ∉ m.block := by
  simp only [block, Finset.mem_insert, Finset.mem_singleton, not_or]
  refine ⟨((noncrossingGraph H c).ne_of_adj m.hxmx).symm,
    fun h => m.hxr.2 (by rw [← m.cmx_eq_cx, h]),
    fun h => not_adj_of_cliqueFree_three htf m.hxr.1 m.hry.1 (h ▸ m.hxmx.1),
    fun h => m.hxa.2 (by rw [← m.cmx_eq_cx, h]),
    fun h => m.hxr.2 (by rw [← m.cb_eq_cr, ← h, m.cmx_eq_cx])⟩

private lemma my_not_mem_block (m : MiddleData H c) (htf : H.CliqueFree 3) :
    m.my ∉ m.block := by
  simp only [block, Finset.mem_insert, Finset.mem_singleton, not_or]
  refine ⟨fun h => not_adj_of_cliqueFree_three htf m.hxr.1 m.hry.1 (H.symm.symm _ _ (h ▸ m.hymy.1)),
    fun h => m.hry.2 (by rw [← h, m.cmy_eq_cx, m.cx_eq_cy]),
    ((noncrossingGraph H c).ne_of_adj m.hymy).symm,
    fun h => m.hxa.2 (by rw [← m.cmy_eq_cx, h]),
    fun h => m.hyb.2 (by rw [← h, m.cmy_eq_cx, m.cx_eq_cy])⟩

private lemma block_card (m : MiddleData H c) : m.block.card = 5 := by
  unfold block
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [m.hab]
  · simp [m.hya_ne, m.hyb_ne]
  · simp [m.hry_ne, m.har.symm, m.hbr.symm]
  · simp [m.hxr_ne, m.hxy, m.hxa_ne, m.hxb_ne]

private lemma triple_switchLoss (m : MiddleData H c) (htf : H.CliqueFree 3) :
    switchLoss H c m.triple = 0 := by
  unfold switchLoss triple
  have hnotxy : ¬ H.Adj m.x m.y := not_adj_of_cliqueFree_three htf m.hxr.1 m.hry.1
  have hmx_not : m.x ∉ ({m.r, m.y} : Finset V) := by simp [m.hxr_ne, m.hxy]
  have hsl : ∑ v ∈ ({m.x, m.r, m.y} : Finset V), switchSlack H c v = 4 := by
    rw [Finset.sum_insert hmx_not, Finset.sum_pair m.hry_ne]
    unfold switchSlack
    have := m.nx_one; have := m.nr_zero; have := m.ny_one
    have := m.hdx; have := m.hdr; have := m.hdy
    omega
  have hF : edgeCountIn (crossingGraph H c) ({m.x, m.r, m.y} : Finset V) = 2 := by
    have h2 := two_mul_edgeCountIn (crossingGraph H c) ({m.x, m.r, m.y} : Finset V)
    rw [Finset.sum_insert hmx_not, Finset.sum_pair m.hry_ne] at h2
    have hxI : (crossingGraph H c).neighborFinset m.x ∩ {m.x, m.r, m.y} = {m.r} := by
      rw [m.neighborFinset_F_x]
      ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, h⟩
        · rfl
        · rcases h with h | h | h
          · exact (m.hxa_ne.symm h).elim
          · exact (m.har h).elim
          · exact (m.hya_ne.symm h).elim
      · rintro rfl; exact ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
    have hrI : (crossingGraph H c).neighborFinset m.r ∩ {m.x, m.r, m.y} = {m.x, m.y} := by
      rw [m.neighborFinset_F_r]
      ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hyI : (crossingGraph H c).neighborFinset m.y ∩ {m.x, m.r, m.y} = {m.r} := by
      rw [m.neighborFinset_F_y]
      ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, h⟩
        · rfl
        · rcases h with h | h | h
          · exact (m.hxb_ne.symm h).elim
          · exact (m.hbr h).elim
          · exact (m.hyb_ne.symm h).elim
      · rintro rfl; exact ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
    rw [hxI, hrI, hyI, Finset.card_singleton, Finset.card_pair m.hxy] at h2
    omega
  have hN : edgeCountIn (noncrossingGraph H c) ({m.x, m.r, m.y} : Finset V) = 0 := by
    apply edgeCountIn_eq_zero_of_indep
    intro u hu v hv hadj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact (noncrossingGraph H c).loopless.irrefl _ hadj
    · exact m.hxr.2 hadj.2
    · exact hnotxy hadj.1
    · exact m.hxr.2 hadj.2.symm
    · exact (noncrossingGraph H c).loopless.irrefl _ hadj
    · exact m.hry.2 hadj.2
    · exact hnotxy (H.symm.symm _ _ hadj.1)
    · exact m.hry.2 hadj.2.symm
    · exact (noncrossingGraph H c).loopless.irrefl _ hadj
  rw [hsl, hF, hN]; norm_num

private lemma block_switchLoss (m : MiddleData H c) (htf : H.CliqueFree 3) :
    switchLoss H c m.block = 2 := by
  have hdisj : Disjoint m.triple ({m.a, m.b} : Finset V) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [triple, Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
    rcases hv1 with rfl | rfl | rfl <;> rcases hv2 with h | h
    · exact m.hxa_ne h
    · exact m.hxb_ne h
    · exact m.har h.symm
    · exact m.hbr h.symm
    · exact m.hya_ne h
    · exact m.hyb_ne h
  have hbu : m.block = m.triple ∪ {m.a, m.b} := by
    ext v; simp only [block, triple, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  rw [hbu, switchLoss_union_disjoint H c hdisj, m.triple_switchLoss htf]
  have hab_loss : switchLoss H c ({m.a, m.b} : Finset V) = 6 := by
    unfold switchLoss
    rw [Finset.sum_pair m.hab, edgeCountIn_pair (crossingGraph H c) m.hab,
      edgeCountIn_pair (noncrossingGraph H c) m.hab]
    have hnotF : ¬ (crossingGraph H c).Adj m.a m.b := fun h => h.2 (m.ca_eq_cr.trans m.cb_eq_cr.symm)
    have hnotN : ¬ (noncrossingGraph H c).Adj m.a m.b :=
      not_noncrossing_adj_of_deg_zero m.na_zero m.b
    rw [if_neg hnotF, if_neg hnotN]
    unfold switchSlack
    have := m.haF; have := m.hbF; have := m.na_zero; have := m.nb_zero
    omega
  have hcrossF : crossEdges (crossingGraph H c) m.triple ({m.a, m.b} : Finset V) = 2 := by
    unfold crossEdges triple
    have hmx_not : m.x ∉ ({m.r, m.y} : Finset V) := by simp [m.hxr_ne, m.hxy]
    rw [Finset.sum_insert hmx_not, Finset.sum_pair m.hry_ne]
    have hxI : (crossingGraph H c).neighborFinset m.x ∩ {m.a, m.b} = {m.a} := by
      rw [m.neighborFinset_F_x]
      ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, h⟩
        · rcases h with h | h
          · exact (m.har h.symm).elim
          · exact (m.hbr h.symm).elim
        · rfl
      · rintro rfl; exact ⟨Or.inr rfl, Or.inl rfl⟩
    have hrI : (crossingGraph H c).neighborFinset m.r ∩ {m.a, m.b} = ∅ := by
      rw [m.neighborFinset_F_r, Finset.eq_empty_iff_forall_notMem]
      intro z hz
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz.1 with rfl | rfl <;> rcases hz.2 with h | h
      · exact m.hxa_ne h
      · exact m.hxb_ne h
      · exact m.hya_ne h
      · exact m.hyb_ne h
    have hyI : (crossingGraph H c).neighborFinset m.y ∩ {m.a, m.b} = {m.b} := by
      rw [m.neighborFinset_F_y]
      ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, h⟩
        · rcases h with h | h
          · exact (m.har h.symm).elim
          · exact (m.hbr h.symm).elim
        · rfl
      · rintro rfl; exact ⟨Or.inr rfl, Or.inr rfl⟩
    rw [hxI, hrI, hyI]; simp
  have hcrossN : crossEdges (noncrossingGraph H c) m.triple ({m.a, m.b} : Finset V) = 0 := by
    apply crossEdges_eq_zero
    intro u _ v hv hadj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact not_noncrossing_adj_of_deg_zero m.na_zero u ((noncrossingGraph H c).symm.symm _ _ hadj)
    · exact not_noncrossing_adj_of_deg_zero m.nb_zero u ((noncrossingGraph H c).symm.symm _ _ hadj)
  rw [hab_loss, hcrossF, hcrossN]
  norm_num

/-- Construct `MiddleData` from `hasMiddleAt H c r`. -/
private lemma exists_ofHasMiddleAt
    (htf : H.CliqueFree 3)
    (hdeg : ∀ x : V, H.degree x = 2 ∨ H.degree x = 3)
    (hnoleaf : ∀ c' : V → Bool, IsMaxCut H c' → ∀ x : V, 2 ≤ (crossingGraph H c').degree x)
    (hports : ∀ p q : V, H.degree p = 2 → H.degree q = 2 → ¬ H.Adj p q)
    (hmax : IsMaxCut H c)
    {r : V} (hmid : hasMiddleAt H c r) : ∃ m : MiddleData H c, m.r = r := by
  obtain ⟨x, y, hxy, hr2, hx3, hy3, hdx, hdr, hdy, hxr, hry⟩ := hmid
  have hgt_x : 1 < ((crossingGraph H c).neighborFinset x).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdx]; omega
  obtain ⟨a, ha_mem, har⟩ := Finset.exists_mem_ne hgt_x r
  have hxa : (crossingGraph H c).Adj x a := (SimpleGraph.mem_neighborFinset _ _ _).mp ha_mem
  have hgt_y : 1 < ((crossingGraph H c).neighborFinset y).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdy]; omega
  obtain ⟨b, hb_mem, hbr⟩ := Finset.exists_mem_ne hgt_y r
  have hyb : (crossingGraph H c).Adj y b := (SimpleGraph.mem_neighborFinset _ _ _).mp hb_mem
  have hca_cr : c a = c r := bool_eq_of_ne hxa.2 hxr.2
  have hcb_cr : c b = c r := bool_eq_of_ne hyb.2 hry.2.symm
  have haF : (crossingGraph H c).degree a = 3 := by
    have hge := hnoleaf c hmax a
    have hle : (crossingGraph H c).degree a ≤ 3 := by
      have := degree_crossing_add_noncrossing H c a
      have := subcubic_of_deg23 hdeg a
      omega
    by_contra hne
    have hda : (crossingGraph H c).degree a = 2 := by omega
    have hay : a ≠ y := fun h => hry.2 (by rw [← h, hca_cr])
    exact maxCut_noleaf_no_four_path htf hdeg hports hnoleaf hmax har hay hxy
      ((crossingGraph H c).symm.symm _ _ hxa) hxr hry hda hdx hdr hdy
  have hbF : (crossingGraph H c).degree b = 3 := by
    have hge := hnoleaf c hmax b
    have hle : (crossingGraph H c).degree b ≤ 3 := by
      have := degree_crossing_add_noncrossing H c b
      have := subcubic_of_deg23 hdeg b
      omega
    by_contra hne
    have hdb : (crossingGraph H c).degree b = 2 := by omega
    have hbx : b ≠ x := fun h => hxr.2 (by rw [← h, hcb_cr])
    exact maxCut_noleaf_no_four_path htf hdeg hports hnoleaf hmax hbr hbx hxy.symm
      ((crossingGraph H c).symm.symm _ _ hyb) ((crossingGraph H c).symm.symm _ _ hry)
      ((crossingGraph H c).symm.symm _ _ hxr) hdb hdy hdr hdx
  obtain ⟨haH, haN⟩ := noncrossing_deg_eq_zero_of_crossing_deg_three hdeg haF
  obtain ⟨hbH, hbN⟩ := noncrossing_deg_eq_zero_of_crossing_deg_three hdeg hbF
  have hab : a ≠ b := by
    intro heq
    subst heq
    let U : Finset V := {x, r, y, a}
    have hxr_ne : x ≠ r := (crossingGraph H c).ne_of_adj hxr
    have hry_ne : r ≠ y := (crossingGraph H c).ne_of_adj hry
    have hxa_ne : x ≠ a := (crossingGraph H c).ne_of_adj hxa
    have hya_ne : y ≠ a := (crossingGraph H c).ne_of_adj hyb
    have hmx_not : x ∉ ({r, y, a} : Finset V) := by simp [hxr_ne, hxy, hxa_ne]
    have hmr_not : r ∉ ({y, a} : Finset V) := by simp [hry_ne, har.symm]
    have hsum_sl : ∑ v ∈ U, switchSlack H c v = 7 := by
      rw [Finset.sum_insert hmx_not, Finset.sum_insert hmr_not, Finset.sum_pair hya_ne]
      have hxN := degree_crossing_add_noncrossing H c x
      have hrN := degree_crossing_add_noncrossing H c r
      have hyN := degree_crossing_add_noncrossing H c y
      unfold switchSlack
      omega
    have hF_ge : 4 ≤ edgeCountIn (crossingGraph H c) U := by
      have h2 := two_mul_edgeCountIn (crossingGraph H c) U
      rw [Finset.sum_insert hmx_not, Finset.sum_insert hmr_not, Finset.sum_pair hya_ne] at h2
      have hc_x : 2 ≤ ((crossingGraph H c).neighborFinset x ∩ U).card := by
        have hsub : ({r, a} : Finset V) ⊆ (crossingGraph H c).neighborFinset x ∩ U := by
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
          rcases hw with rfl | rfl
          · exact ⟨hxr, by simp [U]⟩
          · exact ⟨hxa, by simp [U]⟩
        calc 2 = ({r, a} : Finset V).card := (Finset.card_pair har.symm).symm
          _ ≤ _ := Finset.card_le_card hsub
      have hc_r : 2 ≤ ((crossingGraph H c).neighborFinset r ∩ U).card := by
        have hsub : ({x, y} : Finset V) ⊆ (crossingGraph H c).neighborFinset r ∩ U := by
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
          rcases hw with rfl | rfl
          · exact ⟨(crossingGraph H c).symm.symm _ _ hxr, by simp [U]⟩
          · exact ⟨hry, by simp [U]⟩
        calc 2 = ({x, y} : Finset V).card := (Finset.card_pair hxy).symm
          _ ≤ _ := Finset.card_le_card hsub
      have hc_y : 2 ≤ ((crossingGraph H c).neighborFinset y ∩ U).card := by
        have hsub : ({r, a} : Finset V) ⊆ (crossingGraph H c).neighborFinset y ∩ U := by
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
          rcases hw with rfl | rfl
          · exact ⟨(crossingGraph H c).symm.symm _ _ hry, by simp [U]⟩
          · exact ⟨hyb, by simp [U]⟩
        calc 2 = ({r, a} : Finset V).card := (Finset.card_pair har.symm).symm
          _ ≤ _ := Finset.card_le_card hsub
      have hc_a : 2 ≤ ((crossingGraph H c).neighborFinset a ∩ U).card := by
        have hsub : ({x, y} : Finset V) ⊆ (crossingGraph H c).neighborFinset a ∩ U := by
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
          rcases hw with rfl | rfl
          · exact ⟨(crossingGraph H c).symm.symm _ _ hxa, by simp [U]⟩
          · exact ⟨(crossingGraph H c).symm.symm _ _ hyb, by simp [U]⟩
        calc 2 = ({x, y} : Finset V).card := (Finset.card_pair hxy).symm
          _ ≤ _ := Finset.card_le_card hsub
      omega
    have hN0 : edgeCountIn (noncrossingGraph H c) U = 0 := by
      apply edgeCountIn_eq_zero_of_indep
      have hrN : (noncrossingGraph H c).degree r = 0 := by
        have := degree_crossing_add_noncrossing H c r; omega
      have hnotxy : ¬ H.Adj x y := not_adj_of_cliqueFree_three htf hxr.1 hry.1
      intro u hu v hv hadj
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
      · exact (noncrossingGraph H c).loopless.irrefl _ hadj
      · exact hxr.2 hadj.2
      · exact hnotxy hadj.1
      · exact hxa.2 hadj.2
      · exact hxr.2 hadj.2.symm
      · exact not_noncrossing_adj_of_deg_zero hrN _ hadj
      · exact hry.2 hadj.2
      · exact not_noncrossing_adj_of_deg_zero hrN _ hadj
      · exact hnotxy (H.symm.symm _ _ hadj.1)
      · exact hry.2 hadj.2.symm
      · exact (noncrossingGraph H c).loopless.irrefl _ hadj
      · exact hyb.2 hadj.2
      · exact hxa.2 hadj.2.symm
      · exact not_noncrossing_adj_of_deg_zero haN _ hadj
      · exact hyb.2 hadj.2.symm
      · exact not_noncrossing_adj_of_deg_zero haN _ hadj
    have hloss := isMaxCut_switchLoss_nonneg hmax U
    rw [hsum_sl, hN0] at hloss
    omega
  have hpos_mx : 0 < ((noncrossingGraph H c).neighborFinset x).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    have := degree_crossing_add_noncrossing H c x; omega
  obtain ⟨mx, hmx_mem⟩ := Finset.card_pos.mp hpos_mx
  have hxmx : (noncrossingGraph H c).Adj x mx := (SimpleGraph.mem_neighborFinset _ _ _).mp hmx_mem
  have hpos_my : 0 < ((noncrossingGraph H c).neighborFinset y).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    have := degree_crossing_add_noncrossing H c y; omega
  obtain ⟨my, hmy_mem⟩ := Finset.card_pos.mp hpos_my
  have hymy : (noncrossingGraph H c).Adj y my := (SimpleGraph.mem_neighborFinset _ _ _).mp hmy_mem
  have hmate_deg : ∀ u mv : V, (noncrossingGraph H c).Adj u mv →
      H.degree mv = 3 ∧ (crossingGraph H c).degree mv = 2 := by
    intro u mv hum
    have hmNpos : 1 ≤ (noncrossingGraph H c).degree mv := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨u, (SimpleGraph.mem_neighborFinset _ _ _).mpr
        ((noncrossingGraph H c).symm.symm _ _ hum)⟩
    have hmNle := maxCut_noncrossing_deg_le_one (subcubic_of_deg23 hdeg) hmax mv
    have hmFge := hnoleaf c hmax mv
    have hsum := degree_crossing_add_noncrossing H c mv
    rcases hdeg mv with h2 | h3 <;> omega
  obtain ⟨hmxH, hmxF⟩ := hmate_deg x mx hxmx
  obtain ⟨hmyH, hmyF⟩ := hmate_deg y my hymy
  have hmxmy : mx ≠ my := by
    intro heq
    subst heq
    exact hxy (maxCut_noncrossing_matching (subcubic_of_deg23 hdeg) hmax
      ((noncrossingGraph H c).symm.symm _ _ hxmx) ((noncrossingGraph H c).symm.symm _ _ hymy))
  exact ⟨MiddleData.mk r x y a b mx my
      hxy hr2 hx3 hy3 hdx hdr hdy hxr hry
      hxa hyb har hbr hab haH hbH haF hbF
      hxmx hymy hmxH hmyH hmxF hmyF hmxmy, rfl⟩

/-- Switching a middle triple `{x, r, y}` gives a maximum cut and updates neighborhoods
explicitly: `r, x, y` remain a middle with new exterior neighbors `mx, my`; `a, b` drop to
crossing degree 2; `mx, my` rise to crossing degree 3; all other vertices are unchanged. -/
private lemma switch_triple_props (m : MiddleData H c)
    (htf : H.CliqueFree 3) (hmax : IsMaxCut H c) :
    let c' := switchCut c m.triple
    let F' := crossingGraph H c'
    IsMaxCut H c' ∧
    F'.neighborFinset m.r = {m.x, m.y} ∧
    F'.neighborFinset m.x = {m.r, m.mx} ∧
    F'.neighborFinset m.y = {m.r, m.my} ∧
    F'.degree m.r = 2 ∧ F'.degree m.x = 2 ∧ F'.degree m.y = 2 ∧
    hasMiddleAt H c' m.r ∧
    F'.degree m.a = 2 ∧ F'.degree m.b = 2 ∧
    F'.degree m.mx = 3 ∧ F'.degree m.my = 3 ∧
    (∀ z : V, z ∉ m.block → z ≠ m.mx → z ≠ m.my →
      F'.neighborFinset z = (crossingGraph H c).neighborFinset z ∧
      F'.degree z = (crossingGraph H c).degree z) := by
  intro c' F'
  have hmax' : IsMaxCut H c' :=
    isMaxCut_switchCut_of_loss_eq_zero hmax (m.triple_switchLoss htf)
  have hmx_nb : m.mx ∉ m.block := m.mx_not_mem_block htf
  have hmy_nb : m.my ∉ m.block := m.my_not_mem_block htf
  have hmx_nt : m.mx ∉ m.triple := fun h => hmx_nb (by simp [block, triple] at h ⊢; tauto)
  have hmy_nt : m.my ∉ m.triple := fun h => hmy_nb (by simp [block, triple] at h ⊢; tauto)
  have ha_nt : m.a ∉ m.triple := by simp [triple, m.hxa_ne.symm, m.har, m.hya_ne.symm]
  have hb_nt : m.b ∉ m.triple := by simp [triple, m.hxb_ne.symm, m.hbr, m.hyb_ne.symm]
  have hx_in : m.x ∈ m.triple := by simp [triple]
  have hr_in : m.r ∈ m.triple := by simp [triple]
  have hy_in : m.y ∈ m.triple := by simp [triple]
  have hFr : F'.neighborFinset m.r = {m.x, m.y} := by
    have h := (switchCut_neighborFinset_inside H c m.triple hr_in (fun w hw => by
      have hw' : w ∈ H.neighborFinset m.r := (SimpleGraph.mem_neighborFinset _ _ _).mpr hw
      rw [m.neighborFinset_H_r] at hw'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw'
      rcases hw' with rfl | rfl <;> simp [triple])).1
    exact h.trans m.neighborFinset_F_r
  have hFx : F'.neighborFinset m.x = {m.r, m.mx} := by
    ext w
    rw [SimpleGraph.mem_neighborFinset]
    change (crossingGraph H (switchCut c m.triple)).Adj m.x w ↔ _
    rw [crossingGraph_adj]
    have hH : H.Adj m.x w ↔ w = m.r ∨ w = m.a ∨ w = m.mx := by
      have := SimpleGraph.mem_neighborFinset H m.x w
      rw [m.neighborFinset_H_x] at this
      simpa using this.symm
    rw [hH]
    constructor
    · rintro ⟨rfl | rfl | rfl, hne⟩
      · simp
      · exfalso
        apply hne
        simp only [switchCut, hx_in, ha_nt, ↓reduceIte]
        exact bool_not_eq_of_ne m.hxa.2
      · simp
    · intro hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · refine ⟨Or.inl rfl, ?_⟩
        simp only [switchCut, hx_in, hr_in, ↓reduceIte]
        exact bool_not_ne_not_of_ne m.hxr.2
      · refine ⟨Or.inr (Or.inr rfl), ?_⟩
        simp only [switchCut, hx_in, hmx_nt, ↓reduceIte]
        rw [m.cmx_eq_cx]
        exact bool_not_ne_self _
  have hFy : F'.neighborFinset m.y = {m.r, m.my} := by
    ext w
    rw [SimpleGraph.mem_neighborFinset]
    change (crossingGraph H (switchCut c m.triple)).Adj m.y w ↔ _
    rw [crossingGraph_adj]
    have hH : H.Adj m.y w ↔ w = m.r ∨ w = m.b ∨ w = m.my := by
      have := SimpleGraph.mem_neighborFinset H m.y w
      rw [m.neighborFinset_H_y] at this
      simpa using this.symm
    rw [hH]
    constructor
    · rintro ⟨rfl | rfl | rfl, hne⟩
      · simp
      · exfalso
        apply hne
        simp only [switchCut, hy_in, hb_nt, ↓reduceIte]
        exact bool_not_eq_of_ne m.hyb.2
      · simp
    · intro hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · refine ⟨Or.inl rfl, ?_⟩
        simp only [switchCut, hy_in, hr_in, ↓reduceIte]
        exact bool_not_ne_not_of_ne m.hry.2.symm
      · refine ⟨Or.inr (Or.inr rfl), ?_⟩
        simp only [switchCut, hy_in, hmy_nt, ↓reduceIte]
        rw [m.cmy_eq_cx, m.cx_eq_cy]
        exact bool_not_ne_self _
  have hmx_ne_r : m.r ≠ m.mx := fun h => hmx_nt (h ▸ hr_in)
  have hmy_ne_r : m.r ≠ m.my := fun h => hmy_nt (h ▸ hr_in)
  have hdr' : F'.degree m.r = 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hFr, Finset.card_pair m.hxy]
  have hdx' : F'.degree m.x = 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hFx, Finset.card_pair hmx_ne_r]
  have hdy' : F'.degree m.y = 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hFy, Finset.card_pair hmy_ne_r]
  have hmid' : hasMiddleAt H c' m.r := by
    refine ⟨m.x, m.y, m.hxy, m.hr2, m.hx3, m.hy3, hdx', hdr', hdy', ?_, ?_⟩
    · exact (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hFx]; simp)
    · exact (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hFr]; simp)
  have hFa : F'.neighborFinset m.a = ((crossingGraph H c).neighborFinset m.a).erase m.x := by
    ext w
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
    change (crossingGraph H (switchCut c m.triple)).Adj m.a w ↔ _
    rw [crossingGraph_adj, crossingGraph_adj]
    simp only [switchCut, ha_nt, ↓reduceIte]
    have hno_ry : w ∈ m.triple → H.Adj m.a w → w = m.x := by
      intro hw hadj
      simp only [triple, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · rfl
      · have : m.a ∈ H.neighborFinset m.r :=
          (SimpleGraph.mem_neighborFinset _ _ _).mpr (H.symm.symm _ _ hadj)
        rw [m.neighborFinset_H_r] at this
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h | h
        · exact (m.hxa_ne h.symm).elim
        · exact (m.hya_ne h.symm).elim
      · have : m.a ∈ H.neighborFinset m.y :=
          (SimpleGraph.mem_neighborFinset _ _ _).mpr (H.symm.symm _ _ hadj)
        rw [m.neighborFinset_H_y] at this
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h | h | h
        · exact (m.har h).elim
        · exact (m.hab h).elim
        · exact (hmy_nb (by rw [← h]; simp [block])).elim
    constructor
    · rintro ⟨haw, hne⟩
      by_cases hw : w ∈ m.triple
      · have hwx : w = m.x := hno_ry hw haw
        subst hwx
        simp only [hx_in, ↓reduceIte] at hne
        exact (hne (bool_not_eq_of_ne m.hxa.2).symm).elim
      · simp only [hw, ↓reduceIte] at hne
        exact ⟨fun h => hw (h ▸ hx_in), haw, hne⟩
    · rintro ⟨hwx, haw, hne⟩
      have hw : w ∉ m.triple := fun hw => hwx (hno_ry hw haw)
      simp only [hw, ↓reduceIte]
      exact ⟨haw, hne⟩
  have hda' : F'.degree m.a = 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hFa, Finset.card_erase_of_mem]
    · rw [SimpleGraph.card_neighborFinset_eq_degree, m.haF]
    · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr ((crossingGraph H c).symm.symm _ _ m.hxa)
  have hFb : F'.neighborFinset m.b = ((crossingGraph H c).neighborFinset m.b).erase m.y := by
    ext w
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
    change (crossingGraph H (switchCut c m.triple)).Adj m.b w ↔ _
    rw [crossingGraph_adj, crossingGraph_adj]
    simp only [switchCut, hb_nt, ↓reduceIte]
    have hno_rx : w ∈ m.triple → H.Adj m.b w → w = m.y := by
      intro hw hadj
      simp only [triple, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · have : m.b ∈ H.neighborFinset m.x :=
          (SimpleGraph.mem_neighborFinset _ _ _).mpr (H.symm.symm _ _ hadj)
        rw [m.neighborFinset_H_x] at this
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h | h | h
        · exact (m.hbr h).elim
        · exact (m.hab h.symm).elim
        · exact (hmx_nb (by rw [← h]; simp [block])).elim
      · have : m.b ∈ H.neighborFinset m.r :=
          (SimpleGraph.mem_neighborFinset _ _ _).mpr (H.symm.symm _ _ hadj)
        rw [m.neighborFinset_H_r] at this
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h | h
        · exact (m.hxb_ne h.symm).elim
        · exact (m.hyb_ne h.symm).elim
      · rfl
    constructor
    · rintro ⟨hbw, hne⟩
      by_cases hw : w ∈ m.triple
      · have hwy : w = m.y := hno_rx hw hbw
        subst hwy
        simp only [hy_in, ↓reduceIte] at hne
        exact (hne (bool_not_eq_of_ne m.hyb.2).symm).elim
      · simp only [hw, ↓reduceIte] at hne
        exact ⟨fun h => hw (h ▸ hy_in), hbw, hne⟩
    · rintro ⟨hwy, hbw, hne⟩
      have hw : w ∉ m.triple := fun hw => hwy (hno_rx hw hbw)
      simp only [hw, ↓reduceIte]
      exact ⟨hbw, hne⟩
  have hdb' : F'.degree m.b = 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hFb, Finset.card_erase_of_mem]
    · rw [SimpleGraph.card_neighborFinset_eq_degree, m.hbF]
    · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr ((crossingGraph H c).symm.symm _ _ m.hyb)
  have hFmx : F'.neighborFinset m.mx = insert m.x ((crossingGraph H c).neighborFinset m.mx) := by
    ext w
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
    change (crossingGraph H (switchCut c m.triple)).Adj m.mx w ↔ _
    rw [crossingGraph_adj, crossingGraph_adj]
    simp only [switchCut, hmx_nt, ↓reduceIte]
    have hno_ry : w ∈ m.triple → H.Adj m.mx w → w = m.x := by
      intro hw hadj
      simp only [triple, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · rfl
      · have : m.mx ∈ H.neighborFinset m.r :=
          (SimpleGraph.mem_neighborFinset _ _ _).mpr (H.symm.symm _ _ hadj)
        rw [m.neighborFinset_H_r] at this
        exact (hmx_nb (by simp [block]; simp at this; tauto)).elim
      · have : m.mx ∈ H.neighborFinset m.y :=
          (SimpleGraph.mem_neighborFinset _ _ _).mpr (H.symm.symm _ _ hadj)
        rw [m.neighborFinset_H_y] at this
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h | h | h
        · exact (hmx_nb (by rw [h]; simp [block])).elim
        · exact (hmx_nb (by rw [h]; simp [block])).elim
        · exact (m.hmxmy h).elim
    constructor
    · rintro ⟨hmw, hne⟩
      by_cases hw : w ∈ m.triple
      · exact Or.inl (hno_ry hw hmw)
      · simp only [hw, ↓reduceIte] at hne
        exact Or.inr ⟨hmw, hne⟩
    · rintro (rfl | ⟨hmw, hne⟩)
      · refine ⟨H.symm.symm _ _ m.hxmx.1, ?_⟩
        simp only [hx_in, ↓reduceIte]
        rw [m.cmx_eq_cx]
        exact (bool_not_ne_self _).symm
      · have hw : w ∉ m.triple := by
          intro hw
          have hwx := hno_ry hw hmw
          subst hwx
          exact hne m.cmx_eq_cx
        simp only [hw, ↓reduceIte]
        exact ⟨hmw, hne⟩
  have hdmx' : F'.degree m.mx = 3 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hFmx, Finset.card_insert_of_notMem]
    · rw [SimpleGraph.card_neighborFinset_eq_degree, m.hmxF]
    · rw [SimpleGraph.mem_neighborFinset]
      intro h; exact h.2 m.cmx_eq_cx
  have hFmy : F'.neighborFinset m.my = insert m.y ((crossingGraph H c).neighborFinset m.my) := by
    ext w
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
    change (crossingGraph H (switchCut c m.triple)).Adj m.my w ↔ _
    rw [crossingGraph_adj, crossingGraph_adj]
    simp only [switchCut, hmy_nt, ↓reduceIte]
    have hno_rx : w ∈ m.triple → H.Adj m.my w → w = m.y := by
      intro hw hadj
      simp only [triple, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · have : m.my ∈ H.neighborFinset m.x :=
          (SimpleGraph.mem_neighborFinset _ _ _).mpr (H.symm.symm _ _ hadj)
        rw [m.neighborFinset_H_x] at this
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h | h | h
        · exact (hmy_nb (by rw [h]; simp [block])).elim
        · exact (hmy_nb (by rw [h]; simp [block])).elim
        · exact (m.hmxmy h.symm).elim
      · have : m.my ∈ H.neighborFinset m.r :=
          (SimpleGraph.mem_neighborFinset _ _ _).mpr (H.symm.symm _ _ hadj)
        rw [m.neighborFinset_H_r] at this
        exact (hmy_nb (by simp [block]; simp at this; tauto)).elim
      · rfl
    constructor
    · rintro ⟨hmw, hne⟩
      by_cases hw : w ∈ m.triple
      · exact Or.inl (hno_rx hw hmw)
      · simp only [hw, ↓reduceIte] at hne
        exact Or.inr ⟨hmw, hne⟩
    · rintro (rfl | ⟨hmw, hne⟩)
      · refine ⟨H.symm.symm _ _ m.hymy.1, ?_⟩
        simp only [hy_in, ↓reduceIte]
        rw [m.cmy_eq_cx, m.cx_eq_cy]
        exact (bool_not_ne_self _).symm
      · have hw : w ∉ m.triple := by
          intro hw
          have hwy := hno_rx hw hmw
          subst hwy
          exact hne (m.cmy_eq_cx.trans m.cx_eq_cy)
        simp only [hw, ↓reduceIte]
        exact ⟨hmw, hne⟩
  have hdmy' : F'.degree m.my = 3 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hFmy, Finset.card_insert_of_notMem]
    · rw [SimpleGraph.card_neighborFinset_eq_degree, m.hmyF]
    · rw [SimpleGraph.mem_neighborFinset]
      intro h; exact h.2 (m.cmy_eq_cx.trans m.cx_eq_cy)
  have hother : ∀ z : V, z ∉ m.block → z ≠ m.mx → z ≠ m.my →
      F'.neighborFinset z = (crossingGraph H c).neighborFinset z ∧
      F'.degree z = (crossingGraph H c).degree z := by
    intro z hzb hzmx hzmy
    apply switchCut_neighborFinset_unchanged H c m.triple
    · intro h; exact hzb (by simp [block, triple] at h ⊢; tauto)
    · intro u hu hadj
      simp only [triple, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · have : z ∈ H.neighborFinset m.x :=
          (SimpleGraph.mem_neighborFinset _ _ _).mpr (H.symm.symm _ _ hadj)
        rw [m.neighborFinset_H_x] at this
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl
        · exact hzb (by simp [block])
        · exact hzb (by simp [block])
        · exact hzmx rfl
      · have : z ∈ H.neighborFinset m.r :=
          (SimpleGraph.mem_neighborFinset _ _ _).mpr (H.symm.symm _ _ hadj)
        rw [m.neighborFinset_H_r] at this
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl <;> exact hzb (by simp [block])
      · have : z ∈ H.neighborFinset m.y :=
          (SimpleGraph.mem_neighborFinset _ _ _).mpr (H.symm.symm _ _ hadj)
        rw [m.neighborFinset_H_y] at this
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl
        · exact hzb (by simp [block])
        · exact hzb (by simp [block])
        · exact hzmy rfl
  exact ⟨hmax', hFr, hFx, hFy, hdr', hdx', hdy', hmid', hda', hdb', hdmx', hdmy', hother⟩

/-- Two distinct middle triples have disjoint vertex triples `{x₁, r₁, y₁}` and `{x₂, r₂, y₂}`. -/
private lemma triple_disjoint (m₁ m₂ : MiddleData H c) (hne : m₁.r ≠ m₂.r) :
    Disjoint m₁.triple m₂.triple := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  simp only [triple, Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
  rcases hv1 with rfl | rfl | rfl <;> rcases hv2 with h | h | h
  · have : m₂.r ∈ (crossingGraph H c).neighborFinset m₁.x :=
      (SimpleGraph.mem_neighborFinset _ _ _).mpr (h ▸ m₂.hxr)
    rw [m₁.neighborFinset_F_x] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h1 | h2
    · exact hne h1.symm
    · have := m₁.haH; have := m₂.hr2; rw [h2] at *; omega
  · have := m₁.hx3; have := m₂.hr2; rw [h] at *; omega
  · have : m₂.r ∈ (crossingGraph H c).neighborFinset m₁.x :=
      (SimpleGraph.mem_neighborFinset _ _ _).mpr (h ▸ (crossingGraph H c).symm.symm _ _ m₂.hry)
    rw [m₁.neighborFinset_F_x] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h1 | h2
    · exact hne h1.symm
    · have := m₁.haH; have := m₂.hr2; rw [h2] at *; omega
  · have := m₁.hr2; have := m₂.hx3; rw [h] at *; omega
  · exact hne h
  · have := m₁.hr2; have := m₂.hy3; rw [h] at *; omega
  · have : m₂.r ∈ (crossingGraph H c).neighborFinset m₁.y :=
      (SimpleGraph.mem_neighborFinset _ _ _).mpr (h ▸ m₂.hxr)
    rw [m₁.neighborFinset_F_y] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h1 | h2
    · exact hne h1.symm
    · have := m₁.hbH; have := m₂.hr2; rw [h2] at *; omega
  · have := m₁.hy3; have := m₂.hr2; rw [h] at *; omega
  · have : m₂.r ∈ (crossingGraph H c).neighborFinset m₁.y :=
      (SimpleGraph.mem_neighborFinset _ _ _).mpr (h ▸ (crossingGraph H c).symm.symm _ _ m₂.hry)
    rw [m₁.neighborFinset_F_y] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h1 | h2
    · exact hne h1.symm
    · have := m₁.hbH; have := m₂.hr2; rw [h2] at *; omega

/-- Swap the two arms of a `MiddleData` (symmetry between `(x, a, mx)` and `(y, b, my)`). -/
private def swap (m : MiddleData H c) : MiddleData H c where
  r := m.r
  x := m.y
  y := m.x
  a := m.b
  b := m.a
  mx := m.my
  my := m.mx
  hxy := m.hxy.symm
  hr2 := m.hr2
  hx3 := m.hy3
  hy3 := m.hx3
  hdx := m.hdy
  hdr := m.hdr
  hdy := m.hdx
  hxr := (crossingGraph H c).symm.symm _ _ m.hry
  hry := (crossingGraph H c).symm.symm _ _ m.hxr
  hxa := m.hyb
  hyb := m.hxa
  har := m.hbr
  hbr := m.har
  hab := m.hab.symm
  haH := m.hbH
  hbH := m.haH
  haF := m.hbF
  hbF := m.haF
  hxmx := m.hymy
  hymy := m.hxmx
  hmxH := m.hmyH
  hmyH := m.hmxH
  hmxF := m.hmyF
  hmyF := m.hmxF
  hmxmy := m.hmxmy.symm

/-- Lemma `lem:disjoint-ext` (a): if two distinct middle triples share an exterior crossing
neighbor `m₁.a = m₂.a`, then `ι₁(H) ≤ k - 1` (via `hAntipodal`). -/
private lemma ext_shared_implies_iso {k : ℕ}
    (htf : H.CliqueFree 3)
    (hdeg : ∀ x : V, H.degree x = 2 ∨ H.degree x = 3)
    (hports : ∀ p q : V, H.degree p = 2 → H.degree q = 2 → ¬ H.Adj p q)
    (hnoleaf : ∀ c' : V → Bool, IsMaxCut H c' → ∀ x : V, 2 ≤ (crossingGraph H c').degree x)
    (hAntipodal : ∀ (c' : V → Bool), IsMaxCut H c' →
      ∀ (x r y a b w : V),
        x ≠ y → H.degree r = 2 → H.degree x = 3 → H.degree y = 3 →
        (crossingGraph H c').degree x = 2 → (crossingGraph H c').degree r = 2 →
        (crossingGraph H c').degree y = 2 →
        (crossingGraph H c').Adj x r → (crossingGraph H c').Adj r y →
        a ≠ r → b ≠ r → a ≠ b →
        (crossingGraph H c').Adj x a → (crossingGraph H c').Adj y b →
        w ≠ r → H.degree w = 2 →
        (crossingGraph H c').Adj a w → (crossingGraph H c').Adj b w →
        k12IsolationNumber H ≤ k - 1)
    (hmax : IsMaxCut H c)
    (m₁ m₂ : MiddleData H c) (hne : m₁.r ≠ m₂.r)
    (hshare : m₁.a = m₂.a) :
    k12IsolationNumber H ≤ k - 1 := by
  have hdisjT := triple_disjoint m₁ m₂ hne
  have hforce : ∀ (n₁ n₂ : MiddleData H c), n₁.r ≠ n₂.r → n₁.a = n₂.a → n₂.x = n₁.my := by
    intro n₁ n₂ hneq hsh
    have hdT := triple_disjoint n₁ n₂ hneq
    obtain ⟨hmax', _, _, _, _, _, _, _, hda', _, _, _, hother⟩ := n₁.switch_triple_props htf hmax
    have hs2_nb : n₂.r ∉ n₁.block := by
      simp only [block, Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h => by have := n₁.hx3; have := n₂.hr2; rw [h] at *; omega,
        hneq.symm,
        fun h => by have := n₁.hy3; have := n₂.hr2; rw [h] at *; omega,
        fun h => by have := n₁.haH; have := n₂.hr2; rw [h] at *; omega,
        fun h => by have := n₁.hbH; have := n₂.hr2; rw [h] at *; omega⟩
    have hs2_nmx : n₂.r ≠ n₁.mx := fun h => by have := n₁.hmxH; have := n₂.hr2; rw [h] at *; omega
    have hs2_nmy : n₂.r ≠ n₁.my := fun h => by have := n₁.hmyH; have := n₂.hr2; rw [h] at *; omega
    have hs2_deg := (hother n₂.r hs2_nb hs2_nmx hs2_nmy).2
    have hx2_nb : n₂.x ∉ n₁.block := by
      simp only [block, Finset.mem_insert, Finset.mem_singleton, not_or]
      have hnt : n₂.x ∉ n₁.triple := Finset.disjoint_right.mp hdT (by simp [triple])
      simp only [triple, Finset.mem_insert, Finset.mem_singleton, not_or] at hnt
      exact ⟨hnt.1, hnt.2.1, hnt.2.2,
        fun h => by have := n₂.hdx; have := n₁.haF; rw [h] at *; omega,
        fun h => by have := n₂.hdx; have := n₁.hbF; rw [h] at *; omega⟩
    have hx2_ne_mx : n₂.x ≠ n₁.mx := by
      intro heq
      have h1 : H.Adj n₁.x n₂.x := heq ▸ n₁.hxmx.1
      have h2 : H.Adj n₂.x n₁.a := hsh ▸ n₂.hxa.1
      exact not_adj_of_cliqueFree_three htf h1 h2 n₁.hxa.1
    by_contra hx2_ne_my
    have hx2_deg := (hother n₂.x hx2_nb hx2_ne_mx hx2_ne_my).2
    have hna_nt : n₁.a ∉ n₁.triple := by simp [triple, n₁.hxa_ne.symm, n₁.har, n₁.hya_ne.symm]
    have hx2_nt : n₂.x ∉ n₁.triple := Finset.disjoint_right.mp hdT (by simp [triple])
    have hs2_nt : n₂.r ∉ n₁.triple := Finset.disjoint_right.mp hdT (by simp [triple])
    have hadj1 : (crossingGraph H (switchCut c n₁.triple)).Adj n₂.r n₂.x := by
      refine ⟨H.symm.symm _ _ n₂.hxr.1, ?_⟩
      simp only [switchCut, hs2_nt, hx2_nt, ↓reduceIte]
      exact n₂.hxr.2.symm
    have hadj2 : (crossingGraph H (switchCut c n₁.triple)).Adj n₂.x n₁.a := by
      refine ⟨hsh ▸ n₂.hxa.1, ?_⟩
      simp only [switchCut, hx2_nt, hna_nt, ↓reduceIte]
      exact hsh ▸ n₂.hxa.2
    have hs2_ne_a : n₂.r ≠ n₁.a := fun h => by have := n₂.hr2; have := n₁.haH; rw [h] at *; omega
    rcases maxCut_noleaf_triple_type htf hdeg hports hnoleaf hmax' hs2_ne_a hadj1 hadj2
        (hs2_deg.trans n₂.hdr) (hx2_deg.trans n₂.hdx) hda' with ⟨h1, _, _⟩ | ⟨_, _, h3⟩
    · have := n₂.hr2; omega
    · have := n₁.haH; omega
  have hmx2 : m₂.x = m₁.my := hforce m₁ m₂ hne hshare
  have hmx1 : m₁.x = m₂.my := hforce m₂ m₁ hne.symm hshare.symm
  have hmy2 : m₁.mx = m₂.y := by
    have h1 : (noncrossingGraph H c).Adj m₁.x m₁.mx := m₁.hxmx
    have h2 : (noncrossingGraph H c).Adj m₁.x m₂.y :=
      (noncrossingGraph H c).symm.symm _ _ (hmx1 ▸ m₂.hymy)
    exact maxCut_noncrossing_matching (subcubic_of_deg23 hdeg) hmax h1 h2
  obtain ⟨hmax', hFr', hFx', hFy', hdr', hdx', hdy', _, _, _, _, _, _⟩ :=
    m₁.switch_triple_props htf hmax
  have hY_nt : m₂.y ∉ m₁.triple := Finset.disjoint_right.mp hdisjT (by simp [triple])
  have hX_nt : m₂.x ∉ m₁.triple := Finset.disjoint_right.mp hdisjT (by simp [triple])
  have hr2_nt : m₂.r ∉ m₁.triple := Finset.disjoint_right.mp hdisjT (by simp [triple])
  refine hAntipodal (switchCut c m₁.triple) hmax' m₁.x m₁.r m₁.y m₂.y m₂.x m₂.r
    m₁.hxy m₁.hr2 m₁.hx3 m₁.hy3 hdx' hdr' hdy'
    ((SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hFx']; simp))
    ((SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hFr']; simp))
    (fun h => by have := m₂.hy3; have := m₁.hr2; rw [h] at *; omega)
    (fun h => by have := m₂.hx3; have := m₁.hr2; rw [h] at *; omega)
    m₂.hxy.symm
    ((SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hFx', hmy2]; simp))
    ((SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hFy', ← hmx2]; simp))
    hne.symm m₂.hr2 ?_ ?_
  · refine ⟨H.symm.symm _ _ m₂.hry.1, ?_⟩
    simp only [switchCut, hY_nt, hr2_nt, ↓reduceIte]
    exact m₂.hry.2.symm
  · refine ⟨m₂.hxr.1, ?_⟩
    simp only [switchCut, hX_nt, hr2_nt, ↓reduceIte]
    exact m₂.hxr.2

/-- Lemma `lem:disjoint-ext` (a), full block disjointness: if `¬ (ι₁(H) ≤ k - 1)`, then
the 5-vertex blocks of any two distinct middle triples are disjoint. -/
private lemma block_disjoint_of_not_iso {k : ℕ}
    (htf : H.CliqueFree 3)
    (hdeg : ∀ x : V, H.degree x = 2 ∨ H.degree x = 3)
    (hports : ∀ p q : V, H.degree p = 2 → H.degree q = 2 → ¬ H.Adj p q)
    (hnoleaf : ∀ c' : V → Bool, IsMaxCut H c' → ∀ x : V, 2 ≤ (crossingGraph H c').degree x)
    (hAntipodal : ∀ (c' : V → Bool), IsMaxCut H c' →
      ∀ (x r y a b w : V),
        x ≠ y → H.degree r = 2 → H.degree x = 3 → H.degree y = 3 →
        (crossingGraph H c').degree x = 2 → (crossingGraph H c').degree r = 2 →
        (crossingGraph H c').degree y = 2 →
        (crossingGraph H c').Adj x r → (crossingGraph H c').Adj r y →
        a ≠ r → b ≠ r → a ≠ b →
        (crossingGraph H c').Adj x a → (crossingGraph H c').Adj y b →
        w ≠ r → H.degree w = 2 →
        (crossingGraph H c').Adj a w → (crossingGraph H c').Adj b w →
        k12IsolationNumber H ≤ k - 1)
    (hmax : IsMaxCut H c)
    (hnotiso : ¬ k12IsolationNumber H ≤ k - 1)
    (m₁ m₂ : MiddleData H c) (hne : m₁.r ≠ m₂.r) :
    Disjoint m₁.block m₂.block := by
  have hdT := triple_disjoint m₁ m₂ hne
  have haa : m₁.a ≠ m₂.a := fun h =>
    hnotiso (ext_shared_implies_iso htf hdeg hports hnoleaf hAntipodal hmax m₁ m₂ hne h)
  have hab : m₁.a ≠ m₂.b := fun h =>
    hnotiso (ext_shared_implies_iso htf hdeg hports hnoleaf hAntipodal hmax m₁ m₂.swap hne h)
  have hba : m₁.b ≠ m₂.a := fun h =>
    hnotiso (ext_shared_implies_iso htf hdeg hports hnoleaf hAntipodal hmax m₁.swap m₂ hne h)
  have hbb : m₁.b ≠ m₂.b := fun h =>
    hnotiso (ext_shared_implies_iso htf hdeg hports hnoleaf hAntipodal hmax m₁.swap m₂.swap hne h)
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  have hv1' : v ∈ m₁.triple ∨ v = m₁.a ∨ v = m₁.b := by simp [block, triple] at hv1 ⊢; tauto
  have hv2' : v ∈ m₂.triple ∨ v = m₂.a ∨ v = m₂.b := by simp [block, triple] at hv2 ⊢; tauto
  have hdegT : ∀ (m : MiddleData H c) (u : V), u ∈ m.triple →
      (crossingGraph H c).degree u = 2 := by
    intro m u hu
    simp only [triple, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact m.hdx
    · exact m.hdr
    · exact m.hdy
  rcases hv1' with h1 | rfl | rfl <;> rcases hv2' with h2 | h2 | h2
  · exact Finset.disjoint_left.mp hdT h1 h2
  · have := hdegT m₁ v h1; have := m₂.haF; rw [h2] at *; omega
  · have := hdegT m₁ v h1; have := m₂.hbF; rw [h2] at *; omega
  · have := hdegT m₂ m₁.a h2; have := m₁.haF; omega
  · exact haa h2
  · exact hab h2
  · have := hdegT m₂ m₁.b h2; have := m₁.hbF; omega
  · exact hba h2
  · exact hbb h2

/-- A middle center `m.r` shares no `H`-neighbor with any other port `p ≠ m.r`. -/
private lemma no_shared_neighbor_with_other_port (m : MiddleData H c)
    {p u : V} (hpr : p ≠ m.r) (hp2 : H.degree p = 2) (hru : H.Adj m.r u) :
    ¬ H.Adj p u := by
  intro hpu
  have hu_mem : u ∈ H.neighborFinset m.r := (SimpleGraph.mem_neighborFinset _ _ _).mpr hru
  rw [m.neighborFinset_H_r] at hu_mem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem
  rcases hu_mem with rfl | rfl
  · have hp_mem : p ∈ H.neighborFinset m.x :=
      (SimpleGraph.mem_neighborFinset _ _ _).mpr (H.symm.symm _ _ hpu)
    rw [m.neighborFinset_H_x] at hp_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp_mem
    rcases hp_mem with rfl | rfl | rfl
    · exact hpr rfl
    · have := m.haH; omega
    · have := m.hmxH; omega
  · have hp_mem : p ∈ H.neighborFinset m.y :=
      (SimpleGraph.mem_neighborFinset _ _ _).mpr (H.symm.symm _ _ hpu)
    rw [m.neighborFinset_H_y] at hp_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp_mem
    rcases hp_mem with rfl | rfl | rfl
    · exact hpr rfl
    · have := m.hbH; omega
    · have := m.hmyH; omega

/-- Every common crossing neighbor `u ∉ m.block` of `m.a, m.b` is high (`F.degree u = 3`),
assuming `¬ (ι₁(H) ≤ k - 1)`. -/
private lemma common_neighbor_high {k : ℕ}
    (htf : H.CliqueFree 3)
    (hdeg : ∀ x : V, H.degree x = 2 ∨ H.degree x = 3)
    (hnoleaf : ∀ c' : V → Bool, IsMaxCut H c' → ∀ x : V, 2 ≤ (crossingGraph H c').degree x)
    (hAntipodal : ∀ (c' : V → Bool), IsMaxCut H c' →
      ∀ (x r y a b w : V),
        x ≠ y → H.degree r = 2 → H.degree x = 3 → H.degree y = 3 →
        (crossingGraph H c').degree x = 2 → (crossingGraph H c').degree r = 2 →
        (crossingGraph H c').degree y = 2 →
        (crossingGraph H c').Adj x r → (crossingGraph H c').Adj r y →
        a ≠ r → b ≠ r → a ≠ b →
        (crossingGraph H c').Adj x a → (crossingGraph H c').Adj y b →
        w ≠ r → H.degree w = 2 →
        (crossingGraph H c').Adj a w → (crossingGraph H c').Adj b w →
        k12IsolationNumber H ≤ k - 1)
    (hmax : IsMaxCut H c)
    (hnotiso : ¬ k12IsolationNumber H ≤ k - 1)
    (m : MiddleData H c)
    {u : V} (hub : u ∉ m.block)
    (hau : (crossingGraph H c).Adj m.a u) (hbu : (crossingGraph H c).Adj m.b u) :
    (crossingGraph H c).degree u = 3 ∧ H.degree u = 3 ∧ (noncrossingGraph H c).degree u = 0 := by
  have hur : u ≠ m.r := fun h => hub (h ▸ by simp [block])
  have hu3 : H.degree u = 3 := by
    rcases hdeg u with h2 | h3
    · exfalso
      exact hnotiso (hAntipodal c hmax m.x m.r m.y m.a m.b u
        m.hxy m.hr2 m.hx3 m.hy3 m.hdx m.hdr m.hdy m.hxr m.hry
        m.har m.hbr m.hab m.hxa m.hyb hur h2 hau hbu)
    · exact h3
  have huFge := hnoleaf c hmax u
  have huSum := degree_crossing_add_noncrossing H c u
  have huF3 : (crossingGraph H c).degree u = 3 := by
    by_contra hne
    have huF2 : (crossingGraph H c).degree u = 2 := by omega
    have huN1 : (noncrossingGraph H c).degree u = 1 := by omega
    have hdisj : Disjoint m.block ({u} : Finset V) := Finset.disjoint_singleton_right.mpr hub
    have hloss := switchLoss_union_disjoint H c hdisj
    rw [m.block_switchLoss htf, switchLoss_singleton] at hloss
    have hslu : switchSlack H c u = 1 := by unfold switchSlack; omega
    have hcrossF : 2 ≤ crossEdges (crossingGraph H c) m.block {u} := by
      rw [crossEdges_comm]
      unfold crossEdges
      rw [Finset.sum_singleton]
      have hsub : ({m.a, m.b} : Finset V) ⊆ (crossingGraph H c).neighborFinset u ∩ m.block := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
        rcases hw with rfl | rfl
        · exact ⟨(crossingGraph H c).symm.symm _ _ hau, by simp [block]⟩
        · exact ⟨(crossingGraph H c).symm.symm _ _ hbu, by simp [block]⟩
      calc 2 = ({m.a, m.b} : Finset V).card := (Finset.card_pair m.hab).symm
        _ ≤ _ := Finset.card_le_card hsub
    have hcrossN : crossEdges (noncrossingGraph H c) m.block {u} = 0 := by
      apply crossEdges_eq_zero
      intro v hv w hw hadj
      rw [Finset.mem_singleton] at hw; subst hw
      simp only [block, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl
      · exact not_adj_of_cliqueFree_three htf m.hxa.1 hau.1 hadj.1
      · exact not_noncrossing_adj_of_deg_zero m.nr_zero _ hadj
      · exact not_adj_of_cliqueFree_three htf m.hyb.1 hbu.1 hadj.1
      · exact not_noncrossing_adj_of_deg_zero m.na_zero _ hadj
      · exact not_noncrossing_adj_of_deg_zero m.nb_zero _ hadj
    have hnn := switchLoss_nonneg hmax (m.block ∪ {u})
    omega
  exact ⟨huF3, hu3, by omega⟩

end MiddleData

/-- Lemma `lem:disjoint-ext` (b): if `H` has exactly 3 ports and some maximum cut `c` has at
least 2 middle triples, then no two distinct ports share an `H`-neighbor, and consequently
no cut `c'` of `H` has an endport triple. -/
private lemma no_endport_of_two_middles {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj]
    (htf : H.CliqueFree 3)
    (hdeg : ∀ x : V, H.degree x = 2 ∨ H.degree x = 3)
    (hports_card : (Finset.univ.filter (fun v : V => H.degree v = 2)).card = 3)
    (hports : ∀ p q : V, H.degree p = 2 → H.degree q = 2 → ¬ H.Adj p q)
    (hnoleaf : ∀ c' : V → Bool, IsMaxCut H c' → ∀ x : V, 2 ≤ (crossingGraph H c').degree x)
    {c : V → Bool} (hmax : IsMaxCut H c) (h2 : 2 ≤ middleCount H c) :
    ∀ c' : V → Bool, ¬ hasEndport H c' := by
  have hgt1 : 1 < (Finset.univ.filter (fun r : V => hasMiddleAt H c r)).card := by
    unfold middleCount at h2; omega
  obtain ⟨r₁, hr₁, r₂, hr₂, hr12⟩ := Finset.one_lt_card.mp hgt1
  obtain ⟨m₁, hm1r⟩ := MiddleData.exists_ofHasMiddleAt htf hdeg hnoleaf hports hmax
    (Finset.mem_filter.mp hr₁).2
  obtain ⟨m₂, hm2r⟩ := MiddleData.exists_ofHasMiddleAt htf hdeg hnoleaf hports hmax
    (Finset.mem_filter.mp hr₂).2
  intro c' ⟨p, u, q, hpq, hp2, _, hq2, _, _, _, hpu, huq⟩
  have hmem : p = r₁ ∨ p = r₂ ∨ q = r₁ ∨ q = r₂ := by
    by_contra hno
    push Not at hno
    obtain ⟨hpr1, hpr2, hqr1, hqr2⟩ := hno
    have hsub : ({r₁, r₂, p, q} : Finset V) ⊆ Finset.univ.filter (fun v : V => H.degree v = 2) := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ v, ?_⟩
      rcases hv with rfl | rfl | rfl | rfl
      · exact hm1r ▸ m₁.hr2
      · exact hm2r ▸ m₂.hr2
      · exact hp2
      · exact hq2
    have hcard4 : ({r₁, r₂, p, q} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hpq]
      · simp [hpr2.symm, hqr2.symm]
      · simp [hr12, hpr1.symm, hqr1.symm]
    have hle := Finset.card_le_card hsub
    omega
  rcases hmem with rfl | rfl | rfl | rfl
  · exact m₁.no_shared_neighbor_with_other_port (hm1r ▸ hpq.symm) hq2 (hm1r ▸ hpu.1)
      (H.symm.symm _ _ huq.1)
  · exact m₂.no_shared_neighbor_with_other_port (hm2r ▸ hpq.symm) hq2 (hm2r ▸ hpu.1)
      (H.symm.symm _ _ huq.1)
  · exact m₁.no_shared_neighbor_with_other_port (hm1r ▸ hpq) hp2
      (hm1r ▸ H.symm.symm _ _ huq.1) hpu.1
  · exact m₂.no_shared_neighbor_with_other_port (hm2r ▸ hpq) hp2
      (hm2r ▸ H.symm.symm _ _ huq.1) hpu.1

/-! ## 5. Simultaneous Multi-Block Quotient Infrastructure -/

/-- If a port `r` has a crossing neighbor `x` of crossing degree `3`, then `r` is not a middle. -/
private lemma not_hasMiddleAt_of_crossing_deg3 {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {c : V → Bool}
    {r x : V} (hrx : (crossingGraph H c).Adj r x) (hx3 : (crossingGraph H c).degree x = 3) :
    ¬ hasMiddleAt H c r := by
  rintro ⟨u, v, huv, _, _, _, hdu, hdr, hdv, hur, hrv⟩
  have hnb : (crossingGraph H c).neighborFinset r = {u, v} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [SimpleGraph.mem_neighborFinset]
      rcases hz with rfl | rfl
      · exact (crossingGraph H c).symm.symm _ _ hur
      · exact hrv
    · rw [Finset.card_pair huv, SimpleGraph.card_neighborFinset_eq_degree, hdr]
  have hxmem : x ∈ ({u, v} : Finset V) :=
    hnb ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr hrx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hxmem
  rcases hxmem with rfl | rfl <;> omega

/-- If `H` has 3 ports and port `r` is not a middle in `c`, then `middleCount H c ≤ 2`. -/
private lemma middleCount_le_two_of_not_hasMiddleAt {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {c : V → Bool}
    (hports_card : (Finset.univ.filter (fun v : V => H.degree v = 2)).card = 3)
    {r : V} (hr2 : H.degree r = 2) (hnot : ¬ hasMiddleAt H c r) :
    middleCount H c ≤ 2 := by
  unfold middleCount
  have hsub : Finset.univ.filter (fun v : V => hasMiddleAt H c v) ⊆
      (Finset.univ.filter (fun v : V => H.degree v = 2)).erase r := by
    intro v hv
    rw [Finset.mem_filter] at hv
    obtain ⟨_, _, _, hv2, _, _, _, _, _, _, _⟩ := hv.2
    refine Finset.mem_erase.mpr ⟨fun h => hnot (h ▸ hv.2), Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv2⟩⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr2⟩), hports_card] at hle
  omega

/-- If `H` has 3 ports and two distinct ports `r₁, r₂` are not middles in `c`, then
`middleCount H c ≤ 1`. -/
private lemma middleCount_le_one_of_two_not_hasMiddleAt {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {c : V → Bool}
    (hports_card : (Finset.univ.filter (fun v : V => H.degree v = 2)).card = 3)
    {r₁ r₂ : V} (hne : r₁ ≠ r₂) (hr1 : H.degree r₁ = 2) (hr2 : H.degree r₂ = 2)
    (hnot1 : ¬ hasMiddleAt H c r₁) (hnot2 : ¬ hasMiddleAt H c r₂) :
    middleCount H c ≤ 1 := by
  unfold middleCount
  have hsub : Finset.univ.filter (fun v : V => hasMiddleAt H c v) ⊆
      ((Finset.univ.filter (fun v : V => H.degree v = 2)).erase r₁).erase r₂ := by
    intro v hv
    rw [Finset.mem_filter] at hv
    obtain ⟨_, _, _, hv2, _, _, _, _, _, _, _⟩ := hv.2
    refine Finset.mem_erase.mpr ⟨fun h => hnot2 (h ▸ hv.2),
      Finset.mem_erase.mpr ⟨fun h => hnot1 (h ▸ hv.2), Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv2⟩⟩⟩
  have hle := Finset.card_le_card hsub
  have hr2_mem : r₂ ∈ (Finset.univ.filter (fun v : V => H.degree v = 2)).erase r₁ :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ r₂, hr2⟩⟩
  rw [Finset.card_erase_of_mem hr2_mem,
    Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ r₁, hr1⟩), hports_card] at hle
  omega

/-- A vertex `v` in `m.triple` has all its `F`-neighbors inside `m.block`. -/
private lemma MiddleData.F_adj_mem_block_of_mem_triple {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {c : V → Bool}
    (m : MiddleData H c) {u w : V} (hu : u ∈ m.triple) (huw : (crossingGraph H c).Adj u w) :
    w ∈ m.block := by
  simp only [MiddleData.triple, Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl
  · have hm : w ∈ (crossingGraph H c).neighborFinset m.x := (SimpleGraph.mem_neighborFinset _ _ _).mpr huw
    rw [m.neighborFinset_F_x] at hm; simp only [MiddleData.block, Finset.mem_insert, Finset.mem_singleton] at hm ⊢; tauto
  · have hm : w ∈ (crossingGraph H c).neighborFinset m.r := (SimpleGraph.mem_neighborFinset _ _ _).mpr huw
    rw [m.neighborFinset_F_r] at hm; simp only [MiddleData.block, Finset.mem_insert, Finset.mem_singleton] at hm ⊢; tauto
  · have hm : w ∈ (crossingGraph H c).neighborFinset m.y := (SimpleGraph.mem_neighborFinset _ _ _).mpr huw
    rw [m.neighborFinset_F_y] at hm; simp only [MiddleData.block, Finset.mem_insert, Finset.mem_singleton] at hm ⊢; tauto

/-- Vertices deleted when simultaneously quotienting a family of disjoint middle blocks. -/
private def mqDel {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {c : V → Bool}
    {n : ℕ} (ms : Fin n → MiddleData H c) : Finset V :=
  Finset.univ.biUnion (fun i => ({(ms i).x, (ms i).r, (ms i).y, (ms i).b} : Finset V))

/-- Vertex type of the simultaneous multi-block quotient graph. -/
private abbrev MQVert {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {c : V → Bool}
    {n : ℕ} (ms : Fin n → MiddleData H c) := {v : V // v ∉ mqDel ms}

/-- Representative fiber of a vertex `v` in the simultaneous quotient: `{(ms i).a, (ms i).b}`
when `v = (ms i).a`, and `{v}` otherwise. -/
private def mqRep {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {c : V → Bool}
    {n : ℕ} (ms : Fin n → MiddleData H c) (v : V) : Finset V :=
  insert v (Finset.univ.biUnion (fun i : Fin n => if v = (ms i).a then {(ms i).b} else ∅))

/-- Simultaneous multi-block quotient graph obtained by deleting all `(ms i).triple` and
identifying each `(ms i).a` with `(ms i).b`. -/
private def multiQuotGraph {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {c : V → Bool}
    {n : ℕ} (ms : Fin n → MiddleData H c) : SimpleGraph (MQVert ms) where
  Adj u v := u ≠ v ∧ ∃ x ∈ mqRep ms u.1, ∃ y ∈ mqRep ms v.1, (crossingGraph H c).Adj x y
  symm := ⟨fun _ _ ⟨hne, x, hx, y, hy, hadj⟩ =>
    ⟨hne.symm, y, hy, x, hx, (crossingGraph H c).symm.symm _ _ hadj⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

private instance instDecidableRelMultiQuotGraph {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {c : V → Bool}
    {n : ℕ} (ms : Fin n → MiddleData H c) :
    DecidableRel (multiQuotGraph ms).Adj := fun u v => by
  dsimp [multiQuotGraph]
  infer_instance

private lemma mqRep_merged {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {c : V → Bool}
    {n : ℕ} (ms : Fin n → MiddleData H c)
    (hdisj : ∀ i j : Fin n, i ≠ j → Disjoint (ms i).block (ms j).block)
    (i : Fin n) :
    mqRep ms (ms i).a = {(ms i).a, (ms i).b} := by
  ext z
  simp only [mqRep, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  constructor
  · rintro (rfl | ⟨j, hj⟩)
    · exact Or.inl rfl
    · by_cases hij : i = j
      · subst hij; simp at hj; exact Or.inr hj
      · have hne : (ms i).a ≠ (ms j).a := fun h => by
          have hm : (ms i).a ∈ (ms j).block := by rw [h]; simp [MiddleData.block]
          exact Finset.disjoint_left.mp (hdisj i j hij) (by simp [MiddleData.block]) hm
        simp [hne] at hj
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr ⟨i, by simp⟩

private lemma mqRep_nonmerged {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {c : V → Bool}
    {n : ℕ} (ms : Fin n → MiddleData H c)
    {v : V} (h : ∀ i : Fin n, v ≠ (ms i).a) :
    mqRep ms v = {v} := by
  ext z
  simp only [mqRep, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  constructor
  · rintro (rfl | ⟨i, hi⟩)
    · rfl
    · simp [h i] at hi
  · rintro rfl; exact Or.inl rfl

private lemma mqRep_color {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {c : V → Bool}
    {n : ℕ} (ms : Fin n → MiddleData H c) {v x : V} (hx : x ∈ mqRep ms v) :
    c x = c v := by
  simp only [mqRep, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
  rcases hx with rfl | ⟨i, hi⟩
  · rfl
  · split_ifs at hi with h
    · rw [Finset.mem_singleton] at hi
      rw [hi, h, (ms i).cb_eq_cr, (ms i).ca_eq_cr]
    · simp at hi

private lemma multiQuotGraph_bipartite {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {c : V → Bool}
    {n : ℕ} (ms : Fin n → MiddleData H c) {u v : MQVert ms}
    (h : (multiQuotGraph ms).Adj u v) : c u.1 ≠ c v.1 := by
  obtain ⟨_, x, hx, y, hy, hadj⟩ := h
  rw [← mqRep_color ms hx, ← mqRep_color ms hy]
  exact hadj.2

private lemma mq_a_not_mem_del {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {c : V → Bool}
    {n : ℕ} (ms : Fin n → MiddleData H c)
    (hdisj : ∀ i j : Fin n, i ≠ j → Disjoint (ms i).block (ms j).block)
    (i : Fin n) : (ms i).a ∉ mqDel ms := by
  simp only [mqDel, Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists,
    Finset.mem_insert, Finset.mem_singleton]
  intro j hj
  by_cases hij : i = j
  · subst hij
    rcases hj with h | h | h | h
    · exact (ms i).hxa_ne h.symm
    · exact (ms i).har h
    · exact (ms i).hya_ne h.symm
    · exact (ms i).hab h
  · have hmem : (ms i).a ∈ (ms j).block := by
      simp only [MiddleData.block, Finset.mem_insert, Finset.mem_singleton]; tauto
    exact Finset.disjoint_left.mp (hdisj i j hij) (by simp [MiddleData.block]) hmem

/-- The merged vertex `q_i` corresponding to block `ms i`. -/
private def mqMerged {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {c : V → Bool}
    {n : ℕ} (ms : Fin n → MiddleData H c)
    (hdisj : ∀ i j : Fin n, i ≠ j → Disjoint (ms i).block (ms j).block)
    (i : Fin n) : MQVert ms :=
  ⟨(ms i).a, mq_a_not_mem_del ms hdisj i⟩

private lemma mqMerged_injective {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {c : V → Bool}
    {n : ℕ} (ms : Fin n → MiddleData H c)
    (hdisj : ∀ i j : Fin n, i ≠ j → Disjoint (ms i).block (ms j).block)
    {i j : Fin n} (h : mqMerged ms hdisj i = mqMerged ms hdisj j) : i = j := by
  by_contra hij
  have ha : (ms i).a = (ms j).a := congrArg Subtype.val h
  have hm : (ms i).a ∈ (ms j).block := by rw [ha]; simp [MiddleData.block]
  exact Finset.disjoint_left.mp (hdisj i j hij) (by simp [MiddleData.block]) hm

private lemma mq_nonmerged_iff_not_mem_block {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {c : V → Bool}
    {n : ℕ} (ms : Fin n → MiddleData H c) (u : MQVert ms) :
    (∀ i : Fin n, u.1 ≠ (ms i).a) ↔ ∀ i : Fin n, u.1 ∉ (ms i).block := by
  constructor
  · intro h i hmem
    simp only [MiddleData.block, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h1 | h1 | h1 | h1
    · exact u.2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp [h1]⟩)
    · exact u.2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp [h1]⟩)
    · exact u.2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp [h1]⟩)
    · exact h i h1
    · exact u.2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp [h1]⟩)
  · intro h i heq
    exact h i (heq ▸ by simp [MiddleData.block])

private lemma mqRep_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {c : V → Bool}
    {n : ℕ} (ms : Fin n → MiddleData H c)
    (hdisj : ∀ i j : Fin n, i ≠ j → Disjoint (ms i).block (ms j).block)
    {u v : MQVert ms} (hne : u ≠ v) :
    Disjoint (mqRep ms u.1) (mqRep ms v.1) := by
  rw [Finset.disjoint_left]
  intro z hzu hzv
  by_cases hu : ∃ i, u.1 = (ms i).a
  · obtain ⟨i, hui⟩ := hu
    rw [hui, mqRep_merged ms hdisj i] at hzu
    by_cases hv : ∃ j, v.1 = (ms j).a
    · obtain ⟨j, hvj⟩ := hv
      rw [hvj, mqRep_merged ms hdisj j] at hzv
      have hij : i ≠ j := fun h => hne (Subtype.ext (by rw [hui, hvj, h]))
      have hz1 : z ∈ (ms i).block := by
        simp only [MiddleData.block, Finset.mem_insert, Finset.mem_singleton] at hzu ⊢; tauto
      have hz2 : z ∈ (ms j).block := by
        simp only [MiddleData.block, Finset.mem_insert, Finset.mem_singleton] at hzv ⊢; tauto
      exact Finset.disjoint_left.mp (hdisj i j hij) hz1 hz2
    · push Not at hv
      rw [mqRep_nonmerged ms hv, Finset.mem_singleton] at hzv
      subst hzv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzu
      rcases hzu with h1 | h1
      · exact hv i h1
      · exact v.2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp [h1]⟩)
  · push Not at hu
    rw [mqRep_nonmerged ms hu, Finset.mem_singleton] at hzu
    subst hzu
    by_cases hv : ∃ j, v.1 = (ms j).a
    · obtain ⟨j, hvj⟩ := hv
      rw [hvj, mqRep_merged ms hdisj j] at hzv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzv
      rcases hzv with h1 | h1
      · exact hu j h1
      · exact u.2 (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, by simp [h1]⟩)
    · push Not at hv
      rw [mqRep_nonmerged ms hv, Finset.mem_singleton] at hzv
      exact hne (Subtype.ext hzv)

private lemma mqRep_cover {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {c : V → Bool}
    {n : ℕ} (ms : Fin n → MiddleData H c)
    (hdisj : ∀ i j : Fin n, i ≠ j → Disjoint (ms i).block (ms j).block)
    {z : V} (hz : ∀ i : Fin n, z ∉ (ms i).triple) :
    ∃ v : MQVert ms, z ∈ mqRep ms v.1 := by
  by_cases hb : ∃ i : Fin n, z = (ms i).b
  · obtain ⟨i, rfl⟩ := hb
    exact ⟨mqMerged ms hdisj i, by rw [mqMerged, mqRep_merged ms hdisj i]; simp⟩
  · push Not at hb
    have hndel : z ∉ mqDel ms := by
      simp only [mqDel, Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists,
        Finset.mem_insert, Finset.mem_singleton]
      intro i hi
      rcases hi with h | h | h | h
      · exact hz i (by simp [MiddleData.triple, h])
      · exact hz i (by simp [MiddleData.triple, h])
      · exact hz i (by simp [MiddleData.triple, h])
      · exact hb i h
    exact ⟨⟨z, hndel⟩, by simp [mqRep]⟩

/-- Cardinality of the simultaneous multi-block quotient: `|V_J| + 4n = |V|`. -/
private lemma multiQuotGraph_card {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {c : V → Bool}
    {n : ℕ} (ms : Fin n → MiddleData H c)
    (hdisj : ∀ i j : Fin n, i ≠ j → Disjoint (ms i).block (ms j).block) :
    Fintype.card (MQVert ms) + 4 * n = Fintype.card V := by
  have hdel_card : (mqDel ms).card = 4 * n := by
    unfold mqDel
    rw [Finset.card_biUnion]
    · have heach : ∀ i : Fin n, ({(ms i).x, (ms i).r, (ms i).y, (ms i).b} : Finset V).card = 4 := by
        intro i
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [(ms i).hyb_ne]
        · simp [(ms i).hry_ne, (ms i).hbr.symm]
        · simp [(ms i).hxr_ne, (ms i).hxy, (ms i).hxb_ne]
      simp [heach, Nat.mul_comm]
    · intro i _ j _ hij
      apply Disjoint.mono _ _ (hdisj i j hij)
      · intro v hv; simp only [MiddleData.block, Finset.mem_insert, Finset.mem_singleton] at hv ⊢; tauto
      · intro v hv; simp only [MiddleData.block, Finset.mem_insert, Finset.mem_singleton] at hv ⊢; tauto
  have hcard : Fintype.card (MQVert ms) = (Finset.univ \ mqDel ms).card := by
    rw [Fintype.card_subtype]
    congr 1; ext v; simp
  rw [hcard, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hdel_card]
  have hle : (mqDel ms).card ≤ Fintype.card V := by
    rw [← Finset.card_univ]; exact Finset.card_le_card (Finset.subset_univ _)
  omega

/-- Inductive step isomorphism: adding one more disjoint middle block `ms (Fin.last n)`
corresponds exactly to applying `tripleQuotientGraph` to `multiQuotGraph (fun i => ms i.castSucc)`. -/
private lemma multiQuotGraph_step {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {c : V → Bool}
    {n : ℕ} (ms : Fin (n + 1) → MiddleData H c)
    (hdisj : ∀ i j : Fin (n + 1), i ≠ j → Disjoint (ms i).block (ms j).block) :
    let ms' : Fin n → MiddleData H c := fun i => ms i.castSucc
    let m := ms (Fin.last n)
    ∃ (hx' : m.x ∉ mqDel ms') (hr' : m.r ∉ mqDel ms') (hy' : m.y ∉ mqDel ms')
      (ha' : m.a ∉ mqDel ms') (hb' : m.b ∉ mqDel ms'),
      let x' : MQVert ms' := ⟨m.x, hx'⟩
      let r' : MQVert ms' := ⟨m.r, hr'⟩
      let y' : MQVert ms' := ⟨m.y, hy'⟩
      let a' : MQVert ms' := ⟨m.a, ha'⟩
      let b' : MQVert ms' := ⟨m.b, hb'⟩
      let J' := multiQuotGraph ms'
      J'.Adj x' r' ∧ J'.Adj r' y' ∧ x' ≠ y' ∧
      J'.degree x' = 2 ∧ J'.degree r' = 2 ∧ J'.degree y' = 2 ∧
      J'.Adj x' a' ∧ J'.Adj y' b' ∧ a' ≠ r' ∧ b' ≠ r' ∧ a' ≠ b' ∧
      Nonempty (tripleQuotientGraph J' x' r' y' a' b' ≃g multiQuotGraph ms) := by
  intro ms' m
  have hdisj' : ∀ i j : Fin n, i ≠ j → Disjoint (ms' i).block (ms' j).block :=
    fun i j hij => hdisj i.castSucc j.castSucc (fun h => hij (Fin.castSucc_injective n h))
  have hnot_mem' : ∀ z : V, z ∈ m.block → z ∉ mqDel ms' ∧ ∀ i : Fin n, z ≠ (ms' i).a := by
    intro z hz
    have hnb : ∀ i : Fin n, z ∉ (ms' i).block := fun i hzi =>
      Finset.disjoint_left.mp (hdisj (Fin.last n) i.castSucc (Fin.ne_of_gt i.is_lt)) hz hzi
    refine ⟨?_, fun i heq => hnb i (heq ▸ by simp [MiddleData.block])⟩
    simp only [mqDel, Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists]
    intro i hi
    exact hnb i (by simp only [MiddleData.block, Finset.mem_insert, Finset.mem_singleton] at hi ⊢; tauto)
  have hx' := (hnot_mem' m.x (by simp [MiddleData.block])).1
  have hr' := (hnot_mem' m.r (by simp [MiddleData.block])).1
  have hy' := (hnot_mem' m.y (by simp [MiddleData.block])).1
  have ha' := (hnot_mem' m.a (by simp [MiddleData.block])).1
  have hb' := (hnot_mem' m.b (by simp [MiddleData.block])).1
  let x' : MQVert ms' := ⟨m.x, hx'⟩
  let r' : MQVert ms' := ⟨m.r, hr'⟩
  let y' : MQVert ms' := ⟨m.y, hy'⟩
  let a' : MQVert ms' := ⟨m.a, ha'⟩
  let b' : MQVert ms' := ⟨m.b, hb'⟩
  let J' := multiQuotGraph ms'
  have hrep_m : ∀ z : V, z ∈ m.block → mqRep ms' z = {z} :=
    fun z hz => mqRep_nonmerged ms' (hnot_mem' z hz).2
  have hrep_x : mqRep ms' x'.1 = {m.x} := hrep_m m.x (by simp [MiddleData.block])
  have hrep_r : mqRep ms' r'.1 = {m.r} := hrep_m m.r (by simp [MiddleData.block])
  have hrep_y : mqRep ms' y'.1 = {m.y} := hrep_m m.y (by simp [MiddleData.block])
  have hrep_a : mqRep ms' a'.1 = {m.a} := hrep_m m.a (by simp [MiddleData.block])
  have hrep_b : mqRep ms' b'.1 = {m.b} := hrep_m m.b (by simp [MiddleData.block])
  have hadj_of_triple : ∀ (u : MQVert ms') (hu : u.1 ∈ m.triple) (v : MQVert ms'),
      J'.Adj u v ↔ (crossingGraph H c).Adj u.1 v.1 := by
    intro u hu v
    have hub : u.1 ∈ m.block := by simp [MiddleData.block, MiddleData.triple] at hu ⊢; tauto
    constructor
    · rintro ⟨_, x0, hx0, y0, hy0, hF⟩
      rw [hrep_m u.1 hub, Finset.mem_singleton] at hx0; subst hx0
      have hy0b : y0 ∈ m.block := m.F_adj_mem_block_of_mem_triple hu hF
      have hv_nm : ∀ i : Fin n, v.1 ≠ (ms' i).a := by
        intro i hvi
        rw [hvi, mqRep_merged ms' hdisj' i] at hy0
        have hy0_i : y0 ∈ (ms' i).block := by
          simp only [MiddleData.block, Finset.mem_insert, Finset.mem_singleton] at hy0 ⊢; tauto
        exact Finset.disjoint_left.mp (hdisj (Fin.last n) i.castSucc (Fin.ne_of_gt i.is_lt)) hy0b hy0_i
      rw [mqRep_nonmerged ms' hv_nm, Finset.mem_singleton] at hy0; subst hy0
      exact hF
    · intro hF
      refine ⟨fun h => (crossingGraph H c).ne_of_adj hF (congrArg Subtype.val h),
        u.1, by simp [mqRep], v.1, by simp [mqRep], hF⟩
  have hxt : x'.1 ∈ m.triple := by simp [x', MiddleData.triple]
  have hrt : r'.1 ∈ m.triple := by simp [r', MiddleData.triple]
  have hyt : y'.1 ∈ m.triple := by simp [y', MiddleData.triple]
  have hxr' : J'.Adj x' r' := (hadj_of_triple x' hxt r').mpr m.hxr
  have hry' : J'.Adj r' y' := (hadj_of_triple r' hrt y').mpr m.hry
  have hxa' : J'.Adj x' a' := (hadj_of_triple x' hxt a').mpr m.hxa
  have hyb' : J'.Adj y' b' := (hadj_of_triple y' hyt b').mpr m.hyb
  have hxy' : x' ≠ y' := fun h => m.hxy (congrArg Subtype.val h)
  have har' : a' ≠ r' := fun h => m.har (congrArg Subtype.val h)
  have hbr' : b' ≠ r' := fun h => m.hbr (congrArg Subtype.val h)
  have hab' : a' ≠ b' := fun h => m.hab (congrArg Subtype.val h)
  have hdx' : J'.degree x' = 2 := by
    have hnb : J'.neighborFinset x' = {r', a'} := by
      ext v
      rw [SimpleGraph.mem_neighborFinset, hadj_of_triple x' hxt v]
      rw [← SimpleGraph.mem_neighborFinset, m.neighborFinset_F_x]
      simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff]
      rfl
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_pair har'.symm]
  have hdr' : J'.degree r' = 2 := by
    have hnb : J'.neighborFinset r' = {x', y'} := by
      ext v
      rw [SimpleGraph.mem_neighborFinset, hadj_of_triple r' hrt v]
      rw [← SimpleGraph.mem_neighborFinset, m.neighborFinset_F_r]
      simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff]
      rfl
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_pair hxy']
  have hdy' : J'.degree y' = 2 := by
    have hnb : J'.neighborFinset y' = {r', b'} := by
      ext v
      rw [SimpleGraph.mem_neighborFinset, hadj_of_triple y' hyt v]
      rw [← SimpleGraph.mem_neighborFinset, m.neighborFinset_F_y]
      simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff]
      rfl
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_pair hbr'.symm]
  have hdel_split : ∀ v : V, v ∈ mqDel ms ↔ v ∈ mqDel ms' ∨ v ∈ ({m.x, m.r, m.y, m.b} : Finset V) := by
    intro v
    simp only [mqDel, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      revert hi
      refine Fin.lastCases (fun hi => Or.inr hi) (fun j hi => Or.inl ⟨j, hi⟩) i
    · rintro (⟨j, hj⟩ | hm)
      · exact ⟨j.castSucc, hj⟩
      · exact ⟨Fin.last n, hm⟩
  have hrep_split : ∀ v : V, v ∉ mqDel ms →
      (v = m.a → mqRep ms v = {m.a, m.b}) ∧
      (v ≠ m.a → mqRep ms v = mqRep ms' v) := by
    intro v _
    constructor
    · rintro rfl; exact mqRep_merged ms hdisj (Fin.last n)
    · intro hne
      ext z
      simp only [mqRep, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro (rfl | ⟨i, hi⟩)
        · exact Or.inl rfl
        · revert hi
          refine Fin.lastCases (fun hi => by simp [m, hne] at hi) (fun j hi => Or.inr ⟨j, hi⟩) i
      · rintro (rfl | ⟨j, hj⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨j.castSucc, hj⟩
  let toFun : {u : MQVert ms' // u ∉ ({x', r', y', b'} : Finset (MQVert ms'))} → MQVert ms :=
    fun u => ⟨u.1.1, by
      rw [hdel_split]; push Not
      refine ⟨u.1.2, ?_⟩
      intro hm
      apply u.2
      simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at hm ⊢
      exact hm⟩
  let invFun : MQVert ms → {u : MQVert ms' // u ∉ ({x', r', y', b'} : Finset (MQVert ms'))} :=
    fun v => ⟨⟨v.1, fun h => v.2 ((hdel_split v.1).mpr (Or.inl h))⟩, by
      intro hm
      apply v.2
      rw [hdel_split]; right
      simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at hm ⊢
      exact hm⟩
  have hiso : tripleQuotientGraph J' x' r' y' a' b' ≃g multiQuotGraph ms :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun u => Subtype.ext (Subtype.ext rfl)
      right_inv := fun v => Subtype.ext rfl
      map_rel_iff' := by
        intro u v
        have hneq_iff : toFun u ≠ toFun v ↔ u ≠ v := by
          constructor
          · intro h heq; exact h (heq ▸ rfl)
          · intro h heq
            have hval : u.1.1 = v.1.1 := congrArg (Subtype.val : MQVert ms → V) heq
            exact h (Subtype.ext (Subtype.ext hval))
        change (toFun u ≠ toFun v ∧
            ∃ x0 ∈ mqRep ms u.1.1, ∃ y0 ∈ mqRep ms v.1.1, (crossingGraph H c).Adj x0 y0) ↔
          (u ≠ v ∧ if u.1 = a' then (J'.Adj a' v.1 ∨ J'.Adj b' v.1)
            else if v.1 = a' then (J'.Adj u.1 a' ∨ J'.Adj u.1 b')
            else J'.Adj u.1 v.1)
        by_cases huv : u = v
        · subst huv; simp [toFun]
        have hne_to : toFun u ≠ toFun v := hneq_iff.mpr huv
        have hne_1 : u.1 ≠ v.1 := fun h => huv (Subtype.ext h)
        have hu_nm : u.1.1 ≠ m.b := fun h => u.2 (by simp [b', Subtype.ext_iff, h])
        have hv_nm : v.1.1 ≠ m.b := fun h => v.2 (by simp [b', Subtype.ext_iff, h])
        have hsimp_and : ∀ P Q : Prop, (P ↔ Q) → ((toFun u ≠ toFun v ∧ P) ↔ (u ≠ v ∧ Q)) :=
          fun _ _ h => ⟨fun ⟨_, hp⟩ => ⟨huv, h.mp hp⟩, fun ⟨_, hq⟩ => ⟨hne_to, h.mpr hq⟩⟩
        apply hsimp_and
        by_cases hua : u.1 = a'
        · have hva : v.1 ≠ a' := fun h => hne_1 (hua.trans h.symm)
          have hua1 : u.1.1 = m.a := congrArg Subtype.val hua
          have hva1 : v.1.1 ≠ m.a := fun h => hva (Subtype.ext h)
          rw [if_pos hua, (hrep_split u.1.1 (toFun u).2).1 hua1,
            (hrep_split v.1.1 (toFun v).2).2 hva1]
          have hbv : b' ≠ v.1 := fun h => hv_nm (congrArg Subtype.val h).symm
          have hav : a' ≠ v.1 := hva.symm
          constructor
          · rintro ⟨x0, hx0, y0, hy0, hF⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx0
            rcases hx0 with rfl | rfl
            · exact Or.inl ⟨hav, m.a, by rw [hrep_a]; simp, y0, hy0, hF⟩
            · exact Or.inr ⟨hbv, m.b, by rw [hrep_b]; simp, y0, hy0, hF⟩
          · rintro (⟨_, x0, hx0, y0, hy0, hF⟩ | ⟨_, x0, hx0, y0, hy0, hF⟩)
            · rw [hrep_a, Finset.mem_singleton] at hx0; subst hx0
              exact ⟨m.a, by simp, y0, hy0, hF⟩
            · rw [hrep_b, Finset.mem_singleton] at hx0; subst hx0
              exact ⟨m.b, by simp, y0, hy0, hF⟩
        · by_cases hva : v.1 = a'
          · have hua1 : u.1.1 ≠ m.a := fun h => hua (Subtype.ext h)
            have hva1 : v.1.1 = m.a := congrArg Subtype.val hva
            rw [if_neg hua, if_pos hva, (hrep_split u.1.1 (toFun u).2).2 hua1,
              (hrep_split v.1.1 (toFun v).2).1 hva1]
            have hub : u.1 ≠ b' := fun h => hu_nm (congrArg Subtype.val h)
            constructor
            · rintro ⟨x0, hx0, y0, hy0, hF⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hy0
              rcases hy0 with rfl | rfl
              · exact Or.inl ⟨hua, x0, hx0, m.a, by rw [hrep_a]; simp, hF⟩
              · exact Or.inr ⟨hub, x0, hx0, m.b, by rw [hrep_b]; simp, hF⟩
            · rintro (⟨_, x0, hx0, y0, hy0, hF⟩ | ⟨_, x0, hx0, y0, hy0, hF⟩)
              · rw [hrep_a, Finset.mem_singleton] at hy0; subst hy0
                exact ⟨x0, hx0, m.a, by simp, hF⟩
              · rw [hrep_b, Finset.mem_singleton] at hy0; subst hy0
                exact ⟨x0, hx0, m.b, by simp, hF⟩
          · have hua1 : u.1.1 ≠ m.a := fun h => hua (Subtype.ext h)
            have hva1 : v.1.1 ≠ m.a := fun h => hva (Subtype.ext h)
            rw [if_neg hua, if_neg hva, (hrep_split u.1.1 (toFun u).2).2 hua1,
              (hrep_split v.1.1 (toFun v).2).2 hva1]
            exact ⟨fun h => ⟨hne_1, h⟩, fun h => h.2⟩ }
  exact ⟨hx', hr', hy', ha', hb', hxr', hry', hxy', hdx', hdr', hdy', hxa', hyb', har', hbr', hab',
    ⟨hiso⟩⟩

/-- Connectedness of the simultaneous multi-block quotient graph. -/
private lemma multiQuotGraph_connected {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {c : V → Bool}
    (hconn : (crossingGraph H c).Connected) :
    ∀ {n : ℕ} (ms : Fin n → MiddleData H c),
      (∀ i j : Fin n, i ≠ j → Disjoint (ms i).block (ms j).block) →
      (multiQuotGraph ms).Connected := by
  intro n
  induction n with
  | zero =>
    intro ms _
    have hdel0 : mqDel ms = ∅ := by simp [mqDel]
    let e : crossingGraph H c ≃g multiQuotGraph ms :=
      { toFun := fun v => ⟨v, by rw [hdel0]; simp⟩
        invFun := fun u => u.1
        left_inv := fun _ => rfl
        right_inv := fun _ => Subtype.ext rfl
        map_rel_iff' := by
          intro u v
          change (⟨u, _⟩ ≠ (⟨v, _⟩ : MQVert ms) ∧
              ∃ x ∈ mqRep ms u, ∃ y ∈ mqRep ms v, (crossingGraph H c).Adj x y) ↔
            (crossingGraph H c).Adj u v
          have hrep : ∀ z, mqRep ms z = {z} := fun z => mqRep_nonmerged ms (fun i => i.elim0)
          simp only [hrep, Finset.mem_singleton, exists_eq_left, ne_eq, Subtype.mk.injEq]
          exact ⟨fun h => h.2, fun h => ⟨(crossingGraph H c).ne_of_adj h, h⟩⟩ }
    exact e.connected_iff.mp hconn
  | succ n ih =>
    intro ms hdisj
    let ms' : Fin n → MiddleData H c := fun i => ms i.castSucc
    have hdisj' : ∀ i j : Fin n, i ≠ j → Disjoint (ms' i).block (ms' j).block :=
      fun i j hij => hdisj i.castSucc j.castSucc (fun h => hij (Fin.castSucc_injective n h))
    have hconn' : (multiQuotGraph ms').Connected := ih ms' hdisj'
    obtain ⟨hx', hr', hy', ha', hb', hxr', hry', hxy', hdx', hdr', hdy', hxa', hyb',
      har', hbr', hab', ⟨hiso⟩⟩ := multiQuotGraph_step ms hdisj
    have hconn_step := tripleQuotientGraph_connected (fun _ _ => multiQuotGraph_bipartite ms') hconn'
      hxr' hry' hxy' hdx' hdr' hdy' hxa' hyb' har' hbr' hab'
    exact hiso.connected_iff.mp hconn_step

/-- Lifting a total dominating set of `multiQuotGraph ms` back to `crossingGraph H c` at cost
`+ 2 * n`. -/
private lemma multiQuotGraph_lift {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {c : V → Bool} :
    ∀ {n : ℕ} (ms : Fin n → MiddleData H c),
      (∀ i j : Fin n, i ≠ j → Disjoint (ms i).block (ms j).block) →
      ∀ {D_J : Finset (MQVert ms)}, IsTotalDominatingSet (multiQuotGraph ms) D_J →
      ∃ D_F : Finset V, IsTotalDominatingSet (crossingGraph H c) D_F ∧
        D_F.card ≤ D_J.card + 2 * n := by
  intro n
  induction n with
  | zero =>
    intro ms _ D_J hDJ
    have hdel0 : mqDel ms = ∅ := by simp [mqDel]
    refine ⟨D_J.image Subtype.val, ?_, ?_⟩
    · intro v
      obtain ⟨d, hdJ, hdv⟩ := hDJ ⟨v, by rw [hdel0]; simp⟩
      obtain ⟨_, x, hx, y, hy, hF⟩ := hdv
      have hrep : ∀ z, mqRep ms z = {z} := fun z => mqRep_nonmerged ms (fun i => i.elim0)
      rw [hrep, Finset.mem_singleton] at hx hy
      subst hx; subst hy
      exact ⟨d.1, Finset.mem_image.mpr ⟨d, hdJ, rfl⟩, hF⟩
    · simp [Finset.card_image_le]
  | succ n ih =>
    intro ms hdisj D_J hDJ
    let ms' : Fin n → MiddleData H c := fun i => ms i.castSucc
    have hdisj' : ∀ i j : Fin n, i ≠ j → Disjoint (ms' i).block (ms' j).block :=
      fun i j hij => hdisj i.castSucc j.castSucc (fun h => hij (Fin.castSucc_injective n h))
    obtain ⟨hx', hr', hy', ha', hb', hxr', hry', _, _, _, _, hxa', hyb',
      har', _, hab', ⟨hiso⟩⟩ := multiQuotGraph_step ms hdisj
    let D_step := D_J.image hiso.symm
    have hD_step : ∀ u, ∃ d ∈ D_step,
        (tripleQuotientGraph (multiQuotGraph ms') ⟨_, hx'⟩ ⟨_, hr'⟩ ⟨_, hy'⟩ ⟨_, ha'⟩ ⟨_, hb'⟩).Adj d u := by
      intro u
      obtain ⟨d, hdJ, hdu⟩ := hDJ (hiso u)
      refine ⟨hiso.symm d, Finset.mem_image.mpr ⟨d, hdJ, rfl⟩, ?_⟩
      exact (hiso.map_rel_iff).mp (by simpa using hdu)
    obtain ⟨D', hD'cov, hD'card, _, _⟩ :=
      bipartite_triple_quotient_lift (fun _ _ => multiQuotGraph_bipartite ms') hxr' hry' hxa' hyb' har' hab' hD_step
    obtain ⟨D_F, hDFcov, hDFcard⟩ := ih ms' hdisj' hD'cov
    refine ⟨D_F, hDFcov, ?_⟩
    have hcard_step : D_step.card ≤ D_J.card := Finset.card_image_le
    omega

/-- Non-merged degree and neighborhood structure in `multiQuotGraph ms`. -/
private lemma mq_nonmerged_degree_cases {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {c : V → Bool}
    {n : ℕ} (ms : Fin n → MiddleData H c)
    (hdisj : ∀ i j : Fin n, i ≠ j → Disjoint (ms i).block (ms j).block)
    (hcommon : ∀ i : Fin n, ∀ v : V, v ∉ (ms i).block →
      (crossingGraph H c).Adj (ms i).a v → (crossingGraph H c).Adj (ms i).b v →
      (crossingGraph H c).degree v = 3 ∧ H.degree v = 3 ∧ (noncrossingGraph H c).degree v = 0)
    (hminF : ∀ v : V, 2 ≤ (crossingGraph H c).degree v)
    {u : MQVert ms} (hnm : ∀ i : Fin n, u.1 ≠ (ms i).a) :
    2 ≤ (multiQuotGraph ms).degree u ∧
    ((multiQuotGraph ms).degree u = 2 →
      (crossingGraph H c).degree u.1 = 2 ∨
      ((crossingGraph H c).degree u.1 = 3 ∧ H.degree u.1 = 3 ∧ (noncrossingGraph H c).degree u.1 = 0 ∧
        ∃ i : Fin n,
          (crossingGraph H c).Adj (ms i).a u.1 ∧ (crossingGraph H c).Adj (ms i).b u.1 ∧
          ∀ v : MQVert ms, (multiQuotGraph ms).Adj u v →
            v ≠ mqMerged ms hdisj i →
            ∀ w : MQVert ms, (multiQuotGraph ms).Adj u w →
              w ≠ mqMerged ms hdisj i → w = v)) := by
  let F := crossingGraph H c
  let J := multiQuotGraph ms
  have hnb_u : ∀ i : Fin n, u.1 ∉ (ms i).block := (mq_nonmerged_iff_not_mem_block ms u).mp hnm
  have hrep_u : mqRep ms u.1 = {u.1} := mqRep_nonmerged ms hnm
  have hadj_iff : ∀ v : MQVert ms, J.Adj u v ↔ ∃ z ∈ mqRep ms v.1, F.Adj u.1 z := by
    intro v
    constructor
    · rintro ⟨_, x, hx, y, hy, hF⟩
      rw [hrep_u, Finset.mem_singleton] at hx; subst hx
      exact ⟨y, hy, hF⟩
    · rintro ⟨z, hz, hF⟩
      have hne : u ≠ v := by
        intro heq; subst heq
        rw [hrep_u, Finset.mem_singleton] at hz; subst hz
        exact F.ne_of_adj hF rfl
      exact ⟨hne, u.1, by simp [hrep_u], z, hz, hF⟩
  have hpart : F.neighborFinset u.1 =
      (J.neighborFinset u).biUnion (fun v => F.neighborFinset u.1 ∩ mqRep ms v.1) := by
    ext z
    simp only [Finset.mem_biUnion, SimpleGraph.mem_neighborFinset, Finset.mem_inter]
    constructor
    · intro hFz
      have hz_nt : ∀ i : Fin n, z ∉ (ms i).triple := by
        intro i hzt
        exact hnb_u i ((ms i).F_adj_mem_block_of_mem_triple hzt (F.symm.symm _ _ hFz))
      obtain ⟨v, hv⟩ := mqRep_cover ms hdisj hz_nt
      exact ⟨v, (hadj_iff v).mpr ⟨z, hv, hFz⟩, hFz, hv⟩
    · rintro ⟨_, _, hFz, _⟩; exact hFz
  have hsum : F.degree u.1 =
      ∑ v ∈ J.neighborFinset u, (F.neighborFinset u.1 ∩ mqRep ms v.1).card := by
    have hcard_eq : (F.neighborFinset u.1).card =
        ((J.neighborFinset u).biUnion (fun v => F.neighborFinset u.1 ∩ mqRep ms v.1)).card :=
      congrArg Finset.card hpart
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hcard_eq
    rw [hcard_eq, Finset.card_biUnion]
    intro v₁ _ v₂ _ hne
    exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (mqRep_disjoint ms hdisj hne)
  have hterm_pos : ∀ v ∈ J.neighborFinset u, 1 ≤ (F.neighborFinset u.1 ∩ mqRep ms v.1).card := by
    intro v hv
    obtain ⟨z, hz, hFz⟩ := (hadj_iff v).mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hv)
    exact Finset.card_pos.mpr ⟨z, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hFz, hz⟩⟩
  have hterm_le2 : ∀ v ∈ J.neighborFinset u, (F.neighborFinset u.1 ∩ mqRep ms v.1).card ≤ 2 := by
    intro v _
    calc (F.neighborFinset u.1 ∩ mqRep ms v.1).card
        ≤ (mqRep ms v.1).card := Finset.card_le_card Finset.inter_subset_right
      _ ≤ 2 := by
        by_cases hv : ∃ i, v.1 = (ms i).a
        · obtain ⟨i, hvi⟩ := hv
          rw [hvi, mqRep_merged ms hdisj i]
          exact Finset.card_le_two
        · push Not at hv
          rw [mqRep_nonmerged ms hv, Finset.card_singleton]; omega
  by_cases hex2 : ∃ v ∈ J.neighborFinset u, 2 ≤ (F.neighborFinset u.1 ∩ mqRep ms v.1).card
  · obtain ⟨v₀, hv₀J, hv₀2⟩ := hex2
    have hv₀_merged : ∃ i : Fin n, v₀ = mqMerged ms hdisj i := by
      by_contra hno; push Not at hno
      have hv₀_nm : ∀ i : Fin n, v₀.1 ≠ (ms i).a := fun i heq => hno i (Subtype.ext heq)
      have hle1 : (F.neighborFinset u.1 ∩ mqRep ms v₀.1).card ≤ 1 := by
        calc (F.neighborFinset u.1 ∩ mqRep ms v₀.1).card
            ≤ (mqRep ms v₀.1).card := Finset.card_le_card Finset.inter_subset_right
          _ = 1 := by rw [mqRep_nonmerged ms hv₀_nm, Finset.card_singleton]
      omega
    obtain ⟨i, rfl⟩ := hv₀_merged
    have hrep_i : mqRep ms (mqMerged ms hdisj i).1 = {(ms i).a, (ms i).b} :=
      mqRep_merged ms hdisj i
    have heq_ab : F.neighborFinset u.1 ∩ {(ms i).a, (ms i).b} = {(ms i).a, (ms i).b} := by
      apply Finset.eq_of_subset_of_card_le Finset.inter_subset_right
      rw [Finset.card_pair (ms i).hab]
      simpa [hrep_i] using hv₀2
    have hau : F.Adj (ms i).a u.1 :=
      F.symm.symm _ _ ((SimpleGraph.mem_neighborFinset _ _ _).mp
        ((Finset.mem_inter.mp (heq_ab.symm ▸ Finset.mem_insert_self _ _)).1))
    have hbu : F.Adj (ms i).b u.1 :=
      F.symm.symm _ _ ((SimpleGraph.mem_neighborFinset _ _ _).mp
        ((Finset.mem_inter.mp (heq_ab.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1))
    obtain ⟨huF3, huH3, huN0⟩ := hcommon i u.1 (hnb_u i) hau hbu
    have hrest : ∑ v ∈ (J.neighborFinset u).erase (mqMerged ms hdisj i),
        (F.neighborFinset u.1 ∩ mqRep ms v.1).card = 1 := by
      have hadd := Finset.add_sum_erase (J.neighborFinset u)
        (fun v => (F.neighborFinset u.1 ∩ mqRep ms v.1).card) hv₀J
      have hcard0 : (F.neighborFinset u.1 ∩ mqRep ms (mqMerged ms hdisj i).1).card = 2 := by
        rw [hrep_i, heq_ab, Finset.card_pair (ms i).hab]
      have huF3' : F.degree u.1 = 3 := huF3
      omega
    have hcard_rest : ((J.neighborFinset u).erase (mqMerged ms hdisj i)).card = 1 := by
      have hle : ((J.neighborFinset u).erase (mqMerged ms hdisj i)).card ≤
          ∑ v ∈ (J.neighborFinset u).erase (mqMerged ms hdisj i),
            (F.neighborFinset u.1 ∩ mqRep ms v.1).card := by
        calc ((J.neighborFinset u).erase (mqMerged ms hdisj i)).card
            = ∑ _ ∈ (J.neighborFinset u).erase (mqMerged ms hdisj i), 1 := by simp
          _ ≤ _ := Finset.sum_le_sum (fun v hv => hterm_pos v (Finset.mem_of_mem_erase hv))
      have hne_empty : ((J.neighborFinset u).erase (mqMerged ms hdisj i)).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        simp [hempty] at hrest
      have hpos : 1 ≤ ((J.neighborFinset u).erase (mqMerged ms hdisj i)).card :=
        Finset.card_pos.mpr hne_empty
      omega
    have hJdeg : (multiQuotGraph ms).degree u = 2 := by
      change J.degree u = 2
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have := Finset.card_erase_add_one hv₀J
      omega
    refine ⟨by omega, fun _ => Or.inr ⟨huF3, huH3, huN0, i, hau, hbu, ?_⟩⟩
    intro v huv hvne w huw hwne
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard_rest
    have hv_mem : v ∈ (J.neighborFinset u).erase (mqMerged ms hdisj i) :=
      Finset.mem_erase.mpr ⟨hvne, (SimpleGraph.mem_neighborFinset _ _ _).mpr huv⟩
    have hw_mem : w ∈ (J.neighborFinset u).erase (mqMerged ms hdisj i) :=
      Finset.mem_erase.mpr ⟨hwne, (SimpleGraph.mem_neighborFinset _ _ _).mpr huw⟩
    rw [hz, Finset.mem_singleton] at hv_mem hw_mem
    exact hw_mem.trans hv_mem.symm
  · push Not at hex2
    have heq1 : ∀ v ∈ J.neighborFinset u, (F.neighborFinset u.1 ∩ mqRep ms v.1).card = 1 := by
      intro v hv
      have h1 := hterm_pos v hv
      have h2 := hex2 v hv
      omega
    have hdeg_eq : (crossingGraph H c).degree u.1 = (multiQuotGraph ms).degree u := by
      change F.degree u.1 = J.degree u
      rw [hsum, Finset.sum_congr rfl heq1]
      simp [SimpleGraph.card_neighborFinset_eq_degree]
    have hge2 := hminF u.1
    exact ⟨by omega, fun h2 => Or.inl (by omega)⟩

/-- Crossing edges between two disjoint blocks `m₁.block, m₂.block` with no inter-block
noncrossing edges is at most `2`. -/
private lemma crossEdges_F_blocks_le_two {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {c : V → Bool}
    (htf : H.CliqueFree 3) (hmax : IsMaxCut H c)
    (m₁ m₂ : MiddleData H c)
    (hdisj : Disjoint m₁.block m₂.block)
    (hnoN : crossEdges (noncrossingGraph H c) m₁.block m₂.block = 0) :
    crossEdges (crossingGraph H c) m₁.block m₂.block ≤ 2 := by
  have hloss := switchLoss_union_disjoint H c hdisj
  rw [m₁.block_switchLoss htf, m₂.block_switchLoss htf, hnoN] at hloss
  have hnn := switchLoss_nonneg hmax (m₁.block ∪ m₂.block)
  omega

/-- Crossing edges from `m.block` to any set `S` disjoint from `m.block` equals crossing edges
from `{m.a, m.b}` to `S` (since `m.triple` has all `F`-neighbors inside `m.block`). -/
private lemma MiddleData.crossEdges_F_block_eq_ab {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {c : V → Bool}
    (m : MiddleData H c) {S : Finset V} (hdisj : Disjoint m.block S) :
    crossEdges (crossingGraph H c) m.block S = crossEdges (crossingGraph H c) {m.a, m.b} S := by
  have hbu : m.block = m.triple ∪ {m.a, m.b} := by
    ext v; simp only [MiddleData.block, MiddleData.triple, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton]; tauto
  have hd_ta : Disjoint m.triple ({m.a, m.b} : Finset V) := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    simp only [MiddleData.triple, Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
    rcases hv1 with rfl | rfl | rfl <;> rcases hv2 with h | h
    · exact m.hxa_ne h
    · exact m.hxb_ne h
    · exact m.har h.symm
    · exact m.hbr h.symm
    · exact m.hya_ne h
    · exact m.hyb_ne h
  rw [hbu, crossEdges_union_left (crossingGraph H c) m.triple {m.a, m.b} S hd_ta]
  have hz : crossEdges (crossingGraph H c) m.triple S = 0 := by
    apply crossEdges_eq_zero
    intro u hu v hv huv
    exact Finset.disjoint_left.mp hdisj (m.F_adj_mem_block_of_mem_triple hu huv) hv
  omega

/-- Outgoing crossing edges from `{m.a, m.b}` into `multiQuotGraph ms` neighbors of `q_i` sum to `4`. -/
private lemma mq_merged_sum_crossEdges {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {c : V → Bool}
    {n : ℕ} (ms : Fin n → MiddleData H c)
    (hdisj : ∀ i j : Fin n, i ≠ j → Disjoint (ms i).block (ms j).block)
    (i : Fin n) :
    ∑ v ∈ (multiQuotGraph ms).neighborFinset (mqMerged ms hdisj i),
      crossEdges (crossingGraph H c) {(ms i).a, (ms i).b} (mqRep ms v.1) = 4 := by
  let F := crossingGraph H c
  let J := multiQuotGraph ms
  let qi := mqMerged ms hdisj i
  have hrep_qi : mqRep ms qi.1 = {(ms i).a, (ms i).b} := mqRep_merged ms hdisj i
  have hpart_a : (F.neighborFinset (ms i).a).erase (ms i).x =
      (J.neighborFinset qi).biUnion (fun v => F.neighborFinset (ms i).a ∩ mqRep ms v.1) := by
    ext z
    simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset, Finset.mem_biUnion, Finset.mem_inter]
    constructor
    · rintro ⟨hzx, haz⟩
      have hz_nt : ∀ j : Fin n, z ∉ (ms j).triple := by
        intro j hzt
        by_cases hij : j = i
        · cases hij
          simp only [MiddleData.triple, Finset.mem_insert, Finset.mem_singleton] at hzt
          rcases hzt with rfl | rfl | rfl
          · exact hzx rfl
          · exact haz.2 (ms i).ca_eq_cr
          · have hmem : (ms i).a ∈ F.neighborFinset (ms i).y :=
              (SimpleGraph.mem_neighborFinset _ _ _).mpr (F.symm.symm _ _ haz)
            rw [(ms i).neighborFinset_F_y] at hmem
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h | h
            · exact (ms i).har h
            · exact (ms i).hab h
        · exact Finset.disjoint_left.mp (hdisj i j (Ne.symm hij))
            (by simp [MiddleData.block])
            ((ms j).F_adj_mem_block_of_mem_triple hzt (F.symm.symm _ _ haz))
      obtain ⟨v, hv⟩ := mqRep_cover ms hdisj hz_nt
      have hne : qi ≠ v := by
        intro heq; subst heq
        rw [hrep_qi] at hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact F.ne_of_adj haz rfl
        · exact haz.2 ((ms i).ca_eq_cr.trans (ms i).cb_eq_cr.symm)
      refine ⟨v, ⟨hne, (ms i).a, by rw [hrep_qi]; simp, z, hv, haz⟩, haz, hv⟩
    · rintro ⟨v, hvJ, haz, hzv⟩
      refine ⟨?_, haz⟩
      rintro rfl
      have hv_ne : qi ≠ v := J.ne_of_adj hvJ
      have hnd : (ms i).x ∉ mqRep ms v.1 := by
        intro hx
        by_cases hv : ∃ j, v.1 = (ms j).a
        · obtain ⟨j, hvj⟩ := hv
          rw [hvj, mqRep_merged ms hdisj j] at hx
          have hxb : (ms i).x ∈ (ms j).block := by
            simp only [MiddleData.block, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
          by_cases hij : i = j
          · subst hij; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with h | h
            · exact (ms i).hxa_ne h
            · exact (ms i).hxb_ne h
          · exact Finset.disjoint_left.mp (hdisj i j hij) (by simp [MiddleData.block]) hxb
        · push Not at hv
          rw [mqRep_nonmerged ms hv, Finset.mem_singleton] at hx
          exact v.2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp [hx]⟩)
      exact hnd hzv
  have hpart_b : (F.neighborFinset (ms i).b).erase (ms i).y =
      (J.neighborFinset qi).biUnion (fun v => F.neighborFinset (ms i).b ∩ mqRep ms v.1) := by
    ext z
    simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset, Finset.mem_biUnion, Finset.mem_inter]
    constructor
    · rintro ⟨hzy, hbz⟩
      have hz_nt : ∀ j : Fin n, z ∉ (ms j).triple := by
        intro j hzt
        by_cases hij : j = i
        · cases hij
          simp only [MiddleData.triple, Finset.mem_insert, Finset.mem_singleton] at hzt
          rcases hzt with rfl | rfl | rfl
          · have hmem : (ms i).b ∈ F.neighborFinset (ms i).x :=
              (SimpleGraph.mem_neighborFinset _ _ _).mpr (F.symm.symm _ _ hbz)
            rw [(ms i).neighborFinset_F_x] at hmem
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h | h
            · exact (ms i).hbr h
            · exact (ms i).hab h.symm
          · exact hbz.2 (ms i).cb_eq_cr
          · exact hzy rfl
        · exact Finset.disjoint_left.mp (hdisj i j (Ne.symm hij))
            (by simp [MiddleData.block])
            ((ms j).F_adj_mem_block_of_mem_triple hzt (F.symm.symm _ _ hbz))
      obtain ⟨v, hv⟩ := mqRep_cover ms hdisj hz_nt
      have hne : qi ≠ v := by
        intro heq; subst heq
        rw [hrep_qi] at hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact hbz.2 ((ms i).cb_eq_cr.trans (ms i).ca_eq_cr.symm)
        · exact F.ne_of_adj hbz rfl
      refine ⟨v, ⟨hne, (ms i).b, by rw [hrep_qi]; simp, z, hv, hbz⟩, hbz, hv⟩
    · rintro ⟨v, hvJ, hbz, hzv⟩
      refine ⟨?_, hbz⟩
      rintro rfl
      have hnd : (ms i).y ∉ mqRep ms v.1 := by
        intro hy
        by_cases hv : ∃ j, v.1 = (ms j).a
        · obtain ⟨j, hvj⟩ := hv
          rw [hvj, mqRep_merged ms hdisj j] at hy
          have hyb : (ms i).y ∈ (ms j).block := by
            simp only [MiddleData.block, Finset.mem_insert, Finset.mem_singleton] at hy ⊢; tauto
          by_cases hij : i = j
          · subst hij; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with h | h
            · exact (ms i).hya_ne h
            · exact (ms i).hyb_ne h
          · exact Finset.disjoint_left.mp (hdisj i j hij) (by simp [MiddleData.block]) hyb
        · push Not at hv
          rw [mqRep_nonmerged ms hv, Finset.mem_singleton] at hy
          exact v.2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp [hy]⟩)
      exact hnd hzv
  have hsum_a : ∑ v ∈ J.neighborFinset qi, (F.neighborFinset (ms i).a ∩ mqRep ms v.1).card = 2 := by
    rw [← Finset.card_biUnion]
    · rw [← hpart_a, Finset.card_erase_of_mem, SimpleGraph.card_neighborFinset_eq_degree, (ms i).haF]
      exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (F.symm.symm _ _ (ms i).hxa)
    · intro v₁ _ v₂ _ hne
      exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (mqRep_disjoint ms hdisj hne)
  have hsum_b : ∑ v ∈ J.neighborFinset qi, (F.neighborFinset (ms i).b ∩ mqRep ms v.1).card = 2 := by
    rw [← Finset.card_biUnion]
    · rw [← hpart_b, Finset.card_erase_of_mem, SimpleGraph.card_neighborFinset_eq_degree, (ms i).hbF]
      exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (F.symm.symm _ _ (ms i).hyb)
    · intro v₁ _ v₂ _ hne
      exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (mqRep_disjoint ms hdisj hne)
  have hsplit : ∀ v ∈ J.neighborFinset qi,
      crossEdges F {(ms i).a, (ms i).b} (mqRep ms v.1) =
        (F.neighborFinset (ms i).a ∩ mqRep ms v.1).card +
        (F.neighborFinset (ms i).b ∩ mqRep ms v.1).card := by
    intro v _
    unfold crossEdges
    rw [Finset.sum_pair (ms i).hab]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, hsum_a, hsum_b]

/-- Every merged vertex `q_i` has `2 ≤ J.degree q_i`, and if `J.degree q_i = 2` then `(ms i).a`
and `(ms i).b` share two distinct non-merged high common crossing neighbors `u₁, u₂` outside all
blocks. -/
private lemma mq_merged_degree_ge_three_or_twins {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {c : V → Bool}
    (htf : H.CliqueFree 3) (hmax : IsMaxCut H c)
    {n : ℕ} (ms : Fin n → MiddleData H c)
    (hdisj : ∀ i j : Fin n, i ≠ j → Disjoint (ms i).block (ms j).block)
    (hnoN : ∀ i j : Fin n, i ≠ j → crossEdges (noncrossingGraph H c) (ms i).block (ms j).block = 0)
    (hcommon : ∀ i : Fin n, ∀ v : V, v ∉ (ms i).block →
      (crossingGraph H c).Adj (ms i).a v → (crossingGraph H c).Adj (ms i).b v →
      (crossingGraph H c).degree v = 3 ∧ H.degree v = 3 ∧ (noncrossingGraph H c).degree v = 0)
    (i : Fin n) :
    2 ≤ (multiQuotGraph ms).degree (mqMerged ms hdisj i) ∧
    ((multiQuotGraph ms).degree (mqMerged ms hdisj i) = 2 →
      ∃ u₁ u₂ : V, u₁ ≠ u₂ ∧ (∀ j : Fin n, u₁ ∉ (ms j).block) ∧ (∀ j : Fin n, u₂ ∉ (ms j).block) ∧
        (crossingGraph H c).Adj (ms i).a u₁ ∧ (crossingGraph H c).Adj (ms i).b u₁ ∧
        (crossingGraph H c).Adj (ms i).a u₂ ∧ (crossingGraph H c).Adj (ms i).b u₂ ∧
        (crossingGraph H c).degree u₁ = 3 ∧ H.degree u₁ = 3 ∧ (noncrossingGraph H c).degree u₁ = 0 ∧
        (crossingGraph H c).degree u₂ = 3 ∧ H.degree u₂ = 3 ∧ (noncrossingGraph H c).degree u₂ = 0) := by
  let F := crossingGraph H c
  let N := noncrossingGraph H c
  let J := multiQuotGraph ms
  let qi := mqMerged ms hdisj i
  have hsum4 := mq_merged_sum_crossEdges ms hdisj i
  have hrep_qi : mqRep ms qi.1 = {(ms i).a, (ms i).b} := mqRep_merged ms hdisj i
  have hterm_pos : ∀ v ∈ J.neighborFinset qi,
      1 ≤ crossEdges F {(ms i).a, (ms i).b} (mqRep ms v.1) := by
    intro v hv
    obtain ⟨_, x, hx, y, hy, hF⟩ := (SimpleGraph.mem_neighborFinset _ _ _).mp hv
    rw [hrep_qi] at hx
    unfold crossEdges
    have hle : (F.neighborFinset x ∩ mqRep ms v.1).card ≤
        ∑ w ∈ ({(ms i).a, (ms i).b} : Finset V), (F.neighborFinset w ∩ mqRep ms v.1).card :=
      Finset.single_le_sum (f := fun w => (F.neighborFinset w ∩ mqRep ms v.1).card)
        (fun _ _ => Nat.zero_le _) hx
    have hpos : 0 < (F.neighborFinset x ∩ mqRep ms v.1).card :=
      Finset.card_pos.mpr ⟨y, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hF, hy⟩⟩
    omega
  have hterm_le2 : ∀ v ∈ J.neighborFinset qi,
      crossEdges F {(ms i).a, (ms i).b} (mqRep ms v.1) ≤ 2 := by
    intro v hv
    have hv_ne : v ≠ qi := (J.ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp hv)).symm
    by_cases hvm : ∃ j : Fin n, v.1 = (ms j).a
    · obtain ⟨j, hvj⟩ := hvm
      have hij : i ≠ j := fun h => hv_ne (Subtype.ext (by rw [hvj, ← h]; rfl))
      rw [hvj, mqRep_merged ms hdisj j, ← (ms i).crossEdges_F_block_eq_ab
        (Disjoint.mono_right (by intro z hz; simp [MiddleData.block] at hz ⊢; tauto) (hdisj i j hij)),
        crossEdges_comm, ← (ms j).crossEdges_F_block_eq_ab (hdisj i j hij).symm, crossEdges_comm]
      exact crossEdges_F_blocks_le_two htf hmax (ms i) (ms j) (hdisj i j hij) (hnoN i j hij)
    · push Not at hvm
      rw [mqRep_nonmerged ms hvm]
      unfold crossEdges
      rw [Finset.sum_pair (ms i).hab]
      have h1 : (F.neighborFinset (ms i).a ∩ {v.1}).card ≤ 1 := by
        calc _ ≤ ({v.1} : Finset V).card := Finset.card_le_card Finset.inter_subset_right
          _ = 1 := Finset.card_singleton _
      have h2 : (F.neighborFinset (ms i).b ∩ {v.1}).card ≤ 1 := by
        calc _ ≤ ({v.1} : Finset V).card := Finset.card_le_card Finset.inter_subset_right
          _ = 1 := Finset.card_singleton _
      omega
  have hge2 : 2 ≤ J.degree qi := by
    have hle : 4 ≤ 2 * J.degree qi := by
      calc 4 = ∑ v ∈ J.neighborFinset qi, crossEdges F {(ms i).a, (ms i).b} (mqRep ms v.1) := hsum4.symm
        _ ≤ ∑ _ ∈ J.neighborFinset qi, 2 := Finset.sum_le_sum hterm_le2
        _ = 2 * J.degree qi := by rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, smul_eq_mul, Nat.mul_comm]
    omega
  refine ⟨hge2, fun hdeg2 => ?_⟩
  have hcard2 : (J.neighborFinset qi).card = 2 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg2]
  obtain ⟨v₁, v₂, hv12, hpair⟩ := Finset.card_eq_two.mp hcard2
  have hv1J : v₁ ∈ J.neighborFinset qi := by rw [hpair]; simp
  have hv2J : v₂ ∈ J.neighborFinset qi := by rw [hpair]; simp
  have hc12 : crossEdges F {(ms i).a, (ms i).b} (mqRep ms v₁.1) = 2 ∧
      crossEdges F {(ms i).a, (ms i).b} (mqRep ms v₂.1) = 2 := by
    rw [hpair, Finset.sum_pair hv12] at hsum4
    change crossEdges F {(ms i).a, (ms i).b} (mqRep ms v₁.1) +
      crossEdges F {(ms i).a, (ms i).b} (mqRep ms v₂.1) = 4 at hsum4
    have hle1 := hterm_le2 v₁ hv1J
    have hle2 := hterm_le2 v₂ hv2J
    omega
  -- Helper: extract piece `S` for any neighbor `v ∈ {v₁, v₂}` with `crossF = 2`.
  have hpiece : ∀ v : MQVert ms, v ∈ J.neighborFinset qi →
      crossEdges F {(ms i).a, (ms i).b} (mqRep ms v.1) = 2 →
      ∃ S : Finset V, Disjoint (ms i).block S ∧
        crossEdges F (ms i).block S = 2 ∧
        crossEdges N (ms i).block S = 0 ∧
        (∀ z ∈ S, (∃ j : Fin n, v.1 = (ms j).a ∧ S = (ms j).block) ∨
          ((∀ j : Fin n, v.1 ≠ (ms j).a) ∧ S = {v.1})) ∧
        (switchLoss H c S = if ∃ j : Fin n, v.1 = (ms j).a then 2 else 3) ∧
        ((∀ j : Fin n, v.1 ≠ (ms j).a) →
          F.Adj (ms i).a v.1 ∧ F.Adj (ms i).b v.1 ∧
          F.degree v.1 = 3 ∧ H.degree v.1 = 3 ∧ N.degree v.1 = 0) := by
    intro v hvJ hce2
    have hv_ne : v ≠ qi := (J.ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp hvJ)).symm
    by_cases hvm : ∃ j : Fin n, v.1 = (ms j).a
    · obtain ⟨j, hvj⟩ := hvm
      have hij : i ≠ j := fun h => hv_ne (Subtype.ext (by rw [hvj, ← h]; rfl))
      have hce_blk : crossEdges F (ms i).block (ms j).block = 2 := by
        rw [(ms i).crossEdges_F_block_eq_ab (hdisj i j hij), crossEdges_comm,
          (ms j).crossEdges_F_block_eq_ab
            (Disjoint.mono_right (by intro z hz; simp [MiddleData.block] at hz ⊢; tauto) (hdisj i j hij).symm),
          crossEdges_comm, ← mqRep_merged ms hdisj j, ← hvj]
        exact hce2
      refine ⟨(ms j).block, hdisj i j hij, hce_blk, hnoN i j hij,
        fun _ _ => Or.inl ⟨j, hvj, rfl⟩, ?_, fun h => (h j hvj).elim⟩
      rw [if_pos ⟨j, hvj⟩, (ms j).block_switchLoss htf]
    · push Not at hvm
      have hnb : ∀ j : Fin n, v.1 ∉ (ms j).block := (mq_nonmerged_iff_not_mem_block ms v).mp hvm
      rw [mqRep_nonmerged ms hvm] at hce2
      unfold crossEdges at hce2
      rw [Finset.sum_pair (ms i).hab] at hce2
      have h1 : (F.neighborFinset (ms i).a ∩ {v.1}).card ≤ 1 := by
        calc _ ≤ ({v.1} : Finset V).card := Finset.card_le_card Finset.inter_subset_right
          _ = 1 := Finset.card_singleton _
      have h2 : (F.neighborFinset (ms i).b ∩ {v.1}).card ≤ 1 := by
        calc _ ≤ ({v.1} : Finset V).card := Finset.card_le_card Finset.inter_subset_right
          _ = 1 := Finset.card_singleton _
      have ha1 : (F.neighborFinset (ms i).a ∩ {v.1}).card = 1 := by omega
      have hb1 : (F.neighborFinset (ms i).b ∩ {v.1}).card = 1 := by omega
      have hav : F.Adj (ms i).a v.1 := by
        obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (F.neighborFinset (ms i).a ∩ {v.1}).card)
        rw [Finset.mem_inter, Finset.mem_singleton, SimpleGraph.mem_neighborFinset] at hz
        exact hz.2 ▸ hz.1
      have hbv : F.Adj (ms i).b v.1 := by
        obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (F.neighborFinset (ms i).b ∩ {v.1}).card)
        rw [Finset.mem_inter, Finset.mem_singleton, SimpleGraph.mem_neighborFinset] at hz
        exact hz.2 ▸ hz.1
      obtain ⟨hvF3, hvH3, hvN0⟩ := hcommon i v.1 (hnb i) hav hbv
      have hd_sing : Disjoint (ms i).block ({v.1} : Finset V) := Finset.disjoint_singleton_right.mpr (hnb i)
      refine ⟨{v.1}, hd_sing, ?_, ?_, fun _ _ => Or.inr ⟨hvm, rfl⟩, ?_, fun _ => ⟨hav, hbv, hvF3, hvH3, hvN0⟩⟩
      · rw [(ms i).crossEdges_F_block_eq_ab hd_sing]; unfold crossEdges; rw [Finset.sum_pair (ms i).hab]; omega
      · apply crossEdges_eq_zero; intro x _ y hy hadj
        rw [Finset.mem_singleton] at hy; subst hy
        exact not_noncrossing_adj_of_deg_zero hvN0 x (N.symm.symm _ _ hadj)
      · rw [if_neg (by push Not; exact hvm), switchLoss_singleton]
        unfold switchSlack; omega
  obtain ⟨S₁, hd1, hF1, hN1, hS1_form, hloss1, hnm1⟩ := hpiece v₁ hv1J hc12.1
  obtain ⟨S₂, hd2, hF2, hN2, hS2_form, hloss2, hnm2⟩ := hpiece v₂ hv2J hc12.2
  -- Show neither `v₁` nor `v₂` is merged.
  have hboth_nm : (∀ j : Fin n, v₁.1 ≠ (ms j).a) ∧ (∀ j : Fin n, v₂.1 ≠ (ms j).a) := by
    by_contra hnot
    have hdisj12 : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rcases hS1_form z hz1 with ⟨j₁, hj₁, hS1eq⟩ | ⟨hnm1', hS1eq⟩ <;>
        rcases hS2_form z hz2 with ⟨j₂, hj₂, hS2eq⟩ | ⟨hnm2', hS2eq⟩
      · have hj12 : j₁ ≠ j₂ := fun h => hv12 (Subtype.ext (by rw [hj₁, hj₂, h]))
        exact Finset.disjoint_left.mp (hdisj j₁ j₂ hj12) (hS1eq ▸ hz1) (hS2eq ▸ hz2)
      · rw [hS2eq, Finset.mem_singleton] at hz2; subst hz2
        exact (mq_nonmerged_iff_not_mem_block ms v₂).mp hnm2' j₁ (hS1eq ▸ hz1)
      · rw [hS1eq, Finset.mem_singleton] at hz1; subst hz1
        exact (mq_nonmerged_iff_not_mem_block ms v₁).mp hnm1' j₂ (hS2eq ▸ hz2)
      · rw [hS1eq, Finset.mem_singleton] at hz1
        rw [hS2eq, Finset.mem_singleton] at hz2
        exact hv12 (Subtype.ext (hz1.symm.trans hz2))
    have hN12 : crossEdges N S₁ S₂ = 0 := by
      apply crossEdges_eq_zero
      intro x hx y hy hadj
      rcases hS1_form x hx with ⟨j₁, hj₁, hS1eq⟩ | ⟨hnm1', hS1eq⟩
      · rcases hS2_form y hy with ⟨j₂, hj₂, hS2eq⟩ | ⟨hnm2', hS2eq⟩
        · have hj12 : j₁ ≠ j₂ := fun h => hv12 (Subtype.ext (by rw [hj₁, hj₂, h]))
          have h0 : crossEdges N (ms j₁).block (ms j₂).block = 0 := hnoN j₁ j₂ hj12
          have hpos : 0 < crossEdges N (ms j₁).block (ms j₂).block := by
            unfold crossEdges
            have hle : (N.neighborFinset x ∩ (ms j₂).block).card ≤
                ∑ w ∈ (ms j₁).block, (N.neighborFinset w ∩ (ms j₂).block).card :=
              Finset.single_le_sum (f := fun w => (N.neighborFinset w ∩ (ms j₂).block).card)
                (fun _ _ => Nat.zero_le _) (hS1eq ▸ hx)
            have hp : 0 < (N.neighborFinset x ∩ (ms j₂).block).card :=
              Finset.card_pos.mpr ⟨y, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj, hS2eq ▸ hy⟩⟩
            omega
          omega
        · rw [hS2eq, Finset.mem_singleton] at hy; subst hy
          exact not_noncrossing_adj_of_deg_zero (hnm2 hnm2').2.2.2.2 x (N.symm.symm _ _ hadj)
      · rw [hS1eq, Finset.mem_singleton] at hx; subst hx
        exact not_noncrossing_adj_of_deg_zero (hnm1 hnm1').2.2.2.2 y hadj
    have hloss_sum : switchLoss H c S₁ + switchLoss H c S₂ ≤ 5 := by
      rw [hloss1, hloss2]
      by_cases h1 : ∃ j, v₁.1 = (ms j).a <;> by_cases h2 : ∃ j, v₂.1 = (ms j).a
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
      · exfalso; push Not at h1 h2; exact hnot ⟨h1, h2⟩
    have hd_all : Disjoint (ms i).block (S₁ ∪ S₂) := Finset.disjoint_union_right.mpr ⟨hd1, hd2⟩
    have hloss_tot := switchLoss_union_disjoint H c hd_all
    rw [switchLoss_union_disjoint H c hdisj12, (ms i).block_switchLoss htf,
      crossEdges_union_right (crossingGraph H c) (ms i).block S₁ S₂ hdisj12,
      crossEdges_union_right (noncrossingGraph H c) (ms i).block S₁ S₂ hdisj12] at hloss_tot
    have hF1' : crossEdges (crossingGraph H c) (ms i).block S₁ = 2 := hF1
    have hF2' : crossEdges (crossingGraph H c) (ms i).block S₂ = 2 := hF2
    have hN1' : crossEdges (noncrossingGraph H c) (ms i).block S₁ = 0 := hN1
    have hN2' : crossEdges (noncrossingGraph H c) (ms i).block S₂ = 0 := hN2
    have hN12' : crossEdges (noncrossingGraph H c) S₁ S₂ = 0 := hN12
    rw [hF1', hF2', hN1', hN2', hN12'] at hloss_tot
    have hnn := switchLoss_nonneg hmax ((ms i).block ∪ (S₁ ∪ S₂))
    omega
  obtain ⟨hv1_nm, hv2_nm⟩ := hboth_nm
  obtain ⟨ha1, hb1, hF1', hH1', hN1'⟩ := hnm1 hv1_nm
  obtain ⟨ha2, hb2, hF2', hH2', hN2'⟩ := hnm2 hv2_nm
  exact ⟨v₁.1, v₂.1, fun h => hv12 (Subtype.ext h),
    (mq_nonmerged_iff_not_mem_block ms v₁).mp hv1_nm,
    (mq_nonmerged_iff_not_mem_block ms v₂).mp hv2_nm,
    ha1, hb1, ha2, hb2, hF1', hH1', hN1', hF2', hH2', hN2'⟩

/-- If two distinct non-merged vertices `u₁, u₂` are both common `F`-neighbors of `(ms i).a, (ms i).b`,
then `(multiQuotGraph ms).degree (mqMerged ms hdisj i) = 2`. -/
private lemma mq_merged_deg_eq_two_of_two_common {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {c : V → Bool}
    {n : ℕ} (ms : Fin n → MiddleData H c)
    (hdisj : ∀ i j : Fin n, i ≠ j → Disjoint (ms i).block (ms j).block)
    (i : Fin n) {u₁ u₂ : MQVert ms} (hne : u₁ ≠ u₂)
    (hnm1 : ∀ j : Fin n, u₁.1 ≠ (ms j).a) (hnm2 : ∀ j : Fin n, u₂.1 ≠ (ms j).a)
    (ha1 : (crossingGraph H c).Adj (ms i).a u₁.1) (hb1 : (crossingGraph H c).Adj (ms i).b u₁.1)
    (ha2 : (crossingGraph H c).Adj (ms i).a u₂.1) (hb2 : (crossingGraph H c).Adj (ms i).b u₂.1) :
    (multiQuotGraph ms).degree (mqMerged ms hdisj i) = 2 := by
  let F := crossingGraph H c
  let J := multiQuotGraph ms
  let qi := mqMerged ms hdisj i
  have hrep_qi : mqRep ms qi.1 = {(ms i).a, (ms i).b} := mqRep_merged ms hdisj i
  have h1J : u₁ ∈ J.neighborFinset qi := by
    rw [SimpleGraph.mem_neighborFinset]
    refine ⟨fun h => hnm1 i (congrArg Subtype.val h).symm, (ms i).a, by rw [hrep_qi]; simp,
      u₁.1, by simp [mqRep], ha1⟩
  have h2J : u₂ ∈ J.neighborFinset qi := by
    rw [SimpleGraph.mem_neighborFinset]
    refine ⟨fun h => hnm2 i (congrArg Subtype.val h).symm, (ms i).a, by rw [hrep_qi]; simp,
      u₂.1, by simp [mqRep], ha2⟩
  have hce : ∀ u : MQVert ms, (∀ j : Fin n, u.1 ≠ (ms j).a) →
      F.Adj (ms i).a u.1 → F.Adj (ms i).b u.1 →
      crossEdges F {(ms i).a, (ms i).b} (mqRep ms u.1) = 2 := by
    intro u hnm ha hb
    rw [mqRep_nonmerged ms hnm]
    unfold crossEdges
    rw [Finset.sum_pair (ms i).hab]
    have h1 : F.neighborFinset (ms i).a ∩ {u.1} = {u.1} := by
      ext z; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ ha, h⟩⟩
    have h2 : F.neighborFinset (ms i).b ∩ {u.1} = {u.1} := by
      ext z; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hb, h⟩⟩
    rw [h1, h2, Finset.card_singleton]
  have hsum4 := mq_merged_sum_crossEdges ms hdisj i
  have hsub : ({u₁, u₂} : Finset (MQVert ms)) ⊆ J.neighborFinset qi := by
    intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> assumption
  have hpair_sum : ∑ v ∈ ({u₁, u₂} : Finset (MQVert ms)),
      crossEdges F {(ms i).a, (ms i).b} (mqRep ms v.1) = 4 := by
    rw [Finset.sum_pair hne, hce u₁ hnm1 ha1 hb1, hce u₂ hnm2 ha2 hb2]
  have heq : J.neighborFinset qi = {u₁, u₂} := by
    by_contra hneq
    have hss : ({u₁, u₂} : Finset (MQVert ms)) ⊂ J.neighborFinset qi :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hneq h.symm⟩
    obtain ⟨v, hvJ, hvnot⟩ := Finset.exists_of_ssubset hss
    have hpos : 1 ≤ crossEdges F {(ms i).a, (ms i).b} (mqRep ms v.1) := by
      obtain ⟨_, x, hx, y, hy, hF⟩ := (SimpleGraph.mem_neighborFinset _ _ _).mp hvJ
      rw [hrep_qi] at hx
      unfold crossEdges
      have hle := Finset.single_le_sum (f := fun w => (F.neighborFinset w ∩ mqRep ms v.1).card)
        (fun _ _ => Nat.zero_le _) hx
      have hp : 0 < (F.neighborFinset x ∩ mqRep ms v.1).card :=
        Finset.card_pos.mpr ⟨y, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hF, hy⟩⟩
      omega
    have hsub3 : insert v ({u₁, u₂} : Finset (MQVert ms)) ⊆ J.neighborFinset qi :=
      Finset.insert_subset_iff.mpr ⟨hvJ, hsub⟩
    have hle : ∑ w ∈ insert v ({u₁, u₂} : Finset (MQVert ms)),
          crossEdges F {(ms i).a, (ms i).b} (mqRep ms w.1) ≤
        ∑ w ∈ J.neighborFinset qi,
          crossEdges F {(ms i).a, (ms i).b} (mqRep ms w.1) :=
      Finset.sum_le_sum_of_subset hsub3
    have hsum4' : ∑ w ∈ J.neighborFinset qi,
        crossEdges F {(ms i).a, (ms i).b} (mqRep ms w.1) = 4 := hsum4
    rw [Finset.sum_insert hvnot, hpair_sum, hsum4'] at hle
    omega
  rw [← SimpleGraph.card_neighborFinset_eq_degree, heq, Finset.card_pair hne]

/-- Switching `m.block ∪ {u₁, u₂}` for two distinct high common crossing neighbors `u₁, u₂ ∉ m.block`
of `m.a, m.b` has zero loss, raises `m.x` and `m.y` to crossing degree `3`, destroys `m.r`, and
gives `H.neighborFinset m.a = {m.x, u₁, u₂}` and `H.neighborFinset m.b = {m.y, u₁, u₂}`. -/
private lemma switch_block_twins_props {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {c : V → Bool}
    (htf : H.CliqueFree 3) (hmax : IsMaxCut H c)
    (m : MiddleData H c) {u₁ u₂ : V} (hu12 : u₁ ≠ u₂)
    (hu1b : u₁ ∉ m.block) (hu2b : u₂ ∉ m.block)
    (ha1 : (crossingGraph H c).Adj m.a u₁) (hb1 : (crossingGraph H c).Adj m.b u₁)
    (ha2 : (crossingGraph H c).Adj m.a u₂) (hb2 : (crossingGraph H c).Adj m.b u₂)
    (hF1 : (crossingGraph H c).degree u₁ = 3) (hN1 : (noncrossingGraph H c).degree u₁ = 0)
    (hF2 : (crossingGraph H c).degree u₂ = 3) (hN2 : (noncrossingGraph H c).degree u₂ = 0) :
    let U := m.block ∪ {u₁, u₂}
    let c' := switchCut c U
    IsMaxCut H c' ∧
    (crossingGraph H c').degree m.x = 3 ∧
    ¬ hasMiddleAt H c' m.r ∧
    H.neighborFinset m.a = {m.x, u₁, u₂} ∧
    H.neighborFinset m.b = {m.y, u₁, u₂} := by
  intro U c'
  let F := crossingGraph H c
  let N := noncrossingGraph H c
  have hdisj : Disjoint m.block ({u₁, u₂} : Finset V) := by
    rw [Finset.disjoint_right]; intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hloss12 : switchLoss H c ({u₁, u₂} : Finset V) = 6 := by
    unfold switchLoss
    rw [Finset.sum_pair hu12, edgeCountIn_pair F hu12, edgeCountIn_pair N hu12]
    have hcu : c u₁ = c u₂ := bool_eq_of_ne ha1.2 ha2.2
    have hnotF : ¬ F.Adj u₁ u₂ := fun h => h.2 hcu
    have hnotN : ¬ N.Adj u₁ u₂ := not_noncrossing_adj_of_deg_zero hN1 u₂
    rw [if_neg hnotF, if_neg hnotN]
    unfold switchSlack; omega
  have hcrossF : crossEdges F m.block ({u₁, u₂} : Finset V) = 4 := by
    rw [m.crossEdges_F_block_eq_ab hdisj]
    unfold crossEdges
    rw [Finset.sum_pair m.hab]
    have hsub_a : ({u₁, u₂} : Finset V) = F.neighborFinset m.a ∩ {u₁, u₂} := by
      ext z; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => ⟨by rcases h with rfl | rfl <;> assumption, h⟩, fun h => h.2⟩
    have hsub_b : ({u₁, u₂} : Finset V) = F.neighborFinset m.b ∩ {u₁, u₂} := by
      ext z; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => ⟨by rcases h with rfl | rfl <;> assumption, h⟩, fun h => h.2⟩
    rw [← hsub_a, ← hsub_b, Finset.card_pair hu12]
  have hcrossN : crossEdges N m.block ({u₁, u₂} : Finset V) = 0 := by
    apply crossEdges_eq_zero; intro x _ y hy hadj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact not_noncrossing_adj_of_deg_zero hN1 x (N.symm.symm _ _ hadj)
    · exact not_noncrossing_adj_of_deg_zero hN2 x (N.symm.symm _ _ hadj)
  have hlossU : switchLoss H c U = 0 := by
    change switchLoss H c (m.block ∪ {u₁, u₂}) = 0
    rw [switchLoss_union_disjoint H c hdisj, m.block_switchLoss htf, hloss12, hcrossF, hcrossN]
    norm_num
  have hmax' : IsMaxCut H c' := isMaxCut_switchCut_of_loss_eq_zero hmax hlossU
  have hmx_notU : m.mx ∉ U := by
    simp only [U, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨m.mx_not_mem_block htf, fun h => ?_, fun h => ?_⟩
    · have := m.nmx_one; rw [h] at this; omega
    · have := m.nmx_one; rw [h] at this; omega
  have hx_in : m.x ∈ U := Finset.mem_union_left _ (by simp [MiddleData.block])
  have hr_in : m.r ∈ U := Finset.mem_union_left _ (by simp [MiddleData.block])
  have ha_in : m.a ∈ U := Finset.mem_union_left _ (by simp [MiddleData.block])
  have hFx' : (crossingGraph H c').neighborFinset m.x = {m.r, m.a, m.mx} := by
    ext w
    rw [SimpleGraph.mem_neighborFinset, crossingGraph_adj]
    have hH : H.Adj m.x w ↔ w = m.r ∨ w = m.a ∨ w = m.mx := by
      have := SimpleGraph.mem_neighborFinset H m.x w
      rw [m.neighborFinset_H_x] at this; simpa using this.symm
    rw [hH]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact fun h => h.1
    · intro hw
      refine ⟨hw, ?_⟩
      rcases hw with rfl | rfl | rfl
      · simp only [c', switchCut, hx_in, hr_in, ↓reduceIte]; exact bool_not_ne_not_of_ne m.hxr.2
      · simp only [c', switchCut, hx_in, ha_in, ↓reduceIte]; exact bool_not_ne_not_of_ne m.hxa.2
      · simp only [c', switchCut, hx_in, hmx_notU, ↓reduceIte]; rw [m.cmx_eq_cx]; exact bool_not_ne_self _
  have hdx' : (crossingGraph H c').degree m.x = 3 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hFx',
      Finset.card_insert_of_notMem, Finset.card_pair]
    · intro h; exact m.mx_not_mem_block htf (h ▸ by simp [MiddleData.block])
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨m.har.symm, fun h => m.mx_not_mem_block htf (h ▸ by simp [MiddleData.block])⟩
  have hrx' : (crossingGraph H c').Adj m.r m.x := by
    refine ⟨H.symm.symm _ _ m.hxr.1, ?_⟩
    simp only [c', switchCut, hr_in, hx_in, ↓reduceIte]
    exact bool_not_ne_not_of_ne m.hxr.2.symm
  have hnot_mid : ¬ hasMiddleAt H c' m.r := not_hasMiddleAt_of_crossing_deg3 hrx' hdx'
  have hHa : H.neighborFinset m.a = {m.x, u₁, u₂} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [SimpleGraph.mem_neighborFinset]
      rcases hw with rfl | rfl | rfl
      · exact H.symm.symm _ _ m.hxa.1
      · exact ha1.1
      · exact ha2.1
    · rw [Finset.card_insert_of_notMem, Finset.card_pair hu12,
        SimpleGraph.card_neighborFinset_eq_degree, m.haH]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hu1b (h ▸ by simp [MiddleData.block]),
        fun h => hu2b (h ▸ by simp [MiddleData.block])⟩
  have hHb : H.neighborFinset m.b = {m.y, u₁, u₂} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [SimpleGraph.mem_neighborFinset]
      rcases hw with rfl | rfl | rfl
      · exact H.symm.symm _ _ m.hyb.1
      · exact hb1.1
      · exact hb2.1
    · rw [Finset.card_insert_of_notMem, Finset.card_pair hu12,
        SimpleGraph.card_neighborFinset_eq_degree, m.hbH]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hu1b (h ▸ by simp [MiddleData.block]),
        fun h => hu2b (h ▸ by simp [MiddleData.block])⟩
  exact ⟨hmax', hdx', hnot_mid, hHa, hHb⟩

/-- Shared contradiction for a low triple `u - w - t'` where `u` is newly low from `m₁`,
`t'` is newly low from disjoint `m₂`, and `w` is an ordinary small vertex (`switchSlack = 1`). -/
private lemma switch_double_newly_low_contra {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {c : V → Bool}
    (htf : H.CliqueFree 3) (hmax : IsMaxCut H c)
    (m₁ m₂ : MiddleData H c)
    (hdisj : Disjoint m₁.block m₂.block)
    (hnoN : crossEdges (noncrossingGraph H c) m₁.block m₂.block = 0)
    {u w t' : V} (hut' : u ≠ t')
    (hu1 : u ∉ m₁.block) (hu2 : u ∉ m₂.block)
    (hw1 : w ∉ m₁.block) (hw2 : w ∉ m₂.block)
    (ht1 : t' ∉ m₁.block) (ht2 : t' ∉ m₂.block)
    (ha1u : (crossingGraph H c).Adj m₁.a u) (hb1u : (crossingGraph H c).Adj m₁.b u)
    (huF3 : (crossingGraph H c).degree u = 3) (huN0 : (noncrossingGraph H c).degree u = 0)
    (ha2t : (crossingGraph H c).Adj m₂.a t') (hb2t : (crossingGraph H c).Adj m₂.b t')
    (htF3 : (crossingGraph H c).degree t' = 3) (htN0 : (noncrossingGraph H c).degree t' = 0)
    (huw : (crossingGraph H c).Adj u w) (hwt : (crossingGraph H c).Adj w t')
    (hwF2 : (crossingGraph H c).degree w = 2) (hwN1 : (noncrossingGraph H c).degree w = 1) :
    False := by
  let F := crossingGraph H c
  let N := noncrossingGraph H c
  have huw_ne : u ≠ w := F.ne_of_adj huw
  have hwt_ne : w ≠ t' := F.ne_of_adj hwt
  have hcw_a1 : c w = c m₁.a := bool_eq_of_ne huw.2 ha1u.2.symm
  have hcw_a2 : c w = c m₂.a := bool_eq_of_ne hwt.2.symm ha2t.2.symm
  have hB_loss : switchLoss H c (m₁.block ∪ m₂.block) ≤ 4 := by
    rw [switchLoss_union_disjoint H c hdisj, m₁.block_switchLoss htf, m₂.block_switchLoss htf, hnoN]
    omega
  let S : Finset V := {u, w, t'}
  have hS_loss : switchLoss H c S = 3 := by
    have hd1 : Disjoint ({u} : Finset V) ({w, t'} : Finset V) := by simp [huw_ne, hut']
    have hSeq : S = {u} ∪ {w, t'} := by ext z; simp [S]; tauto
    rw [hSeq, switchLoss_union_disjoint H c hd1, switchLoss_singleton]
    have hwt_loss : switchLoss H c ({w, t'} : Finset V) = 2 := by
      unfold switchLoss
      rw [Finset.sum_pair hwt_ne, edgeCountIn_pair F hwt_ne, edgeCountIn_pair N hwt_ne,
        if_pos hwt, if_neg (not_noncrossing_adj_of_deg_zero htN0 w ∘ N.symm.symm _ _)]
      unfold switchSlack; omega
    have hF_uwt : crossEdges F {u} {w, t'} = 1 := by
      unfold crossEdges
      rw [Finset.sum_singleton]
      have hnot_ut : ¬ F.Adj u t' := fun h => h.2 (bool_eq_of_ne huw.2.symm hwt.2)
      have hI : F.neighborFinset u ∩ {w, t'} = {w} := by
        ext z; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨huz, rfl | rfl⟩
          · rfl
          · exact (hnot_ut huz).elim
        · rintro rfl; exact ⟨huw, Or.inl rfl⟩
      rw [hI, Finset.card_singleton]
    have hN_uwt : crossEdges N {u} {w, t'} = 0 := by
      apply crossEdges_eq_zero; intro x hx y _ hadj
      rw [Finset.mem_singleton] at hx; subst hx
      exact not_noncrossing_adj_of_deg_zero huN0 y hadj
    rw [hwt_loss, hF_uwt, hN_uwt]
    unfold switchSlack; omega
  have hd_BS : Disjoint (m₁.block ∪ m₂.block) S := by
    rw [Finset.disjoint_right]; intro z hz
    simp only [S, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, not_or] at hz ⊢
    rcases hz with rfl | rfl | rfl
    · exact ⟨hu1, hu2⟩
    · exact ⟨hw1, hw2⟩
    · exact ⟨ht1, ht2⟩
  have hF_BS : 4 ≤ crossEdges (crossingGraph H c) (m₁.block ∪ m₂.block) S := by
    rw [crossEdges_union_left (crossingGraph H c) m₁.block m₂.block S hdisj]
    have h1 : 2 ≤ crossEdges (crossingGraph H c) m₁.block S := by
      rw [m₁.crossEdges_F_block_eq_ab (Disjoint.mono_left Finset.subset_union_left hd_BS)]
      unfold crossEdges; rw [Finset.sum_pair m₁.hab]
      have ha : 1 ≤ ((crossingGraph H c).neighborFinset m₁.a ∩ S).card :=
        Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr ha1u, by simp [S]⟩⟩
      have hb : 1 ≤ ((crossingGraph H c).neighborFinset m₁.b ∩ S).card :=
        Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hb1u, by simp [S]⟩⟩
      omega
    have h2 : 2 ≤ crossEdges (crossingGraph H c) m₂.block S := by
      rw [m₂.crossEdges_F_block_eq_ab (Disjoint.mono_left Finset.subset_union_right hd_BS)]
      unfold crossEdges; rw [Finset.sum_pair m₂.hab]
      have ha : 1 ≤ ((crossingGraph H c).neighborFinset m₂.a ∩ S).card :=
        Finset.card_pos.mpr ⟨t', Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr ha2t, by simp [S]⟩⟩
      have hb : 1 ≤ ((crossingGraph H c).neighborFinset m₂.b ∩ S).card :=
        Finset.card_pos.mpr ⟨t', Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hb2t, by simp [S]⟩⟩
      omega
    omega
  have hN_BS : crossEdges (noncrossingGraph H c) (m₁.block ∪ m₂.block) S = 0 := by
    apply crossEdges_eq_zero; intro x hx y hy hadj
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact not_noncrossing_adj_of_deg_zero huN0 x (N.symm.symm _ _ hadj)
    · have hblock_N : ∀ (m : MiddleData H c), c y = c m.a → x ∈ m.block → ¬ N.Adj x y := by
        intro m hcw hxm hxw
        simp only [MiddleData.block, Finset.mem_insert, Finset.mem_singleton] at hxm
        rcases hxm with rfl | rfl | rfl | rfl | rfl
        · exact m.hxa.2 (hxw.2.trans hcw)
        · exact not_noncrossing_adj_of_deg_zero m.nr_zero y hxw
        · exact m.hyb.2 (hxw.2.trans (hcw.trans (m.ca_eq_cr.trans m.cb_eq_cr.symm)))
        · exact not_noncrossing_adj_of_deg_zero m.na_zero y hxw
        · exact not_noncrossing_adj_of_deg_zero m.nb_zero y hxw
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · exact hblock_N m₁ hcw_a1 hx1 hadj
      · exact hblock_N m₂ hcw_a2 hx2 hadj
    · exact not_noncrossing_adj_of_deg_zero htN0 x (N.symm.symm _ _ hadj)
  have hloss := switchLoss_union_disjoint H c hd_BS
  rw [hS_loss, hN_BS] at hloss
  have hnn := switchLoss_nonneg hmax ((m₁.block ∪ m₂.block) ∪ S)
  omega

/-- Shared contradiction for a low triple `u - w - t'` where `u` is newly low from `m`,
`w` and `t'` are ordinary small (`switchSlack = 1`), and `t'` is not mated to `m.x` or `m.y`. -/
private lemma switch_unmated_low_contra {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {c : V → Bool}
    (htf : H.CliqueFree 3) (hmax : IsMaxCut H c)
    (m : MiddleData H c)
    {u w t' : V} (hut' : u ≠ t')
    (hub : u ∉ m.block) (hwb : w ∉ m.block) (htb : t' ∉ m.block)
    (hau : (crossingGraph H c).Adj m.a u) (hbu : (crossingGraph H c).Adj m.b u)
    (huF3 : (crossingGraph H c).degree u = 3) (huN0 : (noncrossingGraph H c).degree u = 0)
    (huw : (crossingGraph H c).Adj u w) (hwt : (crossingGraph H c).Adj w t')
    (hwF2 : (crossingGraph H c).degree w = 2) (hwN1 : (noncrossingGraph H c).degree w = 1)
    (htF2 : (crossingGraph H c).degree t' = 2) (htN1 : (noncrossingGraph H c).degree t' = 1)
    (hnotmx : ¬ (noncrossingGraph H c).Adj m.x t')
    (hnotmy : ¬ (noncrossingGraph H c).Adj m.y t') :
    False := by
  let F := crossingGraph H c
  let N := noncrossingGraph H c
  have huw_ne : u ≠ w := F.ne_of_adj huw
  have hwt_ne : w ≠ t' := F.ne_of_adj hwt
  have hcw_a : c w = c m.a := bool_eq_of_ne huw.2 hau.2.symm
  let S : Finset V := {u, w, t'}
  have hS_loss : switchLoss H c S = 1 := by
    have hd1 : Disjoint ({u} : Finset V) ({w, t'} : Finset V) := by simp [huw_ne, hut']
    have hSeq : S = {u} ∪ {w, t'} := by ext z; simp [S]; tauto
    rw [hSeq, switchLoss_union_disjoint H c hd1, switchLoss_singleton]
    have hwt_loss : switchLoss H c ({w, t'} : Finset V) = 0 := by
      unfold switchLoss
      rw [Finset.sum_pair hwt_ne, edgeCountIn_pair F hwt_ne, edgeCountIn_pair N hwt_ne,
        if_pos hwt, if_neg (fun h => hwt.2 h.2)]
      unfold switchSlack; omega
    have hF_uwt : crossEdges F {u} {w, t'} = 1 := by
      unfold crossEdges; rw [Finset.sum_singleton]
      have hnot_ut : ¬ F.Adj u t' := fun h => h.2 (bool_eq_of_ne huw.2.symm hwt.2)
      have hI : F.neighborFinset u ∩ {w, t'} = {w} := by
        ext z; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨huz, rfl | rfl⟩
          · rfl
          · exact (hnot_ut huz).elim
        · rintro rfl; exact ⟨huw, Or.inl rfl⟩
      rw [hI, Finset.card_singleton]
    have hN_uwt : crossEdges N {u} {w, t'} = 0 := by
      apply crossEdges_eq_zero; intro x hx y _ hadj
      rw [Finset.mem_singleton] at hx; subst hx
      exact not_noncrossing_adj_of_deg_zero huN0 y hadj
    rw [hwt_loss, hF_uwt, hN_uwt]
    unfold switchSlack; omega
  have hd_BS : Disjoint m.block S := by
    rw [Finset.disjoint_right]; intro z hz
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hF_BS : 2 ≤ crossEdges (crossingGraph H c) m.block S := by
    rw [m.crossEdges_F_block_eq_ab hd_BS]
    unfold crossEdges; rw [Finset.sum_pair m.hab]
    have ha : 1 ≤ ((crossingGraph H c).neighborFinset m.a ∩ S).card :=
      Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hau, by simp [S]⟩⟩
    have hb : 1 ≤ ((crossingGraph H c).neighborFinset m.b ∩ S).card :=
      Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hbu, by simp [S]⟩⟩
    omega
  have hN_BS : crossEdges (noncrossingGraph H c) m.block S = 0 := by
    apply crossEdges_eq_zero; intro x hx y hy hadj
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact not_noncrossing_adj_of_deg_zero huN0 x (N.symm.symm _ _ hadj)
    · simp only [MiddleData.block, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact m.hxa.2 (hadj.2.trans hcw_a)
      · exact not_noncrossing_adj_of_deg_zero m.nr_zero y hadj
      · exact m.hyb.2 (hadj.2.trans (hcw_a.trans (m.ca_eq_cr.trans m.cb_eq_cr.symm)))
      · exact not_noncrossing_adj_of_deg_zero m.na_zero y hadj
      · exact not_noncrossing_adj_of_deg_zero m.nb_zero y hadj
    · simp only [MiddleData.block, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact hnotmx hadj
      · exact not_noncrossing_adj_of_deg_zero m.nr_zero y hadj
      · exact hnotmy hadj
      · exact not_noncrossing_adj_of_deg_zero m.na_zero y hadj
      · exact not_noncrossing_adj_of_deg_zero m.nb_zero y hadj
  have hloss := switchLoss_union_disjoint H c hd_BS
  rw [m.block_switchLoss htf, hS_loss, hN_BS] at hloss
  have hnn := switchLoss_nonneg hmax (m.block ∪ S)
  omega

/-- Switching a crossing edge `{w, t'}` between two ordinary small vertices (`switchSlack = 1`)
where `t'` is mated to `m.x` gives a max cut in which `m.x` has crossing degree `3` and `m.r`
is no longer a middle. -/
private lemma switch_mated_pair_destroys_middle {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {c : V → Bool}
    (hmax : IsMaxCut H c)
    (m : MiddleData H c) {w t' : V}
    (hwb : w ∉ m.block) (htb : t' ∉ m.block)
    (hwt : (crossingGraph H c).Adj w t')
    (hwF2 : (crossingGraph H c).degree w = 2) (hwN1 : (noncrossingGraph H c).degree w = 1)
    (htF2 : (crossingGraph H c).degree t' = 2) (htN1 : (noncrossingGraph H c).degree t' = 1)
    (hmx : (noncrossingGraph H c).Adj m.x t')
    (hdeg : ∀ x : V, H.degree x = 2 ∨ H.degree x = 3) :
    let c' := switchCut c {w, t'}
    IsMaxCut H c' ∧ (crossingGraph H c').degree m.x = 3 ∧ ¬ hasMiddleAt H c' m.r := by
  intro c'
  let F := crossingGraph H c
  let N := noncrossingGraph H c
  have hwt_ne : w ≠ t' := F.ne_of_adj hwt
  have hloss : switchLoss H c ({w, t'} : Finset V) = 0 := by
    unfold switchLoss
    rw [Finset.sum_pair hwt_ne, edgeCountIn_pair F hwt_ne, edgeCountIn_pair N hwt_ne,
      if_pos hwt, if_neg (fun h => hwt.2 h.2)]
    unfold switchSlack; omega
  have hmax' : IsMaxCut H c' := isMaxCut_switchCut_of_loss_eq_zero hmax hloss
  have ht_eq : t' = m.mx :=
    maxCut_noncrossing_matching (subcubic_of_deg23 hdeg) hmax hmx m.hxmx
  have hx_not : m.x ∉ ({w, t'} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hwb (h ▸ by simp [MiddleData.block]),
      fun h => htb (h ▸ by simp [MiddleData.block])⟩
  have hr_not : m.r ∉ ({w, t'} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hwb (h ▸ by simp [MiddleData.block]),
      fun h => htb (h ▸ by simp [MiddleData.block])⟩
  have ha_not : m.a ∉ ({w, t'} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hwb (h ▸ by simp [MiddleData.block]),
      fun h => htb (h ▸ by simp [MiddleData.block])⟩
  have hFx' : (crossingGraph H c').neighborFinset m.x = {m.r, m.a, t'} := by
    ext z
    rw [SimpleGraph.mem_neighborFinset, crossingGraph_adj]
    have hH : H.Adj m.x z ↔ z = m.r ∨ z = m.a ∨ z = t' := by
      have := SimpleGraph.mem_neighborFinset H m.x z
      rw [m.neighborFinset_H_x, ← ht_eq] at this; simpa using this.symm
    rw [hH]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact fun h => h.1
    · intro hz
      refine ⟨hz, ?_⟩
      rcases hz with rfl | rfl | rfl
      · simp only [c', switchCut, hx_not, hr_not, ↓reduceIte]; exact m.hxr.2
      · simp only [c', switchCut, hx_not, ha_not, ↓reduceIte]; exact m.hxa.2
      · have ht_in : z ∈ ({w, z} : Finset V) := by simp
        simp only [c', switchCut, hx_not, ht_in, ↓reduceIte]
        rw [← hmx.2]; exact (bool_not_ne_self _).symm
  have hdx' : (crossingGraph H c').degree m.x = 3 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hFx',
      Finset.card_insert_of_notMem, Finset.card_pair]
    · intro h; exact htb (h ▸ by simp [MiddleData.block])
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨m.har.symm, fun h => htb (h ▸ by simp [MiddleData.block])⟩
  have hrx' : (crossingGraph H c').Adj m.r m.x := by
    refine ⟨H.symm.symm _ _ m.hxr.1, ?_⟩
    simp only [c', switchCut, hr_not, hx_not, ↓reduceIte]
    exact m.hxr.2.symm
  exact ⟨hmax', hdx', not_hasMiddleAt_of_crossing_deg3 hrx' hdx'⟩

private lemma MiddleData.triple_subset_block {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {c : V → Bool}
    (m : MiddleData H c) : m.triple ⊆ m.block := by
  intro v hv
  simp only [MiddleData.triple, MiddleData.block, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
  rcases hv with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))

private lemma MiddleData.swap_block {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {c : V → Bool}
    (m : MiddleData H c) : m.swap.block = m.block := by
  ext v
  simp only [MiddleData.swap, MiddleData.block, Finset.mem_insert, Finset.mem_singleton]
  tauto

/-! ## 6. Saturated Case `μ = 3`: `no_endport_mu3` (`prop:mu3`) -/

/-- Proposition `prop:mu3` (Saturated Case `μ = 3`): if every endport-free maximum cut of `H`
has at least `3` middle triples and some endport-free maximum cut achieves `3`, then
`ι₁(H) ≤ k - 1`. -/
theorem no_endport_mu3 {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ}
    (hHY : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Connected → (∀ v : Fin n, 2 ≤ G.degree v) → (∃ v : Fin n, 3 ≤ G.degree v) →
      (∀ C₁ C₂ : (lowSubgraph G).ConnectedComponent,
        4 ≤ (lowCompVerts G C₁).card → 4 ≤ (lowCompVerts G C₂).card → C₁ = C₂) →
      2 * totalDominationNumber G ≤ n + hyChargedCount G)
    (hcard : Fintype.card V = 4 * k - 1)
    (hconn : H.Connected)
    (htf : H.CliqueFree 3)
    (hdeg : ∀ x : V, H.degree x = 2 ∨ H.degree x = 3)
    (hports_card : (Finset.univ.filter (fun v : V => H.degree v = 2)).card = 3)
    (hports : ∀ p q : V, H.degree p = 2 → H.degree q = 2 → ¬ H.Adj p q)
    (hnoleaf : ∀ c' : V → Bool, IsMaxCut H c' → ∀ x : V, 2 ≤ (crossingGraph H c').degree x)
    (hAntipodal : ∀ (c' : V → Bool), IsMaxCut H c' →
      ∀ (x r y a b w : V),
        x ≠ y → H.degree r = 2 → H.degree x = 3 → H.degree y = 3 →
        (crossingGraph H c').degree x = 2 → (crossingGraph H c').degree r = 2 →
        (crossingGraph H c').degree y = 2 →
        (crossingGraph H c').Adj x r → (crossingGraph H c').Adj r y →
        a ≠ r → b ≠ r → a ≠ b →
        (crossingGraph H c').Adj x a → (crossingGraph H c').Adj y b →
        w ≠ r → H.degree w = 2 →
        (crossingGraph H c').Adj a w → (crossingGraph H c').Adj b w →
        k12IsolationNumber H ≤ k - 1)
    (hmin : ∀ c' : V → Bool, IsMaxCut H c' → ¬ hasEndport H c' → 3 ≤ middleCount H c')
    (hex : ∃ c : V → Bool, IsMaxCut H c ∧ ¬ hasEndport H c ∧ middleCount H c = 3) :
    k12IsolationNumber H ≤ k - 1 := by
  by_contra hnotiso
  obtain ⟨c, hmax, _, hmu3⟩ := hex
  have hnoend_all : ∀ c' : V → Bool, ¬ hasEndport H c' :=
    no_endport_of_two_middles htf hdeg hports_card hports hnoleaf hmax (by omega)
  have hmin_all : ∀ c' : V → Bool, IsMaxCut H c' → 3 ≤ middleCount H c' :=
    fun c' hmax' => hmin c' hmax' (hnoend_all c')
  -- Extract the 3 distinct middle ports and their `MiddleData`.
  have hcard3 : (Finset.univ.filter (fun r : V => hasMiddleAt H c r)).card = 3 := hmu3
  obtain ⟨r₀, r₁, r₂, hr01, hr02, hr12, hset3⟩ := Finset.card_eq_three.mp hcard3
  have hm0_ex := MiddleData.exists_ofHasMiddleAt htf hdeg hnoleaf hports hmax
    (Finset.mem_filter.mp (hset3.symm ▸ (by simp : r₀ ∈ ({r₀, r₁, r₂} : Finset V)))).2
  have hm1_ex := MiddleData.exists_ofHasMiddleAt htf hdeg hnoleaf hports hmax
    (Finset.mem_filter.mp (hset3.symm ▸ (by simp : r₁ ∈ ({r₀, r₁, r₂} : Finset V)))).2
  have hm2_ex := MiddleData.exists_ofHasMiddleAt htf hdeg hnoleaf hports hmax
    (Finset.mem_filter.mp (hset3.symm ▸ (by simp : r₂ ∈ ({r₀, r₁, r₂} : Finset V)))).2
  obtain ⟨m₀, hm0r⟩ := hm0_ex
  obtain ⟨m₁, hm1r⟩ := hm1_ex
  obtain ⟨m₂, hm2r⟩ := hm2_ex
  obtain ⟨ms, hms0, hms1, hms2⟩ :
      ∃ ms : Fin 3 → MiddleData H c, ms 0 = m₀ ∧ ms 1 = m₁ ∧ ms 2 = m₂ :=
    ⟨![m₀, m₁, m₂], rfl, rfl, rfl⟩
  have hms_r_ne : ∀ i j : Fin 3, i ≠ j → (ms i).r ≠ (ms j).r := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [hms0, hms1, hms2, hm0r, hm1r, hm2r, hr01, hr02, hr12,
      hr01.symm, hr02.symm, hr12.symm] at hij ⊢
  have hdisj : ∀ i j : Fin 3, i ≠ j → Disjoint (ms i).block (ms j).block := fun i j hij =>
    MiddleData.block_disjoint_of_not_iso htf hdeg hports hnoleaf hAntipodal hmax hnotiso
      (ms i) (ms j) (hms_r_ne i j hij)
  -- Every port is one of `r₀, r₁, r₂`, hence lies in `mqDel ms`.
  have hport_mem_del : ∀ v : V, H.degree v = 2 → v ∈ mqDel ms := by
    intro v hv2
    have hsub : Finset.univ.filter (fun r : V => hasMiddleAt H c r) ⊆
        Finset.univ.filter (fun w : V => H.degree w = 2) := by
      intro w hw
      obtain ⟨_, _, _, hw2, _, _, _, _, _, _, _⟩ := (Finset.mem_filter.mp hw).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw2⟩
    have heq : Finset.univ.filter (fun r : V => hasMiddleAt H c r) =
        Finset.univ.filter (fun w : V => H.degree w = 2) :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard3, hports_card])
    have hv_in : v ∈ ({r₀, r₁, r₂} : Finset V) := by
      rw [← hset3, heq, Finset.mem_filter]; exact ⟨Finset.mem_univ v, hv2⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in
    rcases hv_in with rfl | rfl | rfl
    · exact Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ 0, by simp [hms0, hm0r]⟩
    · exact Finset.mem_biUnion.mpr ⟨1, Finset.mem_univ 1, by simp [hms1, hm1r]⟩
    · exact Finset.mem_biUnion.mpr ⟨2, Finset.mem_univ 2, by simp [hms2, hm2r]⟩
  -- `4 * k - 1 ≥ 15`, so `k ≥ 4`.
  have hk4 : 4 ≤ k := by
    have hcard_u : ((ms 0).block ∪ (ms 1).block ∪ (ms 2).block).card = 15 := by
      have hd01 : Disjoint (ms 0).block (ms 1).block := hdisj 0 1 (by decide)
      have hd02 : Disjoint (ms 0).block (ms 2).block := hdisj 0 2 (by decide)
      have hd12 : Disjoint (ms 1).block (ms 2).block := hdisj 1 2 (by decide)
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩),
        Finset.card_union_of_disjoint hd01,
        (ms 0).block_card, (ms 1).block_card, (ms 2).block_card]
    have hle : ((ms 0).block ∪ (ms 1).block ∪ (ms 2).block).card ≤ Fintype.card V := by
      rw [← Finset.card_univ]; exact Finset.card_le_card (Finset.subset_univ _)
    omega
  -- No inter-block noncrossing edges.
  have hnoN : ∀ i j : Fin 3, i ≠ j →
      crossEdges (noncrossingGraph H c) (ms i).block (ms j).block = 0 := by
    intro i j hij
    apply crossEdges_eq_zero
    intro u hu v hv hadj
    have hu_xy : u = (ms i).x ∨ u = (ms i).y := by
      simp only [MiddleData.block, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact (not_noncrossing_adj_of_deg_zero (ms i).nr_zero v hadj).elim
      · exact Or.inr rfl
      · exact (not_noncrossing_adj_of_deg_zero (ms i).na_zero v hadj).elim
      · exact (not_noncrossing_adj_of_deg_zero (ms i).nb_zero v hadj).elim
    have hv_xy : v = (ms j).x ∨ v = (ms j).y := by
      simp only [MiddleData.block, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact (not_noncrossing_adj_of_deg_zero (ms j).nr_zero u ((noncrossingGraph H c).symm.symm _ _ hadj)).elim
      · exact Or.inr rfl
      · exact (not_noncrossing_adj_of_deg_zero (ms j).na_zero u ((noncrossingGraph H c).symm.symm _ _ hadj)).elim
      · exact (not_noncrossing_adj_of_deg_zero (ms j).nb_zero u ((noncrossingGraph H c).symm.symm _ _ hadj)).elim
    have hv_mate : v = (ms i).mx ∨ v = (ms i).my := by
      rcases hu_xy with rfl | rfl
      · exact Or.inl (maxCut_noncrossing_matching (subcubic_of_deg23 hdeg) hmax hadj (ms i).hxmx)
      · exact Or.inr (maxCut_noncrossing_matching (subcubic_of_deg23 hdeg) hmax hadj (ms i).hymy)
    obtain ⟨hmax', _, _, _, _, _, _, _, _, _, hdmx', hdmy', _⟩ := (ms i).switch_triple_props htf hmax
    have hv_deg3 : (crossingGraph H (switchCut c (ms i).triple)).degree v = 3 := by
      rcases hv_mate with rfl | rfl <;> assumption
    have hvr_nt : (ms j).r ∉ (ms i).triple := fun h =>
      Finset.disjoint_left.mp (hdisj i j hij) ((ms i).triple_subset_block h) (by simp [MiddleData.block])
    have hv_nt : v ∉ (ms i).triple := fun h =>
      Finset.disjoint_left.mp (hdisj i j hij) ((ms i).triple_subset_block h) hv
    have hrv_adj : (crossingGraph H (switchCut c (ms i).triple)).Adj (ms j).r v := by
      rcases hv_xy with rfl | rfl
      · refine ⟨H.symm.symm _ _ (ms j).hxr.1, ?_⟩
        simp only [switchCut, hvr_nt, hv_nt, ↓reduceIte]; exact (ms j).hxr.2.symm
      · refine ⟨(ms j).hry.1, ?_⟩
        simp only [switchCut, hvr_nt, hv_nt, ↓reduceIte]; exact (ms j).hry.2
    have hnotmid := not_hasMiddleAt_of_crossing_deg3 hrv_adj hv_deg3
    have hle2 := middleCount_le_two_of_not_hasMiddleAt hports_card (ms j).hr2 hnotmid
    have hge3 := hmin_all (switchCut c (ms i).triple) hmax'
    omega
  -- Common neighbors outside a block are high.
  have hcommon : ∀ i : Fin 3, ∀ v : V, v ∉ (ms i).block →
      (crossingGraph H c).Adj (ms i).a v → (crossingGraph H c).Adj (ms i).b v →
      (crossingGraph H c).degree v = 3 ∧ H.degree v = 3 ∧ (noncrossingGraph H c).degree v = 0 :=
    fun i _ hv hau hbu =>
      MiddleData.common_neighbor_high htf hdeg hnoleaf hAntipodal hmax hnotiso (ms i) hv hau hbu
  -- Build the 3-block simultaneous quotient `J`.
  have hJconn : (multiQuotGraph ms).Connected :=
    multiQuotGraph_connected ((maxCut_connected_iff hmax).mp hconn) ms hdisj
  have hJcard : Fintype.card (MQVert ms) + 12 = Fintype.card V := multiQuotGraph_card ms hdisj
  -- Every merged vertex `q_i` has `J.degree q_i ≥ 3`.
  have hq_ge3 : ∀ i : Fin 3, 3 ≤ (multiQuotGraph ms).degree (mqMerged ms hdisj i) := by
    intro i
    obtain ⟨hge2, htwins⟩ := mq_merged_degree_ge_three_or_twins htf hmax ms hdisj hnoN hcommon i
    by_contra hlt
    have hdeg2 : (multiQuotGraph ms).degree (mqMerged ms hdisj i) = 2 := by omega
    obtain ⟨u₁, u₂, hu12, hu1nb, hu2nb, ha1, hb1, ha2, hb2, hF1, _, hN1, hF2, _, hN2⟩ := htwins hdeg2
    obtain ⟨hmax', _, hnotmid, _, _⟩ :=
      switch_block_twins_props htf hmax (ms i) hu12 (hu1nb i) (hu2nb i)
        ha1 hb1 ha2 hb2 hF1 hN1 hF2 hN2
    have hle2 := middleCount_le_two_of_not_hasMiddleAt hports_card (ms i).hr2 hnotmid
    have hge3 := hmin_all _ hmax'
    omega
  -- Minimum degree of `J` is at least `2`.
  have hJmin : ∀ u : MQVert ms, 2 ≤ (multiQuotGraph ms).degree u := by
    intro u
    by_cases hm : ∃ i : Fin 3, u.1 = (ms i).a
    · obtain ⟨i, hui⟩ := hm
      have heq : u = mqMerged ms hdisj i := Subtype.ext hui
      rw [heq]; have := hq_ge3 i; omega
    · push Not at hm
      exact (mq_nonmerged_degree_cases ms hdisj hcommon (hnoleaf c hmax) hm).1
  have hJmax : ∃ u : MQVert ms, 3 ≤ (multiQuotGraph ms).degree u := ⟨mqMerged ms hdisj 0, hq_ge3 0⟩
  -- Non-merged degree-2 vertices have `H.degree = 3` (since all 3 ports lie in `mqDel ms`).
  have hnm_H3 : ∀ u : MQVert ms, H.degree u.1 = 3 := by
    intro u
    rcases hdeg u.1 with h2 | h3
    · exact (u.2 (hport_mem_del u.1 h2)).elim
    · exact h3
  -- Prove `J` has no low triple.
  have hno_triple : ∀ w : MQVert ms, (multiQuotGraph ms).degree w = 2 →
      ∀ u t' : MQVert ms, (multiQuotGraph ms).Adj w u → (multiQuotGraph ms).Adj w t' →
      (multiQuotGraph ms).degree u = 2 → (multiQuotGraph ms).degree t' = 2 → u = t' := by
    intro w hdw u t' hwu hwt hdu hdt
    by_contra hut'
    have hnm_of_deg2 : ∀ v : MQVert ms, (multiQuotGraph ms).degree v = 2 → ∀ i : Fin 3, v.1 ≠ (ms i).a := by
      intro v hdv i heq
      have h3 := hq_ge3 i
      have hvq : v = mqMerged ms hdisj i := Subtype.ext heq
      rw [hvq] at hdv; omega
    have hw_nm := hnm_of_deg2 w hdw
    have hu_nm := hnm_of_deg2 u hdu
    have ht_nm := hnm_of_deg2 t' hdt
    have hF_of_nm : ∀ a b : MQVert ms, (∀ i, a.1 ≠ (ms i).a) → (∀ i, b.1 ≠ (ms i).a) →
        (multiQuotGraph ms).Adj a b → (crossingGraph H c).Adj a.1 b.1 := by
      intro a b ha hb ⟨_, x, hx, y, hy, hF⟩
      rw [mqRep_nonmerged ms ha, Finset.mem_singleton] at hx; subst hx
      rw [mqRep_nonmerged ms hb, Finset.mem_singleton] at hy; subst hy
      exact hF
    have hFwu : (crossingGraph H c).Adj w.1 u.1 := hF_of_nm w u hw_nm hu_nm hwu
    have hFwt : (crossingGraph H c).Adj w.1 t'.1 := hF_of_nm w t' hw_nm ht_nm hwt
    -- `w` must be originally low (`F.degree w.1 = 2`), because a newly low vertex has at most
    -- one non-merged neighbor.
    have hwF2 : (crossingGraph H c).degree w.1 = 2 := by
      rcases (mq_nonmerged_degree_cases ms hdisj hcommon (hnoleaf c hmax) hw_nm).2 hdw with h2 | hnew
      · exact h2
      · obtain ⟨_, _, _, i, _, _, huniq⟩ := hnew
        have hu_neq : u ≠ mqMerged ms hdisj i := fun h => hu_nm i (congrArg Subtype.val h)
        have ht_neq : t' ≠ mqMerged ms hdisj i := fun h => ht_nm i (congrArg Subtype.val h)
        exact (hut' (huniq u hwu hu_neq t' hwt ht_neq).symm).elim
    have hwN1 : (noncrossingGraph H c).degree w.1 = 1 := by
      have := degree_crossing_add_noncrossing H c w.1; have := hnm_H3 w; omega
    -- Helper: handle the case where `u₀` is newly low from `ms i`, adjacent to `w`, and `t₀` is the
    -- other neighbor of `w`.
    have hcase : ∀ (u₀ t₀ : MQVert ms), u₀ ≠ t₀ →
        (∀ j, u₀.1 ≠ (ms j).a) → (∀ j, t₀.1 ≠ (ms j).a) →
        (multiQuotGraph ms).degree u₀ = 2 → (multiQuotGraph ms).degree t₀ = 2 →
        (crossingGraph H c).Adj u₀.1 w.1 → (crossingGraph H c).Adj w.1 t₀.1 →
        (∃ i : Fin 3, (crossingGraph H c).Adj (ms i).a u₀.1 ∧
          (crossingGraph H c).Adj (ms i).b u₀.1 ∧
          (crossingGraph H c).degree u₀.1 = 3 ∧ (noncrossingGraph H c).degree u₀.1 = 0) →
        False := by
      intro u₀ t₀ hne0 hu0_nm ht0_nm _ hdt0 hu0w hwt0 ⟨i, hai, hbi, hu0F3, hu0N0⟩
      have hu0_nb := (mq_nonmerged_iff_not_mem_block ms u₀).mp hu0_nm
      have hw_nb := (mq_nonmerged_iff_not_mem_block ms w).mp hw_nm
      have ht0_nb := (mq_nonmerged_iff_not_mem_block ms t₀).mp ht0_nm
      rcases (mq_nonmerged_degree_cases ms hdisj hcommon (hnoleaf c hmax) ht0_nm).2 hdt0 with ht0F2 | ht0_new
      · -- `t₀` is originally ordinary low.
        have ht0N1 : (noncrossingGraph H c).degree t₀.1 = 1 := by
          have := degree_crossing_add_noncrossing H c t₀.1; have := hnm_H3 t₀; omega
        by_cases hmx : (noncrossingGraph H c).Adj (ms i).x t₀.1
        · obtain ⟨hmax', _, hnotmid⟩ :=
            switch_mated_pair_destroys_middle hmax (ms i) (hw_nb i) (ht0_nb i)
              hwt0 hwF2 hwN1 ht0F2 ht0N1 hmx hdeg
          have hle2 := middleCount_le_two_of_not_hasMiddleAt hports_card (ms i).hr2 hnotmid
          have hge3 := hmin_all _ hmax'
          omega
        · by_cases hmy : (noncrossingGraph H c).Adj (ms i).y t₀.1
          · have hwb_sw : w.1 ∉ (ms i).swap.block := by rw [(ms i).swap_block]; exact hw_nb i
            have htb_sw : t₀.1 ∉ (ms i).swap.block := by rw [(ms i).swap_block]; exact ht0_nb i
            obtain ⟨hmax', _, hnotmid⟩ :=
              switch_mated_pair_destroys_middle hmax (ms i).swap hwb_sw htb_sw
                hwt0 hwF2 hwN1 ht0F2 ht0N1 hmy hdeg
            have hle2 := middleCount_le_two_of_not_hasMiddleAt hports_card (ms i).hr2 hnotmid
            have hge3 := hmin_all _ hmax'
            omega
          · exact switch_unmated_low_contra htf hmax (ms i) (fun h => hne0 (Subtype.ext h))
              (hu0_nb i) (hw_nb i) (ht0_nb i) hai hbi hu0F3 hu0N0 hu0w hwt0
              hwF2 hwN1 ht0F2 ht0N1 hmx hmy
      · -- `t₀` is newly low from some block `ms j`.
        obtain ⟨ht0F3, _, ht0N0, j, haj, hbj, _⟩ := ht0_new
        have hij : i ≠ j := by
          rintro rfl
          have hdeg2 := mq_merged_deg_eq_two_of_two_common ms hdisj i hne0 hu0_nm ht0_nm hai hbi haj hbj
          have h3 := hq_ge3 i; omega
        exact switch_double_newly_low_contra htf hmax (ms i) (ms j) (hdisj i j hij) (hnoN i j hij)
          (fun h => hne0 (Subtype.ext h))
          (hu0_nb i) (hu0_nb j) (hw_nb i) (hw_nb j) (ht0_nb i) (ht0_nb j)
          hai hbi hu0F3 hu0N0 haj hbj ht0F3 ht0N0 hu0w hwt0 hwF2 hwN1
    -- At least one of `u, t'` must be newly low (else `u.1 - w.1 - t'.1` is a low triple in `F`
    -- with three cubic vertices, impossible by `maxCut_noleaf_triple_type`).
    rcases (mq_nonmerged_degree_cases ms hdisj hcommon (hnoleaf c hmax) hu_nm).2 hdu with huF2 | hu_new
    · rcases (mq_nonmerged_degree_cases ms hdisj hcommon (hnoleaf c hmax) ht_nm).2 hdt with htF2 | ht_new
      · rcases maxCut_noleaf_triple_type htf hdeg hports hnoleaf hmax
          (fun h => hut' (Subtype.ext h))
          ((crossingGraph H c).symm.symm _ _ hFwu) hFwt huF2 hwF2 htF2 with
            ⟨_, hw2, _⟩ | ⟨hu2, _, _⟩
        · have := hnm_H3 w; omega
        · have := hnm_H3 u; omega
      · obtain ⟨htF3, _, htN0, j, haj, hbj, _⟩ := ht_new
        exact hcase t' u (Ne.symm hut') ht_nm hu_nm hdt hdu
          ((crossingGraph H c).symm.symm _ _ hFwt) hFwu ⟨j, haj, hbj, htF3, htN0⟩
    · obtain ⟨huF3, _, huN0, i, hai, hbi, _⟩ := hu_new
      exact hcase u t' hut' hu_nm ht_nm hdu hdt
        ((crossingGraph H c).symm.symm _ _ hFwu) hFwt ⟨i, hai, hbi, huF3, huN0⟩
  -- Apply Henning–Yeo to `J`, lift `+6` to `F`, and conclude `ι₁(H) ≤ k - 1`.
  have hbound := hy_bound_any hHY hJconn hJmin hJmax hno_triple
  obtain ⟨D_J, hDJcard, hDJ⟩ := exists_totalDominationNumber_card_eq (hasNoIsolated_of_two_le_degree hJmin)
  obtain ⟨D_F, hDF, hDFcard⟩ := multiQuotGraph_lift ms hdisj hDJ
  have hiso := two_mul_k12IsolationNumber_le_of_tds (subcubic_of_deg23 hdeg) hmax hDF
  omega

/-! ## 7. Two-Middle Minimum `μ = 2`: `no_endport_mu2` (`prop:mu2`) -/

/-- Extract the two distinct middle triples and the unique spare port from a 2-middle cut. -/
private lemma extract_two_middles_and_spare {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {c : V → Bool}
    (htf : H.CliqueFree 3)
    (hdeg : ∀ x : V, H.degree x = 2 ∨ H.degree x = 3)
    (hports_card : (Finset.univ.filter (fun v : V => H.degree v = 2)).card = 3)
    (hports : ∀ p q : V, H.degree p = 2 → H.degree q = 2 → ¬ H.Adj p q)
    (hnoleaf : ∀ c' : V → Bool, IsMaxCut H c' → ∀ x : V, 2 ≤ (crossingGraph H c').degree x)
    (hmax : IsMaxCut H c) (hmu2 : middleCount H c = 2) :
    ∃ m₁ m₂ : MiddleData H c, ∃ t : V,
      m₁.r ≠ m₂.r ∧ H.degree t = 2 ∧ t ≠ m₁.r ∧ t ≠ m₂.r ∧ ¬ hasMiddleAt H c t ∧
      (∀ v : V, H.degree v = 2 → v = m₁.r ∨ v = m₂.r ∨ v = t) := by
  have hcard2 : (Finset.univ.filter (fun r : V => hasMiddleAt H c r)).card = 2 := hmu2
  obtain ⟨r₁, r₂, hr12, hset2⟩ := Finset.card_eq_two.mp hcard2
  obtain ⟨m₁, hm1r⟩ := MiddleData.exists_ofHasMiddleAt htf hdeg hnoleaf hports hmax
    (Finset.mem_filter.mp (hset2.symm ▸ (by simp : r₁ ∈ ({r₁, r₂} : Finset V)))).2
  obtain ⟨m₂, hm2r⟩ := MiddleData.exists_ofHasMiddleAt htf hdeg hnoleaf hports hmax
    (Finset.mem_filter.mp (hset2.symm ▸ (by simp : r₂ ∈ ({r₁, r₂} : Finset V)))).2
  let P := Finset.univ.filter (fun v : V => H.degree v = 2)
  have hr1P : r₁ ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ r₁, hm1r ▸ m₁.hr2⟩
  have hr2P : r₂ ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ r₂, hm2r ▸ m₂.hr2⟩
  have hrem_card : ((P.erase r₁).erase r₂).card = 1 := by
    have hr2_e : r₂ ∈ P.erase r₁ := Finset.mem_erase.mpr ⟨hr12.symm, hr2P⟩
    rw [Finset.card_erase_of_mem hr2_e, Finset.card_erase_of_mem hr1P, hports_card]
  obtain ⟨t, ht_eq⟩ := Finset.card_eq_one.mp hrem_card
  have ht_mem : t ∈ (P.erase r₁).erase r₂ := ht_eq.symm ▸ Finset.mem_singleton_self t
  have ht_ne2 : t ≠ r₂ := (Finset.mem_erase.mp ht_mem).1
  have ht_e1 : t ∈ P.erase r₁ := (Finset.mem_erase.mp ht_mem).2
  have ht_ne1 : t ≠ r₁ := (Finset.mem_erase.mp ht_e1).1
  have ht2 : H.degree t = 2 := (Finset.mem_filter.mp (Finset.mem_erase.mp ht_e1).2).2
  have ht_notmid : ¬ hasMiddleAt H c t := by
    intro hmid
    have : t ∈ ({r₁, r₂} : Finset V) := by
      rw [← hset2, Finset.mem_filter]; exact ⟨Finset.mem_univ t, hmid⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h
    · exact ht_ne1 h
    · exact ht_ne2 h
  refine ⟨m₁, m₂, t, by rw [hm1r, hm2r]; exact hr12, ht2, by rw [hm1r]; exact ht_ne1,
    by rw [hm2r]; exact ht_ne2, ht_notmid, ?_⟩
  intro v hv2
  by_cases h1 : v = m₁.r
  · exact Or.inl h1
  · by_cases h2 : v = m₂.r
    · exact Or.inr (Or.inl h2)
    · right; right
      have hv_rem : v ∈ (P.erase r₁).erase r₂ :=
        Finset.mem_erase.mpr ⟨hm2r ▸ h2, Finset.mem_erase.mpr ⟨hm1r ▸ h1,
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv2⟩⟩⟩
      rw [ht_eq, Finset.mem_singleton] at hv_rem
      exact hv_rem

/-- A spare port `t` (`H.degree t = 2`, `¬ hasMiddleAt H c t`) in a leaf-free maximum cut has a
crossing neighbor `z` of crossing degree `3`. -/
private lemma exists_deg3_neighbor_of_spare {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {c : V → Bool}
    (hdeg : ∀ x : V, H.degree x = 2 ∨ H.degree x = 3)
    (hports : ∀ p q : V, H.degree p = 2 → H.degree q = 2 → ¬ H.Adj p q)
    (hnoleaf : ∀ c' : V → Bool, IsMaxCut H c' → ∀ x : V, 2 ≤ (crossingGraph H c').degree x)
    (hmax : IsMaxCut H c)
    {t : V} (ht2 : H.degree t = 2) (hspare : ¬ hasMiddleAt H c t) :
    ∃ z : V, (crossingGraph H c).Adj t z ∧ (crossingGraph H c).degree z = 3 := by
  have htF2 : (crossingGraph H c).degree t = 2 := by
    have hge := hnoleaf c hmax t
    have hsum := degree_crossing_add_noncrossing H c t
    omega
  have hcard2 : ((crossingGraph H c).neighborFinset t).card = 2 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, htF2]
  obtain ⟨x, y, hxy, hpair⟩ := Finset.card_eq_two.mp hcard2
  have htx : (crossingGraph H c).Adj t x :=
    (SimpleGraph.mem_neighborFinset _ _ _).mp (hpair.symm ▸ (by simp : x ∈ ({x, y} : Finset V)))
  have hty : (crossingGraph H c).Adj t y :=
    (SimpleGraph.mem_neighborFinset _ _ _).mp (hpair.symm ▸ (by simp : y ∈ ({x, y} : Finset V)))
  have hxH3 : H.degree x = 3 := by
    rcases hdeg x with h2 | h3
    · exact (hports t x ht2 h2 htx.1).elim
    · exact h3
  have hyH3 : H.degree y = 3 := by
    rcases hdeg y with h2 | h3
    · exact (hports t y ht2 h2 hty.1).elim
    · exact h3
  have hxF_le : (crossingGraph H c).degree x ≤ 3 := by
    have := degree_crossing_add_noncrossing H c x; omega
  have hyF_le : (crossingGraph H c).degree y ≤ 3 := by
    have := degree_crossing_add_noncrossing H c y; omega
  have hxF_ge := hnoleaf c hmax x
  have hyF_ge := hnoleaf c hmax y
  by_cases hx3 : (crossingGraph H c).degree x = 3
  · exact ⟨x, htx, hx3⟩
  · by_cases hy3 : (crossingGraph H c).degree y = 3
    · exact ⟨y, hty, hy3⟩
    · exfalso
      exact hspare ⟨x, y, hxy, ht2, hxH3, hyH3, by omega, htF2, by omega,
        (crossingGraph H c).symm.symm _ _ htx, hty⟩

/-- Anchor predicate: an exterior high neighbor of middle `m` is crossing-adjacent to spare port `t`. -/
private def HasAnchor {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (c : V → Bool)
    (m : MiddleData H c) (t : V) : Prop :=
  (crossingGraph H c).Adj m.a t ∨ (crossingGraph H c).Adj m.b t

/-- If `t` is spare and has no anchor on `m`, then switching `m.triple` leaves `t` spare. -/
private lemma spare_stays_spare_of_no_anchor_switch_triple {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {c : V → Bool}
    (htf : H.CliqueFree 3)
    (hdeg : ∀ x : V, H.degree x = 2 ∨ H.degree x = 3)
    (hports : ∀ p q : V, H.degree p = 2 → H.degree q = 2 → ¬ H.Adj p q)
    (hnoleaf : ∀ c' : V → Bool, IsMaxCut H c' → ∀ x : V, 2 ≤ (crossingGraph H c').degree x)
    (hmax : IsMaxCut H c)
    (m : MiddleData H c) {t : V} (ht2 : H.degree t = 2) (htr : t ≠ m.r)
    (hspare : ¬ hasMiddleAt H c t) (hnoanc : ¬ HasAnchor H c m t) :
    ¬ hasMiddleAt H (switchCut c m.triple) t := by
  obtain ⟨z, htz, hzF3⟩ := exists_deg3_neighbor_of_spare hdeg hports hnoleaf hmax ht2 hspare
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hother⟩ := m.switch_triple_props htf hmax
  have hzb : z ∉ m.block := by
    simp only [MiddleData.block, Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h => by have := m.hdx; rw [h] at hzF3; omega,
      fun h => by have := m.hdr; rw [h] at hzF3; omega,
      fun h => by have := m.hdy; rw [h] at hzF3; omega,
      fun h => hnoanc (Or.inl (h ▸ (crossingGraph H c).symm.symm _ _ htz)),
      fun h => hnoanc (Or.inr (h ▸ (crossingGraph H c).symm.symm _ _ htz))⟩
  have hzmx : z ≠ m.mx := fun h => by have := m.hmxF; rw [h] at hzF3; omega
  have hzmy : z ≠ m.my := fun h => by have := m.hmyF; rw [h] at hzF3; omega
  have hzF3' : (crossingGraph H (switchCut c m.triple)).degree z = 3 :=
    (hother z hzb hzmx hzmy).2.trans hzF3
  have ht_nt : t ∉ m.triple := by
    simp only [MiddleData.triple, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => by have := m.hx3; rw [h] at ht2; omega, htr,
      fun h => by have := m.hy3; rw [h] at ht2; omega⟩
  have hz_nt : z ∉ m.triple := fun h => hzb (m.triple_subset_block h)
  have htz' : (crossingGraph H (switchCut c m.triple)).Adj t z := by
    refine ⟨htz.1, ?_⟩
    simp only [switchCut, ht_nt, hz_nt, ↓reduceIte]
    exact htz.2
  exact not_hasMiddleAt_of_crossing_deg3 htz' hzF3'

/-- In any 2-middle cut of a `μ = 2` graph, no noncrossing edge joins arms of the two middles. -/
private lemma no_inter_arm_mating_of_mu2 {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ} {c : V → Bool}
    (htf : H.CliqueFree 3)
    (hdeg : ∀ x : V, H.degree x = 2 ∨ H.degree x = 3)
    (hports_card : (Finset.univ.filter (fun v : V => H.degree v = 2)).card = 3)
    (hports : ∀ p q : V, H.degree p = 2 → H.degree q = 2 → ¬ H.Adj p q)
    (hnoleaf : ∀ c' : V → Bool, IsMaxCut H c' → ∀ x : V, 2 ≤ (crossingGraph H c').degree x)
    (hAntipodal : ∀ (c' : V → Bool), IsMaxCut H c' →
      ∀ (x r y a b w : V),
        x ≠ y → H.degree r = 2 → H.degree x = 3 → H.degree y = 3 →
        (crossingGraph H c').degree x = 2 → (crossingGraph H c').degree r = 2 →
        (crossingGraph H c').degree y = 2 →
        (crossingGraph H c').Adj x r → (crossingGraph H c').Adj r y →
        a ≠ r → b ≠ r → a ≠ b →
        (crossingGraph H c').Adj x a → (crossingGraph H c').Adj y b →
        w ≠ r → H.degree w = 2 →
        (crossingGraph H c').Adj a w → (crossingGraph H c').Adj b w →
        k12IsolationNumber H ≤ k - 1)
    (hmin_all : ∀ c' : V → Bool, IsMaxCut H c' → 2 ≤ middleCount H c')
    (hnotiso : ¬ k12IsolationNumber H ≤ k - 1)
    (hmax : IsMaxCut H c)
    (m₁ m₂ : MiddleData H c) (hne : m₁.r ≠ m₂.r)
    {t : V} (ht2 : H.degree t = 2) (ht1 : t ≠ m₁.r) (ht2' : t ≠ m₂.r)
    (hspare : ¬ hasMiddleAt H c t) :
    crossEdges (noncrossingGraph H c) m₁.block m₂.block = 0 := by
  have hdisj : Disjoint m₁.block m₂.block :=
    MiddleData.block_disjoint_of_not_iso htf hdeg hports hnoleaf hAntipodal hmax hnotiso m₁ m₂ hne
  apply crossEdges_eq_zero
  intro u hu v hv hadj
  have hu_xy : u = m₁.x ∨ u = m₁.y := by
    simp only [MiddleData.block, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact (not_noncrossing_adj_of_deg_zero m₁.nr_zero v hadj).elim
    · exact Or.inr rfl
    · exact (not_noncrossing_adj_of_deg_zero m₁.na_zero v hadj).elim
    · exact (not_noncrossing_adj_of_deg_zero m₁.nb_zero v hadj).elim
  have hv_xy : v = m₂.x ∨ v = m₂.y := by
    simp only [MiddleData.block, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact (not_noncrossing_adj_of_deg_zero m₂.nr_zero u ((noncrossingGraph H c).symm.symm _ _ hadj)).elim
    · exact Or.inr rfl
    · exact (not_noncrossing_adj_of_deg_zero m₂.na_zero u ((noncrossingGraph H c).symm.symm _ _ hadj)).elim
    · exact (not_noncrossing_adj_of_deg_zero m₂.nb_zero u ((noncrossingGraph H c).symm.symm _ _ hadj)).elim
  -- Helper: switching `n₁.triple` destroys `n₂.r` when an arm of `n₁` is mated to an arm of `n₂`,
  -- forcing `HasAnchor H c n₁ t`.
  have hforce_anc : ∀ (n₁ n₂ : MiddleData H c), Disjoint n₁.block n₂.block →
      t ≠ n₁.r →
      (∃ a b : V, (a = n₁.x ∨ a = n₁.y) ∧ (b = n₂.x ∨ b = n₂.y) ∧ (noncrossingGraph H c).Adj a b) →
      HasAnchor H c n₁ t := by
    intro n₁ n₂ hd htn1 ⟨a, b, ha, hb, hab⟩
    by_contra hnoanc
    have hb_mate : b = n₁.mx ∨ b = n₁.my := by
      rcases ha with rfl | rfl
      · exact Or.inl (maxCut_noncrossing_matching (subcubic_of_deg23 hdeg) hmax hab n₁.hxmx)
      · exact Or.inr (maxCut_noncrossing_matching (subcubic_of_deg23 hdeg) hmax hab n₁.hymy)
    obtain ⟨hmax', _, _, _, _, _, _, _, _, _, hdmx', hdmy', _⟩ := n₁.switch_triple_props htf hmax
    have hb_deg3 : (crossingGraph H (switchCut c n₁.triple)).degree b = 3 := by
      rcases hb_mate with rfl | rfl <;> assumption
    have hr2_nt : n₂.r ∉ n₁.triple := fun h =>
      Finset.disjoint_left.mp hd (n₁.triple_subset_block h) (by simp [MiddleData.block])
    have hb_nt : b ∉ n₁.triple := fun h =>
      Finset.disjoint_left.mp hd (n₁.triple_subset_block h)
        (by rcases hb with rfl | rfl <;> simp [MiddleData.block])
    have hr2b : (crossingGraph H (switchCut c n₁.triple)).Adj n₂.r b := by
      rcases hb with rfl | rfl
      · refine ⟨H.symm.symm _ _ n₂.hxr.1, ?_⟩
        simp only [switchCut, hr2_nt, hb_nt, ↓reduceIte]; exact n₂.hxr.2.symm
      · refine ⟨n₂.hry.1, ?_⟩
        simp only [switchCut, hr2_nt, hb_nt, ↓reduceIte]; exact n₂.hry.2
    have hnot_r2 := not_hasMiddleAt_of_crossing_deg3 hr2b hb_deg3
    have hnot_t := spare_stays_spare_of_no_anchor_switch_triple htf hdeg hports hnoleaf hmax
      n₁ ht2 htn1 hspare hnoanc
    have htr2_ne : n₂.r ≠ t := by
      intro heq
      have hr2_deg : n₂.r = t := heq
      -- `t ≠ n₁.r` is known; `n₂.r` is one of `m₁.r, m₂.r` so `n₂.r ≠ t` because `hasMiddleAt H c n₂.r`!
      exact hspare (heq ▸ ⟨n₂.x, n₂.y, n₂.hxy, n₂.hr2, n₂.hx3, n₂.hy3,
        n₂.hdx, n₂.hdr, n₂.hdy, n₂.hxr, n₂.hry⟩)
    have hle1 := middleCount_le_one_of_two_not_hasMiddleAt hports_card htr2_ne n₂.hr2 ht2 hnot_r2 hnot_t
    have hge2 := hmin_all _ hmax'
    omega
  have hanc1 : HasAnchor H c m₁ t := hforce_anc m₁ m₂ hdisj ht1 ⟨u, v, hu_xy, hv_xy, hadj⟩
  have hanc2 : HasAnchor H c m₂ t :=
    hforce_anc m₂ m₁ hdisj.symm ht2' ⟨v, u, hv_xy, hu_xy, (noncrossingGraph H c).symm.symm _ _ hadj⟩
  -- Pick `z₂ ∈ {m₂.a, m₂.b}` adjacent to `t`; in `c₁ = switchCut c m₁.triple`, `z₂` stays
  -- crossing degree 3 and adjacent to `t`, so `t` stays spare, while `m₂.r` is destroyed!
  obtain ⟨z₂, hz2_in, hz2t, hz2F3⟩ :
      ∃ z₂ : V, z₂ ∈ m₂.block ∧ (crossingGraph H c).Adj z₂ t ∧ (crossingGraph H c).degree z₂ = 3 := by
    rcases hanc2 with ha2 | hb2
    · exact ⟨m₂.a, by simp [MiddleData.block], ha2, m₂.haF⟩
    · exact ⟨m₂.b, by simp [MiddleData.block], hb2, m₂.hbF⟩
  obtain ⟨hmax₁, _, _, _, _, _, _, _, _, _, hdmx₁, hdmy₁, hother₁⟩ := m₁.switch_triple_props htf hmax
  have hv_mate : v = m₁.mx ∨ v = m₁.my := by
    rcases hu_xy with rfl | rfl
    · exact Or.inl (maxCut_noncrossing_matching (subcubic_of_deg23 hdeg) hmax hadj m₁.hxmx)
    · exact Or.inr (maxCut_noncrossing_matching (subcubic_of_deg23 hdeg) hmax hadj m₁.hymy)
  have hv_deg3 : (crossingGraph H (switchCut c m₁.triple)).degree v = 3 := by
    rcases hv_mate with rfl | rfl <;> assumption
  have hr2_nt : m₂.r ∉ m₁.triple := fun h =>
    Finset.disjoint_left.mp hdisj (m₁.triple_subset_block h) (by simp [MiddleData.block])
  have hv_nt : v ∉ m₁.triple := fun h =>
    Finset.disjoint_left.mp hdisj (m₁.triple_subset_block h) hv
  have hr2v : (crossingGraph H (switchCut c m₁.triple)).Adj m₂.r v := by
    rcases hv_xy with rfl | rfl
    · refine ⟨H.symm.symm _ _ m₂.hxr.1, ?_⟩
      simp only [switchCut, hr2_nt, hv_nt, ↓reduceIte]; exact m₂.hxr.2.symm
    · refine ⟨m₂.hry.1, ?_⟩
      simp only [switchCut, hr2_nt, hv_nt, ↓reduceIte]; exact m₂.hry.2
  have hnot_r2 := not_hasMiddleAt_of_crossing_deg3 hr2v hv_deg3
  have hz2_nb1 : z₂ ∉ m₁.block := fun h => Finset.disjoint_left.mp hdisj h hz2_in
  have hz2_nmx : z₂ ≠ m₁.mx := fun h => by have := m₁.hmxF; rw [h] at hz2F3; omega
  have hz2_nmy : z₂ ≠ m₁.my := fun h => by have := m₁.hmyF; rw [h] at hz2F3; omega
  have hz2F3' : (crossingGraph H (switchCut c m₁.triple)).degree z₂ = 3 :=
    (hother₁ z₂ hz2_nb1 hz2_nmx hz2_nmy).2.trans hz2F3
  have hz2_nt : z₂ ∉ m₁.triple := fun h => hz2_nb1 (m₁.triple_subset_block h)
  have ht_nt : t ∉ m₁.triple := by
    simp only [MiddleData.triple, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => by have := m₁.hx3; rw [h] at ht2; omega, ht1,
      fun h => by have := m₁.hy3; rw [h] at ht2; omega⟩
  have htz2' : (crossingGraph H (switchCut c m₁.triple)).Adj t z₂ := by
    refine ⟨H.symm.symm _ _ hz2t.1, ?_⟩
    simp only [switchCut, ht_nt, hz2_nt, ↓reduceIte]
    exact hz2t.2.symm
  have hnot_t := not_hasMiddleAt_of_crossing_deg3 htz2' hz2F3'
  have hle1 := middleCount_le_one_of_two_not_hasMiddleAt hports_card ht2'.symm m₂.hr2 ht2 hnot_r2 hnot_t
  have hge2 := hmin_all _ hmax₁
  omega

/-- Switching `m₁.triple` preserves a disjoint unmated middle `m₂` with the exact same `r, x, y, a, b`. -/
private lemma preserve_middle_of_switch_triple {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {c : V → Bool}
    (htf : H.CliqueFree 3)
    (hdeg : ∀ x : V, H.degree x = 2 ∨ H.degree x = 3)
    (hnoleaf : ∀ c' : V → Bool, IsMaxCut H c' → ∀ x : V, 2 ≤ (crossingGraph H c').degree x)
    (hports : ∀ p q : V, H.degree p = 2 → H.degree q = 2 → ¬ H.Adj p q)
    (hmax : IsMaxCut H c)
    (m₁ m₂ : MiddleData H c)
    (hdisj : Disjoint m₁.block m₂.block)
    (hnoN : crossEdges (noncrossingGraph H c) m₁.block m₂.block = 0) :
    let c' := switchCut c m₁.triple
    ∃ m₂' : MiddleData H c',
      m₂'.r = m₂.r ∧
      (∀ t : V, t ∉ m₁.triple → HasAnchor H c m₂ t → HasAnchor H c' m₂' t) ∧
      hasMiddleAt H c' m₂.r := by
  intro c'
  obtain ⟨hmax', _, _, _, _, _, _, _, _, _, _, _, hother⟩ := m₁.switch_triple_props htf hmax
  have hnot_mate : ∀ z : V, z ∈ m₂.block → z ≠ m₁.mx ∧ z ≠ m₁.my := by
    intro z hz
    constructor
    · intro h
      have hpos : 0 < crossEdges (noncrossingGraph H c) m₁.block m₂.block := by
        unfold crossEdges
        have hle := Finset.single_le_sum (f := fun w => ((noncrossingGraph H c).neighborFinset w ∩ m₂.block).card)
          (fun _ _ => Nat.zero_le _) (by simp [MiddleData.block] : m₁.x ∈ m₁.block)
        have hp : 0 < ((noncrossingGraph H c).neighborFinset m₁.x ∩ m₂.block).card :=
          Finset.card_pos.mpr ⟨z, Finset.mem_inter.mpr
            ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr (h ▸ m₁.hxmx), hz⟩⟩
        omega
      omega
    · intro h
      have hpos : 0 < crossEdges (noncrossingGraph H c) m₁.block m₂.block := by
        unfold crossEdges
        have hle := Finset.single_le_sum (f := fun w => ((noncrossingGraph H c).neighborFinset w ∩ m₂.block).card)
          (fun _ _ => Nat.zero_le _) (by simp [MiddleData.block] : m₁.y ∈ m₁.block)
        have hp : 0 < ((noncrossingGraph H c).neighborFinset m₁.y ∩ m₂.block).card :=
          Finset.card_pos.mpr ⟨z, Finset.mem_inter.mpr
            ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr (h ▸ m₁.hymy), hz⟩⟩
        omega
      omega
  have hunch : ∀ z : V, z ∈ m₂.block →
      (crossingGraph H c').neighborFinset z = (crossingGraph H c).neighborFinset z ∧
      (crossingGraph H c').degree z = (crossingGraph H c).degree z := by
    intro z hz
    exact hother z (Finset.disjoint_right.mp hdisj hz) (hnot_mate z hz).1 (hnot_mate z hz).2
  have hmid2' : hasMiddleAt H c' m₂.r := by
    have hnb_r := (hunch m₂.r (by simp [MiddleData.block])).1
    have hdeg_r := (hunch m₂.r (by simp [MiddleData.block])).2
    have hdeg_x := (hunch m₂.x (by simp [MiddleData.block])).2
    have hdeg_y := (hunch m₂.y (by simp [MiddleData.block])).2
    refine ⟨m₂.x, m₂.y, m₂.hxy, m₂.hr2, m₂.hx3, m₂.hy3,
      hdeg_x.trans m₂.hdx, hdeg_r.trans m₂.hdr, hdeg_y.trans m₂.hdy, ?_, ?_⟩
    · exact (crossingGraph H c').symm.symm _ _
        ((SimpleGraph.mem_neighborFinset _ _ _).mp
          (hnb_r.symm ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr ((crossingGraph H c).symm.symm _ _ m₂.hxr)))
    · exact (SimpleGraph.mem_neighborFinset _ _ _).mp
        (hnb_r.symm ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr m₂.hry)
  obtain ⟨m₂', hm2'r⟩ := MiddleData.exists_ofHasMiddleAt htf hdeg hnoleaf hports hmax' hmid2'
  refine ⟨m₂', hm2'r, ?_, hmid2'⟩
  intro t ht_nt hanc
  -- `m₂'.a` and `m₂'.b` must equal `{m₂.a, m₂.b}` (since `F'.neighborFinset` of `m₂.r, m₂.x, m₂.y`
  -- are unchanged).
  have hnb_r' : (crossingGraph H c').neighborFinset m₂.r = {m₂.x, m₂.y} :=
    (hunch m₂.r (by simp [MiddleData.block])).1.trans m₂.neighborFinset_F_r
  have hnb_x' : (crossingGraph H c').neighborFinset m₂.x = {m₂.r, m₂.a} :=
    (hunch m₂.x (by simp [MiddleData.block])).1.trans m₂.neighborFinset_F_x
  have hnb_y' : (crossingGraph H c').neighborFinset m₂.y = {m₂.r, m₂.b} :=
    (hunch m₂.y (by simp [MiddleData.block])).1.trans m₂.neighborFinset_F_y
  have hxy_set : (m₂'.x = m₂.x ∧ m₂'.y = m₂.y) ∨ (m₂'.x = m₂.y ∧ m₂'.y = m₂.x) := by
    have hx_in : m₂'.x ∈ ({m₂.x, m₂.y} : Finset V) :=
      hnb_r' ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr
        (hm2'r ▸ (crossingGraph H c').symm.symm _ _ m₂'.hxr)
    have hy_in : m₂'.y ∈ ({m₂.x, m₂.y} : Finset V) :=
      hnb_r' ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr (hm2'r ▸ m₂'.hry)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in hy_in
    rcases hx_in with h1 | h1 <;> rcases hy_in with h2 | h2
    · exact (m₂'.hxy (h1.trans h2.symm)).elim
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact (m₂'.hxy (h1.trans h2.symm)).elim
  have hab_set : (m₂'.a = m₂.a ∧ m₂'.b = m₂.b) ∨ (m₂'.a = m₂.b ∧ m₂'.b = m₂.a) := by
    rcases hxy_set with ⟨hx_eq, hy_eq⟩ | ⟨hx_eq, hy_eq⟩
    · have ha_in : m₂'.a ∈ ({m₂.r, m₂.a} : Finset V) :=
        hnb_x' ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr (hx_eq ▸ m₂'.hxa)
      have hb_in : m₂'.b ∈ ({m₂.r, m₂.b} : Finset V) :=
        hnb_y' ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr (hy_eq ▸ m₂'.hyb)
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in hb_in
      rcases ha_in with h1 | h1
      · exact (m₂'.har (h1.trans hm2'r.symm)).elim
      · rcases hb_in with h2 | h2
        · exact (m₂'.hbr (h2.trans hm2'r.symm)).elim
        · exact Or.inl ⟨h1, h2⟩
    · have ha_in : m₂'.a ∈ ({m₂.r, m₂.b} : Finset V) :=
        hnb_y' ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr (hx_eq ▸ m₂'.hxa)
      have hb_in : m₂'.b ∈ ({m₂.r, m₂.a} : Finset V) :=
        hnb_x' ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr (hy_eq ▸ m₂'.hyb)
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in hb_in
      rcases ha_in with h1 | h1
      · exact (m₂'.har (h1.trans hm2'r.symm)).elim
      · rcases hb_in with h2 | h2
        · exact (m₂'.hbr (h2.trans hm2'r.symm)).elim
        · exact Or.inr ⟨h1, h2⟩
  have ha2_nt : m₂.a ∉ m₁.triple := fun h =>
    Finset.disjoint_left.mp hdisj (m₁.triple_subset_block h) (by simp [MiddleData.block])
  have hb2_nt : m₂.b ∉ m₁.triple := fun h =>
    Finset.disjoint_left.mp hdisj (m₁.triple_subset_block h) (by simp [MiddleData.block])
  have hanc_c' : (crossingGraph H c').Adj m₂.a t ∨ (crossingGraph H c').Adj m₂.b t := by
    rcases hanc with ha | hb
    · left; refine ⟨ha.1, ?_⟩; simp only [c', switchCut, ha2_nt, ht_nt, ↓reduceIte]; exact ha.2
    · right; refine ⟨hb.1, ?_⟩; simp only [c', switchCut, hb2_nt, ht_nt, ↓reduceIte]; exact hb.2
  rcases hab_set with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · unfold HasAnchor; rw [h1, h2]; exact hanc_c'
  · unfold HasAnchor; rw [h1, h2]; exact hanc_c'.symm

/-- Condition (1) of `prop:mu2`: both middle centers have the same color as the spare port `t`. -/
private def Cond1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (c : V → Bool) : Prop :=
  ∃ m₁ m₂ : MiddleData H c, ∃ t : V,
    m₁.r ≠ m₂.r ∧ H.degree t = 2 ∧ t ≠ m₁.r ∧ t ≠ m₂.r ∧ ¬ hasMiddleAt H c t ∧
    c m₁.r = c t ∧ c m₂.r = c t

/-- Condition (2) of `prop:mu2`: one middle center has the same color as `t`, the other has
opposite color and has an anchor (an exterior high crossing neighbor adjacent to `t`). -/
private def Cond2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (c : V → Bool) : Prop :=
  ∃ m₁ m₂ : MiddleData H c, ∃ t : V,
    m₁.r ≠ m₂.r ∧ H.degree t = 2 ∧ t ≠ m₁.r ∧ t ≠ m₂.r ∧ ¬ hasMiddleAt H c t ∧
    c m₁.r = c t ∧ c m₂.r ≠ c t ∧ HasAnchor H c m₂ t

/-- Preferred orientation existence: from any 2-middle cut of a `μ = 2` graph, we can reach a
2-middle cut satisfying `Cond1` or `Cond2`. -/
private lemma exists_preferred_orientation {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ}
    (htf : H.CliqueFree 3)
    (hdeg : ∀ x : V, H.degree x = 2 ∨ H.degree x = 3)
    (hports_card : (Finset.univ.filter (fun v : V => H.degree v = 2)).card = 3)
    (hports : ∀ p q : V, H.degree p = 2 → H.degree q = 2 → ¬ H.Adj p q)
    (hnoleaf : ∀ c' : V → Bool, IsMaxCut H c' → ∀ x : V, 2 ≤ (crossingGraph H c').degree x)
    (hAntipodal : ∀ (c' : V → Bool), IsMaxCut H c' →
      ∀ (x r y a b w : V),
        x ≠ y → H.degree r = 2 → H.degree x = 3 → H.degree y = 3 →
        (crossingGraph H c').degree x = 2 → (crossingGraph H c').degree r = 2 →
        (crossingGraph H c').degree y = 2 →
        (crossingGraph H c').Adj x r → (crossingGraph H c').Adj r y →
        a ≠ r → b ≠ r → a ≠ b →
        (crossingGraph H c').Adj x a → (crossingGraph H c').Adj y b →
        w ≠ r → H.degree w = 2 →
        (crossingGraph H c').Adj a w → (crossingGraph H c').Adj b w →
        k12IsolationNumber H ≤ k - 1)
    (hmin_all : ∀ c' : V → Bool, IsMaxCut H c' → 2 ≤ middleCount H c')
    (hnotiso : ¬ k12IsolationNumber H ≤ k - 1)
    {c : V → Bool} (hmax : IsMaxCut H c) (hmu2 : middleCount H c = 2) :
    ∃ c' : V → Bool, IsMaxCut H c' ∧ middleCount H c' = 2 ∧ (Cond1 H c' ∨ Cond2 H c') := by
  -- Helper for Case 2 (one black middle `mB`, one white middle `mW`).
  have hcase_BW : ∀ (c0 : V → Bool), IsMaxCut H c0 → middleCount H c0 = 2 →
      ∀ (mB mW : MiddleData H c0) (t : V),
        mB.r ≠ mW.r → H.degree t = 2 → t ≠ mB.r → t ≠ mW.r → ¬ hasMiddleAt H c0 t →
        c0 mB.r = c0 t → c0 mW.r ≠ c0 t →
        ∃ c' : V → Bool, IsMaxCut H c' ∧ middleCount H c' = 2 ∧ (Cond1 H c' ∨ Cond2 H c') := by
    intro c0 hmax0 hmu20 mB mW t hne ht2 htB htW hspare hcolB hcolW
    by_cases hanc : HasAnchor H c0 mW t
    · exact ⟨c0, hmax0, hmu20, Or.inr ⟨mB, mW, t, hne, ht2, htB, htW, hspare, hcolB, hcolW, hanc⟩⟩
    · have hdisj := MiddleData.block_disjoint_of_not_iso htf hdeg hports hnoleaf hAntipodal hmax0 hnotiso mW mB hne.symm
      have hnoN := no_inter_arm_mating_of_mu2 htf hdeg hports_card hports hnoleaf hAntipodal
        hmin_all hnotiso hmax0 mW mB hne.symm ht2 htW htB hspare
      let c1 := switchCut c0 mW.triple
      obtain ⟨hmax1, _, _, _, _, _, _, hmidW1, _, _, _, _, _⟩ := mW.switch_triple_props htf hmax0
      obtain ⟨mW1, hmW1r⟩ := MiddleData.exists_ofHasMiddleAt htf hdeg hnoleaf hports hmax1 hmidW1
      obtain ⟨mB1, hmB1r, _, _⟩ :=
        preserve_middle_of_switch_triple htf hdeg hnoleaf hports hmax0 mW mB hdisj hnoN
      have hnot_t1 : ¬ hasMiddleAt H c1 t :=
        spare_stays_spare_of_no_anchor_switch_triple htf hdeg hports hnoleaf hmax0
          mW ht2 htW hspare hanc
      have hmu21 : middleCount H c1 = 2 := by
        have hle := middleCount_le_two_of_not_hasMiddleAt hports_card ht2 hnot_t1
        have hge := hmin_all c1 hmax1
        omega
      have ht_nt : t ∉ mW.triple := by
        simp only [MiddleData.triple, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => by have := mW.hx3; rw [h] at ht2; omega, htW,
          fun h => by have := mW.hy3; rw [h] at ht2; omega⟩
      have hrB_nt : mB.r ∉ mW.triple := fun h =>
        Finset.disjoint_left.mp hdisj (mW.triple_subset_block h) (by simp [MiddleData.block])
      have hrW_in : mW.r ∈ mW.triple := by simp [MiddleData.triple]
      have hcolB1 : c1 mB1.r = c1 t := by
        rw [hmB1r]; simp only [c1, switchCut, hrB_nt, ht_nt, ↓reduceIte]; exact hcolB
      have hcolW1 : c1 mW1.r = c1 t := by
        rw [hmW1r]; simp only [c1, switchCut, hrW_in, ht_nt, ↓reduceIte]
        exact bool_not_eq_of_ne hcolW
      exact ⟨c1, hmax1, hmu21, Or.inl ⟨mB1, mW1, t, by rw [hmB1r, hmW1r]; exact hne, ht2,
        by rw [hmB1r]; exact htB, by rw [hmW1r]; exact htW, hnot_t1, hcolB1, hcolW1⟩⟩
  obtain ⟨m₁, m₂, t, hne, ht2, ht1, ht2', hspare, _⟩ :=
    extract_two_middles_and_spare htf hdeg hports_card hports hnoleaf hmax hmu2
  by_cases hc1 : c m₁.r = c t
  · by_cases hc2 : c m₂.r = c t
    · exact ⟨c, hmax, hmu2, Or.inl ⟨m₁, m₂, t, hne, ht2, ht1, ht2', hspare, hc1, hc2⟩⟩
    · exact hcase_BW c hmax hmu2 m₁ m₂ t hne ht2 ht1 ht2' hspare hc1 hc2
  · by_cases hc2 : c m₂.r = c t
    · exact hcase_BW c hmax hmu2 m₂ m₁ t hne.symm ht2 ht2' ht1 hspare hc2 hc1
    · -- Both centers are white (`c m₁.r ≠ c t` and `c m₂.r ≠ c t`).
      have hdisj := MiddleData.block_disjoint_of_not_iso htf hdeg hports hnoleaf hAntipodal hmax hnotiso m₁ m₂ hne
      have hnoN := no_inter_arm_mating_of_mu2 htf hdeg hports_card hports hnoleaf hAntipodal
        hmin_all hnotiso hmax m₁ m₂ hne ht2 ht1 ht2' hspare
      by_cases hanc1 : HasAnchor H c m₁ t
      · -- Switch `m₂.triple`: `m₂` becomes black, `m₁` stays white with anchor on `t` → `Cond2`!
        let c1 := switchCut c m₂.triple
        obtain ⟨hmax1, _, _, _, _, _, _, hmid21, _, _, _, _, _⟩ := m₂.switch_triple_props htf hmax
        obtain ⟨m₂', hm2'r⟩ := MiddleData.exists_ofHasMiddleAt htf hdeg hnoleaf hports hmax1 hmid21
        have hnoN_sym : crossEdges (noncrossingGraph H c) m₂.block m₁.block = 0 := by
          rw [crossEdges_comm]; exact hnoN
        obtain ⟨m₁', hm1'r, hanc1', _⟩ :=
          preserve_middle_of_switch_triple htf hdeg hnoleaf hports hmax m₂ m₁ hdisj.symm hnoN_sym
        have ht_nt : t ∉ m₂.triple := by
          simp only [MiddleData.triple, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => by have := m₂.hx3; rw [h] at ht2; omega, ht2',
            fun h => by have := m₂.hy3; rw [h] at ht2; omega⟩
        have hanc_c1 : HasAnchor H c1 m₁' t := hanc1' t ht_nt hanc1
        have hnot_t1 : ¬ hasMiddleAt H c1 t := by
          rcases hanc_c1 with ha | hb
          · exact not_hasMiddleAt_of_crossing_deg3 ((crossingGraph H c1).symm.symm _ _ ha) m₁'.haF
          · exact not_hasMiddleAt_of_crossing_deg3 ((crossingGraph H c1).symm.symm _ _ hb) m₁'.hbF
        have hmu21 : middleCount H c1 = 2 := by
          have hle := middleCount_le_two_of_not_hasMiddleAt hports_card ht2 hnot_t1
          have hge := hmin_all c1 hmax1
          omega
        have hr1_nt : m₁.r ∉ m₂.triple := fun h =>
          Finset.disjoint_left.mp hdisj.symm (m₂.triple_subset_block h) (by simp [MiddleData.block])
        have hr2_in : m₂.r ∈ m₂.triple := by simp [MiddleData.triple]
        have hcol21 : c1 m₂'.r = c1 t := by
          rw [hm2'r]; simp only [c1, switchCut, hr2_in, ht_nt, ↓reduceIte]; exact bool_not_eq_of_ne hc2
        have hcol11 : c1 m₁'.r ≠ c1 t := by
          rw [hm1'r]; simp only [c1, switchCut, hr1_nt, ht_nt, ↓reduceIte]; exact hc1
        exact ⟨c1, hmax1, hmu21, Or.inr ⟨m₂', m₁', t, by rw [hm2'r, hm1'r]; exact hne.symm, ht2,
          by rw [hm2'r]; exact ht2', by rw [hm1'r]; exact ht1, hnot_t1, hcol21, hcol11, hanc_c1⟩⟩
      · -- Switch `m₁.triple`: `m₁` becomes black, `m₂` stays white, `t` stays spare → `hcase_BW`!
        let c1 := switchCut c m₁.triple
        obtain ⟨hmax1, _, _, _, _, _, _, hmid11, _, _, _, _, _⟩ := m₁.switch_triple_props htf hmax
        obtain ⟨m₁', hm1'r⟩ := MiddleData.exists_ofHasMiddleAt htf hdeg hnoleaf hports hmax1 hmid11
        obtain ⟨m₂', hm2'r, _, _⟩ :=
          preserve_middle_of_switch_triple htf hdeg hnoleaf hports hmax m₁ m₂ hdisj hnoN
        have hnot_t1 : ¬ hasMiddleAt H c1 t :=
          spare_stays_spare_of_no_anchor_switch_triple htf hdeg hports hnoleaf hmax
            m₁ ht2 ht1 hspare hanc1
        have hmu21 : middleCount H c1 = 2 := by
          have hle := middleCount_le_two_of_not_hasMiddleAt hports_card ht2 hnot_t1
          have hge := hmin_all c1 hmax1
          omega
        have ht_nt : t ∉ m₁.triple := by
          simp only [MiddleData.triple, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => by have := m₁.hx3; rw [h] at ht2; omega, ht1,
            fun h => by have := m₁.hy3; rw [h] at ht2; omega⟩
        have hr2_nt : m₂.r ∉ m₁.triple := fun h =>
          Finset.disjoint_left.mp hdisj (m₁.triple_subset_block h) (by simp [MiddleData.block])
        have hr1_in : m₁.r ∈ m₁.triple := by simp [MiddleData.triple]
        have hcol11 : c1 m₁'.r = c1 t := by
          rw [hm1'r]; simp only [c1, switchCut, hr1_in, ht_nt, ↓reduceIte]; exact bool_not_eq_of_ne hc1
        have hcol21 : c1 m₂'.r ≠ c1 t := by
          rw [hm2'r]; simp only [c1, switchCut, hr2_nt, ht_nt, ↓reduceIte]; exact hc2
        exact hcase_BW c1 hmax1 hmu21 m₁' m₂' t (by rw [hm1'r, hm2'r]; exact hne) ht2
          (by rw [hm1'r]; exact ht1) (by rw [hm2'r]; exact ht2') hnot_t1 hcol11 hcol21

/-- Helper: if `t` is a port (`H.degree t = 2`), `t ∉ U`, `w ∈ U`, and `F.Adj w t`, then in
`c' = switchCut c U`, `t` has crossing degree `≤ 1` (contradicting `hnoleaf`). -/
private lemma switchCut_port_leaf_contra {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {c : V → Bool}
    (hnoleaf : ∀ c' : V → Bool, IsMaxCut H c' → ∀ x : V, 2 ≤ (crossingGraph H c').degree x)
    {U : Finset V} (hmax' : IsMaxCut H (switchCut c U))
    {t w : V} (ht2 : H.degree t = 2) (ht_not : t ∉ U) (hw_in : w ∈ U)
    (hwt : (crossingGraph H c).Adj w t) : False := by
  let c' := switchCut c U
  have hnot_adj : ¬ (crossingGraph H c').Adj t w := by
    intro hadj
    apply hadj.2
    simp only [c', switchCut, ht_not, hw_in, ↓reduceIte]
    exact (bool_not_eq_of_ne hwt.2).symm
  have hsub : (crossingGraph H c').neighborFinset t ⊆ (H.neighborFinset t).erase w := by
    intro z hz
    rw [SimpleGraph.mem_neighborFinset] at hz
    refine Finset.mem_erase.mpr ⟨fun h => hnot_adj (h ▸ hz), (SimpleGraph.mem_neighborFinset _ _ _).mpr hz.1⟩
  have hle := Finset.card_le_card hsub
  rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_erase_of_mem,
    SimpleGraph.card_neighborFinset_eq_degree, ht2] at hle
  · have hge := hnoleaf c' hmax' t; omega
  · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (H.symm.symm _ _ hwt.1)

/-- In `prop:mu2`, for a black-centered block `m` (`c m.r = c t`), switching `m.block ∪ {u₁, u₂}`
for twin high common neighbors `u₁, u₂` keeps `t` spare. -/
private lemma switch_twins_keeps_spare_black {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {c : V → Bool}
    (htf : H.CliqueFree 3)
    (hdeg : ∀ x : V, H.degree x = 2 ∨ H.degree x = 3)
    (hports : ∀ p q : V, H.degree p = 2 → H.degree q = 2 → ¬ H.Adj p q)
    (hnoleaf : ∀ c' : V → Bool, IsMaxCut H c' → ∀ x : V, 2 ≤ (crossingGraph H c').degree x)
    (hmax : IsMaxCut H c)
    (m : MiddleData H c) {u₁ u₂ t : V} (hu12 : u₁ ≠ u₂)
    (hu1b : u₁ ∉ m.block) (hu2b : u₂ ∉ m.block)
    (ha1 : (crossingGraph H c).Adj m.a u₁) (hb1 : (crossingGraph H c).Adj m.b u₁)
    (ha2 : (crossingGraph H c).Adj m.a u₂) (hb2 : (crossingGraph H c).Adj m.b u₂)
    (hF1 : (crossingGraph H c).degree u₁ = 3) (hH1 : H.degree u₁ = 3) (hN1 : (noncrossingGraph H c).degree u₁ = 0)
    (hF2 : (crossingGraph H c).degree u₂ = 3) (hH2 : H.degree u₂ = 3) (hN2 : (noncrossingGraph H c).degree u₂ = 0)
    (ht2 : H.degree t = 2) (htr : t ≠ m.r) (hspare : ¬ hasMiddleAt H c t)
    (hcol : c m.r = c t) :
    ¬ hasMiddleAt H (switchCut c (m.block ∪ {u₁, u₂})) t := by
  let U := m.block ∪ {u₁, u₂}
  obtain ⟨hmax', _, _, hHa, hHb⟩ :=
    switch_block_twins_props htf hmax m hu12 hu1b hu2b ha1 hb1 ha2 hb2 hF1 hN1 hF2 hN2
  obtain ⟨z, htz, hzF3⟩ := exists_deg3_neighbor_of_spare hdeg hports hnoleaf hmax ht2 hspare
  have ht_notU : t ∉ U := by
    simp only [U, MiddleData.block, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨⟨fun h => by have := m.hx3; rw [h] at ht2; omega, htr,
      fun h => by have := m.hy3; rw [h] at ht2; omega,
      fun h => by have := m.haH; rw [h] at ht2; omega,
      fun h => by have := m.hbH; rw [h] at ht2; omega⟩,
      fun h => by rw [h] at ht2; omega, fun h => by rw [h] at ht2; omega⟩
  have hz_notU : z ∉ U := by
    simp only [U, MiddleData.block, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨⟨fun h => by have := m.hdx; rw [h] at hzF3; omega,
      fun h => by have := m.hdr; rw [h] at hzF3; omega,
      fun h => by have := m.hdy; rw [h] at hzF3; omega,
      fun h => htz.2 (hcol.symm.trans (m.ca_eq_cr.symm.trans (h ▸ rfl))),
      fun h => htz.2 (hcol.symm.trans (m.cb_eq_cr.symm.trans (h ▸ rfl)))⟩, ?_, ?_⟩
    · intro h
      exact switchCut_port_leaf_contra hnoleaf hmax' ht2 ht_notU
        (Finset.mem_union_right _ (by simp)) ((crossingGraph H c).symm.symm _ _ (h ▸ htz))
    · intro h
      exact switchCut_port_leaf_contra hnoleaf hmax' ht2 ht_notU
        (Finset.mem_union_right _ (by simp)) ((crossingGraph H c).symm.symm _ _ (h ▸ htz))
  have hcz_u1 : c z = c u₁ := bool_eq_of_ne htz.2 (hcol ▸ m.ca_eq_cr.symm ▸ ha1.2)
  have hcz_u2 : c z = c u₂ := bool_eq_of_ne htz.2 (hcol ▸ m.ca_eq_cr.symm ▸ ha2.2)
  have hz_noU : ∀ v ∈ U, ¬ H.Adj z v := by
    intro v hv hzv
    have hvz : H.Adj v z := H.symm.symm _ _ hzv
    simp only [U, MiddleData.block, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl)
    · have hz_in : z ∈ H.neighborFinset m.x := (SimpleGraph.mem_neighborFinset _ _ _).mpr hvz
      rw [m.neighborFinset_H_x] at hz_in
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz_in
      rcases hz_in with rfl | rfl | rfl
      · have := m.hdr; omega
      · exact htz.2 (hcol.symm.trans m.ca_eq_cr.symm)
      · have := m.hmxF; omega
    · have hz_in : z ∈ H.neighborFinset m.r := (SimpleGraph.mem_neighborFinset _ _ _).mpr hvz
      rw [m.neighborFinset_H_r] at hz_in
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz_in
      rcases hz_in with rfl | rfl
      · have := m.hdx; omega
      · have := m.hdy; omega
    · have hz_in : z ∈ H.neighborFinset m.y := (SimpleGraph.mem_neighborFinset _ _ _).mpr hvz
      rw [m.neighborFinset_H_y] at hz_in
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz_in
      rcases hz_in with rfl | rfl | rfl
      · have := m.hdr; omega
      · exact htz.2 (hcol.symm.trans m.cb_eq_cr.symm)
      · have := m.hmyF; omega
    · have hz_in : z ∈ H.neighborFinset m.a := (SimpleGraph.mem_neighborFinset _ _ _).mpr hvz
      rw [hHa] at hz_in
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz_in
      rcases hz_in with rfl | rfl | rfl
      · exact hz_notU (Finset.mem_union_left _ (by simp [MiddleData.block]))
      · exact hz_notU (Finset.mem_union_right _ (by simp))
      · exact hz_notU (Finset.mem_union_right _ (by simp))
    · have hz_in : z ∈ H.neighborFinset m.b := (SimpleGraph.mem_neighborFinset _ _ _).mpr hvz
      rw [hHb] at hz_in
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz_in
      rcases hz_in with rfl | rfl | rfl
      · exact hz_notU (Finset.mem_union_left _ (by simp [MiddleData.block]))
      · exact hz_notU (Finset.mem_union_right _ (by simp))
      · exact hz_notU (Finset.mem_union_right _ (by simp))
    · exact not_noncrossing_adj_of_deg_zero hN1 z ⟨hvz, hcz_u1.symm⟩
    · exact not_noncrossing_adj_of_deg_zero hN2 z ⟨hvz, hcz_u2.symm⟩
  have hzF3' : (crossingGraph H (switchCut c U)).degree z = 3 :=
    (switchCut_neighborFinset_unchanged H c U hz_notU hz_noU).2.trans hzF3
  have htz' : (crossingGraph H (switchCut c U)).Adj t z := by
    refine ⟨htz.1, ?_⟩
    simp only [switchCut, ht_notU, hz_notU, ↓reduceIte]
    exact htz.2
  exact not_hasMiddleAt_of_crossing_deg3 htz' hzF3'

/-- Case A1 of `prop:mu2`: `u - w - t` with `u` newly low from `m` and `w` ordinary small gives
a leaf at `t` after switching `m.block ∪ {u, w}`. -/
private lemma switch_A1_contra {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {c : V → Bool}
    (htf : H.CliqueFree 3)
    (hnoleaf : ∀ c' : V → Bool, IsMaxCut H c' → ∀ x : V, 2 ≤ (crossingGraph H c').degree x)
    (hmax : IsMaxCut H c)
    (m : MiddleData H c) {u w t : V}
    (hub : u ∉ m.block) (hwb : w ∉ m.block) (htb : t ∉ m.block)
    (htu : t ≠ u) (htw : t ≠ w) (ht2 : H.degree t = 2)
    (hau : (crossingGraph H c).Adj m.a u) (hbu : (crossingGraph H c).Adj m.b u)
    (huF3 : (crossingGraph H c).degree u = 3) (huN0 : (noncrossingGraph H c).degree u = 0)
    (huw : (crossingGraph H c).Adj u w)
    (hwF2 : (crossingGraph H c).degree w = 2) (hwN1 : (noncrossingGraph H c).degree w = 1)
    (hwt : (crossingGraph H c).Adj w t) : False := by
  have huw_ne : u ≠ w := (crossingGraph H c).ne_of_adj huw
  have hcw_a : c w = c m.a := bool_eq_of_ne huw.2 hau.2.symm
  have hd_uw : Disjoint m.block ({u, w} : Finset V) := by
    rw [Finset.disjoint_right]; intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have huw_loss : switchLoss H c ({u, w} : Finset V) = 2 := by
    unfold switchLoss
    rw [Finset.sum_pair huw_ne, edgeCountIn_pair (crossingGraph H c) huw_ne,
      edgeCountIn_pair (noncrossingGraph H c) huw_ne, if_pos huw,
      if_neg (not_noncrossing_adj_of_deg_zero huN0 w)]
    unfold switchSlack; omega
  have hF_buw : 2 ≤ crossEdges (crossingGraph H c) m.block ({u, w} : Finset V) := by
    rw [m.crossEdges_F_block_eq_ab hd_uw]
    unfold crossEdges; rw [Finset.sum_pair m.hab]
    have ha : 1 ≤ ((crossingGraph H c).neighborFinset m.a ∩ {u, w}).card :=
      Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hau, by simp⟩⟩
    have hb : 1 ≤ ((crossingGraph H c).neighborFinset m.b ∩ {u, w}).card :=
      Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hbu, by simp⟩⟩
    omega
  have hN_buw : crossEdges (noncrossingGraph H c) m.block ({u, w} : Finset V) = 0 := by
    apply crossEdges_eq_zero; intro x hx y hy hadj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact not_noncrossing_adj_of_deg_zero huN0 x ((noncrossingGraph H c).symm.symm _ _ hadj)
    · simp only [MiddleData.block, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact m.hxa.2 (hadj.2.trans hcw_a)
      · exact not_noncrossing_adj_of_deg_zero m.nr_zero y hadj
      · exact m.hyb.2 (hadj.2.trans (hcw_a.trans (m.ca_eq_cr.trans m.cb_eq_cr.symm)))
      · exact not_noncrossing_adj_of_deg_zero m.na_zero y hadj
      · exact not_noncrossing_adj_of_deg_zero m.nb_zero y hadj
  have hloss : switchLoss H c (m.block ∪ {u, w}) ≤ 0 := by
    rw [switchLoss_union_disjoint H c hd_uw, m.block_switchLoss htf, huw_loss, hN_buw]
    omega
  have hmax' : IsMaxCut H (switchCut c (m.block ∪ {u, w})) :=
    isMaxCut_of_switchLoss_le_zero hmax hloss
  have ht_not : t ∉ m.block ∪ {u, w} := by simp [htb, htu, htw]
  exact switchCut_port_leaf_contra hnoleaf hmax' ht2 ht_not
    (Finset.mem_union_right _ (by simp)) hwt

/-- Case A3b of `prop:mu2`: when `w, T` are ordinary small with `T` mated to `m.x`, switching
`{w, T}` keeps spare port `t` spare (both when `m` is black-centered and when `m` has an anchor
on `t`). -/
private lemma switch_A3b_keeps_spare {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {c : V → Bool}
    (hdeg : ∀ x : V, H.degree x = 2 ∨ H.degree x = 3)
    (hports : ∀ p q : V, H.degree p = 2 → H.degree q = 2 → ¬ H.Adj p q)
    (hnoleaf : ∀ c' : V → Bool, IsMaxCut H c' → ∀ x : V, 2 ≤ (crossingGraph H c').degree x)
    (hmax : IsMaxCut H c)
    (m : MiddleData H c) {u w T t : V}
    (hub : u ∉ m.block) (hwb : w ∉ m.block) (hTb : T ∉ m.block)
    (ht2 : H.degree t = 2) (htw : t ≠ w) (htT : t ≠ T)
    (hspare : ¬ hasMiddleAt H c t)
    (hau : (crossingGraph H c).Adj m.a u) (hbu : (crossingGraph H c).Adj m.b u)
    (huF3 : (crossingGraph H c).degree u = 3) (huH3 : H.degree u = 3)
    (huw : (crossingGraph H c).Adj u w) (hwt : (crossingGraph H c).Adj w T)
    (hwF2 : (crossingGraph H c).degree w = 2)
    (hTF2 : (crossingGraph H c).degree T = 2)
    (hori : c m.r = c t ∨ HasAnchor H c m t) :
    ¬ hasMiddleAt H (switchCut c {w, T}) t := by
  have hcw_a : c w = c m.a := bool_eq_of_ne huw.2 hau.2.symm
  have ht_not : t ∉ ({w, T} : Finset V) := by simp [htw, htT]
  rcases hori with hcol | hanc
  · -- Black-centered `m`: pick a degree-3 crossing neighbor `z` of `t`.
    obtain ⟨z, htz, hzF3⟩ := exists_deg3_neighbor_of_spare hdeg hports hnoleaf hmax ht2 hspare
    have hzN0 : (noncrossingGraph H c).degree z = 0 :=
      (noncrossing_deg_eq_zero_of_crossing_deg_three hdeg hzF3).2
    have hz_not : z ∉ ({w, T} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => by rw [h] at hzF3; omega, fun h => by rw [h] at hzF3; omega⟩
    have hFw : (crossingGraph H c).neighborFinset w = {u, T} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rw [SimpleGraph.mem_neighborFinset]
        rcases hv with rfl | rfl
        · exact (crossingGraph H c).symm.symm _ _ huw
        · exact hwt
      · rw [Finset.card_pair (fun h => by rw [h] at huF3; omega),
          SimpleGraph.card_neighborFinset_eq_degree, hwF2]
    have hFu : (crossingGraph H c).neighborFinset u = {m.a, m.b, w} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rw [SimpleGraph.mem_neighborFinset]
        rcases hv with rfl | rfl | rfl
        · exact (crossingGraph H c).symm.symm _ _ hau
        · exact (crossingGraph H c).symm.symm _ _ hbu
        · exact huw
      · rw [Finset.card_insert_of_notMem, Finset.card_pair,
          SimpleGraph.card_neighborFinset_eq_degree, huF3]
        · intro h; exact hwb (h ▸ by simp [MiddleData.block])
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨m.hab, fun h => hwb (h ▸ by simp [MiddleData.block])⟩
    have hz_no : ∀ v ∈ ({w, T} : Finset V), ¬ H.Adj z v := by
      intro v hv hzv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with hvw | hvT
      · rw [hvw] at hzv
        by_cases hczw : c z = c w
        · exact not_noncrossing_adj_of_deg_zero hzN0 w ⟨hzv, hczw⟩
        · have hz_in : z ∈ (crossingGraph H c).neighborFinset w :=
            (SimpleGraph.mem_neighborFinset _ _ _).mpr ⟨H.symm.symm _ _ hzv, Ne.symm hczw⟩
          rw [hFw] at hz_in
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz_in
          rcases hz_in with hzu | hzT
          · rw [hzu] at htz
            have ht_in : t ∈ (crossingGraph H c).neighborFinset u :=
              (SimpleGraph.mem_neighborFinset _ _ _).mpr ((crossingGraph H c).symm.symm _ _ htz)
            rw [hFu] at ht_in
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht_in
            rcases ht_in with h | h | h
            · have := m.haH; rw [h] at ht2; omega
            · have := m.hbH; rw [h] at ht2; omega
            · exact htw h
          · rw [hzT] at hzF3; omega
      · rw [hvT] at hzv
        have hczT : c z = c T := bool_eq_of_ne htz.2 (hcol ▸ m.ca_eq_cr.symm ▸ hcw_a ▸ hwt.2)
        exact not_noncrossing_adj_of_deg_zero hzN0 T ⟨hzv, hczT⟩
    have hzF3' : (crossingGraph H (switchCut c {w, T})).degree z = 3 :=
      (switchCut_neighborFinset_unchanged H c {w, T} hz_not hz_no).2.trans hzF3
    have htz' : (crossingGraph H (switchCut c {w, T})).Adj t z := by
      refine ⟨htz.1, ?_⟩; simp only [switchCut, ht_not, hz_not, ↓reduceIte]; exact htz.2
    exact not_hasMiddleAt_of_crossing_deg3 htz' hzF3'
  · -- White-centered `m` with anchor `anc ∈ {m.a, m.b}`: `H.neighborFinset anc = {arm, t, u}`
    -- avoids `{w, T}`, so `anc` stays crossing degree `3` and adjacent to `t`.
    obtain ⟨anc, arm, hanc_in, harm_in, harm_H3, hanc_arm, hanc_t, hanc_u, hanc_H3, hanc_F3⟩ :
        ∃ anc arm : V, anc ∈ m.block ∧ arm ∈ m.block ∧ H.degree arm = 3 ∧
          H.Adj anc arm ∧ (crossingGraph H c).Adj anc t ∧ H.Adj anc u ∧
          H.degree anc = 3 ∧ (crossingGraph H c).degree anc = 3 := by
      rcases hanc with ha | hb
      · exact ⟨m.a, m.x, by simp [MiddleData.block], by simp [MiddleData.block], m.hx3,
          H.symm.symm _ _ m.hxa.1, ha, hau.1, m.haH, m.haF⟩
      · exact ⟨m.b, m.y, by simp [MiddleData.block], by simp [MiddleData.block], m.hy3,
          H.symm.symm _ _ m.hyb.1, hb, hbu.1, m.hbH, m.hbF⟩
    have hH_anc : H.neighborFinset anc = {arm, t, u} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rw [SimpleGraph.mem_neighborFinset]
        rcases hv with rfl | rfl | rfl
        · exact hanc_arm
        · exact hanc_t.1
        · exact hanc_u
      · rw [Finset.card_insert_of_notMem, Finset.card_pair,
          SimpleGraph.card_neighborFinset_eq_degree, hanc_H3]
        · intro h; rw [h] at ht2; omega
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => by rw [h] at harm_H3; omega, fun h => hub (h ▸ harm_in)⟩
    have hanc_not : anc ∉ ({w, T} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hwb (h ▸ hanc_in), fun h => hTb (h ▸ hanc_in)⟩
    have hanc_no : ∀ v ∈ ({w, T} : Finset V), ¬ H.Adj anc v := by
      intro v hv hadj
      have hv_in : v ∈ ({arm, t, u} : Finset V) :=
        hH_anc ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv hv_in
      rcases hv with rfl | rfl <;> rcases hv_in with h | h | h
      · exact hwb (h ▸ harm_in)
      · exact htw h.symm
      · rw [h] at hwF2; omega
      · exact hTb (h ▸ harm_in)
      · exact htT h.symm
      · rw [h] at hTF2; omega
    have hanc_F3' : (crossingGraph H (switchCut c {w, T})).degree anc = 3 :=
      (switchCut_neighborFinset_unchanged H c {w, T} hanc_not hanc_no).2.trans hanc_F3
    have ht_anc' : (crossingGraph H (switchCut c {w, T})).Adj t anc := by
      refine ⟨H.symm.symm _ _ hanc_t.1, ?_⟩
      simp only [switchCut, ht_not, hanc_not, ↓reduceIte]
      exact hanc_t.2.symm
    exact not_hasMiddleAt_of_crossing_deg3 ht_anc' hanc_F3'

/-- Case B1 of `prop:mu2`: `u - t - T` with `u` newly low from `m₁` and `T` newly low from
disjoint `m₂` yields a max cut destroying both `m₁.r` and `m₂.r`. -/
private lemma switch_B1_contra {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {c : V → Bool}
    (htf : H.CliqueFree 3)
    (hports_card : (Finset.univ.filter (fun v : V => H.degree v = 2)).card = 3)
    (hmin_all : ∀ c' : V → Bool, IsMaxCut H c' → 2 ≤ middleCount H c')
    (hmax : IsMaxCut H c)
    (m₁ m₂ : MiddleData H c) (hne : m₁.r ≠ m₂.r)
    (hdisj : Disjoint m₁.block m₂.block)
    (hnoN : crossEdges (noncrossingGraph H c) m₁.block m₂.block = 0)
    {u t T : V} (huT : u ≠ T)
    (hu1 : u ∉ m₁.block) (hu2 : u ∉ m₂.block)
    (ht1 : t ∉ m₁.block) (ht2 : t ∉ m₂.block)
    (hT1 : T ∉ m₁.block) (hT2 : T ∉ m₂.block)
    (ha1u : (crossingGraph H c).Adj m₁.a u) (hb1u : (crossingGraph H c).Adj m₁.b u)
    (huF3 : (crossingGraph H c).degree u = 3) (huN0 : (noncrossingGraph H c).degree u = 0)
    (ha2T : (crossingGraph H c).Adj m₂.a T) (hb2T : (crossingGraph H c).Adj m₂.b T)
    (hTF3 : (crossingGraph H c).degree T = 3) (hTN0 : (noncrossingGraph H c).degree T = 0)
    (hut : (crossingGraph H c).Adj u t) (htT : (crossingGraph H c).Adj t T)
    (htF2 : (crossingGraph H c).degree t = 2) (htN0 : (noncrossingGraph H c).degree t = 0) :
    False := by
  let F := crossingGraph H c
  let N := noncrossingGraph H c
  have hut_ne : u ≠ t := F.ne_of_adj hut
  have htT_ne : t ≠ T := F.ne_of_adj htT
  have hB_loss : switchLoss H c (m₁.block ∪ m₂.block) ≤ 4 := by
    rw [switchLoss_union_disjoint H c hdisj, m₁.block_switchLoss htf, m₂.block_switchLoss htf, hnoN]
    omega
  let S : Finset V := {u, t, T}
  have hS_loss : switchLoss H c S = 4 := by
    have hd1 : Disjoint ({u} : Finset V) ({t, T} : Finset V) := by simp [hut_ne, huT]
    have hSeq : S = {u} ∪ {t, T} := by ext z; simp [S]; tauto
    rw [hSeq, switchLoss_union_disjoint H c hd1, switchLoss_singleton]
    have htT_loss : switchLoss H c ({t, T} : Finset V) = 3 := by
      unfold switchLoss
      rw [Finset.sum_pair htT_ne, edgeCountIn_pair F htT_ne, edgeCountIn_pair N htT_ne,
        if_pos htT, if_neg (not_noncrossing_adj_of_deg_zero htN0 T)]
      unfold switchSlack; omega
    have hF_utT : crossEdges F {u} {t, T} = 1 := by
      unfold crossEdges; rw [Finset.sum_singleton]
      have hnot_uT : ¬ F.Adj u T := fun h => h.2 (bool_eq_of_ne hut.2.symm htT.2)
      have hI : F.neighborFinset u ∩ {t, T} = {t} := by
        ext z; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨huz, rfl | rfl⟩
          · rfl
          · exact (hnot_uT huz).elim
        · rintro rfl; exact ⟨hut, Or.inl rfl⟩
      rw [hI, Finset.card_singleton]
    have hN_utT : crossEdges N {u} {t, T} = 0 := by
      apply crossEdges_eq_zero; intro x hx y _ hadj
      rw [Finset.mem_singleton] at hx; subst hx
      exact not_noncrossing_adj_of_deg_zero huN0 y hadj
    rw [htT_loss, hF_utT, hN_utT]
    unfold switchSlack; omega
  have hd_BS : Disjoint (m₁.block ∪ m₂.block) S := by
    rw [Finset.disjoint_right]; intro z hz
    simp only [S, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, not_or] at hz ⊢
    rcases hz with rfl | rfl | rfl
    · exact ⟨hu1, hu2⟩
    · exact ⟨ht1, ht2⟩
    · exact ⟨hT1, hT2⟩
  have hF_BS : 4 ≤ crossEdges (crossingGraph H c) (m₁.block ∪ m₂.block) S := by
    rw [crossEdges_union_left (crossingGraph H c) m₁.block m₂.block S hdisj]
    have h1 : 2 ≤ crossEdges (crossingGraph H c) m₁.block S := by
      rw [m₁.crossEdges_F_block_eq_ab (Disjoint.mono_left Finset.subset_union_left hd_BS)]
      unfold crossEdges; rw [Finset.sum_pair m₁.hab]
      have ha : 1 ≤ ((crossingGraph H c).neighborFinset m₁.a ∩ S).card :=
        Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr ha1u, by simp [S]⟩⟩
      have hb : 1 ≤ ((crossingGraph H c).neighborFinset m₁.b ∩ S).card :=
        Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hb1u, by simp [S]⟩⟩
      omega
    have h2 : 2 ≤ crossEdges (crossingGraph H c) m₂.block S := by
      rw [m₂.crossEdges_F_block_eq_ab (Disjoint.mono_left Finset.subset_union_right hd_BS)]
      unfold crossEdges; rw [Finset.sum_pair m₂.hab]
      have ha : 1 ≤ ((crossingGraph H c).neighborFinset m₂.a ∩ S).card :=
        Finset.card_pos.mpr ⟨T, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr ha2T, by simp [S]⟩⟩
      have hb : 1 ≤ ((crossingGraph H c).neighborFinset m₂.b ∩ S).card :=
        Finset.card_pos.mpr ⟨T, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hb2T, by simp [S]⟩⟩
      omega
    omega
  have hN_BS : crossEdges (noncrossingGraph H c) (m₁.block ∪ m₂.block) S = 0 := by
    apply crossEdges_eq_zero; intro x _ y hy hadj
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact not_noncrossing_adj_of_deg_zero huN0 x (N.symm.symm _ _ hadj)
    · exact not_noncrossing_adj_of_deg_zero htN0 x (N.symm.symm _ _ hadj)
    · exact not_noncrossing_adj_of_deg_zero hTN0 x (N.symm.symm _ _ hadj)
  let U := (m₁.block ∪ m₂.block) ∪ S
  have hloss : switchLoss H c U ≤ 0 := by
    change switchLoss H c ((m₁.block ∪ m₂.block) ∪ S) ≤ 0
    rw [switchLoss_union_disjoint H c hd_BS, hS_loss, hN_BS]
    omega
  have hmax' : IsMaxCut H (switchCut c U) := isMaxCut_of_switchLoss_le_zero hmax hloss
  -- Both `m₁.r` and `m₂.r` are destroyed because `m₁.mx, m₂.mx ∉ U`.
  have hdest : ∀ (n₁ n₂ : MiddleData H c), n₁.block ⊆ U →
      crossEdges N n₁.block n₂.block = 0 →
      (∀ z ∈ U, z ∈ n₁.block ∨ z ∈ n₂.block ∨ z ∈ S) →
      ¬ hasMiddleAt H (switchCut c U) n₁.r := by
    intro n₁ n₂ hsub1 hnoN1 hcov
    have hmx_not : n₁.mx ∉ U := by
      intro hm
      rcases hcov n₁.mx hm with h1 | h2 | hS
      · exact n₁.mx_not_mem_block htf h1
      · have hpos : 0 < crossEdges N n₁.block n₂.block := by
          unfold crossEdges
          have hle := Finset.single_le_sum (f := fun w => (N.neighborFinset w ∩ n₂.block).card)
            (fun _ _ => Nat.zero_le _) (by simp [MiddleData.block] : n₁.x ∈ n₁.block)
          have hp : 0 < (N.neighborFinset n₁.x ∩ n₂.block).card :=
            Finset.card_pos.mpr ⟨n₁.mx, Finset.mem_inter.mpr
              ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr n₁.hxmx, h2⟩⟩
          omega
        omega
      · simp only [S, Finset.mem_insert, Finset.mem_singleton] at hS
        have := n₁.nmx_one
        rcases hS with h | h | h <;> (rw [h] at this; omega)
    have hx_in : n₁.x ∈ U := hsub1 (by simp [MiddleData.block])
    have hr_in : n₁.r ∈ U := hsub1 (by simp [MiddleData.block])
    have ha_in : n₁.a ∈ U := hsub1 (by simp [MiddleData.block])
    have hFx' : (crossingGraph H (switchCut c U)).neighborFinset n₁.x = {n₁.r, n₁.a, n₁.mx} := by
      ext z
      rw [SimpleGraph.mem_neighborFinset, crossingGraph_adj]
      have hH : H.Adj n₁.x z ↔ z = n₁.r ∨ z = n₁.a ∨ z = n₁.mx := by
        have := SimpleGraph.mem_neighborFinset H n₁.x z
        rw [n₁.neighborFinset_H_x] at this; simpa using this.symm
      rw [hH]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact fun h => h.1
      · intro hz
        refine ⟨hz, ?_⟩
        rcases hz with rfl | rfl | rfl
        · simp only [switchCut, hx_in, hr_in, ↓reduceIte]; exact bool_not_ne_not_of_ne n₁.hxr.2
        · simp only [switchCut, hx_in, ha_in, ↓reduceIte]; exact bool_not_ne_not_of_ne n₁.hxa.2
        · simp only [switchCut, hx_in, hmx_not, ↓reduceIte]; rw [n₁.cmx_eq_cx]; exact bool_not_ne_self _
    have hdx' : (crossingGraph H (switchCut c U)).degree n₁.x = 3 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hFx',
        Finset.card_insert_of_notMem, Finset.card_pair]
      · intro h; exact n₁.mx_not_mem_block htf (h ▸ by simp [MiddleData.block])
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨n₁.har.symm, fun h => n₁.mx_not_mem_block htf (h ▸ by simp [MiddleData.block])⟩
    have hrx' : (crossingGraph H (switchCut c U)).Adj n₁.r n₁.x := by
      refine ⟨H.symm.symm _ _ n₁.hxr.1, ?_⟩
      simp only [switchCut, hr_in, hx_in, ↓reduceIte]; exact bool_not_ne_not_of_ne n₁.hxr.2.symm
    exact not_hasMiddleAt_of_crossing_deg3 hrx' hdx'
  have hnot1 := hdest m₁ m₂ (Finset.subset_union_left.trans Finset.subset_union_left) hnoN
    (fun z hz => by
      rcases Finset.mem_union.mp hz with h12 | hS
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr hS))
  have hnoN_sym : crossEdges N m₂.block m₁.block = 0 := by rw [crossEdges_comm]; exact hnoN
  have hnot2 := hdest m₂ m₁ (Finset.subset_union_right.trans Finset.subset_union_left) hnoN_sym
    (fun z hz => by
      rcases Finset.mem_union.mp hz with h12 | hS
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · exact Or.inr (Or.inl h1)
        · exact Or.inl h2
      · exact Or.inr (Or.inr hS))
  have hle1 := middleCount_le_one_of_two_not_hasMiddleAt hports_card hne m₁.hr2 m₂.hr2 hnot1 hnot2
  have hge2 := hmin_all _ hmax'
  omega

/-- Case B2 of `prop:mu2`: `u - t - T` with `u` newly low from `m` and `T` ordinary small unmated
to `m.x, m.y` yields a max cut destroying both `m.r` and `t`. -/
private lemma switch_B2_contra {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {c : V → Bool}
    (htf : H.CliqueFree 3)
    (hports_card : (Finset.univ.filter (fun v : V => H.degree v = 2)).card = 3)
    (hmin_all : ∀ c' : V → Bool, IsMaxCut H c' → 2 ≤ middleCount H c')
    (hmax : IsMaxCut H c)
    (m : MiddleData H c) {u t T : V} (huT : u ≠ T)
    (hub : u ∉ m.block) (htb : t ∉ m.block) (hTb : T ∉ m.block)
    (ht2 : H.degree t = 2) (htr : t ≠ m.r)
    (hau : (crossingGraph H c).Adj m.a u) (hbu : (crossingGraph H c).Adj m.b u)
    (huF3 : (crossingGraph H c).degree u = 3) (huH3 : H.degree u = 3) (huN0 : (noncrossingGraph H c).degree u = 0)
    (hut : (crossingGraph H c).Adj u t) (htT : (crossingGraph H c).Adj t T)
    (htF2 : (crossingGraph H c).degree t = 2) (htN0 : (noncrossingGraph H c).degree t = 0)
    (hTF2 : (crossingGraph H c).degree T = 2) (hTN1 : (noncrossingGraph H c).degree T = 1)
    (hnotmx : ¬ (noncrossingGraph H c).Adj m.x T)
    (hnotmy : ¬ (noncrossingGraph H c).Adj m.y T) : False := by
  let F := crossingGraph H c
  let N := noncrossingGraph H c
  have hut_ne : u ≠ t := F.ne_of_adj hut
  have htT_ne : t ≠ T := F.ne_of_adj htT
  let S : Finset V := {u, t, T}
  have hS_loss : switchLoss H c S = 2 := by
    have hd1 : Disjoint ({u} : Finset V) ({t, T} : Finset V) := by simp [hut_ne, huT]
    have hSeq : S = {u} ∪ {t, T} := by ext z; simp [S]; tauto
    rw [hSeq, switchLoss_union_disjoint H c hd1, switchLoss_singleton]
    have htT_loss : switchLoss H c ({t, T} : Finset V) = 1 := by
      unfold switchLoss
      rw [Finset.sum_pair htT_ne, edgeCountIn_pair F htT_ne, edgeCountIn_pair N htT_ne,
        if_pos htT, if_neg (not_noncrossing_adj_of_deg_zero htN0 T)]
      unfold switchSlack; omega
    have hF_utT : crossEdges F {u} {t, T} = 1 := by
      unfold crossEdges; rw [Finset.sum_singleton]
      have hnot_uT : ¬ F.Adj u T := fun h => h.2 (bool_eq_of_ne hut.2.symm htT.2)
      have hI : F.neighborFinset u ∩ {t, T} = {t} := by
        ext z; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨huz, rfl | rfl⟩
          · rfl
          · exact (hnot_uT huz).elim
        · rintro rfl; exact ⟨hut, Or.inl rfl⟩
      rw [hI, Finset.card_singleton]
    have hN_utT : crossEdges N {u} {t, T} = 0 := by
      apply crossEdges_eq_zero; intro x hx y _ hadj
      rw [Finset.mem_singleton] at hx; subst hx
      exact not_noncrossing_adj_of_deg_zero huN0 y hadj
    rw [htT_loss, hF_utT, hN_utT]
    unfold switchSlack; omega
  have hd_BS : Disjoint m.block S := by
    rw [Finset.disjoint_right]; intro z hz
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hF_BS : 2 ≤ crossEdges (crossingGraph H c) m.block S := by
    rw [m.crossEdges_F_block_eq_ab hd_BS]
    unfold crossEdges; rw [Finset.sum_pair m.hab]
    have ha : 1 ≤ ((crossingGraph H c).neighborFinset m.a ∩ S).card :=
      Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hau, by simp [S]⟩⟩
    have hb : 1 ≤ ((crossingGraph H c).neighborFinset m.b ∩ S).card :=
      Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hbu, by simp [S]⟩⟩
    omega
  have hN_BS : crossEdges (noncrossingGraph H c) m.block S = 0 := by
    apply crossEdges_eq_zero; intro x hx y hy hadj
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact not_noncrossing_adj_of_deg_zero huN0 x (N.symm.symm _ _ hadj)
    · exact not_noncrossing_adj_of_deg_zero htN0 x (N.symm.symm _ _ hadj)
    · simp only [MiddleData.block, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact hnotmx hadj
      · exact not_noncrossing_adj_of_deg_zero m.nr_zero y hadj
      · exact hnotmy hadj
      · exact not_noncrossing_adj_of_deg_zero m.na_zero y hadj
      · exact not_noncrossing_adj_of_deg_zero m.nb_zero y hadj
  let U := m.block ∪ S
  have hloss : switchLoss H c U ≤ 0 := by
    change switchLoss H c (m.block ∪ S) ≤ 0
    rw [switchLoss_union_disjoint H c hd_BS, m.block_switchLoss htf, hS_loss, hN_BS]
    omega
  have hmax' : IsMaxCut H (switchCut c U) := isMaxCut_of_switchLoss_le_zero hmax hloss
  -- Destroy `m.r` (since `m.mx ∉ U`).
  have hmx_not : m.mx ∉ U := by
    simp only [U, S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨m.mx_not_mem_block htf, fun h => by have := m.nmx_one; rw [h] at this; omega,
      fun h => by have := m.nmx_one; rw [h] at this; omega,
      fun h => hnotmx (h ▸ m.hxmx)⟩
  have hx_in : m.x ∈ U := Finset.mem_union_left _ (by simp [MiddleData.block])
  have hr_in : m.r ∈ U := Finset.mem_union_left _ (by simp [MiddleData.block])
  have ha_in : m.a ∈ U := Finset.mem_union_left _ (by simp [MiddleData.block])
  have hFx' : (crossingGraph H (switchCut c U)).neighborFinset m.x = {m.r, m.a, m.mx} := by
    ext z
    rw [SimpleGraph.mem_neighborFinset, crossingGraph_adj]
    have hH : H.Adj m.x z ↔ z = m.r ∨ z = m.a ∨ z = m.mx := by
      have := SimpleGraph.mem_neighborFinset H m.x z
      rw [m.neighborFinset_H_x] at this; simpa using this.symm
    rw [hH]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact fun h => h.1
    · intro hz
      refine ⟨hz, ?_⟩
      rcases hz with rfl | rfl | rfl
      · simp only [switchCut, hx_in, hr_in, ↓reduceIte]; exact bool_not_ne_not_of_ne m.hxr.2
      · simp only [switchCut, hx_in, ha_in, ↓reduceIte]; exact bool_not_ne_not_of_ne m.hxa.2
      · simp only [switchCut, hx_in, hmx_not, ↓reduceIte]; rw [m.cmx_eq_cx]; exact bool_not_ne_self _
  have hdx' : (crossingGraph H (switchCut c U)).degree m.x = 3 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hFx',
      Finset.card_insert_of_notMem, Finset.card_pair]
    · intro h; exact m.mx_not_mem_block htf (h ▸ by simp [MiddleData.block])
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨m.har.symm, fun h => m.mx_not_mem_block htf (h ▸ by simp [MiddleData.block])⟩
  have hrx' : (crossingGraph H (switchCut c U)).Adj m.r m.x := by
    refine ⟨H.symm.symm _ _ m.hxr.1, ?_⟩
    simp only [switchCut, hr_in, hx_in, ↓reduceIte]; exact bool_not_ne_not_of_ne m.hxr.2.symm
  have hnot_r := not_hasMiddleAt_of_crossing_deg3 hrx' hdx'
  -- Destroy `t` (since `H.neighborFinset u = {m.a, m.b, t} ⊆ U` keeps `u` at crossing degree `3`).
  have hHu : H.neighborFinset u = {m.a, m.b, t} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rw [SimpleGraph.mem_neighborFinset]
      rcases hv with rfl | rfl | rfl
      · exact H.symm.symm _ _ hau.1
      · exact H.symm.symm _ _ hbu.1
      · exact hut.1
    · rw [Finset.card_insert_of_notMem, Finset.card_pair,
        SimpleGraph.card_neighborFinset_eq_degree, huH3]
      · intro h; exact htb (h ▸ by simp [MiddleData.block])
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨m.hab, fun h => htb (h ▸ by simp [MiddleData.block])⟩
  have hu_in : u ∈ U := Finset.mem_union_right _ (by simp [S])
  have ht_in : t ∈ U := Finset.mem_union_right _ (by simp [S])
  have hu_all : ∀ z : V, H.Adj u z → z ∈ U := by
    intro z huz
    have hz_in : z ∈ ({m.a, m.b, t} : Finset V) :=
      hHu ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr huz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz_in
    rcases hz_in with rfl | rfl | rfl
    · exact Finset.mem_union_left _ (by simp [MiddleData.block])
    · exact Finset.mem_union_left _ (by simp [MiddleData.block])
    · exact ht_in
  have huF3' : (crossingGraph H (switchCut c U)).degree u = 3 :=
    (switchCut_neighborFinset_inside H c U hu_in hu_all).2.trans huF3
  have htu' : (crossingGraph H (switchCut c U)).Adj t u := by
    refine ⟨H.symm.symm _ _ hut.1, ?_⟩
    simp only [switchCut, ht_in, hu_in, ↓reduceIte]; exact bool_not_ne_not_of_ne hut.2.symm
  have hnot_t := not_hasMiddleAt_of_crossing_deg3 htu' huF3'
  have hle1 := middleCount_le_one_of_two_not_hasMiddleAt hports_card htr.symm m.hr2 ht2 hnot_r hnot_t
  have hge2 := hmin_all _ hmax'
  omega

/-- Case B3 of `prop:mu2`: when `u - t - T` has `T` mated to `m₁.x` and both `m₁, m₂` are
black-centered, switching `m₁.triple` produces a 2-middle cut satisfying `Cond2`. -/
private lemma switch_B3_produces_cond2 {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {c : V → Bool}
    (htf : H.CliqueFree 3)
    (hdeg : ∀ x : V, H.degree x = 2 ∨ H.degree x = 3)
    (hports_card : (Finset.univ.filter (fun v : V => H.degree v = 2)).card = 3)
    (hports : ∀ p q : V, H.degree p = 2 → H.degree q = 2 → ¬ H.Adj p q)
    (hnoleaf : ∀ c' : V → Bool, IsMaxCut H c' → ∀ x : V, 2 ≤ (crossingGraph H c').degree x)
    (hmin_all : ∀ c' : V → Bool, IsMaxCut H c' → 2 ≤ middleCount H c')
    (hmax : IsMaxCut H c)
    (m₁ m₂ : MiddleData H c) (hne : m₁.r ≠ m₂.r)
    (hdisj : Disjoint m₁.block m₂.block)
    (hnoN : crossEdges (noncrossingGraph H c) m₁.block m₂.block = 0)
    {t T : V} (ht2 : H.degree t = 2) (ht1 : t ≠ m₁.r) (ht2' : t ≠ m₂.r)
    (hcol1 : c m₁.r = c t) (hcol2 : c m₂.r = c t)
    (htT : (crossingGraph H c).Adj t T)
    (hmx : (noncrossingGraph H c).Adj m₁.x T) :
    ∃ c' : V → Bool, IsMaxCut H c' ∧ middleCount H c' = 2 ∧ Cond2 H c' := by
  let c' := switchCut c m₁.triple
  have hT_eq : T = m₁.mx :=
    maxCut_noncrossing_matching (subcubic_of_deg23 hdeg) hmax hmx m₁.hxmx
  obtain ⟨hmax', hFr', hFx', hFy', _, _, _, hmid1', _, _, hdmx', _, _⟩ :=
    m₁.switch_triple_props htf hmax
  obtain ⟨m₁', hm1'r⟩ := MiddleData.exists_ofHasMiddleAt htf hdeg hnoleaf hports hmax' hmid1'
  obtain ⟨m₂', hm2'r, _, _⟩ :=
    preserve_middle_of_switch_triple htf hdeg hnoleaf hports hmax m₁ m₂ hdisj hnoN
  have ht_nt : t ∉ m₁.triple := by
    simp only [MiddleData.triple, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => by have := m₁.hx3; rw [h] at ht2; omega, ht1,
      fun h => by have := m₁.hy3; rw [h] at ht2; omega⟩
  have hT_nt : T ∉ m₁.triple := fun h => m₁.mx_not_mem_block htf (hT_eq ▸ m₁.triple_subset_block h)
  have htT' : (crossingGraph H c').Adj t T := by
    refine ⟨htT.1, ?_⟩; simp only [c', switchCut, ht_nt, hT_nt, ↓reduceIte]; exact htT.2
  have hT_deg3' : (crossingGraph H c').degree T = 3 := hT_eq ▸ hdmx'
  have hnot_t' : ¬ hasMiddleAt H c' t := not_hasMiddleAt_of_crossing_deg3 htT' hT_deg3'
  have hmu2' : middleCount H c' = 2 := by
    have hle := middleCount_le_two_of_not_hasMiddleAt hports_card ht2 hnot_t'
    have hge := hmin_all c' hmax'
    omega
  -- Show `T ∈ {m₁'.a, m₁'.b}` so `HasAnchor H c' m₁' t`.
  have hxy_set : (m₁'.x = m₁.x ∧ m₁'.y = m₁.y) ∨ (m₁'.x = m₁.y ∧ m₁'.y = m₁.x) := by
    have hx_in : m₁'.x ∈ ({m₁.x, m₁.y} : Finset V) :=
      hFr' ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr
        (hm1'r ▸ (crossingGraph H c').symm.symm _ _ m₁'.hxr)
    have hy_in : m₁'.y ∈ ({m₁.x, m₁.y} : Finset V) :=
      hFr' ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr (hm1'r ▸ m₁'.hry)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in hy_in
    rcases hx_in with h1 | h1 <;> rcases hy_in with h2 | h2
    · exact (m₁'.hxy (h1.trans h2.symm)).elim
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact (m₁'.hxy (h1.trans h2.symm)).elim
  have hanc' : HasAnchor H c' m₁' t := by
    rcases hxy_set with ⟨hx_eq, _⟩ | ⟨_, hy_eq⟩
    · have ha_in : m₁'.a ∈ ({m₁.r, m₁.mx} : Finset V) :=
        hFx' ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr (hx_eq ▸ m₁'.hxa)
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in
      rcases ha_in with h1 | h1
      · exact (m₁'.har (h1.trans hm1'r.symm)).elim
      · left; rw [h1, ← hT_eq]; exact (crossingGraph H c').symm.symm _ _ htT'
    · have hb_in : m₁'.b ∈ ({m₁.r, m₁.mx} : Finset V) :=
        hFx' ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr (hy_eq ▸ m₁'.hyb)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb_in
      rcases hb_in with h1 | h1
      · exact (m₁'.hbr (h1.trans hm1'r.symm)).elim
      · right; rw [h1, ← hT_eq]; exact (crossingGraph H c').symm.symm _ _ htT'
  have hr2_nt : m₂.r ∉ m₁.triple := fun h =>
    Finset.disjoint_left.mp hdisj (m₁.triple_subset_block h) (by simp [MiddleData.block])
  have hr1_in : m₁.r ∈ m₁.triple := by simp [MiddleData.triple]
  have hcol2' : c' m₂'.r = c' t := by
    rw [hm2'r]; simp only [c', switchCut, hr2_nt, ht_nt, ↓reduceIte]; exact hcol2
  have hcol1' : c' m₁'.r ≠ c' t := by
    rw [hm1'r]; simp only [c', switchCut, hr1_in, ht_nt, ↓reduceIte]
    rw [hcol1]; exact bool_not_ne_self _
  exact ⟨c', hmax', hmu2', m₂', m₁', t, by rw [hm2'r, hm1'r]; exact hne.symm, ht2,
    by rw [hm2'r]; exact ht2', by rw [hm1'r]; exact ht1, hnot_t', hcol2', hcol1', hanc'⟩

/-- Proposition `prop:mu2` (Two-Middle Minimum `μ = 2`): if every endport-free maximum cut of `H`
has at least `2` middle triples and some endport-free maximum cut achieves `2`, then
`ι₁(H) ≤ k - 1`. -/
theorem no_endport_mu2 {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ}
    (hHY : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Connected → (∀ v : Fin n, 2 ≤ G.degree v) → (∃ v : Fin n, 3 ≤ G.degree v) →
      (∀ C₁ C₂ : (lowSubgraph G).ConnectedComponent,
        4 ≤ (lowCompVerts G C₁).card → 4 ≤ (lowCompVerts G C₂).card → C₁ = C₂) →
      2 * totalDominationNumber G ≤ n + hyChargedCount G)
    (hcard : Fintype.card V = 4 * k - 1)
    (hconn : H.Connected)
    (htf : H.CliqueFree 3)
    (hdeg : ∀ x : V, H.degree x = 2 ∨ H.degree x = 3)
    (hports_card : (Finset.univ.filter (fun v : V => H.degree v = 2)).card = 3)
    (hports : ∀ p q : V, H.degree p = 2 → H.degree q = 2 → ¬ H.Adj p q)
    (hnoleaf : ∀ c' : V → Bool, IsMaxCut H c' → ∀ x : V, 2 ≤ (crossingGraph H c').degree x)
    (hAntipodal : ∀ (c' : V → Bool), IsMaxCut H c' →
      ∀ (x r y a b w : V),
        x ≠ y → H.degree r = 2 → H.degree x = 3 → H.degree y = 3 →
        (crossingGraph H c').degree x = 2 → (crossingGraph H c').degree r = 2 →
        (crossingGraph H c').degree y = 2 →
        (crossingGraph H c').Adj x r → (crossingGraph H c').Adj r y →
        a ≠ r → b ≠ r → a ≠ b →
        (crossingGraph H c').Adj x a → (crossingGraph H c').Adj y b →
        w ≠ r → H.degree w = 2 →
        (crossingGraph H c').Adj a w → (crossingGraph H c').Adj b w →
        k12IsolationNumber H ≤ k - 1)
    (hmin : ∀ c' : V → Bool, IsMaxCut H c' → ¬ hasEndport H c' → 2 ≤ middleCount H c')
    (hex : ∃ c : V → Bool, IsMaxCut H c ∧ ¬ hasEndport H c ∧ middleCount H c = 2) :
    k12IsolationNumber H ≤ k - 1 := by
  by_contra hnotiso
  obtain ⟨c₀, hmax₀, _, hmu2₀⟩ := hex
  have hnoend_all : ∀ c' : V → Bool, ¬ hasEndport H c' :=
    no_endport_of_two_middles htf hdeg hports_card hports hnoleaf hmax₀ (by omega)
  have hmin_all : ∀ c' : V → Bool, IsMaxCut H c' → 2 ≤ middleCount H c' :=
    fun c' hmax' => hmin c' hmax' (hnoend_all c')
  -- Choose a preferred-orientation 2-middle cut: prefer `Cond2` whenever available, else `Cond1`.
  obtain ⟨c, hmax, hmu2, m₀, m₁, t, hne01, ht2, ht0, ht1, hspare, hcol0, hori1, hpref⟩ :
      ∃ (c : V → Bool), IsMaxCut H c ∧ middleCount H c = 2 ∧
        ∃ (m₀ m₁ : MiddleData H c) (t : V),
          m₀.r ≠ m₁.r ∧ H.degree t = 2 ∧ t ≠ m₀.r ∧ t ≠ m₁.r ∧ ¬ hasMiddleAt H c t ∧
          c m₀.r = c t ∧
          (c m₁.r = c t ∨ (c m₁.r ≠ c t ∧ HasAnchor H c m₁ t)) ∧
          (c m₁.r = c t → ∀ c' : V → Bool, IsMaxCut H c' → middleCount H c' = 2 → ¬ Cond2 H c') := by
    by_cases h2 : ∃ c' : V → Bool, IsMaxCut H c' ∧ middleCount H c' = 2 ∧ Cond2 H c'
    · obtain ⟨c', hmax', hmu2', m₀, m₁, t, hne, ht2, ht0, ht1, hsp, hc0, hc1, hanc⟩ := h2
      exact ⟨c', hmax', hmu2', m₀, m₁, t, hne, ht2, ht0, ht1, hsp, hc0, Or.inr ⟨hc1, hanc⟩,
        fun heq => (hc1 heq).elim⟩
    · push Not at h2
      obtain ⟨c', hmax', hmu2', h12⟩ :=
        exists_preferred_orientation htf hdeg hports_card hports hnoleaf hAntipodal
          hmin_all hnotiso hmax₀ hmu2₀
      rcases h12 with ⟨m₀, m₁, t, hne, ht2, ht0, ht1, hsp, hc0, hc1⟩ | hcond2
      · exact ⟨c', hmax', hmu2', m₀, m₁, t, hne, ht2, ht0, ht1, hsp, hc0, Or.inl hc1,
          fun _ => h2⟩
      · exact (h2 c' hmax' hmu2' hcond2).elim
  obtain ⟨ms, hms0, hms1⟩ :
      ∃ ms : Fin 2 → MiddleData H c, ms 0 = m₀ ∧ ms 1 = m₁ :=
    ⟨![m₀, m₁], rfl, rfl⟩
  have hms_r_ne : ∀ i j : Fin 2, i ≠ j → (ms i).r ≠ (ms j).r := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [hms0, hms1, hne01, hne01.symm] at hij ⊢
  have hdisj : ∀ i j : Fin 2, i ≠ j → Disjoint (ms i).block (ms j).block := fun i j hij =>
    MiddleData.block_disjoint_of_not_iso htf hdeg hports hnoleaf hAntipodal hmax hnotiso
      (ms i) (ms j) (hms_r_ne i j hij)
  have hnoN : ∀ i j : Fin 2, i ≠ j →
      crossEdges (noncrossingGraph H c) (ms i).block (ms j).block = 0 := by
    intro i j hij
    have hti : t ≠ (ms i).r := by fin_cases i <;> simp [hms0, hms1, ht0, ht1]
    have htj : t ≠ (ms j).r := by fin_cases j <;> simp [hms0, hms1, ht0, ht1]
    exact no_inter_arm_mating_of_mu2 htf hdeg hports_card hports hnoleaf hAntipodal
      hmin_all hnotiso hmax (ms i) (ms j) (hms_r_ne i j hij) ht2 hti htj hspare
  have ht_nb : ∀ i : Fin 2, t ∉ (ms i).block := by
    intro i hmem
    have hti : t ≠ (ms i).r := by fin_cases i <;> simp [hms0, hms1, ht0, ht1]
    simp only [MiddleData.block, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h | h
    · have := (ms i).hx3; rw [h] at ht2; omega
    · exact hti h
    · have := (ms i).hy3; rw [h] at ht2; omega
    · have := (ms i).haH; rw [h] at ht2; omega
    · have := (ms i).hbH; rw [h] at ht2; omega
  have hori_all : ∀ i : Fin 2, c (ms i).r = c t ∨ HasAnchor H c (ms i) t := by
    intro i
    fin_cases i
    · left; change c (ms 0).r = c t; rw [hms0]; exact hcol0
    · change c (ms 1).r = c t ∨ HasAnchor H c (ms 1) t; rw [hms1]
      rcases hori1 with h | ⟨_, hanc⟩
      · exact Or.inl h
      · exact Or.inr hanc
  -- Every port outside `mqDel ms` is `t`.
  have hport_eq_t : ∀ u : MQVert ms, H.degree u.1 = 2 → u.1 = t := by
    intro u hu2
    by_contra hut
    have hu_ne0 : u.1 ≠ m₀.r := fun h =>
      u.2 (Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ 0, by simp [hms0, h]⟩)
    have hu_ne1 : u.1 ≠ m₁.r := fun h =>
      u.2 (Finset.mem_biUnion.mpr ⟨1, Finset.mem_univ 1, by simp [hms1, h]⟩)
    have hsub : ({m₀.r, m₁.r, t, u.1} : Finset V) ⊆
        Finset.univ.filter (fun v : V => H.degree v = 2) := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
      rcases hv with rfl | rfl | rfl | rfl
      · exact m₀.hr2
      · exact m₁.hr2
      · exact ht2
      · exact hu2
    have hcard4 : ({m₀.r, m₁.r, t, u.1} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [Ne.symm hut]
      · simp [ht1.symm, hu_ne1.symm]
      · simp [hne01, ht0.symm, hu_ne0.symm]
    have hle := Finset.card_le_card hsub
    omega
  -- `4 * k - 1 ≥ 11`, so `k ≥ 3`.
  have hk3 : 3 ≤ k := by
    have hd01 : Disjoint (ms 0).block (ms 1).block := hdisj 0 1 (by decide)
    have hdt : t ∉ (ms 0).block ∪ (ms 1).block := by simp [ht_nb 0, ht_nb 1]
    have hcard11 : (insert t ((ms 0).block ∪ (ms 1).block)).card = 11 := by
      rw [Finset.card_insert_of_notMem hdt, Finset.card_union_of_disjoint hd01,
        (ms 0).block_card, (ms 1).block_card]
    have hle : (insert t ((ms 0).block ∪ (ms 1).block)).card ≤ Fintype.card V := by
      rw [← Finset.card_univ]; exact Finset.card_le_card (Finset.subset_univ _)
    omega
  have hcommon : ∀ i : Fin 2, ∀ v : V, v ∉ (ms i).block →
      (crossingGraph H c).Adj (ms i).a v → (crossingGraph H c).Adj (ms i).b v →
      (crossingGraph H c).degree v = 3 ∧ H.degree v = 3 ∧ (noncrossingGraph H c).degree v = 0 :=
    fun i _ hv hau hbu =>
      MiddleData.common_neighbor_high htf hdeg hnoleaf hAntipodal hmax hnotiso (ms i) hv hau hbu
  -- Build the 2-block simultaneous quotient `multiQuotGraph ms`.
  have hJconn : (multiQuotGraph ms).Connected :=
    multiQuotGraph_connected ((maxCut_connected_iff hmax).mp hconn) ms hdisj
  have hJcard : Fintype.card (MQVert ms) + 8 = Fintype.card V := multiQuotGraph_card ms hdisj
  -- Both merged vertices `q_0, q_1` have degree `≥ 3` in `multiQuotGraph ms`.
  have hq_ge3 : ∀ i : Fin 2, 3 ≤ (multiQuotGraph ms).degree (mqMerged ms hdisj i) := by
    intro i
    obtain ⟨hge2, htwins⟩ := mq_merged_degree_ge_three_or_twins htf hmax ms hdisj hnoN hcommon i
    by_contra hlt
    have hdeg2 : (multiQuotGraph ms).degree (mqMerged ms hdisj i) = 2 := by omega
    obtain ⟨u₁, u₂, hu12, hu1nb, hu2nb, ha1, hb1, ha2, hb2, hF1, hH1, hN1, hF2, hH2, hN2⟩ :=
      htwins hdeg2
    obtain ⟨hmax', _, hnot_ri, hHa, hHb⟩ :=
      switch_block_twins_props htf hmax (ms i) hu12 (hu1nb i) (hu2nb i)
        ha1 hb1 ha2 hb2 hF1 hN1 hF2 hN2
    have hti : t ≠ (ms i).r := by fin_cases i <;> simp [hms0, hms1, ht0, ht1]
    rcases hori_all i with hcol | hanc
    · have hnot_t := switch_twins_keeps_spare_black htf hdeg hports hnoleaf hmax (ms i)
        hu12 (hu1nb i) (hu2nb i) ha1 hb1 ha2 hb2 hF1 hH1 hN1 hF2 hH2 hN2 ht2 hti hspare hcol
      have hle1 := middleCount_le_one_of_two_not_hasMiddleAt hports_card hti.symm
        (ms i).hr2 ht2 hnot_ri hnot_t
      have hge2' := hmin_all _ hmax'
      omega
    · rcases hanc with hat | hbt
      · have ht_in : t ∈ ({(ms i).x, u₁, u₂} : Finset V) :=
          hHa ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr hat.1
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht_in
        rcases ht_in with rfl | rfl | rfl
        · have := (ms i).hx3; omega
        · omega
        · omega
      · have ht_in : t ∈ ({(ms i).y, u₁, u₂} : Finset V) :=
          hHb ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr hbt.1
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht_in
        rcases ht_in with rfl | rfl | rfl
        · have := (ms i).hy3; omega
        · omega
        · omega
  have hJmin : ∀ u : MQVert ms, 2 ≤ (multiQuotGraph ms).degree u := by
    intro u
    by_cases hm : ∃ i : Fin 2, u.1 = (ms i).a
    · obtain ⟨i, hui⟩ := hm
      have heq : u = mqMerged ms hdisj i := Subtype.ext hui
      rw [heq]; have := hq_ge3 i; omega
    · push Not at hm
      exact (mq_nonmerged_degree_cases ms hdisj hcommon (hnoleaf c hmax) hm).1
  have hJmax : ∃ u : MQVert ms, 3 ≤ (multiQuotGraph ms).degree u := ⟨mqMerged ms hdisj 0, hq_ge3 0⟩
  -- Prove `multiQuotGraph ms` has no low triple.
  have hno_triple : ∀ w : MQVert ms, (multiQuotGraph ms).degree w = 2 →
      ∀ u T : MQVert ms, (multiQuotGraph ms).Adj w u → (multiQuotGraph ms).Adj w T →
      (multiQuotGraph ms).degree u = 2 → (multiQuotGraph ms).degree T = 2 → u = T := by
    intro w hdw u T hwu hwT hdu hdT
    by_contra huT
    have hnm_of_deg2 : ∀ v : MQVert ms, (multiQuotGraph ms).degree v = 2 →
        ∀ i : Fin 2, v.1 ≠ (ms i).a := by
      intro v hdv i heq
      have h3 := hq_ge3 i
      have hvq : v = mqMerged ms hdisj i := Subtype.ext heq
      rw [hvq] at hdv; omega
    have hw_nm := hnm_of_deg2 w hdw
    have hu_nm := hnm_of_deg2 u hdu
    have hT_nm := hnm_of_deg2 T hdT
    have hF_of_nm : ∀ a b : MQVert ms, (∀ i, a.1 ≠ (ms i).a) → (∀ i, b.1 ≠ (ms i).a) →
        (multiQuotGraph ms).Adj a b → (crossingGraph H c).Adj a.1 b.1 := by
      intro a b ha hb ⟨_, x, hx, y, hy, hF⟩
      rw [mqRep_nonmerged ms ha, Finset.mem_singleton] at hx; subst hx
      rw [mqRep_nonmerged ms hb, Finset.mem_singleton] at hy; subst hy
      exact hF
    have hFwu : (crossingGraph H c).Adj w.1 u.1 := hF_of_nm w u hw_nm hu_nm hwu
    have hFwT : (crossingGraph H c).Adj w.1 T.1 := hF_of_nm w T hw_nm hT_nm hwT
    -- `w` must be originally low (`F.degree w.1 = 2`).
    have hwF2 : (crossingGraph H c).degree w.1 = 2 := by
      rcases (mq_nonmerged_degree_cases ms hdisj hcommon (hnoleaf c hmax) hw_nm).2 hdw with h2 | hnew
      · exact h2
      · obtain ⟨_, _, _, i, _, _, huniq⟩ := hnew
        have hu_neq : u ≠ mqMerged ms hdisj i := fun h => hu_nm i (congrArg Subtype.val h)
        have hT_neq : T ≠ mqMerged ms hdisj i := fun h => hT_nm i (congrArg Subtype.val h)
        exact (huT (huniq u hwu hu_neq T hwT hT_neq).symm).elim
    -- Helper: handle the case where `u₀` is newly low from `ms i`, adjacent to `w`, and `T₀` is the
    -- other neighbor of `w`.
    have hcase : ∀ (u₀ T₀ : MQVert ms), u₀ ≠ T₀ →
        (∀ j, u₀.1 ≠ (ms j).a) → (∀ j, T₀.1 ≠ (ms j).a) →
        (multiQuotGraph ms).degree T₀ = 2 →
        (crossingGraph H c).Adj u₀.1 w.1 → (crossingGraph H c).Adj w.1 T₀.1 →
        (∃ i : Fin 2, (crossingGraph H c).Adj (ms i).a u₀.1 ∧
          (crossingGraph H c).Adj (ms i).b u₀.1 ∧
          (crossingGraph H c).degree u₀.1 = 3 ∧ H.degree u₀.1 = 3 ∧
          (noncrossingGraph H c).degree u₀.1 = 0) →
        False := by
      intro u₀ T₀ hne0 hu0_nm hT0_nm hdT0 hu0w hwT0 ⟨i, hai, hbi, hu0F3, hu0H3, hu0N0⟩
      have hu0_nb := (mq_nonmerged_iff_not_mem_block ms u₀).mp hu0_nm
      have hw_nb := (mq_nonmerged_iff_not_mem_block ms w).mp hw_nm
      have hT0_nb := (mq_nonmerged_iff_not_mem_block ms T₀).mp hT0_nm
      have hti : t ≠ (ms i).r := by fin_cases i <;> simp [hms0, hms1, ht0, ht1]
      by_cases hwt_eq : w.1 = t
      · -- Case B: `w.1 = t`.
        have htN0 : (noncrossingGraph H c).degree t = 0 := by
          have := degree_crossing_add_noncrossing H c t; rw [hwt_eq] at hwF2; omega
        have htF2 : (crossingGraph H c).degree t = 2 := hwt_eq ▸ hwF2
        have hT0_ne_t : T₀.1 ≠ t := fun h => (crossingGraph H c).ne_of_adj hwT0 (hwt_eq.trans h.symm)
        have hT0_H3 : H.degree T₀.1 = 3 := by
          rcases hdeg T₀.1 with h2 | h3
          · exact (hT0_ne_t (hport_eq_t T₀ h2)).elim
          · exact h3
        rcases (mq_nonmerged_degree_cases ms hdisj hcommon (hnoleaf c hmax) hT0_nm).2 hdT0 with hT0F2 | hT0_new
        · -- Subcases B2 & B3: `T₀` is originally ordinary low (`H.deg = 3, F.deg = 2, N.deg = 1`).
          have hT0N1 : (noncrossingGraph H c).degree T₀.1 = 1 := by
            have := degree_crossing_add_noncrossing H c T₀.1; omega
          by_cases hmx : (noncrossingGraph H c).Adj (ms i).x T₀.1
          · -- Subcase B3 (mated to `(ms i).x`): rule out `Cond2` and flip `(ms i).triple` → `Cond2`!
            have hFt : (crossingGraph H c).neighborFinset t = {u₀.1, T₀.1} := by
              symm
              apply Finset.eq_of_subset_of_card_le
              · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rw [SimpleGraph.mem_neighborFinset]
                rcases hv with rfl | rfl
                · exact (crossingGraph H c).symm.symm _ _ (hwt_eq ▸ hu0w)
                · exact hwt_eq ▸ hwT0
              · rw [Finset.card_pair (fun h => hne0 (Subtype.ext h)),
                  SimpleGraph.card_neighborFinset_eq_degree, htF2]
            -- Neither `m₀` nor `m₁` can have an anchor on `t` (since `u₀.1, T₀.1 ∉ block`).
            have hno_anc_1 : ¬ HasAnchor H c m₁ t := by
              rintro (ha | hb)
              · have hm : m₁.a ∈ ({u₀.1, T₀.1} : Finset V) :=
                  hFt ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr ((crossingGraph H c).symm.symm _ _ ha)
                simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                rcases hm with h | h
                · exact hu0_nb 1 (by rw [hms1, ← h]; simp [MiddleData.block])
                · exact hT0_nb 1 (by rw [hms1, ← h]; simp [MiddleData.block])
              · have hm : m₁.b ∈ ({u₀.1, T₀.1} : Finset V) :=
                  hFt ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr ((crossingGraph H c).symm.symm _ _ hb)
                simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                rcases hm with h | h
                · exact hu0_nb 1 (by rw [hms1, ← h]; simp [MiddleData.block])
                · exact hT0_nb 1 (by rw [hms1, ← h]; simp [MiddleData.block])
            have hcol1 : c m₁.r = c t := by
              rcases hori1 with h | ⟨_, hanc⟩
              · exact h
              · exact (hno_anc_1 hanc).elim
            let j : Fin 2 := if i = 0 then 1 else 0
            have hij : i ≠ j := by fin_cases i <;> decide
            have hcoli : c (ms i).r = c t := by fin_cases i <;> simp [hms0, hms1, hcol0, hcol1]
            have hcolj : c (ms j).r = c t := by
              fin_cases i
              · change c (ms 1).r = c t; rw [hms1]; exact hcol1
              · change c (ms 0).r = c t; rw [hms0]; exact hcol0
            have htj : t ≠ (ms j).r := by
              fin_cases i
              · change t ≠ (ms 1).r; rw [hms1]; exact ht1
              · change t ≠ (ms 0).r; rw [hms0]; exact ht0
            obtain ⟨c', hmax', hmu2', hcond2'⟩ :=
              switch_B3_produces_cond2 htf hdeg hports_card hports hnoleaf hmin_all hmax
                (ms i) (ms j) (hms_r_ne i j hij) (hdisj i j hij) (hnoN i j hij)
                ht2 hti htj hcoli hcolj (hwt_eq ▸ hwT0) hmx
            exact hpref hcol1 c' hmax' hmu2' hcond2'
          · by_cases hmy : (noncrossingGraph H c).Adj (ms i).y T₀.1
            · -- Subcase B3 (mated to `(ms i).y`): symmetric via `(ms i).swap`.
              have hFt : (crossingGraph H c).neighborFinset t = {u₀.1, T₀.1} := by
                symm
                apply Finset.eq_of_subset_of_card_le
                · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                  rw [SimpleGraph.mem_neighborFinset]
                  rcases hv with rfl | rfl
                  · exact (crossingGraph H c).symm.symm _ _ (hwt_eq ▸ hu0w)
                  · exact hwt_eq ▸ hwT0
                · rw [Finset.card_pair (fun h => hne0 (Subtype.ext h)),
                    SimpleGraph.card_neighborFinset_eq_degree, htF2]
              have hno_anc_1 : ¬ HasAnchor H c m₁ t := by
                rintro (ha | hb)
                · have hm : m₁.a ∈ ({u₀.1, T₀.1} : Finset V) :=
                    hFt ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr ((crossingGraph H c).symm.symm _ _ ha)
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                  rcases hm with h | h
                  · exact hu0_nb 1 (by rw [hms1, ← h]; simp [MiddleData.block])
                  · exact hT0_nb 1 (by rw [hms1, ← h]; simp [MiddleData.block])
                · have hm : m₁.b ∈ ({u₀.1, T₀.1} : Finset V) :=
                    hFt ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr ((crossingGraph H c).symm.symm _ _ hb)
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                  rcases hm with h | h
                  · exact hu0_nb 1 (by rw [hms1, ← h]; simp [MiddleData.block])
                  · exact hT0_nb 1 (by rw [hms1, ← h]; simp [MiddleData.block])
              have hcol1 : c m₁.r = c t := by
                rcases hori1 with h | ⟨_, hanc⟩
                · exact h
                · exact (hno_anc_1 hanc).elim
              let j : Fin 2 := if i = 0 then 1 else 0
              have hij : i ≠ j := by fin_cases i <;> decide
              have hcoli : c (ms i).r = c t := by fin_cases i <;> simp [hms0, hms1, hcol0, hcol1]
              have hcolj : c (ms j).r = c t := by
                fin_cases i
                · change c (ms 1).r = c t; rw [hms1]; exact hcol1
                · change c (ms 0).r = c t; rw [hms0]; exact hcol0
              have htj : t ≠ (ms j).r := by
                fin_cases i
                · change t ≠ (ms 1).r; rw [hms1]; exact ht1
                · change t ≠ (ms 0).r; rw [hms0]; exact ht0
              have hd_sw : Disjoint (ms i).swap.block (ms j).block := by
                rw [(ms i).swap_block]; exact hdisj i j hij
              have hnoN_sw : crossEdges (noncrossingGraph H c) (ms i).swap.block (ms j).block = 0 := by
                rw [(ms i).swap_block]; exact hnoN i j hij
              obtain ⟨c', hmax', hmu2', hcond2'⟩ :=
                switch_B3_produces_cond2 htf hdeg hports_card hports hnoleaf hmin_all hmax
                  (ms i).swap (ms j) (hms_r_ne i j hij) hd_sw hnoN_sw
                  ht2 hti htj hcoli hcolj (hwt_eq ▸ hwT0) hmy
              exact hpref hcol1 c' hmax' hmu2' hcond2'
            · -- Subcase B2: `T₀` is ordinary small and unmated to `(ms i).x, (ms i).y`.
              exact switch_B2_contra htf hports_card hmin_all hmax (ms i)
                (fun h => hne0 (Subtype.ext h)) (hu0_nb i) (ht_nb i) (hT0_nb i) ht2 hti
                hai hbi hu0F3 hu0H3 hu0N0 (hwt_eq ▸ hu0w) (hwt_eq ▸ hwT0)
                htF2 htN0 hT0F2 hT0N1 hmx hmy
        · -- Subcase B1: `T₀` is newly low from `ms j`.
          obtain ⟨hT0F3, _, hT0N0, j, haj, hbj, _⟩ := hT0_new
          have hij : i ≠ j := by
            rintro rfl
            have hdeg2 := mq_merged_deg_eq_two_of_two_common ms hdisj i hne0 hu0_nm hT0_nm hai hbi haj hbj
            have h3 := hq_ge3 i; omega
          exact switch_B1_contra htf hports_card hmin_all hmax (ms i) (ms j)
            (hms_r_ne i j hij) (hdisj i j hij) (hnoN i j hij)
            (fun h => hne0 (Subtype.ext h))
            (hu0_nb i) (hu0_nb j) (ht_nb i) (ht_nb j) (hT0_nb i) (hT0_nb j)
            hai hbi hu0F3 hu0N0 haj hbj hT0F3 hT0N0
            (hwt_eq ▸ hu0w) (hwt_eq ▸ hwT0) htF2 htN0
      · -- Case A: `w.1 ≠ t`, so `w` is ordinary small (`H.degree w.1 = 3, N.degree w.1 = 1`).
        have hwH3 : H.degree w.1 = 3 := by
          rcases hdeg w.1 with h2 | h3
          · exact (hwt_eq (hport_eq_t w h2)).elim
          · exact h3
        have hwN1 : (noncrossingGraph H c).degree w.1 = 1 := by
          have := degree_crossing_add_noncrossing H c w.1; omega
        by_cases hT0_eq_t : T₀.1 = t
        · -- Subcase A1: `T₀.1 = t`.
          have htu0 : t ≠ u₀.1 := fun h => hne0 (Subtype.ext (h.symm.trans hT0_eq_t.symm))
          exact switch_A1_contra htf hnoleaf hmax (ms i) (hu0_nb i) (hw_nb i) (ht_nb i)
            htu0 (Ne.symm hwt_eq) ht2 hai hbi hu0F3 hu0N0 hu0w hwF2 hwN1 (hT0_eq_t ▸ hwT0)
        · -- `T₀.1 ≠ t`.
          rcases (mq_nonmerged_degree_cases ms hdisj hcommon (hnoleaf c hmax) hT0_nm).2 hdT0 with hT0F2 | hT0_new
          · -- Subcase A3: `T₀` is originally ordinary low.
            have hT0H3 : H.degree T₀.1 = 3 := by
              rcases hdeg T₀.1 with h2 | h3
              · exact (hT0_eq_t (hport_eq_t T₀ h2)).elim
              · exact h3
            have hT0N1 : (noncrossingGraph H c).degree T₀.1 = 1 := by
              have := degree_crossing_add_noncrossing H c T₀.1; omega
            by_cases hmx : (noncrossingGraph H c).Adj (ms i).x T₀.1
            · obtain ⟨hmax', _, hnot_ri⟩ :=
                switch_mated_pair_destroys_middle hmax (ms i) (hw_nb i) (hT0_nb i)
                  hwT0 hwF2 hwN1 hT0F2 hT0N1 hmx hdeg
              have hnot_t := switch_A3b_keeps_spare hdeg hports hnoleaf hmax (ms i)
                (hu0_nb i) (hw_nb i) (hT0_nb i) ht2 (Ne.symm hwt_eq) (Ne.symm hT0_eq_t)
                hspare hai hbi hu0F3 hu0H3 hu0w hwT0 hwF2 hT0F2 (hori_all i)
              have hle1 := middleCount_le_one_of_two_not_hasMiddleAt hports_card hti.symm
                (ms i).hr2 ht2 hnot_ri hnot_t
              have hge2 := hmin_all _ hmax'
              omega
            · by_cases hmy : (noncrossingGraph H c).Adj (ms i).y T₀.1
              · have hwb_sw : w.1 ∉ (ms i).swap.block := by rw [(ms i).swap_block]; exact hw_nb i
                have hTb_sw : T₀.1 ∉ (ms i).swap.block := by rw [(ms i).swap_block]; exact hT0_nb i
                have hub_sw : u₀.1 ∉ (ms i).swap.block := by rw [(ms i).swap_block]; exact hu0_nb i
                obtain ⟨hmax', _, hnot_ri⟩ :=
                  switch_mated_pair_destroys_middle hmax (ms i).swap hwb_sw hTb_sw
                    hwT0 hwF2 hwN1 hT0F2 hT0N1 hmy hdeg
                have hori_sw : c (ms i).swap.r = c t ∨ HasAnchor H c (ms i).swap t := by
                  rcases hori_all i with hc | hanc
                  · exact Or.inl hc
                  · exact Or.inr hanc.symm
                have hnot_t := switch_A3b_keeps_spare hdeg hports hnoleaf hmax (ms i).swap
                  hub_sw hwb_sw hTb_sw ht2 (Ne.symm hwt_eq) (Ne.symm hT0_eq_t)
                  hspare hbi hai hu0F3 hu0H3 hu0w hwT0 hwF2 hT0F2 hori_sw
                have hle1 := middleCount_le_one_of_two_not_hasMiddleAt hports_card hti.symm
                  (ms i).hr2 ht2 hnot_ri hnot_t
                have hge2 := hmin_all _ hmax'
                omega
              · exact switch_unmated_low_contra htf hmax (ms i) (fun h => hne0 (Subtype.ext h))
                  (hu0_nb i) (hw_nb i) (hT0_nb i) hai hbi hu0F3 hu0N0 hu0w hwT0
                  hwF2 hwN1 hT0F2 hT0N1 hmx hmy
          · -- Subcase A2: `T₀` is newly low from `ms j`.
            obtain ⟨hT0F3, _, hT0N0, j, haj, hbj, _⟩ := hT0_new
            have hij : i ≠ j := by
              rintro rfl
              have hdeg2 := mq_merged_deg_eq_two_of_two_common ms hdisj i hne0 hu0_nm hT0_nm hai hbi haj hbj
              have h3 := hq_ge3 i; omega
            exact switch_double_newly_low_contra htf hmax (ms i) (ms j) (hdisj i j hij) (hnoN i j hij)
              (fun h => hne0 (Subtype.ext h))
              (hu0_nb i) (hu0_nb j) (hw_nb i) (hw_nb j) (hT0_nb i) (hT0_nb j)
              hai hbi hu0F3 hu0N0 haj hbj hT0F3 hT0N0 hu0w hwT0 hwF2 hwN1
    -- At least one of `u, T` must be newly low (else `u.1 - w.1 - T.1` is a low triple in `F`,
    -- impossible since `¬ hasEndport H c` and `t` is spare).
    rcases (mq_nonmerged_degree_cases ms hdisj hcommon (hnoleaf c hmax) hu_nm).2 hdu with huF2 | hu_new
    · rcases (mq_nonmerged_degree_cases ms hdisj hcommon (hnoleaf c hmax) hT_nm).2 hdT with hTF2 | hT_new
      · rcases maxCut_noleaf_triple_type htf hdeg hports hnoleaf hmax
          (fun h => huT (Subtype.ext h))
          ((crossingGraph H c).symm.symm _ _ hFwu) hFwT huF2 hwF2 hTF2 with
            ⟨huH3, hwH2, hTH3⟩ | ⟨huH2, hwH3, hTH2⟩
        · have hwt : w.1 = t := hport_eq_t w hwH2
          exact hspare ⟨u.1, T.1, fun h => huT (Subtype.ext h), hwt ▸ hwH2, huH3, hTH3,
            huF2, hwt ▸ hwF2, hTF2, hwt ▸ (crossingGraph H c).symm.symm _ _ hFwu, hwt ▸ hFwT⟩
        · exact hnoend_all c ⟨u.1, w.1, T.1, fun h => huT (Subtype.ext h), huH2, hwH3, hTH2,
            huF2, hwF2, hTF2, (crossingGraph H c).symm.symm _ _ hFwu, hFwT⟩
      · obtain ⟨hTF3, hTH3, hTN0, j, haj, hbj, _⟩ := hT_new
        exact hcase T u (Ne.symm huT) hT_nm hu_nm hdu
          ((crossingGraph H c).symm.symm _ _ hFwT) hFwu ⟨j, haj, hbj, hTF3, hTH3, hTN0⟩
    · obtain ⟨huF3, huH3, huN0, i, hai, hbi, _⟩ := hu_new
      exact hcase u T huT hu_nm hT_nm hdT
        ((crossingGraph H c).symm.symm _ _ hFwu) hFwT ⟨i, hai, hbi, huF3, huH3, huN0⟩
  -- Apply Henning–Yeo to `multiQuotGraph ms`, lift `+4` to `F`, and conclude `ι₁(H) ≤ k - 1`.
  have hbound := hy_bound_any hHY hJconn hJmin hJmax hno_triple
  obtain ⟨D_J, hDJcard, hDJ⟩ := exists_totalDominationNumber_card_eq (hasNoIsolated_of_two_le_degree hJmin)
  obtain ⟨D_F, hDF, hDFcard⟩ := multiQuotGraph_lift ms hdisj hDJ
  have hiso := two_mul_k12IsolationNumber_le_of_tds (subcubic_of_deg23 hdeg) hmax hDF
  omega
