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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Sym.Sym2
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic

set_option autoImplicit false

open SimpleGraph

/-!
# Section 6 (`prop:pendant`): Coincident Exterior Neighbors (Pendant Crossing Square)

Formalization of Proposition `prop:pendant` (`paper.tex`, lines 311–329):
Under the standing leaf-free and universal endport assumptions, if some maximum cut of `H`
has an endport triple `P - u - Q` whose ports `P, Q` share a common exterior crossing neighbor `a`,
then `ι₁(H) ≤ k - 1`.

Parameterized by:
- Henning–Yeo Theorem 2 (`hHY`), and
- the One-Pole Bound (`hOnePole`).
-/

/-! ## 1. Transport Lemmas and Reusable Combinatorial Helpers -/

section Helpers

private lemma bool_eq_of_ne_ne {a b c : Bool} (h1 : a ≠ b) (h2 : b ≠ c) : a = c := by
  cases a <;> cases b <;> cases c <;> simp_all

private lemma bool_false_of_ne_ne_ne {a b c : Bool} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) :
    False := by
  cases a <;> cases b <;> cases c <;> simp_all

private lemma bool_not_eq_of_ne {a b : Bool} (h : a ≠ b) : (!a) = b := by
  cases a <;> cases b <;> simp_all

private lemma bool_eq_of_not_ne {a b : Bool} (h : (!a) ≠ b) : a = b := by
  cases a <;> cases b <;> simp_all

private lemma bool_ne_of_not_eq {a b : Bool} (h : (!a) = b) : a ≠ b := by
  cases a <;> cases b <;> simp_all

/-- Transport a graph `G` along an equivalence `e : W ≃ Fin n`. -/
private def transportGraph {W : Type*} {n : ℕ} (G : SimpleGraph W) (e : W ≃ Fin n) :
    SimpleGraph (Fin n) where
  Adj i j := G.Adj (e.symm i) (e.symm j)
  symm := ⟨fun _ _ h => G.symm.symm _ _ h⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h⟩

private instance instDecidableRelTransportGraph {W : Type*} {n : ℕ}
    (G : SimpleGraph W) [DecidableRel G.Adj] (e : W ≃ Fin n) :
    DecidableRel (transportGraph G e).Adj := fun i j => by
  dsimp [transportGraph]
  infer_instance

private def transportGraphIso {W : Type*} {n : ℕ} (G : SimpleGraph W) (e : W ≃ Fin n) :
    G ≃g transportGraph G e where
  toEquiv := e
  map_rel_iff' := by
    intro a b
    dsimp [transportGraph]
    simp

private lemma transportGraph_degree {W : Type*} [Fintype W] [DecidableEq W] {n : ℕ}
    (G : SimpleGraph W) [DecidableRel G.Adj] (e : W ≃ Fin n) (i : Fin n) :
    (transportGraph G e).degree i = G.degree (e.symm i) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun j _ => e.symm j) ?_ ?_ ?_
  · intro j hj
    rw [SimpleGraph.mem_neighborFinset] at hj ⊢
    exact hj
  · intro j₁ _ j₂ _ heq
    exact e.symm.injective heq
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    refine ⟨e w, ?_, e.symm_apply_apply w⟩
    rw [SimpleGraph.mem_neighborFinset]
    change G.Adj (e.symm i) (e.symm (e w))
    rwa [e.symm_apply_apply]

/-- Lift Henning–Yeo Theorem 2 from `Fin n` to arbitrary finite types `W`. -/
private lemma hy_of_fin
    (hHY : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      H.Connected → (∀ v : Fin n, 2 ≤ H.degree v) → (∃ v : Fin n, 3 ≤ H.degree v) →
      (∀ C₁ C₂ : (lowSubgraph H).ConnectedComponent,
        4 ≤ (lowCompVerts H C₁).card → 4 ≤ (lowCompVerts H C₂).card → C₁ = C₂) →
      2 * totalDominationNumber H ≤ n + hyChargedCount H)
    {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj]
    (hconn : G.Connected) (hmin : ∀ v : W, 2 ≤ G.degree v) (hhigh : ∃ v : W, 3 ≤ G.degree v)
    (hatMostOne : ∀ C₁ C₂ : (lowSubgraph G).ConnectedComponent,
      4 ≤ (lowCompVerts G C₁).card → 4 ≤ (lowCompVerts G C₂).card → C₁ = C₂) :
    2 * totalDominationNumber G ≤ Fintype.card W + hyChargedCount G := by
  let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let G' := transportGraph G e
  let iso : G ≃g G' := transportGraphIso G e
  have hconn' : G'.Connected := by
    have : Nonempty (Fin (Fintype.card W)) := ⟨e hconn.nonempty.some⟩
    refine ⟨fun i j => ?_⟩
    obtain ⟨p⟩ := hconn.preconnected (e.symm i) (e.symm j)
    have hmap := p.map iso.toHom
    simpa [iso, transportGraphIso] using hmap.reachable
  have hmin' : ∀ i : Fin (Fintype.card W), 2 ≤ G'.degree i := by
    intro i
    rw [transportGraph_degree G e i]
    exact hmin (e.symm i)
  have hhigh' : ∃ i : Fin (Fintype.card W), 3 ≤ G'.degree i := by
    obtain ⟨v, hv⟩ := hhigh
    refine ⟨e v, ?_⟩
    rw [transportGraph_degree G e (e v), e.symm_apply_apply]
    exact hv
  have hatMostOne' : ∀ C₁ C₂ : (lowSubgraph G').ConnectedComponent,
      4 ≤ (lowCompVerts G' C₁).card → 4 ≤ (lowCompVerts G' C₂).card → C₁ = C₂ := by
    let eqv := connectedComponentEquivOfIso (lowSubgraphIso iso)
    intro C₁ C₂ h1 h2
    have h1' : 4 ≤ (lowCompVerts G (eqv.symm C₁)).card := by
      have hmap := lowCompVerts_iso iso (eqv.symm C₁)
      have happ : connectedComponentEquivOfIso (lowSubgraphIso iso) (eqv.symm C₁) = C₁ :=
        eqv.apply_symm_apply C₁
      rw [happ] at hmap
      rw [hmap, Finset.card_map] at h1
      exact h1
    have h2' : 4 ≤ (lowCompVerts G (eqv.symm C₂)).card := by
      have hmap := lowCompVerts_iso iso (eqv.symm C₂)
      have happ : connectedComponentEquivOfIso (lowSubgraphIso iso) (eqv.symm C₂) = C₂ :=
        eqv.apply_symm_apply C₂
      rw [happ] at hmap
      rw [hmap, Finset.card_map] at h2
      exact h2
    exact eqv.symm.injective (hatMostOne (eqv.symm C₁) (eqv.symm C₂) h1' h2')
  have h := hHY (Fintype.card W) G' hconn' hmin' hhigh' hatMostOne'
  rw [totalDominationNumber_iso iso, hyChargedCount_iso iso]
  exact h

/-- Lift the One-Pole Bound from `Fin n` to arbitrary finite types `W`. -/
private lemma onePole_of_fin
    (hOnePole : ∀ (n : ℕ) (A : SimpleGraph (Fin n)) [DecidableRel A.Adj],
      A.Connected → A.CliqueFree 3 → ∀ r : Fin n, A.degree r = 2 →
      (∀ x : Fin n, x ≠ r → A.degree x = 3) → k12IsolationNumber A ≤ n / 4)
    {W : Type*} [Fintype W] [DecidableEq W]
    (A : SimpleGraph W) [DecidableRel A.Adj]
    (hconn : A.Connected) (htf : A.CliqueFree 3)
    (r : W) (hr : A.degree r = 2) (hcubic : ∀ x : W, x ≠ r → A.degree x = 3) :
    k12IsolationNumber A ≤ Fintype.card W / 4 := by
  let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let A' := transportGraph A e
  let iso : A ≃g A' := transportGraphIso A e
  have hconn' : A'.Connected := by
    have : Nonempty (Fin (Fintype.card W)) := ⟨e r⟩
    refine ⟨fun i j => ?_⟩
    obtain ⟨p⟩ := hconn.preconnected (e.symm i) (e.symm j)
    have hmap := p.map iso.toHom
    simpa [iso, transportGraphIso] using hmap.reachable
  have htf' : A'.CliqueFree 3 := by
    intro s ⟨hscl, hscard⟩
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hscard
    have h1 : A'.Adj a b := hscl (by simp) (by simp) hab
    have h2 : A'.Adj a c := hscl (by simp) (by simp) hac
    have h3 : A'.Adj b c := hscl (by simp) (by simp) hbc
    exact not_adj_of_cliqueFree_three htf h1 h3 h2
  have hr' : A'.degree (e r) = 2 := by
    rw [transportGraph_degree A e (e r), e.symm_apply_apply]
    exact hr
  have hcubic' : ∀ i : Fin (Fintype.card W), i ≠ e r → A'.degree i = 3 := by
    intro i hi
    have hne : e.symm i ≠ r := fun h => hi (by rw [← h, e.apply_symm_apply])
    rw [transportGraph_degree A e i]
    exact hcubic (e.symm i) hne
  have h := hOnePole (Fintype.card W) A' hconn' htf' (e r) hr' hcubic'
  rw [k12IsolationNumber_iso iso]
  exact h

/-- If a Finset `S` hits every 3-vertex low path of a connected graph `G` with `δ ≥ 2, Δ ≥ 3`,
then `hyChargedCount G ≤ S.card`. -/
private lemma hyChargedCount_le_card_hitting {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj]
    (hconn : G.Connected) (hmin : ∀ v : W, 2 ≤ G.degree v) (hhigh : ∃ v : W, 3 ≤ G.degree v)
    (S : Finset W)
    (hhit : ∀ x y z : W, x ≠ z → G.Adj x y → G.Adj y z →
      G.degree x = 2 → G.degree y = 2 → G.degree z = 2 →
      x ∈ S ∨ y ∈ S ∨ z ∈ S) :
    hyChargedCount G ≤ S.card := by
  classical
  rw [hyChargedCount_eq_card_filter]
  set Charged := (componentFinset (lowSubgraph G)).filter (IsChargedLowComp G)
  have hex : ∀ C ∈ Charged, ∃ s ∈ S, s ∈ lowCompVerts G C := by
    intro C hC
    have hch : IsChargedLowComp G C := (Finset.mem_filter.mp hC).2
    have hge3 : 3 ≤ (lowCompVerts G C).card := by
      have hpos := lowCompVerts_card_pos G C
      unfold IsChargedLowComp at hch
      omega
    obtain ⟨_, p, _, _, hp_inj, hp_mem, hp_adj, _, _, _, _, _⟩ :=
      lowComp_is_path hconn hmin hhigh C
    let i0 : Fin (lowCompVerts G C).card := ⟨0, by omega⟩
    let i1 : Fin (lowCompVerts G C).card := ⟨1, by omega⟩
    let i2 : Fin (lowCompVerts G C).card := ⟨2, by omega⟩
    have h02 : p i0 ≠ p i2 := fun h => by
      have := congrArg Fin.val (hp_inj h)
      simp [i0, i2] at this
    have h01 : G.Adj (p i0) (p i1) := (hp_adj i0 i1).mpr (Or.inl rfl)
    have h12 : G.Adj (p i1) (p i2) := (hp_adj i1 i2).mpr (Or.inl rfl)
    have hm0 : p i0 ∈ lowCompVerts G C := (hp_mem _).mpr ⟨i0, rfl⟩
    have hm1 : p i1 ∈ lowCompVerts G C := (hp_mem _).mpr ⟨i1, rfl⟩
    have hm2 : p i2 ∈ lowCompVerts G C := (hp_mem _).mpr ⟨i2, rfl⟩
    have hd0 : G.degree (p i0) = 2 := lowCompVerts_degree_eq_two hm0
    have hd1 : G.degree (p i1) = 2 := lowCompVerts_degree_eq_two hm1
    have hd2 : G.degree (p i2) = 2 := lowCompVerts_degree_eq_two hm2
    rcases hhit (p i0) (p i1) (p i2) h02 h01 h12 hd0 hd1 hd2 with h | h | h
    · exact ⟨p i0, h, hm0⟩
    · exact ⟨p i1, h, hm1⟩
    · exact ⟨p i2, h, hm2⟩
  obtain ⟨w₀⟩ := hconn.nonempty
  let f : (lowSubgraph G).ConnectedComponent → W := fun C =>
    if h : ∃ s ∈ S, s ∈ lowCompVerts G C then Classical.choose h else w₀
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro C hC
    have h : ∃ s ∈ S, s ∈ lowCompVerts G C := hex C hC
    have hspec := Classical.choose_spec h
    simpa [f, h] using hspec.1
  · intro C₁ hC₁ C₂ hC₂ heq
    have h1 : ∃ s ∈ S, s ∈ lowCompVerts G C₁ := hex C₁ hC₁
    have h2 : ∃ s ∈ S, s ∈ lowCompVerts G C₂ := hex C₂ hC₂
    have hm1 : f C₁ ∈ lowCompVerts G C₁ := by simpa [f, h1] using (Classical.choose_spec h1).2
    have hm2 : f C₂ ∈ lowCompVerts G C₂ := by simpa [f, h2] using (Classical.choose_spec h2).2
    rw [heq] at hm1
    obtain ⟨hd1, hc1⟩ := (mem_lowCompVerts G C₁ (f C₂)).mp hm1
    obtain ⟨hd2, hc2⟩ := (mem_lowCompVerts G C₂ (f C₂)).mp hm2
    exact hc1.symm.trans hc2

/-- A bipartite graph of odd order with minimum degree ≥ 2 must have a vertex of degree ≥ 3. -/
private lemma exists_high_of_bipartite_odd {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj] {c : W → Bool}
    (hbip : ∀ u v, G.Adj u v → c u ≠ c v)
    (hmin : ∀ v : W, 2 ≤ G.degree v)
    (hodd : Fintype.card W % 2 = 1) :
    ∃ v : W, 3 ≤ G.degree v := by
  by_contra hno
  push Not at hno
  have hdeg2 : ∀ v : W, G.degree v = 2 := fun v => by
    have := hmin v
    have := hno v
    omega
  let T : Finset W := Finset.univ.filter (fun v => c v = true)
  let F : Finset W := Finset.univ.filter (fun v => c v = false)
  have hTF : ∑ x ∈ T, ∑ y ∈ F, (if G.Adj x y then (1 : ℕ) else 0) =
      ∑ y ∈ F, ∑ x ∈ T, (if G.Adj x y then (1 : ℕ) else 0) := Finset.sum_comm
  have hL : ∀ x ∈ T, ∑ y ∈ F, (if G.Adj x y then (1 : ℕ) else 0) = 2 := by
    intro x hx
    have hcx : c x = true := (Finset.mem_filter.mp hx).2
    rw [Finset.sum_boole, Nat.cast_id]
    have heq : F.filter (fun y => G.Adj x y) = G.neighborFinset x := by
      ext y
      simp only [Finset.mem_filter, F, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset]
      constructor
      · exact fun h => h.2
      · intro hxy
        refine ⟨?_, hxy⟩
        have hne : true ≠ c y := hcx ▸ hbip x y hxy
        exact (bool_not_eq_of_ne hne).symm
    rw [heq, SimpleGraph.card_neighborFinset_eq_degree, hdeg2 x]
  have hR : ∀ y ∈ F, ∑ x ∈ T, (if G.Adj x y then (1 : ℕ) else 0) = 2 := by
    intro y hy
    have hcy : c y = false := (Finset.mem_filter.mp hy).2
    rw [Finset.sum_boole, Nat.cast_id]
    have heq : T.filter (fun x => G.Adj x y) = G.neighborFinset y := by
      ext x
      simp only [Finset.mem_filter, T, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset]
      constructor
      · exact fun h => G.symm.symm _ _ h.2
      · intro hyx
        have hxy : G.Adj x y := G.symm.symm _ _ hyx
        refine ⟨?_, hxy⟩
        have hne : false ≠ c x := hcy ▸ (hbip x y hxy).symm
        exact (bool_not_eq_of_ne hne).symm
    rw [heq, SimpleGraph.card_neighborFinset_eq_degree, hdeg2 y]
  have hsumL : ∑ x ∈ T, ∑ y ∈ F, (if G.Adj x y then (1 : ℕ) else 0) = 2 * T.card := by
    rw [Finset.sum_congr rfl hL, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsumR : ∑ y ∈ F, ∑ x ∈ T, (if G.Adj x y then (1 : ℕ) else 0) = 2 * F.card := by
    rw [Finset.sum_congr rfl hR, Finset.sum_const, smul_eq_mul, mul_comm]
  have hdisj : Disjoint T F := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have h1 := (Finset.mem_filter.mp hv1).2
    have h2 := (Finset.mem_filter.mp hv2).2
    rw [h1] at h2
    exact Bool.noConfusion h2
  have hunion : T ∪ F = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, T, F]
    cases c v <;> simp
  have hcard : T.card + F.card = Fintype.card W := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  omega

/-- Reusable low-triple switch bound in a triangle-free `{2,3}`-graph under a maximum cut:
if `x - y - z` is a 3-vertex low path in `crossingGraph G d`, then `U = {x, y, z}` contains
at least one degree-2 vertex of `G`, and if it contains exactly one, switching `U` yields a
maximum cut of `G`. -/
private lemma maxCut_low_triple_deg2_count {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj] {d : W → Bool}
    (htf : G.CliqueFree 3)
    (hdeg : ∀ v : W, G.degree v = 2 ∨ G.degree v = 3)
    (hmax : IsMaxCut G d)
    {x y z : W} (hxz : x ≠ z)
    (hxy : (crossingGraph G d).Adj x y) (hyz : (crossingGraph G d).Adj y z)
    (hdx : (crossingGraph G d).degree x = 2)
    (hdy : (crossingGraph G d).degree y = 2)
    (hdz : (crossingGraph G d).degree z = 2) :
    let U : Finset W := {x, y, z}
    let m := (U.filter (fun v => G.degree v = 2)).card
    1 ≤ m ∧ (m = 1 → IsMaxCut G (switchCut d U)) := by
  intro U m
  have hxy_ne : x ≠ y := (crossingGraph G d).ne_of_adj hxy
  have hyz_ne : y ≠ z := (crossingGraph G d).ne_of_adj hyz
  have hnotxz : ¬ G.Adj x z := not_adj_of_cliqueFree_three htf hxy.1 hyz.1
  have hmx : x ∉ ({y, z} : Finset W) := by simp [hxy_ne, hxz]
  have hF_edges : edgeCountIn (crossingGraph G d) U = 2 := by
    have h2e := two_mul_edgeCountIn (crossingGraph G d) U
    rw [Finset.sum_insert hmx, Finset.sum_pair hyz_ne] at h2e
    have hcx : ((crossingGraph G d).neighborFinset x ∩ U).card = 1 := by
      have heq : (crossingGraph G d).neighborFinset x ∩ U = {y} := by
        ext v
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, U, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hv, rfl | rfl | rfl⟩
          · exact ((crossingGraph G d).loopless.irrefl _ hv).elim
          · rfl
          · exact (hnotxz hv.1).elim
        · rintro rfl
          exact ⟨hxy, Or.inr (Or.inl rfl)⟩
      rw [heq, Finset.card_singleton]
    have hcy : ((crossingGraph G d).neighborFinset y ∩ U).card = 2 := by
      have heq : (crossingGraph G d).neighborFinset y ∩ U = {x, z} := by
        ext v
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, U, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hv, rfl | rfl | rfl⟩
          · exact Or.inl rfl
          · exact ((crossingGraph G d).loopless.irrefl _ hv).elim
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨(crossingGraph G d).symm.symm _ _ hxy, Or.inl rfl⟩
          · exact ⟨hyz, Or.inr (Or.inr rfl)⟩
      rw [heq, Finset.card_pair hxz]
    have hcz : ((crossingGraph G d).neighborFinset z ∩ U).card = 1 := by
      have heq : (crossingGraph G d).neighborFinset z ∩ U = {y} := by
        ext v
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, U, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hv, rfl | rfl | rfl⟩
          · exact (hnotxz (G.symm.symm _ _ hv.1)).elim
          · rfl
          · exact ((crossingGraph G d).loopless.irrefl _ hv).elim
        · rintro rfl
          exact ⟨(crossingGraph G d).symm.symm _ _ hyz, Or.inr (Or.inl rfl)⟩
      rw [heq, Finset.card_singleton]
    omega
  have hN_edges : edgeCountIn (noncrossingGraph G d) U = 0 := by
    apply edgeCountIn_eq_zero_of_indep
    intro u hu v hv hnc
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact (noncrossingGraph G d).loopless.irrefl _ hnc
    · exact hxy.2 hnc.2
    · exact hnotxz hnc.1
    · exact hxy.2 hnc.2.symm
    · exact (noncrossingGraph G d).loopless.irrefl _ hnc
    · exact hyz.2 hnc.2
    · exact hnotxz (G.symm.symm _ _ hnc.1)
    · exact hyz.2 hnc.2.symm
    · exact (noncrossingGraph G d).loopless.irrefl _ hnc
  have hsl_each : ∀ v ∈ U,
      switchSlack G d v = 1 + if G.degree v = 2 then (1 : ℤ) else 0 := by
    intro v hv
    have hFv : (crossingGraph G d).degree v = 2 := by
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> assumption
    have hsum := degree_crossing_add_noncrossing G d v
    unfold switchSlack
    rcases hdeg v with h2 | h3
    · simp only [h2, ↓reduceIte]; omega
    · have hne2 : G.degree v ≠ 2 := by omega
      simp only [hne2, ↓reduceIte]; omega
  have hUcard : U.card = 3 := by
    rw [Finset.card_insert_of_notMem hmx, Finset.card_pair hyz_ne]
  have hsum_sl : ∑ v ∈ U, switchSlack G d v = 3 + (m : ℤ) := by
    rw [Finset.sum_congr rfl hsl_each, Finset.sum_add_distrib, Finset.sum_const, hUcard,
      nsmul_eq_mul, mul_one, Finset.sum_boole]
    norm_num [m]
  have hloss := isMaxCut_switchLoss_nonneg hmax U
  rw [hsum_sl, hF_edges, hN_edges] at hloss
  refine ⟨by omega, fun hm1 => ?_⟩
  apply isMaxCut_switchCut_of_loss_eq_zero hmax
  rw [hsum_sl, hF_edges, hN_edges, hm1]
  norm_num

/-- Neighbor set of a degree-2 vertex with two distinct known neighbors. -/
private lemma neighborFinset_eq_pair_of_deg_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v a b : V}
    (hdeg : G.degree v = 2) (hab : a ≠ b) (ha : G.Adj v a) (hb : G.Adj v b) :
    G.neighborFinset v = {a, b} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [SimpleGraph.mem_neighborFinset]
    rcases hx with rfl | rfl <;> assumption
  · rw [Finset.card_pair hab, SimpleGraph.card_neighborFinset_eq_degree, hdeg]

/-- A degree-3 vertex with two distinct known neighbors has a unique third neighbor. -/
private lemma exists_third_neighbor {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v a b : V}
    (hdeg : G.degree v = 3) (hab : a ≠ b) (ha : G.Adj v a) (hb : G.Adj v b) :
    ∃ w : V, w ≠ a ∧ w ≠ b ∧ G.Adj v w ∧ G.neighborFinset v = {a, b, w} := by
  have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset v := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [SimpleGraph.mem_neighborFinset]
    rcases hx with rfl | rfl <;> assumption
  have hcard : ((G.neighborFinset v) \ {a, b}).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
      SimpleGraph.card_neighborFinset_eq_degree, hdeg, Finset.card_pair hab]
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard
  have hwmem : w ∈ (G.neighborFinset v) \ {a, b} := by rw [hw]; simp
  rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
    Finset.mem_singleton, not_or] at hwmem
  refine ⟨w, hwmem.2.1, hwmem.2.2, hwmem.1, ?_⟩
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hx
    by_cases hxab : x ∈ ({a, b} : Finset V)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hxab
      rcases hxab with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · have hxs : x ∈ (G.neighborFinset v) \ {a, b} := Finset.mem_sdiff.mpr ⟨hx, hxab⟩
      rw [hw, Finset.mem_singleton] at hxs
      exact Or.inr (Or.inr hxs)
  · rintro (rfl | rfl | rfl)
    · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr ha
    · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hb
    · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hwmem.1

/-- Connectivity transfer via a vertex map `proj : V → W` preserving reachability on edges. -/
private lemma connected_of_proj {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (proj : V → W) (hsurj : Function.Surjective proj)
    (hstep : ∀ u v : V, G.Adj u v → H.Reachable (proj u) (proj v)) :
    H.Connected := by
  obtain ⟨v₀⟩ := hG.nonempty
  have : Nonempty W := ⟨proj v₀⟩
  refine ⟨fun x y => ?_⟩
  obtain ⟨u, rfl⟩ := hsurj x
  obtain ⟨v, rfl⟩ := hsurj y
  obtain ⟨p⟩ := hG.preconnected u v
  have hwalk : ∀ {a b : V}, G.Walk a b → H.Reachable (proj a) (proj b) := by
    intro a b w
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons hadj _ ih => exact (hstep _ _ hadj).trans ih
  exact hwalk p

end Helpers

/-! ## 2. Case 1: `t` and `cm` are Non-Adjacent (`¬ H.Adj t cm`) -/

section Case1

private lemma endport_pendant_case1
    (hOnePole : ∀ (n : ℕ) (A : SimpleGraph (Fin n)) [DecidableRel A.Adj],
      A.Connected → A.CliqueFree 3 → ∀ r : Fin n, A.degree r = 2 →
      (∀ x : Fin n, x ≠ r → A.degree x = 3) → k12IsolationNumber A ≤ n / 4)
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hconn : H.Connected) (htf : H.CliqueFree 3)
    (k : ℕ) (hk : 2 ≤ k) (hcard : Fintype.card V = 4 * k - 1)
    (c : V → Bool)
    (P Q u a t cm lam : V)
    (hPQ : P ≠ Q) (hPu_ne : P ≠ u) (hPa_ne : P ≠ a) (hQu_ne : Q ≠ u) (hQa_ne : Q ≠ a)
    (hua_ne : u ≠ a)
    (ht_not : t ∉ ({P, Q, u, a} : Finset V))
    (hcm_not : cm ∉ ({P, Q, u, a} : Finset V))
    (hlam_not : lam ∉ ({P, Q, u, a} : Finset V))
    (ht_ne_cm : t ≠ cm) (ht_ne_lam : t ≠ lam) (hcm_ne_lam : cm ≠ lam)
    (hN_P : H.neighborFinset P = {u, a})
    (hN_Q : H.neighborFinset Q = {u, a})
    (hN_u : H.neighborFinset u = {P, Q, cm})
    (hN_a : H.neighborFinset a = {P, Q, t})
    (hdeg_lam : H.degree lam = 2)
    (hcubic : ∀ x : V, x ≠ P → x ≠ Q → x ≠ lam → H.degree x = 3)
    (hct_ne_ccm : c t ≠ c cm)
    (ht_all_cross : ∀ z : V, H.Adj t z → c z ≠ c t)
    (hcm_out_cross : ∀ z : V, H.Adj cm z → z ≠ u → c z ≠ c cm)
    (hnot_tc : ¬ H.Adj t cm) :
    k12IsolationNumber H ≤ k - 1 := by
  let U4 : Finset V := {P, Q, u, a}
  let VE := {v : V // v ∉ U4}
  have hU4_card : U4.card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hua_ne]
    · simp [hQu_ne, hQa_ne]
    · simp [hPQ, hPu_ne, hPa_ne]
  have hVE_card : Fintype.card VE = 4 * k - 5 := by
    have hsub : Fintype.card VE = (Finset.univ \ U4).card := by
      rw [Fintype.card_subtype]
      congr 1; ext v; simp
    rw [hsub, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hU4_card, hcard]
    omega
  have hbdry : ∀ x ∈ U4, ∀ y : V, y ∉ U4 → H.Adj x y →
      (x = a ∧ y = t) ∨ (x = u ∧ y = cm) := by
    intro x hx y hy hxy
    have hymem : y ∈ H.neighborFinset x := (SimpleGraph.mem_neighborFinset H x y).mpr hxy
    simp only [U4, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · rw [hN_P] at hymem; simp only [Finset.mem_insert, Finset.mem_singleton] at hymem
      rcases hymem with rfl | rfl <;> exact (hy (by simp [U4])).elim
    · rw [hN_Q] at hymem; simp only [Finset.mem_insert, Finset.mem_singleton] at hymem
      rcases hymem with rfl | rfl <;> exact (hy (by simp [U4])).elim
    · rw [hN_u] at hymem; simp only [Finset.mem_insert, Finset.mem_singleton] at hymem
      rcases hymem with rfl | rfl | rfl
      · exact (hy (by simp [U4])).elim
      · exact (hy (by simp [U4])).elim
      · exact Or.inr ⟨rfl, rfl⟩
    · rw [hN_a] at hymem; simp only [Finset.mem_insert, Finset.mem_singleton] at hymem
      rcases hymem with rfl | rfl | rfl
      · exact (hy (by simp [U4])).elim
      · exact (hy (by simp [U4])).elim
      · exact Or.inl ⟨rfl, rfl⟩
  have hHat : H.Adj a t := (SimpleGraph.mem_neighborFinset H a t).mp (by rw [hN_a]; simp)
  have hHucm : H.Adj u cm := (SimpleGraph.mem_neighborFinset H u cm).mp (by rw [hN_u]; simp)
  have hHPu : H.Adj P u := (SimpleGraph.mem_neighborFinset H P u).mp (by rw [hN_P]; simp)
  have hHPa : H.Adj P a := (SimpleGraph.mem_neighborFinset H P a).mp (by rw [hN_P]; simp)
  have hHQu : H.Adj Q u := (SimpleGraph.mem_neighborFinset H Q u).mp (by rw [hN_Q]; simp)
  have hHQa : H.Adj Q a := (SimpleGraph.mem_neighborFinset H Q a).mp (by rw [hN_Q]; simp)
  let t' : VE := ⟨t, ht_not⟩
  let cm' : VE := ⟨cm, hcm_not⟩
  let lam' : VE := ⟨lam, hlam_not⟩
  let A : SimpleGraph VE :=
    { Adj := fun x y => H.Adj x.1 y.1 ∨ (x.1 = t ∧ y.1 = cm) ∨ (x.1 = cm ∧ y.1 = t)
      symm := ⟨fun x y h => by
        rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (H.symm.symm _ _ h)
        · exact Or.inr (Or.inr ⟨h2, h1⟩)
        · exact Or.inr (Or.inl ⟨h2, h1⟩)⟩
      loopless := ⟨fun x h => by
        rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact H.loopless.irrefl _ h
        · exact ht_ne_cm (h1.symm.trans h2)
        · exact ht_ne_cm (h2.symm.trans h1)⟩ }
  let : DecidableRel A.Adj := fun x y => by dsimp [A]; infer_instance
  have hA_tc : A.Adj t' cm' := Or.inr (Or.inl ⟨rfl, rfl⟩)
  -- Connectivity of A via projection
  have hA_conn : A.Connected := by
    let proj : V → VE := fun v => if hv : v ∉ U4 then ⟨v, hv⟩ else t'
    apply connected_of_proj hconn proj
    · intro x
      exact ⟨x.1, by simp [proj, x.2]⟩
    · intro x y hxy
      by_cases hx : x ∉ U4 <;> by_cases hy : y ∉ U4
      · simp only [proj, hx, hy]
        exact SimpleGraph.Adj.reachable (Or.inl hxy)
      · simp only [proj, hx, hy, ↓reduceDIte]
        have hyin : y ∈ U4 := not_not.mp hy
        rcases hbdry y hyin x hx (H.symm.symm _ _ hxy) with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact SimpleGraph.Reachable.refl _
        · exact (SimpleGraph.Adj.reachable hA_tc).symm
      · simp only [proj, hx, hy, ↓reduceDIte]
        have hxin : x ∈ U4 := not_not.mp hx
        rcases hbdry x hxin y hy hxy with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact SimpleGraph.Reachable.refl _
        · exact SimpleGraph.Adj.reachable hA_tc
      · simp only [proj, hx, hy, ↓reduceDIte]
        exact SimpleGraph.Reachable.refl _
  -- Triangle-freeness of A
  have hA_tf : A.CliqueFree 3 := by
    intro s ⟨hscl, hscard⟩
    obtain ⟨x, y, z, hxy_ne, hxz_ne, hyz_ne, rfl⟩ := Finset.card_eq_three.mp hscard
    have hxy0 : A.Adj x y := hscl (by simp) (by simp) hxy_ne
    have hxz0 : A.Adj x z := hscl (by simp) (by simp) hxz_ne
    have hyz0 : A.Adj y z := hscl (by simp) (by simp) hyz_ne
    have hno_common : ∀ w : VE, H.Adj t w.1 → H.Adj cm w.1 → False := by
      intro w htw hcmw
      have hwu : w.1 ≠ u := fun h => w.2 (by rw [h]; simp [U4])
      have h1 : c w.1 ≠ c t := ht_all_cross w.1 htw
      have h2 : c w.1 ≠ c cm := hcm_out_cross w.1 hcmw hwu
      exact bool_false_of_ne_ne_ne h1 h2 hct_ne_ccm
    have haux : ∀ p q r : VE, p ≠ q → p ≠ r → q ≠ r →
        (p.1 = t ∧ q.1 = cm) → A.Adj p r → A.Adj q r → False := by
      intro p q r _ hpr hqr ⟨hp, hq⟩ hapr haqr
      have hrt : r.1 ≠ t := fun h => hpr (Subtype.ext (hp.trans h.symm))
      have hrcm : r.1 ≠ cm := fun h => hqr (Subtype.ext (hq.trans h.symm))
      have hHpr : H.Adj t r.1 := by
        rcases hapr with h | ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hp ▸ h
        · exact (hrcm h2).elim
        · exact (ht_ne_cm (hp.symm.trans h1)).elim
      have hHqr : H.Adj cm r.1 := by
        rcases haqr with h | ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hq ▸ h
        · exact (ht_ne_cm (h1.symm.trans hq)).elim
        · exact (hrt h2).elim
      exact hno_common r hHpr hHqr
    rcases hxy0 with hxyH | hxy1 | hxy2
    · rcases hxz0 with hxzH | hxz1 | hxz2
      · rcases hyz0 with hyzH | hyz1 | hyz2
        · exact not_adj_of_cliqueFree_three htf hxyH hyzH hxzH
        · exact haux y z x hyz_ne hxy_ne.symm hxz_ne.symm hyz1
            (A.symm.symm _ _ (Or.inl hxyH)) (A.symm.symm _ _ (Or.inl hxzH))
        · exact haux z y x hyz_ne.symm hxz_ne.symm hxy_ne.symm ⟨hyz2.2, hyz2.1⟩
            (A.symm.symm _ _ (Or.inl hxzH)) (A.symm.symm _ _ (Or.inl hxyH))
      · exact haux x z y hxz_ne hxy_ne hyz_ne.symm hxz1 (Or.inl hxyH) (A.symm.symm _ _ hyz0)
      · exact haux z x y hxz_ne.symm hyz_ne.symm hxy_ne ⟨hxz2.2, hxz2.1⟩
          (A.symm.symm _ _ hyz0) (Or.inl hxyH)
    · exact haux x y z hxy_ne hxz_ne hyz_ne hxy1 hxz0 hyz0
    · exact haux y x z hxy_ne.symm hyz_ne hxz_ne ⟨hxy2.2, hxy2.1⟩ hyz0 hxz0
  -- Degrees in A
  have hA_deg_t : A.degree t' = 3 := by
    have hdt : H.degree t = 3 :=
      hcubic t (fun h => ht_not (by simp [h])) (fun h => ht_not (by simp [h])) ht_ne_lam
    have ha_mem : a ∈ H.neighborFinset t :=
      (SimpleGraph.mem_neighborFinset H t a).mpr (H.symm.symm _ _ hHat)
    have hbij : (A.neighborFinset t' \ {cm'}).card = (H.neighborFinset t \ {a}).card := by
      refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
      · intro w hw
        rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_singleton] at hw
        rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        have hwcm : w.1 ≠ cm := fun h => hw.2 (Subtype.ext h)
        have hwa : w.1 ≠ a := fun h => w.2 (by rw [h]; simp [U4])
        rcases hw.1 with h | ⟨_, h2⟩ | ⟨h1, _⟩
        · exact ⟨h, hwa⟩
        · exact (hwcm h2).elim
        · exact (ht_ne_cm h1).elim
      · intro w₁ _ w₂ _ heq
        exact Subtype.ext heq
      · intro w hw
        rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_singleton] at hw
        have hw_notU4 : w ∉ U4 := by
          intro hwin
          rcases hbdry w hwin t ht_not (H.symm.symm _ _ hw.1) with ⟨rfl, _⟩ | ⟨_, h2⟩
          · exact hw.2 rfl
          · exact ht_ne_cm h2
        refine ⟨⟨w, hw_notU4⟩, ?_, rfl⟩
        rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        refine ⟨Or.inl hw.1, fun h => by
          have hwc : w = cm := congrArg (Subtype.val : VE → V) h
          exact hnot_tc (hwc ▸ hw.1)⟩
    have hcm_in : cm' ∈ A.neighborFinset t' := (SimpleGraph.mem_neighborFinset A t' cm').mpr hA_tc
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hc1 : (A.neighborFinset t').card = (A.neighborFinset t' \ {cm'}).card + 1 := by
      have := Finset.card_sdiff_add_card_inter (A.neighborFinset t') {cm'}
      have hint : A.neighborFinset t' ∩ {cm'} = {cm'} := by simp [hcm_in]
      rw [hint, Finset.card_singleton] at this
      omega
    have hc2 : (H.neighborFinset t \ {a}).card = 2 := by
      have := Finset.card_sdiff_add_card_inter (H.neighborFinset t) {a}
      have hint : H.neighborFinset t ∩ {a} = {a} := by simp [ha_mem]
      rw [hint, Finset.card_singleton, SimpleGraph.card_neighborFinset_eq_degree, hdt] at this
      omega
    omega
  have hA_deg_cm : A.degree cm' = 3 := by
    have hdcm : H.degree cm = 3 :=
      hcubic cm (fun h => hcm_not (by simp [h])) (fun h => hcm_not (by simp [h])) hcm_ne_lam
    have hu_mem : u ∈ H.neighborFinset cm :=
      (SimpleGraph.mem_neighborFinset H cm u).mpr (H.symm.symm _ _ hHucm)
    have hbij : (A.neighborFinset cm' \ {t'}).card = (H.neighborFinset cm \ {u}).card := by
      refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
      · intro w hw
        rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_singleton] at hw
        rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        have hwt : w.1 ≠ t := fun h => hw.2 (Subtype.ext h)
        have hwu : w.1 ≠ u := fun h => w.2 (by rw [h]; simp [U4])
        rcases hw.1 with h | ⟨h1, _⟩ | ⟨_, h2⟩
        · exact ⟨h, hwu⟩
        · exact (ht_ne_cm h1.symm).elim
        · exact (hwt h2).elim
      · intro w₁ _ w₂ _ heq
        exact Subtype.ext heq
      · intro w hw
        rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_singleton] at hw
        have hw_notU4 : w ∉ U4 := by
          intro hwin
          rcases hbdry w hwin cm hcm_not (H.symm.symm _ _ hw.1) with ⟨_, h2⟩ | ⟨rfl, _⟩
          · exact ht_ne_cm h2.symm
          · exact hw.2 rfl
        refine ⟨⟨w, hw_notU4⟩, ?_, rfl⟩
        rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        refine ⟨Or.inl hw.1, fun h => by
          have hwt : w = t := congrArg (Subtype.val : VE → V) h
          exact hnot_tc (H.symm.symm _ _ (hwt ▸ hw.1))⟩
    have ht_in : t' ∈ A.neighborFinset cm' :=
      (SimpleGraph.mem_neighborFinset A cm' t').mpr (A.symm.symm _ _ hA_tc)
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hc1 : (A.neighborFinset cm').card = (A.neighborFinset cm' \ {t'}).card + 1 := by
      have := Finset.card_sdiff_add_card_inter (A.neighborFinset cm') {t'}
      have hint : A.neighborFinset cm' ∩ {t'} = {t'} := by simp [ht_in]
      rw [hint, Finset.card_singleton] at this
      omega
    have hc2 : (H.neighborFinset cm \ {u}).card = 2 := by
      have := Finset.card_sdiff_add_card_inter (H.neighborFinset cm) {u}
      have hint : H.neighborFinset cm ∩ {u} = {u} := by simp [hu_mem]
      rw [hint, Finset.card_singleton, SimpleGraph.card_neighborFinset_eq_degree, hdcm] at this
      omega
    omega
  have hA_deg_other : ∀ x : VE, x ≠ t' → x ≠ cm' → A.degree x = H.degree x.1 := by
    intro x hxt hxcm
    have hxt1 : x.1 ≠ t := fun h => hxt (Subtype.ext h)
    have hxcm1 : x.1 ≠ cm := fun h => hxcm (Subtype.ext h)
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw ⊢
      rcases hw with h | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h
      · exact (hxt1 h1).elim
      · exact (hxcm1 h1).elim
    · intro w₁ _ w₂ _ heq
      exact Subtype.ext heq
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      have hw_notU4 : w ∉ U4 := by
        intro hwin
        rcases hbdry w hwin x.1 x.2 (H.symm.symm _ _ hw) with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact hxt1 h2
        · exact hxcm1 h2
      refine ⟨⟨w, hw_notU4⟩, ?_, rfl⟩
      rw [SimpleGraph.mem_neighborFinset]
      exact Or.inl hw
  have hA_deg_lam : A.degree lam' = 2 := by
    rw [hA_deg_other lam' (fun h => ht_ne_lam (congrArg Subtype.val h).symm)
      (fun h => hcm_ne_lam (congrArg Subtype.val h).symm)]
    exact hdeg_lam
  have hA_cubic : ∀ x : VE, x ≠ lam' → A.degree x = 3 := by
    intro x hxlam
    by_cases hxt : x = t'
    · subst hxt; exact hA_deg_t
    · by_cases hxcm : x = cm'
      · subst hxcm; exact hA_deg_cm
      · rw [hA_deg_other x hxt hxcm]
        exact hcubic x.1 (fun h => x.2 (by simp [U4, h]))
          (fun h => x.2 (by simp [U4, h])) (fun h => hxlam (Subtype.ext h))
  -- Apply One-Pole Bound to A
  have hA_iso := onePole_of_fin hOnePole A hA_conn hA_tf lam' hA_deg_lam hA_cubic
  obtain ⟨S, hScard, hSiso⟩ := exists_k12IsolatingSet_card_eq A
  have hS_le : S.card ≤ k - 2 := by rw [hScard]; rw [hVE_card] at hA_iso; omega
  let S0 : Finset V := S.image Subtype.val
  have hS0_card : S0.card = S.card := Finset.card_image_of_injective S Subtype.val_injective
  -- Lift S to an isolating set of H of size ≤ k - 1
  by_cases htS : t' ∈ S
  · -- Add u: covers {u, P, Q, cm}, while t ∈ S0 covers {t, a}
    let SH : Finset V := insert u S0
    have hSH_card : SH.card ≤ k - 1 := by
      dsimp only [SH]
      have := Finset.card_insert_le u S0
      omega
    have hSH_iso : IsK12IsolatingSet H SH := by
      have hres_VE : ∀ v : V, (v ∉ SH ∧ ∀ s ∈ SH, ¬ H.Adj s v) →
          ∃ hv : v ∉ U4, (⟨v, hv⟩ : VE) ∉ S ∧ ∀ s ∈ S, ¬ A.Adj s ⟨v, hv⟩ := by
        intro v ⟨hv1, hv2⟩
        have hvu : v ≠ u := fun h => hv1 (h ▸ Finset.mem_insert_self u S0)
        have hvP : v ≠ P := fun h => hv2 u (Finset.mem_insert_self u S0) (h ▸ H.symm.symm _ _ hHPu)
        have hvQ : v ≠ Q := fun h => hv2 u (Finset.mem_insert_self u S0) (h ▸ H.symm.symm _ _ hHQu)
        have hvt0 : t ∈ S0 := Finset.mem_image.mpr ⟨t', htS, rfl⟩
        have hva : v ≠ a := fun h => hv2 t (Finset.mem_insert_of_mem hvt0) (h ▸ H.symm.symm _ _ hHat)
        have hvt : v ≠ t := fun h => hv1 (Finset.mem_insert_of_mem (h ▸ hvt0))
        have hvcm : v ≠ cm := fun h => hv2 u (Finset.mem_insert_self u S0) (h ▸ hHucm)
        have hv_not : v ∉ U4 := by simp [U4, hvP, hvQ, hvu, hva]
        refine ⟨hv_not, ?_, ?_⟩
        · intro hmem
          exact hv1 (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨v, hv_not⟩, hmem, rfl⟩))
        · intro s hs hadj
          rcases hadj with hH | ⟨_, h2⟩ | ⟨_, h2⟩
          · exact hv2 s.1 (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨s, hs, rfl⟩)) hH
          · exact hvcm h2
          · exact hvt h2
      intro x hx y z hy hz hxy hxz
      obtain ⟨hx4, hxA⟩ := hres_VE x hx
      obtain ⟨hy4, hyA⟩ := hres_VE y hy
      obtain ⟨hz4, hzA⟩ := hres_VE z hz
      exact congrArg Subtype.val (hSiso ⟨x, hx4⟩ hxA ⟨y, hy4⟩ ⟨z, hz4⟩ hyA hzA (Or.inl hxy) (Or.inl hxz))
    exact (k12IsolationNumber_le hSH_iso).trans hSH_card
  · by_cases hcmS : cm' ∈ S
    · -- Add a: covers {a, P, Q, t}, while cm ∈ S0 covers {cm, u}
      let SH : Finset V := insert a S0
      have hSH_card : SH.card ≤ k - 1 := by
        dsimp only [SH]
        have := Finset.card_insert_le a S0
        omega
      have hSH_iso : IsK12IsolatingSet H SH := by
        have hres_VE : ∀ v : V, (v ∉ SH ∧ ∀ s ∈ SH, ¬ H.Adj s v) →
            ∃ hv : v ∉ U4, (⟨v, hv⟩ : VE) ∉ S ∧ ∀ s ∈ S, ¬ A.Adj s ⟨v, hv⟩ := by
          intro v ⟨hv1, hv2⟩
          have hva : v ≠ a := fun h => hv1 (h ▸ Finset.mem_insert_self a S0)
          have hvP : v ≠ P := fun h => hv2 a (Finset.mem_insert_self a S0) (h ▸ H.symm.symm _ _ hHPa)
          have hvQ : v ≠ Q := fun h => hv2 a (Finset.mem_insert_self a S0) (h ▸ H.symm.symm _ _ hHQa)
          have hcm0 : cm ∈ S0 := Finset.mem_image.mpr ⟨cm', hcmS, rfl⟩
          have hvu : v ≠ u := fun h => hv2 cm (Finset.mem_insert_of_mem hcm0) (h ▸ H.symm.symm _ _ hHucm)
          have hvt : v ≠ t := fun h => hv2 a (Finset.mem_insert_self a S0) (h ▸ hHat)
          have hvcm : v ≠ cm := fun h => hv1 (Finset.mem_insert_of_mem (h ▸ hcm0))
          have hv_not : v ∉ U4 := by simp [U4, hvP, hvQ, hvu, hva]
          refine ⟨hv_not, ?_, ?_⟩
          · intro hmem
            exact hv1 (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨v, hv_not⟩, hmem, rfl⟩))
          · intro s hs hadj
            rcases hadj with hH | ⟨_, h2⟩ | ⟨_, h2⟩
            · exact hv2 s.1 (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨s, hs, rfl⟩)) hH
            · exact hvcm h2
            · exact hvt h2
        intro x hx y z hy hz hxy hxz
        obtain ⟨hx4, hxA⟩ := hres_VE x hx
        obtain ⟨hy4, hyA⟩ := hres_VE y hy
        obtain ⟨hz4, hzA⟩ := hres_VE z hz
        exact congrArg Subtype.val (hSiso ⟨x, hx4⟩ hxA ⟨y, hy4⟩ ⟨z, hz4⟩ hyA hzA (Or.inl hxy) (Or.inl hxz))
      exact (k12IsolationNumber_le hSH_iso).trans hSH_card
    · -- Neither t' nor cm' is in S: add P (covers {P, u, a}, leaving Q isolated)
      let SH : Finset V := insert P S0
      have hSH_card : SH.card ≤ k - 1 := by
        dsimp only [SH]
        have := Finset.card_insert_le P S0
        omega
      have hSH_iso : IsK12IsolatingSet H SH := by
        have hnot_Pua : ∀ v : V, (v ∉ SH ∧ ∀ s ∈ SH, ¬ H.Adj s v) →
            v ≠ P ∧ v ≠ u ∧ v ≠ a := by
          intro v ⟨hv1, hv2⟩
          refine ⟨fun h => hv1 (h ▸ Finset.mem_insert_self P S0),
            fun h => hv2 P (Finset.mem_insert_self P S0) (h ▸ hHPu),
            fun h => hv2 P (Finset.mem_insert_self P S0) (h ▸ hHPa)⟩
        have hno_Q_nbr : ∀ v w : V, (v ∉ SH ∧ ∀ s ∈ SH, ¬ H.Adj s v) →
            (w ∉ SH ∧ ∀ s ∈ SH, ¬ H.Adj s w) → H.Adj v w → v ≠ Q := by
          intro v w _ hw hvw hvQ
          rw [hvQ] at hvw
          have hwmem : w ∈ ({u, a} : Finset V) :=
            hN_Q ▸ (SimpleGraph.mem_neighborFinset H Q w).mpr hvw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hwmem
          obtain ⟨_, hwu, hwa⟩ := hnot_Pua w hw
          rcases hwmem with rfl | rfl
          · exact hwu rfl
          · exact hwa rfl
        have hres_A : ∀ v : V, (hv : v ∉ U4) → (v ∉ SH ∧ ∀ s ∈ SH, ¬ H.Adj s v) →
            (⟨v, hv⟩ : VE) ∉ S ∧ ∀ s ∈ S, ¬ A.Adj s ⟨v, hv⟩ := by
          intro v hv ⟨hv1, hv2⟩
          refine ⟨?_, ?_⟩
          · intro hmem
            exact hv1 (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨v, hv⟩, hmem, rfl⟩))
          · intro s hs hadj
            rcases hadj with hH | ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hv2 s.1 (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨s, hs, rfl⟩)) hH
            · exact htS ((Subtype.ext h1 : s = t') ▸ hs)
            · exact hcmS ((Subtype.ext h1 : s = cm') ▸ hs)
        intro x hx y z hy hz hxy hxz
        have hxQ : x ≠ Q := hno_Q_nbr x y hx hy hxy
        have hyQ : y ≠ Q := hno_Q_nbr y x hy hx (H.symm.symm _ _ hxy)
        have hzQ : z ≠ Q := hno_Q_nbr z x hz hx (H.symm.symm _ _ hxz)
        obtain ⟨hxP, hxu, hxa⟩ := hnot_Pua x hx
        obtain ⟨hyP, hyu, hya⟩ := hnot_Pua y hy
        obtain ⟨hzP, hzu, hza⟩ := hnot_Pua z hz
        have hx4 : x ∉ U4 := by simp [U4, hxP, hxQ, hxu, hxa]
        have hy4 : y ∉ U4 := by simp [U4, hyP, hyQ, hyu, hya]
        have hz4 : z ∉ U4 := by simp [U4, hzP, hzQ, hzu, hza]
        exact congrArg Subtype.val (hSiso ⟨x, hx4⟩ (hres_A x hx4 hx)
          ⟨y, hy4⟩ ⟨z, hz4⟩ (hres_A y hy4 hy) (hres_A z hz4 hz) (Or.inl hxy) (Or.inl hxz))
      exact (k12IsolationNumber_le hSH_iso).trans hSH_card

end Case1

/-! ## 3. Case 2: Cut Extension, Separation, and Connectivity of `R` -/

section Case2Setup

/-- The number of crossing edges among the 9 edges incident to `{P, Q, u, a, t, cm}`. -/
private def cross9 {V : Type*} (P Q u a t cm T C : V) (g : V → Bool) : ℕ :=
  (if g P ≠ g u then 1 else 0) + (if g P ≠ g a then 1 else 0) +
  (if g Q ≠ g u then 1 else 0) + (if g Q ≠ g a then 1 else 0) +
  (if g u ≠ g cm then 1 else 0) + (if g a ≠ g t then 1 else 0) +
  (if g t ≠ g cm then 1 else 0) + (if g t ≠ g T then 1 else 0) +
  (if g cm ≠ g C then 1 else 0)

/-- Because `P - u - cm - t - a - P` is a 5-cycle, at most 8 of the 9 edges can cross. -/
private lemma cross9_le_eight {V : Type*} (P Q u a t cm T C : V) (g : V → Bool) :
    cross9 P Q u a t cm T C g ≤ 8 := by
  unfold cross9
  have h5 : (if g P ≠ g u then 1 else 0) + (if g P ≠ g a then 1 else 0) +
      (if g u ≠ g cm then 1 else 0) + (if g a ≠ g t then 1 else 0) +
      (if g t ≠ g cm then 1 else 0) ≤ 4 := by
    cases g P <;> cases g u <;> cases g cm <;> cases g t <;> cases g a <;> decide
  have h4 : (if g Q ≠ g u then 1 else 0) + (if g Q ≠ g a then 1 else 0) +
      (if g t ≠ g T then 1 else 0) + (if g cm ≠ g C then 1 else 0) ≤ 4 := by
    split_ifs <;> omega
  omega

/-- Exact cut-size decomposition `cutSize H g = cutSize R g|_R + cross9 g`. -/
private lemma cutSize_eq_cutSize_R_add_cross9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (P Q u a t cm T C : V)
    (hPQ : P ≠ Q) (hPu : P ≠ u) (hPa : P ≠ a) (hPt : P ≠ t) (hPcm : P ≠ cm)
    (hQu : Q ≠ u) (hQa : Q ≠ a) (hQt : Q ≠ t) (hQcm : Q ≠ cm)
    (hua : u ≠ a) (hut : u ≠ t) (hucm : u ≠ cm)
    (hat : a ≠ t) (hacm : a ≠ cm) (htcm : t ≠ cm)
    (hT_not : T ∉ ({P, Q, u, a, t, cm} : Finset V))
    (hC_not : C ∉ ({P, Q, u, a, t, cm} : Finset V))
    (hTC : T ≠ C)
    (hN_P : H.neighborFinset P = {u, a})
    (hN_Q : H.neighborFinset Q = {u, a})
    (hN_u : H.neighborFinset u = {P, Q, cm})
    (hN_a : H.neighborFinset a = {P, Q, t})
    (hN_t : H.neighborFinset t = {a, cm, T})
    (hN_cm : H.neighborFinset cm = {u, t, C})
    (g : V → Bool) :
    let U6 : Finset V := {P, Q, u, a, t, cm}
    let R : SimpleGraph {v : V // v ∉ U6} := H.induce {v : V | v ∉ U6}
    cutSize H g = cutSize R (fun v => g v.1) + cross9 P Q u a t cm T C g := by
  intro U6 R
  have hT_ne : T ≠ P ∧ T ≠ Q ∧ T ≠ u ∧ T ≠ a ∧ T ≠ t ∧ T ≠ cm := by
    simpa [U6] using hT_not
  have hC_ne : C ≠ P ∧ C ≠ Q ∧ C ≠ u ∧ C ≠ a ∧ C ≠ t ∧ C ≠ cm := by
    simpa [U6] using hC_not
  let F := crossingGraph H g
  let E_in := F.edgeFinset.filter (fun e => ∀ v ∈ e, v ∉ U6)
  let E_out := F.edgeFinset.filter (fun e => ∃ v ∈ e, v ∈ U6)
  have hpart : F.edgeFinset.card = E_in.card + E_out.card := by
    have hdisj : Disjoint E_in E_out := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨v, hv1, hv2⟩ := (Finset.mem_filter.mp he2).2
      exact (Finset.mem_filter.mp he1).2 v hv1 hv2
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext e
    simp only [Finset.mem_union, Finset.mem_filter, E_in, E_out]
    constructor
    · intro he
      by_cases h : ∃ v ∈ e, v ∈ U6
      · exact Or.inr ⟨he, h⟩
      · push Not at h
        exact Or.inl ⟨he, h⟩
    · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
  have hEin : E_in.card = cutSize R (fun v => g v.1) := by
    unfold cutSize
    symm
    refine Finset.card_bij (fun e _ => e.map Subtype.val) ?_ ?_ ?_
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
      induction e using Sym2.ind with
      | _ x y =>
        rw [SimpleGraph.mem_edgeSet] at he
        refine ⟨?_, ?_⟩
        · rw [Sym2.map_mk, SimpleGraph.mem_edgeSet]
          exact he
        · intro w hw
          rw [Sym2.map_mk, Sym2.mem_iff] at hw
          rcases hw with rfl | rfl
          · exact x.2
          · exact y.2
    · intro e₁ _ e₂ _ heq
      exact Sym2.map.injective Subtype.val_injective heq
    · intro e he
      rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
      obtain ⟨hadj, hnot⟩ := he
      induction e using Sym2.ind with
      | _ x y =>
        rw [SimpleGraph.mem_edgeSet] at hadj
        have hx : x ∉ U6 := hnot x (Sym2.mem_mk_left x y)
        have hy : y ∉ U6 := hnot y (Sym2.mem_mk_right x y)
        refine ⟨s(⟨x, hx⟩, ⟨y, hy⟩), ?_, rfl⟩
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        exact hadj
  let e1 : Sym2 V := s(P, u)
  let e2 : Sym2 V := s(P, a)
  let e3 : Sym2 V := s(Q, u)
  let e4 : Sym2 V := s(Q, a)
  let e5 : Sym2 V := s(u, cm)
  let e6 : Sym2 V := s(a, t)
  let e7 : Sym2 V := s(t, cm)
  let e8 : Sym2 V := s(t, T)
  let e9 : Sym2 V := s(cm, C)
  let E9 : Finset (Sym2 V) := {e1, e2, e3, e4, e5, e6, e7, e8, e9}
  have hadj9 : H.Adj P u ∧ H.Adj P a ∧ H.Adj Q u ∧ H.Adj Q a ∧ H.Adj u cm ∧
      H.Adj a t ∧ H.Adj t cm ∧ H.Adj t T ∧ H.Adj cm C := by
    refine ⟨(SimpleGraph.mem_neighborFinset H P u).mp (by rw [hN_P]; simp),
      (SimpleGraph.mem_neighborFinset H P a).mp (by rw [hN_P]; simp),
      (SimpleGraph.mem_neighborFinset H Q u).mp (by rw [hN_Q]; simp),
      (SimpleGraph.mem_neighborFinset H Q a).mp (by rw [hN_Q]; simp),
      (SimpleGraph.mem_neighborFinset H u cm).mp (by rw [hN_u]; simp),
      (SimpleGraph.mem_neighborFinset H a t).mp (by rw [hN_a]; simp),
      (SimpleGraph.mem_neighborFinset H t cm).mp (by rw [hN_t]; simp),
      (SimpleGraph.mem_neighborFinset H t T).mp (by rw [hN_t]; simp),
      (SimpleGraph.mem_neighborFinset H cm C).mp (by rw [hN_cm]; simp)⟩
  have hEout_eq : E_out = E9.filter (fun e => e ∈ F.edgeFinset) := by
    ext e
    simp only [E_out, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
    constructor
    · rintro ⟨heF, v, hve, hvU6⟩
      refine ⟨?_, heF⟩
      induction e using Sym2.ind with
      | _ x y =>
        rw [SimpleGraph.mem_edgeSet] at heF
        rw [Sym2.mem_iff] at hve
        have hstep : ∀ w z : V, w ∈ U6 → H.Adj w z → s(w, z) ∈ E9 := by
          intro w z hwU hwz
          have hzmem : z ∈ H.neighborFinset w := (SimpleGraph.mem_neighborFinset H w z).mpr hwz
          simp only [U6, Finset.mem_insert, Finset.mem_singleton] at hwU
          rcases hwU with rfl | rfl | rfl | rfl | rfl | rfl
          · rw [hN_P] at hzmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hzmem
            rcases hzmem with rfl | rfl <;> simp [E9, e1, e2]
          · rw [hN_Q] at hzmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hzmem
            rcases hzmem with rfl | rfl <;> simp [E9, e3, e4]
          · rw [hN_u] at hzmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hzmem
            rcases hzmem with rfl | rfl | rfl
            · simp [E9, e1, Sym2.eq_swap]
            · simp [E9, e3, Sym2.eq_swap]
            · simp [E9, e5]
          · rw [hN_a] at hzmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hzmem
            rcases hzmem with rfl | rfl | rfl
            · simp [E9, e2, Sym2.eq_swap]
            · simp [E9, e4, Sym2.eq_swap]
            · simp [E9, e6]
          · rw [hN_t] at hzmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hzmem
            rcases hzmem with rfl | rfl | rfl
            · simp [E9, e6, Sym2.eq_swap]
            · simp [E9, e7]
            · simp [E9, e8]
          · rw [hN_cm] at hzmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hzmem
            rcases hzmem with rfl | rfl | rfl
            · simp [E9, e5, Sym2.eq_swap]
            · simp [E9, e7, Sym2.eq_swap]
            · simp [E9, e9]
        rcases hve with hvx | hvy
        · rw [hvx] at hvU6
          exact hstep x y hvU6 heF.1
        · rw [hvy] at hvU6
          rw [Sym2.eq_swap]
          exact hstep y x hvU6 (H.symm.symm _ _ heF.1)
    · rintro ⟨he9, heF⟩
      refine ⟨heF, ?_⟩
      simp only [E9, Finset.mem_insert, Finset.mem_singleton] at he9
      rcases he9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨P, Sym2.mem_mk_left _ _, by simp [U6]⟩
      · exact ⟨P, Sym2.mem_mk_left _ _, by simp [U6]⟩
      · exact ⟨Q, Sym2.mem_mk_left _ _, by simp [U6]⟩
      · exact ⟨Q, Sym2.mem_mk_left _ _, by simp [U6]⟩
      · exact ⟨u, Sym2.mem_mk_left _ _, by simp [U6]⟩
      · exact ⟨a, Sym2.mem_mk_left _ _, by simp [U6]⟩
      · exact ⟨t, Sym2.mem_mk_left _ _, by simp [U6]⟩
      · exact ⟨t, Sym2.mem_mk_left _ _, by simp [U6]⟩
      · exact ⟨cm, Sym2.mem_mk_left _ _, by simp [U6]⟩
  have hEout_card : E_out.card = cross9 P Q u a t cm T C g := by
    rw [hEout_eq, Finset.card_filter]
    have hnot1 : e1 ∉ ({e2, e3, e4, e5, e6, e7, e8, e9} : Finset (Sym2 V)) := by
      simp [e1, e2, e3, e4, e5, e6, e7, e8, e9, hPQ, hPu, hPa, hPt, hPcm, hua, hut, hucm, Ne.symm]
    have hnot2 : e2 ∉ ({e3, e4, e5, e6, e7, e8, e9} : Finset (Sym2 V)) := by
      simp [e2, e3, e4, e5, e6, e7, e8, e9, hPQ, hPu, hPa, hPt, hPcm, hat, hacm, Ne.symm]
    have hnot3 : e3 ∉ ({e4, e5, e6, e7, e8, e9} : Finset (Sym2 V)) := by
      simp [e3, e4, e5, e6, e7, e8, e9, hQu, hQa, hQt, hQcm, hua, hut, hucm, Ne.symm]
    have hnot4 : e4 ∉ ({e5, e6, e7, e8, e9} : Finset (Sym2 V)) := by
      simp [e4, e5, e6, e7, e8, e9, hQu, hQa, hQt, hQcm, hat, hacm, Ne.symm]
    have hnot5 : e5 ∉ ({e6, e7, e8, e9} : Finset (Sym2 V)) := by
      simp [e5, e6, e7, e8, e9, hua, hut, hucm, htcm, hT_ne, hC_ne, Ne.symm]
    have hnot6 : e6 ∉ ({e7, e8, e9} : Finset (Sym2 V)) := by
      simp [e6, e7, e8, e9, hat, hacm, htcm, hT_ne, Ne.symm]
    have hnot7 : e7 ∉ ({e8, e9} : Finset (Sym2 V)) := by
      simp [e7, e8, e9, htcm, hT_ne, hC_ne, Ne.symm]
    have hnot8 : e8 ∉ ({e9} : Finset (Sym2 V)) := by
      simp [e8, e9, htcm, hT_ne, hTC, Ne.symm]
    dsimp only [E9]
    rw [Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_insert hnot3,
      Finset.sum_insert hnot4, Finset.sum_insert hnot5, Finset.sum_insert hnot6,
      Finset.sum_insert hnot7, Finset.sum_insert hnot8, Finset.sum_singleton]
    have hmemF : ∀ x y : V, H.Adj x y →
        (s(x, y) ∈ F.edgeFinset ↔ g x ≠ g y) := by
      intro x y hxy
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact ⟨fun h => h.2, fun h => ⟨hxy, h⟩⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hadj9
    simp only [e1, e2, e3, e4, e5, e6, e7, e8, e9,
      hmemF P u h1, hmemF P a h2, hmemF Q u h3, hmemF Q a h4, hmemF u cm h5,
      hmemF a t h6, hmemF t cm h7, hmemF t T h8, hmemF cm C h9, cross9]
    omega
  change F.edgeFinset.card = _
  rw [hpart, hEin, hEout_card]

/-- In Case 2, every maximum cut of `R` extends to a maximum cut of `H`, separates `T` and `C`,
and `R` is connected. -/
private lemma case2_R_properties {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hconn : H.Connected)
    (P Q u a t cm T C lam : V)
    (hPQ : P ≠ Q) (hPu : P ≠ u) (hPa : P ≠ a) (hPt : P ≠ t) (hPcm : P ≠ cm)
    (hQu : Q ≠ u) (hQa : Q ≠ a) (hQt : Q ≠ t) (hQcm : Q ≠ cm)
    (hua : u ≠ a) (hut : u ≠ t) (hucm : u ≠ cm)
    (hat : a ≠ t) (hacm : a ≠ cm) (htcm : t ≠ cm)
    (hT_not : T ∉ ({P, Q, u, a, t, cm} : Finset V))
    (hC_not : C ∉ ({P, Q, u, a, t, cm} : Finset V))
    (hTC : T ≠ C)
    (hN_P : H.neighborFinset P = {u, a})
    (hN_Q : H.neighborFinset Q = {u, a})
    (hN_u : H.neighborFinset u = {P, Q, cm})
    (hN_a : H.neighborFinset a = {P, Q, t})
    (hN_t : H.neighborFinset t = {a, cm, T})
    (hN_cm : H.neighborFinset cm = {u, t, C})
    (hcubic : ∀ x : V, x ≠ P → x ≠ Q → x ≠ lam → H.degree x = 3)
    (huni : ∀ c' : V → Bool, IsMaxCut H c' →
      ∃ p w q, p ≠ q ∧ H.degree p = 2 ∧ H.degree w = 3 ∧ H.degree q = 2 ∧
        (crossingGraph H c').degree p = 2 ∧ (crossingGraph H c').degree w = 2 ∧
        (crossingGraph H c').degree q = 2 ∧
        (crossingGraph H c').Adj p w ∧ (crossingGraph H c').Adj w q) :
    let U6 : Finset V := {P, Q, u, a, t, cm}
    let R : SimpleGraph {v : V // v ∉ U6} := H.induce {v : V | v ∉ U6}
    (∀ d : {v : V // v ∉ U6} → Bool, IsMaxCut R d →
      d ⟨T, hT_not⟩ ≠ d ⟨C, hC_not⟩) ∧
    (∀ d : {v : V // v ∉ U6} → Bool, IsMaxCut R d →
      ∃ g : V → Bool, IsMaxCut H g ∧ ∀ v : {v : V // v ∉ U6}, g v.1 = d v) ∧
    R.Connected := by
  intro U6 R
  have hdecomp : ∀ g : V → Bool,
      cutSize H g = cutSize R (fun v => g v.1) + cross9 P Q u a t cm T C g :=
    cutSize_eq_cutSize_R_add_cross9 H P Q u a t cm T C
      hPQ hPu hPa hPt hPcm hQu hQa hQt hQcm hua hut hucm hat hacm htcm
      hT_not hC_not hTC hN_P hN_Q hN_u hN_a hN_t hN_cm
  -- Given any cut d of R, build an extension g of d attaining cross9 = 8
  have hext_eight : ∀ d : {v : V // v ∉ U6} → Bool,
      ∃ g : V → Bool, (∀ v : {v : V // v ∉ U6}, g v.1 = d v) ∧
        cross9 P Q u a t cm T C g = 8 ∧
        (d ⟨T, hT_not⟩ = d ⟨C, hC_not⟩ →
          g u ≠ g P ∧ g u ≠ g Q ∧ g u ≠ g cm ∧ g a ≠ g P ∧ g a ≠ g Q ∧ g a ≠ g t) := by
    intro d
    let bT := d ⟨T, hT_not⟩
    let bC := d ⟨C, hC_not⟩
    by_cases hsame : bT = bC
    · let g : V → Bool := fun x =>
        if hx : x ∉ U6 then d ⟨x, hx⟩
        else if x = t ∨ x = cm ∨ x = P ∨ x = Q then !bT
        else bT
      have hgR : ∀ v : {v : V // v ∉ U6}, g v.1 = d v := fun v => by simp [g, v.2]
      have hgT : g T = bT := hgR ⟨T, hT_not⟩
      have hgC : g C = bT := by rw [hgR ⟨C, hC_not⟩]; exact hsame.symm
      have hgP : g P = !bT := by simp [g, U6]
      have hgQ : g Q = !bT := by simp [g, U6]
      have hgt : g t = !bT := by simp [g, U6]
      have hgcm : g cm = !bT := by simp [g, U6]
      have hgu : g u = bT := by simp [g, U6, hut, hucm, hPu.symm, hQu.symm]
      have hga : g a = bT := by simp [g, U6, hat, hacm, hPa.symm, hQa.symm]
      refine ⟨g, hgR, ?_, ?_⟩
      · unfold cross9
        rw [hgP, hgQ, hgu, hga, hgt, hgcm, hgT, hgC]
        cases bT <;> decide
      · intro _
        rw [hgP, hgQ, hgu, hga, hgt, hgcm]
        cases bT <;> decide
    · let g : V → Bool := fun x =>
        if hx : x ∉ U6 then d ⟨x, hx⟩
        else if x = t ∨ x = P ∨ x = Q then !bT
        else bT
      have hgR : ∀ v : {v : V // v ∉ U6}, g v.1 = d v := fun v => by simp [g, v.2]
      have hgT : g T = bT := hgR ⟨T, hT_not⟩
      have hgC : g C = bC := hgR ⟨C, hC_not⟩
      have hgP : g P = !bT := by simp [g, U6]
      have hgQ : g Q = !bT := by simp [g, U6]
      have hgt : g t = !bT := by simp [g, U6]
      have hgcm : g cm = bT := by simp [g, U6, htcm.symm, hPcm.symm, hQcm.symm]
      have hgu : g u = bT := by simp [g, U6, hut, hPu.symm, hQu.symm]
      have hga : g a = bT := by simp [g, U6, hat, hPa.symm, hQa.symm]
      refine ⟨g, hgR, ?_, fun h => (hsame h).elim⟩
      unfold cross9
      rw [hgP, hgQ, hgu, hga, hgt, hgcm, hgT, hgC]
      have hbC_eq : bC = !bT := (bool_not_eq_of_ne hsame).symm
      rw [hbC_eq]
      cases bT <;> decide
  have hmax_of_ext : ∀ (d : {v : V // v ∉ U6} → Bool) (g : V → Bool),
      IsMaxCut R d → (∀ v, g v.1 = d v) → cross9 P Q u a t cm T C g = 8 → IsMaxCut H g := by
    intro d g hd hgR h8 g'
    rw [hdecomp g, hdecomp g']
    have h1 : (fun v : {v : V // v ∉ U6} => g v.1) = d := funext hgR
    rw [h1, h8]
    have h2 : cutSize R (fun v : {v : V // v ∉ U6} => g' v.1) ≤ cutSize R d := hd _
    have h3 : cross9 P Q u a t cm T C g' ≤ 8 := cross9_le_eight P Q u a t cm T C g'
    omega
  -- 1. Every max cut of R separates T and C
  have hsep : ∀ d : {v : V // v ∉ U6} → Bool, IsMaxCut R d → d ⟨T, hT_not⟩ ≠ d ⟨C, hC_not⟩ := by
    intro d hd hsame
    obtain ⟨g, hgR, h8, hcol⟩ := hext_eight d
    have hgmax : IsMaxCut H g := hmax_of_ext d g hd hgR h8
    obtain ⟨huP, huQ, hucm', haP, haQ, hat'⟩ := hcol hsame
    have hdeg_u_3 : (crossingGraph H g).degree u = 3 := by
      have hsub : H.neighborFinset u ⊆ (crossingGraph H g).neighborFinset u := by
        intro w hw
        rw [hN_u] at hw
        rw [SimpleGraph.mem_neighborFinset]
        have hHw : H.Adj u w := (SimpleGraph.mem_neighborFinset H u w).mp (by rw [hN_u]; exact hw)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact ⟨hHw, huP⟩
        · exact ⟨hHw, huQ⟩
        · exact ⟨hHw, hucm'⟩
      have hle1 : H.degree u ≤ (crossingGraph H g).degree u := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_le_card hsub
      have hle2 : (crossingGraph H g).degree u ≤ H.degree u := by
        have := degree_crossing_add_noncrossing H g u; omega
      have hHu3 : H.degree u = 3 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, hN_u]
        rw [Finset.card_insert_of_notMem, Finset.card_pair hQcm]
        simp [hPQ, hPcm]
      omega
    have hdeg_a_3 : (crossingGraph H g).degree a = 3 := by
      have hsub : H.neighborFinset a ⊆ (crossingGraph H g).neighborFinset a := by
        intro w hw
        rw [hN_a] at hw
        rw [SimpleGraph.mem_neighborFinset]
        have hHw : H.Adj a w := (SimpleGraph.mem_neighborFinset H a w).mp (by rw [hN_a]; exact hw)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact ⟨hHw, haP⟩
        · exact ⟨hHw, haQ⟩
        · exact ⟨hHw, hat'⟩
      have hle1 : H.degree a ≤ (crossingGraph H g).degree a := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_le_card hsub
      have hle2 : (crossingGraph H g).degree a ≤ H.degree a := by
        have := degree_crossing_add_noncrossing H g a; omega
      have hHa3 : H.degree a = 3 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, hN_a]
        rw [Finset.card_insert_of_notMem, Finset.card_pair hQt]
        simp [hPQ, hPt]
      omega
    obtain ⟨p, w, q, hpq, hp2, _, hq2, _, hdw2, _, hpw, hwq⟩ := huni g hgmax
    have hport : ∀ x : V, H.degree x = 2 → x = P ∨ x = Q ∨ x = lam := by
      intro x hx
      by_contra hno
      push Not at hno
      have := hcubic x hno.1 hno.2.1 hno.2.2
      omega
    have hbad : ∀ x : V, (x = P ∨ x = Q) → H.Adj x w → False := by
      intro x hx hxw
      rcases hx with hxP | hxQ
      · rw [hxP] at hxw
        have hwmem : w ∈ ({u, a} : Finset V) :=
          hN_P ▸ (SimpleGraph.mem_neighborFinset H P w).mpr hxw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hwmem
        rcases hwmem with rfl | rfl <;> omega
      · rw [hxQ] at hxw
        have hwmem : w ∈ ({u, a} : Finset V) :=
          hN_Q ▸ (SimpleGraph.mem_neighborFinset H Q w).mpr hxw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hwmem
        rcases hwmem with rfl | rfl <;> omega
    rcases hport p hp2 with hpP | hpQ | hplam
    · exact hbad p (Or.inl hpP) hpw.1
    · exact hbad p (Or.inr hpQ) hpw.1
    · rcases hport q hq2 with hqP | hqQ | hqlam
      · exact hbad q (Or.inl hqP) (H.symm.symm _ _ hwq.1)
      · exact hbad q (Or.inr hqQ) (H.symm.symm _ _ hwq.1)
      · exact hpq (hplam.trans hqlam.symm)
  -- 2. Every max cut of R extends to a max cut of H
  have hext : ∀ d : {v : V // v ∉ U6} → Bool, IsMaxCut R d →
      ∃ g : V → Bool, IsMaxCut H g ∧ ∀ v : {v : V // v ∉ U6}, g v.1 = d v := by
    intro d hd
    obtain ⟨g, hgR, h8, _⟩ := hext_eight d
    exact ⟨g, hmax_of_ext d g hd hgR h8, hgR⟩
  -- 3. R is connected
  have hRconn : R.Connected := by
    let T' : {v : V // v ∉ U6} := ⟨T, hT_not⟩
    let C' : {v : V // v ∉ U6} := ⟨C, hC_not⟩
    have : Nonempty {v : V // v ∉ U6} := ⟨T'⟩
    have hTC_reach : R.Reachable T' C' := by
      by_contra hnot
      obtain ⟨d, hd⟩ := exists_isMaxCut R
      let : DecidablePred (fun w : {v : V // v ∉ U6} => R.Reachable T' w) := Classical.decPred _
      let Comp : Finset {v : V // v ∉ U6} := Finset.univ.filter (fun w => R.Reachable T' w)
      have hT_in : T' ∈ Comp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩
      have hC_out : C' ∉ Comp := fun h => hnot (Finset.mem_filter.mp h).2
      have hno_bdry : ∀ (G' : SimpleGraph {v : V // v ∉ U6}) [DecidableRel G'.Adj],
          G' ≤ R → ∑ x ∈ Comp, ((G'.neighborFinset x \ Comp).card : ℤ) = 0 := by
        intro G' _ hle
        refine Finset.sum_eq_zero fun x hx => ?_
        have hxR : R.Reachable T' x := (Finset.mem_filter.mp hx).2
        have hemp : G'.neighborFinset x \ Comp = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro y hy
          rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hy
          exact hy.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxR.trans (hle hy.1).reachable⟩)
        rw [hemp, Finset.card_empty, Nat.cast_zero]
      have hloss := switchCut_cutSize_loss_boundary R d Comp
      rw [hno_bdry (crossingGraph R d) (crossingGraph_le R d),
        hno_bdry (noncrossingGraph R d) (noncrossingGraph_le R d)] at hloss
      have hd' : IsMaxCut R (switchCut d Comp) := by
        intro d''
        have := hd d''
        omega
      have hsep1 : d T' ≠ d C' := hsep d hd
      have hsep2 : switchCut d Comp T' ≠ switchCut d Comp C' := hsep (switchCut d Comp) hd'
      simp only [switchCut, hT_in, hC_out, ↓reduceIte] at hsep2
      exact hsep2 (bool_not_eq_of_ne hsep1)
    have hbdry6 : ∀ x ∈ U6, ∀ y : V, y ∉ U6 → H.Adj x y → y = T ∨ y = C := by
      intro x hx y hy hxy
      have hymem : y ∈ H.neighborFinset x := (SimpleGraph.mem_neighborFinset H x y).mpr hxy
      simp only [U6, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hN_P] at hymem; simp only [Finset.mem_insert, Finset.mem_singleton] at hymem
        rcases hymem with rfl | rfl <;> exact (hy (by simp [U6])).elim
      · rw [hN_Q] at hymem; simp only [Finset.mem_insert, Finset.mem_singleton] at hymem
        rcases hymem with rfl | rfl <;> exact (hy (by simp [U6])).elim
      · rw [hN_u] at hymem; simp only [Finset.mem_insert, Finset.mem_singleton] at hymem
        rcases hymem with rfl | rfl | rfl <;> exact (hy (by simp [U6])).elim
      · rw [hN_a] at hymem; simp only [Finset.mem_insert, Finset.mem_singleton] at hymem
        rcases hymem with rfl | rfl | rfl <;> exact (hy (by simp [U6])).elim
      · rw [hN_t] at hymem; simp only [Finset.mem_insert, Finset.mem_singleton] at hymem
        rcases hymem with rfl | rfl | rfl
        · exact (hy (by simp [U6])).elim
        · exact (hy (by simp [U6])).elim
        · exact Or.inl rfl
      · rw [hN_cm] at hymem; simp only [Finset.mem_insert, Finset.mem_singleton] at hymem
        rcases hymem with rfl | rfl | rfl
        · exact (hy (by simp [U6])).elim
        · exact (hy (by simp [U6])).elim
        · exact Or.inr rfl
    have hreach_T : ∀ x : {v : V // v ∉ U6}, R.Reachable x T' := by
      intro x
      obtain ⟨p⟩ := hconn.preconnected x.1 P
      have hwalk : ∀ {a b : V} (w : H.Walk a b) (ha : a ∉ U6), b ∈ U6 →
          R.Reachable ⟨a, ha⟩ T' ∨ R.Reachable ⟨a, ha⟩ C' := by
        intro a b w
        induction w with
        | nil => intro ha hb; exact (ha hb).elim
        | @cons a₁ b₁ c₁ hab w' ih =>
          intro ha₁ hc₁
          by_cases hb₁ : b₁ ∈ U6
          · rcases hbdry6 b₁ hb₁ a₁ ha₁ (H.symm.symm _ _ hab) with rfl | rfl
            · exact Or.inl (SimpleGraph.Reachable.refl _)
            · exact Or.inr (SimpleGraph.Reachable.refl _)
          · rcases ih hb₁ hc₁ with h1 | h2
            · exact Or.inl ((SimpleGraph.Adj.reachable (show R.Adj ⟨a₁, ha₁⟩ ⟨b₁, hb₁⟩ from hab)).trans h1)
            · exact Or.inr ((SimpleGraph.Adj.reachable (show R.Adj ⟨a₁, ha₁⟩ ⟨b₁, hb₁⟩ from hab)).trans h2)
      rcases hwalk p x.2 (by simp [U6]) with h | h
      · exact h
      · exact h.trans hTC_reach.symm
    exact ⟨fun x y => (hreach_T x).trans (hreach_T y).symm⟩
  exact ⟨hsep, hext, hRconn⟩

end Case2Setup

/-! ## 4. Subcase 2a: `λ ∉ {T, C}` -/

section Subcase2a

private lemma endport_pendant_case2a
    (hHY : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      H.Connected → (∀ v : Fin n, 2 ≤ H.degree v) → (∃ v : Fin n, 3 ≤ H.degree v) →
      (∀ C₁ C₂ : (lowSubgraph H).ConnectedComponent,
        4 ≤ (lowCompVerts H C₁).card → 4 ≤ (lowCompVerts H C₂).card → C₁ = C₂) →
      2 * totalDominationNumber H ≤ n + hyChargedCount H)
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (htf : H.CliqueFree 3)
    (k : ℕ) (hk3 : 3 ≤ k) (hcard : Fintype.card V = 4 * k - 1)
    (P Q u a t cm T C lam : V)
    (hPQ : P ≠ Q) (hPu : P ≠ u) (hPa : P ≠ a) (hPt : P ≠ t) (hPcm : P ≠ cm)
    (hQu : Q ≠ u) (hQa : Q ≠ a) (hQt : Q ≠ t) (hQcm : Q ≠ cm)
    (hua : u ≠ a) (hut : u ≠ t) (hucm : u ≠ cm)
    (hat : a ≠ t) (hacm : a ≠ cm) (htcm : t ≠ cm)
    (hT_not : T ∉ ({P, Q, u, a, t, cm} : Finset V))
    (hC_not : C ∉ ({P, Q, u, a, t, cm} : Finset V))
    (hlam_not : lam ∉ ({P, Q, u, a, t, cm} : Finset V))
    (hTC : T ≠ C) (hlamT : lam ≠ T) (hlamC : lam ≠ C)
    (hN_P : H.neighborFinset P = {u, a})
    (hN_Q : H.neighborFinset Q = {u, a})
    (hN_u : H.neighborFinset u = {P, Q, cm})
    (hN_a : H.neighborFinset a = {P, Q, t})
    (hN_t : H.neighborFinset t = {a, cm, T})
    (hN_cm : H.neighborFinset cm = {u, t, C})
    (hdeg_lam : H.degree lam = 2)
    (hcubic : ∀ x : V, x ≠ P → x ≠ Q → x ≠ lam → H.degree x = 3)
    (hnoleaf : ∀ c' : V → Bool, IsMaxCut H c' → ∀ x, 2 ≤ (crossingGraph H c').degree x)
    (hRsep : ∀ d : {v : V // v ∉ ({P, Q, u, a, t, cm} : Finset V)} → Bool,
      IsMaxCut (H.induce {v : V | v ∉ ({P, Q, u, a, t, cm} : Finset V)}) d →
      d ⟨T, hT_not⟩ ≠ d ⟨C, hC_not⟩)
    (hRext : ∀ d : {v : V // v ∉ ({P, Q, u, a, t, cm} : Finset V)} → Bool,
      IsMaxCut (H.induce {v : V | v ∉ ({P, Q, u, a, t, cm} : Finset V)}) d →
      ∃ g : V → Bool, IsMaxCut H g ∧
        ∀ v : {v : V // v ∉ ({P, Q, u, a, t, cm} : Finset V)}, g v.1 = d v)
    (hRconn : (H.induce {v : V | v ∉ ({P, Q, u, a, t, cm} : Finset V)}).Connected) :
    k12IsolationNumber H ≤ k - 1 := by
  let U6 : Finset V := {P, Q, u, a, t, cm}
  let VR := {v : V // v ∉ U6}
  let R : SimpleGraph VR := H.induce {v : V | v ∉ U6}
  let T' : VR := ⟨T, hT_not⟩
  let C' : VR := ⟨C, hC_not⟩
  let lam' : VR := ⟨lam, hlam_not⟩
  have hT'_ne_C' : T' ≠ C' := fun h => hTC (congrArg Subtype.val h)
  have hU6_card : U6.card = 6 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [htcm]
    · simp [hat, hacm]
    · simp [hua, hut, hucm]
    · simp [hQu, hQa, hQt, hQcm]
    · simp [hPQ, hPu, hPa, hPt, hPcm]
  let r := k - 2
  have hVR_card : Fintype.card VR = 4 * r + 1 := by
    have hsub : Fintype.card VR = (Finset.univ \ U6).card := by
      rw [Fintype.card_subtype]; congr 1; ext v; simp
    rw [hsub, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hU6_card, hcard]
    omega
  have hbdry6 : ∀ x ∈ U6, ∀ y : V, y ∉ U6 → H.Adj x y → (x = t ∧ y = T) ∨ (x = cm ∧ y = C) := by
    intro x hx y hy hxy
    have hymem : y ∈ H.neighborFinset x := (SimpleGraph.mem_neighborFinset H x y).mpr hxy
    simp only [U6, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hN_P] at hymem; simp only [Finset.mem_insert, Finset.mem_singleton] at hymem
      rcases hymem with rfl | rfl <;> exact (hy (by simp [U6])).elim
    · rw [hN_Q] at hymem; simp only [Finset.mem_insert, Finset.mem_singleton] at hymem
      rcases hymem with rfl | rfl <;> exact (hy (by simp [U6])).elim
    · rw [hN_u] at hymem; simp only [Finset.mem_insert, Finset.mem_singleton] at hymem
      rcases hymem with rfl | rfl | rfl <;> exact (hy (by simp [U6])).elim
    · rw [hN_a] at hymem; simp only [Finset.mem_insert, Finset.mem_singleton] at hymem
      rcases hymem with rfl | rfl | rfl <;> exact (hy (by simp [U6])).elim
    · rw [hN_t] at hymem; simp only [Finset.mem_insert, Finset.mem_singleton] at hymem
      rcases hymem with rfl | rfl | rfl
      · exact (hy (by simp [U6])).elim
      · exact (hy (by simp [U6])).elim
      · exact Or.inl ⟨rfl, rfl⟩
    · rw [hN_cm] at hymem; simp only [Finset.mem_insert, Finset.mem_singleton] at hymem
      rcases hymem with rfl | rfl | rfl
      · exact (hy (by simp [U6])).elim
      · exact (hy (by simp [U6])).elim
      · exact Or.inr ⟨rfl, rfl⟩
  have hHtT : H.Adj t T := (SimpleGraph.mem_neighborFinset H t T).mp (by rw [hN_t]; simp)
  have hHcmC : H.Adj cm C := (SimpleGraph.mem_neighborFinset H cm C).mp (by rw [hN_cm]; simp)
  have hHPu : H.Adj P u := (SimpleGraph.mem_neighborFinset H P u).mp (by rw [hN_P]; simp)
  have hHQu : H.Adj Q u := (SimpleGraph.mem_neighborFinset H Q u).mp (by rw [hN_Q]; simp)
  have hHPa : H.Adj P a := (SimpleGraph.mem_neighborFinset H P a).mp (by rw [hN_P]; simp)
  have hHQa : H.Adj Q a := (SimpleGraph.mem_neighborFinset H Q a).mp (by rw [hN_Q]; simp)
  have hHucm : H.Adj u cm := (SimpleGraph.mem_neighborFinset H u cm).mp (by rw [hN_u]; simp)
  have hHat : H.Adj a t := (SimpleGraph.mem_neighborFinset H a t).mp (by rw [hN_a]; simp)
  -- Degrees in R
  have hR_deg_T : R.degree T' = 2 := by
    have hdT : H.degree T = 3 :=
      hcubic T (fun h => hT_not (by simp [h])) (fun h => hT_not (by simp [h])) hlamT.symm
    have ht_mem : t ∈ H.neighborFinset T := (SimpleGraph.mem_neighborFinset H T t).mpr (H.symm.symm _ _ hHtT)
    have hbij : (R.neighborFinset T').card = (H.neighborFinset T \ {t}).card := by
      refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
      · intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        exact ⟨hw, fun h => w.2 (by rw [h]; simp [U6])⟩
      · intro w₁ _ w₂ _ heq; exact Subtype.ext heq
      · intro w hw
        rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_singleton] at hw
        have hw_not : w ∉ U6 := by
          intro hwin
          rcases hbdry6 w hwin T hT_not (H.symm.symm _ _ hw.1) with ⟨rfl, _⟩ | ⟨_, h2⟩
          · exact hw.2 rfl
          · exact hTC h2
        refine ⟨⟨w, hw_not⟩, (SimpleGraph.mem_neighborFinset R T' ⟨w, hw_not⟩).mpr hw.1, rfl⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hbij]
    have := Finset.card_sdiff_add_card_inter (H.neighborFinset T) {t}
    have hint : H.neighborFinset T ∩ {t} = {t} := by simp [ht_mem]
    rw [hint, Finset.card_singleton, SimpleGraph.card_neighborFinset_eq_degree, hdT] at this
    omega
  have hR_deg_C : R.degree C' = 2 := by
    have hdC : H.degree C = 3 :=
      hcubic C (fun h => hC_not (by simp [h])) (fun h => hC_not (by simp [h])) hlamC.symm
    have hcm_mem : cm ∈ H.neighborFinset C := (SimpleGraph.mem_neighborFinset H C cm).mpr (H.symm.symm _ _ hHcmC)
    have hbij : (R.neighborFinset C').card = (H.neighborFinset C \ {cm}).card := by
      refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
      · intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        exact ⟨hw, fun h => w.2 (by rw [h]; simp [U6])⟩
      · intro w₁ _ w₂ _ heq; exact Subtype.ext heq
      · intro w hw
        rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_singleton] at hw
        have hw_not : w ∉ U6 := by
          intro hwin
          rcases hbdry6 w hwin C hC_not (H.symm.symm _ _ hw.1) with ⟨_, h2⟩ | ⟨rfl, _⟩
          · exact hTC h2.symm
          · exact hw.2 rfl
        refine ⟨⟨w, hw_not⟩, (SimpleGraph.mem_neighborFinset R C' ⟨w, hw_not⟩).mpr hw.1, rfl⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hbij]
    have := Finset.card_sdiff_add_card_inter (H.neighborFinset C) {cm}
    have hint : H.neighborFinset C ∩ {cm} = {cm} := by simp [hcm_mem]
    rw [hint, Finset.card_singleton, SimpleGraph.card_neighborFinset_eq_degree, hdC] at this
    omega
  have hR_deg_other : ∀ x : VR, x ≠ T' → x ≠ C' → R.degree x = H.degree x.1 := by
    intro x hxT hxC
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
    · intro w hw; rw [SimpleGraph.mem_neighborFinset] at hw ⊢; exact hw
    · intro w₁ _ w₂ _ heq; exact Subtype.ext heq
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      have hw_not : w ∉ U6 := by
        intro hwin
        rcases hbdry6 w hwin x.1 x.2 (H.symm.symm _ _ hw) with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact hxT (Subtype.ext h2)
        · exact hxC (Subtype.ext h2)
      exact ⟨⟨w, hw_not⟩, (SimpleGraph.mem_neighborFinset R x ⟨w, hw_not⟩).mpr hw, rfl⟩
  have hR_deg_lam : R.degree lam' = 2 := by
    rw [hR_deg_other lam' (fun h => hlamT (congrArg Subtype.val h))
      (fun h => hlamC (congrArg Subtype.val h)), hdeg_lam]
  have hR_deg_23 : ∀ x : VR, R.degree x = 2 ∨ R.degree x = 3 := by
    intro x
    by_cases h1 : x = T'
    · subst h1; exact Or.inl hR_deg_T
    · by_cases h2 : x = C'
      · subst h2; exact Or.inl hR_deg_C
      · rw [hR_deg_other x h1 h2]
        by_cases h3 : x.1 = lam
        · rw [h3]; exact Or.inl hdeg_lam
        · exact Or.inr (hcubic x.1 (fun h => x.2 (by simp [U6, h]))
            (fun h => x.2 (by simp [U6, h])) h3)
  have hR_deg2_iff : ∀ x : VR, R.degree x = 2 ↔ x = T' ∨ x = C' ∨ x = lam' := by
    intro x
    constructor
    · intro hx
      by_contra hno
      push Not at hno
      rw [hR_deg_other x hno.1 hno.2.1] at hx
      have h3 := hcubic x.1 (fun h => x.2 (by simp [U6, h]))
        (fun h => x.2 (by simp [U6, h])) (fun h => hno.2.2 (Subtype.ext h))
      omega
    · rintro (rfl | rfl | rfl)
      · exact hR_deg_T
      · exact hR_deg_C
      · exact hR_deg_lam
  have hR_tf : R.CliqueFree 3 := by
    intro s ⟨hscl, hscard⟩
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hscard
    exact not_adj_of_cliqueFree_three htf
      (hscl (by simp) (by simp) hxy) (hscl (by simp) (by simp) hyz) (hscl (by simp) (by simp) hxz)
  -- Pick a maximum cut d of R
  obtain ⟨d, hd⟩ := exists_isMaxCut R
  let FR := crossingGraph R d
  let NR := noncrossingGraph R d
  have hFR_conn : FR.Connected := (maxCut_connected_iff hd).mp hRconn
  -- Every vertex has crossing degree ≥ 2 in FR
  have hFR_min : ∀ x : VR, 2 ≤ FR.degree x := by
    intro x
    rcases hR_deg_23 x with hx2 | hx3
    · have hbasic := (maxCut_basic_degree hd x).2.2 hx2
      have hsum := degree_crossing_add_noncrossing R d x
      simp only [Finset.mem_insert, Finset.mem_singleton] at hbasic
      rcases hbasic.1 with h1 | h2
      · exfalso
        rcases (hR_deg2_iff x).mp hx2 with hxT | hxC | hxlam
        · rw [hxT] at h1 hsum hx2
          have hloss0 : (∑ v ∈ ({T'} : Finset VR), switchSlack R d v) -
              2 * (edgeCountIn FR {T'} : ℤ) + 2 * (edgeCountIn NR {T'} : ℤ) = 0 := by
            simp only [Finset.sum_singleton, edgeCountIn_singleton, Nat.cast_zero, mul_zero,
              sub_zero, add_zero, switchSlack]
            omega
          have hd' : IsMaxCut R (switchCut d {T'}) := isMaxCut_switchCut_of_loss_eq_zero hd hloss0
          have hsep1 : d T' ≠ d C' := hRsep d hd
          have hsep2 : switchCut d {T'} T' ≠ switchCut d {T'} C' := hRsep (switchCut d {T'}) hd'
          have hCT : C' ≠ T' := hT'_ne_C'.symm
          simp only [switchCut, Finset.mem_singleton, ↓reduceIte, hCT] at hsep2
          exact hsep2 (bool_not_eq_of_ne hsep1)
        · rw [hxC] at h1 hsum hx2
          have hloss0 : (∑ v ∈ ({C'} : Finset VR), switchSlack R d v) -
              2 * (edgeCountIn FR {C'} : ℤ) + 2 * (edgeCountIn NR {C'} : ℤ) = 0 := by
            simp only [Finset.sum_singleton, edgeCountIn_singleton, Nat.cast_zero, mul_zero,
              sub_zero, add_zero, switchSlack]
            omega
          have hd' : IsMaxCut R (switchCut d {C'}) := isMaxCut_switchCut_of_loss_eq_zero hd hloss0
          have hsep1 : d T' ≠ d C' := hRsep d hd
          have hsep2 : switchCut d {C'} T' ≠ switchCut d {C'} C' := hRsep (switchCut d {C'}) hd'
          simp only [switchCut, Finset.mem_singleton, ↓reduceIte, hT'_ne_C'] at hsep2
          exact hsep2 (bool_not_eq_of_ne hsep1.symm).symm
        · rw [hxlam] at h1
          obtain ⟨g, hgmax, hgR⟩ := hRext d hd
          have hdeg_lam_eq : (crossingGraph H g).degree lam = FR.degree lam' := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
            refine Finset.card_bij (fun w hw => ⟨w, ?_⟩) ?_ ?_ ?_
            · rw [SimpleGraph.mem_neighborFinset] at hw
              intro hwin
              rcases hbdry6 w hwin lam hlam_not (H.symm.symm _ _ hw.1) with ⟨_, h2⟩ | ⟨_, h2⟩
              · exact hlamT h2
              · exact hlamC h2
            · intro w hw
              rw [SimpleGraph.mem_neighborFinset] at hw ⊢
              refine ⟨hw.1, ?_⟩
              have h1' := hgR lam'
              have h2' := hgR ⟨w, by
                intro hwin
                rcases hbdry6 w hwin lam hlam_not (H.symm.symm _ _ hw.1) with ⟨_, h2⟩ | ⟨_, h2⟩
                · exact hlamT h2
                · exact hlamC h2⟩
              dsimp at h1' h2'
              rw [← h1', ← h2']
              exact hw.2
            · intro w₁ _ w₂ _ heq
              exact congrArg Subtype.val heq
            · intro w hw
              rw [SimpleGraph.mem_neighborFinset] at hw
              refine ⟨w.1, ?_, Subtype.ext rfl⟩
              rw [SimpleGraph.mem_neighborFinset]
              refine ⟨hw.1, ?_⟩
              rw [hgR lam', hgR w]
              exact hw.2
          have hge2 := hnoleaf g hgmax lam
          dsimp only [FR] at hdeg_lam_eq
          omega
      · dsimp only [FR]; omega
    · have hbasic := (maxCut_basic_degree hd x).2.1 hx3
      simp only [Finset.mem_insert, Finset.mem_singleton] at hbasic
      dsimp only [FR]
      rcases hbasic.1 with h | h <;> omega
  have hFR_high : ∃ v : VR, 3 ≤ FR.degree v :=
    exists_high_of_bipartite_odd (fun u v h => crossingGraph_bipartite R d h) hFR_min (by omega)
  -- Every low triple of FR hits {lam', T'}
  have hFR_hit : ∀ x y z : VR, x ≠ z → FR.Adj x y → FR.Adj y z →
      FR.degree x = 2 → FR.degree y = 2 → FR.degree z = 2 →
      x ∈ ({lam', T'} : Finset VR) ∨ y ∈ ({lam', T'} : Finset VR) ∨ z ∈ ({lam', T'} : Finset VR) := by
    intro x y z hxz hxy hyz hdx hdy hdz
    have htri := maxCut_low_triple_deg2_count hR_tf hR_deg_23 hd hxz hxy hyz hdx hdy hdz
    set U : Finset VR := {x, y, z}
    set M := U.filter (fun v => R.degree v = 2)
    by_contra hno
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hno
    have hlam_notU : lam' ∉ U := by
      simp only [U, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨Ne.symm hno.1.1, Ne.symm hno.2.1.1, Ne.symm hno.2.2.1⟩
    have hT_notU : T' ∉ U := by
      simp only [U, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨Ne.symm hno.1.2, Ne.symm hno.2.1.2, Ne.symm hno.2.2.2⟩
    have hM_sub : M ⊆ {C'} := by
      intro v hv
      rw [Finset.mem_filter] at hv
      rw [Finset.mem_singleton]
      rcases (hR_deg2_iff v).mp hv.2 with rfl | rfl | rfl
      · exact (hT_notU hv.1).elim
      · rfl
      · exact (hlam_notU hv.1).elim
    have hM_le : M.card ≤ 1 := (Finset.card_le_card hM_sub).trans (by simp)
    have hM_ge1 : 1 ≤ M.card := htri.1
    have hM_eq1 : M.card = 1 := le_antisymm hM_le hM_ge1
    have hM_eq : M = {C'} := Finset.eq_of_subset_of_card_le hM_sub (by simp [hM_eq1])
    have hC_inU : C' ∈ U := (Finset.mem_filter.mp (hM_eq.symm ▸ Finset.mem_singleton_self C')).1
    have hd' : IsMaxCut R (switchCut d U) := htri.2 hM_eq1
    have hsep1 : d T' ≠ d C' := hRsep d hd
    have hsep2 : switchCut d U T' ≠ switchCut d U C' := hRsep (switchCut d U) hd'
    simp only [switchCut, hT_notU, hC_inU, ↓reduceIte] at hsep2
    exact hsep2 (bool_not_eq_of_ne hsep1.symm).symm
  have hFR_hit_C : ∀ x y z : VR, x ≠ z → FR.Adj x y → FR.Adj y z →
      FR.degree x = 2 → FR.degree y = 2 → FR.degree z = 2 →
      x ∈ ({lam', C'} : Finset VR) ∨ y ∈ ({lam', C'} : Finset VR) ∨ z ∈ ({lam', C'} : Finset VR) := by
    intro x y z hxz hxy hyz hdx hdy hdz
    have htri := maxCut_low_triple_deg2_count hR_tf hR_deg_23 hd hxz hxy hyz hdx hdy hdz
    set U : Finset VR := {x, y, z}
    set M := U.filter (fun v => R.degree v = 2)
    by_contra hno
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hno
    have hlam_notU : lam' ∉ U := by
      simp only [U, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨Ne.symm hno.1.1, Ne.symm hno.2.1.1, Ne.symm hno.2.2.1⟩
    have hC_notU : C' ∉ U := by
      simp only [U, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨Ne.symm hno.1.2, Ne.symm hno.2.1.2, Ne.symm hno.2.2.2⟩
    have hM_sub : M ⊆ {T'} := by
      intro v hv
      rw [Finset.mem_filter] at hv
      rw [Finset.mem_singleton]
      rcases (hR_deg2_iff v).mp hv.2 with rfl | rfl | rfl
      · rfl
      · exact (hC_notU hv.1).elim
      · exact (hlam_notU hv.1).elim
    have hM_le : M.card ≤ 1 := (Finset.card_le_card hM_sub).trans (by simp)
    have hM_ge1 : 1 ≤ M.card := htri.1
    have hM_eq1 : M.card = 1 := le_antisymm hM_le hM_ge1
    have hM_eq : M = {T'} := Finset.eq_of_subset_of_card_le hM_sub (by simp [hM_eq1])
    have hT_inU : T' ∈ U := (Finset.mem_filter.mp (hM_eq.symm ▸ Finset.mem_singleton_self T')).1
    have hd' : IsMaxCut R (switchCut d U) := htri.2 hM_eq1
    have hsep1 : d T' ≠ d C' := hRsep d hd
    have hsep2 : switchCut d U T' ≠ switchCut d U C' := hRsep (switchCut d U) hd'
    simp only [switchCut, hT_inU, hC_notU, ↓reduceIte] at hsep2
    exact hsep2 (bool_not_eq_of_ne hsep1)
  have hFR_atMostOne : ∀ C₁ C₂ : (lowSubgraph FR).ConnectedComponent,
      4 ≤ (lowCompVerts FR C₁).card → 4 ≤ (lowCompVerts FR C₂).card → C₁ = C₂ := by
    have hno_lam_quad : ∀ x y z w : VR,
        x ≠ z → w ≠ x → w ≠ y → w ≠ z →
        y = lam' →
        FR.Adj x y → FR.Adj y z → FR.Adj z w →
        FR.degree x = 2 → FR.degree y = 2 → FR.degree z = 2 → FR.degree w = 2 →
        x ≠ T' → x ≠ C' → z ≠ T' → z ≠ C' → w ≠ T' → w ≠ C' →
        False := by
      intro x y z w hxz hwx hwy hwz hylam hxy hyz hzw hdx hdy hdz hdw hxT hxC hzT hzC hwT hwC
      have htri := maxCut_low_triple_deg2_count hR_tf hR_deg_23 hd hxz hxy hyz hdx hdy hdz
      set U : Finset VR := {x, y, z}
      set M := U.filter (fun v => R.degree v = 2)
      have hxlam : x ≠ lam' := hylam ▸ FR.ne_of_adj hxy
      have hzlam : z ≠ lam' := hylam ▸ (FR.ne_of_adj hyz).symm
      have hM_eq : M = {y} := by
        ext v
        simp only [M, U, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hvx | hvy | hvz, hv2⟩
          · rw [hvx] at hv2
            rcases (hR_deg2_iff x).mp hv2 with h | h | h
            · exact (hxT h).elim
            · exact (hxC h).elim
            · exact (hxlam h).elim
          · exact hvy
          · rw [hvz] at hv2
            rcases (hR_deg2_iff z).mp hv2 with h | h | h
            · exact (hzT h).elim
            · exact (hzC h).elim
            · exact (hzlam h).elim
        · rintro rfl
          exact ⟨Or.inr (Or.inl rfl), hylam ▸ hR_deg_lam⟩
      have hM_eq1 : M.card = 1 := by rw [hM_eq, Finset.card_singleton]
      have hd' : IsMaxCut R (switchCut d U) := htri.2 hM_eq1
      let d' := switchCut d U
      let FR' := crossingGraph R d'
      have hRy_nbr : R.neighborFinset y = {x, z} :=
        neighborFinset_eq_pair_of_deg_two (hylam ▸ hR_deg_lam) hxz (R.symm.symm _ _ hxy.1) hyz.1
      have hnot_Rwy : ¬ R.Adj w y := by
        intro hwy_adj
        have hmem : w ∈ ({x, z} : Finset VR) :=
          hRy_nbr ▸ (SimpleGraph.mem_neighborFinset R y w).mpr (R.symm.symm _ _ hwy_adj)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h
        · exact hwx h
        · exact hwz h
      have hdx_eq_dz : d x = d z := bool_eq_of_ne_ne hxy.2 hyz.2
      have hnot_dz_eq_dw : (!(d z)) = d w := bool_not_eq_of_ne hzw.2
      have hnot_dx_eq_dw : (!(d x)) = d w := hdx_eq_dz ▸ hnot_dz_eq_dw
      have hw_notU : w ∉ U := by
        simp only [U, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hwx, hwy, hwz⟩
      have hFR'_sub : FR'.neighborFinset w ⊆ FR.neighborFinset w \ {z} := by
        intro v hv
        rw [SimpleGraph.mem_neighborFinset] at hv
        rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        have hv_notU : v ∉ U := by
          intro hvin
          have hcol := hv.2
          simp only [d', switchCut, hw_notU, hvin, ↓reduceIte] at hcol
          simp only [U, Finset.mem_insert, Finset.mem_singleton] at hvin
          rcases hvin with rfl | rfl | rfl
          · exact hcol hnot_dx_eq_dw.symm
          · exact hnot_Rwy hv.1
          · exact hcol hnot_dz_eq_dw.symm
        have hvz : v ≠ z := fun h => hv_notU (by rw [h]; simp [U])
        have hcol : d w ≠ d v := by
          have := hv.2
          simpa [d', switchCut, hw_notU, hv_notU] using this
        exact ⟨⟨hv.1, hcol⟩, hvz⟩
      have hz_in_Fw : z ∈ FR.neighborFinset w :=
        (SimpleGraph.mem_neighborFinset FR w z).mpr (FR.symm.symm _ _ hzw)
      have hFR'_le1 : FR'.degree w ≤ 1 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have h1 := Finset.card_le_card hFR'_sub
        have h2 := Finset.card_sdiff_add_card_inter (FR.neighborFinset w) {z}
        have hint : FR.neighborFinset w ∩ {z} = {z} := by simp [hz_in_Fw]
        rw [hint, Finset.card_singleton, SimpleGraph.card_neighborFinset_eq_degree, hdw] at h2
        omega
      obtain ⟨g, hgmax, hgR⟩ := hRext d' hd'
      have hdeg_w_eq : (crossingGraph H g).degree w.1 = FR'.degree w := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
        have hw_nbr_not6 : ∀ v : V, H.Adj w.1 v → v ∉ U6 := by
          intro v hvw hvin
          rcases hbdry6 v hvin w.1 w.2 (H.symm.symm _ _ hvw) with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact hwT (Subtype.ext h2)
          · exact hwC (Subtype.ext h2)
        refine Finset.card_bij
          (fun v hv => ⟨v, hw_nbr_not6 v ((SimpleGraph.mem_neighborFinset _ _ _).mp hv).1⟩) ?_ ?_ ?_
        · intro v hv
          rw [SimpleGraph.mem_neighborFinset] at hv ⊢
          refine ⟨hv.1, ?_⟩
          have h1' : g w.1 = d' w := hgR w
          have h2' : g v = d' ⟨v, hw_nbr_not6 v hv.1⟩ := hgR ⟨v, hw_nbr_not6 v hv.1⟩
          rw [← h1', ← h2']
          exact hv.2
        · intro v₁ _ v₂ _ heq
          exact congrArg (Subtype.val : VR → V) heq
        · intro v hv
          rw [SimpleGraph.mem_neighborFinset] at hv
          refine ⟨v.1, ?_, Subtype.ext rfl⟩
          rw [SimpleGraph.mem_neighborFinset]
          refine ⟨hv.1, ?_⟩
          rw [hgR w, hgR v]
          exact hv.2
      have hge2 := hnoleaf g hgmax w.1
      omega
    have hno_lam_ge4 : ∀ C : (lowSubgraph FR).ConnectedComponent,
        4 ≤ (lowCompVerts FR C).card →
        T' ∉ lowCompVerts FR C → C' ∉ lowCompVerts FR C → False := by
      intro C hge4 hT_out hC_out
      obtain ⟨_, p, _, _, hp_inj, hp_mem, hp_adj, _, _, _, _, _⟩ :=
        lowComp_is_path hFR_conn hFR_min hFR_high C
      let i0 : Fin (lowCompVerts FR C).card := ⟨0, by omega⟩
      let i1 : Fin (lowCompVerts FR C).card := ⟨1, by omega⟩
      let i2 : Fin (lowCompVerts FR C).card := ⟨2, by omega⟩
      let i3 : Fin (lowCompVerts FR C).card := ⟨3, by omega⟩
      have hne_fin : ∀ {a b : Fin (lowCompVerts FR C).card}, a.1 ≠ b.1 → p a ≠ p b :=
        fun h heq => h (congrArg Fin.val (hp_inj heq))
      have h01 : FR.Adj (p i0) (p i1) := (hp_adj i0 i1).mpr (Or.inl rfl)
      have h12 : FR.Adj (p i1) (p i2) := (hp_adj i1 i2).mpr (Or.inl rfl)
      have h23 : FR.Adj (p i2) (p i3) := (hp_adj i2 i3).mpr (Or.inl rfl)
      have hm0 : p i0 ∈ lowCompVerts FR C := (hp_mem _).mpr ⟨i0, rfl⟩
      have hm1 : p i1 ∈ lowCompVerts FR C := (hp_mem _).mpr ⟨i1, rfl⟩
      have hm2 : p i2 ∈ lowCompVerts FR C := (hp_mem _).mpr ⟨i2, rfl⟩
      have hm3 : p i3 ∈ lowCompVerts FR C := (hp_mem _).mpr ⟨i3, rfl⟩
      have hd0 : FR.degree (p i0) = 2 := lowCompVerts_degree_eq_two hm0
      have hd1 : FR.degree (p i1) = 2 := lowCompVerts_degree_eq_two hm1
      have hd2 : FR.degree (p i2) = 2 := lowCompVerts_degree_eq_two hm2
      have hd3 : FR.degree (p i3) = 2 := lowCompVerts_degree_eq_two hm3
      have h0T : p i0 ≠ T' := fun h => hT_out (h ▸ hm0)
      have h1T : p i1 ≠ T' := fun h => hT_out (h ▸ hm1)
      have h2T : p i2 ≠ T' := fun h => hT_out (h ▸ hm2)
      have h3T : p i3 ≠ T' := fun h => hT_out (h ▸ hm3)
      have h0C : p i0 ≠ C' := fun h => hC_out (h ▸ hm0)
      have h2C : p i2 ≠ C' := fun h => hC_out (h ▸ hm2)
      have h3C : p i3 ≠ C' := fun h => hC_out (h ▸ hm3)
      have h1C : p i1 ≠ C' := fun h => hC_out (h ▸ hm1)
      have hhit1 := hFR_hit (p i0) (p i1) (p i2) (hne_fin (by decide : (0 : ℕ) ≠ 2)) h01 h12 hd0 hd1 hd2
      have hhit2 := hFR_hit (p i1) (p i2) (p i3) (hne_fin (by decide : (1 : ℕ) ≠ 3)) h12 h23 hd1 hd2 hd3
      simp only [Finset.mem_insert, Finset.mem_singleton, h0T, h1T, h2T, h3T, or_false] at hhit1 hhit2
      rcases hhit1 with h0l | h1l | h2l
      · rcases hhit2 with h1l | h2l | h3l
        · exact hne_fin (by decide : (0 : ℕ) ≠ 1) (h0l.trans h1l.symm)
        · exact hne_fin (by decide : (0 : ℕ) ≠ 2) (h0l.trans h2l.symm)
        · exact hne_fin (by decide : (0 : ℕ) ≠ 3) (h0l.trans h3l.symm)
      · exact hno_lam_quad (p i0) (p i1) (p i2) (p i3)
          (hne_fin (by decide : (0 : ℕ) ≠ 2)) (hne_fin (by decide : (3 : ℕ) ≠ 0))
          (hne_fin (by decide : (3 : ℕ) ≠ 1)) (hne_fin (by decide : (3 : ℕ) ≠ 2))
          h1l h01 h12 h23 hd0 hd1 hd2 hd3 h0T h0C h2T h2C h3T h3C
      · exact hno_lam_quad (p i3) (p i2) (p i1) (p i0)
          (hne_fin (by decide : (3 : ℕ) ≠ 1)) (hne_fin (by decide : (0 : ℕ) ≠ 3))
          (hne_fin (by decide : (0 : ℕ) ≠ 2)) (hne_fin (by decide : (0 : ℕ) ≠ 1))
          h2l (FR.symm.symm _ _ h23) (FR.symm.symm _ _ h12) (FR.symm.symm _ _ h01)
          hd3 hd2 hd1 hd0 h3T h3C h1T h1C h0T h0C
    have hcomp_hit : ∀ C : (lowSubgraph FR).ConnectedComponent,
        4 ≤ (lowCompVerts FR C).card →
        lam' ∈ lowCompVerts FR C ∨ (T' ∈ lowCompVerts FR C ∧ C' ∈ lowCompVerts FR C) := by
      intro C hge4
      obtain ⟨_, p, _, _, hp_inj, hp_mem, hp_adj, _, _, _, _, _⟩ :=
        lowComp_is_path hFR_conn hFR_min hFR_high C
      let i0 : Fin (lowCompVerts FR C).card := ⟨0, by omega⟩
      let i1 : Fin (lowCompVerts FR C).card := ⟨1, by omega⟩
      let i2 : Fin (lowCompVerts FR C).card := ⟨2, by omega⟩
      have h02 : p i0 ≠ p i2 := fun h => by
        have := congrArg Fin.val (hp_inj h); simp [i0, i2] at this
      have h01 : FR.Adj (p i0) (p i1) := (hp_adj i0 i1).mpr (Or.inl rfl)
      have h12 : FR.Adj (p i1) (p i2) := (hp_adj i1 i2).mpr (Or.inl rfl)
      have hm0 : p i0 ∈ lowCompVerts FR C := (hp_mem _).mpr ⟨i0, rfl⟩
      have hm1 : p i1 ∈ lowCompVerts FR C := (hp_mem _).mpr ⟨i1, rfl⟩
      have hm2 : p i2 ∈ lowCompVerts FR C := (hp_mem _).mpr ⟨i2, rfl⟩
      have hd0 : FR.degree (p i0) = 2 := lowCompVerts_degree_eq_two hm0
      have hd1 : FR.degree (p i1) = 2 := lowCompVerts_degree_eq_two hm1
      have hd2 : FR.degree (p i2) = 2 := lowCompVerts_degree_eq_two hm2
      by_cases hlam : lam' ∈ lowCompVerts FR C
      · exact Or.inl hlam
      · refine Or.inr ⟨?_, ?_⟩
        · rcases hFR_hit (p i0) (p i1) (p i2) h02 h01 h12 hd0 hd1 hd2 with h | h | h <;>
            simp only [Finset.mem_insert, Finset.mem_singleton] at h
          · rcases h with h | h
            · exact (hlam (h ▸ hm0)).elim
            · exact h ▸ hm0
          · rcases h with h | h
            · exact (hlam (h ▸ hm1)).elim
            · exact h ▸ hm1
          · rcases h with h | h
            · exact (hlam (h ▸ hm2)).elim
            · exact h ▸ hm2
        · rcases hFR_hit_C (p i0) (p i1) (p i2) h02 h01 h12 hd0 hd1 hd2 with h | h | h <;>
            simp only [Finset.mem_insert, Finset.mem_singleton] at h
          · rcases h with h | h
            · exact (hlam (h ▸ hm0)).elim
            · exact h ▸ hm0
          · rcases h with h | h
            · exact (hlam (h ▸ hm1)).elim
            · exact h ▸ hm1
          · rcases h with h | h
            · exact (hlam (h ▸ hm2)).elim
            · exact h ▸ hm2
    intro C₁ C₂ h1 h2
    by_contra hne
    have hdisj : ∀ v, v ∈ lowCompVerts FR C₁ → v ∈ lowCompVerts FR C₂ → False := by
      intro v hv1 hv2
      obtain ⟨_, hc1⟩ := (mem_lowCompVerts FR C₁ v).mp hv1
      obtain ⟨_, hc2⟩ := (mem_lowCompVerts FR C₂ v).mp hv2
      exact hne (hc1.symm.trans hc2)
    rcases hcomp_hit C₁ h1 with hlam1 | ⟨hT1, hC1⟩
    · rcases hcomp_hit C₂ h2 with hlam2 | ⟨hT2, hC2⟩
      · exact hdisj lam' hlam1 hlam2
      · exact hno_lam_ge4 C₁ h1 (fun h => hdisj T' h hT2) (fun h => hdisj C' h hC2)
    · rcases hcomp_hit C₂ h2 with hlam2 | ⟨hT2, _⟩
      · exact hno_lam_ge4 C₂ h2 (fun h => hdisj T' hT1 h) (fun h => hdisj C' hC1 h)
      · exact hdisj T' hT1 hT2
  have hhy_cnt : hyChargedCount FR ≤ 2 :=
    (hyChargedCount_le_card_hitting hFR_conn hFR_min hFR_high {lam', T'} hFR_hit).trans
      Finset.card_le_two
  have hHY_bd := hy_of_fin hHY FR hFR_conn hFR_min hFR_high hFR_atMostOne
  have hgt_le : totalDominationNumber FR ≤ 2 * r + 1 := by omega
  obtain ⟨D, hDcard, hDtds⟩ := exists_totalDominationNumber_card_eq (hasNoIsolated_of_two_le_degree hFR_min)
  have hD_le : D.card ≤ 2 * r + 1 := by omega
  -- Pick smaller color class S_R of D of size ≤ r
  let Dt := D.filter (fun v => d v = true)
  let Df := D.filter (fun v => d v = false)
  have hDsum : Dt.card + Df.card = D.card := by
    have hdisj : Disjoint Dt Df := by
      rw [Finset.disjoint_left]; intro v h1 h2
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      rw [h1'] at h2'
      exact Bool.noConfusion h2'
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext v; simp only [Finset.mem_union, Finset.mem_filter, Dt, Df]
    cases d v <;> simp
  have hex_half : ∃ b : Bool, (D.filter (fun v => d v = b)).card ≤ r := by
    by_cases h : Dt.card ≤ r
    · exact ⟨true, h⟩
    · have hDf : Df.card ≤ r := by omega
      exact ⟨false, hDf⟩
  obtain ⟨b, hb_card⟩ := hex_half
  let SR := D.filter (fun v => d v = b)
  let S0 : Finset V := SR.image Subtype.val
  have hS0_card : S0.card ≤ r := (Finset.card_image_of_injective SR Subtype.val_injective).symm ▸ hb_card
  have hSR_cov : ∀ v : VR, d v ≠ b → ∃ s ∈ S0, H.Adj s v.1 := by
    intro v hdv
    obtain ⟨w, hwD, hwv⟩ := hDtds v
    have hdw : d w = b := bool_eq_of_ne_ne hwv.2 hdv
    exact ⟨w.1, Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hwD, hdw⟩, rfl⟩, hwv.1⟩
  have hR_sub : ∀ x : VR, R.degree x ≤ 3 := fun x => by rcases hR_deg_23 x with h | h <;> omega
  have hsep_TC : d T' ≠ d C' := hRsep d hd
  by_cases hTb : d T' ≠ b
  · -- S0 covers T; add u (covers u, P, Q, cm, leaving at most isolated edge a - t)
    let SH : Finset V := insert u S0
    have hSH_card : SH.card ≤ k - 1 := by
      dsimp only [SH]
      have := Finset.card_insert_le u S0
      omega
    have hSH_iso : IsK12IsolatingSet H SH := by
      obtain ⟨sT, hsT, hHsTT⟩ := hSR_cov T' hTb
      have hres_info : ∀ v : V, (v ∉ SH ∧ ∀ s ∈ SH, ¬ H.Adj s v) →
          v ≠ P ∧ v ≠ Q ∧ v ≠ u ∧ v ≠ cm ∧ v ≠ T ∧
          (∀ hv : v ∉ U6, d ⟨v, hv⟩ = b) := by
        intro v ⟨hv1, hv2⟩
        refine ⟨fun h => hv2 u (Finset.mem_insert_self u S0) (h ▸ H.symm.symm _ _ hHPu),
          fun h => hv2 u (Finset.mem_insert_self u S0) (h ▸ H.symm.symm _ _ hHQu),
          fun h => hv1 (h ▸ Finset.mem_insert_self u S0),
          fun h => hv2 u (Finset.mem_insert_self u S0) (h ▸ hHucm),
          fun h => hv2 sT (Finset.mem_insert_of_mem hsT) (h ▸ hHsTT),
          fun hv => ?_⟩
        by_contra hne
        obtain ⟨s, hs, hHsv⟩ := hSR_cov ⟨v, hv⟩ hne
        exact hv2 s (Finset.mem_insert_of_mem hs) hHsv
      intro x hx y z hy hz hxy hxz
      obtain ⟨hxP, hxQ, hxu, hxcm, hxT, hxd⟩ := hres_info x hx
      obtain ⟨hyP, hyQ, hyu, hycm, hyT, hyd⟩ := hres_info y hy
      obtain ⟨hzP, hzQ, hzu, hzcm, hzT, hzd⟩ := hres_info z hz
      by_cases hxa : x = a
      · rw [hxa] at hxy hxz
        have hy_eq : y = t := by
          have hmem : y ∈ ({P, Q, t} : Finset V) := hN_a ▸ (SimpleGraph.mem_neighborFinset H a y).mpr hxy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl
          · exact (hyP rfl).elim
          · exact (hyQ rfl).elim
          · rfl
        have hz_eq : z = t := by
          have hmem : z ∈ ({P, Q, t} : Finset V) := hN_a ▸ (SimpleGraph.mem_neighborFinset H a z).mpr hxz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl
          · exact (hzP rfl).elim
          · exact (hzQ rfl).elim
          · rfl
        exact hy_eq.trans hz_eq.symm
      · by_cases hxt : x = t
        · rw [hxt] at hxy hxz
          have hy_eq : y = a := by
            have hmem : y ∈ ({a, cm, T} : Finset V) := hN_t ▸ (SimpleGraph.mem_neighborFinset H t y).mpr hxy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with rfl | rfl | rfl
            · rfl
            · exact (hycm rfl).elim
            · exact (hyT rfl).elim
          have hz_eq : z = a := by
            have hmem : z ∈ ({a, cm, T} : Finset V) := hN_t ▸ (SimpleGraph.mem_neighborFinset H t z).mpr hxz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with rfl | rfl | rfl
            · rfl
            · exact (hzcm rfl).elim
            · exact (hzT rfl).elim
          exact hy_eq.trans hz_eq.symm
        · have hx6 : x ∉ U6 := by simp [U6, hxP, hxQ, hxu, hxa, hxt, hxcm]
          have hy6 : y ∉ U6 := by
            intro hyin
            rcases hbdry6 y hyin x hx6 (H.symm.symm _ _ hxy) with ⟨_, h2⟩ | ⟨rfl, _⟩
            · exact hxT h2
            · exact hycm rfl
          have hz6 : z ∉ U6 := by
            intro hzin
            rcases hbdry6 z hzin x hx6 (H.symm.symm _ _ hxz) with ⟨_, h2⟩ | ⟨rfl, _⟩
            · exact hxT h2
            · exact hzcm rfl
          have heq := maxCut_noncrossing_matching hR_sub hd
            (u := ⟨x, hx6⟩) (x := ⟨y, hy6⟩) (y := ⟨z, hz6⟩)
            ⟨hxy, (hxd hx6).trans (hyd hy6).symm⟩
            ⟨hxz, (hxd hx6).trans (hzd hz6).symm⟩
          exact congrArg Subtype.val heq
    exact (k12IsolationNumber_le hSH_iso).trans hSH_card
  · -- d T' = b, so d C' ≠ b; S0 covers C; add a (covers a, P, Q, t, leaving at most u - cm)
    have hCb : d C' ≠ b := by
      have hTeq : d T' = b := not_not.mp hTb
      rw [← hTeq]
      exact hsep_TC.symm
    let SH : Finset V := insert a S0
    have hSH_card : SH.card ≤ k - 1 := by
      dsimp only [SH]
      have := Finset.card_insert_le a S0
      omega
    have hSH_iso : IsK12IsolatingSet H SH := by
      obtain ⟨sC, hsC, hHsCC⟩ := hSR_cov C' hCb
      have hres_info : ∀ v : V, (v ∉ SH ∧ ∀ s ∈ SH, ¬ H.Adj s v) →
          v ≠ P ∧ v ≠ Q ∧ v ≠ a ∧ v ≠ t ∧ v ≠ C ∧
          (∀ hv : v ∉ U6, d ⟨v, hv⟩ = b) := by
        intro v ⟨hv1, hv2⟩
        refine ⟨fun h => hv2 a (Finset.mem_insert_self a S0) (h ▸ H.symm.symm _ _ hHPa),
          fun h => hv2 a (Finset.mem_insert_self a S0) (h ▸ H.symm.symm _ _ hHQa),
          fun h => hv1 (h ▸ Finset.mem_insert_self a S0),
          fun h => hv2 a (Finset.mem_insert_self a S0) (h ▸ hHat),
          fun h => hv2 sC (Finset.mem_insert_of_mem hsC) (h ▸ hHsCC),
          fun hv => ?_⟩
        by_contra hne
        obtain ⟨s, hs, hHsv⟩ := hSR_cov ⟨v, hv⟩ hne
        exact hv2 s (Finset.mem_insert_of_mem hs) hHsv
      intro x hx y z hy hz hxy hxz
      obtain ⟨hxP, hxQ, hxa, hxt, hxC, hxd⟩ := hres_info x hx
      obtain ⟨hyP, hyQ, hya, hyt, hyC, hyd⟩ := hres_info y hy
      obtain ⟨hzP, hzQ, hza, hzt, hzC, hzd⟩ := hres_info z hz
      by_cases hxu : x = u
      · rw [hxu] at hxy hxz
        have hy_eq : y = cm := by
          have hmem : y ∈ ({P, Q, cm} : Finset V) := hN_u ▸ (SimpleGraph.mem_neighborFinset H u y).mpr hxy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl
          · exact (hyP rfl).elim
          · exact (hyQ rfl).elim
          · rfl
        have hz_eq : z = cm := by
          have hmem : z ∈ ({P, Q, cm} : Finset V) := hN_u ▸ (SimpleGraph.mem_neighborFinset H u z).mpr hxz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl
          · exact (hzP rfl).elim
          · exact (hzQ rfl).elim
          · rfl
        exact hy_eq.trans hz_eq.symm
      · by_cases hxcm : x = cm
        · rw [hxcm] at hxy hxz
          have hy_eq : y = u := by
            have hmem : y ∈ ({u, t, C} : Finset V) := hN_cm ▸ (SimpleGraph.mem_neighborFinset H cm y).mpr hxy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with rfl | rfl | rfl
            · rfl
            · exact (hyt rfl).elim
            · exact (hyC rfl).elim
          have hz_eq : z = u := by
            have hmem : z ∈ ({u, t, C} : Finset V) := hN_cm ▸ (SimpleGraph.mem_neighborFinset H cm z).mpr hxz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with rfl | rfl | rfl
            · rfl
            · exact (hzt rfl).elim
            · exact (hzC rfl).elim
          exact hy_eq.trans hz_eq.symm
        · have hx6 : x ∉ U6 := by simp [U6, hxP, hxQ, hxu, hxa, hxt, hxcm]
          have hy6 : y ∉ U6 := by
            intro hyin
            rcases hbdry6 y hyin x hx6 (H.symm.symm _ _ hxy) with ⟨rfl, _⟩ | ⟨_, h2⟩
            · exact hyt rfl
            · exact hxC h2
          have hz6 : z ∉ U6 := by
            intro hzin
            rcases hbdry6 z hzin x hx6 (H.symm.symm _ _ hxz) with ⟨rfl, _⟩ | ⟨_, h2⟩
            · exact hzt rfl
            · exact hxC h2
          have heq := maxCut_noncrossing_matching hR_sub hd
            (u := ⟨x, hx6⟩) (x := ⟨y, hy6⟩) (y := ⟨z, hz6⟩)
            ⟨hxy, (hxd hx6).trans (hyd hy6).symm⟩
            ⟨hxz, (hxd hx6).trans (hzd hz6).symm⟩
          exact congrArg Subtype.val heq
    exact (k12IsolationNumber_le hSH_iso).trans hSH_card

end Subcase2a

/-! ## 5. Subcase 2b: `λ ∈ {T, C}` (Symmetric Formulation with `T = λ`) -/

section Subcase2b

/-- Cut-size decomposition when deleting a degree-1 vertex `T'` with sole neighbor `D'` from `R`. -/
private lemma cutSize_R_eq_cutSize_R'_add {W : Type*} [Fintype W] [DecidableEq W]
    (R : SimpleGraph W) [DecidableRel R.Adj]
    (T' D' : W) (hNT : R.neighborFinset T' = {D'}) (d : W → Bool) :
    let R' : SimpleGraph {v : W // v ≠ T'} := R.induce {v : W | v ≠ T'}
    cutSize R d = cutSize R' (fun v => d v.1) + if d T' ≠ d D' then 1 else 0 := by
  intro R'
  let F := crossingGraph R d
  let E_in := F.edgeFinset.filter (fun e => T' ∉ e)
  let E_out := F.edgeFinset.filter (fun e => T' ∈ e)
  have hpart : F.edgeFinset.card = E_in.card + E_out.card := by
    have hdisj : Disjoint E_in E_out := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter, E_in, E_out]
    by_cases h : T' ∈ e <;> simp [h]
  have hEin : E_in.card = cutSize R' (fun v => d v.1) := by
    unfold cutSize
    symm
    refine Finset.card_bij (fun e _ => e.map Subtype.val) ?_ ?_ ?_
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
      induction e using Sym2.ind with
      | _ x y =>
        rw [SimpleGraph.mem_edgeSet] at he
        refine ⟨he, ?_⟩
        rw [Sym2.map_mk, Sym2.mem_iff, not_or]
        exact ⟨x.2.symm, y.2.symm⟩
    · intro e₁ _ e₂ _ heq
      exact Sym2.map.injective Subtype.val_injective heq
    · intro e he
      rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
      obtain ⟨hadj, hnot⟩ := he
      induction e using Sym2.ind with
      | _ x y =>
        rw [SimpleGraph.mem_edgeSet] at hadj
        rw [Sym2.mem_iff, not_or] at hnot
        refine ⟨s(⟨x, Ne.symm hnot.1⟩, ⟨y, Ne.symm hnot.2⟩), ?_, rfl⟩
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        exact hadj
  have hRTD : R.Adj T' D' := (SimpleGraph.mem_neighborFinset R T' D').mp (by rw [hNT]; simp)
  have hEout : E_out.card = if d T' ≠ d D' then 1 else 0 := by
    by_cases hcol : d T' ≠ d D'
    · rw [if_pos hcol]
      have heq : E_out = {s(T', D')} := by
        ext e
        simp only [E_out, Finset.mem_filter, SimpleGraph.mem_edgeFinset, Finset.mem_singleton]
        constructor
        · rintro ⟨heF, hTe⟩
          induction e using Sym2.ind with
          | _ x y =>
            rw [SimpleGraph.mem_edgeSet] at heF
            rw [Sym2.mem_iff] at hTe
            rcases hTe with hTx | hTy
            · rw [← hTx] at heF ⊢
              have hy : y = D' := by
                have := (SimpleGraph.mem_neighborFinset R T' y).mpr heF.1
                rw [hNT, Finset.mem_singleton] at this; exact this
              rw [hy]
            · rw [← hTy] at heF ⊢
              have hx : x = D' := by
                have := (SimpleGraph.mem_neighborFinset R T' x).mpr (R.symm.symm _ _ heF.1)
                rw [hNT, Finset.mem_singleton] at this; exact this
              rw [hx, Sym2.eq_swap]
        · rintro rfl
          exact ⟨⟨hRTD, hcol⟩, Sym2.mem_mk_left _ _⟩
      rw [heq, Finset.card_singleton]
    · rw [if_neg hcol]
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e he
      rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
      obtain ⟨heF, hTe⟩ := he
      induction e using Sym2.ind with
      | _ x y =>
        rw [SimpleGraph.mem_edgeSet] at heF
        rw [Sym2.mem_iff] at hTe
        rcases hTe with hTx | hTy
        · rw [← hTx] at heF
          have hy : y = D' := by
            have := (SimpleGraph.mem_neighborFinset R T' y).mpr heF.1
            rw [hNT, Finset.mem_singleton] at this; exact this
          exact hcol (hy ▸ heF.2)
        · rw [← hTy] at heF
          have hx : x = D' := by
            have := (SimpleGraph.mem_neighborFinset R T' x).mpr (R.symm.symm _ _ heF.1)
            rw [hNT, Finset.mem_singleton] at this; exact this
          exact hcol (hx ▸ heF.2.symm)
  change F.edgeFinset.card = _
  rw [hpart, hEin, hEout]

private lemma endport_pendant_case2b_symm
    (hHY : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      H.Connected → (∀ v : Fin n, 2 ≤ H.degree v) → (∃ v : Fin n, 3 ≤ H.degree v) →
      (∀ C₁ C₂ : (lowSubgraph H).ConnectedComponent,
        4 ≤ (lowCompVerts H C₁).card → 4 ≤ (lowCompVerts H C₂).card → C₁ = C₂) →
      2 * totalDominationNumber H ≤ n + hyChargedCount H)
    (hOnePole : ∀ (n : ℕ) (A : SimpleGraph (Fin n)) [DecidableRel A.Adj],
      A.Connected → A.CliqueFree 3 → ∀ r : Fin n, A.degree r = 2 →
      (∀ x : Fin n, x ≠ r → A.degree x = 3) → k12IsolationNumber A ≤ n / 4)
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (htf : H.CliqueFree 3)
    (k : ℕ) (hk3 : 3 ≤ k) (hcard : Fintype.card V = 4 * k - 1)
    (P Q u₁ a₁ t₁ cm₁ T₁ C₁ : V)
    (hPQ : P ≠ Q) (hPu : P ≠ u₁) (hPa : P ≠ a₁) (hPt : P ≠ t₁) (hPcm : P ≠ cm₁)
    (hQu : Q ≠ u₁) (hQa : Q ≠ a₁) (hQt : Q ≠ t₁) (hQcm : Q ≠ cm₁)
    (hua : u₁ ≠ a₁) (hut : u₁ ≠ t₁) (hucm : u₁ ≠ cm₁)
    (hat : a₁ ≠ t₁) (hacm : a₁ ≠ cm₁) (htcm : t₁ ≠ cm₁)
    (hT_not : T₁ ∉ ({P, Q, u₁, a₁, t₁, cm₁} : Finset V))
    (hC_not : C₁ ∉ ({P, Q, u₁, a₁, t₁, cm₁} : Finset V))
    (hTC : T₁ ≠ C₁)
    (hN_P : H.neighborFinset P = {u₁, a₁})
    (hN_Q : H.neighborFinset Q = {u₁, a₁})
    (hN_u : H.neighborFinset u₁ = {P, Q, cm₁})
    (hN_a : H.neighborFinset a₁ = {P, Q, t₁})
    (hN_t : H.neighborFinset t₁ = {a₁, cm₁, T₁})
    (hN_cm : H.neighborFinset cm₁ = {u₁, t₁, C₁})
    (hdeg_T : H.degree T₁ = 2)
    (hcubic : ∀ x : V, x ≠ P → x ≠ Q → x ≠ T₁ → H.degree x = 3)
    (hRsep : ∀ d : {v : V // v ∉ ({P, Q, u₁, a₁, t₁, cm₁} : Finset V)} → Bool,
      IsMaxCut (H.induce {v : V | v ∉ ({P, Q, u₁, a₁, t₁, cm₁} : Finset V)}) d →
      d ⟨T₁, hT_not⟩ ≠ d ⟨C₁, hC_not⟩)
    (hRconn : (H.induce {v : V | v ∉ ({P, Q, u₁, a₁, t₁, cm₁} : Finset V)}).Connected) :
    k12IsolationNumber H ≤ k - 1 := by
  let U6 : Finset V := {P, Q, u₁, a₁, t₁, cm₁}
  let VR := {v : V // v ∉ U6}
  let R : SimpleGraph VR := H.induce {v : V | v ∉ U6}
  let T' : VR := ⟨T₁, hT_not⟩
  let C' : VR := ⟨C₁, hC_not⟩
  have hT'_ne_C' : T' ≠ C' := fun h => hTC (congrArg Subtype.val h)
  have hU6_card : U6.card = 6 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [htcm]
    · simp [hat, hacm]
    · simp [hua, hut, hucm]
    · simp [hQu, hQa, hQt, hQcm]
    · simp [hPQ, hPu, hPa, hPt, hPcm]
  let r := k - 2
  have hVR_card : Fintype.card VR = 4 * r + 1 := by
    have hsub : Fintype.card VR = (Finset.univ \ U6).card := by
      rw [Fintype.card_subtype]; congr 1; ext v; simp
    rw [hsub, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hU6_card, hcard]
    omega
  have hbdry6 : ∀ x ∈ U6, ∀ y : V, y ∉ U6 → H.Adj x y → (x = t₁ ∧ y = T₁) ∨ (x = cm₁ ∧ y = C₁) := by
    intro x hx y hy hxy
    have hymem : y ∈ H.neighborFinset x := (SimpleGraph.mem_neighborFinset H x y).mpr hxy
    simp only [U6, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hN_P] at hymem; simp only [Finset.mem_insert, Finset.mem_singleton] at hymem
      rcases hymem with rfl | rfl <;> exact (hy (by simp [U6])).elim
    · rw [hN_Q] at hymem; simp only [Finset.mem_insert, Finset.mem_singleton] at hymem
      rcases hymem with rfl | rfl <;> exact (hy (by simp [U6])).elim
    · rw [hN_u] at hymem; simp only [Finset.mem_insert, Finset.mem_singleton] at hymem
      rcases hymem with rfl | rfl | rfl <;> exact (hy (by simp [U6])).elim
    · rw [hN_a] at hymem; simp only [Finset.mem_insert, Finset.mem_singleton] at hymem
      rcases hymem with rfl | rfl | rfl <;> exact (hy (by simp [U6])).elim
    · rw [hN_t] at hymem; simp only [Finset.mem_insert, Finset.mem_singleton] at hymem
      rcases hymem with rfl | rfl | rfl
      · exact (hy (by simp [U6])).elim
      · exact (hy (by simp [U6])).elim
      · exact Or.inl ⟨rfl, rfl⟩
    · rw [hN_cm] at hymem; simp only [Finset.mem_insert, Finset.mem_singleton] at hymem
      rcases hymem with rfl | rfl | rfl
      · exact (hy (by simp [U6])).elim
      · exact (hy (by simp [U6])).elim
      · exact Or.inr ⟨rfl, rfl⟩
  have hHtT : H.Adj t₁ T₁ := (SimpleGraph.mem_neighborFinset H t₁ T₁).mp (by rw [hN_t]; simp)
  have hHcmC : H.Adj cm₁ C₁ := (SimpleGraph.mem_neighborFinset H cm₁ C₁).mp (by rw [hN_cm]; simp)
  have hHPa : H.Adj P a₁ := (SimpleGraph.mem_neighborFinset H P a₁).mp (by rw [hN_P]; simp)
  have hHQa : H.Adj Q a₁ := (SimpleGraph.mem_neighborFinset H Q a₁).mp (by rw [hN_Q]; simp)
  have hHat : H.Adj a₁ t₁ := (SimpleGraph.mem_neighborFinset H a₁ t₁).mp (by rw [hN_a]; simp)
  have hHucm : H.Adj u₁ cm₁ := (SimpleGraph.mem_neighborFinset H u₁ cm₁).mp (by rw [hN_u]; simp)
  -- Degrees in R: T' has degree 1, C' has degree 2, all other vertices have degree 3
  have hR_deg_T : R.degree T' = 1 := by
    have ht_mem : t₁ ∈ H.neighborFinset T₁ := (SimpleGraph.mem_neighborFinset H T₁ t₁).mpr (H.symm.symm _ _ hHtT)
    have hbij : (R.neighborFinset T').card = (H.neighborFinset T₁ \ {t₁}).card := by
      refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
      · intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        exact ⟨hw, fun h => w.2 (by rw [h]; simp [U6])⟩
      · intro w₁ _ w₂ _ heq; exact Subtype.ext heq
      · intro w hw
        rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_singleton] at hw
        have hw_not : w ∉ U6 := by
          intro hwin
          rcases hbdry6 w hwin T₁ hT_not (H.symm.symm _ _ hw.1) with ⟨rfl, _⟩ | ⟨_, h2⟩
          · exact hw.2 rfl
          · exact hTC h2
        exact ⟨⟨w, hw_not⟩, (SimpleGraph.mem_neighborFinset R T' ⟨w, hw_not⟩).mpr hw.1, rfl⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hbij]
    have := Finset.card_sdiff_add_card_inter (H.neighborFinset T₁) {t₁}
    have hint : H.neighborFinset T₁ ∩ {t₁} = {t₁} := by simp [ht_mem]
    rw [hint, Finset.card_singleton, SimpleGraph.card_neighborFinset_eq_degree, hdeg_T] at this
    omega
  have hR_deg_C : R.degree C' = 2 := by
    have hdC : H.degree C₁ = 3 :=
      hcubic C₁ (fun h => hC_not (by simp [h])) (fun h => hC_not (by simp [h])) hTC.symm
    have hcm_mem : cm₁ ∈ H.neighborFinset C₁ := (SimpleGraph.mem_neighborFinset H C₁ cm₁).mpr (H.symm.symm _ _ hHcmC)
    have hbij : (R.neighborFinset C').card = (H.neighborFinset C₁ \ {cm₁}).card := by
      refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
      · intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        exact ⟨hw, fun h => w.2 (by rw [h]; simp [U6])⟩
      · intro w₁ _ w₂ _ heq; exact Subtype.ext heq
      · intro w hw
        rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_singleton] at hw
        have hw_not : w ∉ U6 := by
          intro hwin
          rcases hbdry6 w hwin C₁ hC_not (H.symm.symm _ _ hw.1) with ⟨_, h2⟩ | ⟨rfl, _⟩
          · exact hTC h2.symm
          · exact hw.2 rfl
        exact ⟨⟨w, hw_not⟩, (SimpleGraph.mem_neighborFinset R C' ⟨w, hw_not⟩).mpr hw.1, rfl⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hbij]
    have := Finset.card_sdiff_add_card_inter (H.neighborFinset C₁) {cm₁}
    have hint : H.neighborFinset C₁ ∩ {cm₁} = {cm₁} := by simp [hcm_mem]
    rw [hint, Finset.card_singleton, SimpleGraph.card_neighborFinset_eq_degree, hdC] at this
    omega
  have hR_deg_other : ∀ x : VR, x ≠ T' → x ≠ C' → R.degree x = 3 := by
    intro x hxT hxC
    have hdx3 : H.degree x.1 = 3 :=
      hcubic x.1 (fun h => x.2 (by simp [U6, h])) (fun h => x.2 (by simp [U6, h]))
        (fun h => hxT (Subtype.ext h))
    rw [← hdx3, ← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
    · intro w hw; rw [SimpleGraph.mem_neighborFinset] at hw ⊢; exact hw
    · intro w₁ _ w₂ _ heq; exact Subtype.ext heq
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      have hw_not : w ∉ U6 := by
        intro hwin
        rcases hbdry6 w hwin x.1 x.2 (H.symm.symm _ _ hw) with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact hxT (Subtype.ext h2)
        · exact hxC (Subtype.ext h2)
      exact ⟨⟨w, hw_not⟩, (SimpleGraph.mem_neighborFinset R x ⟨w, hw_not⟩).mpr hw, rfl⟩
  -- Branch on whether T₁ and C₁ are adjacent
  by_cases hTC_adj : H.Adj T₁ C₁
  · -- Branch 2b(i): T₁ C₁ ∈ E(H) -> delete {T₁, C₁} from R to obtain a one-pole graph A
    have hNT' : R.neighborFinset T' = {C'} := by
      have hcard1 : (R.neighborFinset T').card = 1 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, hR_deg_T]
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard1
      have hCin : C' ∈ R.neighborFinset T' := (SimpleGraph.mem_neighborFinset R T' C').mpr hTC_adj
      rw [hw, Finset.mem_singleton] at hCin
      rw [hw, hCin]
    have hC_gt1 : 1 < (R.neighborFinset C').card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hR_deg_C]; omega
    obtain ⟨w', hw'_mem, hw'_ne_T⟩ := Finset.exists_mem_ne hC_gt1 T'
    have hRCw : R.Adj C' w' := (SimpleGraph.mem_neighborFinset R C' w').mp hw'_mem
    have hw'_ne_C : w' ≠ C' := (R.ne_of_adj hRCw).symm
    have hNC' : R.neighborFinset C' = {T', w'} :=
      neighborFinset_eq_pair_of_deg_two hR_deg_C hw'_ne_T.symm (R.symm.symm _ _ hTC_adj) hRCw
    let U8 : Finset V := insert T₁ (insert C₁ U6)
    let VA := {v : V // v ∉ U8}
    let A : SimpleGraph VA := H.induce {v : V | v ∉ U8}
    have hU8_card : U8.card = 8 := by
      have hT_not_C6 : T₁ ∉ insert C₁ U6 := by
        rw [Finset.mem_insert, not_or]
        exact ⟨hTC, hT_not⟩
      rw [Finset.card_insert_of_notMem hT_not_C6, Finset.card_insert_of_notMem hC_not, hU6_card]
    have hVA_card : Fintype.card VA = 4 * r - 1 := by
      have hsub : Fintype.card VA = (Finset.univ \ U8).card := by
        rw [Fintype.card_subtype]; congr 1; ext v; simp
      rw [hsub, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hU8_card, hcard]
      omega
    have hw_not8 : w'.1 ∉ U8 := by
      simp only [U8, Finset.mem_insert, not_or]
      exact ⟨fun h => hw'_ne_T (Subtype.ext h), fun h => hw'_ne_C (Subtype.ext h), w'.2⟩
    let wA : VA := ⟨w'.1, hw_not8⟩
    have hA_conn : A.Connected := by
      let proj : VR → VA := fun z =>
        if hz : z.1 ∉ U8 then ⟨z.1, hz⟩ else wA
      apply connected_of_proj hRconn proj
      · intro x
        have hx6 : x.1 ∉ U6 := fun h => x.2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
        exact ⟨⟨x.1, hx6⟩, by simp [proj, x.2]⟩
      · intro z₁ z₂ hz12
        by_cases h1 : z₁.1 ∉ U8 <;> by_cases h2 : z₂.1 ∉ U8
        · simp only [proj, h1, h2]
          exact SimpleGraph.Adj.reachable hz12
        · dsimp only [proj]
          rw [dif_pos h1, dif_neg h2]
          have hz2_TC : z₂ = T' ∨ z₂ = C' := by
            have h2in : z₂.1 ∈ U8 := not_not.mp h2
            simp only [U8, Finset.mem_insert] at h2in
            rcases h2in with h | h | h
            · exact Or.inl (Subtype.ext h)
            · exact Or.inr (Subtype.ext h)
            · exact (z₂.2 h).elim
          rcases hz2_TC with hz2T | hz2C
          · rw [hz2T] at hz12
            have hmem : z₁ ∈ ({C'} : Finset VR) :=
              hNT' ▸ (SimpleGraph.mem_neighborFinset R T' z₁).mpr (R.symm.symm _ _ hz12)
            rw [Finset.mem_singleton] at hmem
            exact (h1 (by rw [hmem]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self C₁ U6))).elim
          · rw [hz2C] at hz12
            have hmem : z₁ ∈ ({T', w'} : Finset VR) :=
              hNC' ▸ (SimpleGraph.mem_neighborFinset R C' z₁).mpr (R.symm.symm _ _ hz12)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with hz1T | hz1w
            · exact (h1 (by rw [hz1T]; exact Finset.mem_insert_self T₁ _)).elim
            · have heq : (⟨z₁.1, h1⟩ : VA) = wA := Subtype.ext (congrArg (Subtype.val : VR → V) hz1w)
              rw [heq]
        · dsimp only [proj]
          rw [dif_neg h1, dif_pos h2]
          have hz1_TC : z₁ = T' ∨ z₁ = C' := by
            have h1in : z₁.1 ∈ U8 := not_not.mp h1
            simp only [U8, Finset.mem_insert] at h1in
            rcases h1in with h | h | h
            · exact Or.inl (Subtype.ext h)
            · exact Or.inr (Subtype.ext h)
            · exact (z₁.2 h).elim
          rcases hz1_TC with hz1T | hz1C
          · rw [hz1T] at hz12
            have hmem : z₂ ∈ ({C'} : Finset VR) :=
              hNT' ▸ (SimpleGraph.mem_neighborFinset R T' z₂).mpr hz12
            rw [Finset.mem_singleton] at hmem
            exact (h2 (by rw [hmem]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self C₁ U6))).elim
          · rw [hz1C] at hz12
            have hmem : z₂ ∈ ({T', w'} : Finset VR) :=
              hNC' ▸ (SimpleGraph.mem_neighborFinset R C' z₂).mpr hz12
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with hz2T | hz2w
            · exact (h2 (by rw [hz2T]; exact Finset.mem_insert_self T₁ _)).elim
            · have heq : (⟨z₂.1, h2⟩ : VA) = wA := Subtype.ext (congrArg (Subtype.val : VR → V) hz2w)
              rw [heq]
        · simp only [proj, h1, h2, ↓reduceDIte]
          exact SimpleGraph.Reachable.refl _
    have hA_tf : A.CliqueFree 3 := by
      intro s ⟨hscl, hscard⟩
      obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hscard
      exact not_adj_of_cliqueFree_three htf
        (hscl (by simp) (by simp) hxy) (hscl (by simp) (by simp) hyz) (hscl (by simp) (by simp) hxz)
    have hA_deg_w : A.degree wA = 2 := by
      have hdw3 : R.degree w' = 3 := hR_deg_other w' hw'_ne_T hw'_ne_C
      have hC_in : C' ∈ R.neighborFinset w' := (SimpleGraph.mem_neighborFinset R w' C').mpr (R.symm.symm _ _ hRCw)
      have hbij : (A.neighborFinset wA).card = (R.neighborFinset w' \ {C'}).card := by
        refine Finset.card_bij (fun z _ => ⟨z.1, fun h => z.2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))⟩) ?_ ?_ ?_
        · intro z hz
          rw [SimpleGraph.mem_neighborFinset] at hz
          rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
          exact ⟨hz, fun h => z.2 (by rw [congrArg (Subtype.val : VR → V) h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self C₁ U6))⟩
        · intro z₁ _ z₂ _ heq; exact Subtype.ext (congrArg (Subtype.val : VR → V) heq)
        · intro z hz
          rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_singleton] at hz
          have hzT : z ≠ T' := by
            intro h; rw [h] at hz
            have hmem : w' ∈ ({C'} : Finset VR) :=
              hNT' ▸ (SimpleGraph.mem_neighborFinset R T' w').mpr (R.symm.symm _ _ hz.1)
            rw [Finset.mem_singleton] at hmem
            exact hw'_ne_C hmem
          have hz_not8 : z.1 ∉ U8 := by
            simp only [U8, Finset.mem_insert, not_or]
            exact ⟨fun h => hzT (Subtype.ext h), fun h => hz.2 (Subtype.ext h), z.2⟩
          exact ⟨⟨z.1, hz_not8⟩, (SimpleGraph.mem_neighborFinset A wA ⟨z.1, hz_not8⟩).mpr hz.1, Subtype.ext rfl⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hbij]
      have := Finset.card_sdiff_add_card_inter (R.neighborFinset w') {C'}
      have hint : R.neighborFinset w' ∩ {C'} = {C'} := by simp [hC_in]
      rw [hint, Finset.card_singleton, SimpleGraph.card_neighborFinset_eq_degree, hdw3] at this
      omega
    have hA_cubic : ∀ x : VA, x ≠ wA → A.degree x = 3 := by
      intro x hxw
      have hx6 : x.1 ∉ U6 := fun h => x.2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
      let xR : VR := ⟨x.1, hx6⟩
      have hxT : xR ≠ T' := fun h => x.2 (by rw [congrArg Subtype.val h]; exact Finset.mem_insert_self T₁ _)
      have hxC : xR ≠ C' := fun h => x.2 (by rw [congrArg Subtype.val h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self C₁ U6))
      have hdx3 : R.degree xR = 3 := hR_deg_other xR hxT hxC
      rw [← hdx3, ← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun z _ => ⟨z.1, fun h => z.2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))⟩) ?_ ?_ ?_
      · intro z hz; rw [SimpleGraph.mem_neighborFinset] at hz ⊢; exact hz
      · intro z₁ _ z₂ _ heq; exact Subtype.ext (congrArg (Subtype.val : VR → V) heq)
      · intro z hz
        rw [SimpleGraph.mem_neighborFinset] at hz
        have hzT : z ≠ T' := by
          intro h; rw [h] at hz
          have hmem : xR ∈ ({C'} : Finset VR) :=
            hNT' ▸ (SimpleGraph.mem_neighborFinset R T' xR).mpr (R.symm.symm _ _ hz)
          rw [Finset.mem_singleton] at hmem
          exact hxC hmem
        have hzC : z ≠ C' := by
          intro h; rw [h] at hz
          have hmem : xR ∈ ({T', w'} : Finset VR) :=
            hNC' ▸ (SimpleGraph.mem_neighborFinset R C' xR).mpr (R.symm.symm _ _ hz)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h
          · exact hxT h
          · exact hxw (Subtype.ext (congrArg (Subtype.val : VR → V) h))
        have hz_not8 : z.1 ∉ U8 := by
          simp only [U8, Finset.mem_insert, not_or]
          exact ⟨fun h => hzT (Subtype.ext h), fun h => hzC (Subtype.ext h), z.2⟩
        exact ⟨⟨z.1, hz_not8⟩, (SimpleGraph.mem_neighborFinset A x ⟨z.1, hz_not8⟩).mpr hz, Subtype.ext rfl⟩
    have hA_iso := onePole_of_fin hOnePole A hA_conn hA_tf wA hA_deg_w hA_cubic
    obtain ⟨S', hS'card, hS'iso⟩ := exists_k12IsolatingSet_card_eq A
    have hS'_le : S'.card ≤ r - 1 := by rw [hS'card]; rw [hVA_card] at hA_iso; omega
    let S0 : Finset V := S'.image Subtype.val
    have hS0_card : S0.card = S'.card := Finset.card_image_of_injective S' Subtype.val_injective
    let SH : Finset V := insert C₁ (insert a₁ S0)
    have hSH_card : SH.card ≤ k - 1 := by
      dsimp only [SH]
      have h1 := Finset.card_insert_le C₁ (insert a₁ S0)
      have h2 := Finset.card_insert_le a₁ S0
      omega
    have hSH_iso : IsK12IsolatingSet H SH := by
      have hnot7 : ∀ v : V, (v ∉ SH ∧ ∀ s ∈ SH, ¬ H.Adj s v) →
          v ≠ P ∧ v ≠ Q ∧ v ≠ a₁ ∧ v ≠ t₁ ∧ v ≠ cm₁ ∧ v ≠ T₁ ∧ v ≠ C₁ := by
        intro v ⟨hv1, hv2⟩
        have ha_in : a₁ ∈ SH := Finset.mem_insert_of_mem (Finset.mem_insert_self a₁ S0)
        have hC_in : C₁ ∈ SH := Finset.mem_insert_self C₁ _
        refine ⟨fun h => hv2 a₁ ha_in (h ▸ H.symm.symm _ _ hHPa),
          fun h => hv2 a₁ ha_in (h ▸ H.symm.symm _ _ hHQa),
          fun h => hv1 (h ▸ ha_in),
          fun h => hv2 a₁ ha_in (h ▸ hHat),
          fun h => hv2 C₁ hC_in (h ▸ H.symm.symm _ _ hHcmC),
          fun h => hv2 C₁ hC_in (h ▸ H.symm.symm _ _ hTC_adj),
          fun h => hv1 (h ▸ hC_in)⟩
      have hno_u : ∀ v w : V, (v ∉ SH ∧ ∀ s ∈ SH, ¬ H.Adj s v) →
          (w ∉ SH ∧ ∀ s ∈ SH, ¬ H.Adj s w) → H.Adj v w → v ≠ u₁ := by
        intro v w _ hw hvw hvu
        rw [hvu] at hvw
        have hmem : w ∈ ({P, Q, cm₁} : Finset V) := hN_u ▸ (SimpleGraph.mem_neighborFinset H u₁ w).mpr hvw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        obtain ⟨hwP, hwQ, _, _, hwcm, _, _⟩ := hnot7 w hw
        rcases hmem with rfl | rfl | rfl
        · exact hwP rfl
        · exact hwQ rfl
        · exact hwcm rfl
      have hres_A : ∀ v : V, (hv : v ∉ U8) → (v ∉ SH ∧ ∀ s ∈ SH, ¬ H.Adj s v) →
          (⟨v, hv⟩ : VA) ∉ S' ∧ ∀ s ∈ S', ¬ A.Adj s ⟨v, hv⟩ := by
        intro v hv ⟨hv1, hv2⟩
        refine ⟨?_, ?_⟩
        · intro hmem
          exact hv1 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨⟨v, hv⟩, hmem, rfl⟩)))
        · intro s hs hadj
          exact hv2 s.1 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨s, hs, rfl⟩))) hadj
      intro x hx y z hy hz hxy hxz
      have hxu : x ≠ u₁ := hno_u x y hx hy hxy
      have hyu : y ≠ u₁ := hno_u y x hy hx (H.symm.symm _ _ hxy)
      have hzu : z ≠ u₁ := hno_u z x hz hx (H.symm.symm _ _ hxz)
      obtain ⟨hxP, hxQ, hxa, hxt, hxcm, hxT, hxC⟩ := hnot7 x hx
      obtain ⟨hyP, hyQ, hya, hyt, hycm, hyT, hyC⟩ := hnot7 y hy
      obtain ⟨hzP, hzQ, hza, hzt, hzcm, hzT, hzC⟩ := hnot7 z hz
      have hx8 : x ∉ U8 := by simp [U8, U6, hxP, hxQ, hxu, hxa, hxt, hxcm, hxT, hxC]
      have hy8 : y ∉ U8 := by simp [U8, U6, hyP, hyQ, hyu, hya, hyt, hycm, hyT, hyC]
      have hz8 : z ∉ U8 := by simp [U8, U6, hzP, hzQ, hzu, hza, hzt, hzcm, hzT, hzC]
      exact congrArg Subtype.val (hS'iso ⟨x, hx8⟩ (hres_A x hx8 hx)
        ⟨y, hy8⟩ ⟨z, hz8⟩ (hres_A y hy8 hy) (hres_A z hz8 hz) hxy hxz)
    exact (k12IsolationNumber_le hSH_iso).trans hSH_card
  · -- Branch 2b(ii): ¬ H.Adj T₁ C₁ -> let D' be T''s sole R-neighbor, R' = R - T'
    have hcardT1 : (R.neighborFinset T').card = 1 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hR_deg_T]
    obtain ⟨D', hNT'⟩ := Finset.card_eq_one.mp hcardT1
    have hRTD : R.Adj T' D' := (SimpleGraph.mem_neighborFinset R T' D').mp (by rw [hNT']; simp)
    have hT'_ne_D' : T' ≠ D' := R.ne_of_adj hRTD
    have hD'_ne_C' : D' ≠ C' := fun h => by rw [h] at hRTD; exact hTC_adj hRTD
    have hHT_nbr : H.neighborFinset T₁ = {t₁, D'.1} :=
      neighborFinset_eq_pair_of_deg_two hdeg_T (fun h => D'.2 (by rw [← h]; simp [U6]))
        (H.symm.symm _ _ hHtT) hRTD
    let VR' := {v : VR // v ≠ T'}
    let R' : SimpleGraph VR' := R.induce {v : VR | v ≠ T'}
    let D1 : VR' := ⟨D', hT'_ne_D'.symm⟩
    let C1 : VR' := ⟨C', hT'_ne_C'.symm⟩
    have hD1_ne_C1 : D1 ≠ C1 := fun h => hD'_ne_C' (congrArg Subtype.val h)
    have hVR'_card : Fintype.card VR' = 4 * r := by
      have hsub : Fintype.card VR' = (Finset.univ \ ({T'} : Finset VR)).card := by
        rw [Fintype.card_subtype]; congr 1; ext v; simp
      rw [hsub, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Finset.card_singleton, hVR_card]
      omega
    -- Connectivity of R' (deleting leaf T')
    have hR'_conn : R'.Connected := by
      let proj : VR → VR' := fun z => if hz : z ≠ T' then ⟨z, hz⟩ else D1
      apply connected_of_proj hRconn proj
      · intro x; exact ⟨x.1, by simp [proj, x.2]⟩
      · intro z₁ z₂ hz12
        by_cases h1 : z₁ ≠ T' <;> by_cases h2 : z₂ ≠ T'
        · dsimp only [proj]; rw [dif_pos h1, dif_pos h2]
          exact SimpleGraph.Adj.reachable hz12
        · dsimp only [proj]; rw [dif_pos h1, dif_neg h2]
          have hz2 : z₂ = T' := not_not.mp h2
          rw [hz2] at hz12
          have hmem : z₁ ∈ ({D'} : Finset VR) :=
            hNT' ▸ (SimpleGraph.mem_neighborFinset R T' z₁).mpr (R.symm.symm _ _ hz12)
          rw [Finset.mem_singleton] at hmem
          have heq : (⟨z₁, h1⟩ : VR') = D1 := Subtype.ext hmem
          rw [heq]
        · dsimp only [proj]; rw [dif_neg h1, dif_pos h2]
          have hz1 : z₁ = T' := not_not.mp h1
          rw [hz1] at hz12
          have hmem : z₂ ∈ ({D'} : Finset VR) :=
            hNT' ▸ (SimpleGraph.mem_neighborFinset R T' z₂).mpr hz12
          rw [Finset.mem_singleton] at hmem
          have heq : (⟨z₂, h2⟩ : VR') = D1 := Subtype.ext hmem
          rw [heq]
        · dsimp only [proj]; rw [dif_neg h1, dif_neg h2]
    -- Every max cut of R' gives D1 and C1 the same color
    have hR'_same : ∀ d' : VR' → Bool, IsMaxCut R' d' → d' D1 = d' C1 := by
      intro d' hd'
      let d : VR → Bool := fun v => if hv : v ≠ T' then d' ⟨v, hv⟩ else !(d' D1)
      have hd_max : IsMaxCut R d := by
        intro d₀
        rw [cutSize_R_eq_cutSize_R'_add R T' D' hNT' d,
          cutSize_R_eq_cutSize_R'_add R T' D' hNT' d₀]
        have h1 : (fun v : VR' => d v.1) = d' := funext fun v => by simp [d, v.2]
        rw [h1]
        have hTcol : d T' = !(d' D1) := by simp [d]
        have hDcol : d D' = d' D1 := by simp [d, hT'_ne_D'.symm, D1]
        have hne_TD : d T' ≠ d D' := by rw [hTcol, hDcol]; cases d' D1 <;> decide
        rw [if_pos hne_TD]
        split_ifs
        · exact Nat.add_le_add_right (hd' _) 1
        · exact (hd' _).trans (Nat.le_succ _)
      have hsep : d T' ≠ d C' := hRsep d hd_max
      have hTcol : d T' = !(d' D1) := by simp [d]
      have hCcol : d C' = d' C1 := by simp [d, hT'_ne_C'.symm, C1]
      rw [hTcol, hCcol] at hsep
      exact bool_eq_of_not_ne hsep
    -- Degrees in R': D1 and C1 have degree 2, all others have degree 3
    have hR'_deg_D : R'.degree D1 = 2 := by
      have hdD3 : R.degree D' = 3 := hR_deg_other D' hT'_ne_D'.symm hD'_ne_C'
      have hT_in : T' ∈ R.neighborFinset D' := (SimpleGraph.mem_neighborFinset R D' T').mpr (R.symm.symm _ _ hRTD)
      have hbij : (R'.neighborFinset D1).card = (R.neighborFinset D' \ {T'}).card := by
        refine Finset.card_bij (fun z _ => z.1) ?_ ?_ ?_
        · intro z hz
          rw [SimpleGraph.mem_neighborFinset] at hz
          rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
          exact ⟨hz, z.2⟩
        · intro z₁ _ z₂ _ heq; exact Subtype.ext heq
        · intro z hz
          rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_singleton] at hz
          exact ⟨⟨z, hz.2⟩, (SimpleGraph.mem_neighborFinset R' D1 ⟨z, hz.2⟩).mpr hz.1, rfl⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hbij]
      have := Finset.card_sdiff_add_card_inter (R.neighborFinset D') {T'}
      have hint : R.neighborFinset D' ∩ {T'} = {T'} := by simp [hT_in]
      rw [hint, Finset.card_singleton, SimpleGraph.card_neighborFinset_eq_degree, hdD3] at this
      omega
    have hR'_deg_other : ∀ x : VR', x ≠ D1 → R'.degree x = R.degree x.1 := by
      intro x hxD
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun z _ => z.1) ?_ ?_ ?_
      · intro z hz; rw [SimpleGraph.mem_neighborFinset] at hz ⊢; exact hz
      · intro z₁ _ z₂ _ heq; exact Subtype.ext heq
      · intro z hz
        rw [SimpleGraph.mem_neighborFinset] at hz
        have hzT : z ≠ T' := by
          intro h; rw [h] at hz
          have hmem : x.1 ∈ ({D'} : Finset VR) :=
            hNT' ▸ (SimpleGraph.mem_neighborFinset R T' x.1).mpr (R.symm.symm _ _ hz)
          rw [Finset.mem_singleton] at hmem
          exact hxD (Subtype.ext hmem)
        exact ⟨⟨z, hzT⟩, (SimpleGraph.mem_neighborFinset R' x ⟨z, hzT⟩).mpr hz, rfl⟩
    have hR'_deg_C : R'.degree C1 = 2 := by
      rw [hR'_deg_other C1 hD1_ne_C1.symm, hR_deg_C]
    have hR'_deg_23 : ∀ x : VR', R'.degree x = 2 ∨ R'.degree x = 3 := by
      intro x
      by_cases h1 : x = D1
      · subst h1; exact Or.inl hR'_deg_D
      · rw [hR'_deg_other x h1]
        by_cases h2 : x = C1
        · subst h2; exact Or.inl hR_deg_C
        · exact Or.inr (hR_deg_other x.1 x.2 (fun h => h2 (Subtype.ext h)))
    have hR'_deg2_iff : ∀ x : VR', R'.degree x = 2 ↔ x = D1 ∨ x = C1 := by
      intro x
      constructor
      · intro hx
        by_contra hno
        push Not at hno
        rw [hR'_deg_other x hno.1] at hx
        have h3 := hR_deg_other x.1 x.2 (fun h => hno.2 (Subtype.ext h))
        omega
      · rintro (rfl | rfl)
        · exact hR'_deg_D
        · exact hR'_deg_C
    have hR'_tf : R'.CliqueFree 3 := by
      intro s ⟨hscl, hscard⟩
      obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hscard
      exact not_adj_of_cliqueFree_three htf
        (hscl (by simp) (by simp) hxy) (hscl (by simp) (by simp) hyz) (hscl (by simp) (by simp) hxz)
    -- Pick a maximum cut d' of R'
    obtain ⟨d', hd'⟩ := exists_isMaxCut R'
    let F' := crossingGraph R' d'
    let N' := noncrossingGraph R' d'
    have hF'_conn : F'.Connected := (maxCut_connected_iff hd').mp hR'_conn
    have hF'_min : ∀ x : VR', 2 ≤ F'.degree x := by
      intro x
      rcases hR'_deg_23 x with hx2 | hx3
      · have hbasic := (maxCut_basic_degree hd' x).2.2 hx2
        have hsum := degree_crossing_add_noncrossing R' d' x
        simp only [Finset.mem_insert, Finset.mem_singleton] at hbasic
        rcases hbasic.1 with h1 | h2
        · exfalso
          have hloss0 : (∑ v ∈ ({x} : Finset VR'), switchSlack R' d' v) -
              2 * (edgeCountIn F' {x} : ℤ) + 2 * (edgeCountIn N' {x} : ℤ) = 0 := by
            simp only [Finset.sum_singleton, edgeCountIn_singleton, Nat.cast_zero, mul_zero,
              sub_zero, add_zero, switchSlack]
            omega
          have hd'' : IsMaxCut R' (switchCut d' {x}) := isMaxCut_switchCut_of_loss_eq_zero hd' hloss0
          have hsame1 : d' D1 = d' C1 := hR'_same d' hd'
          have hsame2 : switchCut d' {x} D1 = switchCut d' {x} C1 := hR'_same (switchCut d' {x}) hd''
          rcases (hR'_deg2_iff x).mp hx2 with hxD | hxC
          · rw [hxD] at hsame2
            have hCD : C1 ≠ D1 := hD1_ne_C1.symm
            simp only [switchCut, Finset.mem_singleton, ↓reduceIte, hCD] at hsame2
            exact bool_ne_of_not_eq hsame2 hsame1
          · rw [hxC] at hsame2
            simp only [switchCut, Finset.mem_singleton, ↓reduceIte, hD1_ne_C1] at hsame2
            exact bool_ne_of_not_eq hsame2.symm hsame1.symm
        · dsimp only [F']; omega
      · have hbasic := (maxCut_basic_degree hd' x).2.1 hx3
        simp only [Finset.mem_insert, Finset.mem_singleton] at hbasic
        dsimp only [F']
        rcases hbasic.1 with h | h <;> omega
    have hF'_deg_D : F'.degree D1 = 2 := by
      have h1 := hF'_min D1
      have h2 : F'.degree D1 + N'.degree D1 = R'.degree D1 := degree_crossing_add_noncrossing R' d' D1
      omega
    have hN'_deg_D : N'.degree D1 = 0 := by
      have h2 : F'.degree D1 + N'.degree D1 = R'.degree D1 := degree_crossing_add_noncrossing R' d' D1
      omega
    -- Bound γ_t(F') ≤ 2 * r (either via HY when Δ ≥ 3, or cycle bound when 2-regular)
    have hgt_le : totalDominationNumber F' ≤ 2 * r := by
      by_cases hhigh : ∃ v : VR', 3 ≤ F'.degree v
      · have hF'_hit : ∀ x y z : VR', x ≠ z → F'.Adj x y → F'.Adj y z →
            F'.degree x = 2 → F'.degree y = 2 → F'.degree z = 2 →
            x ∈ ({D1} : Finset VR') ∨ y ∈ ({D1} : Finset VR') ∨ z ∈ ({D1} : Finset VR') := by
          intro x y z hxz hxy hyz hdx hdy hdz
          have htri := maxCut_low_triple_deg2_count hR'_tf hR'_deg_23 hd' hxz hxy hyz hdx hdy hdz
          set U : Finset VR' := {x, y, z}
          set M := U.filter (fun v => R'.degree v = 2)
          by_contra hno
          simp only [Finset.mem_singleton, not_or] at hno
          have hD_notU : D1 ∉ U := by
            simp only [U, Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨Ne.symm hno.1, Ne.symm hno.2.1, Ne.symm hno.2.2⟩
          have hM_sub : M ⊆ {C1} := by
            intro v hv
            rw [Finset.mem_filter] at hv
            rw [Finset.mem_singleton]
            rcases (hR'_deg2_iff v).mp hv.2 with rfl | rfl
            · exact (hD_notU hv.1).elim
            · rfl
          have hM_le : M.card ≤ 1 := (Finset.card_le_card hM_sub).trans (by simp)
          have hM_ge1 : 1 ≤ M.card := htri.1
          have hM_eq1 : M.card = 1 := le_antisymm hM_le hM_ge1
          have hM_eq : M = {C1} := Finset.eq_of_subset_of_card_le hM_sub (by simp [hM_eq1])
          have hC_inU : C1 ∈ U := (Finset.mem_filter.mp (hM_eq.symm ▸ Finset.mem_singleton_self C1)).1
          have hd'' : IsMaxCut R' (switchCut d' U) := htri.2 hM_eq1
          have hsame1 : d' D1 = d' C1 := hR'_same d' hd'
          have hsame2 : switchCut d' U D1 = switchCut d' U C1 := hR'_same (switchCut d' U) hd''
          simp only [switchCut, hD_notU, hC_inU, ↓reduceIte] at hsame2
          exact bool_ne_of_not_eq hsame2.symm hsame1.symm
        have hF'_atMostOne : ∀ C₁ C₂ : (lowSubgraph F').ConnectedComponent,
            4 ≤ (lowCompVerts F' C₁).card → 4 ≤ (lowCompVerts F' C₂).card → C₁ = C₂ := by
          have hmemD : ∀ C : (lowSubgraph F').ConnectedComponent,
              4 ≤ (lowCompVerts F' C).card → D1 ∈ lowCompVerts F' C := by
            intro C hge4
            obtain ⟨_, p, _, _, hp_inj, hp_mem, hp_adj, _, _, _, _, _⟩ :=
              lowComp_is_path hF'_conn hF'_min hhigh C
            let i0 : Fin (lowCompVerts F' C).card := ⟨0, by omega⟩
            let i1 : Fin (lowCompVerts F' C).card := ⟨1, by omega⟩
            let i2 : Fin (lowCompVerts F' C).card := ⟨2, by omega⟩
            have h02 : p i0 ≠ p i2 := fun h => by
              have := congrArg Fin.val (hp_inj h); simp [i0, i2] at this
            have h01 : F'.Adj (p i0) (p i1) := (hp_adj i0 i1).mpr (Or.inl rfl)
            have h12 : F'.Adj (p i1) (p i2) := (hp_adj i1 i2).mpr (Or.inl rfl)
            have hm0 : p i0 ∈ lowCompVerts F' C := (hp_mem _).mpr ⟨i0, rfl⟩
            have hm1 : p i1 ∈ lowCompVerts F' C := (hp_mem _).mpr ⟨i1, rfl⟩
            have hm2 : p i2 ∈ lowCompVerts F' C := (hp_mem _).mpr ⟨i2, rfl⟩
            rcases hF'_hit (p i0) (p i1) (p i2) h02 h01 h12
              (lowCompVerts_degree_eq_two hm0) (lowCompVerts_degree_eq_two hm1)
              (lowCompVerts_degree_eq_two hm2) with h | h | h
            · rw [Finset.mem_singleton] at h; exact h ▸ hm0
            · rw [Finset.mem_singleton] at h; exact h ▸ hm1
            · rw [Finset.mem_singleton] at h; exact h ▸ hm2
          intro C₁ C₂ h1 h2
          obtain ⟨_, hc1⟩ := (mem_lowCompVerts F' C₁ D1).mp (hmemD C₁ h1)
          obtain ⟨_, hc2⟩ := (mem_lowCompVerts F' C₂ D1).mp (hmemD C₂ h2)
          exact hc1.symm.trans hc2
        have hhy_cnt : hyChargedCount F' ≤ 1 := by
          simpa using hyChargedCount_le_card_hitting hF'_conn hF'_min hhigh {D1} hF'_hit
        have hHY_bd := hy_of_fin hHY F' hF'_conn hF'_min hhigh hF'_atMostOne
        omega
      · push Not at hhigh
        have hreg : ∀ v : VR', F'.degree v = 2 := fun v => by
          have := hF'_min v; have := hhigh v; omega
        have hcyc := two_mul_totalDominationNumber_cycle_le_of_mod_four_eq_zero
          hF'_conn hreg (by rw [hVR'_card]; omega)
        rw [hVR'_card] at hcyc
        have hcyc2 : 2 * totalDominationNumber F' ≤ 2 * (2 * r) := by
          calc 2 * totalDominationNumber F' ≤ 4 * r := hcyc
          _ = 2 * (2 * r) := by ring
        exact Nat.le_of_mul_le_mul_left hcyc2 (by decide)
    -- Extract TDS D_tds of F' of size ≤ 2*r and lift to H
    obtain ⟨D_tds, hDcard, hDtds⟩ :=
      exists_totalDominationNumber_card_eq (hasNoIsolated_of_two_le_degree hF'_min)
    have hD_le : D_tds.card ≤ 2 * r := hDcard.le.trans hgt_le
    let b := d' D1
    have hC1_col : d' C1 = b := (hR'_same d' hd').symm
    let S_opp := D_tds.filter (fun v => d' v ≠ b)
    let S_same := D_tds.filter (fun v => d' v = b)
    have hDsum : S_opp.card + S_same.card = D_tds.card := by
      have hdisj : Disjoint S_opp S_same := by
        rw [Finset.disjoint_left]; intro v h1 h2
        exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1; ext v; simp only [Finset.mem_union, Finset.mem_filter, S_opp, S_same]
      by_cases h : d' v = b <;> simp [h]
    have hR'_sub : ∀ x : VR', R'.degree x ≤ 3 := fun x => by rcases hR'_deg_23 x with h | h <;> omega
    by_cases hopp : S_opp.card ≤ r
    · -- S_opp covers all b-colored vertices of R' (including D1, C1); adjoin a₁
      let S0 : Finset V := S_opp.image (fun v => v.1.1)
      have hS0_card : S0.card ≤ r := by
        have hinj : Function.Injective (fun v : VR' => v.1.1) :=
          fun x y h => Subtype.ext (Subtype.ext h)
        rw [Finset.card_image_of_injective S_opp hinj]; exact hopp
      let SH : Finset V := insert a₁ S0
      have hSH_card : SH.card ≤ k - 1 := by
        dsimp only [SH]
        have := Finset.card_insert_le a₁ S0
        omega
      have hS_opp_cov : ∀ v : VR', d' v = b → ∃ s ∈ S0, H.Adj s v.1.1 := by
        intro v hdv
        obtain ⟨w, hwD, hwv⟩ := hDtds v
        have hdw : d' w ≠ b := hdv ▸ hwv.2
        exact ⟨w.1.1, Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hwD, hdw⟩, rfl⟩, hwv.1⟩
      obtain ⟨sD, hsD, hHsDD⟩ := hS_opp_cov D1 rfl
      obtain ⟨sC, hsC, hHsCC⟩ := hS_opp_cov C1 hC1_col
      have hSH_iso : IsK12IsolatingSet H SH := by
        have hres_info : ∀ v : V, (v ∉ SH ∧ ∀ s ∈ SH, ¬ H.Adj s v) →
            v ≠ P ∧ v ≠ Q ∧ v ≠ a₁ ∧ v ≠ t₁ ∧ v ≠ D'.1 ∧ v ≠ C₁ ∧
            (∀ (hv6 : v ∉ U6) (hvT : (⟨v, hv6⟩ : VR) ≠ T'), d' ⟨⟨v, hv6⟩, hvT⟩ ≠ b) := by
          intro v ⟨hv1, hv2⟩
          refine ⟨fun h => hv2 a₁ (Finset.mem_insert_self a₁ S0) (h ▸ H.symm.symm _ _ hHPa),
            fun h => hv2 a₁ (Finset.mem_insert_self a₁ S0) (h ▸ H.symm.symm _ _ hHQa),
            fun h => hv1 (h ▸ Finset.mem_insert_self a₁ S0),
            fun h => hv2 a₁ (Finset.mem_insert_self a₁ S0) (h ▸ hHat),
            fun h => hv2 sD (Finset.mem_insert_of_mem hsD) (h ▸ hHsDD),
            fun h => hv2 sC (Finset.mem_insert_of_mem hsC) (h ▸ hHsCC),
            fun hv6 hvT hcol => ?_⟩
          obtain ⟨s, hs, hHsv⟩ := hS_opp_cov ⟨⟨v, hv6⟩, hvT⟩ hcol
          exact hv2 s (Finset.mem_insert_of_mem hs) hHsv
        have hno_T : ∀ v w : V, (v ∉ SH ∧ ∀ s ∈ SH, ¬ H.Adj s v) →
            (w ∉ SH ∧ ∀ s ∈ SH, ¬ H.Adj s w) → H.Adj v w → v ≠ T₁ := by
          intro v w _ hw hvw hvT
          rw [hvT] at hvw
          have hmem : w ∈ ({t₁, D'.1} : Finset V) :=
            hHT_nbr ▸ (SimpleGraph.mem_neighborFinset H T₁ w).mpr hvw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          obtain ⟨_, _, _, hwt, hwD, _, _⟩ := hres_info w hw
          rcases hmem with rfl | rfl
          · exact hwt rfl
          · exact hwD rfl
        intro x hx y z hy hz hxy hxz
        have hxT : x ≠ T₁ := hno_T x y hx hy hxy
        have hyT : y ≠ T₁ := hno_T y x hy hx (H.symm.symm _ _ hxy)
        have hzT : z ≠ T₁ := hno_T z x hz hx (H.symm.symm _ _ hxz)
        obtain ⟨hxP, hxQ, hxa, hxt, hxD, hxC, hxd⟩ := hres_info x hx
        obtain ⟨hyP, hyQ, hya, hyt, hyD, hyC, hyd⟩ := hres_info y hy
        obtain ⟨hzP, hzQ, hza, hzt, hzD, hzC, hzd⟩ := hres_info z hz
        by_cases hxu : x = u₁
        · rw [hxu] at hxy hxz
          have hy_eq : y = cm₁ := by
            have hmem : y ∈ ({P, Q, cm₁} : Finset V) := hN_u ▸ (SimpleGraph.mem_neighborFinset H u₁ y).mpr hxy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with rfl | rfl | rfl
            · exact (hyP rfl).elim
            · exact (hyQ rfl).elim
            · rfl
          have hz_eq : z = cm₁ := by
            have hmem : z ∈ ({P, Q, cm₁} : Finset V) := hN_u ▸ (SimpleGraph.mem_neighborFinset H u₁ z).mpr hxz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with rfl | rfl | rfl
            · exact (hzP rfl).elim
            · exact (hzQ rfl).elim
            · rfl
          exact hy_eq.trans hz_eq.symm
        · by_cases hxcm : x = cm₁
          · rw [hxcm] at hxy hxz
            have hy_eq : y = u₁ := by
              have hmem : y ∈ ({u₁, t₁, C₁} : Finset V) := hN_cm ▸ (SimpleGraph.mem_neighborFinset H cm₁ y).mpr hxy
              simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with rfl | rfl | rfl
              · rfl
              · exact (hyt rfl).elim
              · exact (hyC rfl).elim
            have hz_eq : z = u₁ := by
              have hmem : z ∈ ({u₁, t₁, C₁} : Finset V) := hN_cm ▸ (SimpleGraph.mem_neighborFinset H cm₁ z).mpr hxz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with rfl | rfl | rfl
              · rfl
              · exact (hzt rfl).elim
              · exact (hzC rfl).elim
            exact hy_eq.trans hz_eq.symm
          · have hx6 : x ∉ U6 := by simp [U6, hxP, hxQ, hxu, hxa, hxt, hxcm]
            have hy6 : y ∉ U6 := by
              intro hyin
              rcases hbdry6 y hyin x hx6 (H.symm.symm _ _ hxy) with ⟨rfl, _⟩ | ⟨_, h2⟩
              · exact hyt rfl
              · exact hxC h2
            have hz6 : z ∉ U6 := by
              intro hzin
              rcases hbdry6 z hzin x hx6 (H.symm.symm _ _ hxz) with ⟨rfl, _⟩ | ⟨_, h2⟩
              · exact hzt rfl
              · exact hxC h2
            have hxT' : (⟨x, hx6⟩ : VR) ≠ T' := fun h => hxT (congrArg Subtype.val h)
            have hyT' : (⟨y, hy6⟩ : VR) ≠ T' := fun h => hyT (congrArg Subtype.val h)
            have hzT' : (⟨z, hz6⟩ : VR) ≠ T' := fun h => hzT (congrArg Subtype.val h)
            have heq := maxCut_noncrossing_matching hR'_sub hd'
              (u := ⟨⟨x, hx6⟩, hxT'⟩) (x := ⟨⟨y, hy6⟩, hyT'⟩) (y := ⟨⟨z, hz6⟩, hzT'⟩)
              ⟨hxy, bool_eq_of_ne_ne (hxd hx6 hxT') (hyd hy6 hyT').symm⟩
              ⟨hxz, bool_eq_of_ne_ne (hxd hx6 hxT') (hzd hz6 hzT').symm⟩
            exact congrArg (fun v : VR' => v.1.1) heq
      exact (k12IsolationNumber_le hSH_iso).trans hSH_card
    · -- S_same.card ≤ r - 1; adjoin {a₁, cm₁} (leaves at most isolated edge T₁ - D)
      have hsame_le : S_same.card ≤ r - 1 := by omega
      let S0 : Finset V := S_same.image (fun v => v.1.1)
      have hS0_card : S0.card ≤ r - 1 := by
        have hinj : Function.Injective (fun v : VR' => v.1.1) :=
          fun x y h => Subtype.ext (Subtype.ext h)
        rw [Finset.card_image_of_injective S_same hinj]; exact hsame_le
      let SH : Finset V := insert a₁ (insert cm₁ S0)
      have hSH_card : SH.card ≤ k - 1 := by
        dsimp only [SH]
        have h1 := Finset.card_insert_le a₁ (insert cm₁ S0)
        have h2 := Finset.card_insert_le cm₁ S0
        omega
      have hS_same_cov : ∀ v : VR', d' v ≠ b → ∃ s ∈ S0, H.Adj s v.1.1 := by
        intro v hdv
        obtain ⟨w, hwD, hwv⟩ := hDtds v
        have hdw : d' w = b := bool_eq_of_ne_ne hwv.2 hdv
        exact ⟨w.1.1, Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hwD, hdw⟩, rfl⟩, hwv.1⟩
      have hSH_iso : IsK12IsolatingSet H SH := by
        have hres_info : ∀ v : V, (v ∉ SH ∧ ∀ s ∈ SH, ¬ H.Adj s v) →
            v ∉ U6 ∧ v ≠ C₁ ∧
            (∀ (hv6 : v ∉ U6) (hvT : (⟨v, hv6⟩ : VR) ≠ T'), d' ⟨⟨v, hv6⟩, hvT⟩ = b) := by
          intro v ⟨hv1, hv2⟩
          have ha_in : a₁ ∈ SH := Finset.mem_insert_self a₁ _
          have hcm_in : cm₁ ∈ SH := Finset.mem_insert_of_mem (Finset.mem_insert_self cm₁ S0)
          have hvP : v ≠ P := fun h => hv2 a₁ ha_in (h ▸ H.symm.symm _ _ hHPa)
          have hvQ : v ≠ Q := fun h => hv2 a₁ ha_in (h ▸ H.symm.symm _ _ hHQa)
          have hva : v ≠ a₁ := fun h => hv1 (h ▸ ha_in)
          have hvt : v ≠ t₁ := fun h => hv2 a₁ ha_in (h ▸ hHat)
          have hvcm : v ≠ cm₁ := fun h => hv1 (h ▸ hcm_in)
          have hvu : v ≠ u₁ := fun h => hv2 cm₁ hcm_in (h ▸ H.symm.symm _ _ hHucm)
          have hvC : v ≠ C₁ := fun h => hv2 cm₁ hcm_in (h ▸ hHcmC)
          refine ⟨by simp [U6, hvP, hvQ, hvu, hva, hvt, hvcm], hvC, fun hv6 hvT => ?_⟩
          by_contra hne
          obtain ⟨s, hs, hHsv⟩ := hS_same_cov ⟨⟨v, hv6⟩, hvT⟩ hne
          exact hv2 s (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hs)) hHsv
        intro x hx y z hy hz hxy hxz
        obtain ⟨hx6, hxC, hxd⟩ := hres_info x hx
        obtain ⟨hy6, hyC, hyd⟩ := hres_info y hy
        obtain ⟨hz6, hzC, hzd⟩ := hres_info z hz
        by_cases hxT : x = T₁
        · rw [hxT] at hxy hxz
          have hy_eq : y = D'.1 := by
            have hmem : y ∈ ({t₁, D'.1} : Finset V) :=
              hHT_nbr ▸ (SimpleGraph.mem_neighborFinset H T₁ y).mpr hxy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with rfl | rfl
            · exact (hy6 (by simp [U6])).elim
            · rfl
          have hz_eq : z = D'.1 := by
            have hmem : z ∈ ({t₁, D'.1} : Finset V) :=
              hHT_nbr ▸ (SimpleGraph.mem_neighborFinset H T₁ z).mpr hxz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with rfl | rfl
            · exact (hz6 (by simp [U6])).elim
            · rfl
          exact hy_eq.trans hz_eq.symm
        · by_cases hxD : x = D'.1
          · have hnbr_T : ∀ w : V, (hw6 : w ∉ U6) →
                (∀ hwT : (⟨w, hw6⟩ : VR) ≠ T', d' ⟨⟨w, hw6⟩, hwT⟩ = b) →
                H.Adj D'.1 w → w = T₁ := by
              intro w hw6 hwd hHDw
              by_contra hwT
              have hwT' : (⟨w, hw6⟩ : VR) ≠ T' := fun h => hwT (congrArg Subtype.val h)
              have hnc : N'.Adj D1 ⟨⟨w, hw6⟩, hwT'⟩ := ⟨hHDw, (hwd hwT').symm⟩
              have hpos : 0 < N'.degree D1 := by
                rw [← SimpleGraph.card_neighborFinset_eq_degree]
                exact Finset.card_pos.mpr ⟨_, (SimpleGraph.mem_neighborFinset N' D1 _).mpr hnc⟩
              omega
            have hyT : y = T₁ := hnbr_T y hy6 (hyd hy6) (hxD ▸ hxy)
            have hzT : z = T₁ := hnbr_T z hz6 (hzd hz6) (hxD ▸ hxz)
            exact hyT.trans hzT.symm
          · have hxT' : (⟨x, hx6⟩ : VR) ≠ T' := fun h => hxT (congrArg Subtype.val h)
            have hyT' : (⟨y, hy6⟩ : VR) ≠ T' := by
              intro h
              have hyT : y = T₁ := congrArg Subtype.val h
              rw [hyT] at hxy
              have hmem : x ∈ ({t₁, D'.1} : Finset V) :=
                hHT_nbr ▸ (SimpleGraph.mem_neighborFinset H T₁ x).mpr (H.symm.symm _ _ hxy)
              simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with rfl | rfl
              · exact hx6 (by simp [U6])
              · exact hxD rfl
            have hzT' : (⟨z, hz6⟩ : VR) ≠ T' := by
              intro h
              have hzT : z = T₁ := congrArg Subtype.val h
              rw [hzT] at hxz
              have hmem : x ∈ ({t₁, D'.1} : Finset V) :=
                hHT_nbr ▸ (SimpleGraph.mem_neighborFinset H T₁ x).mpr (H.symm.symm _ _ hxz)
              simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with rfl | rfl
              · exact hx6 (by simp [U6])
              · exact hxD rfl
            have heq := maxCut_noncrossing_matching hR'_sub hd'
              (u := ⟨⟨x, hx6⟩, hxT'⟩) (x := ⟨⟨y, hy6⟩, hyT'⟩) (y := ⟨⟨z, hz6⟩, hzT'⟩)
              ⟨hxy, (hxd hx6 hxT').trans (hyd hy6 hyT').symm⟩
              ⟨hxz, (hxd hx6 hxT').trans (hzd hz6 hzT').symm⟩
            exact congrArg (fun v : VR' => v.1.1) heq
      exact (k12IsolationNumber_le hSH_iso).trans hSH_card

end Subcase2b

/-! ## 6. Main Theorem (`prop:pendant`) -/

/-- **Proposition 6.1 (`prop:pendant`, Coincident Exterior Neighbors / Pendant Crossing Square)**:
Under the standing leaf-free and universal endport assumptions, if some maximum cut `c` of `H`
has an endport triple `P - u - Q` whose ports `P, Q` share a common exterior crossing neighbor `a`,
then `k12IsolationNumber H ≤ k - 1`. -/
theorem endport_pendant_square
    (hHY : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      H.Connected → (∀ v : Fin n, 2 ≤ H.degree v) → (∃ v : Fin n, 3 ≤ H.degree v) →
      (∀ C₁ C₂ : (lowSubgraph H).ConnectedComponent,
        4 ≤ (lowCompVerts H C₁).card → 4 ≤ (lowCompVerts H C₂).card → C₁ = C₂) →
      2 * totalDominationNumber H ≤ n + hyChargedCount H)
    (hOnePole : ∀ (n : ℕ) (A : SimpleGraph (Fin n)) [DecidableRel A.Adj],
      A.Connected → A.CliqueFree 3 → ∀ r : Fin n, A.degree r = 2 →
      (∀ x : Fin n, x ≠ r → A.degree x = 3) → k12IsolationNumber A ≤ n / 4)
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hconn : H.Connected)
    (htf : H.CliqueFree 3)
    (k : ℕ) (hk : 2 ≤ k) (hcard : Fintype.card V = 4 * k - 1)
    (p₁ p₂ p₃ : V) (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃)
    (hp₁ : H.degree p₁ = 2) (hp₂ : H.degree p₂ = 2) (hp₃ : H.degree p₃ = 2)
    (hports_indep : ¬ H.Adj p₁ p₂ ∧ ¬ H.Adj p₁ p₃ ∧ ¬ H.Adj p₂ p₃)
    (hcubic : ∀ x : V, x ≠ p₁ → x ≠ p₂ → x ≠ p₃ → H.degree x = 3)
    (hnoleaf : ∀ c' : V → Bool, IsMaxCut H c' → ∀ x, 2 ≤ (crossingGraph H c').degree x)
    (huni : ∀ c' : V → Bool, IsMaxCut H c' →
      ∃ p u q, p ≠ q ∧ H.degree p = 2 ∧ H.degree u = 3 ∧ H.degree q = 2 ∧
        (crossingGraph H c').degree p = 2 ∧ (crossingGraph H c').degree u = 2 ∧
        (crossingGraph H c').degree q = 2 ∧
        (crossingGraph H c').Adj p u ∧ (crossingGraph H c').Adj u q)
    (c : V → Bool) (hmax : IsMaxCut H c)
    (P u Q a : V)
    (hPQ : P ≠ Q) (hP : H.degree P = 2) (hu : H.degree u = 3) (hQ : H.degree Q = 2)
    (hdP : (crossingGraph H c).degree P = 2) (hdu : (crossingGraph H c).degree u = 2)
    (hdQ : (crossingGraph H c).degree Q = 2)
    (hPu : (crossingGraph H c).Adj P u) (huQ : (crossingGraph H c).Adj u Q)
    (ha_ne_u : a ≠ u)
    (hPa : (crossingGraph H c).Adj P a) (hQa : (crossingGraph H c).Adj Q a) :
    k12IsolationNumber H ≤ k - 1 := by
  -- 1. Identify the third port `lam` and basic degree/independence facts
  have hdeg2_iff : ∀ x : V, H.degree x = 2 ↔ x = p₁ ∨ x = p₂ ∨ x = p₃ := by
    intro x
    constructor
    · intro hx
      by_contra hno
      push Not at hno
      have := hcubic x hno.1 hno.2.1 hno.2.2
      omega
    · rintro (rfl | rfl | rfl) <;> assumption
  have hports_no_adj : ∀ x y : V, H.degree x = 2 → H.degree y = 2 → ¬ H.Adj x y := by
    intro x y hx hy hadj
    rcases (hdeg2_iff x).mp hx with rfl | rfl | rfl <;>
    rcases (hdeg2_iff y).mp hy with rfl | rfl | rfl
    · exact H.loopless.irrefl _ hadj
    · exact hports_indep.1 hadj
    · exact hports_indep.2.1 hadj
    · exact hports_indep.1 (H.symm.symm _ _ hadj)
    · exact H.loopless.irrefl _ hadj
    · exact hports_indep.2.2 hadj
    · exact hports_indep.2.1 (H.symm.symm _ _ hadj)
    · exact hports_indep.2.2 (H.symm.symm _ _ hadj)
    · exact H.loopless.irrefl _ hadj
  have hex_lam : ∃ lam : V, lam ≠ P ∧ lam ≠ Q ∧ H.degree lam = 2 ∧
      ∀ x : V, x ≠ P → x ≠ Q → x ≠ lam → H.degree x = 3 := by
    rcases (hdeg2_iff P).mp hP with hPp1 | hPp2 | hPp3 <;>
    rcases (hdeg2_iff Q).mp hQ with hQp1 | hQp2 | hQp3
    · exact (hPQ (hPp1.trans hQp1.symm)).elim
    · exact ⟨p₃, hPp1 ▸ h13.symm, hQp2 ▸ h23.symm, hp₃,
        fun x hx1 hx2 hx3 => hcubic x (hPp1 ▸ hx1) (hQp2 ▸ hx2) hx3⟩
    · exact ⟨p₂, hPp1 ▸ h12.symm, hQp3 ▸ h23, hp₂,
        fun x hx1 hx3 hx2 => hcubic x (hPp1 ▸ hx1) hx2 (hQp3 ▸ hx3)⟩
    · exact ⟨p₃, hPp2 ▸ h23.symm, hQp1 ▸ h13.symm, hp₃,
        fun x hx2 hx1 hx3 => hcubic x (hQp1 ▸ hx1) (hPp2 ▸ hx2) hx3⟩
    · exact (hPQ (hPp2.trans hQp2.symm)).elim
    · exact ⟨p₁, hPp2 ▸ h12, hQp3 ▸ h13, hp₁,
        fun x hx2 hx3 hx1 => hcubic x hx1 (hPp2 ▸ hx2) (hQp3 ▸ hx3)⟩
    · exact ⟨p₂, hPp3 ▸ h23, hQp1 ▸ h12.symm, hp₂,
        fun x hx3 hx1 hx2 => hcubic x (hQp1 ▸ hx1) hx2 (hPp3 ▸ hx3)⟩
    · exact ⟨p₁, hPp3 ▸ h13, hQp2 ▸ h12, hp₁,
        fun x hx3 hx2 hx1 => hcubic x hx1 (hQp2 ▸ hx2) (hPp3 ▸ hx3)⟩
    · exact (hPQ (hPp3.trans hQp3.symm)).elim
  obtain ⟨lam, hlamP, hlamQ, hdeg_lam, hcubic'⟩ := hex_lam
  -- 2. Structure of the crossing square {P, Q, u, a}
  let F := crossingGraph H c
  let N := noncrossingGraph H c
  have hPu_ne : P ≠ u := F.ne_of_adj hPu
  have hPa_ne : P ≠ a := F.ne_of_adj hPa
  have hQu_ne : Q ≠ u := (F.ne_of_adj huQ).symm
  have hQa_ne : Q ≠ a := F.ne_of_adj hQa
  have hua_ne : u ≠ a := ha_ne_u.symm
  have ha_deg : H.degree a = 3 := by
    by_contra hne
    have ha2 : H.degree a = 2 := by
      by_contra hne2
      have h3 := hcubic' a hPa_ne.symm hQa_ne.symm (fun h => hne2 (h ▸ hdeg_lam))
      exact hne h3
    exact hports_no_adj P a hP ha2 hPa.1
  have hN_P : H.neighborFinset P = {u, a} :=
    neighborFinset_eq_pair_of_deg_two hP hua_ne hPu.1 hPa.1
  have hN_Q : H.neighborFinset Q = {u, a} :=
    neighborFinset_eq_pair_of_deg_two hQ hua_ne (H.symm.symm _ _ huQ.1) hQa.1
  have hFP_nbr : F.neighborFinset P = {u, a} :=
    neighborFinset_eq_pair_of_deg_two hdP hua_ne hPu hPa
  have hFQ_nbr : F.neighborFinset Q = {u, a} :=
    neighborFinset_eq_pair_of_deg_two hdQ hua_ne (F.symm.symm _ _ huQ) hQa
  have hFu_nbr : F.neighborFinset u = {P, Q} :=
    neighborFinset_eq_pair_of_deg_two hdu hPQ (F.symm.symm _ _ hPu) huQ
  have hnot_PQ : ¬ H.Adj P Q := hports_no_adj P Q hP hQ
  have hnot_ua : ¬ H.Adj u a := not_adj_of_cliqueFree_three htf (H.symm.symm _ _ hPu.1) hPa.1
  -- Prove a is high (F.degree a = 3)
  have hFa3 : F.degree a = 3 := by
    have hbasic := (maxCut_basic_degree hmax a).2.1 ha_deg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hbasic
    rcases hbasic.1 with hFa2 | hFa3
    · exfalso
      have hFa_nbr : F.neighborFinset a = {P, Q} :=
        neighborFinset_eq_pair_of_deg_two hFa2 hPQ (F.symm.symm _ _ hPa) (F.symm.symm _ _ hQa)
      let U4 : Finset V := {P, Q, u, a}
      have hclosed : ∀ x ∈ U4, ∀ y : V, F.Adj x y → y ∈ U4 := by
        intro x hx y hxy
        have hymem : y ∈ F.neighborFinset x := (SimpleGraph.mem_neighborFinset F x y).mpr hxy
        simp only [U4, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · rw [hFP_nbr] at hymem; simp only [Finset.mem_insert, Finset.mem_singleton] at hymem
          rcases hymem with rfl | rfl <;> simp [U4]
        · rw [hFQ_nbr] at hymem; simp only [Finset.mem_insert, Finset.mem_singleton] at hymem
          rcases hymem with rfl | rfl <;> simp [U4]
        · rw [hFu_nbr] at hymem; simp only [Finset.mem_insert, Finset.mem_singleton] at hymem
          rcases hymem with rfl | rfl <;> simp [U4]
        · rw [hFa_nbr] at hymem; simp only [Finset.mem_insert, Finset.mem_singleton] at hymem
          rcases hymem with rfl | rfl <;> simp [U4]
      have hFconn : F.Connected := (maxCut_connected_iff hmax).mp hconn
      obtain ⟨w⟩ := hFconn.preconnected P lam
      have hlam_in : lam ∈ U4 := by
        suffices h : ∀ {x y : V}, F.Walk x y → x ∈ U4 → y ∈ U4 from h w (by simp [U4])
        intro x y p
        induction p with
        | nil => exact id
        | cons hadj _ ih => intro hx; exact ih (hclosed _ hx _ hadj)
      simp only [U4, Finset.mem_insert, Finset.mem_singleton] at hlam_in
      rcases hlam_in with h | h | h | h
      · exact hlamP h
      · exact hlamQ h
      · rw [h] at hdeg_lam; omega
      · rw [h] at hdeg_lam; omega
    · exact hFa3
  -- Third crossing neighbor `t` of `a`, and noncrossing mate `cm` of `u`
  obtain ⟨t, htP, htQ, hFat, hFa_nbr⟩ :=
    exists_third_neighbor hFa3 hPQ (F.symm.symm _ _ hPa) (F.symm.symm _ _ hQa)
  have hN_a : H.neighborFinset a = {P, Q, t} := by
    have hsub : F.neighborFinset a ⊆ H.neighborFinset a := fun x hx => by
      rw [SimpleGraph.mem_neighborFinset] at hx ⊢; exact hx.1
    have heq := Finset.eq_of_subset_of_card_le hsub (by
      rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree,
        hFa3, ha_deg])
    rw [← heq, hFa_nbr]
  obtain ⟨cm, hcmP, hcmQ, hHucm, hN_u⟩ :=
    exists_third_neighbor hu hPQ (H.symm.symm _ _ hPu.1) huQ.1
  have hNucm : N.Adj u cm := by
    refine ⟨hHucm, ?_⟩
    by_contra hne
    have hcm_in : cm ∈ F.neighborFinset u := (SimpleGraph.mem_neighborFinset F u cm).mpr ⟨hHucm, hne⟩
    rw [hFu_nbr] at hcm_in
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcm_in
    rcases hcm_in with rfl | rfl
    · exact hcmP rfl
    · exact hcmQ rfl
  have hct_eq_cP : c t = c P := bool_eq_of_ne_ne hFat.2.symm hPa.2.symm
  have hccm_eq_cu : c cm = c u := hNucm.2.symm
  have hct_ne_ccm : c t ≠ c cm := by
    rw [hct_eq_cP, hccm_eq_cu]; exact hPu.2
  have ht_ne_u : t ≠ u := fun h => hct_ne_ccm (by rw [h, hccm_eq_cu])
  have ht_ne_a : t ≠ a := (F.ne_of_adj hFat).symm
  have hcm_ne_u : cm ≠ u := (H.ne_of_adj hHucm).symm
  have hcm_ne_a : cm ≠ a := fun h => hnot_ua (h ▸ hHucm)
  have ht_ne_cm : t ≠ cm := fun h => hct_ne_ccm (h ▸ rfl)
  -- Check that cm has H-degree 3, F-degree 2, N-degree 1, so cm ≠ lam and all edges outside u cross
  have hcm_N_ge1 : 1 ≤ N.degree cm := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨u, (SimpleGraph.mem_neighborFinset N cm u).mpr (N.symm.symm _ _ hNucm)⟩
  have hcm_F_ge2 : 2 ≤ F.degree cm := hnoleaf c hmax cm
  have hcm_H_ge3 : 3 ≤ H.degree cm := by
    have hsum : F.degree cm + N.degree cm = H.degree cm := degree_crossing_add_noncrossing H c cm
    omega
  have hcm_ne_lam : cm ≠ lam := fun h => by rw [h] at hcm_H_ge3; omega
  have hcm_H_deg : H.degree cm = 3 := hcubic' cm hcmP hcmQ hcm_ne_lam
  have hcm_out_cross : ∀ z : V, H.Adj cm z → z ≠ u → c z ≠ c cm := by
    intro z hHz hzu heq
    have hsub : ∀ x : V, H.degree x ≤ 3 := fun x => by
      by_cases h1 : x = P; · rw [h1, hP]; omega
      by_cases h2 : x = Q; · rw [h2, hQ]; omega
      by_cases h3 : x = lam; · rw [h3, hdeg_lam]; omega
      have := hcubic' x h1 h2 h3; omega
    exact hzu (maxCut_noncrossing_matching hsub hmax ⟨hHz, heq.symm⟩ (N.symm.symm _ _ hNucm))
  -- 3. Switch U4 = {P, Q, u, a} at loss 0 to force F.degree t = 3 (and hence t ≠ lam)
  let U4 : Finset V := {P, Q, u, a}
  have hlam_not4 : lam ∉ U4 := by
    simp only [U4, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hlamP, hlamQ, fun h => by rw [h] at hdeg_lam; omega, fun h => by rw [h] at hdeg_lam; omega⟩
  have ht_not4 : t ∉ U4 := by simp [U4, htP, htQ, ht_ne_u, ht_ne_a]
  have hcm_not4 : cm ∉ U4 := by simp [U4, hcmP, hcmQ, hcm_ne_u, hcm_ne_a]
  have hU4_loss0 : (∑ v ∈ U4, switchSlack H c v) -
      2 * (edgeCountIn F U4 : ℤ) + 2 * (edgeCountIn N U4 : ℤ) = 0 := by
    have hsum_sl : ∑ v ∈ U4, switchSlack H c v = 8 := by
      have hm1 : P ∉ ({Q, u, a} : Finset V) := by simp [hPQ, hPu_ne, hPa_ne]
      have hm2 : Q ∉ ({u, a} : Finset V) := by simp [hQu_ne, hQa_ne]
      rw [Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_pair hua_ne]
      have hsP := degree_crossing_add_noncrossing H c P
      have hsQ := degree_crossing_add_noncrossing H c Q
      have hsu := degree_crossing_add_noncrossing H c u
      have hsa := degree_crossing_add_noncrossing H c a
      dsimp only [F] at hFa3
      unfold switchSlack
      omega
    have hF_edges : edgeCountIn F U4 = 4 := by
      have h2e := two_mul_edgeCountIn F U4
      have hm1 : P ∉ ({Q, u, a} : Finset V) := by simp [hPQ, hPu_ne, hPa_ne]
      have hm2 : Q ∉ ({u, a} : Finset V) := by simp [hQu_ne, hQa_ne]
      rw [Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_pair hua_ne] at h2e
      have h1 : (F.neighborFinset P ∩ U4).card = 2 := by
        rw [hFP_nbr]
        have hsub : ({u, a} : Finset V) ⊆ U4 := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> simp [U4]
        rw [Finset.inter_eq_left.mpr hsub, Finset.card_pair hua_ne]
      have h2 : (F.neighborFinset Q ∩ U4).card = 2 := by
        rw [hFQ_nbr]
        have hsub : ({u, a} : Finset V) ⊆ U4 := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> simp [U4]
        rw [Finset.inter_eq_left.mpr hsub, Finset.card_pair hua_ne]
      have h3 : (F.neighborFinset u ∩ U4).card = 2 := by
        rw [hFu_nbr]
        have hsub : ({P, Q} : Finset V) ⊆ U4 := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> simp [U4]
        rw [Finset.inter_eq_left.mpr hsub, Finset.card_pair hPQ]
      have h4 : (F.neighborFinset a ∩ U4).card = 2 := by
        rw [hFa_nbr]
        have : ({P, Q, t} : Finset V) ∩ U4 = {P, Q} := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl, hx⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact (ht_not4 hx).elim
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, by simp [U4]⟩
            · exact ⟨Or.inr (Or.inl rfl), by simp [U4]⟩
        rw [this, Finset.card_pair hPQ]
      omega
    have hN_edges : edgeCountIn N U4 = 0 := by
      apply edgeCountIn_eq_zero_of_indep
      intro x hx y hy hnc
      simp only [U4, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
      · exact N.loopless.irrefl _ hnc
      · exact hnot_PQ hnc.1
      · exact hPu.2 hnc.2
      · exact hPa.2 hnc.2
      · exact hnot_PQ (H.symm.symm _ _ hnc.1)
      · exact N.loopless.irrefl _ hnc
      · exact huQ.2 hnc.2.symm
      · exact hQa.2 hnc.2
      · exact hPu.2 hnc.2.symm
      · exact huQ.2 hnc.2
      · exact N.loopless.irrefl _ hnc
      · exact hnot_ua hnc.1
      · exact hPa.2 hnc.2.symm
      · exact hQa.2 hnc.2.symm
      · exact hnot_ua (H.symm.symm _ _ hnc.1)
      · exact N.loopless.irrefl _ hnc
    rw [hsum_sl, hF_edges, hN_edges]
    norm_num
  have hmax' : IsMaxCut H (switchCut c U4) := isMaxCut_switchCut_of_loss_eq_zero hmax hU4_loss0
  have ht_only_a : ∀ x ∈ U4, H.Adj t x → x = a := by
    intro x hx htx
    have htmem : t ∈ H.neighborFinset x := (SimpleGraph.mem_neighborFinset H x t).mpr (H.symm.symm _ _ htx)
    simp only [U4, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · rw [hN_P] at htmem; simp only [Finset.mem_insert, Finset.mem_singleton] at htmem
      rcases htmem with h | h
      · exact (ht_ne_u h).elim
      · exact (ht_ne_a h).elim
    · rw [hN_Q] at htmem; simp only [Finset.mem_insert, Finset.mem_singleton] at htmem
      rcases htmem with h | h
      · exact (ht_ne_u h).elim
      · exact (ht_ne_a h).elim
    · rw [hN_u] at htmem; simp only [Finset.mem_insert, Finset.mem_singleton] at htmem
      rcases htmem with h | h | h
      · exact (htP h).elim
      · exact (htQ h).elim
      · exact (ht_ne_cm h).elim
    · rfl
  have hFt3 : F.degree t = 3 := by
    let F' := crossingGraph H (switchCut c U4)
    have hF't_sub : F'.neighborFinset t ⊆ F.neighborFinset t \ {a} := by
      intro x hx
      rw [SimpleGraph.mem_neighborFinset] at hx
      rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      have hxa : x ≠ a := by
        intro h; rw [h] at hx
        have hcol := hx.2
        have ha_in4 : a ∈ U4 := by simp [U4]
        simp only [switchCut, ht_not4, ha_in4, ↓reduceIte] at hcol
        exact hcol (bool_not_eq_of_ne hFat.2).symm
      have hx_not4 : x ∉ U4 := fun h => hxa (ht_only_a x h hx.1)
      have hcol : c t ≠ c x := by
        have := hx.2
        simpa [switchCut, ht_not4, hx_not4] using this
      exact ⟨⟨hx.1, hcol⟩, hxa⟩
    have ha_in_Ft : a ∈ F.neighborFinset t :=
      (SimpleGraph.mem_neighborFinset F t a).mpr (F.symm.symm _ _ hFat)
    have hle : F'.degree t + 1 ≤ F.degree t := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      have h1 := Finset.card_le_card hF't_sub
      have h2 := Finset.card_sdiff_add_card_inter (F.neighborFinset t) {a}
      have hint : F.neighborFinset t ∩ {a} = {a} := by simp [ha_in_Ft]
      rw [hint, Finset.card_singleton] at h2
      omega
    have hF'ge2 : 2 ≤ F'.degree t := hnoleaf (switchCut c U4) hmax' t
    have ht_le3 : F.degree t ≤ 3 := by
      have hsum : F.degree t + N.degree t = H.degree t := degree_crossing_add_noncrossing H c t
      have hHle : H.degree t ≤ 3 := by
        by_cases h : t = lam
        · rw [h, hdeg_lam]; omega
        · have := hcubic' t htP htQ h; omega
      omega
    omega
  have ht_ne_lam : t ≠ lam := by
    intro h
    have hH2 : H.degree t = 2 := by rw [h]; exact hdeg_lam
    have hsum : F.degree t + N.degree t = H.degree t := degree_crossing_add_noncrossing H c t
    omega
  have ht_H_deg : H.degree t = 3 := hcubic' t htP htQ ht_ne_lam
  have ht_all_cross : ∀ z : V, H.Adj t z → c z ≠ c t := by
    intro z htz heq
    have hNge1 : 1 ≤ N.degree t := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨z, (SimpleGraph.mem_neighborFinset N t z).mpr ⟨htz, heq.symm⟩⟩
    have hsum : F.degree t + N.degree t = H.degree t := degree_crossing_add_noncrossing H c t
    omega
  -- 4. Branch on whether H.Adj t cm
  by_cases htc : H.Adj t cm
  · -- Case 2: H.Adj t cm
    obtain ⟨T, hTa, hTcm, hHtT, hN_t⟩ :=
      exists_third_neighbor ht_H_deg hcm_ne_a.symm (H.symm.symm _ _ hFat.1) htc
    obtain ⟨C, hCu, hCt, hHcmC, hN_cm⟩ :=
      exists_third_neighbor hcm_H_deg ht_ne_u.symm (H.symm.symm _ _ hHucm) (H.symm.symm _ _ htc)
    have hTC : T ≠ C := fun h => not_adj_of_cliqueFree_three htf htc (h ▸ hHcmC) hHtT
    have hT_ne_t : T ≠ t := (H.ne_of_adj hHtT).symm
    have hC_ne_cm : C ≠ cm := (H.ne_of_adj hHcmC).symm
    have hT_not6 : T ∉ ({P, Q, u, a, t, cm} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨?_, ?_, ?_, hTa, hT_ne_t, hTcm⟩
      · intro h; rw [h] at hHtT
        have hmem : t ∈ ({u, a} : Finset V) := hN_P ▸ (SimpleGraph.mem_neighborFinset H P t).mpr (H.symm.symm _ _ hHtT)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h
        · exact ht_ne_u h
        · exact ht_ne_a h
      · intro h; rw [h] at hHtT
        have hmem : t ∈ ({u, a} : Finset V) := hN_Q ▸ (SimpleGraph.mem_neighborFinset H Q t).mpr (H.symm.symm _ _ hHtT)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h
        · exact ht_ne_u h
        · exact ht_ne_a h
      · intro h; rw [h] at hHtT
        have hmem : t ∈ ({P, Q, cm} : Finset V) := hN_u ▸ (SimpleGraph.mem_neighborFinset H u t).mpr (H.symm.symm _ _ hHtT)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h
        · exact htP h
        · exact htQ h
        · exact ht_ne_cm h
    have hC_not6 : C ∉ ({P, Q, u, a, t, cm} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨?_, ?_, hCu, ?_, hCt, hC_ne_cm⟩
      · intro h; rw [h] at hHcmC
        have hmem : cm ∈ ({u, a} : Finset V) := hN_P ▸ (SimpleGraph.mem_neighborFinset H P cm).mpr (H.symm.symm _ _ hHcmC)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h
        · exact hcm_ne_u h
        · exact hcm_ne_a h
      · intro h; rw [h] at hHcmC
        have hmem : cm ∈ ({u, a} : Finset V) := hN_Q ▸ (SimpleGraph.mem_neighborFinset H Q cm).mpr (H.symm.symm _ _ hHcmC)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h
        · exact hcm_ne_u h
        · exact hcm_ne_a h
      · intro h; rw [h] at hHcmC
        have hmem : cm ∈ ({P, Q, t} : Finset V) := hN_a ▸ (SimpleGraph.mem_neighborFinset H a cm).mpr (H.symm.symm _ _ hHcmC)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h
        · exact hcmP h
        · exact hcmQ h
        · exact ht_ne_cm h.symm
    have hlam_not6 : lam ∉ ({P, Q, u, a, t, cm} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      have h4 : lam ≠ P ∧ lam ≠ Q ∧ lam ≠ u ∧ lam ≠ a := by simpa [U4] using hlam_not4
      exact ⟨h4.1, h4.2.1, h4.2.2.1, h4.2.2.2, ht_ne_lam.symm, hcm_ne_lam.symm⟩
    have hk3 : 3 ≤ k := by
      let U6 : Finset V := {P, Q, u, a, t, cm}
      have hU6_card : U6.card = 6 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [ht_ne_cm]
        · simp [ht_ne_a.symm, hcm_ne_a.symm]
        · simp [hua_ne, ht_ne_u.symm, hcm_ne_u.symm]
        · simp [hQu_ne, hQa_ne, htQ.symm, hcmQ.symm]
        · simp [hPQ, hPu_ne, hPa_ne, htP.symm, hcmP.symm]
      let U8 : Finset V := insert T (insert C U6)
      have hU8_card : U8.card = 8 := by
        have hT_not_C6 : T ∉ insert C U6 := by
          rw [Finset.mem_insert, not_or]
          exact ⟨hTC, hT_not6⟩
        rw [Finset.card_insert_of_notMem hT_not_C6, Finset.card_insert_of_notMem hC_not6, hU6_card]
      have hle : 8 ≤ Fintype.card V := by
        rw [← hU8_card, ← Finset.card_univ]; exact Finset.card_le_card (Finset.subset_univ _)
      omega
    obtain ⟨hRsep, hRext, hRconn⟩ := case2_R_properties H hconn P Q u a t cm T C lam
      hPQ hPu_ne hPa_ne htP.symm hcmP.symm hQu_ne hQa_ne htQ.symm hcmQ.symm
      hua_ne ht_ne_u.symm hcm_ne_u.symm ht_ne_a.symm hcm_ne_a.symm ht_ne_cm
      hT_not6 hC_not6 hTC hN_P hN_Q hN_u hN_a hN_t hN_cm hcubic' huni
    by_cases hlamT : lam = T
    · subst hlamT
      exact endport_pendant_case2b_symm hHY hOnePole H htf k hk3 hcard
        P Q u a t cm lam C
        hPQ hPu_ne hPa_ne htP.symm hcmP.symm hQu_ne hQa_ne htQ.symm hcmQ.symm
        hua_ne ht_ne_u.symm hcm_ne_u.symm ht_ne_a.symm hcm_ne_a.symm ht_ne_cm
        hT_not6 hC_not6 hTC hN_P hN_Q hN_u hN_a hN_t hN_cm hdeg_lam hcubic'
        hRsep hRconn
    · by_cases hlamC : lam = C
      · subst hlamC
        let U6a : Finset V := {P, Q, u, a, t, cm}
        let U6b : Finset V := {P, Q, a, u, cm, t}
        have hUeq : U6b = U6a := by
          ext x
          simp only [U6a, U6b, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
          · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
        have hT_not_b : lam ∉ U6b := hUeq ▸ hC_not6
        have hC_not_b : T ∉ U6b := hUeq ▸ hT_not6
        let eU : {v : V // v ∉ U6b} ≃ {v : V // v ∉ U6a} :=
          { toFun := fun v => ⟨v.1, hUeq ▸ v.2⟩
            invFun := fun v => ⟨v.1, hUeq.symm ▸ v.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        have hRsep_b : ∀ d : {v : V // v ∉ U6b} → Bool,
            IsMaxCut (H.induce {v : V | v ∉ U6b}) d →
            d ⟨lam, hT_not_b⟩ ≠ d ⟨T, hC_not_b⟩ := by
          intro d hd
          let d' : {v : V // v ∉ U6a} → Bool := fun v => d (eU.symm v)
          have hcut_eq : ∀ f : {v : V // v ∉ U6a} → Bool,
              cutSize (H.induce {v : V | v ∉ U6a}) f =
              cutSize (H.induce {v : V | v ∉ U6b}) (fun v => f (eU v)) := by
            intro f
            unfold cutSize
            refine Finset.card_bij (fun e _ => e.map eU.symm) ?_ ?_ ?_
            · intro e he
              rw [SimpleGraph.mem_edgeFinset] at he ⊢
              induction e using Sym2.ind with
              | _ x y =>
                rw [SimpleGraph.mem_edgeSet] at he
                rw [Sym2.map_mk, SimpleGraph.mem_edgeSet]
                simpa [eU] using he
            · intro e₁ _ e₂ _ heq
              exact Sym2.map.injective eU.symm.injective heq
            · intro e he
              rw [SimpleGraph.mem_edgeFinset] at he
              induction e using Sym2.ind with
              | _ x y =>
                rw [SimpleGraph.mem_edgeSet] at he
                refine ⟨s(eU x, eU y), ?_, by simp [eU]⟩
                rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
                exact he
          have hd' : IsMaxCut (H.induce {v : V | v ∉ U6a}) d' := by
            intro f
            rw [hcut_eq f, hcut_eq d']
            convert hd (fun v => f (eU v)) using 2
            exact funext fun v => by simp [d']
          have hsep := hRsep d' hd'
          simpa [d', eU] using hsep.symm
        have hRconn_b : (H.induce {v : V | v ∉ U6b}).Connected := by
          apply connected_of_proj hRconn eU.symm eU.symm.surjective
          intro x y hxy
          exact SimpleGraph.Adj.reachable hxy
        have hN_P' : H.neighborFinset P = {a, u} := by rw [hN_P, Finset.pair_comm]
        have hN_Q' : H.neighborFinset Q = {a, u} := by rw [hN_Q, Finset.pair_comm]
        exact endport_pendant_case2b_symm hHY hOnePole H htf k hk3 hcard
          P Q a u cm t lam T
          hPQ hPa_ne hPu_ne hcmP.symm htP.symm hQa_ne hQu_ne hcmQ.symm htQ.symm
          hua_ne.symm hcm_ne_a.symm ht_ne_a.symm hcm_ne_u.symm ht_ne_u.symm ht_ne_cm.symm
          hT_not_b hC_not_b hTC.symm hN_P' hN_Q' hN_a hN_u hN_cm hN_t hdeg_lam hcubic'
          hRsep_b hRconn_b
      · -- Subcase 2a: lam ∉ {T, C}
        exact endport_pendant_case2a hHY H htf k hk3 hcard
          P Q u a t cm T C lam
          hPQ hPu_ne hPa_ne htP.symm hcmP.symm hQu_ne hQa_ne htQ.symm hcmQ.symm
          hua_ne ht_ne_u.symm hcm_ne_u.symm ht_ne_a.symm hcm_ne_a.symm ht_ne_cm
          hT_not6 hC_not6 hlam_not6 hTC hlamT hlamC
          hN_P hN_Q hN_u hN_a hN_t hN_cm hdeg_lam hcubic' hnoleaf
          hRsep hRext hRconn
  · -- Case 1: ¬ H.Adj t cm
    exact endport_pendant_case1 hOnePole H hconn htf k hk hcard c
      P Q u a t cm lam hPQ hPu_ne hPa_ne hQu_ne hQa_ne hua_ne
      ht_not4 hcm_not4 hlam_not4 ht_ne_cm ht_ne_lam hcm_ne_lam
      hN_P hN_Q hN_u hN_a hdeg_lam hcubic' hct_ne_ccm ht_all_cross hcm_out_cross htc
