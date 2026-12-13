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

private lemma bool_eq_of_ne_ne {a b c : Bool} (h1 : b ≠ a) (h2 : c ≠ a) : b = c := by
  cases a <;> cases b <;> cases c <;> simp_all

private lemma bool_eq_of_ne_right {a b c : Bool} (h1 : b ≠ c) (h2 : c ≠ a) : b = a := by
  cases a <;> cases b <;> cases c <;> simp_all

private lemma bool_not_ne_not {a b : Bool} (h : a ≠ b) : (!a) ≠ (!b) := by
  cases a <;> cases b <;> simp_all

private lemma bool_not_ne_of_eq {a b : Bool} (h : a = b) : (!a) ≠ b := by
  cases a <;> cases b <;> simp_all

private lemma bool_not_eq_of_ne {a b : Bool} (h : a ≠ b) : (!a) = b := by
  cases a <;> cases b <;> simp_all

/-!
# Section 6 (Core): Distinct Exterior Neighbors (`prop:endport-distinct`)

This module formalizes the core building blocks of Section 6 (`prop:endport-distinct`)
of `paper.tex`:
1. Standing setup (`EndportDistinctBase`, `EndportDistinctCtx`) and frozen core
   (`endportDistinct_frozen_core`).
2. Cost lower bounds (L1)–(L3) (`endportDistinct_L1`, `endportDistinct_L2`, `endportDistinct_L3`).
3. Small triples of `J` (`endportDistinct_small_triple`).
4. Identification lift (`identGraph`, `endportDistinct_ident_lift`).
5. Case 1 (`endportDistinct_case1`).
6. Subcase 2.0 (`endportDistinct_case2_0`).
7. Subcase 2.1 (`endportDistinct_case2_1`).
-/

/-! ## 1. General Graph Helpers: Henning–Yeo Transfer, Odd Bipartite, `identGraph`, `attachX` -/

/-- Exact statement of the `atMostOne_ge4` Henning–Yeo Theorem 2 hypothesis parameterized on `Fin n`. -/
abbrev HYHypothesis : Prop :=
  ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
    H.Connected → (∀ v : Fin n, 2 ≤ H.degree v) → (∃ v : Fin n, 3 ≤ H.degree v) →
    (∀ C₁ C₂ : (lowSubgraph H).ConnectedComponent,
      4 ≤ (lowCompVerts H C₁).card → 4 ≤ (lowCompVerts H C₂).card → C₁ = C₂) →
    2 * totalDominationNumber H ≤ n + hyChargedCount H

/-- A graph with no low triple has no low component of size ≥ 4, so `atMostOne_ge4` holds vacuously. -/
lemma atMostOne_ge4_of_no_low_triple {W : Type*} [Fintype W] [DecidableEq W]
    {M : SimpleGraph W} [DecidableRel M.Adj]
    (hno : ∀ y : W, M.degree y = 2 → ∀ u w : W, M.Adj y u → M.Adj y w →
      M.degree u = 2 → M.degree w = 2 → u = w) :
    ∀ C₁ C₂ : (lowSubgraph M).ConnectedComponent,
      4 ≤ (lowCompVerts M C₁).card → 4 ≤ (lowCompVerts M C₂).card → C₁ = C₂ := by
  intro C₁ _ h1 _
  have hle := lowCompVerts_card_le_two_of_no_low_triple hno C₁
  omega

/-- Transfer the `atMostOne_ge4` Henning–Yeo Theorem 2 bound from `Fin n` to any finite type `W`. -/
lemma hy_bound {W : Type*} [Fintype W] [DecidableEq W]
    (M : SimpleGraph W) [DecidableRel M.Adj]
    (hHY : HYHypothesis)
    (hconn : M.Connected) (hmin : ∀ v : W, 2 ≤ M.degree v)
    (hhigh : ∃ v : W, 3 ≤ M.degree v)
    (hatMostOne : ∀ C₁ C₂ : (lowSubgraph M).ConnectedComponent,
      4 ≤ (lowCompVerts M C₁).card → 4 ≤ (lowCompVerts M C₂).card → C₁ = C₂) :
    2 * totalDominationNumber M ≤ Fintype.card W + hyChargedCount M := by
  let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let M' : SimpleGraph (Fin (Fintype.card W)) :=
    { Adj := fun i j => M.Adj (e.symm i) (e.symm j)
      symm := ⟨fun _ _ h => M.symm.symm _ _ h⟩
      loopless := ⟨fun i h => M.loopless.irrefl _ h⟩ }
  let _ : DecidableRel M'.Adj := fun i j => inferInstanceAs (Decidable (M.Adj (e.symm i) (e.symm j)))
  let iso : M ≃g M' :=
    { toEquiv := e
      map_rel_iff' := fun {a b} => by
        dsimp [M']
        rw [e.symm_apply_apply, e.symm_apply_apply] }
  have hconn' : M'.Connected := by
    have : Nonempty (Fin (Fintype.card W)) := ⟨e hconn.nonempty.some⟩
    refine ⟨fun i j => ?_⟩
    obtain ⟨w⟩ := hconn.preconnected (e.symm i) (e.symm j)
    have hmap := w.map iso.toHom
    simpa [iso] using hmap.reachable
  have hmin' : ∀ i : Fin (Fintype.card W), 2 ≤ M'.degree i := by
    intro i
    have hdeg : M.degree (e.symm i) = M'.degree i := iso.symm.degree_eq i
    have := hmin (e.symm i)
    omega
  have hhigh' : ∃ i : Fin (Fintype.card W), 3 ≤ M'.degree i := by
    obtain ⟨v, hv⟩ := hhigh
    refine ⟨e v, ?_⟩
    have hdeg := iso.degree_eq v
    dsimp [iso] at hdeg
    omega
  have hatMostOne' : ∀ C₁ C₂ : (lowSubgraph M').ConnectedComponent,
      4 ≤ (lowCompVerts M' C₁).card → 4 ≤ (lowCompVerts M' C₂).card → C₁ = C₂ := by
    intro C₁' C₂' h1' h2'
    let eComp := connectedComponentEquivOfIso (lowSubgraphIso iso)
    have hcard : ∀ C' : (lowSubgraph M').ConnectedComponent,
        (lowCompVerts M (eComp.symm C')).card = (lowCompVerts M' C').card := by
      intro C'
      have h := lowCompVerts_iso iso (eComp.symm C')
      change lowCompVerts M' (eComp (eComp.symm C')) =
        (lowCompVerts M (eComp.symm C')).map iso.toEquiv.toEmbedding at h
      rw [eComp.apply_symm_apply] at h
      rw [h, Finset.card_map]
    have h1 : 4 ≤ (lowCompVerts M (eComp.symm C₁')).card := by rw [hcard]; exact h1'
    have h2 : 4 ≤ (lowCompVerts M (eComp.symm C₂')).card := by rw [hcard]; exact h2'
    have heq := hatMostOne (eComp.symm C₁') (eComp.symm C₂') h1 h2
    exact eComp.symm.injective heq
  have hbound := hHY (Fintype.card W) M' hconn' hmin' hhigh' hatMostOne'
  rw [totalDominationNumber_iso iso, hyChargedCount_iso iso]
  exact hbound

/-- Any bipartite graph of odd order with minimum degree ≥ 2 has a vertex of degree ≥ 3. -/
lemma bipartite_odd_exists_deg_ge_three {W : Type*} [Fintype W] [DecidableEq W]
    (M : SimpleGraph W) [DecidableRel M.Adj] (col : W → Bool)
    (hbip : ∀ u v, M.Adj u v → col u ≠ col v)
    (hmin : ∀ v : W, 2 ≤ M.degree v)
    (hodd : Fintype.card W % 2 = 1) :
    ∃ v : W, 3 ≤ M.degree v := by
  by_contra hno
  push Not at hno
  have hreg : ∀ v : W, M.degree v = 2 := fun v => by
    have h1 := hmin v
    have h2 := hno v
    omega
  let T := Finset.univ.filter (fun v : W => col v = true)
  let F := Finset.univ.filter (fun v : W => col v = false)
  have hdisj : Disjoint T F := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have h1 := (Finset.mem_filter.mp hv1).2
    have h2 := (Finset.mem_filter.mp hv2).2
    simp [h1] at h2
  have hunion : T ∪ F = Finset.univ := by
    ext v
    simp only [T, F, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases col v <;> simp
  have hcard : T.card + F.card = Fintype.card W := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hdegT : ∀ u ∈ T, M.degree u = ∑ v ∈ F, if M.Adj u v then 1 else 0 := by
    intro u hu
    have hcu : col u = true := (Finset.mem_filter.mp hu).2
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.sum_boole, Nat.cast_id]
    congr 1
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, F, Finset.mem_univ, true_and]
    constructor
    · intro hadj
      have hne := hbip u v hadj
      cases hcv : col v <;> simp_all
    · rintro ⟨_, hadj⟩
      exact hadj
  have hdegF : ∀ v ∈ F, M.degree v = ∑ u ∈ T, if M.Adj u v then 1 else 0 := by
    intro v hv
    have hcv : col v = false := (Finset.mem_filter.mp hv).2
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.sum_boole, Nat.cast_id]
    congr 1
    ext u
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, T, Finset.mem_univ, true_and]
    constructor
    · intro hadj
      have hne := hbip v u hadj
      refine ⟨?_, M.symm.symm _ _ hadj⟩
      cases hcu : col u <;> simp_all
    · rintro ⟨_, hadj⟩
      exact M.symm.symm _ _ hadj
  have hsum_eq : ∑ u ∈ T, M.degree u = ∑ v ∈ F, M.degree v := by
    calc ∑ u ∈ T, M.degree u
        = ∑ u ∈ T, ∑ v ∈ F, if M.Adj u v then 1 else 0 := Finset.sum_congr rfl hdegT
      _ = ∑ v ∈ F, ∑ u ∈ T, if M.Adj u v then 1 else 0 := Finset.sum_comm
      _ = ∑ v ∈ F, M.degree v := Finset.sum_congr rfl fun v hv => (hdegF v hv).symm
  have hsumT : ∑ u ∈ T, M.degree u = 2 * T.card := by
    calc ∑ u ∈ T, M.degree u = ∑ _u ∈ T, 2 := Finset.sum_congr rfl fun u _ => hreg u
      _ = 2 * T.card := by simp [mul_comm]
  have hsumF : ∑ v ∈ F, M.degree v = 2 * F.card := by
    calc ∑ v ∈ F, M.degree v = ∑ _v ∈ F, 2 := Finset.sum_congr rfl fun v _ => hreg v
      _ = 2 * F.card := by simp [mul_comm]
  omega

/-- Identify two vertices `x₁, x₂` in `F` into the vertex `x₁`, on `{w : W // w ≠ x₂}`
(suppressing parallel edges and self-loops). -/
def identGraph {W : Type*} [DecidableEq W] (F : SimpleGraph W) (x₁ x₂ : W) :
    SimpleGraph {w : W // w ≠ x₂} where
  Adj u v :=
    u ≠ v ∧
    if u.1 = x₁ then (F.Adj x₁ v.1 ∨ F.Adj x₂ v.1)
    else if v.1 = x₁ then (F.Adj u.1 x₁ ∨ F.Adj u.1 x₂)
    else F.Adj u.1 v.1
  symm := ⟨fun u v ⟨hne, h⟩ => by
    refine ⟨hne.symm, ?_⟩
    by_cases hu : u.1 = x₁
    · have hv : v.1 ≠ x₁ := fun hv => hne (Subtype.ext (hu.trans hv.symm))
      rw [if_pos hu] at h
      rw [if_neg hv, if_pos hu]
      exact h.imp (F.symm.symm _ _) (F.symm.symm _ _)
    · by_cases hv : v.1 = x₁
      · rw [if_neg hu, if_pos hv] at h
        rw [if_pos hv]
        exact h.imp (F.symm.symm _ _) (F.symm.symm _ _)
      · rw [if_neg hu, if_neg hv] at h
        rw [if_neg hv, if_neg hu]
        exact F.symm.symm _ _ h⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

instance instDecidableRelIdentGraph {W : Type*} [DecidableEq W]
    (F : SimpleGraph W) [DecidableRel F.Adj] (x₁ x₂ : W) :
    DecidableRel (identGraph F x₁ x₂).Adj := fun u v => by
  dsimp [identGraph]
  infer_instance

lemma identGraph_card {W : Type*} [Fintype W] [DecidableEq W] (x₂ : W) :
    Fintype.card {w : W // w ≠ x₂} + 1 = Fintype.card W := by
  have h := Fintype.card_subtype_compl (fun w : W => w = x₂)
  simp only [Fintype.card_unique] at h
  change Fintype.card {w : W // w ≠ x₂} = Fintype.card W - 1 at h
  have hpos : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr ⟨x₂⟩
  omega

lemma identGraph_bipartite {W : Type*} [DecidableEq W]
    {F : SimpleGraph W} {col : W → Bool}
    (hbip : ∀ u v, F.Adj u v → col u ≠ col v)
    {x₁ x₂ : W} (hcol : col x₁ = col x₂)
    {u v : {w : W // w ≠ x₂}} (h : (identGraph F x₁ x₂).Adj u v) :
    col u.1 ≠ col v.1 := by
  obtain ⟨_, hadj⟩ := h
  by_cases hu : u.1 = x₁
  · rw [if_pos hu] at hadj
    rw [hu]
    rcases hadj with h1 | h2
    · exact hbip x₁ v.1 h1
    · rw [hcol]; exact hbip x₂ v.1 h2
  · by_cases hv : v.1 = x₁
    · rw [if_neg hu, if_pos hv] at hadj
      rw [hv]
      rcases hadj with h1 | h2
      · exact hbip u.1 x₁ h1
      · rw [hcol]; exact hbip u.1 x₂ h2
    · rw [if_neg hu, if_neg hv] at hadj
      exact hbip u.1 v.1 hadj

lemma identGraph_connected {W : Type*} [DecidableEq W]
    {F : SimpleGraph W} (hconn : F.Connected) {x₁ x₂ : W} (hne : x₁ ≠ x₂) :
    (identGraph F x₁ x₂).Connected := by
  let q : {w : W // w ≠ x₂} := ⟨x₁, hne⟩
  have : Nonempty {w : W // w ≠ x₂} := ⟨q⟩
  let f : W → {w : W // w ≠ x₂} := fun w => if hw : w = x₂ then q else ⟨w, hw⟩
  have hstep : ∀ u v : W, F.Adj u v → (identGraph F x₁ x₂).Reachable (f u) (f v) := by
    intro u v huv
    by_cases hu : u = x₂ <;> by_cases hv : v = x₂
    · subst hu; subst hv; exact (F.loopless.irrefl _ huv).elim
    · simp only [f, hu, hv, ↓reduceDIte]
      by_cases hv1 : v = x₁
      · subst hv1; exact SimpleGraph.Reachable.refl q
      · apply SimpleGraph.Adj.reachable
        refine ⟨fun heq => hv1 (congrArg Subtype.val heq).symm, ?_⟩
        simp only [q, ↓reduceIte]
        exact Or.inr (hu ▸ huv)
    · simp only [f, hu, hv, ↓reduceDIte]
      by_cases hu1 : u = x₁
      · subst hu1; exact SimpleGraph.Reachable.refl q
      · apply SimpleGraph.Adj.reachable
        refine ⟨fun heq => hu1 (congrArg Subtype.val heq), ?_⟩
        simp only [q, hu1, ↓reduceIte]
        exact Or.inr (hv ▸ huv)
    · simp only [f, hu, hv, ↓reduceDIte]
      apply SimpleGraph.Adj.reachable
      refine ⟨fun heq => F.ne_of_adj huv (congrArg Subtype.val heq), ?_⟩
      by_cases hu1 : u = x₁
      · subst hu1; simp [huv]
      · by_cases hv1 : v = x₁
        · subst hv1; simp [hu1, huv]
        · simp [hu1, hv1, huv]
  refine ⟨fun u v => ?_⟩
  obtain ⟨p⟩ := hconn.preconnected u.1 v.1
  have hreach : ∀ {s t : W}, F.Walk s t → (identGraph F x₁ x₂).Reachable (f s) (f t) := by
    intro s t w
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons h _ ih => exact (hstep _ _ h).trans ih
  have hfu : f u.1 = u := by dsimp [f]; rw [dif_neg u.2]
  have hfv : f v.1 = v := by dsimp [f]; rw [dif_neg v.2]
  rw [← hfu, ← hfv]
  exact hreach p

lemma identGraph_degree_merged {W : Type*} [Fintype W] [DecidableEq W]
    (F : SimpleGraph W) [DecidableRel F.Adj] {x₁ x₂ : W} (hne : x₁ ≠ x₂)
    (hnadj : ¬ F.Adj x₁ x₂) :
    (identGraph F x₁ x₂).degree ⟨x₁, hne⟩ =
      ((F.neighborFinset x₁) ∪ (F.neighborFinset x₂)).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
  · intro v hv
    rw [SimpleGraph.mem_neighborFinset] at hv
    obtain ⟨_, hadj⟩ := hv
    rw [if_pos rfl] at hadj
    rw [Finset.mem_union, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
    exact hadj
  · intro v₁ _ v₂ _ heq
    exact Subtype.ext heq
  · intro w hw
    rw [Finset.mem_union, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hw
    have hw2 : w ≠ x₂ := by
      rintro rfl
      rcases hw with h1 | h2
      · exact hnadj h1
      · exact F.loopless.irrefl _ h2
    have hw1 : w ≠ x₁ := by
      rintro rfl
      rcases hw with h1 | h2
      · exact F.loopless.irrefl _ h1
      · exact hnadj (F.symm.symm _ _ h2)
    refine ⟨⟨w, hw2⟩, ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset]
    refine ⟨fun heq => hw1 (congrArg Subtype.val heq).symm, ?_⟩
    rw [if_pos rfl]
    exact hw

lemma identGraph_degree_other {W : Type*} [Fintype W] [DecidableEq W]
    (F : SimpleGraph W) [DecidableRel F.Adj] {x₁ x₂ : W} (hne : x₁ ≠ x₂)
    (v : {w : W // w ≠ x₂}) (hv1 : v.1 ≠ x₁) :
    (identGraph F x₁ x₂).degree v =
      F.degree v.1 - if F.Adj v.1 x₁ ∧ F.Adj v.1 x₂ then 1 else 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases hboth : F.Adj v.1 x₁ ∧ F.Adj v.1 x₂
  · rw [if_pos hboth]
    have hcard : ((identGraph F x₁ x₂).neighborFinset v).card =
        ((F.neighborFinset v.1).erase x₂).card := by
      refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
      · intro u hu
        rw [SimpleGraph.mem_neighborFinset] at hu
        obtain ⟨_, hadj⟩ := hu
        rw [if_neg hv1] at hadj
        rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset]
        refine ⟨u.2, ?_⟩
        by_cases hu1 : u.1 = x₁
        · rw [hu1]; exact hboth.1
        · rw [if_neg hu1] at hadj; exact hadj
      · intro u₁ _ u₂ _ heq; exact Subtype.ext heq
      · intro w hw
        rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw
        refine ⟨⟨w, hw.1⟩, ?_, rfl⟩
        rw [SimpleGraph.mem_neighborFinset]
        refine ⟨fun heq => F.ne_of_adj hw.2 (congrArg Subtype.val heq), ?_⟩
        rw [if_neg hv1]
        by_cases hw1 : w = x₁
        · rw [if_pos hw1]; exact Or.inl (hw1 ▸ hw.2)
        · rw [if_neg hw1]; exact hw.2
    rw [hcard, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr hboth.2)]
  · rw [if_neg hboth, Nat.sub_zero]
    by_cases h2 : F.Adj v.1 x₂
    · have h1 : ¬ F.Adj v.1 x₁ := fun h1 => hboth ⟨h1, h2⟩
      refine Finset.card_bij (fun u _ => if u.1 = x₁ then x₂ else u.1) ?_ ?_ ?_
      · intro u hu
        rw [SimpleGraph.mem_neighborFinset] at hu ⊢
        obtain ⟨_, hadj⟩ := hu
        rw [if_neg hv1] at hadj
        by_cases hu1 : u.1 = x₁
        · rw [if_pos hu1]; exact h2
        · rw [if_neg hu1] at hadj ⊢; exact hadj
      · intro u₁ _ u₂ _ heq
        by_cases h11 : u₁.1 = x₁ <;> by_cases h22 : u₂.1 = x₁
        · exact Subtype.ext (h11.trans h22.symm)
        · rw [if_pos h11, if_neg h22] at heq; exact (u₂.2 heq.symm).elim
        · rw [if_neg h11, if_pos h22] at heq; exact (u₁.2 heq).elim
        · rw [if_neg h11, if_neg h22] at heq; exact Subtype.ext heq
      · intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        by_cases hw2 : w = x₂
        · refine ⟨⟨x₁, hne⟩, ?_, by simp [hw2]⟩
          rw [SimpleGraph.mem_neighborFinset]
          refine ⟨fun heq => hv1 (congrArg Subtype.val heq), ?_⟩
          rw [if_neg hv1, if_pos rfl]
          exact Or.inr h2
        · have hw1 : w ≠ x₁ := fun h => h1 (h ▸ hw)
          refine ⟨⟨w, hw2⟩, ?_, by simp [hw1]⟩
          rw [SimpleGraph.mem_neighborFinset]
          refine ⟨fun heq => F.ne_of_adj hw (congrArg Subtype.val heq), ?_⟩
          rw [if_neg hv1, if_neg hw1]
          exact hw
    · refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
      · intro u hu
        rw [SimpleGraph.mem_neighborFinset] at hu ⊢
        obtain ⟨_, hadj⟩ := hu
        rw [if_neg hv1] at hadj
        by_cases hu1 : u.1 = x₁
        · rw [if_pos hu1] at hadj
          rcases hadj with ha | hb
          · exact hu1 ▸ ha
          · exact (h2 hb).elim
        · rw [if_neg hu1] at hadj; exact hadj
      · intro u₁ _ u₂ _ heq; exact Subtype.ext heq
      · intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        have hw2 : w ≠ x₂ := fun h => h2 (h ▸ hw)
        refine ⟨⟨w, hw2⟩, ?_, rfl⟩
        rw [SimpleGraph.mem_neighborFinset]
        refine ⟨fun heq => F.ne_of_adj hw (congrArg Subtype.val heq), ?_⟩
        rw [if_neg hv1]
        by_cases hw1 : w = x₁
        · rw [if_pos hw1]; exact Or.inl (hw1 ▸ hw)
        · rw [if_neg hw1]; exact hw

lemma attachX_connected {W : Type*} {G : SimpleGraph W} {A : Finset W}
    (hconn : G.Connected) (hA : A.Nonempty) :
    (attachX G A).Connected := by
  obtain ⟨a₀, ha₀⟩ := hA
  have : Nonempty (W ⊕ Fin 3) := ⟨Sum.inr 0⟩
  have hto0 : ∀ x : W ⊕ Fin 3, (attachX G A).Reachable x (Sum.inr 0) := by
    intro x
    cases x with
    | inl u =>
      have hwalk : ∀ {s t : W}, G.Walk s t → (attachX G A).Reachable (Sum.inl s) (Sum.inl t) := by
        intro s t p
        induction p with
        | nil => exact SimpleGraph.Reachable.refl _
        | cons hadj _ ih =>
          exact (SimpleGraph.Adj.reachable (show (attachX G A).Adj (Sum.inl _) (Sum.inl _) from hadj)).trans ih
      obtain ⟨p⟩ := hconn.preconnected u a₀
      exact (hwalk p).trans (SimpleGraph.Adj.reachable ⟨ha₀, rfl⟩)
    | inr i =>
      fin_cases i
      · exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable (by simp [attachX])
      · exact SimpleGraph.Adj.reachable (by simp [attachX])
  exact ⟨fun x y => (hto0 x).trans (hto0 y).symm⟩

/-- Attaching a triangle gadget `X` to a single vertex `c₀` of degree ≥ 2 eliminates all low
triples whenever every low triple of `G` contains `c₀`. -/
lemma attachX_singleton_no_low_triple {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (c₀ : W)
    (hdeg_c0 : 2 ≤ G.degree c₀)
    (hno : ∀ x y z : W, x ≠ z → G.Adj x y → G.Adj y z →
      G.degree x = 2 → G.degree y = 2 → G.degree z = 2 →
      x = c₀ ∨ y = c₀ ∨ z = c₀) :
    ∀ y : W ⊕ Fin 3, (attachX G {c₀}).degree y = 2 →
      ∀ x z : W ⊕ Fin 3, (attachX G {c₀}).Adj y x → (attachX G {c₀}).Adj y z →
        (attachX G {c₀}).degree x = 2 → (attachX G {c₀}).degree z = 2 → x = z := by
  intro y hy x z hyx hyz hdx hdz
  have hdeg0 : (attachX G {c₀}).degree (Sum.inr 0) = 3 := by
    rw [attachX_degree_inr_zero]; simp
  have hdegc0 : 3 ≤ (attachX G {c₀}).degree (Sum.inl c₀) := by
    rw [attachX_degree_inl]; simp; omega
  cases y with
  | inr i =>
    fin_cases i
    · change (attachX G {c₀}).degree (Sum.inr 0) = 2 at hy; omega
    · cases x with
      | inl _ => simp [attachX] at hyx
      | inr j =>
        cases z with
        | inl _ => simp [attachX] at hyz
        | inr k =>
          fin_cases j <;> fin_cases k <;> simp [attachX] at hyx hyz
          · change (attachX G {c₀}).degree (Sum.inr 0) = 2 at hdx; omega
          · change (attachX G {c₀}).degree (Sum.inr 0) = 2 at hdx; omega
          · change (attachX G {c₀}).degree (Sum.inr 0) = 2 at hdz; omega
          · rfl
    · cases x with
      | inl _ => simp [attachX] at hyx
      | inr j =>
        cases z with
        | inl _ => simp [attachX] at hyz
        | inr k =>
          fin_cases j <;> fin_cases k <;> simp [attachX] at hyx hyz
          · change (attachX G {c₀}).degree (Sum.inr 0) = 2 at hdx; omega
          · change (attachX G {c₀}).degree (Sum.inr 0) = 2 at hdx; omega
          · change (attachX G {c₀}).degree (Sum.inr 0) = 2 at hdz; omega
          · rfl
  | inl vy =>
    have hvy : vy ≠ c₀ := by
      rintro rfl; omega
    have hvy_deg : G.degree vy = 2 := by
      rw [attachX_degree_inl] at hy
      simp [hvy] at hy
      exact hy
    cases x with
    | inr i =>
      rcases hyx with ⟨hmem, _⟩
      exact (hvy (Finset.mem_singleton.mp hmem)).elim
    | inl vx =>
      have hvx : vx ≠ c₀ := by
        rintro rfl; omega
      have hvx_deg : G.degree vx = 2 := by
        rw [attachX_degree_inl] at hdx
        simp [hvx] at hdx
        exact hdx
      cases z with
      | inr i =>
        rcases hyz with ⟨hmem, _⟩
        exact (hvy (Finset.mem_singleton.mp hmem)).elim
      | inl vz =>
        have hvz : vz ≠ c₀ := by
          rintro rfl; omega
        have hvz_deg : G.degree vz = 2 := by
          rw [attachX_degree_inl] at hdz
          simp [hvz] at hdz
          exact hdz
        by_contra hne
        have hvxz : vx ≠ vz := fun h => hne (congrArg Sum.inl h)
        rcases hno vx vy vz hvxz (G.symm.symm _ _ hyx) hyz hvx_deg hvy_deg hvz_deg with
          rfl | rfl | rfl
        · exact hvx rfl
        · exact hvy rfl
        · exact hvz rfl

lemma attachX_singleton_hyChargedCount_eq_zero {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (c₀ : W)
    (hdeg_c0 : 2 ≤ G.degree c₀)
    (hno : ∀ x y z : W, x ≠ z → G.Adj x y → G.Adj y z →
      G.degree x = 2 → G.degree y = 2 → G.degree z = 2 →
      x = c₀ ∨ y = c₀ ∨ z = c₀) :
    hyChargedCount (attachX G {c₀}) = 0 :=
  hyChargedCount_eq_zero_of_no_low_triple (attachX_singleton_no_low_triple G c₀ hdeg_c0 hno)

/-! ## 2. Standing Setup (`EndportDistinctBase`, `EndportDistinctCtx`) and Basic Structural Facts -/

/-- Standing graph-level hypotheses for Section 6 (`prop:endport-distinct`) on parent graph `G`
and vertex `v`, with `H = G - v`. -/
structure EndportDistinctBase {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Prop where
  hconnG : G.Connected
  htfG : G.CliqueFree 3
  hcubicG : G.IsRegularOfDegree 3
  htight : 4 * k12IsolationNumber G = Fintype.card V
  hconnH : (G.induce {x : V | x ≠ v}).Connected
  hnoleaf : ∀ c' : {x : V | x ≠ v} → Bool,
    IsMaxCut (G.induce {x : V | x ≠ v}) c' →
    ∀ x, 2 ≤ (crossingGraph (G.induce {x : V | x ≠ v}) c').degree x
  huni : ∀ c' : {x : V | x ≠ v} → Bool,
    IsMaxCut (G.induce {x : V | x ≠ v}) c' →
    ∃ p u q, p ≠ q ∧
      (G.induce {x : V | x ≠ v}).degree p = 2 ∧
      (G.induce {x : V | x ≠ v}).degree u = 3 ∧
      (G.induce {x : V | x ≠ v}).degree q = 2 ∧
      (crossingGraph (G.induce {x : V | x ≠ v}) c').degree p = 2 ∧
      (crossingGraph (G.induce {x : V | x ≠ v}) c').degree u = 2 ∧
      (crossingGraph (G.induce {x : V | x ≠ v}) c').degree q = 2 ∧
      (crossingGraph (G.induce {x : V | x ≠ v}) c').Adj p u ∧
      (crossingGraph (G.induce {x : V | x ≠ v}) c').Adj u q
  hnot_crit : k12IsolationNumber G ≤ k12IsolationNumber (G.induce {x : V | x ≠ v})

/-- Full context for `prop:endport-distinct`: the standing hypotheses plus a fixed maximum cut `c`
of `H = G - v` containing an endport triple `P - u - Q` with distinct exterior crossing neighbors
`a ≠ b`, noncrossing mate `c_mate` of `u`, and third port `t`. -/
structure EndportDistinctCtx {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) where
  base : EndportDistinctBase G v
  c : {x : V | x ≠ v} → Bool
  hmax : IsMaxCut (G.induce {x : V | x ≠ v}) c
  P : {x : V | x ≠ v}
  u : {x : V | x ≠ v}
  Q : {x : V | x ≠ v}
  a : {x : V | x ≠ v}
  b : {x : V | x ≠ v}
  c_mate : {x : V | x ≠ v}
  t : {x : V | x ≠ v}
  hPQ : P ≠ Q
  hP_deg : (G.induce {x : V | x ≠ v}).degree P = 2
  hu_deg : (G.induce {x : V | x ≠ v}).degree u = 3
  hQ_deg : (G.induce {x : V | x ≠ v}).degree Q = 2
  hP_cdeg : (crossingGraph (G.induce {x : V | x ≠ v}) c).degree P = 2
  hu_cdeg : (crossingGraph (G.induce {x : V | x ≠ v}) c).degree u = 2
  hQ_cdeg : (crossingGraph (G.induce {x : V | x ≠ v}) c).degree Q = 2
  hPu : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj P u
  huQ : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj u Q
  haP : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj P a
  ha_ne_u : a ≠ u
  hbQ : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj Q b
  hb_ne_u : b ≠ u
  hab : a ≠ b
  huc : (noncrossingGraph (G.induce {x : V | x ≠ v}) c).Adj u c_mate
  ht_deg : (G.induce {x : V | x ≠ v}).degree t = 2
  htP : t ≠ P
  htQ : t ≠ Q

section BasicFacts

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {v : V}

abbrev EndportDistinctBase.H (_ : EndportDistinctBase G v) : SimpleGraph {x : V | x ≠ v} :=
  G.induce {x : V | x ≠ v}

abbrev EndportDistinctCtx.H (_ : EndportDistinctCtx G v) : SimpleGraph {x : V | x ≠ v} :=
  G.induce {x : V | x ≠ v}

abbrev EndportDistinctCtx.KVert (ctx : EndportDistinctCtx G v) : Type _ :=
  {x : {y : V | y ≠ v} // x ∉ ({ctx.P, ctx.u, ctx.Q} : Finset {y : V | y ≠ v})}

abbrev EndportDistinctCtx.K (ctx : EndportDistinctCtx G v) : SimpleGraph ctx.KVert :=
  ctx.H.induce {x : {y : V | y ≠ v} | x ∉ ({ctx.P, ctx.u, ctx.Q} : Finset {y : V | y ≠ v})}

abbrev EndportDistinctCtx.cK (ctx : EndportDistinctCtx G v) : ctx.KVert → Bool :=
  fun x => ctx.c x.1

abbrev EndportDistinctCtx.J (ctx : EndportDistinctCtx G v) : SimpleGraph ctx.KVert :=
  crossingGraph ctx.K ctx.cK

noncomputable abbrev EndportDistinctCtx.m (_ : EndportDistinctCtx G v) : ℕ :=
  k12IsolationNumber G - 1

lemma EndportDistinctBase.htfH (base : EndportDistinctBase G v) :
    (G.induce {x : V | x ≠ v}).CliqueFree 3 := by
  intro s hs
  obtain ⟨hscl, hcard⟩ := hs
  let s' : Finset V := s.map ⟨Subtype.val, Subtype.val_injective⟩
  have hcl' : G.IsNClique 3 s' := by
    refine ⟨?_, by rw [Finset.card_map, hcard]⟩
    intro x hx y hy hxy
    simp only [s', Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image,
      Finset.mem_coe] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact hscl ha hb (fun h => hxy (congrArg Subtype.val h))
  exact base.htfG s' hcl'

lemma EndportDistinctBase.hdegH_eq (base : EndportDistinctBase G v) (x : {y : V | y ≠ v}) :
    (G.induce {y : V | y ≠ v}).degree x = 3 - if G.Adj v x.1 then 1 else 0 := by
  have hcubic := base.hcubicG x.1
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at hcubic ⊢
  have hbij : ((G.induce {y : V | y ≠ v}).neighborFinset x).card =
      ((G.neighborFinset x.1).erase v).card := by
    refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
    · intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      exact ⟨y.2, hy⟩
    · intro y₁ _ y₂ _ heq; exact Subtype.ext heq
    · intro w hw
      rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw
      refine ⟨⟨w, hw.1⟩, ?_, rfl⟩
      rw [SimpleGraph.mem_neighborFinset]
      exact hw.2
  rw [hbij]
  by_cases hadj : G.Adj v x.1
  · rw [if_pos hadj, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr
      (G.symm.symm _ _ hadj)), hcubic]
  · rw [if_neg hadj, Finset.erase_eq_of_notMem (fun h => hadj
      (G.symm.symm _ _ ((SimpleGraph.mem_neighborFinset _ _ _).mp h))), hcubic]

lemma EndportDistinctBase.hdegH_two_iff (base : EndportDistinctBase G v) (x : {y : V | y ≠ v}) :
    (G.induce {y : V | y ≠ v}).degree x = 2 ↔ G.Adj v x.1 := by
  rw [base.hdegH_eq x]
  by_cases h : G.Adj v x.1 <;> simp [h]

lemma EndportDistinctBase.hdegH_two_or_three (base : EndportDistinctBase G v)
    (x : {y : V | y ≠ v}) :
    (G.induce {y : V | y ≠ v}).degree x = 2 ∨ (G.induce {y : V | y ≠ v}).degree x = 3 := by
  rw [base.hdegH_eq x]
  by_cases h : G.Adj v x.1 <;> simp [h]

lemma EndportDistinctBase.hsubcubicH (base : EndportDistinctBase G v) (x : {y : V | y ≠ v}) :
    (G.induce {y : V | y ≠ v}).degree x ≤ 3 := by
  rcases base.hdegH_two_or_three x with h | h <;> omega

lemma EndportDistinctBase.hports_indep (base : EndportDistinctBase G v)
    (p q : {y : V | y ≠ v})
    (hp : (G.induce {y : V | y ≠ v}).degree p = 2)
    (hq : (G.induce {y : V | y ≠ v}).degree q = 2) :
    ¬ (G.induce {y : V | y ≠ v}).Adj p q := by
  intro hadj
  have hvp : G.Adj v p.1 := (base.hdegH_two_iff p).mp hp
  have hvq : G.Adj v q.1 := (base.hdegH_two_iff q).mp hq
  exact not_adj_of_cliqueFree_three base.htfG (G.symm.symm _ _ hvp) hvq hadj

lemma EndportDistinctBase.hport_cdeg (base : EndportDistinctBase G v)
    {c' : {y : V | y ≠ v} → Bool} (hmax' : IsMaxCut (G.induce {y : V | y ≠ v}) c')
    {p : {y : V | y ≠ v}} (hp : (G.induce {y : V | y ≠ v}).degree p = 2) :
    (crossingGraph (G.induce {y : V | y ≠ v}) c').degree p = 2 ∧
    (noncrossingGraph (G.induce {y : V | y ≠ v}) c').degree p = 0 := by
  have hge := base.hnoleaf c' hmax' p
  have hsum := degree_crossing_add_noncrossing (G.induce {y : V | y ≠ v}) c' p
  omega

lemma EndportDistinctBase.hcardH (base : EndportDistinctBase G v) :
    Fintype.card {y : V | y ≠ v} + 1 = 4 * k12IsolationNumber G := by
  have h := identGraph_card v
  change Fintype.card {y : V | y ≠ v} + 1 = Fintype.card V at h
  have htight := base.htight
  omega

lemma EndportDistinctCtx.htfK (ctx : EndportDistinctCtx G v) :
    ctx.K.CliqueFree 3 := by
  intro s hs
  obtain ⟨hscl, hcard⟩ := hs
  let s' : Finset {y : V | y ≠ v} := s.map ⟨Subtype.val, Subtype.val_injective⟩
  have hcl' : ctx.H.IsNClique 3 s' := by
    refine ⟨?_, by rw [Finset.card_map, hcard]⟩
    intro x hx y hy hxy
    simp only [s', Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image,
      Finset.mem_coe] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact hscl ha hb (fun h => hxy (congrArg Subtype.val h))
  exact ctx.base.htfH s' hcl'

lemma EndportDistinctCtx.hports_eq (ctx : EndportDistinctCtx G v) (x : {y : V | y ≠ v}) :
    ctx.H.degree x = 2 ↔ x = ctx.P ∨ x = ctx.Q ∨ x = ctx.t := by
  constructor
  · intro hx
    have hv : (G.neighborFinset v).card = 3 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact ctx.base.hcubicG v
    have hsub : ({ctx.P.1, ctx.Q.1, ctx.t.1} : Finset V) ⊆ G.neighborFinset v := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [SimpleGraph.mem_neighborFinset]
      rcases hw with rfl | rfl | rfl
      · exact (ctx.base.hdegH_two_iff ctx.P).mp ctx.hP_deg
      · exact (ctx.base.hdegH_two_iff ctx.Q).mp ctx.hQ_deg
      · exact (ctx.base.hdegH_two_iff ctx.t).mp ctx.ht_deg
    have hPQ1 : ctx.P.1 ≠ ctx.Q.1 := fun h => ctx.hPQ (Subtype.ext h)
    have htP1 : ctx.P.1 ≠ ctx.t.1 := fun h => ctx.htP (Subtype.ext h.symm)
    have htQ1 : ctx.Q.1 ≠ ctx.t.1 := fun h => ctx.htQ (Subtype.ext h.symm)
    have hcard3 : ({ctx.P.1, ctx.Q.1, ctx.t.1} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [htQ1]
      · simp [hPQ1, htP1]
    have heq : ({ctx.P.1, ctx.Q.1, ctx.t.1} : Finset V) = G.neighborFinset v :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    have hxmem : x.1 ∈ ({ctx.P.1, ctx.Q.1, ctx.t.1} : Finset V) := by
      rw [heq, SimpleGraph.mem_neighborFinset]
      exact (ctx.base.hdegH_two_iff x).mp hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxmem
    rcases hxmem with h | h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr (Subtype.ext h))
  · rintro (rfl | rfl | rfl)
    · exact ctx.hP_deg
    · exact ctx.hQ_deg
    · exact ctx.ht_deg

lemma EndportDistinctCtx.ha_deg_high (ctx : EndportDistinctCtx G v) :
    ctx.H.degree ctx.a = 3 ∧
    (crossingGraph ctx.H ctx.c).degree ctx.a = 3 ∧
    (noncrossingGraph ctx.H ctx.c).degree ctx.a = 0 := by
  have ha3 : ctx.H.degree ctx.a = 3 := by
    rcases ctx.base.hdegH_two_or_three ctx.a with h2 | h3
    · exact (ctx.base.hports_indep ctx.P ctx.a ctx.hP_deg h2 ctx.haP.1).elim
    · exact h3
  have ha_ge2 : 2 ≤ (crossingGraph ctx.H ctx.c).degree ctx.a :=
    ctx.base.hnoleaf ctx.c ctx.hmax ctx.a
  have hsum := degree_crossing_add_noncrossing ctx.H ctx.c ctx.a
  have ha_cdeg : (crossingGraph ctx.H ctx.c).degree ctx.a = 3 := by
    by_contra hne3
    have ha2 : (crossingGraph ctx.H ctx.c).degree ctx.a = 2 := by omega
    have haQ : ctx.a ≠ ctx.Q := fun h => by
      rw [h] at ha3; have hQ : ctx.H.degree ctx.Q = 2 := ctx.hQ_deg; omega
    exact maxCut_noleaf_no_four_path ctx.base.htfH ctx.base.hdegH_two_or_three
      ctx.base.hports_indep ctx.base.hnoleaf ctx.hmax
      ctx.ha_ne_u haQ ctx.hPQ
      ((crossingGraph ctx.H ctx.c).symm.symm _ _ ctx.haP) ctx.hPu ctx.huQ
      ha2 ctx.hP_cdeg ctx.hu_cdeg ctx.hQ_cdeg
  exact ⟨ha3, ha_cdeg, by omega⟩

lemma EndportDistinctCtx.hb_deg_high (ctx : EndportDistinctCtx G v) :
    ctx.H.degree ctx.b = 3 ∧
    (crossingGraph ctx.H ctx.c).degree ctx.b = 3 ∧
    (noncrossingGraph ctx.H ctx.c).degree ctx.b = 0 := by
  have hb3 : ctx.H.degree ctx.b = 3 := by
    rcases ctx.base.hdegH_two_or_three ctx.b with h2 | h3
    · exact (ctx.base.hports_indep ctx.Q ctx.b ctx.hQ_deg h2 ctx.hbQ.1).elim
    · exact h3
  have hb_ge2 : 2 ≤ (crossingGraph ctx.H ctx.c).degree ctx.b :=
    ctx.base.hnoleaf ctx.c ctx.hmax ctx.b
  have hsum := degree_crossing_add_noncrossing ctx.H ctx.c ctx.b
  have hb_cdeg : (crossingGraph ctx.H ctx.c).degree ctx.b = 3 := by
    by_contra hne3
    have hb2 : (crossingGraph ctx.H ctx.c).degree ctx.b = 2 := by omega
    have hbP : ctx.b ≠ ctx.P := fun h => by
      rw [h] at hb3; have hP : ctx.H.degree ctx.P = 2 := ctx.hP_deg; omega
    exact maxCut_noleaf_no_four_path ctx.base.htfH ctx.base.hdegH_two_or_three
      ctx.base.hports_indep ctx.base.hnoleaf ctx.hmax
      ctx.hb_ne_u hbP ctx.hPQ.symm
      ((crossingGraph ctx.H ctx.c).symm.symm _ _ ctx.hbQ)
      ((crossingGraph ctx.H ctx.c).symm.symm _ _ ctx.huQ)
      ((crossingGraph ctx.H ctx.c).symm.symm _ _ ctx.hPu)
      hb2 ctx.hQ_cdeg ctx.hu_cdeg ctx.hP_cdeg
  exact ⟨hb3, hb_cdeg, by omega⟩

lemma EndportDistinctCtx.hc_mate_deg (ctx : EndportDistinctCtx G v) :
    ctx.H.degree ctx.c_mate = 3 ∧
    (crossingGraph ctx.H ctx.c).degree ctx.c_mate = 2 ∧
    (noncrossingGraph ctx.H ctx.c).degree ctx.c_mate = 1 := by
  have hnc_pos : 1 ≤ (noncrossingGraph ctx.H ctx.c).degree ctx.c_mate := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨ctx.u, (SimpleGraph.mem_neighborFinset _ _ _).mpr
      ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ ctx.huc)⟩
  have hdeg3 : ctx.H.degree ctx.c_mate = 3 := by
    rcases ctx.base.hdegH_two_or_three ctx.c_mate with h2 | h3
    · have h0 : (noncrossingGraph ctx.H ctx.c).degree ctx.c_mate = 0 :=
        (ctx.base.hport_cdeg ctx.hmax h2).2
      omega
    · exact h3
  have hge2 : 2 ≤ (crossingGraph ctx.H ctx.c).degree ctx.c_mate :=
    ctx.base.hnoleaf ctx.c ctx.hmax ctx.c_mate
  have hsum := degree_crossing_add_noncrossing ctx.H ctx.c ctx.c_mate
  exact ⟨hdeg3, by omega, by omega⟩

lemma EndportDistinctCtx.hcolors (ctx : EndportDistinctCtx G v) :
    ctx.c ctx.a = ctx.c ctx.u ∧
    ctx.c ctx.b = ctx.c ctx.u ∧
    ctx.c ctx.c_mate = ctx.c ctx.u ∧
    ctx.c ctx.P = ctx.c ctx.Q ∧
    ctx.c ctx.P ≠ ctx.c ctx.u := by
  have hPu : ctx.c ctx.P ≠ ctx.c ctx.u := ctx.hPu.2
  have huQ : ctx.c ctx.u ≠ ctx.c ctx.Q := ctx.huQ.2
  have hPa : ctx.c ctx.P ≠ ctx.c ctx.a := ctx.haP.2
  have hQb : ctx.c ctx.Q ≠ ctx.c ctx.b := ctx.hbQ.2
  have huc : ctx.c ctx.u = ctx.c ctx.c_mate := ctx.huc.2
  refine ⟨?_, ?_, huc.symm, ?_, hPu⟩
  · cases h1 : ctx.c ctx.P <;> cases h2 : ctx.c ctx.u <;> cases h3 : ctx.c ctx.a <;> simp_all
  · cases h1 : ctx.c ctx.Q <;> cases h2 : ctx.c ctx.u <;> cases h3 : ctx.c ctx.b <;> simp_all
  · cases h1 : ctx.c ctx.P <;> cases h2 : ctx.c ctx.u <;> cases h3 : ctx.c ctx.Q <;> simp_all

lemma EndportDistinctCtx.hdistinct (ctx : EndportDistinctCtx G v) :
    ctx.a ∉ ({ctx.P, ctx.u, ctx.Q} : Finset _) ∧
    ctx.b ∉ ({ctx.P, ctx.u, ctx.Q} : Finset _) ∧
    ctx.c_mate ∉ ({ctx.P, ctx.u, ctx.Q} : Finset _) ∧
    ctx.t ∉ ({ctx.P, ctx.u, ctx.Q} : Finset _) ∧
    ctx.a ≠ ctx.c_mate ∧ ctx.b ≠ ctx.c_mate ∧
    ctx.a ≠ ctx.t ∧ ctx.b ≠ ctx.t ∧ ctx.c_mate ≠ ctx.t := by
  have ha3 := ctx.ha_deg_high.1
  have hb3 := ctx.hb_deg_high.1
  have hc3 := ctx.hc_mate_deg.1
  have ha_c := ctx.ha_deg_high.2.1
  have hb_c := ctx.hb_deg_high.2.1
  have hc_c := ctx.hc_mate_deg.2.1
  have hcu : ctx.c_mate ≠ ctx.u := ((noncrossingGraph ctx.H ctx.c).ne_of_adj ctx.huc).symm
  have htu : ctx.t ≠ ctx.u := fun h => by
    have h1 := ctx.ht_deg; have h2 := ctx.hu_deg; rw [h] at h1; omega
  have hP2 : ctx.H.degree ctx.P = 2 := ctx.hP_deg
  have hQ2 : ctx.H.degree ctx.Q = 2 := ctx.hQ_deg
  have ht2 : ctx.H.degree ctx.t = 2 := ctx.ht_deg
  have haP : ctx.a ≠ ctx.P := fun h => by rw [h] at ha3; omega
  have haQ : ctx.a ≠ ctx.Q := fun h => by rw [h] at ha3; omega
  have hbP : ctx.b ≠ ctx.P := fun h => by rw [h] at hb3; omega
  have hbQ : ctx.b ≠ ctx.Q := fun h => by rw [h] at hb3; omega
  have hcP : ctx.c_mate ≠ ctx.P := fun h => by rw [h] at hc3; omega
  have hcQ : ctx.c_mate ≠ ctx.Q := fun h => by rw [h] at hc3; omega
  have hac : ctx.a ≠ ctx.c_mate := fun h => by rw [h] at ha_c; omega
  have hbc : ctx.b ≠ ctx.c_mate := fun h => by rw [h] at hb_c; omega
  have hat : ctx.a ≠ ctx.t := fun h => by rw [h] at ha3; omega
  have hbt : ctx.b ≠ ctx.t := fun h => by rw [h] at hb3; omega
  have hct : ctx.c_mate ≠ ctx.t := fun h => by rw [h] at hc3; omega
  refine ⟨?_, ?_, ?_, ?_, hac, hbc, hat, hbt, hct⟩ <;>
    simp [haP, ctx.ha_ne_u, haQ, hbP, ctx.hb_ne_u, hbQ, hcP, hcu, hcQ, ctx.htP, htu, ctx.htQ]

def EndportDistinctCtx.aK (ctx : EndportDistinctCtx G v) : ctx.KVert :=
  ⟨ctx.a, ctx.hdistinct.1⟩

def EndportDistinctCtx.bK (ctx : EndportDistinctCtx G v) : ctx.KVert :=
  ⟨ctx.b, ctx.hdistinct.2.1⟩

def EndportDistinctCtx.c_mateK (ctx : EndportDistinctCtx G v) : ctx.KVert :=
  ⟨ctx.c_mate, ctx.hdistinct.2.2.1⟩

def EndportDistinctCtx.tK (ctx : EndportDistinctCtx G v) : ctx.KVert :=
  ⟨ctx.t, ctx.hdistinct.2.2.2.1⟩

lemma EndportDistinctCtx.hK_distinct (ctx : EndportDistinctCtx G v) :
    ctx.aK ≠ ctx.bK ∧ ctx.aK ≠ ctx.c_mateK ∧ ctx.bK ≠ ctx.c_mateK ∧
    ctx.aK ≠ ctx.tK ∧ ctx.bK ≠ ctx.tK ∧ ctx.c_mateK ≠ ctx.tK := by
  have hd := ctx.hdistinct
  refine ⟨fun h => ctx.hab (congrArg Subtype.val h),
    fun h => hd.2.2.2.2.1 (congrArg Subtype.val h),
    fun h => hd.2.2.2.2.2.1 (congrArg Subtype.val h),
    fun h => hd.2.2.2.2.2.2.1 (congrArg Subtype.val h),
    fun h => hd.2.2.2.2.2.2.2.1 (congrArg Subtype.val h),
    fun h => hd.2.2.2.2.2.2.2.2 (congrArg Subtype.val h)⟩

lemma EndportDistinctCtx.hN_P (ctx : EndportDistinctCtx G v) :
    ctx.H.neighborFinset ctx.P = {ctx.u, ctx.a} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [SimpleGraph.mem_neighborFinset]
    rcases hx with rfl | rfl
    · exact ctx.hPu.1
    · exact ctx.haP.1
  · rw [Finset.card_pair ctx.ha_ne_u.symm, SimpleGraph.card_neighborFinset_eq_degree, ctx.hP_deg]

lemma EndportDistinctCtx.hN_Q (ctx : EndportDistinctCtx G v) :
    ctx.H.neighborFinset ctx.Q = {ctx.u, ctx.b} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [SimpleGraph.mem_neighborFinset]
    rcases hx with rfl | rfl
    · exact ctx.H.symm.symm _ _ ctx.huQ.1
    · exact ctx.hbQ.1
  · rw [Finset.card_pair ctx.hb_ne_u.symm, SimpleGraph.card_neighborFinset_eq_degree, ctx.hQ_deg]

lemma EndportDistinctCtx.hN_u (ctx : EndportDistinctCtx G v) :
    ctx.H.neighborFinset ctx.u = {ctx.P, ctx.Q, ctx.c_mate} := by
  have hd := ctx.hdistinct
  have hcP : ctx.c_mate ≠ ctx.P := fun h => hd.2.2.1 (by simp [h])
  have hcQ : ctx.c_mate ≠ ctx.Q := fun h => hd.2.2.1 (by simp [h])
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [SimpleGraph.mem_neighborFinset]
    rcases hx with rfl | rfl | rfl
    · exact ctx.H.symm.symm _ _ ctx.hPu.1
    · exact ctx.huQ.1
    · exact ctx.huc.1
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton,
      SimpleGraph.card_neighborFinset_eq_degree, ctx.hu_deg]
    · simp [hcQ.symm]
    · simp [ctx.hPQ, hcP.symm]

lemma EndportDistinctCtx.hAdj_P_iff (ctx : EndportDistinctCtx G v) (x : {y : V | y ≠ v}) :
    ctx.H.Adj ctx.P x ↔ x = ctx.u ∨ x = ctx.a := by
  rw [← SimpleGraph.mem_neighborFinset, ctx.hN_P]
  simp

lemma EndportDistinctCtx.hAdj_Q_iff (ctx : EndportDistinctCtx G v) (x : {y : V | y ≠ v}) :
    ctx.H.Adj ctx.Q x ↔ x = ctx.u ∨ x = ctx.b := by
  rw [← SimpleGraph.mem_neighborFinset, ctx.hN_Q]
  simp

lemma EndportDistinctCtx.hAdj_u_iff (ctx : EndportDistinctCtx G v) (x : {y : V | y ≠ v}) :
    ctx.H.Adj ctx.u x ↔ x = ctx.P ∨ x = ctx.Q ∨ x = ctx.c_mate := by
  rw [← SimpleGraph.mem_neighborFinset, ctx.hN_u]
  simp

lemma EndportDistinctCtx.hK_deg (ctx : EndportDistinctCtx G v) (x : ctx.KVert) :
    ctx.K.degree x = ctx.H.degree x.1 -
      if x = ctx.aK ∨ x = ctx.bK ∨ x = ctx.c_mateK then 1 else 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hT : ctx.H.neighborFinset x.1 ∩ ({ctx.P, ctx.u, ctx.Q} : Finset _) =
      if x = ctx.aK then {ctx.P}
      else if x = ctx.bK then {ctx.Q}
      else if x = ctx.c_mateK then {ctx.u}
      else ∅ := by
    ext y
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
      Finset.mem_singleton]
    by_cases ha : x = ctx.aK
    · subst ha
      simp only [↓reduceIte, Finset.mem_singleton]
      constructor
      · rintro ⟨hxy, rfl | rfl | rfl⟩
        · rfl
        · exfalso
          rcases (ctx.hAdj_u_iff ctx.a).mp (ctx.H.symm.symm _ _ hxy) with h | h | h
          · exact ctx.hdistinct.1 (by simp [h])
          · exact ctx.hdistinct.1 (by simp [h])
          · exact ctx.hdistinct.2.2.2.2.1 h
        · exfalso
          rcases (ctx.hAdj_Q_iff ctx.a).mp (ctx.H.symm.symm _ _ hxy) with h | h
          · exact ctx.ha_ne_u h
          · exact ctx.hab h
      · rintro rfl
        exact ⟨ctx.H.symm.symm _ _ ctx.haP.1, Or.inl rfl⟩
    · rw [if_neg ha]
      by_cases hb : x = ctx.bK
      · subst hb
        simp only [↓reduceIte, Finset.mem_singleton]
        constructor
        · rintro ⟨hxy, rfl | rfl | rfl⟩
          · exfalso
            rcases (ctx.hAdj_P_iff ctx.b).mp (ctx.H.symm.symm _ _ hxy) with h | h
            · exact ctx.hb_ne_u h
            · exact ctx.hab h.symm
          · exfalso
            rcases (ctx.hAdj_u_iff ctx.b).mp (ctx.H.symm.symm _ _ hxy) with h | h | h
            · exact ctx.hdistinct.2.1 (by simp [h])
            · exact ctx.hdistinct.2.1 (by simp [h])
            · exact ctx.hdistinct.2.2.2.2.2.1 h
          · rfl
        · rintro rfl
          exact ⟨ctx.H.symm.symm _ _ ctx.hbQ.1, Or.inr (Or.inr rfl)⟩
      · rw [if_neg hb]
        by_cases hc : x = ctx.c_mateK
        · subst hc
          simp only [↓reduceIte, Finset.mem_singleton]
          constructor
          · rintro ⟨hxy, rfl | rfl | rfl⟩
            · exfalso
              rcases (ctx.hAdj_P_iff ctx.c_mate).mp (ctx.H.symm.symm _ _ hxy) with h | h
              · exact ctx.hdistinct.2.2.1 (by simp [h])
              · exact ctx.hdistinct.2.2.2.2.1 h.symm
            · rfl
            · exfalso
              rcases (ctx.hAdj_Q_iff ctx.c_mate).mp (ctx.H.symm.symm _ _ hxy) with h | h
              · exact ctx.hdistinct.2.2.1 (by simp [h])
              · exact ctx.hdistinct.2.2.2.2.2.1 h.symm
          · rintro rfl
            exact ⟨ctx.H.symm.symm _ _ ctx.huc.1, Or.inr (Or.inl rfl)⟩
        · rw [if_neg hc]
          simp only [Finset.notMem_empty, iff_false, not_and]
          intro hxy hmem
          rcases hmem with rfl | rfl | rfl
          · rcases (ctx.hAdj_P_iff x.1).mp (ctx.H.symm.symm _ _ hxy) with h | h
            · exact x.2 (by simp [h])
            · exact ha (Subtype.ext h)
          · rcases (ctx.hAdj_u_iff x.1).mp (ctx.H.symm.symm _ _ hxy) with h | h | h
            · exact x.2 (by simp [h])
            · exact x.2 (by simp [h])
            · exact hc (Subtype.ext h)
          · rcases (ctx.hAdj_Q_iff x.1).mp (ctx.H.symm.symm _ _ hxy) with h | h
            · exact x.2 (by simp [h])
            · exact hb (Subtype.ext h)
  have hbij : (ctx.K.neighborFinset x).card =
      (ctx.H.neighborFinset x.1 \ ({ctx.P, ctx.u, ctx.Q} : Finset _)).card := by
    refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
    · intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset]
      exact ⟨hy, y.2⟩
    · intro y₁ _ y₂ _ heq; exact Subtype.ext heq
    · intro w hw
      rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hw
      refine ⟨⟨w, hw.2⟩, ?_, rfl⟩
      rw [SimpleGraph.mem_neighborFinset]
      exact hw.1
  have hsplit := Finset.card_inter_add_card_sdiff (ctx.H.neighborFinset x.1)
    ({ctx.P, ctx.u, ctx.Q} : Finset _)
  rw [hT] at hsplit
  rw [hbij]
  have hd := ctx.hK_distinct
  by_cases ha : x = ctx.aK
  · subst ha; simp at hsplit ⊢; omega
  · by_cases hb : x = ctx.bK
    · subst hb; simp [hd.1.symm] at hsplit ⊢; omega
    · by_cases hc : x = ctx.c_mateK
      · subst hc; simp [hd.2.1.symm, hd.2.2.1.symm] at hsplit ⊢; omega
      · simp [ha, hb, hc] at hsplit ⊢; omega

lemma EndportDistinctCtx.hJ_deg (ctx : EndportDistinctCtx G v) (x : ctx.KVert) :
    ctx.J.degree x = (crossingGraph ctx.H ctx.c).degree x.1 -
      if x = ctx.aK ∨ x = ctx.bK then 1 else 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hT : (crossingGraph ctx.H ctx.c).neighborFinset x.1 ∩ ({ctx.P, ctx.u, ctx.Q} : Finset _) =
      if x = ctx.aK then {ctx.P}
      else if x = ctx.bK then {ctx.Q}
      else ∅ := by
    ext y
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
      Finset.mem_singleton]
    by_cases ha : x = ctx.aK
    · subst ha
      simp only [↓reduceIte, Finset.mem_singleton]
      constructor
      · rintro ⟨hxy, rfl | rfl | rfl⟩
        · rfl
        · exfalso; exact hxy.2 ctx.hcolors.1
        · exfalso
          rcases (ctx.hAdj_Q_iff ctx.a).mp (ctx.H.symm.symm _ _ hxy.1) with h | h
          · exact ctx.ha_ne_u h
          · exact ctx.hab h
      · rintro rfl
        exact ⟨(crossingGraph ctx.H ctx.c).symm.symm _ _ ctx.haP, Or.inl rfl⟩
    · rw [if_neg ha]
      by_cases hb : x = ctx.bK
      · subst hb
        simp only [↓reduceIte, Finset.mem_singleton]
        constructor
        · rintro ⟨hxy, rfl | rfl | rfl⟩
          · exfalso
            rcases (ctx.hAdj_P_iff ctx.b).mp (ctx.H.symm.symm _ _ hxy.1) with h | h
            · exact ctx.hb_ne_u h
            · exact ctx.hab h.symm
          · exfalso; exact hxy.2 ctx.hcolors.2.1
          · rfl
        · rintro rfl
          exact ⟨(crossingGraph ctx.H ctx.c).symm.symm _ _ ctx.hbQ, Or.inr (Or.inr rfl)⟩
      · rw [if_neg hb]
        simp only [Finset.notMem_empty, iff_false, not_and]
        intro hxy hmem
        rcases hmem with rfl | rfl | rfl
        · rcases (ctx.hAdj_P_iff x.1).mp (ctx.H.symm.symm _ _ hxy.1) with h | h
          · exact x.2 (by simp [h])
          · exact ha (Subtype.ext h)
        · rcases (ctx.hAdj_u_iff x.1).mp (ctx.H.symm.symm _ _ hxy.1) with h | h | h
          · exact x.2 (by simp [h])
          · exact x.2 (by simp [h])
          · exact hxy.2 (h ▸ ctx.hcolors.2.2.1)
        · rcases (ctx.hAdj_Q_iff x.1).mp (ctx.H.symm.symm _ _ hxy.1) with h | h
          · exact x.2 (by simp [h])
          · exact hb (Subtype.ext h)
  have hbij : (ctx.J.neighborFinset x).card =
      ((crossingGraph ctx.H ctx.c).neighborFinset x.1 \ ({ctx.P, ctx.u, ctx.Q} : Finset _)).card := by
    refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
    · intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset]
      exact ⟨hy, y.2⟩
    · intro y₁ _ y₂ _ heq; exact Subtype.ext heq
    · intro w hw
      rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hw
      refine ⟨⟨w, hw.2⟩, ?_, rfl⟩
      rw [SimpleGraph.mem_neighborFinset]
      exact hw.1
  have hsplit := Finset.card_inter_add_card_sdiff ((crossingGraph ctx.H ctx.c).neighborFinset x.1)
    ({ctx.P, ctx.u, ctx.Q} : Finset _)
  rw [hT] at hsplit
  rw [hbij]
  have hd := ctx.hK_distinct
  by_cases ha : x = ctx.aK
  · subst ha; simp at hsplit ⊢; omega
  · by_cases hb : x = ctx.bK
    · subst hb; simp [hd.1.symm] at hsplit ⊢; omega
    · simp [ha, hb] at hsplit ⊢; omega

lemma EndportDistinctCtx.hJ_deg_ge_two (ctx : EndportDistinctCtx G v) (x : ctx.KVert) :
    2 ≤ ctx.J.degree x := by
  rw [ctx.hJ_deg x]
  by_cases ha : x = ctx.aK
  · subst ha; have ha3 := ctx.ha_deg_high.2.1
    simp only [true_or, ↓reduceIte]; change 2 ≤ (crossingGraph ctx.H ctx.c).degree ctx.a - 1; omega
  · by_cases hb : x = ctx.bK
    · subst hb; have hb3 := ctx.hb_deg_high.2.1
      simp only [or_true, ↓reduceIte]; change 2 ≤ (crossingGraph ctx.H ctx.c).degree ctx.b - 1; omega
    · simp [ha, hb]; exact ctx.base.hnoleaf ctx.c ctx.hmax x.1

lemma EndportDistinctCtx.hJ_deg_ports (ctx : EndportDistinctCtx G v) :
    ctx.K.degree ctx.aK = 2 ∧ ctx.J.degree ctx.aK = 2 ∧
    ctx.K.degree ctx.bK = 2 ∧ ctx.J.degree ctx.bK = 2 ∧
    ctx.K.degree ctx.c_mateK = 2 ∧ ctx.J.degree ctx.c_mateK = 2 ∧
    ctx.K.degree ctx.tK = 2 ∧ ctx.J.degree ctx.tK = 2 := by
  have hd := ctx.hK_distinct
  have ha := ctx.ha_deg_high
  have hb := ctx.hb_deg_high
  have hc := ctx.hc_mate_deg
  have ht_c : (crossingGraph ctx.H ctx.c).degree ctx.t = 2 :=
    (ctx.base.hport_cdeg ctx.hmax ctx.ht_deg).1
  have ht_d : ctx.H.degree ctx.t = 2 := ctx.ht_deg
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ctx.hK_deg]; simp only [true_or, ↓reduceIte]; exact by change ctx.H.degree ctx.a - 1 = 2; omega
  · rw [ctx.hJ_deg]; simp only [true_or, ↓reduceIte]; exact by change (crossingGraph ctx.H ctx.c).degree ctx.a - 1 = 2; omega
  · rw [ctx.hK_deg]; simp only [true_or, or_true, ↓reduceIte]; exact by change ctx.H.degree ctx.b - 1 = 2; omega
  · rw [ctx.hJ_deg]; simp only [or_true, ↓reduceIte]; exact by change (crossingGraph ctx.H ctx.c).degree ctx.b - 1 = 2; omega
  · rw [ctx.hK_deg]; simp only [or_true, ↓reduceIte]; exact by change ctx.H.degree ctx.c_mate - 1 = 2; omega
  · rw [ctx.hJ_deg]; simp only [hd.2.1.symm, hd.2.2.1.symm, or_self, ↓reduceIte]
    exact by change (crossingGraph ctx.H ctx.c).degree ctx.c_mate - 0 = 2; omega
  · rw [ctx.hK_deg]; simp only [hd.2.2.2.1.symm, hd.2.2.2.2.1.symm, hd.2.2.2.2.2.symm, or_self, ↓reduceIte]
    exact by change ctx.H.degree ctx.t - 0 = 2; omega
  · rw [ctx.hJ_deg]; simp only [hd.2.2.2.1.symm, hd.2.2.2.2.1.symm, or_self, ↓reduceIte]
    exact by change (crossingGraph ctx.H ctx.c).degree ctx.t - 0 = 2; omega

lemma EndportDistinctCtx.hcardK (ctx : EndportDistinctCtx G v) :
    Fintype.card ctx.KVert = 4 * ctx.m ∧ 2 ≤ ctx.m := by
  have hpos := k12IsolationNumber_pos_of_cubic ctx.base.hconnG ctx.base.hcubicG
  have hcardH := ctx.base.hcardH
  have hPu_ne : ctx.P ≠ ctx.u := (crossingGraph ctx.H ctx.c).ne_of_adj ctx.hPu
  have huQ_ne : ctx.u ≠ ctx.Q := (crossingGraph ctx.H ctx.c).ne_of_adj ctx.huQ
  have h3 : ({ctx.P, ctx.u, ctx.Q} : Finset _).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [huQ_ne]
    · simp [hPu_ne, ctx.hPQ]
  have hcard : Fintype.card ctx.KVert =
      (Finset.univ \ ({ctx.P, ctx.u, ctx.Q} : Finset _)).card := by
    rw [Fintype.card_subtype]
    congr 1; ext x; simp
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, h3] at hcard
  have h4m : Fintype.card ctx.KVert = 4 * ctx.m := by
    dsimp [EndportDistinctCtx.m]
    omega
  have hdeg_a : (ctx.J.neighborFinset ctx.aK).card = 2 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; exact ctx.hJ_deg_ports.2.1
  have hdisj : Disjoint ({ctx.aK, ctx.bK, ctx.c_mateK} : Finset ctx.KVert)
      (ctx.J.neighborFinset ctx.aK) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [SimpleGraph.mem_neighborFinset] at hx2
    have hne : ctx.cK ctx.aK ≠ ctx.cK x := hx2.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
    rcases hx1 with rfl | rfl | rfl
    · exact hne rfl
    · exact hne (ctx.hcolors.1.trans ctx.hcolors.2.1.symm)
    · exact hne (ctx.hcolors.1.trans ctx.hcolors.2.2.1.symm)
  have hd := ctx.hK_distinct
  have hcardB : ({ctx.aK, ctx.bK, ctx.c_mateK} : Finset ctx.KVert).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hd.2.2.1]
    · simp [hd.1, hd.2.1]
  have hge5 : 5 ≤ Fintype.card ctx.KVert := by
    calc 5 = ({ctx.aK, ctx.bK, ctx.c_mateK} : Finset ctx.KVert).card +
              (ctx.J.neighborFinset ctx.aK).card := by omega
      _ = (({ctx.aK, ctx.bK, ctx.c_mateK} : Finset ctx.KVert) ∪
            ctx.J.neighborFinset ctx.aK).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ Fintype.card ctx.KVert := Finset.card_le_univ _
  exact ⟨h4m, by omega⟩

/-! ## 3. Frozen Core (`endportDistinct_frozen_core`) -/

/-- Exact decomposition of `cutSize H cH` into `cutSize K (cH|_K)` plus the number of crossing
edges among the 5 edges `{P-u, u-Q, P-a, Q-b, u-c_mate}`. -/
lemma EndportDistinctCtx.cutSize_H_eq_add_five (ctx : EndportDistinctCtx G v)
    (cH : {y : V | y ≠ v} → Bool) :
    cutSize ctx.H cH = cutSize ctx.K (fun x => cH x.1) +
      (if cH ctx.P ≠ cH ctx.u then 1 else 0) +
      (if cH ctx.u ≠ cH ctx.Q then 1 else 0) +
      (if cH ctx.P ≠ cH ctx.a then 1 else 0) +
      (if cH ctx.Q ≠ cH ctx.b then 1 else 0) +
      (if cH ctx.u ≠ cH ctx.c_mate then 1 else 0) := by
  let c' : ctx.KVert → Bool := fun x => cH x.1
  have h2H := two_mul_cutSize ctx.H cH
  have h2K := two_mul_cutSize ctx.K c'
  have hPu_ne : ctx.P ≠ ctx.u := (crossingGraph ctx.H ctx.c).ne_of_adj ctx.hPu
  have huQ_ne : ctx.u ≠ ctx.Q := (crossingGraph ctx.H ctx.c).ne_of_adj ctx.huQ
  have hdegP : (crossingGraph ctx.H cH).degree ctx.P =
      (if cH ctx.P ≠ cH ctx.u then 1 else 0) + (if cH ctx.P ≠ cH ctx.a then 1 else 0) := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : (crossingGraph ctx.H cH).neighborFinset ctx.P =
        (ctx.H.neighborFinset ctx.P).filter (fun y => cH ctx.P ≠ cH y) := by
      ext y; simp [SimpleGraph.mem_neighborFinset]
    rw [hsub, ctx.hN_P, Finset.filter_insert, Finset.filter_singleton]
    split_ifs <;> simp [ctx.ha_ne_u.symm]
  have hdegQ : (crossingGraph ctx.H cH).degree ctx.Q =
      (if cH ctx.u ≠ cH ctx.Q then 1 else 0) + (if cH ctx.Q ≠ cH ctx.b then 1 else 0) := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : (crossingGraph ctx.H cH).neighborFinset ctx.Q =
        (ctx.H.neighborFinset ctx.Q).filter (fun y => cH ctx.Q ≠ cH y) := by
      ext y; simp [SimpleGraph.mem_neighborFinset]
    rw [hsub, ctx.hN_Q, Finset.filter_insert, Finset.filter_singleton]
    have hne_symm : (cH ctx.Q ≠ cH ctx.u) ↔ (cH ctx.u ≠ cH ctx.Q) := ne_comm
    simp only [hne_symm]
    split_ifs <;> simp [ctx.hb_ne_u.symm]
  have hdegu : (crossingGraph ctx.H cH).degree ctx.u =
      (if cH ctx.P ≠ cH ctx.u then 1 else 0) + (if cH ctx.u ≠ cH ctx.Q then 1 else 0) +
      (if cH ctx.u ≠ cH ctx.c_mate then 1 else 0) := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : (crossingGraph ctx.H cH).neighborFinset ctx.u =
        (ctx.H.neighborFinset ctx.u).filter (fun y => cH ctx.u ≠ cH y) := by
      ext y; simp [SimpleGraph.mem_neighborFinset]
    rw [hsub, ctx.hN_u, Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
    have hcP : ctx.c_mate ≠ ctx.P := fun h => ctx.hdistinct.2.2.1 (by simp [h])
    have hcQ : ctx.c_mate ≠ ctx.Q := fun h => ctx.hdistinct.2.2.1 (by simp [h])
    have hne_symm : (cH ctx.u ≠ cH ctx.P) ↔ (cH ctx.P ≠ cH ctx.u) := ne_comm
    simp only [hne_symm]
    split_ifs <;> simp [ctx.hPQ, hcP.symm, hcQ.symm]
  have hdegK : ∀ x : ctx.KVert,
      (crossingGraph ctx.H cH).degree x.1 = (crossingGraph ctx.K c').degree x +
        (if x = ctx.aK ∧ cH ctx.P ≠ cH ctx.a then 1 else 0) +
        (if x = ctx.bK ∧ cH ctx.Q ≠ cH ctx.b then 1 else 0) +
        (if x = ctx.c_mateK ∧ cH ctx.u ≠ cH ctx.c_mate then 1 else 0) := by
    intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hbij : ((crossingGraph ctx.K c').neighborFinset x).card =
        ((crossingGraph ctx.H cH).neighborFinset x.1 \ ({ctx.P, ctx.u, ctx.Q} : Finset _)).card := by
      refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
      · intro y hy
        rw [SimpleGraph.mem_neighborFinset] at hy
        rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset]
        exact ⟨hy, y.2⟩
      · intro y₁ _ y₂ _ heq; exact Subtype.ext heq
      · intro w hw
        rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hw
        refine ⟨⟨w, hw.2⟩, ?_, rfl⟩
        rw [SimpleGraph.mem_neighborFinset]
        exact hw.1
    have hsplit := Finset.card_inter_add_card_sdiff
      ((crossingGraph ctx.H cH).neighborFinset x.1) ({ctx.P, ctx.u, ctx.Q} : Finset _)
    have hT : (crossingGraph ctx.H cH).neighborFinset x.1 ∩ ({ctx.P, ctx.u, ctx.Q} : Finset _) =
        if x = ctx.aK then (if cH ctx.P ≠ cH ctx.a then {ctx.P} else ∅)
        else if x = ctx.bK then (if cH ctx.Q ≠ cH ctx.b then {ctx.Q} else ∅)
        else if x = ctx.c_mateK then (if cH ctx.u ≠ cH ctx.c_mate then {ctx.u} else ∅)
        else ∅ := by
      ext y
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
        Finset.mem_singleton]
      by_cases ha : x = ctx.aK
      · subst ha
        simp only [↓reduceIte]
        by_cases hpa : cH ctx.P ≠ cH ctx.a
        · rw [if_pos hpa, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨hxy, _⟩, rfl | rfl | rfl⟩
            · rfl
            · exfalso
              rcases (ctx.hAdj_u_iff ctx.a).mp (ctx.H.symm.symm _ _ hxy) with h | h | h
              · exact ctx.hdistinct.1 (by simp [h])
              · exact ctx.hdistinct.1 (by simp [h])
              · exact ctx.hdistinct.2.2.2.2.1 h
            · exfalso
              rcases (ctx.hAdj_Q_iff ctx.a).mp (ctx.H.symm.symm _ _ hxy) with h | h
              · exact ctx.ha_ne_u h
              · exact ctx.hab h
          · rintro rfl
            exact ⟨⟨ctx.H.symm.symm _ _ ctx.haP.1, hpa.symm⟩, Or.inl rfl⟩
        · rw [if_neg hpa]; simp only [Finset.notMem_empty, iff_false, not_and]
          rintro ⟨hxy, hne⟩ hmem
          rcases hmem with rfl | rfl | rfl
          · exact hpa hne.symm
          · rcases (ctx.hAdj_u_iff ctx.a).mp (ctx.H.symm.symm _ _ hxy) with h | h | h
            · exact ctx.hdistinct.1 (by simp [h])
            · exact ctx.hdistinct.1 (by simp [h])
            · exact ctx.hdistinct.2.2.2.2.1 h
          · rcases (ctx.hAdj_Q_iff ctx.a).mp (ctx.H.symm.symm _ _ hxy) with h | h
            · exact ctx.ha_ne_u h
            · exact ctx.hab h
      · rw [if_neg ha]
        by_cases hb : x = ctx.bK
        · subst hb
          simp only [↓reduceIte]
          by_cases hqb : cH ctx.Q ≠ cH ctx.b
          · rw [if_pos hqb, Finset.mem_singleton]
            constructor
            · rintro ⟨⟨hxy, _⟩, rfl | rfl | rfl⟩
              · exfalso
                rcases (ctx.hAdj_P_iff ctx.b).mp (ctx.H.symm.symm _ _ hxy) with h | h
                · exact ctx.hb_ne_u h
                · exact ctx.hab h.symm
              · exfalso
                rcases (ctx.hAdj_u_iff ctx.b).mp (ctx.H.symm.symm _ _ hxy) with h | h | h
                · exact ctx.hdistinct.2.1 (by simp [h])
                · exact ctx.hdistinct.2.1 (by simp [h])
                · exact ctx.hdistinct.2.2.2.2.2.1 h
              · rfl
            · rintro rfl
              exact ⟨⟨ctx.H.symm.symm _ _ ctx.hbQ.1, hqb.symm⟩, Or.inr (Or.inr rfl)⟩
          · rw [if_neg hqb]; simp only [Finset.notMem_empty, iff_false, not_and]
            rintro ⟨hxy, hne⟩ hmem
            rcases hmem with rfl | rfl | rfl
            · rcases (ctx.hAdj_P_iff ctx.b).mp (ctx.H.symm.symm _ _ hxy) with h | h
              · exact ctx.hb_ne_u h
              · exact ctx.hab h.symm
            · rcases (ctx.hAdj_u_iff ctx.b).mp (ctx.H.symm.symm _ _ hxy) with h | h | h
              · exact ctx.hdistinct.2.1 (by simp [h])
              · exact ctx.hdistinct.2.1 (by simp [h])
              · exact ctx.hdistinct.2.2.2.2.2.1 h
            · exact hqb hne.symm
        · rw [if_neg hb]
          by_cases hc : x = ctx.c_mateK
          · subst hc
            simp only [↓reduceIte]
            by_cases huc' : cH ctx.u ≠ cH ctx.c_mate
            · rw [if_pos huc', Finset.mem_singleton]
              constructor
              · rintro ⟨⟨hxy, _⟩, rfl | rfl | rfl⟩
                · exfalso
                  rcases (ctx.hAdj_P_iff ctx.c_mate).mp (ctx.H.symm.symm _ _ hxy) with h | h
                  · exact ctx.hdistinct.2.2.1 (by simp [h])
                  · exact ctx.hdistinct.2.2.2.2.1 h.symm
                · rfl
                · exfalso
                  rcases (ctx.hAdj_Q_iff ctx.c_mate).mp (ctx.H.symm.symm _ _ hxy) with h | h
                  · exact ctx.hdistinct.2.2.1 (by simp [h])
                  · exact ctx.hdistinct.2.2.2.2.2.1 h.symm
              · rintro rfl
                exact ⟨⟨ctx.H.symm.symm _ _ ctx.huc.1, huc'.symm⟩, Or.inr (Or.inl rfl)⟩
            · rw [if_neg huc']; simp only [Finset.notMem_empty, iff_false, not_and]
              rintro ⟨hxy, hne⟩ hmem
              rcases hmem with rfl | rfl | rfl
              · rcases (ctx.hAdj_P_iff ctx.c_mate).mp (ctx.H.symm.symm _ _ hxy) with h | h
                · exact ctx.hdistinct.2.2.1 (by simp [h])
                · exact ctx.hdistinct.2.2.2.2.1 h.symm
              · exact huc' hne.symm
              · rcases (ctx.hAdj_Q_iff ctx.c_mate).mp (ctx.H.symm.symm _ _ hxy) with h | h
                · exact ctx.hdistinct.2.2.1 (by simp [h])
                · exact ctx.hdistinct.2.2.2.2.2.1 h.symm
          · rw [if_neg hc]
            simp only [Finset.notMem_empty, iff_false, not_and]
            rintro ⟨hxy, _⟩ hmem
            rcases hmem with rfl | rfl | rfl
            · rcases (ctx.hAdj_P_iff x.1).mp (ctx.H.symm.symm _ _ hxy) with h | h
              · exact x.2 (by simp [h])
              · exact ha (Subtype.ext h)
            · rcases (ctx.hAdj_u_iff x.1).mp (ctx.H.symm.symm _ _ hxy) with h | h | h
              · exact x.2 (by simp [h])
              · exact x.2 (by simp [h])
              · exact hc (Subtype.ext h)
            · rcases (ctx.hAdj_Q_iff x.1).mp (ctx.H.symm.symm _ _ hxy) with h | h
              · exact x.2 (by simp [h])
              · exact hb (Subtype.ext h)
    rw [hT] at hsplit
    rw [hbij]
    have hd := ctx.hK_distinct
    by_cases ha : x = ctx.aK
    · subst ha
      simp only [↓reduceIte, hd.1, hd.2.1, false_and, true_and] at hsplit ⊢
      split_ifs at hsplit ⊢ <;> simp at hsplit ⊢ <;> omega
    · by_cases hb : x = ctx.bK
      · subst hb
        simp only [ha, ↓reduceIte, hd.2.2.1, false_and, true_and] at hsplit ⊢
        split_ifs at hsplit ⊢ <;> simp at hsplit ⊢ <;> omega
      · by_cases hc : x = ctx.c_mateK
        · subst hc
          simp only [ha, hb, ↓reduceIte, false_and, true_and] at hsplit ⊢
          split_ifs at hsplit ⊢ <;> simp at hsplit ⊢ <;> omega
        · simp only [ha, hb, hc, ↓reduceIte, false_and] at hsplit ⊢
          simp at hsplit ⊢
          omega
  -- Partition `Finset.univ` on `H` into `{P, u, Q}` and `KVert`.
  have hpart : ∑ x : {y : V | y ≠ v}, (crossingGraph ctx.H cH).degree x =
      (crossingGraph ctx.H cH).degree ctx.P +
      (crossingGraph ctx.H cH).degree ctx.u +
      (crossingGraph ctx.H cH).degree ctx.Q +
      ∑ x : ctx.KVert, (crossingGraph ctx.H cH).degree x.1 := by
    let T3 : Finset {y : V | y ≠ v} := {ctx.P, ctx.u, ctx.Q}
    have hsplit : ∑ x : {y : V | y ≠ v}, (crossingGraph ctx.H cH).degree x =
        (∑ x ∈ T3, (crossingGraph ctx.H cH).degree x) +
        ∑ x ∈ Finset.univ \ T3, (crossingGraph ctx.H cH).degree x := by
      rw [← Finset.sum_union Finset.disjoint_sdiff]
      congr 1; ext x; simp
    have hT3 : ∑ x ∈ T3, (crossingGraph ctx.H cH).degree x =
        (crossingGraph ctx.H cH).degree ctx.P +
        (crossingGraph ctx.H cH).degree ctx.u +
        (crossingGraph ctx.H cH).degree ctx.Q := by
      dsimp [T3]
      rw [Finset.sum_insert (by simp [hPu_ne, ctx.hPQ]), Finset.sum_pair huQ_ne]
      ring
    have hRest : ∑ x ∈ Finset.univ \ T3, (crossingGraph ctx.H cH).degree x =
        ∑ x : ctx.KVert, (crossingGraph ctx.H cH).degree x.1 := by
      refine Finset.sum_bij (fun x hx => ⟨x, (Finset.mem_sdiff.mp hx).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · intro x _; exact ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, x.2⟩, Subtype.ext rfl⟩
      · intro _ _; rfl
    rw [hsplit, hT3, hRest]
  have hsumK : ∑ x : ctx.KVert, (crossingGraph ctx.H cH).degree x.1 =
      (∑ x : ctx.KVert, (crossingGraph ctx.K c').degree x) +
      (if cH ctx.P ≠ cH ctx.a then 1 else 0) +
      (if cH ctx.Q ≠ cH ctx.b then 1 else 0) +
      (if cH ctx.u ≠ cH ctx.c_mate then 1 else 0) := by
    have h1 : (∑ x : ctx.KVert, (crossingGraph ctx.H cH).degree x.1) = ∑ x : ctx.KVert, ((crossingGraph ctx.K c').degree x + (if x = ctx.aK ∧ cH ctx.P ≠ cH ctx.a then 1 else 0) + (if x = ctx.bK ∧ cH ctx.Q ≠ cH ctx.b then 1 else 0) + (if x = ctx.c_mateK ∧ cH ctx.u ≠ cH ctx.c_mate then 1 else 0)) := Finset.sum_congr rfl (fun x _ => hdegK x)
    rw [h1]
    simp only [Finset.sum_add_distrib]
    have ha_sum : (∑ x : ctx.KVert, if x = ctx.aK ∧ cH ctx.P ≠ cH ctx.a then 1 else 0) =
        if cH ctx.P ≠ cH ctx.a then 1 else 0 := by
      by_cases h : cH ctx.P ≠ cH ctx.a <;> simp [h]
    have hb_sum : (∑ x : ctx.KVert, if x = ctx.bK ∧ cH ctx.Q ≠ cH ctx.b then 1 else 0) =
        if cH ctx.Q ≠ cH ctx.b then 1 else 0 := by
      by_cases h : cH ctx.Q ≠ cH ctx.b <;> simp [h]
    have hc_sum : (∑ x : ctx.KVert, if x = ctx.c_mateK ∧ cH ctx.u ≠ cH ctx.c_mate then 1 else 0) =
        if cH ctx.u ≠ cH ctx.c_mate then 1 else 0 := by
      by_cases h : cH ctx.u ≠ cH ctx.c_mate <;> simp [h]
    rw [ha_sum, hb_sum, hc_sum]
  rw [hpart, hdegP, hdegQ, hdegu, hsumK] at h2H
  dsimp only [c'] at h2K h2H
  omega

/-- Extend any cut `c'` of `K` to a cut of `H` with explicit values on `P, u, Q`. -/
def EndportDistinctCtx.extendCut (ctx : EndportDistinctCtx G v) (c' : ctx.KVert → Bool)
    (bP bu bQ : Bool) : {y : V | y ≠ v} → Bool :=
  fun x =>
    if hx : x ∉ ({ctx.P, ctx.u, ctx.Q} : Finset _) then c' ⟨x, hx⟩
    else if x = ctx.P then bP
    else if x = ctx.u then bu
    else bQ

/-- **Item 1: Frozen Core & Basic Facts** (`endportDistinct_frozen_core`):
- `Fintype.card ctx.KVert = 4 * ctx.m` and `2 ≤ ctx.m`;
- `aK, bK, c_mateK, tK` are pairwise distinct vertices of `K`;
- `c a = c b = c c_mate = c u ≠ c P = c Q`;
- `IsMaxCut ctx.K ctx.cK`;
- in EVERY max cut `c'` of `K`, `c' aK = c' bK ∧ c' bK = c' c_mateK`;
- `ctx.K.Connected`, `ctx.J.Connected`, and `∀ x, 2 ≤ ctx.J.degree x`. -/
theorem endportDistinct_frozen_core (ctx : EndportDistinctCtx G v) :
    Fintype.card ctx.KVert = 4 * ctx.m ∧ 2 ≤ ctx.m ∧
    (ctx.aK ≠ ctx.bK ∧ ctx.aK ≠ ctx.c_mateK ∧ ctx.bK ≠ ctx.c_mateK ∧
      ctx.aK ≠ ctx.tK ∧ ctx.bK ≠ ctx.tK ∧ ctx.c_mateK ≠ ctx.tK) ∧
    (ctx.c ctx.a = ctx.c ctx.u ∧ ctx.c ctx.b = ctx.c ctx.u ∧
      ctx.c ctx.c_mate = ctx.c ctx.u ∧ ctx.c ctx.P = ctx.c ctx.Q ∧
      ctx.c ctx.P ≠ ctx.c ctx.u) ∧
    IsMaxCut ctx.K ctx.cK ∧
    (∀ c' : ctx.KVert → Bool, IsMaxCut ctx.K c' →
      c' ctx.aK = c' ctx.bK ∧ c' ctx.bK = c' ctx.c_mateK) ∧
    ctx.K.Connected ∧ ctx.J.Connected ∧ (∀ x : ctx.KVert, 2 ≤ ctx.J.degree x) := by
  have hcardK := ctx.hcardK
  have hPu_ne : ctx.P ≠ ctx.u := (crossingGraph ctx.H ctx.c).ne_of_adj ctx.hPu
  have huQ_ne : ctx.u ≠ ctx.Q := (crossingGraph ctx.H ctx.c).ne_of_adj ctx.huQ
  have hcut_orig : cutSize ctx.H ctx.c = cutSize ctx.K ctx.cK + 4 := by
    have h := ctx.cutSize_H_eq_add_five ctx.c
    have hcol := ctx.hcolors
    have h1 : ctx.c ctx.P ≠ ctx.c ctx.u := hcol.2.2.2.2
    have h2 : ctx.c ctx.u ≠ ctx.c ctx.Q := by rw [← hcol.2.2.2.1]; exact h1.symm
    have h3 : ctx.c ctx.P ≠ ctx.c ctx.a := by rw [hcol.1]; exact h1
    have h4 : ctx.c ctx.Q ≠ ctx.c ctx.b := by rw [hcol.2.1, ← hcol.2.2.2.1]; exact h1
    have h5 : ¬ (ctx.c ctx.u ≠ ctx.c ctx.c_mate) := not_not.mpr hcol.2.2.1.symm
    rw [if_pos h1, if_pos h2, if_pos h3, if_pos h4, if_neg h5] at h
    change cutSize ctx.H ctx.c = cutSize ctx.K ctx.cK + 1 + 1 + 1 + 1 + 0 at h
    omega
  have hext_vals : ∀ (c' : ctx.KVert → Bool) (bP bu bQ : Bool),
      let cH := ctx.extendCut c' bP bu bQ
      (fun x : ctx.KVert => cH x.1) = c' ∧
      cH ctx.P = bP ∧ cH ctx.u = bu ∧ cH ctx.Q = bQ ∧
      cH ctx.a = c' ctx.aK ∧ cH ctx.b = c' ctx.bK ∧ cH ctx.c_mate = c' ctx.c_mateK := by
    intro c' bP bu bQ
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · funext x; dsimp [EndportDistinctCtx.extendCut]; rw [dif_pos x.2]
    · dsimp [EndportDistinctCtx.extendCut]; rw [dif_neg (by simp)]; simp
    · dsimp [EndportDistinctCtx.extendCut]; rw [dif_neg (by simp)]; simp [hPu_ne.symm]
    · dsimp [EndportDistinctCtx.extendCut]; rw [dif_neg (by simp)]; simp [ctx.hPQ.symm, huQ_ne.symm]
    · dsimp [EndportDistinctCtx.extendCut]; rw [dif_pos ctx.hdistinct.1]; rfl
    · dsimp [EndportDistinctCtx.extendCut]; rw [dif_pos ctx.hdistinct.2.1]; rfl
    · dsimp [EndportDistinctCtx.extendCut]; rw [dif_pos ctx.hdistinct.2.2.1]; rfl
  -- First prove `IsMaxCut ctx.K ctx.cK`
  have hmaxK : IsMaxCut ctx.K ctx.cK := by
    intro c'
    by_cases hab' : c' ctx.aK = c' ctx.bK
    · let cH := ctx.extendCut c' (!(c' ctx.aK)) (c' ctx.aK) (!(c' ctx.aK))
      have hv := hext_vals c' (!(c' ctx.aK)) (c' ctx.aK) (!(c' ctx.aK))
      dsimp only at hv
      have h5 := ctx.cutSize_H_eq_add_five cH
      dsimp only [cH] at h5
      simp only [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2] at h5
      have hge4 : cutSize ctx.K c' + 4 ≤ cutSize ctx.H cH := by
        have hne : (!(c' ctx.aK)) ≠ c' ctx.aK := by cases c' ctx.aK <;> decide
        have hne' : c' ctx.aK ≠ (!(c' ctx.aK)) := hne.symm
        have hne_b : (!(c' ctx.aK)) ≠ c' ctx.bK := hab' ▸ hne
        rw [if_pos hne, if_pos hne', if_pos hne_b] at h5
        change cutSize ctx.H cH = _ at h5
        omega
      have hle : cutSize ctx.H cH ≤ cutSize ctx.H ctx.c := ctx.hmax cH
      omega
    · let cH := ctx.extendCut c' (c' ctx.c_mateK) (!(c' ctx.c_mateK)) (c' ctx.c_mateK)
      have hv := hext_vals c' (c' ctx.c_mateK) (!(c' ctx.c_mateK)) (c' ctx.c_mateK)
      dsimp only at hv
      have h5 := ctx.cutSize_H_eq_add_five cH
      dsimp only [cH] at h5
      simp only [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2] at h5
      have hge4 : cutSize ctx.K c' + 4 ≤ cutSize ctx.H cH := by
        have hne1 : c' ctx.c_mateK ≠ !(c' ctx.c_mateK) := by cases c' ctx.c_mateK <;> decide
        have hne2 : (!(c' ctx.c_mateK)) ≠ c' ctx.c_mateK := Ne.symm hne1
        rw [if_pos hne1, if_pos hne2] at h5
        change cutSize ctx.H cH = _ at h5
        have hor : c' ctx.c_mateK ≠ c' ctx.aK ∨ c' ctx.c_mateK ≠ c' ctx.bK := by
          by_contra h; push Not at h; exact hab' (h.1.symm.trans h.2)
        rcases hor with ha_ne | hb_ne
        · rw [if_pos ha_ne] at h5; omega
        · rw [if_pos hb_ne] at h5; omega
      have hle : cutSize ctx.H cH ≤ cutSize ctx.H ctx.c := ctx.hmax cH
      omega
  -- Second prove monochromaticity of `{aK, bK, c_mateK}` in EVERY max cut `c'` of `K`
  have hmono : ∀ c' : ctx.KVert → Bool, IsMaxCut ctx.K c' →
      c' ctx.aK = c' ctx.bK ∧ c' ctx.bK = c' ctx.c_mateK := by
    intro c' hmax'
    have hcut_eq : cutSize ctx.K c' = cutSize ctx.K ctx.cK :=
      le_antisymm (hmaxK c') (hmax' ctx.cK)
    by_cases hab' : c' ctx.aK = c' ctx.bK
    · refine ⟨hab', ?_⟩
      by_contra hbc'
      have hac' : c' ctx.aK ≠ c' ctx.c_mateK := hab' ▸ hbc'
      let cH := ctx.extendCut c' (!(c' ctx.aK)) (c' ctx.aK) (!(c' ctx.aK))
      have hv := hext_vals c' (!(c' ctx.aK)) (c' ctx.aK) (!(c' ctx.aK))
      dsimp only at hv
      have h5 := ctx.cutSize_H_eq_add_five cH
      dsimp only [cH] at h5
      simp only [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2] at h5
      have hne : (!(c' ctx.aK)) ≠ c' ctx.aK := by cases c' ctx.aK <;> decide
      have hne' : c' ctx.aK ≠ (!(c' ctx.aK)) := hne.symm
      have hne_b : (!(c' ctx.aK)) ≠ c' ctx.bK := hab' ▸ hne
      rw [if_pos hne, if_pos hne', if_pos hne_b, if_pos hac'] at h5
      change cutSize ctx.H cH = _ at h5
      have hle : cutSize ctx.H cH ≤ cutSize ctx.H ctx.c := ctx.hmax cH
      omega
    · exfalso
      let cH := ctx.extendCut c' (c' ctx.c_mateK) (!(c' ctx.c_mateK)) (c' ctx.c_mateK)
      have hv := hext_vals c' (c' ctx.c_mateK) (!(c' ctx.c_mateK)) (c' ctx.c_mateK)
      dsimp only at hv
      have h5 := ctx.cutSize_H_eq_add_five cH
      dsimp only [cH] at h5
      simp only [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2] at h5
      have hcutH : cutSize ctx.H cH = cutSize ctx.H ctx.c := by
        have hne1 : c' ctx.c_mateK ≠ !(c' ctx.c_mateK) := by cases c' ctx.c_mateK <;> decide
        have hne2 : (!(c' ctx.c_mateK)) ≠ c' ctx.c_mateK := Ne.symm hne1
        rw [if_pos hne1, if_pos hne2] at h5
        change cutSize ctx.H cH = _ at h5
        have h4 : cutSize ctx.H cH = cutSize ctx.K c' + 4 := by
          by_cases h1 : c' ctx.c_mateK = c' ctx.aK
          · have h2 : c' ctx.c_mateK ≠ c' ctx.bK := fun h => hab' (h1.symm.trans h)
            rw [if_neg (not_not.mpr h1), if_pos h2] at h5; omega
          · have h2 : c' ctx.c_mateK = c' ctx.bK :=
              bool_eq_of_ne_ne h1 (Ne.symm hab')
            rw [if_pos h1, if_neg (not_not.mpr h2)] at h5; omega
        omega
      have hmaxH' : IsMaxCut ctx.H cH := fun c'' => hcutH.symm ▸ ctx.hmax c''
      have hcase : c' ctx.aK = c' ctx.c_mateK ∨ c' ctx.bK = c' ctx.c_mateK := by
        by_cases h1 : c' ctx.aK = c' ctx.c_mateK
        · exact Or.inl h1
        · exact Or.inr (bool_eq_of_ne_ne (Ne.symm hab') (Ne.symm h1))
      rcases hcase with hPa | hQb
      · have hnc : (noncrossingGraph ctx.H cH).Adj ctx.P ctx.a :=
          ⟨ctx.haP.1, by dsimp only [cH]; rw [hv.2.1, hv.2.2.2.2.1, hPa]⟩
        have h0 : (noncrossingGraph ctx.H cH).degree ctx.P = 0 :=
          (ctx.base.hport_cdeg hmaxH' ctx.hP_deg).2
        have hpos : 1 ≤ (noncrossingGraph ctx.H cH).degree ctx.P := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨ctx.a, (SimpleGraph.mem_neighborFinset _ _ _).mpr hnc⟩
        omega
      · have hnc : (noncrossingGraph ctx.H cH).Adj ctx.Q ctx.b :=
          ⟨ctx.hbQ.1, by dsimp only [cH]; rw [hv.2.2.2.1, hv.2.2.2.2.2.1, hQb]⟩
        have h0 : (noncrossingGraph ctx.H cH).degree ctx.Q = 0 :=
          (ctx.base.hport_cdeg hmaxH' ctx.hQ_deg).2
        have hpos : 1 ≤ (noncrossingGraph ctx.H cH).degree ctx.Q := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨ctx.b, (SimpleGraph.mem_neighborFinset _ _ _).mpr hnc⟩
        omega
  -- Third prove `ctx.K.Connected`
  have hreach_ab : ctx.K.Reachable ctx.aK ctx.bK ∧ ctx.K.Reachable ctx.aK ctx.c_mateK := by
    let _ : DecidablePred (fun w : ctx.KVert => ctx.K.Reachable ctx.aK w) := Classical.decPred _
    let U : Finset ctx.KVert := Finset.univ.filter (fun w => ctx.K.Reachable ctx.aK w)
    have hloss : (cutSize ctx.K ctx.cK : ℤ) - (cutSize ctx.K (switchCut ctx.cK U) : ℤ) = 0 := by
      rw [switchCut_cutSize_loss_boundary]
      have hzero : ∀ (M : SimpleGraph ctx.KVert) [DecidableRel M.Adj], M ≤ ctx.K →
          ∑ x ∈ U, ((M.neighborFinset x \ U).card : ℤ) = 0 := by
        intro M _ hle
        refine Finset.sum_eq_zero fun x hx => ?_
        have hxR : ctx.K.Reachable ctx.aK x := (Finset.mem_filter.mp hx).2
        have hemp : M.neighborFinset x \ U = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro y hy
          rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hy
          exact hy.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hxR.trans (hle hy.1).reachable⟩)
        rw [hemp, Finset.card_empty, Nat.cast_zero]
      rw [hzero (crossingGraph ctx.K ctx.cK) (crossingGraph_le _ _),
        hzero (noncrossingGraph ctx.K ctx.cK) (noncrossingGraph_le _ _), sub_zero]
    have hmaxU : IsMaxCut ctx.K (switchCut ctx.cK U) := by
      have heq : cutSize ctx.K (switchCut ctx.cK U) = cutSize ctx.K ctx.cK := by omega
      intro c''; rw [heq]; exact hmaxK c''
    have hmonoU := hmono (switchCut ctx.cK U) hmaxU
    have haU : ctx.aK ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩
    have hbU : ctx.bK ∈ U := by
      by_contra hnb
      have h1 := hmonoU.1
      simp only [switchCut, haU, hnb, ↓reduceIte] at h1
      have hcol : ctx.cK ctx.aK = ctx.cK ctx.bK := ctx.hcolors.1.trans ctx.hcolors.2.1.symm
      rw [hcol] at h1
      cases ctx.cK ctx.bK <;> simp at h1
    have hcU : ctx.c_mateK ∈ U := by
      by_contra hnc
      have h1 := hmonoU.1.trans hmonoU.2
      simp only [switchCut, haU, hnc, ↓reduceIte] at h1
      have hcol : ctx.cK ctx.aK = ctx.cK ctx.c_mateK := ctx.hcolors.1.trans ctx.hcolors.2.2.1.symm
      rw [hcol] at h1
      cases ctx.cK ctx.c_mateK <;> simp at h1
    exact ⟨(Finset.mem_filter.mp hbU).2, (Finset.mem_filter.mp hcU).2⟩
  have hconnK : ctx.K.Connected := by
    have : Nonempty ctx.KVert := ⟨ctx.aK⟩
    have hto_a : ∀ x : ctx.KVert, ctx.K.Reachable x ctx.aK := by
      intro x
      obtain ⟨w⟩ := ctx.base.hconnH.preconnected x.1 ctx.P
      -- By induction on walks in `H` from a `KVert` to `{P, u, Q}`: reach `{aK, bK, c_mateK}` in `K`.
      have hwalk : ∀ {s t : {y : V | y ≠ v}} (p : ctx.H.Walk s t),
          (hs : s ∉ ({ctx.P, ctx.u, ctx.Q} : Finset _)) →
          t ∈ ({ctx.P, ctx.u, ctx.Q} : Finset _) →
          ctx.K.Reachable ⟨s, hs⟩ ctx.aK := by
        intro s t p
        induction p with
        | nil => intro hs ht; exact (hs ht).elim
        | @cons s₁ s₂ t' hadj p' ih =>
          intro hs₁ ht'
          by_cases hs₂ : s₂ ∈ ({ctx.P, ctx.u, ctx.Q} : Finset _)
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hs₂
            rcases hs₂ with rfl | rfl | rfl
            · rcases (ctx.hAdj_P_iff s₁).mp (ctx.H.symm.symm _ _ hadj) with rfl | rfl
              · exact (hs₁ (by simp)).elim
              · exact SimpleGraph.Reachable.refl _
            · rcases (ctx.hAdj_u_iff s₁).mp (ctx.H.symm.symm _ _ hadj) with rfl | rfl | rfl
              · exact (hs₁ (by simp)).elim
              · exact (hs₁ (by simp)).elim
              · exact hreach_ab.2.symm
            · rcases (ctx.hAdj_Q_iff s₁).mp (ctx.H.symm.symm _ _ hadj) with rfl | rfl
              · exact (hs₁ (by simp)).elim
              · exact hreach_ab.1.symm
          · exact (SimpleGraph.Adj.reachable (show ctx.K.Adj ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ from hadj)).trans
              (ih hs₂ ht')
      exact hwalk w x.2 (by simp)
    exact ⟨fun x y => (hto_a x).trans (hto_a y).symm⟩
  have hconnJ : ctx.J.Connected := (maxCut_connected_iff hmaxK).mp hconnK
  exact ⟨hcardK.1, hcardK.2, ctx.hK_distinct, ctx.hcolors, hmaxK, hmono,
    hconnK, hconnJ, ctx.hJ_deg_ge_two⟩

/-! ## 4. Cost Lower Bounds (L1), (L2), (L3) -/

/-- **(L1)**: Any black set `S ⊆ B(J)` with `c_mateK ∈ S` covering all of `W(J)` in `J`
has `ctx.m + 1 ≤ S.card`. -/
theorem endportDistinct_L1 (ctx : EndportDistinctCtx G v) (S : Finset ctx.KVert)
    (hB : ∀ s ∈ S, ctx.cK s = ctx.c ctx.u)
    (hc : ctx.c_mateK ∈ S)
    (hcov : ∀ w : ctx.KVert, ctx.cK w ≠ ctx.c ctx.u → ∃ s ∈ S, ctx.J.Adj s w) :
    ctx.m + 1 ≤ S.card := by
  by_contra hlt
  have hle_m : S.card ≤ ctx.m := by omega
  let SH : Finset {y : V | y ≠ v} := S.map ⟨Subtype.val, Subtype.val_injective⟩
  have hSH_iso : IsK12IsolatingSet ctx.H SH := by
    have hnot_u : ¬ (ctx.u ∉ SH ∧ ∀ s ∈ SH, ¬ ctx.H.Adj s ctx.u) := by
      intro ⟨_, hno⟩
      exact hno ctx.c_mate (Finset.mem_map.mpr ⟨ctx.c_mateK, hc, rfl⟩)
        (ctx.H.symm.symm _ _ ctx.huc.1)
    have hnot_W : ∀ w : ctx.KVert, ctx.cK w ≠ ctx.c ctx.u →
        ¬ (w.1 ∉ SH ∧ ∀ s ∈ SH, ¬ ctx.H.Adj s w.1) := by
      intro w hw ⟨_, hno⟩
      obtain ⟨s, hsS, hsw⟩ := hcov w hw
      exact hno s.1 (Finset.mem_map.mpr ⟨s, hsS, rfl⟩) hsw.1
    intro x hx y z hy hz hxy hxz
    by_cases hxP : x = ctx.P
    · subst hxP
      rcases (ctx.hAdj_P_iff y).mp hxy with rfl | rfl
      · exact (hnot_u hy).elim
      · rcases (ctx.hAdj_P_iff z).mp hxz with rfl | rfl
        · exact (hnot_u hz).elim
        · rfl
    · by_cases hxQ : x = ctx.Q
      · subst hxQ
        rcases (ctx.hAdj_Q_iff y).mp hxy with rfl | rfl
        · exact (hnot_u hy).elim
        · rcases (ctx.hAdj_Q_iff z).mp hxz with rfl | rfl
          · exact (hnot_u hz).elim
          · rfl
      · have hxu : x ≠ ctx.u := fun h => hnot_u (h ▸ hx)
        have hxK_mem : x ∉ ({ctx.P, ctx.u, ctx.Q} : Finset _) := by simp [hxP, hxu, hxQ]
        let xK : ctx.KVert := ⟨x, hxK_mem⟩
        have hcx : ctx.c x = ctx.c ctx.u := by
          by_contra hne
          exact hnot_W xK hne hx
        by_cases hxa : x = ctx.a
        · subst hxa
          have hya : y = ctx.P := by
            by_contra hyP
            have hyu : y ≠ ctx.u := fun h => hnot_u (h ▸ hy)
            have hyQ : y ≠ ctx.Q := fun h => by
              subst h
              rcases (ctx.hAdj_Q_iff ctx.a).mp (ctx.H.symm.symm _ _ hxy) with h1 | h2
              · exact ctx.ha_ne_u h1
              · exact ctx.hab h2
            have hyK : y ∉ ({ctx.P, ctx.u, ctx.Q} : Finset _) := by simp [hyP, hyu, hyQ]
            have hcy : ctx.c y = ctx.c ctx.u := by
              by_contra hne; exact hnot_W ⟨y, hyK⟩ hne hy
            have hnc : (noncrossingGraph ctx.H ctx.c).Adj ctx.a y :=
              ⟨hxy, ctx.hcolors.1.trans hcy.symm⟩
            have h0 := ctx.ha_deg_high.2.2
            have hpos : 1 ≤ (noncrossingGraph ctx.H ctx.c).degree ctx.a := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              exact Finset.card_pos.mpr ⟨y, (SimpleGraph.mem_neighborFinset _ _ _).mpr hnc⟩
            omega
          have hza : z = ctx.P := by
            by_contra hzP
            have hzu : z ≠ ctx.u := fun h => hnot_u (h ▸ hz)
            have hzQ : z ≠ ctx.Q := fun h => by
              subst h
              rcases (ctx.hAdj_Q_iff ctx.a).mp (ctx.H.symm.symm _ _ hxz) with h1 | h2
              · exact ctx.ha_ne_u h1
              · exact ctx.hab h2
            have hzK : z ∉ ({ctx.P, ctx.u, ctx.Q} : Finset _) := by simp [hzP, hzu, hzQ]
            have hcz : ctx.c z = ctx.c ctx.u := by
              by_contra hne; exact hnot_W ⟨z, hzK⟩ hne hz
            have hnc : (noncrossingGraph ctx.H ctx.c).Adj ctx.a z :=
              ⟨hxz, ctx.hcolors.1.trans hcz.symm⟩
            have h0 := ctx.ha_deg_high.2.2
            have hpos : 1 ≤ (noncrossingGraph ctx.H ctx.c).degree ctx.a := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              exact Finset.card_pos.mpr ⟨z, (SimpleGraph.mem_neighborFinset _ _ _).mpr hnc⟩
            omega
          exact hya.trans hza.symm
        · by_cases hxb : x = ctx.b
          · subst hxb
            have hyb : y = ctx.Q := by
              by_contra hyQ
              have hyu : y ≠ ctx.u := fun h => hnot_u (h ▸ hy)
              have hyP : y ≠ ctx.P := fun h => by
                subst h
                rcases (ctx.hAdj_P_iff ctx.b).mp (ctx.H.symm.symm _ _ hxy) with h1 | h2
                · exact ctx.hb_ne_u h1
                · exact ctx.hab h2.symm
              have hyK : y ∉ ({ctx.P, ctx.u, ctx.Q} : Finset _) := by simp [hyP, hyu, hyQ]
              have hcy : ctx.c y = ctx.c ctx.u := by
                by_contra hne; exact hnot_W ⟨y, hyK⟩ hne hy
              have hnc : (noncrossingGraph ctx.H ctx.c).Adj ctx.b y :=
                ⟨hxy, ctx.hcolors.2.1.trans hcy.symm⟩
              have h0 := ctx.hb_deg_high.2.2
              have hpos : 1 ≤ (noncrossingGraph ctx.H ctx.c).degree ctx.b := by
                rw [← SimpleGraph.card_neighborFinset_eq_degree]
                exact Finset.card_pos.mpr ⟨y, (SimpleGraph.mem_neighborFinset _ _ _).mpr hnc⟩
              omega
            have hzb : z = ctx.Q := by
              by_contra hzQ
              have hzu : z ≠ ctx.u := fun h => hnot_u (h ▸ hz)
              have hzP : z ≠ ctx.P := fun h => by
                subst h
                rcases (ctx.hAdj_P_iff ctx.b).mp (ctx.H.symm.symm _ _ hxz) with h1 | h2
                · exact ctx.hb_ne_u h1
                · exact ctx.hab h2.symm
              have hzK : z ∉ ({ctx.P, ctx.u, ctx.Q} : Finset _) := by simp [hzP, hzu, hzQ]
              have hcz : ctx.c z = ctx.c ctx.u := by
                by_contra hne; exact hnot_W ⟨z, hzK⟩ hne hz
              have hnc : (noncrossingGraph ctx.H ctx.c).Adj ctx.b z :=
                ⟨hxz, ctx.hcolors.2.1.trans hcz.symm⟩
              have h0 := ctx.hb_deg_high.2.2
              have hpos : 1 ≤ (noncrossingGraph ctx.H ctx.c).degree ctx.b := by
                rw [← SimpleGraph.card_neighborFinset_eq_degree]
                exact Finset.card_pos.mpr ⟨z, (SimpleGraph.mem_neighborFinset _ _ _).mpr hnc⟩
              omega
            exact hyb.trans hzb.symm
          · have hcy : ctx.c y = ctx.c ctx.u := by
              have hyP : y ≠ ctx.P := fun h => by
                subst h
                rcases (ctx.hAdj_P_iff x).mp (ctx.H.symm.symm _ _ hxy) with rfl | rfl
                · exact hxu rfl
                · exact hxa rfl
              have hyQ : y ≠ ctx.Q := fun h => by
                subst h
                rcases (ctx.hAdj_Q_iff x).mp (ctx.H.symm.symm _ _ hxy) with rfl | rfl
                · exact hxu rfl
                · exact hxb rfl
              have hyu : y ≠ ctx.u := fun h => hnot_u (h ▸ hy)
              by_contra hne
              exact hnot_W ⟨y, by simp [hyP, hyu, hyQ]⟩ hne hy
            have hcz : ctx.c z = ctx.c ctx.u := by
              have hzP : z ≠ ctx.P := fun h => by
                subst h
                rcases (ctx.hAdj_P_iff x).mp (ctx.H.symm.symm _ _ hxz) with rfl | rfl
                · exact hxu rfl
                · exact hxa rfl
              have hzQ : z ≠ ctx.Q := fun h => by
                subst h
                rcases (ctx.hAdj_Q_iff x).mp (ctx.H.symm.symm _ _ hxz) with rfl | rfl
                · exact hxu rfl
                · exact hxb rfl
              have hzu : z ≠ ctx.u := fun h => hnot_u (h ▸ hz)
              by_contra hne
              exact hnot_W ⟨z, by simp [hzP, hzu, hzQ]⟩ hne hz
            exact maxCut_noncrossing_matching ctx.base.hsubcubicH ctx.hmax
              ⟨hxy, hcx.trans hcy.symm⟩ ⟨hxz, hcx.trans hcz.symm⟩
  have hle : k12IsolationNumber ctx.H ≤ SH.card := k12IsolationNumber_le hSH_iso
  have hcardSH : SH.card = S.card := Finset.card_map _
  have hm_pos := ctx.hcardK.2
  have hnot_crit : k12IsolationNumber G ≤ k12IsolationNumber ctx.H := ctx.base.hnot_crit
  dsimp [EndportDistinctCtx.m] at hle_m hm_pos
  have _ := hB
  omega

/-- **(L2)**: Any white set `S ⊆ W(J)` covering `B(J) \ {c_mateK}` in `J`
has `ctx.m ≤ S.card`. -/
theorem endportDistinct_L2 (ctx : EndportDistinctCtx G v) (S : Finset ctx.KVert)
    (hW : ∀ s ∈ S, ctx.cK s ≠ ctx.c ctx.u)
    (hcov : ∀ x : ctx.KVert, ctx.cK x = ctx.c ctx.u → x ≠ ctx.c_mateK → ∃ s ∈ S, ctx.J.Adj s x) :
    ctx.m ≤ S.card := by
  by_contra hlt
  let SH : Finset {y : V | y ≠ v} := insert ctx.u (S.map ⟨Subtype.val, Subtype.val_injective⟩)
  have hSH_iso : IsK12IsolatingSet ctx.H SH := by
    have hwhite : ∀ x : {y : V | y ≠ v}, (x ∉ SH ∧ ∀ s ∈ SH, ¬ ctx.H.Adj s x) →
        ctx.c x ≠ ctx.c ctx.u := by
      intro x ⟨hxnot, hno⟩
      have hxu : x ≠ ctx.u := fun h => hxnot (h ▸ Finset.mem_insert_self _ _)
      have hxP : x ≠ ctx.P := fun h => hno ctx.u (Finset.mem_insert_self _ _)
        (h ▸ ctx.H.symm.symm _ _ ctx.hPu.1)
      have hxQ : x ≠ ctx.Q := fun h => hno ctx.u (Finset.mem_insert_self _ _)
        (h ▸ ctx.huQ.1)
      have hxc : x ≠ ctx.c_mate := fun h => hno ctx.u (Finset.mem_insert_self _ _)
        (h ▸ ctx.huc.1)
      intro hcol
      let xK : ctx.KVert := ⟨x, by simp [hxP, hxu, hxQ]⟩
      obtain ⟨s, hsS, hsx⟩ := hcov xK hcol (fun h => hxc (congrArg Subtype.val h))
      exact hno s.1 (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨s, hsS, rfl⟩)) hsx.1
    intro x hx y z hy hz hxy hxz
    have hcx := hwhite x hx
    have hcy := hwhite y hy
    have hcz := hwhite z hz
    have heq_xy : ctx.c x = ctx.c y := bool_eq_of_ne_ne hcx hcy
    have heq_xz : ctx.c x = ctx.c z := bool_eq_of_ne_ne hcx hcz
    exact maxCut_noncrossing_matching ctx.base.hsubcubicH ctx.hmax ⟨hxy, heq_xy⟩ ⟨hxz, heq_xz⟩
  have hle : k12IsolationNumber ctx.H ≤ SH.card := k12IsolationNumber_le hSH_iso
  have hcardSH : SH.card ≤ S.card + 1 := by
    calc SH.card ≤ (S.map ⟨Subtype.val, Subtype.val_injective⟩).card + 1 := Finset.card_insert_le _ _
      _ = S.card + 1 := by simp
  have hm_pos := ctx.hcardK.2
  have hnot_crit : k12IsolationNumber G ≤ k12IsolationNumber ctx.H := ctx.base.hnot_crit
  dsimp [EndportDistinctCtx.m] at hlt hm_pos
  have _ := hW
  omega

/-- **(L3)**: If `t` is white (`c t ≠ c u`), any black set `S ⊆ B(J)` covering `W(J) \ {tK}` in `J`
has `ctx.m ≤ S.card`. -/
theorem endportDistinct_L3 (ctx : EndportDistinctCtx G v) (ht_white : ctx.c ctx.t ≠ ctx.c ctx.u)
    (S : Finset ctx.KVert)
    (hB : ∀ s ∈ S, ctx.cK s = ctx.c ctx.u)
    (hcov : ∀ w : ctx.KVert, ctx.cK w ≠ ctx.c ctx.u → w ≠ ctx.tK → ∃ s ∈ S, ctx.J.Adj s w) :
    ctx.m ≤ S.card := by
  by_contra hlt
  let emb : ctx.KVert ↪ V :=
    ⟨fun x => x.1.1, fun a b h => Subtype.ext (Subtype.ext h)⟩
  let SG : Finset V := insert v (S.map emb)
  have hSG_iso : IsK12IsolatingSet G SG := by
    have hblack : ∀ x : V, (x ∉ SG ∧ ∀ s ∈ SG, ¬ G.Adj s x) →
        ∃ hx : x ≠ v, ctx.c ⟨x, hx⟩ = ctx.c ctx.u := by
      intro x ⟨hxnot, hno⟩
      have hxv : x ≠ v := fun h => hxnot (h ▸ Finset.mem_insert_self _ _)
      refine ⟨hxv, ?_⟩
      let xH : {y : V | y ≠ v} := ⟨x, hxv⟩
      have hxP : xH ≠ ctx.P := fun h => by
        have hx : x = ctx.P.1 := congrArg Subtype.val h
        exact hno v (Finset.mem_insert_self _ _) (hx.symm ▸ (ctx.base.hdegH_two_iff ctx.P).mp ctx.hP_deg)
      have hxQ : xH ≠ ctx.Q := fun h => by
        have hx : x = ctx.Q.1 := congrArg Subtype.val h
        exact hno v (Finset.mem_insert_self _ _) (hx.symm ▸ (ctx.base.hdegH_two_iff ctx.Q).mp ctx.hQ_deg)
      have hxt : xH ≠ ctx.t := fun h => by
        have hx : x = ctx.t.1 := congrArg Subtype.val h
        exact hno v (Finset.mem_insert_self _ _) (hx.symm ▸ (ctx.base.hdegH_two_iff ctx.t).mp ctx.ht_deg)
      by_cases hxu : xH = ctx.u
      · change ctx.c xH = ctx.c ctx.u; rw [hxu]
      · by_contra hcol
        let xK : ctx.KVert := ⟨xH, by simp [hxP, hxu, hxQ]⟩
        obtain ⟨s, hsS, hsx⟩ := hcov xK hcol (fun h => hxt (congrArg Subtype.val h))
        exact hno s.1.1 (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨s, hsS, rfl⟩)) hsx.1
    intro x hx y z hy hz hxy hxz
    obtain ⟨hxv, hcx⟩ := hblack x hx
    obtain ⟨hyv, hcy⟩ := hblack y hy
    obtain ⟨hzv, hcz⟩ := hblack z hz
    have heq : (⟨y, hyv⟩ : {w : V | w ≠ v}) = ⟨z, hzv⟩ :=
      maxCut_noncrossing_matching ctx.base.hsubcubicH ctx.hmax
        ⟨(show ctx.H.Adj ⟨x, hxv⟩ ⟨y, hyv⟩ from hxy), hcx.trans hcy.symm⟩
        ⟨(show ctx.H.Adj ⟨x, hxv⟩ ⟨z, hzv⟩ from hxz), hcx.trans hcz.symm⟩
    exact congrArg Subtype.val heq
  have hle := k12IsolationNumber_le hSG_iso
  have hcardSG : SG.card ≤ S.card + 1 := by
    calc SG.card ≤ (S.map emb).card + 1 := Finset.card_insert_le _ _
      _ = S.card + 1 := by simp
  have hm_pos := ctx.hcardK.2
  dsimp [EndportDistinctCtx.m] at hlt hm_pos
  have _ := hB; have _ := ht_white
  omega

/-! ## 5. Small Triples of `J` (`endportDistinct_small_triple`) -/

/-- **Item 3: Small Triples of `J`** (`endportDistinct_small_triple`):
Every low triple `x - y - z` in `J` contains `c_mateK` or `tK`. -/
theorem endportDistinct_small_triple (ctx : EndportDistinctCtx G v)
    {x y z : ctx.KVert} (hxz : x ≠ z)
    (hxy : ctx.J.Adj x y) (hyz : ctx.J.Adj y z)
    (hdx : ctx.J.degree x = 2) (hdy : ctx.J.degree y = 2) (hdz : ctx.J.degree z = 2) :
    (x = ctx.c_mateK ∨ y = ctx.c_mateK ∨ z = ctx.c_mateK) ∨
    (x = ctx.tK ∨ y = ctx.tK ∨ z = ctx.tK) := by
  by_contra hno
  push Not at hno
  obtain ⟨⟨hxc, hyc, hzc⟩, ⟨hxt, hyt, hzt⟩⟩ := hno
  obtain ⟨_, _, _, hcol, hmaxK, hmono, _, _, _⟩ := endportDistinct_frozen_core ctx
  have hxy_ne : x ≠ y := ctx.J.ne_of_adj hxy
  have hyz_ne : y ≠ z := ctx.J.ne_of_adj hyz
  have hcxz : ctx.cK x = ctx.cK z := bool_eq_of_ne_ne hxy.2 hyz.2.symm
  have hnot_Kxz : ¬ ctx.K.Adj x z := not_adj_of_cliqueFree_three ctx.htfK hxy.1 hyz.1
  -- Slack in `K` for any low vertex of `J` avoiding `c_mateK, tK`:
  -- `2` if in `{aK, bK}`, and `1` otherwise.
  have hslackK : ∀ w : ctx.KVert, ctx.J.degree w = 2 → w ≠ ctx.c_mateK → w ≠ ctx.tK →
      switchSlack ctx.K ctx.cK w = if w = ctx.aK ∨ w = ctx.bK then 2 else 1 := by
    intro w hdw hwc hwt
    have hsum : ctx.J.degree w + (noncrossingGraph ctx.K ctx.cK).degree w = ctx.K.degree w :=
      degree_crossing_add_noncrossing ctx.K ctx.cK w
    have hKd := ctx.hK_deg w
    by_cases habw : w = ctx.aK ∨ w = ctx.bK
    · rcases habw with rfl | rfl
      · have h2 := ctx.hJ_deg_ports.1
        unfold switchSlack; rw [if_pos (Or.inl rfl)]
        change (ctx.J.degree ctx.aK : ℤ) - ((noncrossingGraph ctx.K ctx.cK).degree ctx.aK : ℤ) = 2
        omega
      · have h2 := ctx.hJ_deg_ports.2.2.1
        unfold switchSlack; rw [if_pos (Or.inr rfl)]
        change (ctx.J.degree ctx.bK : ℤ) - ((noncrossingGraph ctx.K ctx.cK).degree ctx.bK : ℤ) = 2
        omega
    · have hHw : ctx.H.degree w.1 = 3 := by
        rcases ctx.base.hdegH_two_or_three w.1 with h2 | h3
        · rcases (ctx.hports_eq w.1).mp h2 with hP | hQ | ht
          · exact (w.2 (by simp [hP])).elim
          · exact (w.2 (by simp [hQ])).elim
          · exact (hwt (Subtype.ext ht)).elim
        · exact h3
      have hK3 : ctx.K.degree w = 3 := by
        rw [hKd, hHw]
        have hnot3 : ¬ (w = ctx.aK ∨ w = ctx.bK ∨ w = ctx.c_mateK) :=
          fun h => h.elim (fun h1 => habw (Or.inl h1)) (fun h2 => h2.elim (fun h3 => habw (Or.inr h3)) hwc)
        rw [if_neg hnot3]
      unfold switchSlack
      rw [if_neg habw]
      change (ctx.J.degree w : ℤ) - ((noncrossingGraph ctx.K ctx.cK).degree w : ℤ) = 1
      omega
  -- Helper: compute `edgeCountIn J {x, y, z} = 2` and `edgeCountIn nc_K {x, y, z} = 0`
  let U3 : Finset ctx.KVert := {x, y, z}
  have hx_not : x ∉ ({y, z} : Finset ctx.KVert) := by simp [hxy_ne, hxz]
  have hF3 : edgeCountIn ctx.J U3 = 2 := by
    have h2e := two_mul_edgeCountIn ctx.J U3
    rw [Finset.sum_insert hx_not, Finset.sum_pair hyz_ne] at h2e
    have hcx : (ctx.J.neighborFinset x ∩ U3).card = 1 := by
      have heq : ctx.J.neighborFinset x ∩ U3 = {y} := by
        ext w
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, U3, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hw, rfl | rfl | rfl⟩
          · exact (ctx.J.loopless.irrefl _ hw).elim
          · rfl
          · exact (hnot_Kxz hw.1).elim
        · rintro rfl; exact ⟨hxy, Or.inr (Or.inl rfl)⟩
      rw [heq, Finset.card_singleton]
    have hcy : (ctx.J.neighborFinset y ∩ U3).card = 2 := by
      have heq : ctx.J.neighborFinset y ∩ U3 = {x, z} := by
        ext w
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, U3, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hw, rfl | rfl | rfl⟩
          · exact Or.inl rfl
          · exact (ctx.J.loopless.irrefl _ hw).elim
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨ctx.J.symm.symm _ _ hxy, Or.inl rfl⟩
          · exact ⟨hyz, Or.inr (Or.inr rfl)⟩
      rw [heq, Finset.card_pair hxz]
    have hcz : (ctx.J.neighborFinset z ∩ U3).card = 1 := by
      have heq : ctx.J.neighborFinset z ∩ U3 = {y} := by
        ext w
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, U3, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hw, rfl | rfl | rfl⟩
          · exact (hnot_Kxz (ctx.K.symm.symm _ _ hw.1)).elim
          · rfl
          · exact (ctx.J.loopless.irrefl _ hw).elim
        · rintro rfl; exact ⟨ctx.J.symm.symm _ _ hyz, Or.inr (Or.inl rfl)⟩
      rw [heq, Finset.card_singleton]
    omega
  have hN3 : edgeCountIn (noncrossingGraph ctx.K ctx.cK) U3 = 0 := by
    apply edgeCountIn_eq_zero_of_indep
    intro w₁ hw₁ w₂ hw₂ hadj
    simp only [U3, Finset.mem_insert, Finset.mem_singleton] at hw₁ hw₂
    rcases hw₁ with rfl | rfl | rfl <;> rcases hw₂ with rfl | rfl | rfl
    · exact (noncrossingGraph ctx.K ctx.cK).loopless.irrefl _ hadj
    · exact hxy.2 hadj.2
    · exact hnot_Kxz hadj.1
    · exact hxy.2 hadj.2.symm
    · exact (noncrossingGraph ctx.K ctx.cK).loopless.irrefl _ hadj
    · exact hyz.2 hadj.2
    · exact hnot_Kxz (ctx.K.symm.symm _ _ hadj.1)
    · exact hyz.2 hadj.2.symm
    · exact (noncrossingGraph ctx.K ctx.cK).loopless.irrefl _ hadj
  -- Case split on how `{x, y, z}` meets `{aK, bK}`.
  have hsum3 : ∑ w ∈ U3, switchSlack ctx.K ctx.cK w =
      (if x = ctx.aK ∨ x = ctx.bK then 2 else 1) +
      (if y = ctx.aK ∨ y = ctx.bK then 2 else 1) +
      (if z = ctx.aK ∨ z = ctx.bK then 2 else 1) := by
    rw [Finset.sum_insert hx_not, Finset.sum_pair hyz_ne,
      hslackK x hdx hxc hxt, hslackK y hdy hyc hyt, hslackK z hdz hzc hzt]
    ring
  by_cases hxab : x = ctx.aK ∨ x = ctx.bK
  · have hy_not_ab : ¬ (y = ctx.aK ∨ y = ctx.bK) := by
      rintro (rfl | rfl) <;> rcases hxab with rfl | rfl
      · exact hxy_ne rfl
      · exact hxy.2 (hcol.2.1.trans hcol.1.symm)
      · exact hxy.2 (hcol.1.trans hcol.2.1.symm)
      · exact hxy_ne rfl
    by_cases hzab : z = ctx.aK ∨ z = ctx.bK
    · -- Both `x` and `z` are in `{aK, bK}`, so `{x, z} = {aK, bK}` and `a - y - b`!
      have hay : (crossingGraph ctx.H ctx.c).Adj ctx.a y.1 := by
        rcases hxab with rfl | rfl
        · exact hxy
        · rcases hzab with rfl | rfl
          · exact (crossingGraph ctx.H ctx.c).symm.symm _ _ hyz
          · exact (hxz rfl).elim
      have hby : (crossingGraph ctx.H ctx.c).Adj ctx.b y.1 := by
        rcases hxab with rfl | rfl
        · rcases hzab with rfl | rfl
          · exact (hxz rfl).elim
          · exact (crossingGraph ctx.H ctx.c).symm.symm _ _ hyz
        · exact hxy
      -- Switch the crossing hexagon `U := {P, u, Q, b, y.1, a}` in `H`.
      have hy_degH : ctx.H.degree y.1 = 3 := by
        rcases ctx.base.hdegH_two_or_three y.1 with h2 | h3
        · rcases (ctx.hports_eq y.1).mp h2 with hP | hQ | ht
          · exact (y.2 (by simp [hP])).elim
          · exact (y.2 (by simp [hQ])).elim
          · exact (hyt (Subtype.ext ht)).elim
        · exact h3
      have hy_cdegH : (crossingGraph ctx.H ctx.c).degree y.1 = 2 := by
        have h := ctx.hJ_deg y
        rw [if_neg hy_not_ab] at h
        omega
      have hy_ncdegH : (noncrossingGraph ctx.H ctx.c).degree y.1 = 1 := by
        have := degree_crossing_add_noncrossing ctx.H ctx.c y.1; omega
      have hPu_ne : ctx.P ≠ ctx.u := (crossingGraph ctx.H ctx.c).ne_of_adj ctx.hPu
      have huQ_ne : ctx.u ≠ ctx.Q := (crossingGraph ctx.H ctx.c).ne_of_adj ctx.huQ
      have hd := ctx.hdistinct
      have hy_not_P : y.1 ≠ ctx.P := fun h => y.2 (by simp [h])
      have hy_not_u : y.1 ≠ ctx.u := fun h => y.2 (by simp [h])
      have hy_not_Q : y.1 ≠ ctx.Q := fun h => y.2 (by simp [h])
      have hy_not_a : y.1 ≠ ctx.a := fun h => hy_not_ab (Or.inl (Subtype.ext h))
      have hy_not_b : y.1 ≠ ctx.b := fun h => hy_not_ab (Or.inr (Subtype.ext h))
      have haP_ne : ctx.a ≠ ctx.P := fun h => hd.1 (by simp [h])
      have haQ_ne : ctx.a ≠ ctx.Q := fun h => hd.1 (by simp [h])
      have hbP_ne : ctx.b ≠ ctx.P := fun h => hd.2.1 (by simp [h])
      have hbQ_ne : ctx.b ≠ ctx.Q := fun h => hd.2.1 (by simp [h])
      let U6 : Finset {w : V | w ≠ v} := {ctx.P, ctx.u, ctx.Q, ctx.b, y.1, ctx.a}
      have hsl6 : ∑ w ∈ U6, switchSlack ctx.H ctx.c w = 12 := by
        have hp_sl : switchSlack ctx.H ctx.c ctx.P = 2 := by
          have h1 : (crossingGraph ctx.H ctx.c).degree ctx.P = 2 := ctx.hP_cdeg
          have h2 : (noncrossingGraph ctx.H ctx.c).degree ctx.P = 0 :=
            (ctx.base.hport_cdeg ctx.hmax ctx.hP_deg).2
          unfold switchSlack; omega
        have hq_sl : switchSlack ctx.H ctx.c ctx.Q = 2 := by
          have h1 : (crossingGraph ctx.H ctx.c).degree ctx.Q = 2 := ctx.hQ_cdeg
          have h2 : (noncrossingGraph ctx.H ctx.c).degree ctx.Q = 0 :=
            (ctx.base.hport_cdeg ctx.hmax ctx.hQ_deg).2
          unfold switchSlack; omega
        have hu_sl : switchSlack ctx.H ctx.c ctx.u = 1 := by
          have h1 : (crossingGraph ctx.H ctx.c).degree ctx.u = 2 := ctx.hu_cdeg
          have h2 : ctx.H.degree ctx.u = 3 := ctx.hu_deg
          have := degree_crossing_add_noncrossing ctx.H ctx.c ctx.u
          unfold switchSlack; omega
        have ha_sl : switchSlack ctx.H ctx.c ctx.a = 3 := by
          have := ctx.ha_deg_high; unfold switchSlack; omega
        have hb_sl : switchSlack ctx.H ctx.c ctx.b = 3 := by
          have := ctx.hb_deg_high; unfold switchSlack; omega
        have hy_sl : switchSlack ctx.H ctx.c y.1 = 1 := by
          unfold switchSlack; omega
        dsimp [U6]
        rw [Finset.sum_insert (by simp [hPu_ne, ctx.hPQ, hbP_ne.symm, hy_not_P.symm, haP_ne.symm]),
          Finset.sum_insert (by simp [huQ_ne, ctx.hb_ne_u.symm, hy_not_u.symm, ctx.ha_ne_u.symm]),
          Finset.sum_insert (by simp [hbQ_ne.symm, hy_not_Q.symm, haQ_ne.symm]),
          Finset.sum_insert (by simp [hy_not_b.symm, ctx.hab.symm]),
          Finset.sum_pair hy_not_a]
        omega
      have hF6 : 6 ≤ edgeCountIn (crossingGraph ctx.H ctx.c) U6 := by
        have h2e := two_mul_edgeCountIn (crossingGraph ctx.H ctx.c) U6
        have hge2 : ∀ w ∈ U6, 2 ≤ ((crossingGraph ctx.H ctx.c).neighborFinset w ∩ U6).card := by
          intro w hw
          have hpair : ∀ {r₁ r₂ : {s : V | s ≠ v}}, r₁ ≠ r₂ →
              (crossingGraph ctx.H ctx.c).Adj w r₁ → (crossingGraph ctx.H ctx.c).Adj w r₂ →
              r₁ ∈ U6 → r₂ ∈ U6 →
              2 ≤ ((crossingGraph ctx.H ctx.c).neighborFinset w ∩ U6).card := by
            intro r₁ r₂ hne h1 h2 hr1 hr2
            have hsub : ({r₁, r₂} : Finset _) ⊆ (crossingGraph ctx.H ctx.c).neighborFinset w ∩ U6 := by
              intro s hs
              simp only [Finset.mem_insert, Finset.mem_singleton] at hs
              rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
              rcases hs with rfl | rfl
              · exact ⟨h1, hr1⟩
              · exact ⟨h2, hr2⟩
            calc 2 = ({r₁, r₂} : Finset _).card := (Finset.card_pair hne).symm
              _ ≤ _ := Finset.card_le_card hsub
          simp only [U6, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hpair ctx.ha_ne_u.symm ctx.hPu ctx.haP (by simp [U6]) (by simp [U6])
          · exact hpair ctx.hPQ ((crossingGraph ctx.H ctx.c).symm.symm _ _ ctx.hPu) ctx.huQ
              (by simp [U6]) (by simp [U6])
          · exact hpair ctx.hb_ne_u.symm ((crossingGraph ctx.H ctx.c).symm.symm _ _ ctx.huQ)
              ctx.hbQ (by simp [U6]) (by simp [U6])
          · exact hpair hy_not_Q.symm ((crossingGraph ctx.H ctx.c).symm.symm _ _ ctx.hbQ) hby
              (by simp [U6]) (by simp [U6])
          · exact hpair ctx.hab.symm ((crossingGraph ctx.H ctx.c).symm.symm _ _ hby)
              ((crossingGraph ctx.H ctx.c).symm.symm _ _ hay) (by simp [U6]) (by simp [U6])
          · exact hpair hy_not_P.symm ((crossingGraph ctx.H ctx.c).symm.symm _ _ ctx.haP) hay
              (by simp [U6]) (by simp [U6])
        have hsum_ge : 12 ≤ ∑ w ∈ U6, ((crossingGraph ctx.H ctx.c).neighborFinset w ∩ U6).card := by
          have hcardU6 : U6.card = 6 := by
            dsimp [U6]
            rw [Finset.card_insert_of_notMem (by simp [hPu_ne, ctx.hPQ, hbP_ne.symm, hy_not_P.symm, haP_ne.symm]),
              Finset.card_insert_of_notMem (by simp [huQ_ne, ctx.hb_ne_u.symm, hy_not_u.symm, ctx.ha_ne_u.symm]),
              Finset.card_insert_of_notMem (by simp [hbQ_ne.symm, hy_not_Q.symm, haQ_ne.symm]),
              Finset.card_insert_of_notMem (by simp [hy_not_b.symm, ctx.hab.symm]),
              Finset.card_pair hy_not_a]
          calc 12 = ∑ _w ∈ U6, 2 := by simp [hcardU6]
            _ ≤ ∑ w ∈ U6, ((crossingGraph ctx.H ctx.c).neighborFinset w ∩ U6).card :=
              Finset.sum_le_sum hge2
        omega
      have hN6 : edgeCountIn (noncrossingGraph ctx.H ctx.c) U6 = 0 := by
        apply edgeCountIn_eq_zero_of_indep
        intro w₁ hw₁ w₂ hw₂ hnc
        have hzero : ∀ s : {r : V | r ≠ v}, (noncrossingGraph ctx.H ctx.c).degree s = 0 →
            ∀ r, ¬ (noncrossingGraph ctx.H ctx.c).Adj s r := by
          intro s hs r hadj
          have hpos : 1 ≤ (noncrossingGraph ctx.H ctx.c).degree s := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨r, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj⟩
          omega
        have hP0 := (ctx.base.hport_cdeg ctx.hmax ctx.hP_deg).2
        have hQ0 := (ctx.base.hport_cdeg ctx.hmax ctx.hQ_deg).2
        have ha0 := ctx.ha_deg_high.2.2
        have hb0 := ctx.hb_deg_high.2.2
        simp only [U6, Finset.mem_insert, Finset.mem_singleton] at hw₁ hw₂
        rcases hw₁ with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hzero ctx.P hP0 w₂ hnc
        · rcases hw₂ with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hzero ctx.P hP0 ctx.u ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
          · exact (noncrossingGraph ctx.H ctx.c).loopless.irrefl _ hnc
          · exact hzero ctx.Q hQ0 ctx.u ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
          · exact hzero ctx.b hb0 ctx.u ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
          · exact hay.2 (hcol.1.trans hnc.2)
          · exact hzero ctx.a ha0 ctx.u ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
        · exact hzero ctx.Q hQ0 w₂ hnc
        · exact hzero ctx.b hb0 w₂ hnc
        · rcases hw₂ with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hzero ctx.P hP0 y.1 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
          · exact hay.2 (hcol.1.trans hnc.2.symm)
          · exact hzero ctx.Q hQ0 y.1 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
          · exact hzero ctx.b hb0 y.1 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
          · exact (noncrossingGraph ctx.H ctx.c).loopless.irrefl _ hnc
          · exact hzero ctx.a ha0 y.1 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
        · exact hzero ctx.a ha0 w₂ hnc
      have hloss_nn : 0 ≤ (∑ w ∈ U6, switchSlack ctx.H ctx.c w) -
          2 * (edgeCountIn (crossingGraph ctx.H ctx.c) U6 : ℤ) +
          2 * (edgeCountIn (noncrossingGraph ctx.H ctx.c) U6 : ℤ) :=
        isMaxCut_switchLoss_nonneg ctx.hmax U6
      have hloss0 : (∑ w ∈ U6, switchSlack ctx.H ctx.c w) -
          2 * (edgeCountIn (crossingGraph ctx.H ctx.c) U6 : ℤ) +
          2 * (edgeCountIn (noncrossingGraph ctx.H ctx.c) U6 : ℤ) = 0 := by
        rw [hsl6, hN6] at hloss_nn ⊢
        omega
      let c' := switchCut ctx.c U6
      have hmax' : IsMaxCut ctx.H c' := isMaxCut_switchCut_of_loss_eq_zero ctx.hmax hloss0
      -- Apply universal endport assumption to `c'`:
      obtain ⟨p', u', q', hpq', hp'2, hu'3, hq'2, _, hu'c2, _, hp'u', hu'q'⟩ := ctx.base.huni c' hmax'
      have ht_not_U6 : ctx.t ∉ U6 := by
        simp only [U6, Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨ctx.htP, fun h => hd.2.2.2.1 (by simp [h]), ctx.htQ, hd.2.2.2.2.2.2.2.1.symm,
          fun h => hyt (Subtype.ext h.symm), hd.2.2.2.2.2.2.1.symm⟩
      have hc_not_U6 : ctx.c_mate ∉ U6 := by
        simp only [U6, Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨fun h => hd.2.2.1 (by simp [h]), fun h => hd.2.2.1 (by simp [h]),
          fun h => hd.2.2.1 (by simp [h]), hd.2.2.2.2.2.1.symm,
          fun h => hyc (Subtype.ext h.symm), hd.2.2.2.2.1.symm⟩
      -- In `c'`, `u` has crossing degree 3 (it keeps `P-u, u-Q` and gains `u-c_mate`).
      have hu_cdeg3 : (crossingGraph ctx.H c').degree ctx.u = 3 := by
        have hsub : ({ctx.P, ctx.Q, ctx.c_mate} : Finset _) ⊆
            (crossingGraph ctx.H c').neighborFinset ctx.u := by
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rw [SimpleGraph.mem_neighborFinset]
          rcases hw with rfl | rfl | rfl
          · refine ⟨ctx.H.symm.symm _ _ ctx.hPu.1, ?_⟩
            have hu_in : ctx.u ∈ U6 := by simp [U6]
            have hP_in : ctx.P ∈ U6 := by simp [U6]
            simp only [c', switchCut, hu_in, hP_in, ↓reduceIte]
            exact bool_not_ne_not ctx.hPu.2.symm
          · refine ⟨ctx.huQ.1, ?_⟩
            have hu_in : ctx.u ∈ U6 := by simp [U6]
            have hQ_in : ctx.Q ∈ U6 := by simp [U6]
            simp only [c', switchCut, hu_in, hQ_in, ↓reduceIte]
            exact bool_not_ne_not ctx.huQ.2
          · refine ⟨ctx.huc.1, ?_⟩
            have hu_in : ctx.u ∈ U6 := by simp [U6]
            simp only [c', switchCut, hu_in, hc_not_U6, ↓reduceIte]
            exact bool_not_ne_of_eq ctx.huc.2
        have h3 : 3 ≤ (crossingGraph ctx.H c').degree ctx.u := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          have hcP : ctx.c_mate ≠ ctx.P := fun h => hd.2.2.1 (by simp [h])
          have hcQ : ctx.c_mate ≠ ctx.Q := fun h => hd.2.2.1 (by simp [h])
          have hcard3 : ({ctx.P, ctx.Q, ctx.c_mate} : Finset _).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [hcQ.symm]
            · simp [ctx.hPQ, hcP.symm]
          exact hcard3 ▸ Finset.card_le_card hsub
        have hle := degree_crossing_add_noncrossing ctx.H c' ctx.u
        have hu3 : ctx.H.degree ctx.u = 3 := ctx.hu_deg
        omega
      -- Helper: neither `a` nor `b` can be adjacent to `t` in `crossingGraph H c'`.
      have hnot_at : ¬ (crossingGraph ctx.H c').Adj ctx.a ctx.t := by
        intro hat'
        have hnc_t : (noncrossingGraph ctx.H ctx.c).degree ctx.t = 0 :=
          (ctx.base.hport_cdeg ctx.hmax ctx.ht_deg).2
        have hca_ne_ct : ctx.c ctx.a ≠ ctx.c ctx.t := by
          intro heq
          have hpos : 1 ≤ (noncrossingGraph ctx.H ctx.c).degree ctx.t := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨ctx.a, (SimpleGraph.mem_neighborFinset _ _ _).mpr
              ⟨ctx.H.symm.symm _ _ hat'.1, heq.symm⟩⟩
          omega
        have ha_in : ctx.a ∈ U6 := by simp [U6]
        have hne' := hat'.2
        simp only [c', switchCut, ha_in, ht_not_U6, ↓reduceIte] at hne'
        exact hne' (bool_not_eq_of_ne hca_ne_ct)
      have hnot_bt : ¬ (crossingGraph ctx.H c').Adj ctx.b ctx.t := by
        intro hbt'
        have hnc_t : (noncrossingGraph ctx.H ctx.c).degree ctx.t = 0 :=
          (ctx.base.hport_cdeg ctx.hmax ctx.ht_deg).2
        have hcb_ne_ct : ctx.c ctx.b ≠ ctx.c ctx.t := by
          intro heq
          have hpos : 1 ≤ (noncrossingGraph ctx.H ctx.c).degree ctx.t := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨ctx.b, (SimpleGraph.mem_neighborFinset _ _ _).mpr
              ⟨ctx.H.symm.symm _ _ hbt'.1, heq.symm⟩⟩
          omega
        have hb_in : ctx.b ∈ U6 := by simp [U6]
        have hne' := hbt'.2
        simp only [c', switchCut, hb_in, ht_not_U6, ↓reduceIte] at hne'
        exact hne' (bool_not_eq_of_ne hcb_ne_ct)
      have hnot_ut : ¬ ctx.H.Adj ctx.u ctx.t := by
        intro hut
        rcases (ctx.hAdj_u_iff ctx.t).mp hut with h | h | h
        · exact ctx.htP h
        · exact ctx.htQ h
        · exact hd.2.2.2.2.2.2.2.2 h.symm
      -- Check all 6 ordered pairs of distinct ports `(p', q')` from `{P, Q, t}`:
      have hpair_contra : ∀ {p₁ q₁ : {w : V | w ≠ v}},
          (crossingGraph ctx.H c').Adj p₁ u' → (crossingGraph ctx.H c').Adj u' q₁ →
          (p₁ = ctx.P ∧ q₁ = ctx.Q) ∨ (p₁ = ctx.P ∧ q₁ = ctx.t) ∨ (p₁ = ctx.Q ∧ q₁ = ctx.t) →
          False := by
        rintro p₁ q₁ hp₁ hq₁ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · rcases (ctx.hAdj_P_iff u').mp hp₁.1 with rfl | rfl
          · change (crossingGraph ctx.H c').degree ctx.u = 2 at hu'c2; omega
          · rcases (ctx.hAdj_Q_iff ctx.a).mp (ctx.H.symm.symm _ _ hq₁.1) with h1 | h2
            · exact ctx.ha_ne_u h1
            · exact ctx.hab h2
        · rcases (ctx.hAdj_P_iff u').mp hp₁.1 with rfl | rfl
          · exact hnot_ut hq₁.1
          · exact hnot_at hq₁
        · rcases (ctx.hAdj_Q_iff u').mp hp₁.1 with rfl | rfl
          · exact hnot_ut hq₁.1
          · exact hnot_bt hq₁
      rcases (ctx.hports_eq p').mp hp'2 with rfl | rfl | rfl <;>
        rcases (ctx.hports_eq q').mp hq'2 with rfl | rfl | rfl
      · exact hpq' rfl
      · exact hpair_contra hp'u' hu'q' (Or.inl ⟨rfl, rfl⟩)
      · exact hpair_contra hp'u' hu'q' (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact hpair_contra ((crossingGraph ctx.H c').symm.symm _ _ hu'q')
          ((crossingGraph ctx.H c').symm.symm _ _ hp'u') (Or.inl ⟨rfl, rfl⟩)
      · exact hpq' rfl
      · exact hpair_contra hp'u' hu'q' (Or.inr (Or.inr ⟨rfl, rfl⟩))
      · exact hpair_contra ((crossingGraph ctx.H c').symm.symm _ _ hu'q')
          ((crossingGraph ctx.H c').symm.symm _ _ hp'u') (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact hpair_contra ((crossingGraph ctx.H c').symm.symm _ _ hu'q')
          ((crossingGraph ctx.H c').symm.symm _ _ hp'u') (Or.inr (Or.inr ⟨rfl, rfl⟩))
      · exact hpq' rfl
    · -- Only `x` is in `{aK, bK}`: zero-loss switch in `K` breaks monochromaticity of `{aK, bK, c_mateK}`.
      have hloss0 : (∑ w ∈ U3, switchSlack ctx.K ctx.cK w) -
          2 * (edgeCountIn ctx.J U3 : ℤ) +
          2 * (edgeCountIn (noncrossingGraph ctx.K ctx.cK) U3 : ℤ) = 0 := by
        rw [hsum3, hF3, hN3, if_pos hxab, if_neg hy_not_ab, if_neg hzab]; norm_num
      have hmaxU := isMaxCut_switchCut_of_loss_eq_zero hmaxK hloss0
      have hmonoU := hmono (switchCut ctx.cK U3) hmaxU
      have hc_not : ctx.c_mateK ∉ U3 := by simp [U3, hxc.symm, hyc.symm, hzc.symm]
      rcases hxab with rfl | rfl
      · have ha_in : ctx.aK ∈ U3 := by simp [U3]
        have h1 := hmonoU.1.trans hmonoU.2
        simp only [switchCut, ha_in, hc_not, ↓reduceIte] at h1
        have hca_eq : ctx.cK ctx.aK = ctx.cK ctx.c_mateK := hcol.1.trans hcol.2.2.1.symm
        rw [hca_eq] at h1; cases ctx.cK ctx.c_mateK <;> simp at h1
      · have hb_in : ctx.bK ∈ U3 := by simp [U3]
        have h1 := hmonoU.2
        simp only [switchCut, hb_in, hc_not, ↓reduceIte] at h1
        have hcb_eq : ctx.cK ctx.bK = ctx.cK ctx.c_mateK := hcol.2.1.trans hcol.2.2.1.symm
        rw [hcb_eq] at h1; cases ctx.cK ctx.c_mateK <;> simp at h1
  · by_cases hyab : y = ctx.aK ∨ y = ctx.bK
    · have hz_not_ab : ¬ (z = ctx.aK ∨ z = ctx.bK) := by
        rintro (rfl | rfl) <;> rcases hyab with rfl | rfl
        · exact hyz_ne rfl
        · exact hyz.2 (hcol.2.1.trans hcol.1.symm)
        · exact hyz.2 (hcol.1.trans hcol.2.1.symm)
        · exact hyz_ne rfl
      have hloss0 : (∑ w ∈ U3, switchSlack ctx.K ctx.cK w) -
          2 * (edgeCountIn ctx.J U3 : ℤ) +
          2 * (edgeCountIn (noncrossingGraph ctx.K ctx.cK) U3 : ℤ) = 0 := by
        rw [hsum3, hF3, hN3, if_neg hxab, if_pos hyab, if_neg hz_not_ab]; norm_num
      have hmaxU := isMaxCut_switchCut_of_loss_eq_zero hmaxK hloss0
      have hmonoU := hmono (switchCut ctx.cK U3) hmaxU
      have hc_not : ctx.c_mateK ∉ U3 := by simp [U3, hxc.symm, hyc.symm, hzc.symm]
      rcases hyab with rfl | rfl
      · have ha_in : ctx.aK ∈ U3 := by simp [U3]
        have h1 := hmonoU.1.trans hmonoU.2
        simp only [switchCut, ha_in, hc_not, ↓reduceIte] at h1
        have hca_eq : ctx.cK ctx.aK = ctx.cK ctx.c_mateK := hcol.1.trans hcol.2.2.1.symm
        rw [hca_eq] at h1; cases ctx.cK ctx.c_mateK <;> simp at h1
      · have hb_in : ctx.bK ∈ U3 := by simp [U3]
        have h1 := hmonoU.2
        simp only [switchCut, hb_in, hc_not, ↓reduceIte] at h1
        have hcb_eq : ctx.cK ctx.bK = ctx.cK ctx.c_mateK := hcol.2.1.trans hcol.2.2.1.symm
        rw [hcb_eq] at h1; cases ctx.cK ctx.c_mateK <;> simp at h1
    · by_cases hzab : z = ctx.aK ∨ z = ctx.bK
      · have hloss0 : (∑ w ∈ U3, switchSlack ctx.K ctx.cK w) -
            2 * (edgeCountIn ctx.J U3 : ℤ) +
            2 * (edgeCountIn (noncrossingGraph ctx.K ctx.cK) U3 : ℤ) = 0 := by
          rw [hsum3, hF3, hN3, if_neg hxab, if_neg hyab, if_pos hzab]; norm_num
        have hmaxU := isMaxCut_switchCut_of_loss_eq_zero hmaxK hloss0
        have hmonoU := hmono (switchCut ctx.cK U3) hmaxU
        have hc_not : ctx.c_mateK ∉ U3 := by simp [U3, hxc.symm, hyc.symm, hzc.symm]
        rcases hzab with rfl | rfl
        · have ha_in : ctx.aK ∈ U3 := by simp [U3]
          have h1 := hmonoU.1.trans hmonoU.2
          simp only [switchCut, ha_in, hc_not, ↓reduceIte] at h1
          have hca_eq : ctx.cK ctx.aK = ctx.cK ctx.c_mateK := hcol.1.trans hcol.2.2.1.symm
          rw [hca_eq] at h1; cases ctx.cK ctx.c_mateK <;> simp at h1
        · have hb_in : ctx.bK ∈ U3 := by simp [U3]
          have h1 := hmonoU.2
          simp only [switchCut, hb_in, hc_not, ↓reduceIte] at h1
          have hcb_eq : ctx.cK ctx.bK = ctx.cK ctx.c_mateK := hcol.2.1.trans hcol.2.2.1.symm
          rw [hcb_eq] at h1; cases ctx.cK ctx.c_mateK <;> simp at h1
      · -- All three ordinary in `K`: gain 1 switch contradicts `IsMaxCut K cK`.
        have hloss := isMaxCut_switchLoss_nonneg hmaxK U3
        rw [hsum3, hF3, hN3, if_neg hxab, if_neg hyab, if_neg hzab] at hloss
        omega

/-! ## 6. Identification Lift (`endportDistinct_ident_lift`) -/

/-- **Item 4: Identification Lift** (`endportDistinct_ident_lift`):
For any two distinct terminals `x₁, x₂ ∈ {aK, bK, c_mateK}`, if `J* = identGraph ctx.J x₁ x₂`
has `∀ v, 2 ≤ J*.degree v` and NO low triple, derive `False`. -/
theorem endportDistinct_ident_lift (ctx : EndportDistinctCtx G v) (hHY : HYHypothesis)
    {x₁ x₂ : ctx.KVert} (hx₁ : x₁ = ctx.aK ∨ x₁ = ctx.bK ∨ x₁ = ctx.c_mateK)
    (hx₂ : x₂ = ctx.aK ∨ x₂ = ctx.bK ∨ x₂ = ctx.c_mateK) (hne : x₁ ≠ x₂)
    (hmin : ∀ w : {w : ctx.KVert // w ≠ x₂}, 2 ≤ (identGraph ctx.J x₁ x₂).degree w)
    (hno : ∀ y : {w : ctx.KVert // w ≠ x₂}, (identGraph ctx.J x₁ x₂).degree y = 2 →
      ∀ u w : {w : ctx.KVert // w ≠ x₂},
        (identGraph ctx.J x₁ x₂).Adj y u → (identGraph ctx.J x₁ x₂).Adj y w →
        (identGraph ctx.J x₁ x₂).degree u = 2 → (identGraph ctx.J x₁ x₂).degree w = 2 → u = w) :
    False := by
  obtain ⟨hcardK, hm_ge2, _, hcol, _, _, _, hconnJ, _⟩ := endportDistinct_frozen_core ctx
  let Jstar := identGraph ctx.J x₁ x₂
  have hcx1 : ctx.cK x₁ = ctx.c ctx.u := by
    rcases hx₁ with rfl | rfl | rfl
    · exact hcol.1
    · exact hcol.2.1
    · exact hcol.2.2.1
  have hcx2 : ctx.cK x₂ = ctx.c ctx.u := by
    rcases hx₂ with rfl | rfl | rfl
    · exact hcol.1
    · exact hcol.2.1
    · exact hcol.2.2.1
  have hcard_star : Fintype.card {w : ctx.KVert // w ≠ x₂} = 4 * ctx.m - 1 := by
    have h := identGraph_card x₂; omega
  have hconn_star : Jstar.Connected := identGraph_connected hconnJ hne
  have hbip_star : ∀ u w, Jstar.Adj u w → ctx.cK u.1 ≠ ctx.cK w.1 :=
    fun _ _ h => identGraph_bipartite (fun _ _ (e : ctx.J.Adj _ _) => e.2) (hcx1.trans hcx2.symm) h
  have hhigh_star : ∃ w, 3 ≤ Jstar.degree w :=
    bipartite_odd_exists_deg_ge_three Jstar (fun w => ctx.cK w.1) hbip_star hmin (by omega)
  have hch0 : hyChargedCount Jstar = 0 := hyChargedCount_eq_zero_of_no_low_triple hno
  have hbound := hy_bound Jstar hHY hconn_star hmin hhigh_star (atMostOne_ge4_of_no_low_triple hno)
  rw [hcard_star, hch0, add_zero] at hbound
  have hgt_le : totalDominationNumber Jstar ≤ 2 * ctx.m - 1 := by omega
  obtain ⟨D, hDcard, hDtds⟩ := exists_totalDominationNumber_card_eq
    (hasNoIsolated_of_two_le_degree hmin)
  change D.card = totalDominationNumber Jstar at hDcard
  let D_B := D.filter (fun w => ctx.cK w.1 = ctx.c ctx.u)
  let D_W := D.filter (fun w => ctx.cK w.1 ≠ ctx.c ctx.u)
  have hsplit : D_B.card + D_W.card = D.card := by
    have hdisj : Disjoint D_B D_W := by
      rw [Finset.disjoint_left]
      intro w h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext w
    simp only [D_B, D_W, Finset.mem_union, Finset.mem_filter]
    by_cases h : ctx.cK w.1 = ctx.c ctx.u <;> simp [h]
  let qstar : {w : ctx.KVert // w ≠ x₂} := ⟨x₁, hne⟩
  have hnot_crit : k12IsolationNumber G ≤ k12IsolationNumber ctx.H := ctx.base.hnot_crit
  -- Helper: either `D_B.card ≤ m - 1` or `D_W.card ≤ m - 1`.
  have hcases : D_B.card ≤ ctx.m - 1 ∨ D_W.card ≤ ctx.m - 1 := by omega
  rcases hcases with hB_le | hW_le
  · -- Black half `D_B` has size ≤ `m - 1`.
    have hcov_W_of_not_q : qstar ∉ D_B →
        ∀ w : ctx.KVert, ctx.cK w ≠ ctx.c ctx.u → ∃ d ∈ D_B, ctx.J.Adj d.1 w := by
      intro hnq w hw
      have hwx2 : w ≠ x₂ := fun h => hw (h ▸ hcx2)
      obtain ⟨d, hdD, hdw⟩ := hDtds ⟨w, hwx2⟩
      have hcd : ctx.cK d.1 = ctx.c ctx.u := bool_eq_of_ne_right (hbip_star d ⟨w, hwx2⟩ hdw) hw
      have hdB : d ∈ D_B := Finset.mem_filter.mpr ⟨hdD, hcd⟩
      have hdx1 : d.1 ≠ x₁ := fun h => hnq ((Subtype.ext h : d = qstar) ▸ hdB)
      have hwx1 : w ≠ x₁ := fun h => hw (h ▸ hcx1)
      obtain ⟨_, hadj⟩ := hdw
      rw [if_neg hdx1, if_neg hwx1] at hadj
      exact ⟨d, hdB, hadj⟩
    by_cases hqB : qstar ∈ D_B
    · -- Replace `qstar` with `{x₁, x₂}`: `SH := insert x₂.1 (D_B.image (fun w => w.1.1))`
      let SH : Finset {y : V | y ≠ v} := insert x₂.1 (D_B.image (fun w => w.1.1))
      have hcardSH : SH.card ≤ ctx.m := by
        calc SH.card ≤ (D_B.image (fun w => w.1.1)).card + 1 := Finset.card_insert_le _ _
          _ ≤ D_B.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
          _ ≤ ctx.m := by omega
      have hx1_in : x₁.1 ∈ SH :=
        Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨qstar, hqB, rfl⟩)
      have hx2_in : x₂.1 ∈ SH := Finset.mem_insert_self _ _
      have hnot_W : ∀ w : ctx.KVert, ctx.cK w ≠ ctx.c ctx.u →
          ¬ (w.1 ∉ SH ∧ ∀ s ∈ SH, ¬ ctx.H.Adj s w.1) := by
        intro w hw ⟨_, hno_s⟩
        have hwx2 : w ≠ x₂ := fun h => hw (h ▸ hcx2)
        have hwx1 : w ≠ x₁ := fun h => hw (h ▸ hcx1)
        obtain ⟨d, hdD, hdw⟩ := hDtds ⟨w, hwx2⟩
        have hcd : ctx.cK d.1 = ctx.c ctx.u := bool_eq_of_ne_right (hbip_star d ⟨w, hwx2⟩ hdw) hw
        have hdB : d ∈ D_B := Finset.mem_filter.mpr ⟨hdD, hcd⟩
        obtain ⟨_, hadj⟩ := hdw
        by_cases hd1 : d.1 = x₁
        · rw [if_pos hd1] at hadj
          rcases hadj with h1 | h2
          · exact hno_s x₁.1 hx1_in h1.1
          · exact hno_s x₂.1 hx2_in h2.1
        · rw [if_neg hd1, if_neg hwx1] at hadj
          exact hno_s d.1.1 (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨d, hdB, rfl⟩)) hadj.1
      -- Helper: if `a ∈ {x₁, x₂}` then `P` covered; if `b ∈ {x₁, x₂}` then `Q` covered;
      -- if `c_mate ∈ {x₁, x₂}` then `u` covered.
      have hcov_P : (x₁ = ctx.aK ∨ x₂ = ctx.aK) →
          ¬ (ctx.P ∉ SH ∧ ∀ s ∈ SH, ¬ ctx.H.Adj s ctx.P) := by
        intro h ⟨_, hno_s⟩
        rcases h with rfl | rfl
        · exact hno_s ctx.a hx1_in (ctx.H.symm.symm _ _ ctx.haP.1)
        · exact hno_s ctx.a hx2_in (ctx.H.symm.symm _ _ ctx.haP.1)
      have hcov_Q : (x₁ = ctx.bK ∨ x₂ = ctx.bK) →
          ¬ (ctx.Q ∉ SH ∧ ∀ s ∈ SH, ¬ ctx.H.Adj s ctx.Q) := by
        intro h ⟨_, hno_s⟩
        rcases h with rfl | rfl
        · exact hno_s ctx.b hx1_in (ctx.H.symm.symm _ _ ctx.hbQ.1)
        · exact hno_s ctx.b hx2_in (ctx.H.symm.symm _ _ ctx.hbQ.1)
      have hcov_u : (x₁ = ctx.c_mateK ∨ x₂ = ctx.c_mateK) →
          ¬ (ctx.u ∉ SH ∧ ∀ s ∈ SH, ¬ ctx.H.Adj s ctx.u) := by
        intro h ⟨_, hno_s⟩
        rcases h with rfl | rfl
        · exact hno_s ctx.c_mate hx1_in (ctx.H.symm.symm _ _ ctx.huc.1)
        · exact hno_s ctx.c_mate hx2_in (ctx.H.symm.symm _ _ ctx.huc.1)
      have hSH_iso : IsK12IsolatingSet ctx.H SH := by
        -- Three cases for `{x₁, x₂} ⊆ {aK, bK, c_mateK}`:
        have hpair : ((x₁ = ctx.aK ∨ x₂ = ctx.aK) ∧ (x₁ = ctx.bK ∨ x₂ = ctx.bK)) ∨
            ((x₁ = ctx.bK ∨ x₂ = ctx.bK) ∧ (x₁ = ctx.c_mateK ∨ x₂ = ctx.c_mateK)) ∨
            ((x₁ = ctx.aK ∨ x₂ = ctx.aK) ∧ (x₁ = ctx.c_mateK ∨ x₂ = ctx.c_mateK)) := by
          rcases hx₁ with rfl | rfl | rfl <;> rcases hx₂ with rfl | rfl | rfl
          · exact (hne rfl).elim
          · exact Or.inl ⟨Or.inl rfl, Or.inr rfl⟩
          · exact Or.inr (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩)
          · exact Or.inl ⟨Or.inr rfl, Or.inl rfl⟩
          · exact (hne rfl).elim
          · exact Or.inr (Or.inl ⟨Or.inl rfl, Or.inr rfl⟩)
          · exact Or.inr (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩)
          · exact Or.inr (Or.inl ⟨Or.inr rfl, Or.inl rfl⟩)
          · exact (hne rfl).elim
        rcases hpair with ⟨ha_in, hb_in⟩ | ⟨hb_in, hc_in⟩ | ⟨ha_in, hc_in⟩
        · -- Both `P` and `Q` are covered: every residual vertex has color `c u`!
          have hblack : ∀ x, (x ∉ SH ∧ ∀ s ∈ SH, ¬ ctx.H.Adj s x) → ctx.c x = ctx.c ctx.u := by
            intro x hx
            have hxP : x ≠ ctx.P := fun h => hcov_P ha_in (h ▸ hx)
            have hxQ : x ≠ ctx.Q := fun h => hcov_Q hb_in (h ▸ hx)
            by_cases hxu : x = ctx.u
            · rw [hxu]
            · by_contra hne_c
              exact hnot_W ⟨x, by simp [hxP, hxu, hxQ]⟩ hne_c hx
          intro x hx y z hy hz hxy hxz
          exact maxCut_noncrossing_matching ctx.base.hsubcubicH ctx.hmax
            ⟨hxy, (hblack x hx).trans (hblack y hy).symm⟩
            ⟨hxz, (hblack x hx).trans (hblack z hz).symm⟩
        · -- Both `Q` and `u` are covered: only `P` and black `K` vertices can be residual!
          intro x hx y z hy hz hxy hxz
          by_cases hxP : x = ctx.P
          · subst hxP
            rcases (ctx.hAdj_P_iff y).mp hxy with rfl | rfl
            · exact (hcov_u hc_in hy).elim
            · rcases (ctx.hAdj_P_iff z).mp hxz with rfl | rfl
              · exact (hcov_u hc_in hz).elim
              · rfl
          · have hxu : x ≠ ctx.u := fun h => hcov_u hc_in (h ▸ hx)
            have hxQ : x ≠ ctx.Q := fun h => hcov_Q hb_in (h ▸ hx)
            have hcx : ctx.c x = ctx.c ctx.u := by
              by_contra hne_c; exact hnot_W ⟨x, by simp [hxP, hxu, hxQ]⟩ hne_c hx
            by_cases hxa : x = ctx.a
            · subst hxa
              have htoP : ∀ w, (w ∉ SH ∧ ∀ s ∈ SH, ¬ ctx.H.Adj s w) → ctx.H.Adj ctx.a w →
                  w = ctx.P := by
                intro w hw haw
                by_contra hwP
                have hwu : w ≠ ctx.u := fun h => hcov_u hc_in (h ▸ hw)
                have hwQ : w ≠ ctx.Q := fun h => hcov_Q hb_in (h ▸ hw)
                have hcw : ctx.c w = ctx.c ctx.u := by
                  by_contra hne_c; exact hnot_W ⟨w, by simp [hwP, hwu, hwQ]⟩ hne_c hw
                have h0 := ctx.ha_deg_high.2.2
                have hpos : 1 ≤ (noncrossingGraph ctx.H ctx.c).degree ctx.a := by
                  rw [← SimpleGraph.card_neighborFinset_eq_degree]
                  exact Finset.card_pos.mpr ⟨w, (SimpleGraph.mem_neighborFinset _ _ _).mpr
                    ⟨haw, hcol.1.trans hcw.symm⟩⟩
                omega
              exact (htoP y hy hxy).trans (htoP z hz hxz).symm
            · have hcol_nbr : ∀ w, (w ∉ SH ∧ ∀ s ∈ SH, ¬ ctx.H.Adj s w) → ctx.H.Adj x w →
                  ctx.c w = ctx.c ctx.u := by
                intro w hw hxw
                have hwP : w ≠ ctx.P := fun h => by
                  subst h
                  rcases (ctx.hAdj_P_iff x).mp (ctx.H.symm.symm _ _ hxw) with rfl | rfl
                  · exact hxu rfl
                  · exact hxa rfl
                have hwu : w ≠ ctx.u := fun h => hcov_u hc_in (h ▸ hw)
                have hwQ : w ≠ ctx.Q := fun h => hcov_Q hb_in (h ▸ hw)
                by_contra hne_c; exact hnot_W ⟨w, by simp [hwP, hwu, hwQ]⟩ hne_c hw
              exact maxCut_noncrossing_matching ctx.base.hsubcubicH ctx.hmax
                ⟨hxy, hcx.trans (hcol_nbr y hy hxy).symm⟩
                ⟨hxz, hcx.trans (hcol_nbr z hz hxz).symm⟩
        · -- Both `P` and `u` are covered: only `Q` and black `K` vertices can be residual!
          intro x hx y z hy hz hxy hxz
          by_cases hxQ : x = ctx.Q
          · subst hxQ
            rcases (ctx.hAdj_Q_iff y).mp hxy with rfl | rfl
            · exact (hcov_u hc_in hy).elim
            · rcases (ctx.hAdj_Q_iff z).mp hxz with rfl | rfl
              · exact (hcov_u hc_in hz).elim
              · rfl
          · have hxu : x ≠ ctx.u := fun h => hcov_u hc_in (h ▸ hx)
            have hxP : x ≠ ctx.P := fun h => hcov_P ha_in (h ▸ hx)
            have hcx : ctx.c x = ctx.c ctx.u := by
              by_contra hne_c; exact hnot_W ⟨x, by simp [hxP, hxu, hxQ]⟩ hne_c hx
            by_cases hxb : x = ctx.b
            · subst hxb
              have htoQ : ∀ w, (w ∉ SH ∧ ∀ s ∈ SH, ¬ ctx.H.Adj s w) → ctx.H.Adj ctx.b w →
                  w = ctx.Q := by
                intro w hw hbw
                by_contra hwQ
                have hwu : w ≠ ctx.u := fun h => hcov_u hc_in (h ▸ hw)
                have hwP : w ≠ ctx.P := fun h => hcov_P ha_in (h ▸ hw)
                have hcw : ctx.c w = ctx.c ctx.u := by
                  by_contra hne_c; exact hnot_W ⟨w, by simp [hwP, hwu, hwQ]⟩ hne_c hw
                have h0 := ctx.hb_deg_high.2.2
                have hpos : 1 ≤ (noncrossingGraph ctx.H ctx.c).degree ctx.b := by
                  rw [← SimpleGraph.card_neighborFinset_eq_degree]
                  exact Finset.card_pos.mpr ⟨w, (SimpleGraph.mem_neighborFinset _ _ _).mpr
                    ⟨hbw, hcol.2.1.trans hcw.symm⟩⟩
                omega
              exact (htoQ y hy hxy).trans (htoQ z hz hxz).symm
            · have hcol_nbr : ∀ w, (w ∉ SH ∧ ∀ s ∈ SH, ¬ ctx.H.Adj s w) → ctx.H.Adj x w →
                  ctx.c w = ctx.c ctx.u := by
                intro w hw hxw
                have hwQ : w ≠ ctx.Q := fun h => by
                  subst h
                  rcases (ctx.hAdj_Q_iff x).mp (ctx.H.symm.symm _ _ hxw) with rfl | rfl
                  · exact hxu rfl
                  · exact hxb rfl
                have hwu : w ≠ ctx.u := fun h => hcov_u hc_in (h ▸ hw)
                have hwP : w ≠ ctx.P := fun h => hcov_P ha_in (h ▸ hw)
                by_contra hne_c; exact hnot_W ⟨w, by simp [hwP, hwu, hwQ]⟩ hne_c hw
              exact maxCut_noncrossing_matching ctx.base.hsubcubicH ctx.hmax
                ⟨hxy, hcx.trans (hcol_nbr y hy hxy).symm⟩
                ⟨hxz, hcx.trans (hcol_nbr z hz hxz).symm⟩
      have hle : k12IsolationNumber ctx.H ≤ SH.card := k12IsolationNumber_le hSH_iso
      dsimp [EndportDistinctCtx.m] at hcardSH hm_ge2
      omega
    · -- `qstar ∉ D_B`: add `u`, covering `P, Q, c_mate` and all of `W(J)`!
      let SH : Finset {y : V | y ≠ v} := insert ctx.u (D_B.image (fun w => w.1.1))
      have hcardSH : SH.card ≤ ctx.m := by
        calc SH.card ≤ (D_B.image (fun w => w.1.1)).card + 1 := Finset.card_insert_le _ _
          _ ≤ D_B.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
          _ ≤ ctx.m := by omega
      have hSH_iso : IsK12IsolatingSet ctx.H SH := by
        have hblack : ∀ x, (x ∉ SH ∧ ∀ s ∈ SH, ¬ ctx.H.Adj s x) → ctx.c x = ctx.c ctx.u := by
          intro x ⟨hxnot, hno_s⟩
          have hxu : x ≠ ctx.u := fun h => hxnot (h ▸ Finset.mem_insert_self _ _)
          have hxP : x ≠ ctx.P := fun h => hno_s ctx.u (Finset.mem_insert_self _ _)
            (h ▸ ctx.H.symm.symm _ _ ctx.hPu.1)
          have hxQ : x ≠ ctx.Q := fun h => hno_s ctx.u (Finset.mem_insert_self _ _)
            (h ▸ ctx.huQ.1)
          by_contra hne_c
          obtain ⟨d, hdB, hdx⟩ := hcov_W_of_not_q hqB ⟨x, by simp [hxP, hxu, hxQ]⟩ hne_c
          exact hno_s d.1.1 (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨d, hdB, rfl⟩)) hdx.1
        intro x hx y z hy hz hxy hxz
        exact maxCut_noncrossing_matching ctx.base.hsubcubicH ctx.hmax
          ⟨hxy, (hblack x hx).trans (hblack y hy).symm⟩
          ⟨hxz, (hblack x hx).trans (hblack z hz).symm⟩
      have hle : k12IsolationNumber ctx.H ≤ SH.card := k12IsolationNumber_le hSH_iso
      dsimp [EndportDistinctCtx.m] at hcardSH hm_ge2
      omega
  · -- White half `D_W` has size ≤ `m - 1`.
    -- `D_W` covers every black vertex of `K` except at most one of `{x₁, x₂}`.
    obtain ⟨d₀, hd₀D, hd₀q⟩ := hDtds qstar
    have hcd₀ : ctx.cK d₀.1 ≠ ctx.c ctx.u := by
      have h1 := hbip_star d₀ qstar hd₀q
      rw [hcx1] at h1; exact h1
    have hd₀W : d₀ ∈ D_W := Finset.mem_filter.mpr ⟨hd₀D, hcd₀⟩
    have hd₀x1 : d₀.1 ≠ x₁ := fun h => hcd₀ (h ▸ hcx1)
    have hd₀_adj : ctx.J.Adj d₀.1 x₁ ∨ ctx.J.Adj d₀.1 x₂ := by
      obtain ⟨_, hadj⟩ := hd₀q
      rw [if_neg hd₀x1, if_pos rfl] at hadj
      exact hadj
    have hcov_other : ∀ x : ctx.KVert, ctx.cK x = ctx.c ctx.u → x ≠ x₁ → x ≠ x₂ →
        ∃ d ∈ D_W, ctx.J.Adj d.1 x := by
      intro x hcx hx1_ne hx2_ne
      obtain ⟨d, hdD, hdx⟩ := hDtds ⟨x, hx2_ne⟩
      have hcd : ctx.cK d.1 ≠ ctx.c ctx.u := by
        have h1 := hbip_star d ⟨x, hx2_ne⟩ hdx
        rw [hcx] at h1; exact h1
      have hdW : d ∈ D_W := Finset.mem_filter.mpr ⟨hdD, hcd⟩
      have hdx1 : d.1 ≠ x₁ := fun h => hcd (h ▸ hcx1)
      obtain ⟨_, hadj⟩ := hdx
      rw [if_neg hdx1, if_neg hx1_ne] at hadj
      exact ⟨d, hdW, hadj⟩
    -- Determine which terminal `x_miss ∈ {x₁, x₂}` might be missed by `D_W`:
    have hex_miss : ∃ x_miss : ctx.KVert,
        (x_miss = ctx.aK ∨ x_miss = ctx.bK ∨ x_miss = ctx.c_mateK) ∧
        ∀ x : ctx.KVert, ctx.cK x = ctx.c ctx.u → x ≠ x_miss → ∃ d ∈ D_W, ctx.J.Adj d.1 x := by
      rcases hd₀_adj with h1 | h2
      · refine ⟨x₂, hx₂, fun x hcx hx2_ne => ?_⟩
        by_cases hx1_eq : x = x₁
        · exact ⟨d₀, hd₀W, hx1_eq ▸ h1⟩
        · exact hcov_other x hcx hx1_eq hx2_ne
      · refine ⟨x₁, hx₁, fun x hcx hx1_ne => ?_⟩
        by_cases hx2_eq : x = x₂
        · exact ⟨d₀, hd₀W, hx2_eq ▸ h2⟩
        · exact hcov_other x hcx hx1_ne hx2_eq
    obtain ⟨x_miss, hmiss_in, hcov_miss⟩ := hex_miss
    -- Add `P` if `x_miss = aK`, `Q` if `x_miss = bK`, `u` if `x_miss = c_mateK`.
    -- In EVERY case, every residual vertex of `H` has color `≠ c u`!
    have hfinish : ∀ e : {y : V | y ≠ v},
        (e = ctx.P ∧ x_miss = ctx.aK) ∨ (e = ctx.Q ∧ x_miss = ctx.bK) ∨
        (e = ctx.u ∧ x_miss = ctx.c_mateK) → False := by
      intro e he
      let SH : Finset {y : V | y ≠ v} := insert e (D_W.image (fun w => w.1.1))
      have hcardSH : SH.card ≤ ctx.m := by
        calc SH.card ≤ (D_W.image (fun w => w.1.1)).card + 1 := Finset.card_insert_le _ _
          _ ≤ D_W.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
          _ ≤ ctx.m := by omega
      have hwhite : ∀ x, (x ∉ SH ∧ ∀ s ∈ SH, ¬ ctx.H.Adj s x) → ctx.c x ≠ ctx.c ctx.u := by
        intro x ⟨hxnot, hno_s⟩ hcol_x
        have hxe : x ≠ e := fun h => hxnot (h ▸ Finset.mem_insert_self _ _)
        have hxu : x ≠ ctx.u := by
          rcases he with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact fun h => hno_s ctx.P (Finset.mem_insert_self _ _) (h ▸ ctx.hPu.1)
          · exact fun h => hno_s ctx.Q (Finset.mem_insert_self _ _)
              (h ▸ ctx.H.symm.symm _ _ ctx.huQ.1)
          · exact hxe
        have hxP : x ≠ ctx.P := fun h => hcol.2.2.2.2 (h ▸ hcol_x)
        have hxQ : x ≠ ctx.Q := fun h => hcol.2.2.2.2 (hcol.2.2.2.1.trans (h ▸ hcol_x))
        let xK : ctx.KVert := ⟨x, by simp [hxP, hxu, hxQ]⟩
        have hx_ne_miss : xK ≠ x_miss := by
          intro heq
          rcases he with ⟨rfl, hm⟩ | ⟨rfl, hm⟩ | ⟨rfl, hm⟩
          · rw [hm] at heq
            have hx : x = ctx.a := congrArg Subtype.val heq
            exact hno_s ctx.P (Finset.mem_insert_self _ _) (hx.symm ▸ ctx.haP.1)
          · rw [hm] at heq
            have hx : x = ctx.b := congrArg Subtype.val heq
            exact hno_s ctx.Q (Finset.mem_insert_self _ _) (hx.symm ▸ ctx.hbQ.1)
          · rw [hm] at heq
            have hx : x = ctx.c_mate := congrArg Subtype.val heq
            exact hno_s ctx.u (Finset.mem_insert_self _ _) (hx.symm ▸ ctx.huc.1)
        obtain ⟨d, hdW, hdx⟩ := hcov_miss xK hcol_x hx_ne_miss
        exact hno_s d.1.1 (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨d, hdW, rfl⟩)) hdx.1
      have hSH_iso : IsK12IsolatingSet ctx.H SH := by
        intro x hx y z hy hz hxy hxz
        have hcx := hwhite x hx
        have hcy := hwhite y hy
        have hcz := hwhite z hz
        have h1 : ctx.c x = ctx.c y := bool_eq_of_ne_ne hcx hcy
        have h2 : ctx.c x = ctx.c z := bool_eq_of_ne_ne hcx hcz
        exact maxCut_noncrossing_matching ctx.base.hsubcubicH ctx.hmax ⟨hxy, h1⟩ ⟨hxz, h2⟩
      have hle : k12IsolationNumber ctx.H ≤ SH.card := k12IsolationNumber_le hSH_iso
      dsimp [EndportDistinctCtx.m] at hcardSH hm_ge2
      omega
    rcases hmiss_in with h | h | h
    · exact hfinish ctx.P (Or.inl ⟨rfl, h⟩)
    · exact hfinish ctx.Q (Or.inr (Or.inl ⟨rfl, h⟩))
    · exact hfinish ctx.u (Or.inr (Or.inr ⟨rfl, h⟩))

end BasicFacts

/-! ## 7. Case 1 (`endportDistinct_case1`) and Shared `attachX` Contradiction -/

section Cases

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {v : V}

/-- Shared `attachX` contradiction used in Case 1 (no low triple) and Subcase 2.0:
whenever every low triple of `ctx.J` contains `ctx.c_mateK`, attaching the triangle gadget `X`
to `ctx.c_mateK` contradicts Henning–Yeo Theorem 2 together with `(L1)` and `(L2)`. -/
lemma endportDistinct_contra_of_all_triples_use_c_mate (ctx : EndportDistinctCtx G v)
    (hHY : HYHypothesis)
    (hno : ∀ x y z : ctx.KVert, x ≠ z → ctx.J.Adj x y → ctx.J.Adj y z →
      ctx.J.degree x = 2 → ctx.J.degree y = 2 → ctx.J.degree z = 2 →
      x = ctx.c_mateK ∨ y = ctx.c_mateK ∨ z = ctx.c_mateK) :
    False := by
  obtain ⟨hcardK, hm_ge2, _, hcol, _, _, _, hconnJ, hminJ⟩ := endportDistinct_frozen_core ctx
  let Jplus := attachX ctx.J {ctx.c_mateK}
  have hcard_plus : Fintype.card (ctx.KVert ⊕ Fin 3) = 4 * ctx.m + 3 := by
    rw [Fintype.card_sum, hcardK, Fintype.card_fin]
  have hconn_plus : Jplus.Connected :=
    attachX_connected hconnJ (Finset.singleton_nonempty ctx.c_mateK)
  have hmin_plus : ∀ w : ctx.KVert ⊕ Fin 3, 2 ≤ Jplus.degree w := by
    intro w
    cases w with
    | inl x =>
      rw [attachX_degree_inl]
      have hx := hminJ x
      omega
    | inr i =>
      fin_cases i
      · change 2 ≤ (attachX ctx.J {ctx.c_mateK}).degree (Sum.inr 0)
        rw [attachX_degree_inr_zero]; simp
      · change 2 ≤ (attachX ctx.J {ctx.c_mateK}).degree (Sum.inr 1)
        rw [attachX_degree_inr_one]
      · change 2 ≤ (attachX ctx.J {ctx.c_mateK}).degree (Sum.inr 2)
        rw [attachX_degree_inr_two]
  have hhigh_plus : ∃ w : ctx.KVert ⊕ Fin 3, 3 ≤ Jplus.degree w := by
    refine ⟨Sum.inr 0, ?_⟩
    rw [attachX_degree_inr_zero]; simp
  have hno_plus := attachX_singleton_no_low_triple ctx.J ctx.c_mateK (hminJ ctx.c_mateK) hno
  have hch0 : hyChargedCount Jplus = 0 := hyChargedCount_eq_zero_of_no_low_triple hno_plus
  have hbound := hy_bound Jplus hHY hconn_plus hmin_plus hhigh_plus
    (atMostOne_ge4_of_no_low_triple hno_plus)
  rw [hcard_plus, hch0, add_zero] at hbound
  have hgt_le : totalDominationNumber Jplus ≤ 2 * ctx.m + 1 := by omega
  obtain ⟨D, hDcard, hDtds, hDright, hc_in_D⟩ :=
    attachX_singleton_exists_min_tds ctx.c_mateK (hasNoIsolated_of_two_le_degree hmin_plus)
  change D.card = totalDominationNumber Jplus at hDcard
  let D_B : Finset ctx.KVert :=
    Finset.univ.filter (fun w => Sum.inl w ∈ D ∧ ctx.cK w = ctx.c ctx.u)
  let D_W : Finset ctx.KVert :=
    Finset.univ.filter (fun w => Sum.inl w ∈ D ∧ ctx.cK w ≠ ctx.c ctx.u)
  have hdisj : Disjoint D_B D_W := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
  have hD_card_eq : D_B.card + D_W.card + 1 = D.card := by
    let D_L : Finset (ctx.KVert ⊕ Fin 3) := (D_B ∪ D_W).map ⟨Sum.inl, Sum.inl_injective⟩
    have hD_eq : D = insert (Sum.inr 0) D_L := by
      ext x
      cases x with
      | inl w =>
        simp only [D_L, D_B, D_W, Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_map,
          Function.Embedding.coeFn_mk, Sum.inl.injEq, exists_eq_right, Finset.mem_union,
          Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases h : ctx.cK w = ctx.c ctx.u <;> simp [h]
      | inr i =>
        simp only [D_L, Finset.mem_insert, Sum.inr.injEq, Finset.mem_map,
          Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false, or_false]
        exact hDright i
    have hnot : Sum.inr (0 : Fin 3) ∉ D_L := by
      simp [D_L]
    rw [hD_eq, Finset.card_insert_of_notMem hnot, Finset.card_map,
      Finset.card_union_of_disjoint hdisj]
  -- `(L1)` applies to `D_B`:
  have hDB_ge : ctx.m + 1 ≤ D_B.card := by
    apply endportDistinct_L1 ctx D_B
    · intro s hs; exact (Finset.mem_filter.mp hs).2.2
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_in_D, hcol.2.2.1⟩
    · intro w hw
      obtain ⟨d, hdD, hdw⟩ := hDtds (Sum.inl w)
      cases d with
      | inr i =>
        rcases hdw with ⟨hmem, _⟩
        have hwc : w = ctx.c_mateK := Finset.mem_singleton.mp hmem
        exact (hw (hwc ▸ hcol.2.2.1)).elim
      | inl x =>
        have hxJ : ctx.J.Adj x w := hdw
        have hcx : ctx.cK x = ctx.c ctx.u := bool_eq_of_ne_right hxJ.2 hw
        exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdD, hcx⟩, hxJ⟩
  -- `(L2)` applies to `D_W`:
  have hDW_ge : ctx.m ≤ D_W.card := by
    apply endportDistinct_L2 ctx D_W
    · intro s hs; exact (Finset.mem_filter.mp hs).2.2
    · intro x hcx hxc
      obtain ⟨d, hdD, hdx⟩ := hDtds (Sum.inl x)
      cases d with
      | inr i =>
        rcases hdx with ⟨hmem, _⟩
        exact (hxc (Finset.mem_singleton.mp hmem)).elim
      | inl w =>
        have hwJ : ctx.J.Adj w x := hdx
        have hcw : ctx.cK w ≠ ctx.c ctx.u := fun h => hwJ.2 (h.trans hcx.symm)
        exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdD, hcw⟩, hwJ⟩
  omega

/-- Helper: every `K`-vertex has `J`-degree at most `3`. -/
lemma EndportDistinctCtx.hJ_deg_le_three (ctx : EndportDistinctCtx G v) (x : ctx.KVert) :
    ctx.J.degree x ≤ 3 := by
  have h1 := ctx.hJ_deg x
  have h2 := degree_crossing_add_noncrossing ctx.H ctx.c x.1
  have h3 := ctx.base.hsubcubicH x.1
  change (crossingGraph ctx.H ctx.c).degree x.1 + (noncrossingGraph ctx.H ctx.c).degree x.1 =
    ctx.H.degree x.1 at h2
  change ctx.H.degree x.1 ≤ 3 at h3
  omega

/-- **Item 5: Case 1** (`endportDistinct_case1`):
If `t` is black (`c t = c u`) and `t` is not central in any low triple in `crossingGraph H c`,
derive `False`. -/
theorem endportDistinct_case1 (ctx : EndportDistinctCtx G v) (hHY : HYHypothesis)
    (ht_black : ctx.c ctx.t = ctx.c ctx.u)
    (ht_not_mid : ∀ x y : {w : V | w ≠ v}, x ≠ y →
      (crossingGraph ctx.H ctx.c).Adj x ctx.t →
      (crossingGraph ctx.H ctx.c).Adj ctx.t y →
      (crossingGraph ctx.H ctx.c).degree x = 2 →
      (crossingGraph ctx.H ctx.c).degree y = 2 → False) :
    False := by
  obtain ⟨_, _, hdK, hcol, _, _, _, _, hminJ⟩ := endportDistinct_frozen_core ctx
  -- Step 1: Every `J`-neighbor `w` of `c_mateK` has `ctx.J.degree w = 3`.
  have hc_nbr_high : ∀ w : ctx.KVert, ctx.J.Adj ctx.c_mateK w → ctx.J.degree w = 3 := by
    intro w hcw
    have hle3 := ctx.hJ_deg_le_three w
    have hge2 := hminJ w
    by_contra hne3
    have hdw2 : ctx.J.degree w = 2 := by omega
    have hcw_col : ctx.cK w ≠ ctx.c ctx.u := fun h => hcw.2 (hcol.2.2.1.trans h.symm)
    have hwa : w ≠ ctx.aK := fun h => hcw_col (h ▸ hcol.1)
    have hwb : w ≠ ctx.bK := fun h => hcw_col (h ▸ hcol.2.1)
    have hwc : w ≠ ctx.c_mateK := (ctx.J.ne_of_adj hcw).symm
    have hwt : w ≠ ctx.tK := fun h => hcw_col (h ▸ ht_black)
    have hw_degH : ctx.H.degree w.1 = 3 := by
      rcases ctx.base.hdegH_two_or_three w.1 with h2 | h3
      · rcases (ctx.hports_eq w.1).mp h2 with hP | hQ | ht
        · exact (w.2 (by simp [hP])).elim
        · exact (w.2 (by simp [hQ])).elim
        · exact (hwt (Subtype.ext ht)).elim
      · exact h3
    have hw_cdegH : (crossingGraph ctx.H ctx.c).degree w.1 = 2 := by
      have h := ctx.hJ_deg w
      simp only [hwa, hwb, or_self, ↓reduceIte, Nat.sub_zero] at h
      omega
    have hw_ncdegH : (noncrossingGraph ctx.H ctx.c).degree w.1 = 1 := by
      have hsum := degree_crossing_add_noncrossing ctx.H ctx.c w.1
      omega
    have hcw_neH : ctx.c_mate ≠ w.1 := fun h => hwc (Subtype.ext h.symm)
    let U2 : Finset {y : V | y ≠ v} := {ctx.c_mate, w.1}
    have hsl2 : ∑ x ∈ U2, switchSlack ctx.H ctx.c x = 2 := by
      rw [Finset.sum_pair hcw_neH]
      have hc1 : switchSlack ctx.H ctx.c ctx.c_mate = 1 := by
        have h := ctx.hc_mate_deg; unfold switchSlack; omega
      have hw1 : switchSlack ctx.H ctx.c w.1 = 1 := by
        unfold switchSlack; omega
      omega
    have hF2 : edgeCountIn (crossingGraph ctx.H ctx.c) U2 = 1 := by
      rw [edgeCountIn_pair _ hcw_neH, if_pos (show (crossingGraph ctx.H ctx.c).Adj ctx.c_mate w.1 from hcw)]
    have hN2 : edgeCountIn (noncrossingGraph ctx.H ctx.c) U2 = 0 := by
      rw [edgeCountIn_pair _ hcw_neH, if_neg (fun h => hcw.2 h.2)]
    have hloss0 : (∑ x ∈ U2, switchSlack ctx.H ctx.c x) -
        2 * (edgeCountIn (crossingGraph ctx.H ctx.c) U2 : ℤ) +
        2 * (edgeCountIn (noncrossingGraph ctx.H ctx.c) U2 : ℤ) = 0 := by
      rw [hsl2, hF2, hN2]; norm_num
    let c' := switchCut ctx.c U2
    have hmax' : IsMaxCut ctx.H c' := isMaxCut_switchCut_of_loss_eq_zero ctx.hmax hloss0
    have hP_not : ctx.P ∉ U2 := by
      simp only [U2, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => ctx.hdistinct.2.2.1 (by simp [h]), fun h => w.2 (by simp [h])⟩
    have hQ_not : ctx.Q ∉ U2 := by
      simp only [U2, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => ctx.hdistinct.2.2.1 (by simp [h]), fun h => w.2 (by simp [h])⟩
    have hu_not : ctx.u ∉ U2 := by
      simp only [U2, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => ctx.hdistinct.2.2.1 (by simp [h]), fun h => w.2 (by simp [h])⟩
    have ht_not : ctx.t ∉ U2 := by
      simp only [U2, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨ctx.hdistinct.2.2.2.2.2.2.2.2.symm, fun h => hwt (Subtype.ext h.symm)⟩
    have hc_in : ctx.c_mate ∈ U2 := by simp [U2]
    have hu_cdeg3 : (crossingGraph ctx.H c').degree ctx.u = 3 := by
      have hsub : ({ctx.P, ctx.Q, ctx.c_mate} : Finset _) ⊆
          (crossingGraph ctx.H c').neighborFinset ctx.u := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [SimpleGraph.mem_neighborFinset]
        rcases hx with rfl | rfl | rfl
        · refine ⟨ctx.H.symm.symm _ _ ctx.hPu.1, ?_⟩
          simp only [c', switchCut, hu_not, hP_not, ↓reduceIte]
          exact ctx.hPu.2.symm
        · refine ⟨ctx.huQ.1, ?_⟩
          simp only [c', switchCut, hu_not, hQ_not, ↓reduceIte]
          exact ctx.huQ.2
        · refine ⟨ctx.huc.1, ?_⟩
          simp only [c', switchCut, hu_not, hc_in, ↓reduceIte]
          exact (bool_not_ne_of_eq ctx.huc.2.symm).symm
      have hcP : ctx.c_mate ≠ ctx.P := fun h => ctx.hdistinct.2.2.1 (by simp [h])
      have hcQ : ctx.c_mate ≠ ctx.Q := fun h => ctx.hdistinct.2.2.1 (by simp [h])
      have hcard3 : ({ctx.P, ctx.Q, ctx.c_mate} : Finset _).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hcQ.symm]
        · simp [ctx.hPQ, hcP.symm]
      have hge3 : 3 ≤ (crossingGraph ctx.H c').degree ctx.u := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact hcard3 ▸ Finset.card_le_card hsub
      have hsum := degree_crossing_add_noncrossing ctx.H c' ctx.u
      have hu3 : ctx.H.degree ctx.u = 3 := ctx.hu_deg
      omega
    obtain ⟨p', u', q', hpq', hp'2, _, hq'2, _, hu'c2, _, hp'u', hu'q'⟩ := ctx.base.huni c' hmax'
    have hcp'q' : c' p' = c' q' := bool_eq_of_ne_ne hp'u'.2 hu'q'.2.symm
    have hct_ne_P : c' ctx.t ≠ c' ctx.P := by
      simp only [c', switchCut, ht_not, hP_not, ↓reduceIte]
      rw [ht_black]; exact hcol.2.2.2.2.symm
    have hct_ne_Q : c' ctx.t ≠ c' ctx.Q := by
      simp only [c', switchCut, ht_not, hQ_not, ↓reduceIte]
      rw [ht_black, ← hcol.2.2.2.1]; exact hcol.2.2.2.2.symm
    have hPQ_common : (crossingGraph ctx.H c').Adj ctx.P u' →
        (crossingGraph ctx.H c').Adj u' ctx.Q → False := by
      intro hPu' hu'Q
      rcases (ctx.hAdj_P_iff u').mp hPu'.1 with rfl | rfl
      · change (crossingGraph ctx.H c').degree ctx.u = 2 at hu'c2; omega
      · rcases (ctx.hAdj_Q_iff ctx.a).mp (ctx.H.symm.symm _ _ hu'Q.1) with h1 | h2
        · exact ctx.ha_ne_u h1
        · exact ctx.hab h2
    rcases (ctx.hports_eq p').mp hp'2 with rfl | rfl | rfl <;>
      rcases (ctx.hports_eq q').mp hq'2 with rfl | rfl | rfl
    · exact hpq' rfl
    · exact hPQ_common hp'u' hu'q'
    · exact hct_ne_P hcp'q'.symm
    · exact hPQ_common ((crossingGraph ctx.H c').symm.symm _ _ hu'q')
        ((crossingGraph ctx.H c').symm.symm _ _ hp'u')
    · exact hpq' rfl
    · exact hct_ne_Q hcp'q'.symm
    · exact hct_ne_P hcp'q'
    · exact hct_ne_Q hcp'q'
    · exact hpq' rfl
  -- Step 2: Every low triple `x - y - z` of `J` has form `{aK or bK} - y - tK`.
  have htriple_form : ∀ x y z : ctx.KVert, x ≠ z →
      ctx.J.Adj x y → ctx.J.Adj y z →
      ctx.J.degree x = 2 → ctx.J.degree y = 2 → ctx.J.degree z = 2 →
      ((x = ctx.aK ∨ x = ctx.bK) ∧ z = ctx.tK) ∨
      ((z = ctx.aK ∨ z = ctx.bK) ∧ x = ctx.tK) := by
    intro x y z hxz hxy hyz hdx hdy hdz
    have hxc : x ≠ ctx.c_mateK := fun h => by
      have := hc_nbr_high y (h ▸ hxy); omega
    have hyc : y ≠ ctx.c_mateK := fun h => by
      have := hc_nbr_high z (h ▸ hyz); omega
    have hzc : z ≠ ctx.c_mateK := fun h => by
      have := hc_nbr_high y (ctx.J.symm.symm _ _ (h ▸ hyz)); omega
    have hct : x = ctx.tK ∨ y = ctx.tK ∨ z = ctx.tK := by
      rcases endportDistinct_small_triple ctx hxz hxy hyz hdx hdy hdz with hc | ht
      · rcases hc with h | h | h
        · exact (hxc h).elim
        · exact (hyc h).elim
        · exact (hzc h).elim
      · exact ht
    have hy_ne_t : y ≠ ctx.tK := by
      rintro rfl
      have hcx : ctx.cK x ≠ ctx.c ctx.u := fun h => hxy.2 (h.trans ht_black.symm)
      have hcz : ctx.cK z ≠ ctx.c ctx.u := fun h => hyz.2 (ht_black.trans h.symm)
      have hxa : x ≠ ctx.aK := fun h => hcx (h ▸ hcol.1)
      have hxb : x ≠ ctx.bK := fun h => hcx (h ▸ hcol.2.1)
      have hza : z ≠ ctx.aK := fun h => hcz (h ▸ hcol.1)
      have hzb : z ≠ ctx.bK := fun h => hcz (h ▸ hcol.2.1)
      have hdxH : (crossingGraph ctx.H ctx.c).degree x.1 = 2 := by
        have h := ctx.hJ_deg x; simp only [hxa, hxb, or_self, ↓reduceIte, Nat.sub_zero] at h; omega
      have hdzH : (crossingGraph ctx.H ctx.c).degree z.1 = 2 := by
        have h := ctx.hJ_deg z; simp only [hza, hzb, or_self, ↓reduceIte, Nat.sub_zero] at h; omega
      exact ht_not_mid x.1 z.1 (fun h => hxz (Subtype.ext h)) hxy hyz hdxH hdzH
    have hend_ab : ∀ {p q : ctx.KVert}, p ≠ ctx.tK →
        ctx.J.Adj p q → ctx.J.Adj q ctx.tK →
        ctx.J.degree p = 2 → ctx.J.degree q = 2 →
        p = ctx.aK ∨ p = ctx.bK := by
      intro p q hpt hpq hqt hdp hdq
      by_contra hnot_ab
      push Not at hnot_ab
      have hcq : ctx.cK q ≠ ctx.c ctx.u := fun h => hqt.2 (h.trans ht_black.symm)
      have hqa : q ≠ ctx.aK := fun h => hcq (h ▸ hcol.1)
      have hqb : q ≠ ctx.bK := fun h => hcq (h ▸ hcol.2.1)
      have hqt_ne : q ≠ ctx.tK := ctx.J.ne_of_adj hqt
      have hdpH : (crossingGraph ctx.H ctx.c).degree p.1 = 2 := by
        have h := ctx.hJ_deg p
        simp only [hnot_ab.1, hnot_ab.2, or_self, ↓reduceIte, Nat.sub_zero] at h; omega
      have hdqH : (crossingGraph ctx.H ctx.c).degree q.1 = 2 := by
        have h := ctx.hJ_deg q
        simp only [hqa, hqb, or_self, ↓reduceIte, Nat.sub_zero] at h; omega
      have hdtH : (crossingGraph ctx.H ctx.c).degree ctx.t = 2 :=
        (ctx.base.hport_cdeg ctx.hmax ctx.ht_deg).1
      have htype := maxCut_noleaf_triple_type ctx.base.htfH ctx.base.hdegH_two_or_three
        ctx.base.hports_indep ctx.base.hnoleaf ctx.hmax
        (fun h => hpt (Subtype.ext h)) hpq hqt hdpH hdqH hdtH
      have hp3 : ctx.H.degree p.1 = 3 := by
        rcases ctx.base.hdegH_two_or_three p.1 with h2 | h3
        · rcases (ctx.hports_eq p.1).mp h2 with hP | hQ | ht
          · exact (p.2 (by simp [hP])).elim
          · exact (p.2 (by simp [hQ])).elim
          · exact (hpt (Subtype.ext ht)).elim
        · exact h3
      have hq3 : ctx.H.degree q.1 = 3 := by
        rcases ctx.base.hdegH_two_or_three q.1 with h2 | h3
        · rcases (ctx.hports_eq q.1).mp h2 with hP | hQ | ht
          · exact (q.2 (by simp [hP])).elim
          · exact (q.2 (by simp [hQ])).elim
          · exact (hqt_ne (Subtype.ext ht)).elim
        · exact h3
      rcases htype with ⟨_, hq2, _⟩ | ⟨hp2, _, _⟩
      · change ctx.H.degree q.1 = 2 at hq2; omega
      · change ctx.H.degree p.1 = 2 at hp2; omega
    rcases hct with rfl | hyt | rfl
    · exact Or.inr ⟨hend_ab hxz.symm (ctx.J.symm.symm _ _ hyz) (ctx.J.symm.symm _ _ hxy) hdz hdy, rfl⟩
    · exact (hy_ne_t hyt).elim
    · exact Or.inl ⟨hend_ab hxz hxy hyz hdx hdy, rfl⟩
  -- Step 3: Symmetric handler when `a' - w - tK` is a low triple (`{a', b'} = {aK, bK}`).
  have hhandle_triple : ∀ (a' b' w : ctx.KVert),
      ((a' = ctx.aK ∧ b' = ctx.bK) ∨ (a' = ctx.bK ∧ b' = ctx.aK)) →
      ctx.J.Adj a' w → ctx.J.Adj w ctx.tK → ctx.J.degree w = 2 → False := by
    intro a' b' w hab' haw hwt hdw
    have ha'_mem : a' = ctx.aK ∨ a' = ctx.bK ∨ a' = ctx.c_mateK := by
      rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    have hb'_mem : b' = ctx.aK ∨ b' = ctx.bK ∨ b' = ctx.c_mateK := by
      rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    have ha'_ne_b' : a' ≠ b' := by
      rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hdK.1
      · exact hdK.1.symm
    have ha'_ne_c : a' ≠ ctx.c_mateK := by
      rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hdK.2.1
      · exact hdK.2.2.1
    have hb'_ne_c : b' ≠ ctx.c_mateK := by
      rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hdK.2.2.1
      · exact hdK.2.1
    have ha'_ne_t : a' ≠ ctx.tK := by
      rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hdK.2.2.2.1
      · exact hdK.2.2.2.2.1
    have hb'_ne_t : b' ≠ ctx.tK := by
      rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hdK.2.2.2.2.1
      · exact hdK.2.2.2.1
    have hca' : ctx.cK a' = ctx.c ctx.u := by
      rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hcol.1
      · exact hcol.2.1
    have hcb' : ctx.cK b' = ctx.c ctx.u := by
      rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hcol.2.1
      · exact hcol.1
    have hda' : ctx.J.degree a' = 2 := by
      rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ctx.hJ_deg_ports.2.1
      · exact ctx.hJ_deg_ports.2.2.2.1
    have hdb' : ctx.J.degree b' = 2 := by
      rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ctx.hJ_deg_ports.2.2.2.1
      · exact ctx.hJ_deg_ports.2.1
    -- No low `w'` can neighbor both `b'` and `tK`.
    have hno_b'_triple : ∀ w' : ctx.KVert, ctx.J.Adj b' w' → ctx.J.Adj w' ctx.tK →
        ctx.J.degree w' = 2 → False := by
      intro w' hb'w' hw't hdw'
      by_cases hww' : w' = w
      · subst hww'
        have hsub : ({a', b', ctx.tK} : Finset ctx.KVert) ⊆ ctx.J.neighborFinset w' := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [SimpleGraph.mem_neighborFinset]
          rcases hx with rfl | rfl | rfl
          · exact ctx.J.symm.symm _ _ haw
          · exact ctx.J.symm.symm _ _ hb'w'
          · exact hw't
        have h3 : ({a', b', ctx.tK} : Finset ctx.KVert).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hb'_ne_t]
          · simp [ha'_ne_b', ha'_ne_t]
        have hle := Finset.card_le_card hsub
        rw [h3, SimpleGraph.card_neighborFinset_eq_degree] at hle
        omega
      · have hcw : ctx.cK w ≠ ctx.c ctx.u := fun h => hwt.2 (h.trans ht_black.symm)
        have hcw' : ctx.cK w' ≠ ctx.c ctx.u := fun h => hw't.2 (h.trans ht_black.symm)
        have hdwH : (crossingGraph ctx.H ctx.c).degree w.1 = 2 := by
          have h := ctx.hJ_deg w
          have h1 : w ≠ ctx.aK := fun hh => hcw (hh ▸ hcol.1)
          have h2 : w ≠ ctx.bK := fun hh => hcw (hh ▸ hcol.2.1)
          simp only [h1, h2, or_self, ↓reduceIte, Nat.sub_zero] at h; omega
        have hdw'H : (crossingGraph ctx.H ctx.c).degree w'.1 = 2 := by
          have h := ctx.hJ_deg w'
          have h1 : w' ≠ ctx.aK := fun hh => hcw' (hh ▸ hcol.1)
          have h2 : w' ≠ ctx.bK := fun hh => hcw' (hh ▸ hcol.2.1)
          simp only [h1, h2, or_self, ↓reduceIte, Nat.sub_zero] at h; omega
        exact ht_not_mid w.1 w'.1 (fun h => hww' (Subtype.ext h.symm)) hwt
          (ctx.J.symm.symm _ _ hw't) hdwH hdw'H
    -- Hence EVERY low triple of `J` contains `a'`!
    have hall_use_a' : ∀ p q r : ctx.KVert, p ≠ r →
        ctx.J.Adj p q → ctx.J.Adj q r →
        ctx.J.degree p = 2 → ctx.J.degree q = 2 → ctx.J.degree r = 2 →
        p = a' ∨ r = a' := by
      intro p q r hpr hpq hqr hdp hdq hdr
      rcases htriple_form p q r hpr hpq hqr hdp hdq hdr with ⟨hpab, rfl⟩ | ⟨hrab, rfl⟩
      · have hpa' : p = a' ∨ p = b' := by
          rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hpab
          · exact hpab.symm
        rcases hpa' with rfl | rfl
        · exact Or.inl rfl
        · exact (hno_b'_triple q hpq hqr hdq).elim
      · have hra' : r = a' ∨ r = b' := by
          rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hrab
          · exact hrab.symm
        rcases hra' with rfl | rfl
        · exact Or.inr rfl
        · exact (hno_b'_triple q (ctx.J.symm.symm _ _ hqr) (ctx.J.symm.symm _ _ hpq) hdq).elim
    -- Find `a'`'s second `J`-neighbor `z ≠ w`.
    have hex_z : ∃ z : ctx.KVert, z ≠ w ∧ ctx.J.Adj a' z := by
      have hcard : ((ctx.J.neighborFinset a').erase w).card = 1 := by
        rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr haw),
          SimpleGraph.card_neighborFinset_eq_degree, hda']
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < ((ctx.J.neighborFinset a').erase w).card)
      rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hz
      exact ⟨z, hz.1, hz.2⟩
    obtain ⟨z, hzw, ha'z⟩ := hex_z
    have hNa' : ctx.J.neighborFinset a' = {w, z} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [SimpleGraph.mem_neighborFinset]
        rcases hx with rfl | rfl
        · exact haw
        · exact ha'z
      · rw [Finset.card_pair hzw.symm, SimpleGraph.card_neighborFinset_eq_degree, hda']
    have hcw_not_c : ¬ ctx.J.Adj w ctx.c_mateK := fun h => by
      have := hc_nbr_high w (ctx.J.symm.symm _ _ h); omega
    by_cases hzc : ctx.J.Adj z ctx.c_mateK
    · -- Subcase 1b: `z` neighbors `c_mateK` (hence `J.degree z = 3`), identify `(a', b')`.
      have hdz3 : ctx.J.degree z = 3 := hc_nbr_high z (ctx.J.symm.symm _ _ hzc)
      have hwb'_not : ¬ ctx.J.Adj b' w := fun h => hno_b'_triple w h hwt hdw
      have hnot_ab_adj : ¬ ctx.J.Adj a' b' := fun h => h.2 (hca'.trans hcb'.symm)
      let Jstar := identGraph ctx.J a' b'
      let qstar : {x : ctx.KVert // x ≠ b'} := ⟨a', ha'_ne_b'⟩
      have hdeg_q : 3 ≤ Jstar.degree qstar := by
        rw [identGraph_degree_merged ctx.J ha'_ne_b' hnot_ab_adj]
        have hsub : insert w (ctx.J.neighborFinset b') ⊆
            ctx.J.neighborFinset a' ∪ ctx.J.neighborFinset b' := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Finset.mem_union_left _ ((SimpleGraph.mem_neighborFinset _ _ _).mpr haw)
          · exact Finset.mem_union_right _ hx'
        have hw_not : w ∉ ctx.J.neighborFinset b' := by
          rw [SimpleGraph.mem_neighborFinset]; exact hwb'_not
        have h3 : (insert w (ctx.J.neighborFinset b')).card = 3 := by
          rw [Finset.card_insert_of_notMem hw_not, SimpleGraph.card_neighborFinset_eq_degree, hdb']
        exact h3 ▸ Finset.card_le_card hsub
      have hdeg_other_eq : ∀ u : {x : ctx.KVert // x ≠ b'}, u.1 ≠ a' → u.1 ≠ z →
          Jstar.degree u = ctx.J.degree u.1 := by
        intro u hua huz
        rw [identGraph_degree_other ctx.J ha'_ne_b' u hua]
        have hnot_both : ¬ (ctx.J.Adj u.1 a' ∧ ctx.J.Adj u.1 b') := by
          rintro ⟨h1, h2⟩
          have hmem : u.1 ∈ ctx.J.neighborFinset a' :=
            (SimpleGraph.mem_neighborFinset _ _ _).mpr (ctx.J.symm.symm _ _ h1)
          rw [hNa', Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl
          · exact hwb'_not (ctx.J.symm.symm _ _ h2)
          · exact huz rfl
        rw [if_neg hnot_both, Nat.sub_zero]
      have hmin_star : ∀ u : {x : ctx.KVert // x ≠ b'}, 2 ≤ Jstar.degree u := by
        intro u
        by_cases hua : u.1 = a'
        · have heq : u = qstar := Subtype.ext hua
          rw [heq]; omega
        · by_cases huz : u.1 = z
          · rw [identGraph_degree_other ctx.J ha'_ne_b' u hua, huz, hdz3]
            split_ifs <;> omega
          · rw [hdeg_other_eq u hua huz]; exact hminJ u.1
      apply endportDistinct_ident_lift ctx hHY ha'_mem hb'_mem ha'_ne_b' hmin_star
      intro y hdy p q hyp hyq hdp hdq
      change Jstar.degree y = 2 at hdy
      change Jstar.degree p = 2 at hdp
      change Jstar.degree q = 2 at hdq
      have hy_ne_a' : y.1 ≠ a' := fun h => by
        have : y = qstar := Subtype.ext h; rw [this] at hdy; omega
      have hp_ne_a' : p.1 ≠ a' := fun h => by
        have : p = qstar := Subtype.ext h; rw [this] at hdp; omega
      have hq_ne_a' : q.1 ≠ a' := fun h => by
        have : q = qstar := Subtype.ext h; rw [this] at hdq; omega
      have hpyJ : ctx.J.Adj p.1 y.1 := by
        obtain ⟨_, hadj⟩ := hyp
        rw [if_neg hy_ne_a', if_neg hp_ne_a'] at hadj
        exact ctx.J.symm.symm _ _ hadj
      have hyqJ : ctx.J.Adj y.1 q.1 := by
        obtain ⟨_, hadj⟩ := hyq
        rw [if_neg hy_ne_a', if_neg hq_ne_a'] at hadj
        exact hadj
      -- Helper: if `Jstar.degree u = 2` and `u.1 = z`, then any non-`a'` `J`-neighbor of `z` is `c_mateK`.
      have hz_nbr_of_deg2 : ∀ u : {x : ctx.KVert // x ≠ b'}, u.1 = z → Jstar.degree u = 2 →
          ∀ r : {x : ctx.KVert // x ≠ b'}, r.1 ≠ a' → ctx.J.Adj z r.1 → r.1 = ctx.c_mateK := by
        intro u huz hdu2 r hra hzr
        have hzb' : ctx.J.Adj z b' := by
          rw [identGraph_degree_other ctx.J ha'_ne_b' u (huz ▸ (ctx.J.ne_of_adj ha'z).symm),
            huz, hdz3] at hdu2
          by_contra hnb
          have hnot : ¬ (ctx.J.Adj z a' ∧ ctx.J.Adj z b') := fun h => hnb h.2
          rw [if_neg hnot] at hdu2; omega
        have hNz : ctx.J.neighborFinset z = {a', b', ctx.c_mateK} := by
          symm
          apply Finset.eq_of_subset_of_card_le
          · intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rw [SimpleGraph.mem_neighborFinset]
            rcases hx with rfl | rfl | rfl
            · exact ctx.J.symm.symm _ _ ha'z
            · exact hzb'
            · exact hzc
          · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton,
              SimpleGraph.card_neighborFinset_eq_degree, hdz3]
            · simp [hb'_ne_c]
            · simp [ha'_ne_b', ha'_ne_c]
        have hr_in : r.1 ∈ ctx.J.neighborFinset z := (SimpleGraph.mem_neighborFinset _ _ _).mpr hzr
        rw [hNz, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hr_in
        rcases hr_in with h1 | h2 | h3
        · exact (hra h1).elim
        · exact (r.2 h2).elim
        · exact h3
      by_contra hpq_ne
      by_cases hyz : y.1 = z
      · have hp_c := hz_nbr_of_deg2 y hyz hdy p hp_ne_a' (hyz ▸ ctx.J.symm.symm _ _ hpyJ)
        have hq_c := hz_nbr_of_deg2 y hyz hdy q hq_ne_a' (hyz ▸ hyqJ)
        exact hpq_ne (Subtype.ext (hp_c.trans hq_c.symm))
      · by_cases hpz : p.1 = z
        · have hy_c := hz_nbr_of_deg2 p hpz hdp y hy_ne_a' (hpz ▸ hpyJ)
          have hqz : q.1 ≠ z := fun h => hpq_ne (Subtype.ext (hpz.trans h.symm))
          have hdq3 : ctx.J.degree q.1 = 3 := hc_nbr_high q.1 (hy_c ▸ hyqJ)
          rw [hdeg_other_eq q hq_ne_a' hqz] at hdq
          omega
        · by_cases hqz : q.1 = z
          · have hy_c := hz_nbr_of_deg2 q hqz hdq y hy_ne_a' (hqz ▸ ctx.J.symm.symm _ _ hyqJ)
            have hdp3 : ctx.J.degree p.1 = 3 := hc_nbr_high p.1 (hy_c ▸ ctx.J.symm.symm _ _ hpyJ)
            rw [hdeg_other_eq p hp_ne_a' hpz] at hdp
            omega
          · rw [hdeg_other_eq p hp_ne_a' hpz] at hdp
            rw [hdeg_other_eq y hy_ne_a' hyz] at hdy
            rw [hdeg_other_eq q hq_ne_a' hqz] at hdq
            rcases hall_use_a' p.1 y.1 q.1 (fun h => hpq_ne (Subtype.ext h))
              hpyJ hyqJ hdp hdy hdq with h1 | h2
            · exact hp_ne_a' h1
            · exact hq_ne_a' h2
    · -- Subcase 1a: `¬ J.Adj z c_mateK`, identify `(a', c_mateK)`.
      have hnot_ac_adj : ¬ ctx.J.Adj a' ctx.c_mateK :=
        fun h => h.2 (hca'.trans hcol.2.2.1.symm)
      have hdisj_ac : Disjoint (ctx.J.neighborFinset a') (ctx.J.neighborFinset ctx.c_mateK) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [hNa', Finset.mem_insert, Finset.mem_singleton] at hx1
        rw [SimpleGraph.mem_neighborFinset] at hx2
        rcases hx1 with rfl | rfl
        · exact hcw_not_c (ctx.J.symm.symm _ _ hx2)
        · exact hzc (ctx.J.symm.symm _ _ hx2)
      let Jstar := identGraph ctx.J a' ctx.c_mateK
      let qstar : {x : ctx.KVert // x ≠ ctx.c_mateK} := ⟨a', ha'_ne_c⟩
      have hdeg_q : Jstar.degree qstar = 4 := by
        rw [identGraph_degree_merged ctx.J ha'_ne_c hnot_ac_adj,
          Finset.card_union_of_disjoint hdisj_ac,
          SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree,
          hda', ctx.hJ_deg_ports.2.2.2.2.2.1]
      have hdeg_other_eq : ∀ u : {x : ctx.KVert // x ≠ ctx.c_mateK}, u.1 ≠ a' →
          Jstar.degree u = ctx.J.degree u.1 := by
        intro u hua
        rw [identGraph_degree_other ctx.J ha'_ne_c u hua]
        have hnot_both : ¬ (ctx.J.Adj u.1 a' ∧ ctx.J.Adj u.1 ctx.c_mateK) := by
          rintro ⟨h1, h2⟩
          exact Finset.disjoint_left.mp hdisj_ac
            ((SimpleGraph.mem_neighborFinset _ _ _).mpr (ctx.J.symm.symm _ _ h1))
            ((SimpleGraph.mem_neighborFinset _ _ _).mpr (ctx.J.symm.symm _ _ h2))
        rw [if_neg hnot_both, Nat.sub_zero]
      have hmin_star : ∀ u : {x : ctx.KVert // x ≠ ctx.c_mateK}, 2 ≤ Jstar.degree u := by
        intro u
        by_cases hua : u.1 = a'
        · have : u = qstar := Subtype.ext hua; rw [this, hdeg_q]; omega
        · rw [hdeg_other_eq u hua]; exact hminJ u.1
      apply endportDistinct_ident_lift ctx hHY ha'_mem (Or.inr (Or.inr rfl)) ha'_ne_c hmin_star
      intro y hdy p q hyp hyq hdp hdq
      have hy_ne_a' : y.1 ≠ a' := fun h => by
        have : y = qstar := Subtype.ext h; rw [this, hdeg_q] at hdy; omega
      have hp_ne_a' : p.1 ≠ a' := fun h => by
        have : p = qstar := Subtype.ext h; rw [this, hdeg_q] at hdp; omega
      have hq_ne_a' : q.1 ≠ a' := fun h => by
        have : q = qstar := Subtype.ext h; rw [this, hdeg_q] at hdq; omega
      have hpyJ : ctx.J.Adj p.1 y.1 := by
        obtain ⟨_, hadj⟩ := hyp
        rw [if_neg hy_ne_a', if_neg hp_ne_a'] at hadj
        exact ctx.J.symm.symm _ _ hadj
      have hyqJ : ctx.J.Adj y.1 q.1 := by
        obtain ⟨_, hadj⟩ := hyq
        rw [if_neg hy_ne_a', if_neg hq_ne_a'] at hadj
        exact hadj
      rw [hdeg_other_eq p hp_ne_a'] at hdp
      rw [hdeg_other_eq y hy_ne_a'] at hdy
      rw [hdeg_other_eq q hq_ne_a'] at hdq
      by_contra hpq_ne
      rcases hall_use_a' p.1 y.1 q.1 (fun h => hpq_ne (Subtype.ext h))
        hpyJ hyqJ hdp hdy hdq with h1 | h2
      · exact hp_ne_a' h1
      · exact hq_ne_a' h2
  -- Step 4: Either some low triple `aK/bK - w - tK` exists, or no low triple exists in `J`.
  by_cases hex : ∃ w : ctx.KVert,
      (ctx.J.Adj ctx.aK w ∨ ctx.J.Adj ctx.bK w) ∧ ctx.J.Adj w ctx.tK ∧ ctx.J.degree w = 2
  · obtain ⟨w, habw, hwt, hdw⟩ := hex
    rcases habw with haw | hbw
    · exact hhandle_triple ctx.aK ctx.bK w (Or.inl ⟨rfl, rfl⟩) haw hwt hdw
    · exact hhandle_triple ctx.bK ctx.aK w (Or.inr ⟨rfl, rfl⟩) hbw hwt hdw
  · push Not at hex
    apply endportDistinct_contra_of_all_triples_use_c_mate ctx hHY
    intro x y z hxz hxy hyz hdx hdy hdz
    exfalso
    rcases htriple_form x y z hxz hxy hyz hdx hdy hdz with ⟨hxab, rfl⟩ | ⟨hzab, rfl⟩
    · rcases hxab with rfl | rfl
      · exact hex y (Or.inl hxy) hyz hdy
      · exact hex y (Or.inr hxy) hyz hdy
    · rcases hzab with rfl | rfl
      · exact hex y (Or.inl (ctx.J.symm.symm _ _ hyz)) (ctx.J.symm.symm _ _ hxy) hdy
      · exact hex y (Or.inr (ctx.J.symm.symm _ _ hyz)) (ctx.J.symm.symm _ _ hxy) hdy

/-! ## 8. Subcase 2.0 (`endportDistinct_case2_0`) -/

/-- **Item 6: Subcase 2.0** (`endportDistinct_case2_0`):
If `t` is white (`c t ≠ c u`) and `tK` lies in no low triple of `J`, derive `False`. -/
theorem endportDistinct_case2_0 (ctx : EndportDistinctCtx G v) (hHY : HYHypothesis)
    (ht_white : ctx.c ctx.t ≠ ctx.c ctx.u)
    (ht_no_triple : ∀ x y z : ctx.KVert, x ≠ z →
      ctx.J.Adj x y → ctx.J.Adj y z →
      ctx.J.degree x = 2 → ctx.J.degree y = 2 → ctx.J.degree z = 2 →
      x ≠ ctx.tK ∧ y ≠ ctx.tK ∧ z ≠ ctx.tK) :
    False := by
  have _ := ht_white
  apply endportDistinct_contra_of_all_triples_use_c_mate ctx hHY
  intro x y z hxz hxy hyz hdx hdy hdz
  have hnt := ht_no_triple x y z hxz hxy hyz hdx hdy hdz
  rcases endportDistinct_small_triple ctx hxz hxy hyz hdx hdy hdz with hc | ht
  · exact hc
  · rcases ht with h | h | h
    · exact (hnt.1 h).elim
    · exact (hnt.2.1 h).elim
    · exact (hnt.2.2 h).elim

/-! ## 9. Subcase 2.1 (`endportDistinct_case2_1`) -/

private lemma card_inter_ge_one {W : Type*} [Fintype W] [DecidableEq W]
    {M : SimpleGraph W} [DecidableRel M.Adj] {U : Finset W} {w r₁ : W}
    (h1 : M.Adj w r₁) (hr1 : r₁ ∈ U) :
    1 ≤ (M.neighborFinset w ∩ U).card :=
  Finset.card_pos.mpr ⟨r₁, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h1, hr1⟩⟩

private lemma card_inter_ge_two {W : Type*} [Fintype W] [DecidableEq W]
    {M : SimpleGraph W} [DecidableRel M.Adj] {U : Finset W} {w r₁ r₂ : W}
    (hne : r₁ ≠ r₂) (h1 : M.Adj w r₁) (h2 : M.Adj w r₂) (hr1 : r₁ ∈ U) (hr2 : r₂ ∈ U) :
    2 ≤ (M.neighborFinset w ∩ U).card := by
  have hsub : ({r₁, r₂} : Finset W) ⊆ M.neighborFinset w ∩ U := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
    rcases hs with rfl | rfl
    · exact ⟨h1, hr1⟩
    · exact ⟨h2, hr2⟩
  calc 2 = ({r₁, r₂} : Finset W).card := (Finset.card_pair hne).symm
    _ ≤ _ := Finset.card_le_card hsub

private lemma card_inter_ge_three {W : Type*} [Fintype W] [DecidableEq W]
    {M : SimpleGraph W} [DecidableRel M.Adj] {U : Finset W} {w r₁ r₂ r₃ : W}
    (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃) (h23 : r₂ ≠ r₃)
    (h1 : M.Adj w r₁) (h2 : M.Adj w r₂) (h3 : M.Adj w r₃)
    (hr1 : r₁ ∈ U) (hr2 : r₂ ∈ U) (hr3 : r₃ ∈ U) :
    3 ≤ (M.neighborFinset w ∩ U).card := by
  have hsub : ({r₁, r₂, r₃} : Finset W) ⊆ M.neighborFinset w ∩ U := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
    rcases hs with rfl | rfl | rfl
    · exact ⟨h1, hr1⟩
    · exact ⟨h2, hr2⟩
    · exact ⟨h3, hr3⟩
  have h3c : ({r₁, r₂, r₃} : Finset W).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h23]
    · simp [h12, h13]
  calc 3 = ({r₁, r₂, r₃} : Finset W).card := h3c.symm
    _ ≤ _ := Finset.card_le_card hsub

/-- Degree of the merged vertex `⟨a, _⟩` in `tripleQuotientGraph F x r y a b`. -/
private lemma tripleQuotientGraph_degree_merged {W : Type*} [Fintype W] [DecidableEq W]
    {F : SimpleGraph W} [DecidableRel F.Adj] {col : W → Bool}
    (hbip : ∀ u v, F.Adj u v → col u ≠ col v)
    {x r y a b : W}
    (hxr : F.Adj x r) (hry : F.Adj r y)
    (hxa : F.Adj x a) (hyb : F.Adj y b)
    (hxb_not : ¬ F.Adj x b) (hya_not : ¬ F.Adj y a)
    (haMem : a ∉ ({x, r, y, b} : Finset W)) :
    (tripleQuotientGraph F x r y a b).degree ⟨a, haMem⟩ =
      ((F.neighborFinset a \ {x}) ∪ (F.neighborFinset b \ {y})).card := by
  have hcol_ar : col a = col r := bool_eq_of_ne_ne (hbip a x (F.symm.symm _ _ hxa))
    (hbip r x (F.symm.symm _ _ hxr))
  have hcol_br : col b = col r := bool_eq_of_ne_ne (hbip b y (F.symm.symm _ _ hyb)) (hbip r y hry)
  have hcol_ab : col a = col b := hcol_ar.trans hcol_br.symm
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
  · intro u hu
    rw [SimpleGraph.mem_neighborFinset] at hu
    obtain ⟨_, hadj⟩ := hu
    rw [if_pos rfl] at hadj
    rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff,
      SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset,
      Finset.mem_singleton, Finset.mem_singleton]
    have hux : u.1 ≠ x := fun h => u.2 (by simp [h])
    have huy : u.1 ≠ y := fun h => u.2 (by simp [h])
    rcases hadj with h1 | h2
    · exact Or.inl ⟨h1, hux⟩
    · exact Or.inr ⟨h2, huy⟩
  · intro u₁ _ u₂ _ heq; exact Subtype.ext heq
  · intro w hw
    rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff,
      SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset,
      Finset.mem_singleton, Finset.mem_singleton] at hw
    have hcw : col w ≠ col a := by
      rcases hw with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact (hbip a w h1).symm
      · rw [hcol_ab]; exact (hbip b w h2).symm
    have hwx : w ≠ x := by
      rcases hw with ⟨_, hx⟩ | ⟨h2, _⟩
      · exact hx
      · rintro rfl; exact hxb_not (F.symm.symm _ _ h2)
    have hwy : w ≠ y := by
      rcases hw with ⟨h1, _⟩ | ⟨_, hy⟩
      · rintro rfl; exact hya_not (F.symm.symm _ _ h1)
      · exact hy
    have hwr : w ≠ r := fun h => hcw (h ▸ hcol_ar.symm)
    have hwb : w ≠ b := fun h => hcw (h ▸ hcol_ab.symm)
    have hwa : w ≠ a := fun h => hcw (h ▸ rfl)
    have hwMem : w ∉ ({x, r, y, b} : Finset W) := by simp [hwx, hwr, hwy, hwb]
    refine ⟨⟨w, hwMem⟩, ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset]
    refine ⟨fun heq => hwa (congrArg Subtype.val heq).symm, ?_⟩
    rw [if_pos rfl]
    exact hw.imp And.left And.left

/-- Degree of any non-merged vertex `u` (`u.1 ≠ a`) in `tripleQuotientGraph F x r y a b`. -/
private lemma tripleQuotientGraph_degree_other {W : Type*} [Fintype W] [DecidableEq W]
    {F : SimpleGraph W} [DecidableRel F.Adj]
    {x r y a b : W}
    (hNx : F.neighborFinset x = {r, a})
    (hNr : F.neighborFinset r = {x, y})
    (hNy : F.neighborFinset y = {r, b})
    (haMem : a ∉ ({x, r, y, b} : Finset W))
    (u : {v : W // v ∉ ({x, r, y, b} : Finset W)}) (hua : u.1 ≠ a) :
    (tripleQuotientGraph F x r y a b).degree u =
      F.degree u.1 - if F.Adj u.1 a ∧ F.Adj u.1 b then 1 else 0 := by
  have hux : u.1 ≠ x := fun h => u.2 (by simp [h])
  have hur : u.1 ≠ r := fun h => u.2 (by simp [h])
  have huy : u.1 ≠ y := fun h => u.2 (by simp [h])
  have hub : u.1 ≠ b := fun h => u.2 (by simp [h])
  have hno_xry : ∀ w : W, F.Adj u.1 w → w ∉ ({x, r, y} : Finset W) := by
    intro w huw hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with hwx | hwr | hwy
    · rw [hwx] at huw
      have hm : u.1 ∈ F.neighborFinset x :=
        (SimpleGraph.mem_neighborFinset _ _ _).mpr (F.symm.symm _ _ huw)
      rw [hNx, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h
      · exact hur h
      · exact hua h
    · rw [hwr] at huw
      have hm : u.1 ∈ F.neighborFinset r :=
        (SimpleGraph.mem_neighborFinset _ _ _).mpr (F.symm.symm _ _ huw)
      rw [hNr, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h
      · exact hux h
      · exact huy h
    · rw [hwy] at huw
      have hm : u.1 ∈ F.neighborFinset y :=
        (SimpleGraph.mem_neighborFinset _ _ _).mpr (F.symm.symm _ _ huw)
      rw [hNy, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h
      · exact hur h
      · exact hub h
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases hboth : F.Adj u.1 a ∧ F.Adj u.1 b
  · rw [if_pos hboth]
    have hcard : ((tripleQuotientGraph F x r y a b).neighborFinset u).card =
        ((F.neighborFinset u.1).erase b).card := by
      refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
      · intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        obtain ⟨_, hadj⟩ := hw
        rw [if_neg hua] at hadj
        rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset]
        refine ⟨fun h => w.2 (by simp [h]), ?_⟩
        by_cases hwa : w.1 = a
        · rw [hwa]; exact hboth.1
        · rw [if_neg hwa] at hadj; exact hadj
      · intro w₁ _ w₂ _ heq; exact Subtype.ext heq
      · intro w hw
        rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw
        have hno := hno_xry w hw.2
        have hwMem : w ∉ ({x, r, y, b} : Finset W) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hno ⊢
          exact ⟨hno.1, hno.2.1, hno.2.2, hw.1⟩
        refine ⟨⟨w, hwMem⟩, ?_, rfl⟩
        rw [SimpleGraph.mem_neighborFinset]
        refine ⟨fun heq => F.ne_of_adj hw.2 (congrArg Subtype.val heq), ?_⟩
        rw [if_neg hua]
        by_cases hwa : w = a
        · rw [if_pos hwa]; exact Or.inl (hwa ▸ hw.2)
        · rw [if_neg hwa]; exact hw.2
    rw [hcard, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr hboth.2)]
  · rw [if_neg hboth, Nat.sub_zero]
    by_cases h2 : F.Adj u.1 b
    · have h1 : ¬ F.Adj u.1 a := fun h1 => hboth ⟨h1, h2⟩
      refine Finset.card_bij (fun w _ => if w.1 = a then b else w.1) ?_ ?_ ?_
      · intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw ⊢
        obtain ⟨_, hadj⟩ := hw
        rw [if_neg hua] at hadj
        by_cases hwa : w.1 = a
        · rw [if_pos hwa]; exact h2
        · rw [if_neg hwa] at hadj ⊢; exact hadj
      · intro w₁ _ w₂ _ heq
        by_cases h11 : w₁.1 = a <;> by_cases h22 : w₂.1 = a
        · exact Subtype.ext (h11.trans h22.symm)
        · rw [if_pos h11, if_neg h22] at heq; exact (w₂.2 (by simp [heq.symm])).elim
        · rw [if_neg h11, if_pos h22] at heq; exact (w₁.2 (by simp [heq])).elim
        · rw [if_neg h11, if_neg h22] at heq; exact Subtype.ext heq
      · intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        by_cases hwb : w = b
        · refine ⟨⟨a, haMem⟩, ?_, by simp [hwb]⟩
          rw [SimpleGraph.mem_neighborFinset]
          refine ⟨fun heq => hua (congrArg Subtype.val heq), ?_⟩
          rw [if_neg hua, if_pos rfl]
          exact Or.inr h2
        · have hwa : w ≠ a := fun h => h1 (h ▸ hw)
          have hno := hno_xry w hw
          have hwMem : w ∉ ({x, r, y, b} : Finset W) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hno ⊢
            exact ⟨hno.1, hno.2.1, hno.2.2, hwb⟩
          refine ⟨⟨w, hwMem⟩, ?_, by simp [hwa]⟩
          rw [SimpleGraph.mem_neighborFinset]
          refine ⟨fun heq => F.ne_of_adj hw (congrArg Subtype.val heq), ?_⟩
          rw [if_neg hua, if_neg hwa]
          exact hw
    · refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
      · intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw ⊢
        obtain ⟨_, hadj⟩ := hw
        rw [if_neg hua] at hadj
        by_cases hwa : w.1 = a
        · rw [if_pos hwa] at hadj
          rcases hadj with ha | hb
          · exact hwa ▸ ha
          · exact (h2 hb).elim
        · rw [if_neg hwa] at hadj; exact hadj
      · intro w₁ _ w₂ _ heq; exact Subtype.ext heq
      · intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        have hwb : w ≠ b := fun h => h2 (h ▸ hw)
        have hno := hno_xry w hw
        have hwMem : w ∉ ({x, r, y, b} : Finset W) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hno ⊢
          exact ⟨hno.1, hno.2.1, hno.2.2, hwb⟩
        refine ⟨⟨w, hwMem⟩, ?_, rfl⟩
        rw [SimpleGraph.mem_neighborFinset]
        refine ⟨fun heq => F.ne_of_adj hw (congrArg Subtype.val heq), ?_⟩
        rw [if_neg hua]
        by_cases hwa : w = a
        · rw [if_pos hwa]; exact Or.inl (hwa ▸ hw)
        · rw [if_neg hwa]; exact hw

/-- Quotient + `attachX` branch of Subcase 2.1 (when `|C_xy| = 0`, or `|C_xy| = 1` with `w_r` high). -/
private lemma endportDistinct_case2_1_quotient (ctx : EndportDistinctCtx G v) (hHY : HYHypothesis)
    (ht_white : ctx.c ctx.t ≠ ctx.c ctx.u)
    {x y w_x w_y : ctx.KVert}
    (hxy : x ≠ y)
    (hxt : ctx.J.Adj x ctx.tK) (hty : ctx.J.Adj ctx.tK y)
    (hdx : ctx.J.degree x = 2) (hdy : ctx.J.degree y = 2)
    (hx_ne_c : x ≠ ctx.c_mateK) (hy_ne_c : y ≠ ctx.c_mateK)
    (hxw : ctx.J.Adj x w_x) (hyw : ctx.J.Adj y w_y)
    (hwx_ne_t : w_x ≠ ctx.tK) (hwy_ne_t : w_y ≠ ctx.tK) (hwxy : w_x ≠ w_y)
    (hdwx : ctx.J.degree w_x = 3) (hdwy : ctx.J.degree w_y = 3)
    (hNx : ctx.J.neighborFinset x = {ctx.tK, w_x})
    (hNt : ctx.J.neighborFinset ctx.tK = {x, y})
    (hNy : ctx.J.neighborFinset y = {ctx.tK, w_y})
    (hC_high : ∀ r : ctx.KVert, ctx.J.Adj w_x r → ctx.J.Adj w_y r →
      ctx.J.degree r = 3 ∧ r ≠ ctx.c_mateK)
    (hC_branch : (ctx.J.neighborFinset w_x ∩ ctx.J.neighborFinset w_y).card ≤ 1 ∧
      ∀ r : ctx.KVert, ctx.J.Adj w_x r → ctx.J.Adj w_y r →
        ∀ w : ctx.KVert, ctx.J.Adj r w → w ≠ w_x → w ≠ w_y → ctx.J.degree w = 3) :
    False := by
  obtain ⟨hcardK, hm_ge2, _, hcol, _, _, _, hconnJ, hminJ⟩ := endportDistinct_frozen_core ctx
  let QVert := {w : ctx.KVert // w ∉ ({x, ctx.tK, y, w_y} : Finset ctx.KVert)}
  let J' : SimpleGraph QVert := tripleQuotientGraph ctx.J x ctx.tK y w_x w_y
  let _ : DecidableRel J'.Adj := instDecidableRelTripleQuotientGraph ctx.J x ctx.tK y w_x w_y
  have hcx : ctx.cK x = ctx.c ctx.u := bool_eq_of_ne_right hxt.2 ht_white
  have hcy : ctx.cK y = ctx.c ctx.u := bool_eq_of_ne_right (ctx.J.symm.symm _ _ hty).2 ht_white
  have hcwx : ctx.cK w_x ≠ ctx.c ctx.u := fun h => hxw.2 (hcx.trans h.symm)
  have hcwy : ctx.cK w_y ≠ ctx.c ctx.u := fun h => hyw.2 (hcy.trans h.symm)
  have hcw_eq : ctx.cK w_x = ctx.cK w_y := bool_eq_of_ne_ne hcwx hcwy
  have hwx_mem : w_x ∉ ({x, ctx.tK, y, w_y} : Finset ctx.KVert) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨(ctx.J.ne_of_adj hxw).symm, hwx_ne_t, fun h => hcwx (h ▸ hcy), hwxy⟩
  have hc_mem : ctx.c_mateK ∉ ({x, ctx.tK, y, w_y} : Finset ctx.KVert) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hx_ne_c.symm, fun h => ht_white ((congrArg ctx.cK h).symm.trans hcol.2.2.1),
      hy_ne_c.symm, fun h => hcwy ((congrArg ctx.cK h).symm.trans hcol.2.2.1)⟩
  let q : QVert := ⟨w_x, hwx_mem⟩
  let cQ : QVert := ⟨ctx.c_mateK, hc_mem⟩
  have hcq_ne : cQ ≠ q := fun h => hcwx ((congrArg (fun u => ctx.cK u.1) h).symm.trans hcol.2.2.1)
  have hbipJ : ∀ u w : ctx.KVert, ctx.J.Adj u w → ctx.cK u ≠ ctx.cK w := fun _ _ h => h.2
  have hxb_not : ¬ ctx.J.Adj x w_y := by
    intro h
    have hm : w_y ∈ ctx.J.neighborFinset x := (SimpleGraph.mem_neighborFinset _ _ _).mpr h
    rw [hNx, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h1 | h2
    · exact hwy_ne_t h1
    · exact hwxy h2.symm
  have hya_not : ¬ ctx.J.Adj y w_x := by
    intro h
    have hm : w_x ∈ ctx.J.neighborFinset y := (SimpleGraph.mem_neighborFinset _ _ _).mpr h
    rw [hNy, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h1 | h2
    · exact hwx_ne_t h1
    · exact hwxy h2
  have hcardQ : Fintype.card QVert = 4 * ctx.m - 4 := by
    have h := tripleQuotientGraph_card hbipJ hxt hty hxy hxw hyw hwx_ne_t hwy_ne_t hwxy
    change Fintype.card QVert + 4 = Fintype.card ctx.KVert at h
    omega
  have hconnQ : J'.Connected :=
    tripleQuotientGraph_connected hbipJ hconnJ hxt hty hxy hdx ctx.hJ_deg_ports.2.2.2.2.2.2.2 hdy
      hxw hyw hwx_ne_t hwy_ne_t hwxy
  have hbipQ : ∀ u w : QVert, J'.Adj u w → ctx.cK u.1 ≠ ctx.cK w.1 :=
    fun _ _ h => tripleQuotientGraph_bipartite hbipJ hcw_eq h
  -- Degrees in `J'`:
  have hdeg_q : 3 ≤ J'.degree q := by
    have h := tripleQuotientGraph_degree_merged hbipJ hxt hty hxw hyw hxb_not hya_not hwx_mem
    change J'.degree q = ((ctx.J.neighborFinset w_x \ {x}) ∪
      (ctx.J.neighborFinset w_y \ {y})).card at h
    rw [h]
    have hc1 : (ctx.J.neighborFinset w_x \ {x}).card = 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr
        ((SimpleGraph.mem_neighborFinset _ _ _).mpr (ctx.J.symm.symm _ _ hxw))),
        SimpleGraph.card_neighborFinset_eq_degree, hdwx, Finset.card_singleton]
    have hc2 : (ctx.J.neighborFinset w_y \ {y}).card = 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr
        ((SimpleGraph.mem_neighborFinset _ _ _).mpr (ctx.J.symm.symm _ _ hyw))),
        SimpleGraph.card_neighborFinset_eq_degree, hdwy, Finset.card_singleton]
    have hinter_le : ((ctx.J.neighborFinset w_x \ {x}) ∩
        (ctx.J.neighborFinset w_y \ {y})).card ≤
        (ctx.J.neighborFinset w_x ∩ ctx.J.neighborFinset w_y).card := by
      apply Finset.card_le_card
      intro s hs
      simp only [Finset.mem_inter, Finset.mem_sdiff] at hs ⊢
      exact ⟨hs.1.1, hs.2.1⟩
    have hunion := Finset.card_union_add_card_inter
      (ctx.J.neighborFinset w_x \ {x}) (ctx.J.neighborFinset w_y \ {y})
    have hc_le1 := hC_branch.1
    omega
  have hdeg_other : ∀ u : QVert, u.1 ≠ w_x →
      J'.degree u = ctx.J.degree u.1 - if ctx.J.Adj u.1 w_x ∧ ctx.J.Adj u.1 w_y then 1 else 0 :=
    fun u hua => tripleQuotientGraph_degree_other hNx hNt hNy hwx_mem u hua
  have hminQ : ∀ u : QVert, 2 ≤ J'.degree u := by
    intro u
    by_cases huq : u.1 = w_x
    · have : u = q := Subtype.ext huq; rw [this]; omega
    · rw [hdeg_other u huq]
      by_cases hb : ctx.J.Adj u.1 w_x ∧ ctx.J.Adj u.1 w_y
      · rw [if_pos hb]
        have h3 := (hC_high u.1 (ctx.J.symm.symm _ _ hb.1) (ctx.J.symm.symm _ _ hb.2)).1
        omega
      · rw [if_neg hb, Nat.sub_zero]; exact hminJ u.1
  -- Every low triple of `J'` uses `cQ`!
  have hno_tripleQ : ∀ p s o : QVert, p ≠ o → J'.Adj p s → J'.Adj s o →
      J'.degree p = 2 → J'.degree s = 2 → J'.degree o = 2 →
      p = cQ ∨ s = cQ ∨ o = cQ := by
    intro p s o hpo hps hso hdp hds hdo
    have hpq : p.1 ≠ w_x := fun h => by
      have : p = q := Subtype.ext h; rw [this] at hdp; omega
    have hsq : s.1 ≠ w_x := fun h => by
      have : s = q := Subtype.ext h; rw [this] at hds; omega
    have hoq : o.1 ≠ w_x := fun h => by
      have : o = q := Subtype.ext h; rw [this] at hdo; omega
    have hpsJ : ctx.J.Adj p.1 s.1 := by
      obtain ⟨_, hadj⟩ := hps; rw [if_neg hpq, if_neg hsq] at hadj; exact hadj
    have hsoJ : ctx.J.Adj s.1 o.1 := by
      obtain ⟨_, hadj⟩ := hso; rw [if_neg hsq, if_neg hoq] at hadj; exact hadj
    have hnot_C : ∀ u w : QVert, u.1 ≠ w_x → w.1 ≠ w_x → ctx.J.Adj u.1 w.1 → J'.degree w = 2 →
        ¬ (ctx.J.Adj u.1 w_x ∧ ctx.J.Adj u.1 w_y) := by
      intro u w _ hwq huw hdw ⟨h1, h2⟩
      have hwwy : w.1 ≠ w_y := fun h => w.2 (by simp [h])
      have hdw3 : ctx.J.degree w.1 = 3 :=
        hC_branch.2 u.1 (ctx.J.symm.symm _ _ h1) (ctx.J.symm.symm _ _ h2) w.1 huw hwq hwwy
      have hcw_white : ctx.cK w.1 ≠ ctx.c ctx.u := by
        have hcu : ctx.cK u.1 = ctx.c ctx.u := bool_eq_of_ne_right h1.2 hcwx
        exact fun h => huw.2 (hcu.trans h.symm)
      have hnot_both_w : ¬ (ctx.J.Adj w.1 w_x ∧ ctx.J.Adj w.1 w_y) :=
        fun ⟨hw1, _⟩ => hw1.2 (bool_eq_of_ne_ne hcw_white hcwx)
      rw [hdeg_other w hwq, if_neg hnot_both_w, Nat.sub_zero] at hdw
      omega
    have hp_notC := hnot_C p s hpq hsq hpsJ hds
    have hs_notC := hnot_C s o hsq hoq hsoJ hdo
    have ho_notC := hnot_C o s hoq hsq (ctx.J.symm.symm _ _ hsoJ) hds
    rw [hdeg_other p hpq, if_neg hp_notC, Nat.sub_zero] at hdp
    rw [hdeg_other s hsq, if_neg hs_notC, Nat.sub_zero] at hds
    rw [hdeg_other o hoq, if_neg ho_notC, Nat.sub_zero] at hdo
    rcases endportDistinct_small_triple ctx (fun h => hpo (Subtype.ext h)) hpsJ hsoJ hdp hds hdo
      with hc | ht
    · rcases hc with h | h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Or.inl (Subtype.ext h))
      · exact Or.inr (Or.inr (Subtype.ext h))
    · rcases ht with h | h | h
      · exact (p.2 (by simp [h])).elim
      · exact (s.2 (by simp [h])).elim
      · exact (o.2 (by simp [h])).elim
  -- Attach triangle `X` to `cQ` in `J'`:
  let J'plus := attachX J' {cQ}
  let _ : DecidableRel J'plus.Adj := instDecidableRelAttachX J' {cQ}
  have hcard_plus : Fintype.card (QVert ⊕ Fin 3) = 4 * ctx.m - 1 := by
    rw [Fintype.card_sum, hcardQ, Fintype.card_fin]; omega
  have hconn_plus : J'plus.Connected :=
    attachX_connected hconnQ (Finset.singleton_nonempty cQ)
  have hmin_plus : ∀ w : QVert ⊕ Fin 3, 2 ≤ J'plus.degree w := by
    intro w
    cases w with
    | inl u =>
      change 2 ≤ (attachX J' {cQ}).degree (Sum.inl u)
      rw [attachX_degree_inl]; have := hminQ u; omega
    | inr i =>
      fin_cases i
      · change 2 ≤ (attachX J' {cQ}).degree (Sum.inr 0)
        rw [attachX_degree_inr_zero]; simp
      · change 2 ≤ (attachX J' {cQ}).degree (Sum.inr 1)
        rw [attachX_degree_inr_one]
      · change 2 ≤ (attachX J' {cQ}).degree (Sum.inr 2)
        rw [attachX_degree_inr_two]
  have hhigh_plus : ∃ w : QVert ⊕ Fin 3, 3 ≤ J'plus.degree w := by
    refine ⟨Sum.inr 0, ?_⟩
    change 3 ≤ (attachX J' {cQ}).degree (Sum.inr 0)
    rw [attachX_degree_inr_zero]; simp
  have hno_plus := attachX_singleton_no_low_triple J' cQ (hminQ cQ) hno_tripleQ
  have hch0 : hyChargedCount J'plus = 0 := hyChargedCount_eq_zero_of_no_low_triple hno_plus
  have hbound := hy_bound J'plus hHY hconn_plus hmin_plus hhigh_plus
    (atMostOne_ge4_of_no_low_triple hno_plus)
  rw [hcard_plus, hch0, add_zero] at hbound
  have hgt_le : totalDominationNumber J'plus ≤ 2 * ctx.m - 1 := by omega
  obtain ⟨D, hDcard, hDtds, hDright, hc_in_D⟩ :=
    attachX_singleton_exists_min_tds cQ (hasNoIsolated_of_two_le_degree hmin_plus)
  change D.card = totalDominationNumber J'plus at hDcard
  let D'_B : Finset QVert :=
    Finset.univ.filter (fun w => Sum.inl w ∈ D ∧ ctx.cK w.1 = ctx.c ctx.u)
  let D'_W : Finset QVert :=
    Finset.univ.filter (fun w => Sum.inl w ∈ D ∧ ctx.cK w.1 ≠ ctx.c ctx.u)
  have hdisj : Disjoint D'_B D'_W := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
  have hD_card_eq : D'_B.card + D'_W.card + 1 = D.card := by
    let D_L : Finset (QVert ⊕ Fin 3) := (D'_B ∪ D'_W).map ⟨Sum.inl, Sum.inl_injective⟩
    have hD_eq : D = insert (Sum.inr 0) D_L := by
      ext z
      cases z with
      | inl w =>
        simp only [D_L, D'_B, D'_W, Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_map,
          Function.Embedding.coeFn_mk, Sum.inl.injEq, exists_eq_right, Finset.mem_union,
          Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases h : ctx.cK w.1 = ctx.c ctx.u <;> simp [h]
      | inr i =>
        simp only [D_L, Finset.mem_insert, Sum.inr.injEq, Finset.mem_map,
          Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false, or_false]
        exact hDright i
    have hnot : Sum.inr (0 : Fin 3) ∉ D_L := by simp [D_L]
    rw [hD_eq, Finset.card_insert_of_notMem hnot, Finset.card_map,
      Finset.card_union_of_disjoint hdisj]
  -- Lift `D'_B` to `D_B` covering all of `W(J)` with `c_mateK ∈ D_B` ⇒ `ctx.m ≤ D'_B.card`.
  have hDB_ge : ctx.m ≤ D'_B.card := by
    obtain ⟨d₀, hd₀D, hd₀q⟩ := hDtds (Sum.inl q)
    have hcov_q : ∃ d ∈ D'_B, ctx.J.Adj d.1 w_x ∨ ctx.J.Adj d.1 w_y := by
      cases d₀ with
      | inr i =>
        rcases hd₀q with ⟨hmem, _⟩
        exact (hcq_ne (Finset.mem_singleton.mp hmem).symm).elim
      | inl d =>
        have hdq : J'.Adj d q := hd₀q
        have hcd : ctx.cK d.1 = ctx.c ctx.u := bool_eq_of_ne_right (hbipQ d q hdq) hcwx
        have hdB : d ∈ D'_B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd₀D, hcd⟩
        have hdw_ne : d.1 ≠ w_x := fun h => hcwx (h ▸ hcd)
        obtain ⟨_, hadj⟩ := hdq
        rw [if_neg hdw_ne, if_pos rfl] at hadj
        exact ⟨d, hdB, hadj⟩
    obtain ⟨d₀, hd₀B, hd₀_adj⟩ := hcov_q
    have hc_in_DB' : cQ ∈ D'_B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_in_D, hcol.2.2.1⟩
    have hcov_rest_W : ∀ w : ctx.KVert, ctx.cK w ≠ ctx.c ctx.u →
        w ≠ ctx.tK → w ≠ w_x → w ≠ w_y → ∃ d ∈ D'_B, ctx.J.Adj d.1 w := by
      intro w hcw hwt hwx hwy
      have hwMem : w ∉ ({x, ctx.tK, y, w_y} : Finset ctx.KVert) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hcw (h ▸ hcx), hwt, fun h => hcw (h ▸ hcy), hwy⟩
      obtain ⟨d, hdD, hdw⟩ := hDtds (Sum.inl ⟨w, hwMem⟩)
      cases d with
      | inr i =>
        rcases hdw with ⟨hmem, _⟩
        have hwc : w = ctx.c_mateK := congrArg Subtype.val (Finset.mem_singleton.mp hmem)
        exact (hcw (hwc ▸ hcol.2.2.1)).elim
      | inl d =>
        have hdw' : J'.Adj d ⟨w, hwMem⟩ := hdw
        have hcd : ctx.cK d.1 = ctx.c ctx.u := bool_eq_of_ne_right (hbipQ d ⟨w, hwMem⟩ hdw') hcw
        have hdB : d ∈ D'_B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdD, hcd⟩
        have hdw_ne : d.1 ≠ w_x := fun h => hcwx (h ▸ hcd)
        obtain ⟨_, hadj⟩ := hdw'
        rw [if_neg hdw_ne, if_neg hwx] at hadj
        exact ⟨d, hdB, hadj⟩
    rcases hd₀_adj with hd_wx | hd_wy
    · let D_B : Finset ctx.KVert := insert y (D'_B.image Subtype.val)
      have hL1 : ctx.m + 1 ≤ D_B.card := by
        apply endportDistinct_L1 ctx D_B
        · intro s hs
          rcases Finset.mem_insert.mp hs with rfl | hmem
          · exact hcy
          · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hmem
            exact (Finset.mem_filter.mp hu).2.2
        · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨cQ, hc_in_DB', rfl⟩)
        · intro w hcw
          by_cases hwt : w = ctx.tK
          · subst hwt; exact ⟨y, Finset.mem_insert_self _ _, ctx.J.symm.symm _ _ hty⟩
          · by_cases hwx : w = w_x
            · subst hwx
              exact ⟨d₀.1, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨d₀, hd₀B, rfl⟩), hd_wx⟩
            · by_cases hwy : w = w_y
              · subst hwy; exact ⟨y, Finset.mem_insert_self _ _, hyw⟩
              · obtain ⟨d, hdB, hdw⟩ := hcov_rest_W w hcw hwt hwx hwy
                exact ⟨d.1, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨d, hdB, rfl⟩), hdw⟩
      have hcard_le : D_B.card ≤ D'_B.card + 1 := by
        calc D_B.card ≤ (D'_B.image Subtype.val).card + 1 := Finset.card_insert_le _ _
          _ ≤ D'_B.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      omega
    · let D_B : Finset ctx.KVert := insert x (D'_B.image Subtype.val)
      have hL1 : ctx.m + 1 ≤ D_B.card := by
        apply endportDistinct_L1 ctx D_B
        · intro s hs
          rcases Finset.mem_insert.mp hs with rfl | hmem
          · exact hcx
          · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hmem
            exact (Finset.mem_filter.mp hu).2.2
        · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨cQ, hc_in_DB', rfl⟩)
        · intro w hcw
          by_cases hwt : w = ctx.tK
          · subst hwt; exact ⟨x, Finset.mem_insert_self _ _, hxt⟩
          · by_cases hwx : w = w_x
            · subst hwx; exact ⟨x, Finset.mem_insert_self _ _, hxw⟩
            · by_cases hwy : w = w_y
              · subst hwy
                exact ⟨d₀.1, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨d₀, hd₀B, rfl⟩), hd_wy⟩
              · obtain ⟨d, hdB, hdw⟩ := hcov_rest_W w hcw hwt hwx hwy
                exact ⟨d.1, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨d, hdB, rfl⟩), hdw⟩
      have hcard_le : D_B.card ≤ D'_B.card + 1 := by
        calc D_B.card ≤ (D'_B.image Subtype.val).card + 1 := Finset.card_insert_le _ _
          _ ≤ D'_B.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      omega
  -- Lift `D'_W` to `D_W` covering `B(J) \ {c_mateK}` ⇒ `ctx.m - 1 ≤ D'_W.card`.
  have hDW_ge : ctx.m - 1 ≤ D'_W.card := by
    by_cases hqW : q ∈ D'_W
    · let D_W : Finset ctx.KVert := insert w_y (D'_W.image Subtype.val)
      have hL2 : ctx.m ≤ D_W.card := by
        apply endportDistinct_L2 ctx D_W
        · intro s hs
          rcases Finset.mem_insert.mp hs with rfl | hmem
          · exact hcwy
          · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hmem
            exact (Finset.mem_filter.mp hu).2.2
        · intro z hcz hzc
          by_cases hzx : z = x
          · subst hzx
            exact ⟨w_x, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨q, hqW, rfl⟩),
              ctx.J.symm.symm _ _ hxw⟩
          · by_cases hzy : z = y
            · subst hzy
              exact ⟨w_y, Finset.mem_insert_self _ _, ctx.J.symm.symm _ _ hyw⟩
            · have hzMem : z ∉ ({x, ctx.tK, y, w_y} : Finset ctx.KVert) := by
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨hzx, fun h => ht_white ((congrArg ctx.cK h).symm.trans hcz),
                  hzy, fun h => hcwy ((congrArg ctx.cK h).symm.trans hcz)⟩
              have hzwx : z ≠ w_x := fun h => hcwx ((congrArg ctx.cK h).symm.trans hcz)
              obtain ⟨d, hdD, hdz⟩ := hDtds (Sum.inl ⟨z, hzMem⟩)
              cases d with
              | inr i =>
                rcases hdz with ⟨hmem, _⟩
                exact (hzc (congrArg Subtype.val (Finset.mem_singleton.mp hmem))).elim
              | inl d =>
                have hdz' : J'.Adj d ⟨z, hzMem⟩ := hdz
                have hcd : ctx.cK d.1 ≠ ctx.c ctx.u := fun h => hbipQ d ⟨z, hzMem⟩ hdz' (h.trans hcz.symm)
                have hdW : d ∈ D'_W := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdD, hcd⟩
                obtain ⟨_, hadj⟩ := hdz'
                by_cases hdw : d.1 = w_x
                · rw [if_pos hdw] at hadj
                  rcases hadj with h1 | h2
                  · exact ⟨w_x, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨q, hqW, rfl⟩), h1⟩
                  · exact ⟨w_y, Finset.mem_insert_self _ _, h2⟩
                · rw [if_neg hdw, if_neg hzwx] at hadj
                  exact ⟨d.1, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨d, hdW, rfl⟩), hadj⟩
      have hcard_le : D_W.card ≤ D'_W.card + 1 := by
        calc D_W.card ≤ (D'_W.image Subtype.val).card + 1 := Finset.card_insert_le _ _
          _ ≤ D'_W.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      omega
    · let D_W : Finset ctx.KVert := insert ctx.tK (D'_W.image Subtype.val)
      have hL2 : ctx.m ≤ D_W.card := by
        apply endportDistinct_L2 ctx D_W
        · intro s hs
          rcases Finset.mem_insert.mp hs with rfl | hmem
          · exact ht_white
          · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hmem
            exact (Finset.mem_filter.mp hu).2.2
        · intro z hcz hzc
          by_cases hzx : z = x
          · subst hzx
            exact ⟨ctx.tK, Finset.mem_insert_self _ _, ctx.J.symm.symm _ _ hxt⟩
          · by_cases hzy : z = y
            · subst hzy
              exact ⟨ctx.tK, Finset.mem_insert_self _ _, hty⟩
            · have hzMem : z ∉ ({x, ctx.tK, y, w_y} : Finset ctx.KVert) := by
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨hzx, fun h => ht_white ((congrArg ctx.cK h).symm.trans hcz),
                  hzy, fun h => hcwy ((congrArg ctx.cK h).symm.trans hcz)⟩
              have hzwx : z ≠ w_x := fun h => hcwx ((congrArg ctx.cK h).symm.trans hcz)
              obtain ⟨d, hdD, hdz⟩ := hDtds (Sum.inl ⟨z, hzMem⟩)
              cases d with
              | inr i =>
                rcases hdz with ⟨hmem, _⟩
                exact (hzc (congrArg Subtype.val (Finset.mem_singleton.mp hmem))).elim
              | inl d =>
                have hdz' : J'.Adj d ⟨z, hzMem⟩ := hdz
                have hcd : ctx.cK d.1 ≠ ctx.c ctx.u := fun h => hbipQ d ⟨z, hzMem⟩ hdz' (h.trans hcz.symm)
                have hdW : d ∈ D'_W := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdD, hcd⟩
                have hdw : d.1 ≠ w_x := fun h => hqW ((Subtype.ext h : d = q) ▸ hdW)
                obtain ⟨_, hadj⟩ := hdz'
                rw [if_neg hdw, if_neg hzwx] at hadj
                exact ⟨d.1, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨d, hdW, rfl⟩), hadj⟩
      have hcard_le : D_W.card ≤ D'_W.card + 1 := by
        calc D_W.card ≤ (D'_W.image Subtype.val).card + 1 := Finset.card_insert_le _ _
          _ ≤ D'_W.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      omega
  omega

/-- Helper for Subcase 2.1: properties of every common neighbor `r ∈ N_J(w_x) ∩ N_J(w_y)`. -/
private lemma endportDistinct_case2_1_C_props (ctx : EndportDistinctCtx G v)
    (ht_white : ctx.c ctx.t ≠ ctx.c ctx.u)
    {x y w_x w_y : ctx.KVert} {m_x m_y : {w : V | w ≠ v}}
    (hxy : x ≠ y)
    (hxt : ctx.J.Adj x ctx.tK) (hty : ctx.J.Adj ctx.tK y)
    (hdx : ctx.J.degree x = 2) (hdy : ctx.J.degree y = 2)
    (hxa : x ≠ ctx.aK) (hxb : x ≠ ctx.bK) (hya : y ≠ ctx.aK) (hyb : y ≠ ctx.bK)
    (hx_ne_c : x ≠ ctx.c_mateK) (hy_ne_c : y ≠ ctx.c_mateK)
    (hx_Hdeg : ctx.H.degree x.1 = 3 ∧ (crossingGraph ctx.H ctx.c).degree x.1 = 2 ∧
      (noncrossingGraph ctx.H ctx.c).degree x.1 = 1)
    (hy_Hdeg : ctx.H.degree y.1 = 3 ∧ (crossingGraph ctx.H ctx.c).degree y.1 = 2 ∧
      (noncrossingGraph ctx.H ctx.c).degree y.1 = 1)
    (hnot_Hxy : ¬ ctx.H.Adj x.1 y.1)
    (hmx_nc : (noncrossingGraph ctx.H ctx.c).Adj x.1 m_x)
    (hmy_nc : (noncrossingGraph ctx.H ctx.c).Adj y.1 m_y)
    (hxw : ctx.J.Adj x w_x) (hyw : ctx.J.Adj y w_y)
    (hwx_ne_t : w_x ≠ ctx.tK) (hwy_ne_t : w_y ≠ ctx.tK) (hwxy : w_x ≠ w_y)
    (hNx : ctx.J.neighborFinset x = {ctx.tK, w_x})
    (hNy : ctx.J.neighborFinset y = {ctx.tK, w_y})
    (hwx_high : ctx.J.degree w_x = 3 ∧ ctx.H.degree w_x.1 = 3 ∧
      (crossingGraph ctx.H ctx.c).degree w_x.1 = 3 ∧
      (noncrossingGraph ctx.H ctx.c).degree w_x.1 = 0)
    (hwy_high : ctx.J.degree w_y = 3 ∧ ctx.H.degree w_y.1 = 3 ∧
      (crossingGraph ctx.H ctx.c).degree w_y.1 = 3 ∧
      (noncrossingGraph ctx.H ctx.c).degree w_y.1 = 0)
    {r : ctx.KVert} (hwxr : ctx.J.Adj w_x r) (hwyr : ctx.J.Adj w_y r) :
    ctx.cK r = ctx.c ctx.u ∧ r ≠ x ∧ r ≠ y ∧ r.1 ≠ m_x ∧ r.1 ≠ m_y ∧
    r ≠ ctx.aK ∧ r ≠ ctx.bK ∧ r ≠ ctx.c_mateK ∧
    ctx.J.degree r = 3 ∧ ctx.H.degree r.1 = 3 ∧
    (crossingGraph ctx.H ctx.c).degree r.1 = 3 ∧
    (noncrossingGraph ctx.H ctx.c).degree r.1 = 0 := by
  obtain ⟨_, _, hdK, hcol, hmaxK, hmono, _, _, hminJ⟩ := endportDistinct_frozen_core ctx
  have hxt_ne : x ≠ ctx.tK := ctx.J.ne_of_adj hxt
  have hyt_ne : y ≠ ctx.tK := (ctx.J.ne_of_adj hty).symm
  have hcx : ctx.cK x = ctx.c ctx.u := bool_eq_of_ne_right hxt.2 ht_white
  have hcy : ctx.cK y = ctx.c ctx.u := bool_eq_of_ne_right (ctx.J.symm.symm _ _ hty).2 ht_white
  have hcwx : ctx.cK w_x ≠ ctx.c ctx.u := fun h => hxw.2 (hcx.trans h.symm)
  have hcwy : ctx.cK w_y ≠ ctx.c ctx.u := fun h => hyw.2 (hcy.trans h.symm)
  have hcr : ctx.cK r = ctx.c ctx.u := bool_eq_of_ne_right (ctx.J.symm.symm _ _ hwxr).2 hcwx
  have hrx : r ≠ x := by
    intro h
    rw [h] at hwyr
    have hm : w_y ∈ ctx.J.neighborFinset x :=
      (SimpleGraph.mem_neighborFinset _ _ _).mpr (ctx.J.symm.symm _ _ hwyr)
    rw [hNx, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h1 | h2
    · exact hwy_ne_t h1
    · exact hwxy h2.symm
  have hry : r ≠ y := by
    intro h
    rw [h] at hwxr
    have hm : w_x ∈ ctx.J.neighborFinset y :=
      (SimpleGraph.mem_neighborFinset _ _ _).mpr (ctx.J.symm.symm _ _ hwxr)
    rw [hNy, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h1 | h2
    · exact hwx_ne_t h1
    · exact hwxy h2
  have hrmx : r.1 ≠ m_x := fun h => by
    have h1 : ctx.H.Adj x.1 r.1 := h.symm ▸ hmx_nc.1
    exact not_adj_of_cliqueFree_three ctx.base.htfH hxw.1 hwxr.1 h1
  have hrmy : r.1 ≠ m_y := fun h => by
    have h1 : ctx.H.Adj y.1 r.1 := h.symm ▸ hmy_nc.1
    exact not_adj_of_cliqueFree_three ctx.base.htfH hyw.1 hwyr.1 h1
  have hrt : r ≠ ctx.tK := fun h => ht_white ((congrArg ctx.cK h).symm.trans hcr)
  -- `r ∉ {aK, bK}`: switching `{x, tK, y, w_x, w_y, r}` in `K` at loss 0 breaks monochromaticity.
  have hr_not_ab : r ≠ ctx.aK ∧ r ≠ ctx.bK := by
    have hnot_ab_aux : ¬ (r = ctx.aK ∨ r = ctx.bK) := by
      intro hrab
      have hrwx : r ≠ w_x := (ctx.J.ne_of_adj hwxr).symm
      have hrwy : r ≠ w_y := (ctx.J.ne_of_adj hwyr).symm
      have hxwx : x ≠ w_x := ctx.J.ne_of_adj hxw
      have hxwy : x ≠ w_y := fun h => hcwy ((congrArg ctx.cK h).symm.trans hcx)
      have hywx : y ≠ w_x := fun h => hcwx ((congrArg ctx.cK h).symm.trans hcy)
      have hywy : y ≠ w_y := ctx.J.ne_of_adj hyw
      let U6K : Finset ctx.KVert := {x, ctx.tK, y, w_x, w_y, r}
      have hsl6K : ∑ w ∈ U6K, switchSlack ctx.K ctx.cK w = 12 := by
        have hslK_of_ord : ∀ u : ctx.KVert, ctx.H.degree u.1 = 3 → ctx.J.degree u = 2 →
            u ≠ ctx.aK → u ≠ ctx.bK → u ≠ ctx.c_mateK →
            switchSlack ctx.K ctx.cK u = 1 := by
          intro u hH3 hJ2 hua hub huc
          have hKd := ctx.hK_deg u
          simp only [hua, hub, huc, or_self, ↓reduceIte, Nat.sub_zero] at hKd
          have hsum : ctx.J.degree u + (noncrossingGraph ctx.K ctx.cK).degree u = ctx.K.degree u :=
            degree_crossing_add_noncrossing ctx.K ctx.cK u
          unfold switchSlack
          change (ctx.J.degree u : ℤ) - ((noncrossingGraph ctx.K ctx.cK).degree u : ℤ) = 1
          omega
        have hslK_of_high : ∀ u : ctx.KVert, ctx.J.degree u = 3 →
            switchSlack ctx.K ctx.cK u = 3 := by
          intro u hJ3
          have hKd := ctx.hK_deg u
          have hHle : ctx.H.degree u.1 ≤ 3 := ctx.base.hsubcubicH u.1
          have hsum : ctx.J.degree u + (noncrossingGraph ctx.K ctx.cK).degree u = ctx.K.degree u :=
            degree_crossing_add_noncrossing ctx.K ctx.cK u
          unfold switchSlack
          change (ctx.J.degree u : ℤ) - ((noncrossingGraph ctx.K ctx.cK).degree u : ℤ) = 3
          omega
        have s1 : switchSlack ctx.K ctx.cK x = 1 := hslK_of_ord x hx_Hdeg.1 hdx hxa hxb hx_ne_c
        have s2 : switchSlack ctx.K ctx.cK ctx.tK = 2 := by
          have h1 := ctx.hJ_deg_ports.2.2.2.2.2.2.1
          have h2 := ctx.hJ_deg_ports.2.2.2.2.2.2.2
          have hsum : ctx.J.degree ctx.tK + (noncrossingGraph ctx.K ctx.cK).degree ctx.tK =
              ctx.K.degree ctx.tK := degree_crossing_add_noncrossing ctx.K ctx.cK ctx.tK
          unfold switchSlack
          change (ctx.J.degree ctx.tK : ℤ) - ((noncrossingGraph ctx.K ctx.cK).degree ctx.tK : ℤ) = 2
          omega
        have s3 : switchSlack ctx.K ctx.cK y = 1 := hslK_of_ord y hy_Hdeg.1 hdy hya hyb hy_ne_c
        have s4 : switchSlack ctx.K ctx.cK w_x = 3 := hslK_of_high w_x hwx_high.1
        have s5 : switchSlack ctx.K ctx.cK w_y = 3 := hslK_of_high w_y hwy_high.1
        have s6 : switchSlack ctx.K ctx.cK r = 2 := by
          rcases hrab with hr_eq | hr_eq
          · rw [hr_eq]
            have h1 := ctx.hJ_deg_ports.1; have h2 := ctx.hJ_deg_ports.2.1
            have hsum : ctx.J.degree ctx.aK + (noncrossingGraph ctx.K ctx.cK).degree ctx.aK =
                ctx.K.degree ctx.aK := degree_crossing_add_noncrossing ctx.K ctx.cK ctx.aK
            unfold switchSlack
            change (ctx.J.degree ctx.aK : ℤ) - ((noncrossingGraph ctx.K ctx.cK).degree ctx.aK : ℤ) = 2
            omega
          · rw [hr_eq]
            have h1 := ctx.hJ_deg_ports.2.2.1; have h2 := ctx.hJ_deg_ports.2.2.2.1
            have hsum : ctx.J.degree ctx.bK + (noncrossingGraph ctx.K ctx.cK).degree ctx.bK =
                ctx.K.degree ctx.bK := degree_crossing_add_noncrossing ctx.K ctx.cK ctx.bK
            unfold switchSlack
            change (ctx.J.degree ctx.bK : ℤ) - ((noncrossingGraph ctx.K ctx.cK).degree ctx.bK : ℤ) = 2
            omega
        show ∑ w ∈ ({x, ctx.tK, y, w_x, w_y, r} : Finset ctx.KVert), switchSlack ctx.K ctx.cK w = 12
        rw [Finset.sum_insert (by simp [hxt_ne, hxy, hxwx, hxwy, hrx.symm]),
          Finset.sum_insert (by simp [hyt_ne.symm, hwx_ne_t.symm, hwy_ne_t.symm, hrt.symm]),
          Finset.sum_insert (by simp [hywx, hywy, hry.symm]),
          Finset.sum_insert (by simp [hwxy, hrwx.symm]),
          Finset.sum_pair hrwy.symm, s1, s2, s3, s4, s5, s6]
        rfl
      have hF6K : 6 ≤ edgeCountIn ctx.J U6K := by
        have h2e := two_mul_edgeCountIn ctx.J U6K
        dsimp [U6K] at h2e ⊢
        rw [Finset.sum_insert (by simp [hxt_ne, hxy, hxwx, hxwy, hrx.symm]),
          Finset.sum_insert (by simp [hyt_ne.symm, hwx_ne_t.symm, hwy_ne_t.symm, hrt.symm]),
          Finset.sum_insert (by simp [hywx, hywy, hry.symm]),
          Finset.sum_insert (by simp [hwxy, hrwx.symm]),
          Finset.sum_pair hrwy.symm] at h2e
        have c1 := card_inter_ge_two (U := U6K) (M := ctx.J) hwx_ne_t.symm
          hxt hxw (by simp [U6K]) (by simp [U6K])
        have c2 := card_inter_ge_two (U := U6K) (M := ctx.J) hxy
          (ctx.J.symm.symm _ _ hxt) hty (by simp [U6K]) (by simp [U6K])
        have c3 := card_inter_ge_two (U := U6K) (M := ctx.J) hwy_ne_t.symm
          (ctx.J.symm.symm _ _ hty) hyw (by simp [U6K]) (by simp [U6K])
        have c4 := card_inter_ge_two (U := U6K) (M := ctx.J) hrx.symm
          (ctx.J.symm.symm _ _ hxw) hwxr (by simp [U6K]) (by simp [U6K])
        have c5 := card_inter_ge_two (U := U6K) (M := ctx.J) hry.symm
          (ctx.J.symm.symm _ _ hyw) hwyr (by simp [U6K]) (by simp [U6K])
        have c6 := card_inter_ge_two (U := U6K) (M := ctx.J) hwxy
          (ctx.J.symm.symm _ _ hwxr) (ctx.J.symm.symm _ _ hwyr) (by simp [U6K]) (by simp [U6K])
        dsimp [U6K] at c1 c2 c3 c4 c5 c6
        omega
      have hN6K : edgeCountIn (noncrossingGraph ctx.K ctx.cK) U6K = 0 := by
        apply edgeCountIn_eq_zero_of_indep
        intro w₁ hw₁ w₂ hw₂ hnc
        have hzeroH : ∀ s : ctx.KVert, (noncrossingGraph ctx.H ctx.c).degree s.1 = 0 →
            ∀ u : ctx.KVert, ¬ (noncrossingGraph ctx.K ctx.cK).Adj s u := fun s hs u hadj => by
          have hpos : 1 ≤ (noncrossingGraph ctx.H ctx.c).degree s.1 := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨u.1, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj⟩
          omega
        have ht0 : (noncrossingGraph ctx.H ctx.c).degree ctx.t = 0 :=
          (ctx.base.hport_cdeg ctx.hmax ctx.ht_deg).2
        have hr0 : (noncrossingGraph ctx.H ctx.c).degree r.1 = 0 := by
          rcases hrab with hr_eq | hr_eq
          · rw [hr_eq]; exact ctx.ha_deg_high.2.2
          · rw [hr_eq]; exact ctx.hb_deg_high.2.2
        simp only [U6K, Finset.mem_insert, Finset.mem_singleton] at hw₁ hw₂
        rcases hw₁ with h1 | h1 | h1 | h1 | h1 | h1
        · rw [h1] at hnc
          rcases hw₂ with h2 | h2 | h2 | h2 | h2 | h2
          · rw [h2] at hnc; exact (noncrossingGraph ctx.K ctx.cK).loopless.irrefl _ hnc
          · rw [h2] at hnc; exact hzeroH ctx.tK ht0 x ((noncrossingGraph ctx.K ctx.cK).symm.symm _ _ hnc)
          · rw [h2] at hnc; exact hnot_Hxy hnc.1
          · rw [h2] at hnc; exact hzeroH w_x hwx_high.2.2.2 x ((noncrossingGraph ctx.K ctx.cK).symm.symm _ _ hnc)
          · rw [h2] at hnc; exact hzeroH w_y hwy_high.2.2.2 x ((noncrossingGraph ctx.K ctx.cK).symm.symm _ _ hnc)
          · rw [h2] at hnc; exact hzeroH r hr0 x ((noncrossingGraph ctx.K ctx.cK).symm.symm _ _ hnc)
        · rw [h1] at hnc; exact hzeroH ctx.tK ht0 w₂ hnc
        · rw [h1] at hnc
          rcases hw₂ with h2 | h2 | h2 | h2 | h2 | h2
          · rw [h2] at hnc; exact hnot_Hxy (ctx.H.symm.symm _ _ hnc.1)
          · rw [h2] at hnc; exact hzeroH ctx.tK ht0 y ((noncrossingGraph ctx.K ctx.cK).symm.symm _ _ hnc)
          · rw [h2] at hnc; exact (noncrossingGraph ctx.K ctx.cK).loopless.irrefl _ hnc
          · rw [h2] at hnc; exact hzeroH w_x hwx_high.2.2.2 y ((noncrossingGraph ctx.K ctx.cK).symm.symm _ _ hnc)
          · rw [h2] at hnc; exact hzeroH w_y hwy_high.2.2.2 y ((noncrossingGraph ctx.K ctx.cK).symm.symm _ _ hnc)
          · rw [h2] at hnc; exact hzeroH r hr0 y ((noncrossingGraph ctx.K ctx.cK).symm.symm _ _ hnc)
        · rw [h1] at hnc; exact hzeroH w_x hwx_high.2.2.2 w₂ hnc
        · rw [h1] at hnc; exact hzeroH w_y hwy_high.2.2.2 w₂ hnc
        · rw [h1] at hnc; exact hzeroH r hr0 w₂ hnc
      have hloss_nn : 0 ≤ (∑ w ∈ U6K, switchSlack ctx.K ctx.cK w) -
          2 * (edgeCountIn ctx.J U6K : ℤ) +
          2 * (edgeCountIn (noncrossingGraph ctx.K ctx.cK) U6K : ℤ) :=
        isMaxCut_switchLoss_nonneg hmaxK U6K
      have hloss0 : (∑ w ∈ U6K, switchSlack ctx.K ctx.cK w) -
          2 * (edgeCountIn ctx.J U6K : ℤ) +
          2 * (edgeCountIn (noncrossingGraph ctx.K ctx.cK) U6K : ℤ) = 0 := by
        rw [hsl6K, hN6K] at hloss_nn ⊢; omega
      have hmaxU := isMaxCut_switchCut_of_loss_eq_zero hmaxK hloss0
      have hmonoU := hmono (switchCut ctx.cK U6K) hmaxU
      have hc_not : ctx.c_mateK ∉ U6K := by
        simp only [U6K, Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨hx_ne_c.symm, fun h => ht_white ((congrArg ctx.cK h).symm.trans hcol.2.2.1),
          hy_ne_c.symm, fun h => hcwx ((congrArg ctx.cK h).symm.trans hcol.2.2.1),
          fun h => hcwy ((congrArg ctx.cK h).symm.trans hcol.2.2.1), ?_⟩
        rcases hrab with hr_eq | hr_eq
        · rw [hr_eq]; exact hdK.2.1.symm
        · rw [hr_eq]; exact hdK.2.2.1.symm
      rcases hrab with hr_eq | hr_eq
      · have ha_in : ctx.aK ∈ U6K := by simp [U6K, hr_eq]
        have h1 := hmonoU.1.trans hmonoU.2
        simp only [switchCut, ha_in, hc_not, ↓reduceIte] at h1
        have hca_eq : ctx.cK ctx.aK = ctx.cK ctx.c_mateK := hcol.1.trans hcol.2.2.1.symm
        rw [hca_eq] at h1; exact bool_not_ne_of_eq rfl h1
      · have hb_in : ctx.bK ∈ U6K := by simp [U6K, hr_eq]
        have h1 := hmonoU.2
        simp only [switchCut, hb_in, hc_not, ↓reduceIte] at h1
        have hcb_eq : ctx.cK ctx.bK = ctx.cK ctx.c_mateK := hcol.2.1.trans hcol.2.2.1.symm
        rw [hcb_eq] at h1; exact bool_not_ne_of_eq rfl h1
    exact ⟨fun h => hnot_ab_aux (Or.inl h), fun h => hnot_ab_aux (Or.inr h)⟩
  -- `ctx.J.degree r = 3`: otherwise switching `{x, t, y, w_x, w_y, r}` in `H` gains ≥ 1!
  have hrH3 : ctx.H.degree r.1 = 3 := by
    rcases ctx.base.hdegH_two_or_three r.1 with h2 | h3
    · rcases (ctx.hports_eq r.1).mp h2 with hP | hQ | ht
      · exact (r.2 (by simp [hP])).elim
      · exact (r.2 (by simp [hQ])).elim
      · exact (hrt (Subtype.ext ht)).elim
    · exact h3
  have hrJ3 : ctx.J.degree r = 3 := by
    have hle := ctx.hJ_deg_le_three r; have hge := hminJ r
    by_contra hne3
    have hr2 : ctx.J.degree r = 2 := by omega
    have hrc2 : (crossingGraph ctx.H ctx.c).degree r.1 = 2 := by
      have h := ctx.hJ_deg r; simp only [hr_not_ab.1, hr_not_ab.2, or_self, ↓reduceIte, Nat.sub_zero] at h; omega
    have hrnc1 : (noncrossingGraph ctx.H ctx.c).degree r.1 = 1 := by
      have hsum := degree_crossing_add_noncrossing ctx.H ctx.c r.1; omega
    have h12 : x.1 ≠ ctx.t := fun h => hxt_ne (Subtype.ext h)
    have h13 : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
    have h14 : x.1 ≠ w_x.1 := fun h => hcwx (congrArg ctx.c h.symm |>.trans hcx)
    have h15 : x.1 ≠ w_y.1 := fun h => hcwy (congrArg ctx.c h.symm |>.trans hcx)
    have h16 : x.1 ≠ r.1 := fun h => hrx (Subtype.ext h.symm)
    have h23 : ctx.t ≠ y.1 := fun h => hyt_ne (Subtype.ext h.symm)
    have h24 : ctx.t ≠ w_x.1 := fun h => hwx_ne_t (Subtype.ext h.symm)
    have h25 : ctx.t ≠ w_y.1 := fun h => hwy_ne_t (Subtype.ext h.symm)
    have h26 : ctx.t ≠ r.1 := fun h => hrt (Subtype.ext h.symm)
    have h34 : y.1 ≠ w_x.1 := fun h => hcwx (congrArg ctx.c h.symm |>.trans hcy)
    have h35 : y.1 ≠ w_y.1 := fun h => hcwy (congrArg ctx.c h.symm |>.trans hcy)
    have h36 : y.1 ≠ r.1 := fun h => hry (Subtype.ext h.symm)
    have h45 : w_x.1 ≠ w_y.1 := fun h => hwxy (Subtype.ext h)
    have h46 : w_x.1 ≠ r.1 := fun h => hcwx (congrArg ctx.c h |>.trans hcr)
    have h56 : w_y.1 ≠ r.1 := fun h => hcwy (congrArg ctx.c h |>.trans hcr)
    let U6H : Finset {w : V | w ≠ v} := {x.1, ctx.t, y.1, w_x.1, w_y.1, r.1}
    have hsl6H : ∑ w ∈ U6H, switchSlack ctx.H ctx.c w = 11 := by
      have s1 : switchSlack ctx.H ctx.c x.1 = 1 := by unfold switchSlack; omega
      have s2 : switchSlack ctx.H ctx.c ctx.t = 2 := by
        have ht1 : (crossingGraph ctx.H ctx.c).degree ctx.t = 2 :=
          (ctx.base.hport_cdeg ctx.hmax ctx.ht_deg).1
        have ht0 : (noncrossingGraph ctx.H ctx.c).degree ctx.t = 0 :=
          (ctx.base.hport_cdeg ctx.hmax ctx.ht_deg).2
        unfold switchSlack; omega
      have s3 : switchSlack ctx.H ctx.c y.1 = 1 := by unfold switchSlack; omega
      have s4 : switchSlack ctx.H ctx.c w_x.1 = 3 := by unfold switchSlack; omega
      have s5 : switchSlack ctx.H ctx.c w_y.1 = 3 := by unfold switchSlack; omega
      have s6 : switchSlack ctx.H ctx.c r.1 = 1 := by unfold switchSlack; omega
      dsimp [U6H]
      rw [Finset.sum_insert (by simp [h12, h13, h14, h15, h16]),
        Finset.sum_insert (by simp [h23, h24, h25, h26]),
        Finset.sum_insert (by simp [h34, h35, h36]),
        Finset.sum_insert (by simp [h45, h46]), Finset.sum_pair h56,
        s1, s2, s3, s4, s5, s6]
      rfl
    have hF6H : 6 ≤ edgeCountIn (crossingGraph ctx.H ctx.c) U6H := by
      have h2e := two_mul_edgeCountIn (crossingGraph ctx.H ctx.c) U6H
      dsimp [U6H] at h2e ⊢
      rw [Finset.sum_insert (by simp [h12, h13, h14, h15, h16]),
        Finset.sum_insert (by simp [h23, h24, h25, h26]),
        Finset.sum_insert (by simp [h34, h35, h36]),
        Finset.sum_insert (by simp [h45, h46]), Finset.sum_pair h56] at h2e
      have c1 := card_inter_ge_two (U := U6H) (M := crossingGraph ctx.H ctx.c) h24
        (show (crossingGraph ctx.H ctx.c).Adj x.1 ctx.t from hxt)
        (show (crossingGraph ctx.H ctx.c).Adj x.1 w_x.1 from hxw) (by simp [U6H]) (by simp [U6H])
      have c2 := card_inter_ge_two (U := U6H) (M := crossingGraph ctx.H ctx.c) h13
        (show (crossingGraph ctx.H ctx.c).Adj ctx.t x.1 from (crossingGraph ctx.H ctx.c).symm.symm _ _ hxt)
        (show (crossingGraph ctx.H ctx.c).Adj ctx.t y.1 from hty) (by simp [U6H]) (by simp [U6H])
      have c3 := card_inter_ge_two (U := U6H) (M := crossingGraph ctx.H ctx.c) h25
        (show (crossingGraph ctx.H ctx.c).Adj y.1 ctx.t from (crossingGraph ctx.H ctx.c).symm.symm _ _ hty)
        (show (crossingGraph ctx.H ctx.c).Adj y.1 w_y.1 from hyw) (by simp [U6H]) (by simp [U6H])
      have c4 := card_inter_ge_two (U := U6H) (M := crossingGraph ctx.H ctx.c) h16
        (show (crossingGraph ctx.H ctx.c).Adj w_x.1 x.1 from (crossingGraph ctx.H ctx.c).symm.symm _ _ hxw)
        (show (crossingGraph ctx.H ctx.c).Adj w_x.1 r.1 from hwxr) (by simp [U6H]) (by simp [U6H])
      have c5 := card_inter_ge_two (U := U6H) (M := crossingGraph ctx.H ctx.c) h36
        (show (crossingGraph ctx.H ctx.c).Adj w_y.1 y.1 from (crossingGraph ctx.H ctx.c).symm.symm _ _ hyw)
        (show (crossingGraph ctx.H ctx.c).Adj w_y.1 r.1 from hwyr) (by simp [U6H]) (by simp [U6H])
      have c6 := card_inter_ge_two (U := U6H) (M := crossingGraph ctx.H ctx.c) h45
        (show (crossingGraph ctx.H ctx.c).Adj r.1 w_x.1 from (crossingGraph ctx.H ctx.c).symm.symm _ _ hwxr)
        (show (crossingGraph ctx.H ctx.c).Adj r.1 w_y.1 from (crossingGraph ctx.H ctx.c).symm.symm _ _ hwyr)
        (by simp [U6H]) (by simp [U6H])
      dsimp [U6H] at c1 c2 c3 c4 c5 c6
      omega
    have hN6H : edgeCountIn (noncrossingGraph ctx.H ctx.c) U6H = 0 := by
      apply edgeCountIn_eq_zero_of_indep
      intro w₁ hw₁ w₂ hw₂ hnc
      have hzero : ∀ s : {u : V | u ≠ v}, (noncrossingGraph ctx.H ctx.c).degree s = 0 →
          ∀ u, ¬ (noncrossingGraph ctx.H ctx.c).Adj s u := fun s hs u hadj => by
        have hpos : 1 ≤ (noncrossingGraph ctx.H ctx.c).degree s := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨u, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj⟩
        omega
      have ht0 : (noncrossingGraph ctx.H ctx.c).degree ctx.t = 0 :=
        (ctx.base.hport_cdeg ctx.hmax ctx.ht_deg).2
      simp only [U6H, Finset.mem_insert, Finset.mem_singleton] at hw₁ hw₂
      rcases hw₁ with h1 | h1 | h1 | h1 | h1 | h1
      · rw [h1] at hnc
        rcases hw₂ with h2 | h2 | h2 | h2 | h2 | h2
        · rw [h2] at hnc; exact (noncrossingGraph ctx.H ctx.c).loopless.irrefl _ hnc
        · rw [h2] at hnc; exact hzero ctx.t ht0 x.1 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
        · rw [h2] at hnc; exact hnot_Hxy hnc.1
        · rw [h2] at hnc; exact hzero w_x.1 hwx_high.2.2.2 x.1 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
        · rw [h2] at hnc; exact hzero w_y.1 hwy_high.2.2.2 x.1 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
        · rw [h2] at hnc; exact hrmx (maxCut_noncrossing_matching ctx.base.hsubcubicH ctx.hmax hnc hmx_nc)
      · rw [h1] at hnc; exact hzero ctx.t ht0 w₂ hnc
      · rw [h1] at hnc
        rcases hw₂ with h2 | h2 | h2 | h2 | h2 | h2
        · rw [h2] at hnc; exact hnot_Hxy (ctx.H.symm.symm _ _ hnc.1)
        · rw [h2] at hnc; exact hzero ctx.t ht0 y.1 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
        · rw [h2] at hnc; exact (noncrossingGraph ctx.H ctx.c).loopless.irrefl _ hnc
        · rw [h2] at hnc; exact hzero w_x.1 hwx_high.2.2.2 y.1 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
        · rw [h2] at hnc; exact hzero w_y.1 hwy_high.2.2.2 y.1 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
        · rw [h2] at hnc; exact hrmy (maxCut_noncrossing_matching ctx.base.hsubcubicH ctx.hmax hnc hmy_nc)
      · rw [h1] at hnc; exact hzero w_x.1 hwx_high.2.2.2 w₂ hnc
      · rw [h1] at hnc; exact hzero w_y.1 hwy_high.2.2.2 w₂ hnc
      · rw [h1] at hnc
        rcases hw₂ with h2 | h2 | h2 | h2 | h2 | h2
        · rw [h2] at hnc
          exact hrmx (maxCut_noncrossing_matching ctx.base.hsubcubicH ctx.hmax
            ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc) hmx_nc)
        · rw [h2] at hnc; exact hzero ctx.t ht0 r.1 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
        · rw [h2] at hnc
          exact hrmy (maxCut_noncrossing_matching ctx.base.hsubcubicH ctx.hmax
            ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc) hmy_nc)
        · rw [h2] at hnc; exact hzero w_x.1 hwx_high.2.2.2 r.1 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
        · rw [h2] at hnc; exact hzero w_y.1 hwy_high.2.2.2 r.1 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
        · rw [h2] at hnc; exact (noncrossingGraph ctx.H ctx.c).loopless.irrefl _ hnc
    have hloss_nn : 0 ≤ (∑ w ∈ U6H, switchSlack ctx.H ctx.c w) -
        2 * (edgeCountIn (crossingGraph ctx.H ctx.c) U6H : ℤ) +
        2 * (edgeCountIn (noncrossingGraph ctx.H ctx.c) U6H : ℤ) :=
      isMaxCut_switchLoss_nonneg ctx.hmax U6H
    rw [hsl6H, hN6H] at hloss_nn
    omega
  have hrc3 : (crossingGraph ctx.H ctx.c).degree r.1 = 3 := by
    have h := ctx.hJ_deg r; simp only [hr_not_ab.1, hr_not_ab.2, or_self, ↓reduceIte, Nat.sub_zero] at h; omega
  have hrnc0 : (noncrossingGraph ctx.H ctx.c).degree r.1 = 0 := by
    have hsum := degree_crossing_add_noncrossing ctx.H ctx.c r.1; omega
  have hr_ne_c : r ≠ ctx.c_mateK := fun h => by
    have := ctx.hJ_deg_ports.2.2.2.2.2.1; rw [h] at hrJ3; omega
  exact ⟨hcr, hrx, hry, hrmx, hrmy, hr_not_ab.1, hr_not_ab.2, hr_ne_c, hrJ3, hrH3, hrc3, hrnc0⟩

/-- Reusable reduction to `endportDistinct_case1` via a zero-loss switch `U` in `H`. -/
private lemma endportDistinct_case2_1_reduce_case1 (ctx : EndportDistinctCtx G v) (hHY : HYHypothesis)
    (ht_white : ctx.c ctx.t ≠ ctx.c ctx.u)
    {x y w_x w_y : ctx.KVert} {m_x m_y : {w : V | w ≠ v}}
    (hxt : ctx.J.Adj x ctx.tK) (hty : ctx.J.Adj ctx.tK y)
    (hNtH : ctx.H.neighborFinset ctx.t = {x.1, y.1})
    (hx_H3 : ctx.H.degree x.1 = 3) (hy_H3 : ctx.H.degree y.1 = 3)
    (hmx_nc : (noncrossingGraph ctx.H ctx.c).Adj x.1 m_x)
    (hmy_nc : (noncrossingGraph ctx.H ctx.c).Adj y.1 m_y)
    (hxw : ctx.J.Adj x w_x) (hyw : ctx.J.Adj y w_y)
    (hwx_ne_t : w_x ≠ ctx.tK) (hwy_ne_t : w_y ≠ ctx.tK)
    (U : Finset {w : V | w ≠ v}) (hmaxU : IsMaxCut ctx.H (switchCut ctx.c U))
    (hPU : ctx.P ∉ U) (huU : ctx.u ∉ U) (hQU : ctx.Q ∉ U)
    (haU : ctx.a ∉ U) (hbU : ctx.b ∉ U) (hcU : ctx.c_mate ∉ U)
    (htU : ctx.t ∈ U) (hxU : x.1 ∈ U) (hyU : y.1 ∈ U)
    (hwxU : w_x.1 ∈ U) (hwyU : w_y.1 ∈ U)
    (hmxU : m_x ∉ U) (hmyU : m_y ∉ U) :
    False := by
  have hcx : ctx.cK x = ctx.c ctx.u := bool_eq_of_ne_right hxt.2 ht_white
  have hcy : ctx.cK y = ctx.c ctx.u := bool_eq_of_ne_right (ctx.J.symm.symm _ _ hty).2 ht_white
  have hcwx : ctx.cK w_x ≠ ctx.c ctx.u := fun h => hxw.2 (hcx.trans h.symm)
  have hcwy : ctx.cK w_y ≠ ctx.c ctx.u := fun h => hyw.2 (hcy.trans h.symm)
  have hcm_x : ctx.c m_x = ctx.c ctx.u := hmx_nc.2.symm.trans hcx
  have hcm_y : ctx.c m_y = ctx.c ctx.u := hmy_nc.2.symm.trans hcy
  let c' := switchCut ctx.c U
  have hcu_deg : (crossingGraph ctx.H c').degree ctx.u = 2 := by
    have hsub : (crossingGraph ctx.H c').neighborFinset ctx.u = {ctx.P, ctx.Q} := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro huw
        rcases (ctx.hAdj_u_iff w).mp huw.1 with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exfalso
          have hne := huw.2
          simp only [c', switchCut, huU, hcU, ↓reduceIte] at hne
          exact hne ctx.huc.2
      · rintro (rfl | rfl)
        · refine ⟨ctx.H.symm.symm _ _ ctx.hPu.1, ?_⟩
          simp only [c', switchCut, huU, hPU, ↓reduceIte]; exact ctx.hPu.2.symm
        · refine ⟨ctx.huQ.1, ?_⟩
          simp only [c', switchCut, huU, hQU, ↓reduceIte]; exact ctx.huQ.2
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hsub, Finset.card_pair ctx.hPQ]
  let ctx' : EndportDistinctCtx G v :=
    { base := ctx.base
      c := c'
      hmax := hmaxU
      P := ctx.P, u := ctx.u, Q := ctx.Q, a := ctx.a, b := ctx.b,
      c_mate := ctx.c_mate, t := ctx.t
      hPQ := ctx.hPQ, hP_deg := ctx.hP_deg, hu_deg := ctx.hu_deg, hQ_deg := ctx.hQ_deg
      hP_cdeg := (ctx.base.hport_cdeg hmaxU ctx.hP_deg).1
      hu_cdeg := hcu_deg
      hQ_cdeg := (ctx.base.hport_cdeg hmaxU ctx.hQ_deg).1
      hPu := ⟨ctx.hPu.1, by simp only [c', switchCut, hPU, huU, ↓reduceIte]; exact ctx.hPu.2⟩
      huQ := ⟨ctx.huQ.1, by simp only [c', switchCut, huU, hQU, ↓reduceIte]; exact ctx.huQ.2⟩
      haP := ⟨ctx.haP.1, by simp only [c', switchCut, hPU, haU, ↓reduceIte]; exact ctx.haP.2⟩
      ha_ne_u := ctx.ha_ne_u
      hbQ := ⟨ctx.hbQ.1, by simp only [c', switchCut, hQU, hbU, ↓reduceIte]; exact ctx.hbQ.2⟩
      hb_ne_u := ctx.hb_ne_u, hab := ctx.hab
      huc := ⟨ctx.huc.1, by simp only [c', switchCut, huU, hcU, ↓reduceIte]; exact ctx.huc.2⟩
      ht_deg := ctx.ht_deg, htP := ctx.htP, htQ := ctx.htQ }
  have ht_black' : ctx'.c ctx'.t = ctx'.c ctx'.u := by
    dsimp [ctx', c', switchCut]
    rw [if_pos htU, if_neg huU]
    exact bool_not_eq_of_ne ht_white
  have hx_cdeg3' : (crossingGraph ctx.H c').degree x.1 = 3 := by
    have ht_ne_wx : ctx.t ≠ w_x.1 := fun h => hwx_ne_t (Subtype.ext h.symm)
    have ht_ne_mx : ctx.t ≠ m_x := fun h => ht_white (h ▸ hcm_x)
    have hwx_ne_mx : w_x.1 ≠ m_x := fun h => hcwx (congrArg ctx.c h |>.trans hcm_x)
    have hsub : ({ctx.t, w_x.1, m_x} : Finset _) ⊆
        (crossingGraph ctx.H c').neighborFinset x.1 := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [SimpleGraph.mem_neighborFinset]
      rcases hw with rfl | rfl | rfl
      · refine ⟨hxt.1, ?_⟩
        simp only [c', switchCut, hxU, htU, ↓reduceIte]; exact bool_not_ne_not hxt.2
      · refine ⟨hxw.1, ?_⟩
        simp only [c', switchCut, hxU, hwxU, ↓reduceIte]; exact bool_not_ne_not hxw.2
      · refine ⟨hmx_nc.1, ?_⟩
        simp only [c', switchCut, hxU, hmxU, ↓reduceIte]; exact bool_not_ne_of_eq hmx_nc.2
    have h3 : ({ctx.t, w_x.1, m_x} : Finset _).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hwx_ne_mx]
      · simp [ht_ne_wx, ht_ne_mx]
    have hge3 : 3 ≤ (crossingGraph ctx.H c').degree x.1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact h3 ▸ Finset.card_le_card hsub
    have hsum := degree_crossing_add_noncrossing ctx.H c' x.1
    omega
  have hy_cdeg3' : (crossingGraph ctx.H c').degree y.1 = 3 := by
    have ht_ne_wy : ctx.t ≠ w_y.1 := fun h => hwy_ne_t (Subtype.ext h.symm)
    have ht_ne_my : ctx.t ≠ m_y := fun h => ht_white (h ▸ hcm_y)
    have hwy_ne_my : w_y.1 ≠ m_y := fun h => hcwy (congrArg ctx.c h |>.trans hcm_y)
    have hsub : ({ctx.t, w_y.1, m_y} : Finset _) ⊆
        (crossingGraph ctx.H c').neighborFinset y.1 := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [SimpleGraph.mem_neighborFinset]
      rcases hw with rfl | rfl | rfl
      · refine ⟨ctx.H.symm.symm _ _ hty.1, ?_⟩
        simp only [c', switchCut, hyU, htU, ↓reduceIte]; exact bool_not_ne_not hty.2.symm
      · refine ⟨hyw.1, ?_⟩
        simp only [c', switchCut, hyU, hwyU, ↓reduceIte]; exact bool_not_ne_not hyw.2
      · refine ⟨hmy_nc.1, ?_⟩
        simp only [c', switchCut, hyU, hmyU, ↓reduceIte]; exact bool_not_ne_of_eq hmy_nc.2
    have h3 : ({ctx.t, w_y.1, m_y} : Finset _).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hwy_ne_my]
      · simp [ht_ne_wy, ht_ne_my]
    have hge3 : 3 ≤ (crossingGraph ctx.H c').degree y.1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact h3 ▸ Finset.card_le_card hsub
    have hsum := degree_crossing_add_noncrossing ctx.H c' y.1
    omega
  apply endportDistinct_case1 ctx' hHY ht_black'
  intro p _ _ hpt _ hdp _
  have hp_mem : p ∈ ctx.H.neighborFinset ctx.t :=
    (SimpleGraph.mem_neighborFinset _ _ _).mpr (ctx.H.symm.symm _ _ hpt.1)
  rw [hNtH, Finset.mem_insert, Finset.mem_singleton] at hp_mem
  rcases hp_mem with rfl | rfl
  · change (crossingGraph ctx.H c').degree x.1 = 2 at hdp; omega
  · change (crossingGraph ctx.H c').degree y.1 = 2 at hdp; omega

/-- Branch A of Subcase 2.1: `|C_xy| = 2`, say `C_xy = {r₁, r₂}`. Switch `B₀ ∪ {r₁, r₂}` in `H`. -/
private lemma endportDistinct_case2_1_branchA (ctx : EndportDistinctCtx G v) (hHY : HYHypothesis)
    (ht_white : ctx.c ctx.t ≠ ctx.c ctx.u)
    {x y w_x w_y r₁ r₂ : ctx.KVert} {m_x m_y : {w : V | w ≠ v}}
    (hxy : x ≠ y) (hr12 : r₁ ≠ r₂)
    (hxt : ctx.J.Adj x ctx.tK) (hty : ctx.J.Adj ctx.tK y)
    (hNtH : ctx.H.neighborFinset ctx.t = {x.1, y.1})
    (hxa : x ≠ ctx.aK) (hxb : x ≠ ctx.bK) (hya : y ≠ ctx.aK) (hyb : y ≠ ctx.bK)
    (hx_ne_c : x ≠ ctx.c_mateK) (hy_ne_c : y ≠ ctx.c_mateK)
    (hx_Hdeg : ctx.H.degree x.1 = 3 ∧ (crossingGraph ctx.H ctx.c).degree x.1 = 2 ∧
      (noncrossingGraph ctx.H ctx.c).degree x.1 = 1)
    (hy_Hdeg : ctx.H.degree y.1 = 3 ∧ (crossingGraph ctx.H ctx.c).degree y.1 = 2 ∧
      (noncrossingGraph ctx.H ctx.c).degree y.1 = 1)
    (hnot_Hxy : ¬ ctx.H.Adj x.1 y.1)
    (hmx_nc : (noncrossingGraph ctx.H ctx.c).Adj x.1 m_x)
    (hmy_nc : (noncrossingGraph ctx.H ctx.c).Adj y.1 m_y)
    (hmx_ne_x : m_x ≠ x.1) (hmx_ne_y : m_x ≠ y.1)
    (hmy_ne_x : m_y ≠ x.1) (hmy_ne_y : m_y ≠ y.1)
    (hxw : ctx.J.Adj x w_x) (hyw : ctx.J.Adj y w_y)
    (hwx_ne_t : w_x ≠ ctx.tK) (hwy_ne_t : w_y ≠ ctx.tK) (hwxy : w_x ≠ w_y)
    (hwx_high : ctx.J.degree w_x = 3 ∧ ctx.H.degree w_x.1 = 3 ∧
      (crossingGraph ctx.H ctx.c).degree w_x.1 = 3 ∧
      (noncrossingGraph ctx.H ctx.c).degree w_x.1 = 0)
    (hwy_high : ctx.J.degree w_y = 3 ∧ ctx.H.degree w_y.1 = 3 ∧
      (crossingGraph ctx.H ctx.c).degree w_y.1 = 3 ∧
      (noncrossingGraph ctx.H ctx.c).degree w_y.1 = 0)
    (hwx_r1 : ctx.J.Adj w_x r₁) (hwy_r1 : ctx.J.Adj w_y r₁)
    (hwx_r2 : ctx.J.Adj w_x r₂) (hwy_r2 : ctx.J.Adj w_y r₂)
    (hp1 : ctx.cK r₁ = ctx.c ctx.u ∧ r₁ ≠ x ∧ r₁ ≠ y ∧ r₁.1 ≠ m_x ∧ r₁.1 ≠ m_y ∧
      r₁ ≠ ctx.aK ∧ r₁ ≠ ctx.bK ∧ r₁ ≠ ctx.c_mateK ∧
      ctx.J.degree r₁ = 3 ∧ ctx.H.degree r₁.1 = 3 ∧
      (crossingGraph ctx.H ctx.c).degree r₁.1 = 3 ∧
      (noncrossingGraph ctx.H ctx.c).degree r₁.1 = 0)
    (hp2 : ctx.cK r₂ = ctx.c ctx.u ∧ r₂ ≠ x ∧ r₂ ≠ y ∧ r₂.1 ≠ m_x ∧ r₂.1 ≠ m_y ∧
      r₂ ≠ ctx.aK ∧ r₂ ≠ ctx.bK ∧ r₂ ≠ ctx.c_mateK ∧
      ctx.J.degree r₂ = 3 ∧ ctx.H.degree r₂.1 = 3 ∧
      (crossingGraph ctx.H ctx.c).degree r₂.1 = 3 ∧
      (noncrossingGraph ctx.H ctx.c).degree r₂.1 = 0) :
    False := by
  have hcol := ctx.hcolors
  have hxt_ne : x ≠ ctx.tK := ctx.J.ne_of_adj hxt
  have hyt_ne : y ≠ ctx.tK := (ctx.J.ne_of_adj hty).symm
  have hcx : ctx.cK x = ctx.c ctx.u := bool_eq_of_ne_right hxt.2 ht_white
  have hcy : ctx.cK y = ctx.c ctx.u := bool_eq_of_ne_right (ctx.J.symm.symm _ _ hty).2 ht_white
  have hcwx : ctx.cK w_x ≠ ctx.c ctx.u := fun h => hxw.2 (hcx.trans h.symm)
  have hcwy : ctx.cK w_y ≠ ctx.c ctx.u := fun h => hyw.2 (hcy.trans h.symm)
  have hcm_x : ctx.c m_x = ctx.c ctx.u := hmx_nc.2.symm.trans hcx
  have hcm_y : ctx.c m_y = ctx.c ctx.u := hmy_nc.2.symm.trans hcy
  have h12 : x.1 ≠ ctx.t := fun h => hxt_ne (Subtype.ext h)
  have h13 : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
  have h14 : x.1 ≠ w_x.1 := fun h => hcwx (congrArg ctx.c h.symm |>.trans hcx)
  have h15 : x.1 ≠ w_y.1 := fun h => hcwy (congrArg ctx.c h.symm |>.trans hcx)
  have h16 : x.1 ≠ r₁.1 := fun h => hp1.2.1 (Subtype.ext h.symm)
  have h17 : x.1 ≠ r₂.1 := fun h => hp2.2.1 (Subtype.ext h.symm)
  have h23 : ctx.t ≠ y.1 := fun h => hyt_ne (Subtype.ext h.symm)
  have h24 : ctx.t ≠ w_x.1 := fun h => hwx_ne_t (Subtype.ext h.symm)
  have h25 : ctx.t ≠ w_y.1 := fun h => hwy_ne_t (Subtype.ext h.symm)
  have h26 : ctx.t ≠ r₁.1 := fun h => ht_white (congrArg ctx.c h |>.trans hp1.1)
  have h27 : ctx.t ≠ r₂.1 := fun h => ht_white (congrArg ctx.c h |>.trans hp2.1)
  have h34 : y.1 ≠ w_x.1 := fun h => hcwx (congrArg ctx.c h.symm |>.trans hcy)
  have h35 : y.1 ≠ w_y.1 := fun h => hcwy (congrArg ctx.c h.symm |>.trans hcy)
  have h36 : y.1 ≠ r₁.1 := fun h => hp1.2.2.1 (Subtype.ext h.symm)
  have h37 : y.1 ≠ r₂.1 := fun h => hp2.2.2.1 (Subtype.ext h.symm)
  have h45 : w_x.1 ≠ w_y.1 := fun h => hwxy (Subtype.ext h)
  have h46 : w_x.1 ≠ r₁.1 := fun h => hcwx (congrArg ctx.c h |>.trans hp1.1)
  have h47 : w_x.1 ≠ r₂.1 := fun h => hcwx (congrArg ctx.c h |>.trans hp2.1)
  have h56 : w_y.1 ≠ r₁.1 := fun h => hcwy (congrArg ctx.c h |>.trans hp1.1)
  have h57 : w_y.1 ≠ r₂.1 := fun h => hcwy (congrArg ctx.c h |>.trans hp2.1)
  have h67 : r₁.1 ≠ r₂.1 := fun h => hr12 (Subtype.ext h)
  let U7 : Finset {w : V | w ≠ v} := {x.1, ctx.t, y.1, w_x.1, w_y.1, r₁.1, r₂.1}
  have hsl7 : ∑ w ∈ U7, switchSlack ctx.H ctx.c w = 16 := by
    have s1 : switchSlack ctx.H ctx.c x.1 = 1 := by unfold switchSlack; omega
    have s2 : switchSlack ctx.H ctx.c ctx.t = 2 := by
      have ht1 : (crossingGraph ctx.H ctx.c).degree ctx.t = 2 :=
        (ctx.base.hport_cdeg ctx.hmax ctx.ht_deg).1
      have ht0 : (noncrossingGraph ctx.H ctx.c).degree ctx.t = 0 :=
        (ctx.base.hport_cdeg ctx.hmax ctx.ht_deg).2
      unfold switchSlack; omega
    have s3 : switchSlack ctx.H ctx.c y.1 = 1 := by unfold switchSlack; omega
    have s4 : switchSlack ctx.H ctx.c w_x.1 = 3 := by unfold switchSlack; omega
    have s5 : switchSlack ctx.H ctx.c w_y.1 = 3 := by unfold switchSlack; omega
    have s6 : switchSlack ctx.H ctx.c r₁.1 = 3 := by unfold switchSlack; omega
    have s7 : switchSlack ctx.H ctx.c r₂.1 = 3 := by unfold switchSlack; omega
    dsimp [U7]
    rw [Finset.sum_insert (by simp [h12, h13, h14, h15, h16, h17]),
      Finset.sum_insert (by simp [h23, h24, h25, h26, h27]),
      Finset.sum_insert (by simp [h34, h35, h36, h37]),
      Finset.sum_insert (by simp [h45, h46, h47]),
      Finset.sum_insert (by simp [h56, h57]), Finset.sum_pair h67,
      s1, s2, s3, s4, s5, s6, s7]
    rfl
  have hF7 : 8 ≤ edgeCountIn (crossingGraph ctx.H ctx.c) U7 := by
    have h2e := two_mul_edgeCountIn (crossingGraph ctx.H ctx.c) U7
    dsimp [U7] at h2e ⊢
    rw [Finset.sum_insert (by simp [h12, h13, h14, h15, h16, h17]),
      Finset.sum_insert (by simp [h23, h24, h25, h26, h27]),
      Finset.sum_insert (by simp [h34, h35, h36, h37]),
      Finset.sum_insert (by simp [h45, h46, h47]),
      Finset.sum_insert (by simp [h56, h57]), Finset.sum_pair h67] at h2e
    have c1 := card_inter_ge_two (U := U7) (M := crossingGraph ctx.H ctx.c) h24
      (show (crossingGraph ctx.H ctx.c).Adj x.1 ctx.t from hxt)
      (show (crossingGraph ctx.H ctx.c).Adj x.1 w_x.1 from hxw) (by simp [U7]) (by simp [U7])
    have c2 := card_inter_ge_two (U := U7) (M := crossingGraph ctx.H ctx.c) h13
      (show (crossingGraph ctx.H ctx.c).Adj ctx.t x.1 from (crossingGraph ctx.H ctx.c).symm.symm _ _ hxt)
      (show (crossingGraph ctx.H ctx.c).Adj ctx.t y.1 from hty) (by simp [U7]) (by simp [U7])
    have c3 := card_inter_ge_two (U := U7) (M := crossingGraph ctx.H ctx.c) h25
      (show (crossingGraph ctx.H ctx.c).Adj y.1 ctx.t from (crossingGraph ctx.H ctx.c).symm.symm _ _ hty)
      (show (crossingGraph ctx.H ctx.c).Adj y.1 w_y.1 from hyw) (by simp [U7]) (by simp [U7])
    have c4 := card_inter_ge_three (U := U7) (M := crossingGraph ctx.H ctx.c) h16 h17 h67
      (show (crossingGraph ctx.H ctx.c).Adj w_x.1 x.1 from (crossingGraph ctx.H ctx.c).symm.symm _ _ hxw)
      (show (crossingGraph ctx.H ctx.c).Adj w_x.1 r₁.1 from hwx_r1)
      (show (crossingGraph ctx.H ctx.c).Adj w_x.1 r₂.1 from hwx_r2)
      (by simp [U7]) (by simp [U7]) (by simp [U7])
    have c5 := card_inter_ge_three (U := U7) (M := crossingGraph ctx.H ctx.c) h36 h37 h67
      (show (crossingGraph ctx.H ctx.c).Adj w_y.1 y.1 from (crossingGraph ctx.H ctx.c).symm.symm _ _ hyw)
      (show (crossingGraph ctx.H ctx.c).Adj w_y.1 r₁.1 from hwy_r1)
      (show (crossingGraph ctx.H ctx.c).Adj w_y.1 r₂.1 from hwy_r2)
      (by simp [U7]) (by simp [U7]) (by simp [U7])
    have c6 := card_inter_ge_two (U := U7) (M := crossingGraph ctx.H ctx.c) h45
      (show (crossingGraph ctx.H ctx.c).Adj r₁.1 w_x.1 from (crossingGraph ctx.H ctx.c).symm.symm _ _ hwx_r1)
      (show (crossingGraph ctx.H ctx.c).Adj r₁.1 w_y.1 from (crossingGraph ctx.H ctx.c).symm.symm _ _ hwy_r1)
      (by simp [U7]) (by simp [U7])
    have c7 := card_inter_ge_two (U := U7) (M := crossingGraph ctx.H ctx.c) h45
      (show (crossingGraph ctx.H ctx.c).Adj r₂.1 w_x.1 from (crossingGraph ctx.H ctx.c).symm.symm _ _ hwx_r2)
      (show (crossingGraph ctx.H ctx.c).Adj r₂.1 w_y.1 from (crossingGraph ctx.H ctx.c).symm.symm _ _ hwy_r2)
      (by simp [U7]) (by simp [U7])
    dsimp [U7] at c1 c2 c3 c4 c5 c6 c7
    omega
  have hN7 : edgeCountIn (noncrossingGraph ctx.H ctx.c) U7 = 0 := by
    apply edgeCountIn_eq_zero_of_indep
    intro w₁ hw₁ w₂ hw₂ hnc
    have hzero : ∀ s : {u : V | u ≠ v}, (noncrossingGraph ctx.H ctx.c).degree s = 0 →
        ∀ u, ¬ (noncrossingGraph ctx.H ctx.c).Adj s u := fun s hs u hadj => by
      have hpos : 1 ≤ (noncrossingGraph ctx.H ctx.c).degree s := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨u, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj⟩
      omega
    have ht0 : (noncrossingGraph ctx.H ctx.c).degree ctx.t = 0 :=
      (ctx.base.hport_cdeg ctx.hmax ctx.ht_deg).2
    simp only [U7, Finset.mem_insert, Finset.mem_singleton] at hw₁ hw₂
    rcases hw₁ with h1 | h1 | h1 | h1 | h1 | h1 | h1
    · rw [h1] at hnc
      rcases hw₂ with h2 | h2 | h2 | h2 | h2 | h2 | h2
      · rw [h2] at hnc; exact (noncrossingGraph ctx.H ctx.c).loopless.irrefl _ hnc
      · rw [h2] at hnc; exact hzero ctx.t ht0 x.1 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
      · rw [h2] at hnc; exact hnot_Hxy hnc.1
      · rw [h2] at hnc; exact hzero w_x.1 hwx_high.2.2.2 x.1 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
      · rw [h2] at hnc; exact hzero w_y.1 hwy_high.2.2.2 x.1 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
      · rw [h2] at hnc; exact hzero r₁.1 hp1.2.2.2.2.2.2.2.2.2.2.2 x.1 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
      · rw [h2] at hnc; exact hzero r₂.1 hp2.2.2.2.2.2.2.2.2.2.2.2 x.1 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
    · rw [h1] at hnc; exact hzero ctx.t ht0 w₂ hnc
    · rw [h1] at hnc
      rcases hw₂ with h2 | h2 | h2 | h2 | h2 | h2 | h2
      · rw [h2] at hnc; exact hnot_Hxy (ctx.H.symm.symm _ _ hnc.1)
      · rw [h2] at hnc; exact hzero ctx.t ht0 y.1 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
      · rw [h2] at hnc; exact (noncrossingGraph ctx.H ctx.c).loopless.irrefl _ hnc
      · rw [h2] at hnc; exact hzero w_x.1 hwx_high.2.2.2 y.1 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
      · rw [h2] at hnc; exact hzero w_y.1 hwy_high.2.2.2 y.1 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
      · rw [h2] at hnc; exact hzero r₁.1 hp1.2.2.2.2.2.2.2.2.2.2.2 y.1 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
      · rw [h2] at hnc; exact hzero r₂.1 hp2.2.2.2.2.2.2.2.2.2.2.2 y.1 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
    · rw [h1] at hnc; exact hzero w_x.1 hwx_high.2.2.2 w₂ hnc
    · rw [h1] at hnc; exact hzero w_y.1 hwy_high.2.2.2 w₂ hnc
    · rw [h1] at hnc; exact hzero r₁.1 hp1.2.2.2.2.2.2.2.2.2.2.2 w₂ hnc
    · rw [h1] at hnc; exact hzero r₂.1 hp2.2.2.2.2.2.2.2.2.2.2.2 w₂ hnc
  have hloss_nn : 0 ≤ (∑ w ∈ U7, switchSlack ctx.H ctx.c w) -
      2 * (edgeCountIn (crossingGraph ctx.H ctx.c) U7 : ℤ) +
      2 * (edgeCountIn (noncrossingGraph ctx.H ctx.c) U7 : ℤ) :=
    isMaxCut_switchLoss_nonneg ctx.hmax U7
  have hloss0 : (∑ w ∈ U7, switchSlack ctx.H ctx.c w) -
      2 * (edgeCountIn (crossingGraph ctx.H ctx.c) U7 : ℤ) +
      2 * (edgeCountIn (noncrossingGraph ctx.H ctx.c) U7 : ℤ) = 0 := by
    rw [hsl7, hN7] at hloss_nn ⊢; omega
  have hmaxU7 := isMaxCut_switchCut_of_loss_eq_zero ctx.hmax hloss0
  apply endportDistinct_case2_1_reduce_case1 ctx hHY ht_white hxt hty hNtH hx_Hdeg.1 hy_Hdeg.1
    hmx_nc hmy_nc hxw hyw hwx_ne_t hwy_ne_t U7 hmaxU7
  · simp only [U7, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => x.2 (by simp [h]), ctx.htP.symm, fun h => y.2 (by simp [h]),
      fun h => w_x.2 (by simp [h]), fun h => w_y.2 (by simp [h]),
      fun h => r₁.2 (by simp [h]), fun h => r₂.2 (by simp [h])⟩
  · simp only [U7, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => x.2 (by simp [h]), fun h => ctx.hdistinct.2.2.2.1 (by simp [h]),
      fun h => y.2 (by simp [h]), fun h => w_x.2 (by simp [h]), fun h => w_y.2 (by simp [h]),
      fun h => r₁.2 (by simp [h]), fun h => r₂.2 (by simp [h])⟩
  · simp only [U7, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => x.2 (by simp [h]), ctx.htQ.symm, fun h => y.2 (by simp [h]),
      fun h => w_x.2 (by simp [h]), fun h => w_y.2 (by simp [h]),
      fun h => r₁.2 (by simp [h]), fun h => r₂.2 (by simp [h])⟩
  · simp only [U7, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hxa (Subtype.ext h.symm), fun h => ht_white (h ▸ hcol.1),
      fun h => hya (Subtype.ext h.symm), fun h => hcwx (congrArg ctx.c h.symm |>.trans hcol.1),
      fun h => hcwy (congrArg ctx.c h.symm |>.trans hcol.1),
      fun h => hp1.2.2.2.2.2.1 (Subtype.ext h.symm),
      fun h => hp2.2.2.2.2.2.1 (Subtype.ext h.symm)⟩
  · simp only [U7, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hxb (Subtype.ext h.symm), fun h => ht_white (h ▸ hcol.2.1),
      fun h => hyb (Subtype.ext h.symm), fun h => hcwx (congrArg ctx.c h.symm |>.trans hcol.2.1),
      fun h => hcwy (congrArg ctx.c h.symm |>.trans hcol.2.1),
      fun h => hp1.2.2.2.2.2.2.1 (Subtype.ext h.symm),
      fun h => hp2.2.2.2.2.2.2.1 (Subtype.ext h.symm)⟩
  · simp only [U7, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hx_ne_c (Subtype.ext h.symm), fun h => ht_white (h ▸ hcol.2.2.1),
      fun h => hy_ne_c (Subtype.ext h.symm),
      fun h => hcwx (congrArg ctx.c h.symm |>.trans hcol.2.2.1),
      fun h => hcwy (congrArg ctx.c h.symm |>.trans hcol.2.2.1),
      fun h => hp1.2.2.2.2.2.2.2.1 (Subtype.ext h.symm),
      fun h => hp2.2.2.2.2.2.2.2.1 (Subtype.ext h.symm)⟩
  · simp [U7]
  · simp [U7]
  · simp [U7]
  · simp [U7]
  · simp [U7]
  · simp only [U7, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hmx_ne_x, fun h => ht_white (h ▸ hcm_x), hmx_ne_y,
      fun h => hcwx (congrArg ctx.c h.symm |>.trans hcm_x),
      fun h => hcwy (congrArg ctx.c h.symm |>.trans hcm_x),
      hp1.2.2.2.1.symm, hp2.2.2.2.1.symm⟩
  · simp only [U7, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hmy_ne_x, fun h => ht_white (h ▸ hcm_y), hmy_ne_y,
      fun h => hcwx (congrArg ctx.c h.symm |>.trans hcm_y),
      fun h => hcwy (congrArg ctx.c h.symm |>.trans hcm_y),
      hp1.2.2.2.2.1.symm, hp2.2.2.2.2.1.symm⟩

/-- Branch B of Subcase 2.1: `r ∈ C_xy` has a low third `J`-neighbor `w_r`. Switch `B₀ ∪ {r, w_r}` in `H`. -/
private lemma endportDistinct_case2_1_branchB (ctx : EndportDistinctCtx G v) (hHY : HYHypothesis)
    (ht_white : ctx.c ctx.t ≠ ctx.c ctx.u)
    {x y w_x w_y r w_r : ctx.KVert} {m_x m_y : {w : V | w ≠ v}}
    (hxy : x ≠ y)
    (hxt : ctx.J.Adj x ctx.tK) (hty : ctx.J.Adj ctx.tK y)
    (hNt : ctx.J.neighborFinset ctx.tK = {x, y})
    (hNtH : ctx.H.neighborFinset ctx.t = {x.1, y.1})
    (hxa : x ≠ ctx.aK) (hxb : x ≠ ctx.bK) (hya : y ≠ ctx.aK) (hyb : y ≠ ctx.bK)
    (hx_ne_c : x ≠ ctx.c_mateK) (hy_ne_c : y ≠ ctx.c_mateK)
    (hx_Hdeg : ctx.H.degree x.1 = 3 ∧ (crossingGraph ctx.H ctx.c).degree x.1 = 2 ∧
      (noncrossingGraph ctx.H ctx.c).degree x.1 = 1)
    (hy_Hdeg : ctx.H.degree y.1 = 3 ∧ (crossingGraph ctx.H ctx.c).degree y.1 = 2 ∧
      (noncrossingGraph ctx.H ctx.c).degree y.1 = 1)
    (hnot_Hxy : ¬ ctx.H.Adj x.1 y.1)
    (hmx_nc : (noncrossingGraph ctx.H ctx.c).Adj x.1 m_x)
    (hmy_nc : (noncrossingGraph ctx.H ctx.c).Adj y.1 m_y)
    (hmx_ne_x : m_x ≠ x.1) (hmx_ne_y : m_x ≠ y.1)
    (hmy_ne_x : m_y ≠ x.1) (hmy_ne_y : m_y ≠ y.1)
    (hxw : ctx.J.Adj x w_x) (hyw : ctx.J.Adj y w_y)
    (hwx_ne_t : w_x ≠ ctx.tK) (hwy_ne_t : w_y ≠ ctx.tK) (hwxy : w_x ≠ w_y)
    (hwx_high : ctx.J.degree w_x = 3 ∧ ctx.H.degree w_x.1 = 3 ∧
      (crossingGraph ctx.H ctx.c).degree w_x.1 = 3 ∧
      (noncrossingGraph ctx.H ctx.c).degree w_x.1 = 0)
    (hwy_high : ctx.J.degree w_y = 3 ∧ ctx.H.degree w_y.1 = 3 ∧
      (crossingGraph ctx.H ctx.c).degree w_y.1 = 3 ∧
      (noncrossingGraph ctx.H ctx.c).degree w_y.1 = 0)
    (hwx_r : ctx.J.Adj w_x r) (hwy_r : ctx.J.Adj w_y r)
    (hpr : ctx.cK r = ctx.c ctx.u ∧ r ≠ x ∧ r ≠ y ∧ r.1 ≠ m_x ∧ r.1 ≠ m_y ∧
      r ≠ ctx.aK ∧ r ≠ ctx.bK ∧ r ≠ ctx.c_mateK ∧
      ctx.J.degree r = 3 ∧ ctx.H.degree r.1 = 3 ∧
      (crossingGraph ctx.H ctx.c).degree r.1 = 3 ∧
      (noncrossingGraph ctx.H ctx.c).degree r.1 = 0)
    (hrwr : ctx.J.Adj r w_r) (hwr_wx : w_r ≠ w_x) (hwr_wy : w_r ≠ w_y)
    (hdwr2 : ctx.J.degree w_r = 2) :
    False := by
  have hcol := ctx.hcolors
  have hxt_ne : x ≠ ctx.tK := ctx.J.ne_of_adj hxt
  have hyt_ne : y ≠ ctx.tK := (ctx.J.ne_of_adj hty).symm
  have hcx : ctx.cK x = ctx.c ctx.u := bool_eq_of_ne_right hxt.2 ht_white
  have hcy : ctx.cK y = ctx.c ctx.u := bool_eq_of_ne_right (ctx.J.symm.symm _ _ hty).2 ht_white
  have hcwx : ctx.cK w_x ≠ ctx.c ctx.u := fun h => hxw.2 (hcx.trans h.symm)
  have hcwy : ctx.cK w_y ≠ ctx.c ctx.u := fun h => hyw.2 (hcy.trans h.symm)
  have hcm_x : ctx.c m_x = ctx.c ctx.u := hmx_nc.2.symm.trans hcx
  have hcm_y : ctx.c m_y = ctx.c ctx.u := hmy_nc.2.symm.trans hcy
  have hcwr : ctx.cK w_r ≠ ctx.c ctx.u := fun h => hrwr.2 (hpr.1.trans h.symm)
  have hwr_t : w_r ≠ ctx.tK := by
    intro h
    rw [h] at hrwr
    have hm : r ∈ ctx.J.neighborFinset ctx.tK :=
      (SimpleGraph.mem_neighborFinset _ _ _).mpr (ctx.J.symm.symm _ _ hrwr)
    rw [hNt, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h1 | h2
    · exact hpr.2.1 h1
    · exact hpr.2.2.1 h2
  have hwr_a : w_r ≠ ctx.aK := fun h => hcwr ((congrArg ctx.cK h).trans hcol.1)
  have hwr_b : w_r ≠ ctx.bK := fun h => hcwr ((congrArg ctx.cK h).trans hcol.2.1)
  have hwr_H3 : ctx.H.degree w_r.1 = 3 := by
    rcases ctx.base.hdegH_two_or_three w_r.1 with h2 | h3
    · rcases (ctx.hports_eq w_r.1).mp h2 with hP | hQ | ht
      · exact (w_r.2 (by simp [hP])).elim
      · exact (w_r.2 (by simp [hQ])).elim
      · exact (hwr_t (Subtype.ext ht)).elim
    · exact h3
  have hwr_c2 : (crossingGraph ctx.H ctx.c).degree w_r.1 = 2 := by
    have h := ctx.hJ_deg w_r; simp only [hwr_a, hwr_b, or_self, ↓reduceIte, Nat.sub_zero] at h; omega
  have hwr_nc1 : (noncrossingGraph ctx.H ctx.c).degree w_r.1 = 1 := by
    have hsum := degree_crossing_add_noncrossing ctx.H ctx.c w_r.1; omega
  have h12 : x.1 ≠ ctx.t := fun h => hxt_ne (Subtype.ext h)
  have h13 : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
  have h14 : x.1 ≠ w_x.1 := fun h => hcwx (congrArg ctx.c h.symm |>.trans hcx)
  have h15 : x.1 ≠ w_y.1 := fun h => hcwy (congrArg ctx.c h.symm |>.trans hcx)
  have h16 : x.1 ≠ r.1 := fun h => hpr.2.1 (Subtype.ext h.symm)
  have h17 : x.1 ≠ w_r.1 := fun h => hcwr (congrArg ctx.c h.symm |>.trans hcx)
  have h23 : ctx.t ≠ y.1 := fun h => hyt_ne (Subtype.ext h.symm)
  have h24 : ctx.t ≠ w_x.1 := fun h => hwx_ne_t (Subtype.ext h.symm)
  have h25 : ctx.t ≠ w_y.1 := fun h => hwy_ne_t (Subtype.ext h.symm)
  have h26 : ctx.t ≠ r.1 := fun h => ht_white (congrArg ctx.c h |>.trans hpr.1)
  have h27 : ctx.t ≠ w_r.1 := fun h => hwr_t (Subtype.ext h.symm)
  have h34 : y.1 ≠ w_x.1 := fun h => hcwx (congrArg ctx.c h.symm |>.trans hcy)
  have h35 : y.1 ≠ w_y.1 := fun h => hcwy (congrArg ctx.c h.symm |>.trans hcy)
  have h36 : y.1 ≠ r.1 := fun h => hpr.2.2.1 (Subtype.ext h.symm)
  have h37 : y.1 ≠ w_r.1 := fun h => hcwr (congrArg ctx.c h.symm |>.trans hcy)
  have h45 : w_x.1 ≠ w_y.1 := fun h => hwxy (Subtype.ext h)
  have h46 : w_x.1 ≠ r.1 := fun h => hcwx (congrArg ctx.c h |>.trans hpr.1)
  have h47 : w_x.1 ≠ w_r.1 := fun h => hwr_wx (Subtype.ext h.symm)
  have h56 : w_y.1 ≠ r.1 := fun h => hcwy (congrArg ctx.c h |>.trans hpr.1)
  have h57 : w_y.1 ≠ w_r.1 := fun h => hwr_wy (Subtype.ext h.symm)
  have h67 : r.1 ≠ w_r.1 := fun h => hcwr (congrArg ctx.c h.symm |>.trans hpr.1)
  let U7 : Finset {w : V | w ≠ v} := {x.1, ctx.t, y.1, w_x.1, w_y.1, r.1, w_r.1}
  have hsl7 : ∑ w ∈ U7, switchSlack ctx.H ctx.c w = 14 := by
    have s1 : switchSlack ctx.H ctx.c x.1 = 1 := by unfold switchSlack; omega
    have s2 : switchSlack ctx.H ctx.c ctx.t = 2 := by
      have ht1 : (crossingGraph ctx.H ctx.c).degree ctx.t = 2 :=
        (ctx.base.hport_cdeg ctx.hmax ctx.ht_deg).1
      have ht0 : (noncrossingGraph ctx.H ctx.c).degree ctx.t = 0 :=
        (ctx.base.hport_cdeg ctx.hmax ctx.ht_deg).2
      unfold switchSlack; omega
    have s3 : switchSlack ctx.H ctx.c y.1 = 1 := by unfold switchSlack; omega
    have s4 : switchSlack ctx.H ctx.c w_x.1 = 3 := by unfold switchSlack; omega
    have s5 : switchSlack ctx.H ctx.c w_y.1 = 3 := by unfold switchSlack; omega
    have s6 : switchSlack ctx.H ctx.c r.1 = 3 := by unfold switchSlack; omega
    have s7 : switchSlack ctx.H ctx.c w_r.1 = 1 := by unfold switchSlack; omega
    dsimp [U7]
    rw [Finset.sum_insert (by simp [h12, h13, h14, h15, h16, h17]),
      Finset.sum_insert (by simp [h23, h24, h25, h26, h27]),
      Finset.sum_insert (by simp [h34, h35, h36, h37]),
      Finset.sum_insert (by simp [h45, h46, h47]),
      Finset.sum_insert (by simp [h56, h57]), Finset.sum_pair h67,
      s1, s2, s3, s4, s5, s6, s7]
    rfl
  have hF7 : 7 ≤ edgeCountIn (crossingGraph ctx.H ctx.c) U7 := by
    have h2e := two_mul_edgeCountIn (crossingGraph ctx.H ctx.c) U7
    dsimp [U7] at h2e ⊢
    rw [Finset.sum_insert (by simp [h12, h13, h14, h15, h16, h17]),
      Finset.sum_insert (by simp [h23, h24, h25, h26, h27]),
      Finset.sum_insert (by simp [h34, h35, h36, h37]),
      Finset.sum_insert (by simp [h45, h46, h47]),
      Finset.sum_insert (by simp [h56, h57]), Finset.sum_pair h67] at h2e
    have c1 := card_inter_ge_two (U := U7) (M := crossingGraph ctx.H ctx.c) h24
      (show (crossingGraph ctx.H ctx.c).Adj x.1 ctx.t from hxt)
      (show (crossingGraph ctx.H ctx.c).Adj x.1 w_x.1 from hxw) (by simp [U7]) (by simp [U7])
    have c2 := card_inter_ge_two (U := U7) (M := crossingGraph ctx.H ctx.c) h13
      (show (crossingGraph ctx.H ctx.c).Adj ctx.t x.1 from (crossingGraph ctx.H ctx.c).symm.symm _ _ hxt)
      (show (crossingGraph ctx.H ctx.c).Adj ctx.t y.1 from hty) (by simp [U7]) (by simp [U7])
    have c3 := card_inter_ge_two (U := U7) (M := crossingGraph ctx.H ctx.c) h25
      (show (crossingGraph ctx.H ctx.c).Adj y.1 ctx.t from (crossingGraph ctx.H ctx.c).symm.symm _ _ hty)
      (show (crossingGraph ctx.H ctx.c).Adj y.1 w_y.1 from hyw) (by simp [U7]) (by simp [U7])
    have c4 := card_inter_ge_two (U := U7) (M := crossingGraph ctx.H ctx.c) h16
      (show (crossingGraph ctx.H ctx.c).Adj w_x.1 x.1 from (crossingGraph ctx.H ctx.c).symm.symm _ _ hxw)
      (show (crossingGraph ctx.H ctx.c).Adj w_x.1 r.1 from hwx_r) (by simp [U7]) (by simp [U7])
    have c5 := card_inter_ge_two (U := U7) (M := crossingGraph ctx.H ctx.c) h36
      (show (crossingGraph ctx.H ctx.c).Adj w_y.1 y.1 from (crossingGraph ctx.H ctx.c).symm.symm _ _ hyw)
      (show (crossingGraph ctx.H ctx.c).Adj w_y.1 r.1 from hwy_r) (by simp [U7]) (by simp [U7])
    have c6 := card_inter_ge_three (U := U7) (M := crossingGraph ctx.H ctx.c) h45 h47 h57
      (show (crossingGraph ctx.H ctx.c).Adj r.1 w_x.1 from (crossingGraph ctx.H ctx.c).symm.symm _ _ hwx_r)
      (show (crossingGraph ctx.H ctx.c).Adj r.1 w_y.1 from (crossingGraph ctx.H ctx.c).symm.symm _ _ hwy_r)
      (show (crossingGraph ctx.H ctx.c).Adj r.1 w_r.1 from hrwr)
      (by simp [U7]) (by simp [U7]) (by simp [U7])
    have c7 := card_inter_ge_one (U := U7) (M := crossingGraph ctx.H ctx.c)
      (show (crossingGraph ctx.H ctx.c).Adj w_r.1 r.1 from (crossingGraph ctx.H ctx.c).symm.symm _ _ hrwr)
      (by simp [U7])
    dsimp [U7] at c1 c2 c3 c4 c5 c6 c7
    omega
  have hN7 : edgeCountIn (noncrossingGraph ctx.H ctx.c) U7 = 0 := by
    apply edgeCountIn_eq_zero_of_indep
    intro w₁ hw₁ w₂ hw₂ hnc
    have hzero : ∀ s : {u : V | u ≠ v}, (noncrossingGraph ctx.H ctx.c).degree s = 0 →
        ∀ u, ¬ (noncrossingGraph ctx.H ctx.c).Adj s u := fun s hs u hadj => by
      have hpos : 1 ≤ (noncrossingGraph ctx.H ctx.c).degree s := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨u, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj⟩
      omega
    have ht0 : (noncrossingGraph ctx.H ctx.c).degree ctx.t = 0 :=
      (ctx.base.hport_cdeg ctx.hmax ctx.ht_deg).2
    simp only [U7, Finset.mem_insert, Finset.mem_singleton] at hw₁ hw₂
    rcases hw₁ with h1 | h1 | h1 | h1 | h1 | h1 | h1
    · rw [h1] at hnc
      rcases hw₂ with h2 | h2 | h2 | h2 | h2 | h2 | h2
      · rw [h2] at hnc; exact (noncrossingGraph ctx.H ctx.c).loopless.irrefl _ hnc
      · rw [h2] at hnc; exact hzero ctx.t ht0 x.1 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
      · rw [h2] at hnc; exact hnot_Hxy hnc.1
      · rw [h2] at hnc; exact hzero w_x.1 hwx_high.2.2.2 x.1 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
      · rw [h2] at hnc; exact hzero w_y.1 hwy_high.2.2.2 x.1 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
      · rw [h2] at hnc; exact hzero r.1 hpr.2.2.2.2.2.2.2.2.2.2.2 x.1 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
      · rw [h2] at hnc; exact hcwr (hnc.2.symm.trans hcx)
    · rw [h1] at hnc; exact hzero ctx.t ht0 w₂ hnc
    · rw [h1] at hnc
      rcases hw₂ with h2 | h2 | h2 | h2 | h2 | h2 | h2
      · rw [h2] at hnc; exact hnot_Hxy (ctx.H.symm.symm _ _ hnc.1)
      · rw [h2] at hnc; exact hzero ctx.t ht0 y.1 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
      · rw [h2] at hnc; exact (noncrossingGraph ctx.H ctx.c).loopless.irrefl _ hnc
      · rw [h2] at hnc; exact hzero w_x.1 hwx_high.2.2.2 y.1 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
      · rw [h2] at hnc; exact hzero w_y.1 hwy_high.2.2.2 y.1 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
      · rw [h2] at hnc; exact hzero r.1 hpr.2.2.2.2.2.2.2.2.2.2.2 y.1 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
      · rw [h2] at hnc; exact hcwr (hnc.2.symm.trans hcy)
    · rw [h1] at hnc; exact hzero w_x.1 hwx_high.2.2.2 w₂ hnc
    · rw [h1] at hnc; exact hzero w_y.1 hwy_high.2.2.2 w₂ hnc
    · rw [h1] at hnc; exact hzero r.1 hpr.2.2.2.2.2.2.2.2.2.2.2 w₂ hnc
    · rw [h1] at hnc
      rcases hw₂ with h2 | h2 | h2 | h2 | h2 | h2 | h2
      · rw [h2] at hnc; exact hcwr (hnc.2.trans hcx)
      · rw [h2] at hnc; exact hzero ctx.t ht0 w_r.1 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
      · rw [h2] at hnc; exact hcwr (hnc.2.trans hcy)
      · rw [h2] at hnc; exact hzero w_x.1 hwx_high.2.2.2 w_r.1 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
      · rw [h2] at hnc; exact hzero w_y.1 hwy_high.2.2.2 w_r.1 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
      · rw [h2] at hnc; exact hzero r.1 hpr.2.2.2.2.2.2.2.2.2.2.2 w_r.1 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
      · rw [h2] at hnc; exact (noncrossingGraph ctx.H ctx.c).loopless.irrefl _ hnc
  have hloss_nn : 0 ≤ (∑ w ∈ U7, switchSlack ctx.H ctx.c w) -
      2 * (edgeCountIn (crossingGraph ctx.H ctx.c) U7 : ℤ) +
      2 * (edgeCountIn (noncrossingGraph ctx.H ctx.c) U7 : ℤ) :=
    isMaxCut_switchLoss_nonneg ctx.hmax U7
  have hloss0 : (∑ w ∈ U7, switchSlack ctx.H ctx.c w) -
      2 * (edgeCountIn (crossingGraph ctx.H ctx.c) U7 : ℤ) +
      2 * (edgeCountIn (noncrossingGraph ctx.H ctx.c) U7 : ℤ) = 0 := by
    rw [hsl7, hN7] at hloss_nn ⊢; omega
  have hmaxU7 := isMaxCut_switchCut_of_loss_eq_zero ctx.hmax hloss0
  apply endportDistinct_case2_1_reduce_case1 ctx hHY ht_white hxt hty hNtH hx_Hdeg.1 hy_Hdeg.1
    hmx_nc hmy_nc hxw hyw hwx_ne_t hwy_ne_t U7 hmaxU7
  · simp only [U7, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => x.2 (by simp [h]), ctx.htP.symm, fun h => y.2 (by simp [h]),
      fun h => w_x.2 (by simp [h]), fun h => w_y.2 (by simp [h]),
      fun h => r.2 (by simp [h]), fun h => w_r.2 (by simp [h])⟩
  · simp only [U7, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => x.2 (by simp [h]), fun h => ctx.hdistinct.2.2.2.1 (by simp [h]),
      fun h => y.2 (by simp [h]), fun h => w_x.2 (by simp [h]), fun h => w_y.2 (by simp [h]),
      fun h => r.2 (by simp [h]), fun h => w_r.2 (by simp [h])⟩
  · simp only [U7, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => x.2 (by simp [h]), ctx.htQ.symm, fun h => y.2 (by simp [h]),
      fun h => w_x.2 (by simp [h]), fun h => w_y.2 (by simp [h]),
      fun h => r.2 (by simp [h]), fun h => w_r.2 (by simp [h])⟩
  · simp only [U7, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hxa (Subtype.ext h.symm), fun h => ht_white (h ▸ hcol.1),
      fun h => hya (Subtype.ext h.symm), fun h => hcwx (congrArg ctx.c h.symm |>.trans hcol.1),
      fun h => hcwy (congrArg ctx.c h.symm |>.trans hcol.1),
      fun h => hpr.2.2.2.2.2.1 (Subtype.ext h.symm),
      fun h => hcwr (congrArg ctx.c h.symm |>.trans hcol.1)⟩
  · simp only [U7, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hxb (Subtype.ext h.symm), fun h => ht_white (h ▸ hcol.2.1),
      fun h => hyb (Subtype.ext h.symm), fun h => hcwx (congrArg ctx.c h.symm |>.trans hcol.2.1),
      fun h => hcwy (congrArg ctx.c h.symm |>.trans hcol.2.1),
      fun h => hpr.2.2.2.2.2.2.1 (Subtype.ext h.symm),
      fun h => hcwr (congrArg ctx.c h.symm |>.trans hcol.2.1)⟩
  · simp only [U7, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hx_ne_c (Subtype.ext h.symm), fun h => ht_white (h ▸ hcol.2.2.1),
      fun h => hy_ne_c (Subtype.ext h.symm),
      fun h => hcwx (congrArg ctx.c h.symm |>.trans hcol.2.2.1),
      fun h => hcwy (congrArg ctx.c h.symm |>.trans hcol.2.2.1),
      fun h => hpr.2.2.2.2.2.2.2.1 (Subtype.ext h.symm),
      fun h => hcwr (congrArg ctx.c h.symm |>.trans hcol.2.2.1)⟩
  · simp [U7]
  · simp [U7]
  · simp [U7]
  · simp [U7]
  · simp [U7]
  · simp only [U7, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hmx_ne_x, fun h => ht_white (h ▸ hcm_x), hmx_ne_y,
      fun h => hcwx (congrArg ctx.c h.symm |>.trans hcm_x),
      fun h => hcwy (congrArg ctx.c h.symm |>.trans hcm_x),
      hpr.2.2.2.1.symm, fun h => hcwr (congrArg ctx.c h.symm |>.trans hcm_x)⟩
  · simp only [U7, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hmy_ne_x, fun h => ht_white (h ▸ hcm_y), hmy_ne_y,
      fun h => hcwx (congrArg ctx.c h.symm |>.trans hcm_y),
      fun h => hcwy (congrArg ctx.c h.symm |>.trans hcm_y),
      hpr.2.2.2.2.1.symm, fun h => hcwr (congrArg ctx.c h.symm |>.trans hcm_y)⟩

/-- **Item 7: Subcase 2.1** (`endportDistinct_case2_1`):
If `t` is white (`c t ≠ c u`), `tK` lies in a low triple of `J`, and `¬ J.Adj tK aK ∧ ¬ J.Adj tK bK`,
derive `False`. -/
theorem endportDistinct_case2_1 (ctx : EndportDistinctCtx G v) (hHY : HYHypothesis)
    (ht_white : ctx.c ctx.t ≠ ctx.c ctx.u)
    (ht_in_triple : ∃ x y z : ctx.KVert, x ≠ z ∧
      ctx.J.Adj x y ∧ ctx.J.Adj y z ∧
      ctx.J.degree x = 2 ∧ ctx.J.degree y = 2 ∧ ctx.J.degree z = 2 ∧
      (x = ctx.tK ∨ y = ctx.tK ∨ z = ctx.tK))
    (hna : ¬ ctx.J.Adj ctx.tK ctx.aK)
    (hnb : ¬ ctx.J.Adj ctx.tK ctx.bK) :
    False := by
  obtain ⟨_, _, _, hcol, _, _, _, _, hminJ⟩ := endportDistinct_frozen_core ctx
  -- Step 1: No low triple of `J` has `tK` at an endpoint; hence `x - tK - y` is a low triple!
  have hno_t_end : ∀ p q : ctx.KVert, ctx.tK ≠ q →
      ctx.J.Adj ctx.tK p → ctx.J.Adj p q →
      ctx.J.degree p = 2 → ctx.J.degree q = 2 → False := by
    intro p q htq htp hpq hdp hdq
    have hpa : p ≠ ctx.aK := fun h => hna (h ▸ htp)
    have hpb : p ≠ ctx.bK := fun h => hnb (h ▸ htp)
    have hpt : p ≠ ctx.tK := (ctx.J.ne_of_adj htp).symm
    have hcp : ctx.cK p = ctx.c ctx.u := bool_eq_of_ne_right (ctx.J.symm.symm _ _ htp).2 ht_white
    have hcq : ctx.cK q ≠ ctx.c ctx.u := fun h => hpq.2 (hcp.trans h.symm)
    have hqa : q ≠ ctx.aK := fun h => hcq (h ▸ hcol.1)
    have hqb : q ≠ ctx.bK := fun h => hcq (h ▸ hcol.2.1)
    have hdpH : (crossingGraph ctx.H ctx.c).degree p.1 = 2 := by
      have h := ctx.hJ_deg p; simp only [hpa, hpb, or_self, ↓reduceIte, Nat.sub_zero] at h; omega
    have hdqH : (crossingGraph ctx.H ctx.c).degree q.1 = 2 := by
      have h := ctx.hJ_deg q; simp only [hqa, hqb, or_self, ↓reduceIte, Nat.sub_zero] at h; omega
    have hdtH : (crossingGraph ctx.H ctx.c).degree ctx.t = 2 :=
      (ctx.base.hport_cdeg ctx.hmax ctx.ht_deg).1
    have hp3 : ctx.H.degree p.1 = 3 := by
      rcases ctx.base.hdegH_two_or_three p.1 with h2 | h3
      · rcases (ctx.hports_eq p.1).mp h2 with hP | hQ | ht
        · exact (p.2 (by simp [hP])).elim
        · exact (p.2 (by simp [hQ])).elim
        · exact (hpt (Subtype.ext ht)).elim
      · exact h3
    have hq3 : ctx.H.degree q.1 = 3 := by
      rcases ctx.base.hdegH_two_or_three q.1 with h2 | h3
      · rcases (ctx.hports_eq q.1).mp h2 with hP | hQ | ht
        · exact (q.2 (by simp [hP])).elim
        · exact (q.2 (by simp [hQ])).elim
        · exact (htq (Subtype.ext ht.symm)).elim
      · exact h3
    have htype := maxCut_noleaf_triple_type ctx.base.htfH ctx.base.hdegH_two_or_three
      ctx.base.hports_indep ctx.base.hnoleaf ctx.hmax
      (fun h => htq (Subtype.ext h)) htp hpq hdtH hdpH hdqH
    rcases htype with ⟨ht3, _, _⟩ | ⟨_, _, hq2⟩
    · change ctx.H.degree ctx.t = 3 at ht3; have ht2 : ctx.H.degree ctx.t = 2 := ctx.ht_deg; omega
    · change ctx.H.degree q.1 = 2 at hq2; omega
  have hex_xy : ∃ x y : ctx.KVert, x ≠ y ∧ ctx.J.Adj x ctx.tK ∧ ctx.J.Adj ctx.tK y ∧
      ctx.J.degree x = 2 ∧ ctx.J.degree y = 2 := by
    obtain ⟨x₀, y₀, z₀, hxz, hxy, hyz, hdx, hdy, hdz, hor⟩ := ht_in_triple
    rcases hor with rfl | rfl | rfl
    · exact (hno_t_end y₀ z₀ hxz hxy hyz hdy hdz).elim
    · exact ⟨x₀, z₀, hxz, hxy, hyz, hdx, hdz⟩
    · exact (hno_t_end y₀ x₀ hxz.symm (ctx.J.symm.symm _ _ hyz) (ctx.J.symm.symm _ _ hxy) hdy hdx).elim
  obtain ⟨x, y, hxy, hxt, hty, hdx, hdy⟩ := hex_xy
  have hxa : x ≠ ctx.aK := fun h => hna (h ▸ ctx.J.symm.symm _ _ hxt)
  have hxb : x ≠ ctx.bK := fun h => hnb (h ▸ ctx.J.symm.symm _ _ hxt)
  have hya : y ≠ ctx.aK := fun h => hna (h ▸ hty)
  have hyb : y ≠ ctx.bK := fun h => hnb (h ▸ hty)
  have hxt_ne : x ≠ ctx.tK := ctx.J.ne_of_adj hxt
  have hyt_ne : y ≠ ctx.tK := (ctx.J.ne_of_adj hty).symm
  have hcx : ctx.cK x = ctx.c ctx.u := bool_eq_of_ne_right hxt.2 ht_white
  have hcy : ctx.cK y = ctx.c ctx.u := bool_eq_of_ne_right (ctx.J.symm.symm _ _ hty).2 ht_white
  have hNt : ctx.J.neighborFinset ctx.tK = {x, y} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [SimpleGraph.mem_neighborFinset]
      rcases hw with rfl | rfl
      · exact ctx.J.symm.symm _ _ hxt
      · exact hty
    · rw [Finset.card_pair hxy, SimpleGraph.card_neighborFinset_eq_degree,
        ctx.hJ_deg_ports.2.2.2.2.2.2.2]
  have hNtH : ctx.H.neighborFinset ctx.t = {x.1, y.1} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [SimpleGraph.mem_neighborFinset]
      rcases hw with rfl | rfl
      · exact ctx.H.symm.symm _ _ hxt.1
      · exact hty.1
    · rw [Finset.card_pair (fun h => hxy (Subtype.ext h)), SimpleGraph.card_neighborFinset_eq_degree]
      exact ctx.ht_deg.le
  have hx_Hdeg : ctx.H.degree x.1 = 3 ∧ (crossingGraph ctx.H ctx.c).degree x.1 = 2 ∧
      (noncrossingGraph ctx.H ctx.c).degree x.1 = 1 := by
    have h3 : ctx.H.degree x.1 = 3 := by
      rcases ctx.base.hdegH_two_or_three x.1 with h2 | h3
      · rcases (ctx.hports_eq x.1).mp h2 with hP | hQ | ht
        · exact (x.2 (by simp [hP])).elim
        · exact (x.2 (by simp [hQ])).elim
        · exact (hxt_ne (Subtype.ext ht)).elim
      · exact h3
    have hc2 : (crossingGraph ctx.H ctx.c).degree x.1 = 2 := by
      have h := ctx.hJ_deg x; simp only [hxa, hxb, or_self, ↓reduceIte, Nat.sub_zero] at h; omega
    have hsum := degree_crossing_add_noncrossing ctx.H ctx.c x.1
    exact ⟨h3, hc2, by omega⟩
  have hy_Hdeg : ctx.H.degree y.1 = 3 ∧ (crossingGraph ctx.H ctx.c).degree y.1 = 2 ∧
      (noncrossingGraph ctx.H ctx.c).degree y.1 = 1 := by
    have h3 : ctx.H.degree y.1 = 3 := by
      rcases ctx.base.hdegH_two_or_three y.1 with h2 | h3
      · rcases (ctx.hports_eq y.1).mp h2 with hP | hQ | ht
        · exact (y.2 (by simp [hP])).elim
        · exact (y.2 (by simp [hQ])).elim
        · exact (hyt_ne (Subtype.ext ht)).elim
      · exact h3
    have hc2 : (crossingGraph ctx.H ctx.c).degree y.1 = 2 := by
      have h := ctx.hJ_deg y; simp only [hya, hyb, or_self, ↓reduceIte, Nat.sub_zero] at h; omega
    have hsum := degree_crossing_add_noncrossing ctx.H ctx.c y.1
    exact ⟨h3, hc2, by omega⟩
  have hnot_Hxy : ¬ ctx.H.Adj x.1 y.1 := not_adj_of_cliqueFree_three ctx.base.htfH hxt.1 hty.1
  -- Step 2: Neither `x` nor `y` equals `c_mateK`.
  have hnot_c : ∀ p q : ctx.KVert, p = ctx.c_mateK → p ≠ q →
      ctx.J.Adj p ctx.tK → ctx.J.Adj ctx.tK q →
      (crossingGraph ctx.H ctx.c).degree q.1 = 2 →
      (noncrossingGraph ctx.H ctx.c).degree q.1 = 1 → False := by
    intro p q hpc hpq hpt htq hqc hqnc
    subst hpc
    have hnot_cq : ¬ ctx.H.Adj ctx.c_mate q.1 :=
      not_adj_of_cliqueFree_three ctx.base.htfH hpt.1 htq.1
    have hc_ne_t : ctx.c_mate ≠ ctx.t := ctx.hdistinct.2.2.2.2.2.2.2.2
    have hc_ne_q : ctx.c_mate ≠ q.1 := fun h => hpq (Subtype.ext h)
    have ht_ne_q : ctx.t ≠ q.1 := fun h => (ctx.J.ne_of_adj htq) (Subtype.ext h)
    let U3 : Finset {w : V | w ≠ v} := {ctx.c_mate, ctx.t, q.1}
    have hsl3 : ∑ w ∈ U3, switchSlack ctx.H ctx.c w = 4 := by
      have hc1 : switchSlack ctx.H ctx.c ctx.c_mate = 1 := by
        have := ctx.hc_mate_deg; unfold switchSlack; omega
      have ht2 : switchSlack ctx.H ctx.c ctx.t = 2 := by
        have h1 : (crossingGraph ctx.H ctx.c).degree ctx.t = 2 :=
          (ctx.base.hport_cdeg ctx.hmax ctx.ht_deg).1
        have h2 : (noncrossingGraph ctx.H ctx.c).degree ctx.t = 0 :=
          (ctx.base.hport_cdeg ctx.hmax ctx.ht_deg).2
        unfold switchSlack; omega
      have hq1 : switchSlack ctx.H ctx.c q.1 = 1 := by unfold switchSlack; omega
      dsimp [U3]
      rw [Finset.sum_insert (by simp [hc_ne_t, hc_ne_q]), Finset.sum_pair ht_ne_q, hc1, ht2, hq1]
      rfl
    have hF3 : 2 ≤ edgeCountIn (crossingGraph ctx.H ctx.c) U3 := by
      have h2e := two_mul_edgeCountIn (crossingGraph ctx.H ctx.c) U3
      dsimp [U3] at h2e ⊢
      rw [Finset.sum_insert (by simp [hc_ne_t, hc_ne_q]), Finset.sum_pair ht_ne_q] at h2e
      have h1 := card_inter_ge_one (U := U3) (M := crossingGraph ctx.H ctx.c)
        (show (crossingGraph ctx.H ctx.c).Adj ctx.c_mate ctx.t from hpt) (by simp [U3])
      have h2 := card_inter_ge_two (U := U3) (M := crossingGraph ctx.H ctx.c) hc_ne_q
        (show (crossingGraph ctx.H ctx.c).Adj ctx.t ctx.c_mate from (crossingGraph ctx.H ctx.c).symm.symm _ _ hpt)
        (show (crossingGraph ctx.H ctx.c).Adj ctx.t q.1 from htq) (by simp [U3]) (by simp [U3])
      have h3 := card_inter_ge_one (U := U3) (M := crossingGraph ctx.H ctx.c)
        (show (crossingGraph ctx.H ctx.c).Adj q.1 ctx.t from (crossingGraph ctx.H ctx.c).symm.symm _ _ htq)
        (by simp [U3])
      dsimp [U3] at h1 h2 h3
      omega
    have hN3 : edgeCountIn (noncrossingGraph ctx.H ctx.c) U3 = 0 := by
      apply edgeCountIn_eq_zero_of_indep
      intro w₁ hw₁ w₂ hw₂ hnc
      have ht0 : (noncrossingGraph ctx.H ctx.c).degree ctx.t = 0 :=
        (ctx.base.hport_cdeg ctx.hmax ctx.ht_deg).2
      have hzero_t : ∀ r, ¬ (noncrossingGraph ctx.H ctx.c).Adj ctx.t r := fun r hadj => by
        have hpos : 1 ≤ (noncrossingGraph ctx.H ctx.c).degree ctx.t := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨r, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj⟩
        omega
      simp only [U3, Finset.mem_insert, Finset.mem_singleton] at hw₁ hw₂
      rcases hw₁ with h1 | h1 | h1
      · rw [h1] at hnc
        rcases hw₂ with h2 | h2 | h2
        · rw [h2] at hnc; exact (noncrossingGraph ctx.H ctx.c).loopless.irrefl _ hnc
        · rw [h2] at hnc; exact hzero_t ctx.c_mate ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
        · rw [h2] at hnc; exact hnot_cq hnc.1
      · rw [h1] at hnc; exact hzero_t w₂ hnc
      · rw [h1] at hnc
        rcases hw₂ with h2 | h2 | h2
        · rw [h2] at hnc; exact hnot_cq (ctx.H.symm.symm _ _ hnc.1)
        · rw [h2] at hnc; exact hzero_t q.1 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
        · rw [h2] at hnc; exact (noncrossingGraph ctx.H ctx.c).loopless.irrefl _ hnc
    have hloss_nn : 0 ≤ (∑ w ∈ U3, switchSlack ctx.H ctx.c w) -
        2 * (edgeCountIn (crossingGraph ctx.H ctx.c) U3 : ℤ) +
        2 * (edgeCountIn (noncrossingGraph ctx.H ctx.c) U3 : ℤ) :=
      isMaxCut_switchLoss_nonneg ctx.hmax U3
    have hloss0 : (∑ w ∈ U3, switchSlack ctx.H ctx.c w) -
        2 * (edgeCountIn (crossingGraph ctx.H ctx.c) U3 : ℤ) +
        2 * (edgeCountIn (noncrossingGraph ctx.H ctx.c) U3 : ℤ) = 0 := by
      rw [hsl3, hN3] at hloss_nn ⊢; omega
    let c' := switchCut ctx.c U3
    have hmax' : IsMaxCut ctx.H c' := isMaxCut_switchCut_of_loss_eq_zero ctx.hmax hloss0
    have hP_not : ctx.P ∉ U3 := by
      simp only [U3, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => ctx.hdistinct.2.2.1 (by simp [h]), ctx.htP.symm, fun h => q.2 (by simp [h])⟩
    have hQ_not : ctx.Q ∉ U3 := by
      simp only [U3, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => ctx.hdistinct.2.2.1 (by simp [h]), ctx.htQ.symm, fun h => q.2 (by simp [h])⟩
    have hu_not : ctx.u ∉ U3 := by
      simp only [U3, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => ctx.hdistinct.2.2.1 (by simp [h]),
        fun h => ctx.hdistinct.2.2.2.1 (by simp [h]), fun h => q.2 (by simp [h])⟩
    have hc_in : ctx.c_mate ∈ U3 := by simp [U3]
    have ht_in : ctx.t ∈ U3 := by simp [U3]
    have hu_cdeg3 : (crossingGraph ctx.H c').degree ctx.u = 3 := by
      have hsub : ({ctx.P, ctx.Q, ctx.c_mate} : Finset _) ⊆
          (crossingGraph ctx.H c').neighborFinset ctx.u := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rw [SimpleGraph.mem_neighborFinset]
        rcases hw with rfl | rfl | rfl
        · refine ⟨ctx.H.symm.symm _ _ ctx.hPu.1, ?_⟩
          simp only [c', switchCut, hu_not, hP_not, ↓reduceIte]; exact ctx.hPu.2.symm
        · refine ⟨ctx.huQ.1, ?_⟩
          simp only [c', switchCut, hu_not, hQ_not, ↓reduceIte]; exact ctx.huQ.2
        · refine ⟨ctx.huc.1, ?_⟩
          simp only [c', switchCut, hu_not, hc_in, ↓reduceIte]
          exact (bool_not_ne_of_eq ctx.huc.2.symm).symm
      have hcP : ctx.c_mate ≠ ctx.P := fun h => ctx.hdistinct.2.2.1 (by simp [h])
      have hcQ : ctx.c_mate ≠ ctx.Q := fun h => ctx.hdistinct.2.2.1 (by simp [h])
      have hcard3 : ({ctx.P, ctx.Q, ctx.c_mate} : Finset _).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hcQ.symm]
        · simp [ctx.hPQ, hcP.symm]
      have hge3 : 3 ≤ (crossingGraph ctx.H c').degree ctx.u := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact hcard3 ▸ Finset.card_le_card hsub
      have hsum := degree_crossing_add_noncrossing ctx.H c' ctx.u
      have hu3 : ctx.H.degree ctx.u = 3 := ctx.hu_deg
      omega
    obtain ⟨p', u', q', hpq', hp'2, _, hq'2, _, hu'c2, _, hp'u', hu'q'⟩ := ctx.base.huni c' hmax'
    have hcp'q' : c' p' = c' q' := bool_eq_of_ne_ne hp'u'.2 hu'q'.2.symm
    have hct_ne_P : c' ctx.t ≠ c' ctx.P := by
      simp only [c', switchCut, ht_in, hP_not, ↓reduceIte]
      rw [bool_not_eq_of_ne ht_white]; exact hcol.2.2.2.2.symm
    have hct_ne_Q : c' ctx.t ≠ c' ctx.Q := by
      simp only [c', switchCut, ht_in, hQ_not, ↓reduceIte]
      rw [bool_not_eq_of_ne ht_white, ← hcol.2.2.2.1]; exact hcol.2.2.2.2.symm
    have hPQ_common : (crossingGraph ctx.H c').Adj ctx.P u' →
        (crossingGraph ctx.H c').Adj u' ctx.Q → False := by
      intro hPu' hu'Q
      rcases (ctx.hAdj_P_iff u').mp hPu'.1 with rfl | rfl
      · change (crossingGraph ctx.H c').degree ctx.u = 2 at hu'c2; omega
      · rcases (ctx.hAdj_Q_iff ctx.a).mp (ctx.H.symm.symm _ _ hu'Q.1) with h1 | h2
        · exact ctx.ha_ne_u h1
        · exact ctx.hab h2
    rcases (ctx.hports_eq p').mp hp'2 with rfl | rfl | rfl <;>
      rcases (ctx.hports_eq q').mp hq'2 with rfl | rfl | rfl
    · exact hpq' rfl
    · exact hPQ_common hp'u' hu'q'
    · exact hct_ne_P hcp'q'.symm
    · exact hPQ_common ((crossingGraph ctx.H c').symm.symm _ _ hu'q')
        ((crossingGraph ctx.H c').symm.symm _ _ hp'u')
    · exact hpq' rfl
    · exact hct_ne_Q hcp'q'.symm
    · exact hct_ne_P hcp'q'
    · exact hct_ne_Q hcp'q'
    · exact hpq' rfl
  have hx_ne_c : x ≠ ctx.c_mateK := fun h => hnot_c x y h hxy hxt hty hy_Hdeg.2.1 hy_Hdeg.2.2
  have hy_ne_c : y ≠ ctx.c_mateK := fun h =>
    hnot_c y x h hxy.symm (ctx.J.symm.symm _ _ hty) (ctx.J.symm.symm _ _ hxt) hx_Hdeg.2.1 hx_Hdeg.2.2
  -- Step 3: Mates `m_x, m_y` and other crossing neighbors `w_x, w_y` of `x, y`.
  obtain ⟨m_x, hmx_nc⟩ : ∃ m_x, (noncrossingGraph ctx.H ctx.c).Adj x.1 m_x := by
    have hpos : 0 < ((noncrossingGraph ctx.H ctx.c).neighborFinset x.1).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
    obtain ⟨m, hm⟩ := Finset.card_pos.mp hpos
    exact ⟨m, (SimpleGraph.mem_neighborFinset _ _ _).mp hm⟩
  obtain ⟨m_y, hmy_nc⟩ : ∃ m_y, (noncrossingGraph ctx.H ctx.c).Adj y.1 m_y := by
    have hpos : 0 < ((noncrossingGraph ctx.H ctx.c).neighborFinset y.1).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
    obtain ⟨m, hm⟩ := Finset.card_pos.mp hpos
    exact ⟨m, (SimpleGraph.mem_neighborFinset _ _ _).mp hm⟩
  have hmx_ne_x : m_x ≠ x.1 := ((noncrossingGraph ctx.H ctx.c).ne_of_adj hmx_nc).symm
  have hmx_ne_y : m_x ≠ y.1 := fun h => hnot_Hxy (h ▸ hmx_nc.1)
  have hmy_ne_y : m_y ≠ y.1 := ((noncrossingGraph ctx.H ctx.c).ne_of_adj hmy_nc).symm
  have hmy_ne_x : m_y ≠ x.1 := fun h => hnot_Hxy (ctx.H.symm.symm _ _ (h ▸ hmy_nc.1))
  obtain ⟨w_x, hwx_ne_t, hxw⟩ : ∃ w : ctx.KVert, w ≠ ctx.tK ∧ ctx.J.Adj x w := by
    have hcard : ((ctx.J.neighborFinset x).erase ctx.tK).card = 1 := by
      rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr hxt),
        SimpleGraph.card_neighborFinset_eq_degree, hdx]
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < ((ctx.J.neighborFinset x).erase ctx.tK).card)
    rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw
    exact ⟨w, hw.1, hw.2⟩
  obtain ⟨w_y, hwy_ne_t, hyw⟩ : ∃ w : ctx.KVert, w ≠ ctx.tK ∧ ctx.J.Adj y w := by
    have hcard : ((ctx.J.neighborFinset y).erase ctx.tK).card = 1 := by
      rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr (ctx.J.symm.symm _ _ hty)),
        SimpleGraph.card_neighborFinset_eq_degree, hdy]
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < ((ctx.J.neighborFinset y).erase ctx.tK).card)
    rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw
    exact ⟨w, hw.1, hw.2⟩
  have hNx : ctx.J.neighborFinset x = {ctx.tK, w_x} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [SimpleGraph.mem_neighborFinset]
      rcases hw with rfl | rfl
      · exact hxt
      · exact hxw
    · rw [Finset.card_pair hwx_ne_t.symm, SimpleGraph.card_neighborFinset_eq_degree, hdx]
  have hNy : ctx.J.neighborFinset y = {ctx.tK, w_y} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [SimpleGraph.mem_neighborFinset]
      rcases hw with rfl | rfl
      · exact ctx.J.symm.symm _ _ hty
      · exact hyw
    · rw [Finset.card_pair hwy_ne_t.symm, SimpleGraph.card_neighborFinset_eq_degree, hdy]
  have hcwx : ctx.cK w_x ≠ ctx.c ctx.u := fun h => hxw.2 (hcx.trans h.symm)
  have hcwy : ctx.cK w_y ≠ ctx.c ctx.u := fun h => hyw.2 (hcy.trans h.symm)
  -- Both `w_x` and `w_y` are high (`J.degree = 3`, `H.degree = 3`, `ncdeg = 0`).
  have hwx_high : ctx.J.degree w_x = 3 ∧ ctx.H.degree w_x.1 = 3 ∧
      (crossingGraph ctx.H ctx.c).degree w_x.1 = 3 ∧
      (noncrossingGraph ctx.H ctx.c).degree w_x.1 = 0 := by
    have hwa : w_x ≠ ctx.aK := fun h => hcwx ((congrArg ctx.cK h).trans hcol.1)
    have hwb : w_x ≠ ctx.bK := fun h => hcwx ((congrArg ctx.cK h).trans hcol.2.1)
    have hH3 : ctx.H.degree w_x.1 = 3 := by
      rcases ctx.base.hdegH_two_or_three w_x.1 with h2 | h3
      · rcases (ctx.hports_eq w_x.1).mp h2 with hP | hQ | ht
        · exact (w_x.2 (by simp [hP])).elim
        · exact (w_x.2 (by simp [hQ])).elim
        · exact (hwx_ne_t (Subtype.ext ht)).elim
      · exact h3
    have hJ3 : ctx.J.degree w_x = 3 := by
      have hle := ctx.hJ_deg_le_three w_x; have hge := hminJ w_x
      by_contra hne3
      have hd2 : ctx.J.degree w_x = 2 := by omega
      have hc2 : (crossingGraph ctx.H ctx.c).degree w_x.1 = 2 := by
        have h := ctx.hJ_deg w_x; simp only [hwa, hwb, or_self, ↓reduceIte, Nat.sub_zero] at h; omega
      have hdtH : (crossingGraph ctx.H ctx.c).degree ctx.t = 2 :=
        (ctx.base.hport_cdeg ctx.hmax ctx.ht_deg).1
      exact maxCut_noleaf_no_four_path ctx.base.htfH ctx.base.hdegH_two_or_three
        ctx.base.hports_indep ctx.base.hnoleaf ctx.hmax
        (fun h => hwx_ne_t (Subtype.ext h))
        (fun h => hcwx ((congrArg ctx.cK (Subtype.ext h : w_x = y)).trans hcy))
        (fun h => hxy (Subtype.ext h))
        ((crossingGraph ctx.H ctx.c).symm.symm _ _ hxw) hxt hty
        hc2 hx_Hdeg.2.1 hdtH hy_Hdeg.2.1
    have hc3 : (crossingGraph ctx.H ctx.c).degree w_x.1 = 3 := by
      have h := ctx.hJ_deg w_x; simp only [hwa, hwb, or_self, ↓reduceIte, Nat.sub_zero] at h; omega
    have hsum := degree_crossing_add_noncrossing ctx.H ctx.c w_x.1
    exact ⟨hJ3, hH3, hc3, by omega⟩
  have hwy_high : ctx.J.degree w_y = 3 ∧ ctx.H.degree w_y.1 = 3 ∧
      (crossingGraph ctx.H ctx.c).degree w_y.1 = 3 ∧
      (noncrossingGraph ctx.H ctx.c).degree w_y.1 = 0 := by
    have hwa : w_y ≠ ctx.aK := fun h => hcwy ((congrArg ctx.cK h).trans hcol.1)
    have hwb : w_y ≠ ctx.bK := fun h => hcwy ((congrArg ctx.cK h).trans hcol.2.1)
    have hH3 : ctx.H.degree w_y.1 = 3 := by
      rcases ctx.base.hdegH_two_or_three w_y.1 with h2 | h3
      · rcases (ctx.hports_eq w_y.1).mp h2 with hP | hQ | ht
        · exact (w_y.2 (by simp [hP])).elim
        · exact (w_y.2 (by simp [hQ])).elim
        · exact (hwy_ne_t (Subtype.ext ht)).elim
      · exact h3
    have hJ3 : ctx.J.degree w_y = 3 := by
      have hle := ctx.hJ_deg_le_three w_y; have hge := hminJ w_y
      by_contra hne3
      have hd2 : ctx.J.degree w_y = 2 := by omega
      have hc2 : (crossingGraph ctx.H ctx.c).degree w_y.1 = 2 := by
        have h := ctx.hJ_deg w_y; simp only [hwa, hwb, or_self, ↓reduceIte, Nat.sub_zero] at h; omega
      have hdtH : (crossingGraph ctx.H ctx.c).degree ctx.t = 2 :=
        (ctx.base.hport_cdeg ctx.hmax ctx.ht_deg).1
      exact maxCut_noleaf_no_four_path ctx.base.htfH ctx.base.hdegH_two_or_three
        ctx.base.hports_indep ctx.base.hnoleaf ctx.hmax
        (fun h => hwy_ne_t (Subtype.ext h))
        (fun h => hcwy ((congrArg ctx.cK (Subtype.ext h : w_y = x)).trans hcx))
        (fun h => hxy.symm (Subtype.ext h))
        ((crossingGraph ctx.H ctx.c).symm.symm _ _ hyw)
        (ctx.J.symm.symm _ _ hty) (ctx.J.symm.symm _ _ hxt)
        hc2 hy_Hdeg.2.1 hdtH hx_Hdeg.2.1
    have hc3 : (crossingGraph ctx.H ctx.c).degree w_y.1 = 3 := by
      have h := ctx.hJ_deg w_y; simp only [hwa, hwb, or_self, ↓reduceIte, Nat.sub_zero] at h; omega
    have hsum := degree_crossing_add_noncrossing ctx.H ctx.c w_y.1
    exact ⟨hJ3, hH3, hc3, by omega⟩
  -- `w_x ≠ w_y` (else switching `{x, t, y, w_x}` gains 1 in `H`).
  have hwxy : w_x ≠ w_y := by
    intro hweq
    rw [← hweq] at hyw
    have hx_ne_t : x.1 ≠ ctx.t := fun h => hxt_ne (Subtype.ext h)
    have hx_ne_y : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
    have hx_ne_w : x.1 ≠ w_x.1 := fun h => hcwx (congrArg ctx.c h.symm |>.trans hcx)
    have ht_ne_y : ctx.t ≠ y.1 := fun h => hyt_ne (Subtype.ext h.symm)
    have ht_ne_w : ctx.t ≠ w_x.1 := fun h => hwx_ne_t (Subtype.ext h.symm)
    have hy_ne_w : y.1 ≠ w_x.1 := fun h => hcwx (congrArg ctx.c h.symm |>.trans hcy)
    let U4 : Finset {w : V | w ≠ v} := {x.1, ctx.t, y.1, w_x.1}
    have hsl4 : ∑ w ∈ U4, switchSlack ctx.H ctx.c w = 7 := by
      have h1 : switchSlack ctx.H ctx.c x.1 = 1 := by unfold switchSlack; omega
      have h2 : switchSlack ctx.H ctx.c ctx.t = 2 := by
        have ht1 : (crossingGraph ctx.H ctx.c).degree ctx.t = 2 :=
          (ctx.base.hport_cdeg ctx.hmax ctx.ht_deg).1
        have ht0 : (noncrossingGraph ctx.H ctx.c).degree ctx.t = 0 :=
          (ctx.base.hport_cdeg ctx.hmax ctx.ht_deg).2
        unfold switchSlack; omega
      have h3 : switchSlack ctx.H ctx.c y.1 = 1 := by unfold switchSlack; omega
      have h4 : switchSlack ctx.H ctx.c w_x.1 = 3 := by unfold switchSlack; omega
      dsimp [U4]
      rw [Finset.sum_insert (by simp [hx_ne_t, hx_ne_y, hx_ne_w]),
        Finset.sum_insert (by simp [ht_ne_y, ht_ne_w]), Finset.sum_pair hy_ne_w,
        h1, h2, h3, h4]
      rfl
    have hF4 : 4 ≤ edgeCountIn (crossingGraph ctx.H ctx.c) U4 := by
      have h2e := two_mul_edgeCountIn (crossingGraph ctx.H ctx.c) U4
      dsimp [U4] at h2e ⊢
      rw [Finset.sum_insert (by simp [hx_ne_t, hx_ne_y, hx_ne_w]),
        Finset.sum_insert (by simp [ht_ne_y, ht_ne_w]), Finset.sum_pair hy_ne_w] at h2e
      have c1 := card_inter_ge_two (U := U4) (M := crossingGraph ctx.H ctx.c) ht_ne_w
        (show (crossingGraph ctx.H ctx.c).Adj x.1 ctx.t from hxt)
        (show (crossingGraph ctx.H ctx.c).Adj x.1 w_x.1 from hxw) (by simp [U4]) (by simp [U4])
      have c2 := card_inter_ge_two (U := U4) (M := crossingGraph ctx.H ctx.c) hx_ne_y
        (show (crossingGraph ctx.H ctx.c).Adj ctx.t x.1 from (crossingGraph ctx.H ctx.c).symm.symm _ _ hxt)
        (show (crossingGraph ctx.H ctx.c).Adj ctx.t y.1 from hty) (by simp [U4]) (by simp [U4])
      have c3 := card_inter_ge_two (U := U4) (M := crossingGraph ctx.H ctx.c) ht_ne_w
        (show (crossingGraph ctx.H ctx.c).Adj y.1 ctx.t from (crossingGraph ctx.H ctx.c).symm.symm _ _ hty)
        (show (crossingGraph ctx.H ctx.c).Adj y.1 w_x.1 from hyw) (by simp [U4]) (by simp [U4])
      have c4 := card_inter_ge_two (U := U4) (M := crossingGraph ctx.H ctx.c) hx_ne_y
        (show (crossingGraph ctx.H ctx.c).Adj w_x.1 x.1 from (crossingGraph ctx.H ctx.c).symm.symm _ _ hxw)
        (show (crossingGraph ctx.H ctx.c).Adj w_x.1 y.1 from (crossingGraph ctx.H ctx.c).symm.symm _ _ hyw)
        (by simp [U4]) (by simp [U4])
      dsimp [U4] at c1 c2 c3 c4
      omega
    have hN4 : edgeCountIn (noncrossingGraph ctx.H ctx.c) U4 = 0 := by
      apply edgeCountIn_eq_zero_of_indep
      intro w₁ hw₁ w₂ hw₂ hnc
      have hzero : ∀ s : {r : V | r ≠ v}, (noncrossingGraph ctx.H ctx.c).degree s = 0 →
          ∀ r, ¬ (noncrossingGraph ctx.H ctx.c).Adj s r := fun s hs r hadj => by
        have hpos : 1 ≤ (noncrossingGraph ctx.H ctx.c).degree s := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨r, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj⟩
        omega
      have ht0 : (noncrossingGraph ctx.H ctx.c).degree ctx.t = 0 :=
        (ctx.base.hport_cdeg ctx.hmax ctx.ht_deg).2
      simp only [U4, Finset.mem_insert, Finset.mem_singleton] at hw₁ hw₂
      rcases hw₁ with h1 | h1 | h1 | h1
      · rw [h1] at hnc
        rcases hw₂ with h2 | h2 | h2 | h2
        · rw [h2] at hnc; exact (noncrossingGraph ctx.H ctx.c).loopless.irrefl _ hnc
        · rw [h2] at hnc; exact hzero ctx.t ht0 x.1 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
        · rw [h2] at hnc; exact hnot_Hxy hnc.1
        · rw [h2] at hnc; exact hzero w_x.1 hwx_high.2.2.2 x.1 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
      · rw [h1] at hnc; exact hzero ctx.t ht0 w₂ hnc
      · rw [h1] at hnc
        rcases hw₂ with h2 | h2 | h2 | h2
        · rw [h2] at hnc; exact hnot_Hxy (ctx.H.symm.symm _ _ hnc.1)
        · rw [h2] at hnc; exact hzero ctx.t ht0 y.1 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
        · rw [h2] at hnc; exact (noncrossingGraph ctx.H ctx.c).loopless.irrefl _ hnc
        · rw [h2] at hnc; exact hzero w_x.1 hwx_high.2.2.2 y.1 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
      · rw [h1] at hnc; exact hzero w_x.1 hwx_high.2.2.2 w₂ hnc
    have hloss_nn : 0 ≤ (∑ w ∈ U4, switchSlack ctx.H ctx.c w) -
        2 * (edgeCountIn (crossingGraph ctx.H ctx.c) U4 : ℤ) +
        2 * (edgeCountIn (noncrossingGraph ctx.H ctx.c) U4 : ℤ) :=
      isMaxCut_switchLoss_nonneg ctx.hmax U4
    rw [hsl4, hN4] at hloss_nn
    omega
  -- Step 4: Analyze `C_xy := N_J(w_x) ∩ N_J(w_y)` and dispatch to Branch A, Branch B, or Quotient!
  let C_xy : Finset ctx.KVert := ctx.J.neighborFinset w_x ∩ ctx.J.neighborFinset w_y
  have hC_props : ∀ r ∈ C_xy,
      ctx.cK r = ctx.c ctx.u ∧ r ≠ x ∧ r ≠ y ∧ r.1 ≠ m_x ∧ r.1 ≠ m_y ∧
      r ≠ ctx.aK ∧ r ≠ ctx.bK ∧ r ≠ ctx.c_mateK ∧
      ctx.J.degree r = 3 ∧ ctx.H.degree r.1 = 3 ∧
      (crossingGraph ctx.H ctx.c).degree r.1 = 3 ∧
      (noncrossingGraph ctx.H ctx.c).degree r.1 = 0 := by
    intro r hr
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hr
    exact endportDistinct_case2_1_C_props ctx ht_white hxy hxt hty hdx hdy
      hxa hxb hya hyb hx_ne_c hy_ne_c hx_Hdeg hy_Hdeg hnot_Hxy hmx_nc hmy_nc
      hxw hyw hwx_ne_t hwy_ne_t hwxy hNx hNy hwx_high hwy_high hr.1 hr.2
  have hC_card_le2 : C_xy.card ≤ 2 := by
    have hsub : C_xy ⊆ (ctx.J.neighborFinset w_x).erase x := by
      intro r hr
      exact Finset.mem_erase.mpr ⟨(hC_props r hr).2.1, (Finset.mem_inter.mp hr).1⟩
    have hc : ((ctx.J.neighborFinset w_x).erase x).card = 2 := by
      rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr (ctx.J.symm.symm _ _ hxw)),
        SimpleGraph.card_neighborFinset_eq_degree, hwx_high.1]
    exact hc ▸ Finset.card_le_card hsub
  by_cases hC2 : C_xy.card = 2
  · obtain ⟨r₁, r₂, hr12, hCeq⟩ := Finset.card_eq_two.mp hC2
    have hr1_mem : r₁ ∈ C_xy := hCeq ▸ Finset.mem_insert_self _ _
    have hr2_mem : r₂ ∈ C_xy := hCeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    exact endportDistinct_case2_1_branchA ctx hHY ht_white hxy hr12 hxt hty hNtH
      hxa hxb hya hyb hx_ne_c hy_ne_c hx_Hdeg hy_Hdeg hnot_Hxy hmx_nc hmy_nc
      hmx_ne_x hmx_ne_y hmy_ne_x hmy_ne_y hxw hyw hwx_ne_t hwy_ne_t hwxy hwx_high hwy_high
      ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hr1_mem).1)
      ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hr1_mem).2)
      ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hr2_mem).1)
      ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hr2_mem).2)
      (hC_props r₁ hr1_mem) (hC_props r₂ hr2_mem)
  · have hC_le1 : C_xy.card ≤ 1 := by omega
    by_cases hlow_wr : ∃ r ∈ C_xy, ∃ w_r : ctx.KVert,
        ctx.J.Adj r w_r ∧ w_r ≠ w_x ∧ w_r ≠ w_y ∧ ctx.J.degree w_r = 2
    · obtain ⟨r, hr_mem, w_r, hrwr, hwr_wx, hwr_wy, hdwr2⟩ := hlow_wr
      exact endportDistinct_case2_1_branchB ctx hHY ht_white hxy hxt hty hNt hNtH
        hxa hxb hya hyb hx_ne_c hy_ne_c hx_Hdeg hy_Hdeg hnot_Hxy hmx_nc hmy_nc
        hmx_ne_x hmx_ne_y hmy_ne_x hmy_ne_y hxw hyw hwx_ne_t hwy_ne_t hwxy hwx_high hwy_high
        ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hr_mem).1)
        ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hr_mem).2)
        (hC_props r hr_mem) hrwr hwr_wx hwr_wy hdwr2
    · push Not at hlow_wr
      apply endportDistinct_case2_1_quotient ctx hHY ht_white hxy hxt hty hdx hdy
        hx_ne_c hy_ne_c hxw hyw hwx_ne_t hwy_ne_t hwxy hwx_high.1 hwy_high.1 hNx hNt hNy
      · intro r h1 h2
        have hr : r ∈ C_xy := Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h1, (SimpleGraph.mem_neighborFinset _ _ _).mpr h2⟩
        exact ⟨(hC_props r hr).2.2.2.2.2.2.2.2.1, (hC_props r hr).2.2.2.2.2.2.2.1⟩
      · refine ⟨hC_le1, fun r h1 h2 w hrw hw1 hw2 => ?_⟩
        have hr : r ∈ C_xy := Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h1, (SimpleGraph.mem_neighborFinset _ _ _).mpr h2⟩
        have hne2 := hlow_wr r hr w hrw hw1 hw2
        have hge2 := hminJ w
        have hle3 := ctx.hJ_deg_le_three w
        omega

end Cases
