import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false

open scoped BigOperators

namespace LineGraphRandic

/-- The line graph `L(F)` of a simple graph `F`: its vertices are the edges of `F`,
and two distinct edges are adjacent iff they share a common endpoint in `F`. -/
def lineGraph {V : Type*} (F : SimpleGraph V) : SimpleGraph F.edgeSet where
  Adj e₁ e₂ := e₁ ≠ e₂ ∧ ∃ v : V, v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V)
  symm := ⟨fun _ _ h => ⟨h.1.symm, let ⟨v, hv₁, hv₂⟩ := h.2; ⟨v, hv₂, hv₁⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance instDecidableRelLineGraphAdj {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) : DecidableRel (lineGraph F).Adj := by
  intro e₁ e₂
  unfold lineGraph
  dsimp only
  infer_instance

/-- The Randić index of a finite simple graph `X`:
`R(X) = ∑_{uv ∈ E(X)} 1 / √(d_X(u) * d_X(v))`. -/
noncomputable def randicIndex {W : Type*} [Fintype W] [DecidableEq W]
    (X : SimpleGraph W) [DecidableRel X.Adj] : ℝ :=
  ∑ e ∈ X.edgeFinset,
    Sym2.lift
      ⟨fun u v => (1 : ℝ) / Real.sqrt ((X.degree u : ℝ) * (X.degree v : ℝ)),
       fun u v => by ring_nf⟩ e

/-- The path graph `P_3` on 3 vertices (`0 - 1 - 2`), having 2 edges. -/
def P3 : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact absurd h (by decide)⟩

instance : DecidableRel P3.Adj := fun u v => by
  unfold P3
  dsimp only
  infer_instance

theorem check_P3 :
    P3.Connected ∧ P3.edgeFinset.card = 2 ∧ randicIndex (lineGraph P3) = 1 := by
  have hconn : P3.Connected := by
    refine ⟨fun u v => ?_⟩
    fin_cases u <;> fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (by simp [P3])
    · exact (SimpleGraph.Adj.reachable (by simp [P3] : P3.Adj 0 1)).trans
        (SimpleGraph.Adj.reachable (by simp [P3] : P3.Adj 1 2))
    · exact SimpleGraph.Adj.reachable (by simp [P3])
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (by simp [P3])
    · exact (SimpleGraph.Adj.reachable (by simp [P3] : P3.Adj 2 1)).trans
        (SimpleGraph.Adj.reachable (by simp [P3] : P3.Adj 1 0))
    · exact SimpleGraph.Adj.reachable (by simp [P3])
    · exact SimpleGraph.Reachable.refl _
  have hcard : P3.edgeFinset.card = 2 := by decide
  have hR : randicIndex (lineGraph P3) = 1 := by
    unfold randicIndex
    let e1 : P3.edgeSet := ⟨s(0, 1), by simp [P3]⟩
    let e2 : P3.edgeSet := ⟨s(1, 2), by simp [P3]⟩
    have hE : (lineGraph P3).edgeFinset = {s(e1, e2)} := by decide
    rw [hE, Finset.sum_singleton]
    have hd1 : (lineGraph P3).degree e1 = 1 := by decide
    have hd2 : (lineGraph P3).degree e2 = 1 := by decide
    simp [hd1, hd2]
  exact ⟨hconn, hcard, hR⟩

end LineGraphRandic

#check (show Prop from
  ¬ (∀ (V : Type) [Fintype V] [DecidableEq V] (F : SimpleGraph V) [DecidableRel F.Adj],
      F.Connected → 2 ≤ F.edgeFinset.card →
      (F.edgeFinset.card : ℝ) / 4 < LineGraphRandic.randicIndex (LineGraphRandic.lineGraph F)))

/-! ## Disproof of Problem 3.5 (second question) via the family `F(s, k, p)` -/

namespace LineGraphRandicProof

open LineGraphRandic

/-- Double-counting identity expressing `2 * randicIndex X` as a sum over ordered adjacent pairs. -/
lemma two_mul_randicIndex {W : Type*} [Fintype W] [DecidableEq W]
    (X : SimpleGraph W) [DecidableRel X.Adj] :
    2 * randicIndex X =
      ∑ u : W, ∑ v ∈ X.neighborFinset u,
        (1 : ℝ) / Real.sqrt ((X.degree u : ℝ) * (X.degree v : ℝ)) := by
  let f : W → W → ℝ := fun u v =>
    (1 : ℝ) / Real.sqrt ((X.degree u : ℝ) * (X.degree v : ℝ))
  have hsymm : ∀ u v, f u v = f v u := fun u v => by simp [f, mul_comm]
  let S : Finset (W × W) := Finset.univ.filter (fun p : W × W => X.Adj p.1 p.2)
  have hS_eq : ∑ p ∈ S, f p.1 p.2 = ∑ u : W, ∑ v ∈ X.neighborFinset u, f u v := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext v
    simp [SimpleGraph.mem_neighborFinset]
  rw [← hS_eq]
  have hmaps : ∀ p ∈ S, s(p.1, p.2) ∈ X.edgeFinset := by
    intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simpa [SimpleGraph.mem_edgeFinset] using hp
  have hfib := Finset.sum_fiberwise_of_maps_to hmaps (fun p : W × W => f p.1 p.2)
  rw [← hfib]
  unfold randicIndex
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : X.Adj u v := by simpa [SimpleGraph.mem_edgeFinset] using he
    have hne : u ≠ v := X.ne_of_adj hadj
    have hpair : (S.filter fun p => s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
      ext ⟨a, b⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq, Sym2.eq, Sym2.rel_iff', Prod.swap_prod_mk]
      constructor
      · intro ⟨_, h⟩
        exact h
      · intro h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hadj, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨hadj.symm, Or.inr ⟨rfl, rfl⟩⟩
    rw [hpair, Finset.sum_pair]
    · simp only [Sym2.lift_mk]
      have hvu : f v u = f u v := hsymm v u
      rw [hvu]
      ring
    · intro h
      exact hne (congrArg Prod.fst h)

/-- Vertex type of the counterexample graph `F(s, k, p)`:
`W` has `s` hubs, `V` has `k` middle vertices, and each `v ∈ V` has `p` paths `v - a - b`. -/
abbrev CounterV (s k p : ℕ) : Type :=
  Fin s ⊕ Fin k ⊕ (Fin k × Fin p) ⊕ (Fin k × Fin p)

def mkW {s k p : ℕ} (j : Fin s) : CounterV s k p := Sum.inl j
def mkV {s k p : ℕ} (i : Fin k) : CounterV s k p := Sum.inr (Sum.inl i)
def mkA {s k p : ℕ} (i : Fin k) (t : Fin p) : CounterV s k p := Sum.inr (Sum.inr (Sum.inl (i, t)))
def mkB {s k p : ℕ} (i : Fin k) (t : Fin p) : CounterV s k p := Sum.inr (Sum.inr (Sum.inr (i, t)))

/-- Adjacency predicate for `F(s, k, p)`. -/
def counterAdj {s k p : ℕ} : CounterV s k p → CounterV s k p → Prop
  | Sum.inl _, Sum.inr (Sum.inl _) => True
  | Sum.inr (Sum.inl _), Sum.inl _ => True
  | Sum.inr (Sum.inl i), Sum.inr (Sum.inr (Sum.inl (i', _))) => i = i'
  | Sum.inr (Sum.inr (Sum.inl (i', _))), Sum.inr (Sum.inl i) => i = i'
  | Sum.inr (Sum.inr (Sum.inl (i, t))), Sum.inr (Sum.inr (Sum.inr (i', t'))) => i = i' ∧ t = t'
  | Sum.inr (Sum.inr (Sum.inr (i', t'))), Sum.inr (Sum.inr (Sum.inl (i, t))) => i = i' ∧ t = t'
  | _, _ => False

instance instDecidableRelCounterAdj {s k p : ℕ} : DecidableRel (@counterAdj s k p) := by
  intro x y
  rcases x with j | i | ⟨i, t⟩ | ⟨i, t⟩ <;>
    rcases y with j' | i' | ⟨i', t'⟩ | ⟨i', t'⟩ <;>
    unfold counterAdj <;> infer_instance

/-- The simple graph `F(s, k, p)`: `K_{s, k}` with `p` pendant paths of length `2`
attached to every vertex on the `k`-side. -/
def counterGraph (s k p : ℕ) : SimpleGraph (CounterV s k p) where
  Adj := counterAdj
  symm := ⟨by
    intro x y h
    rcases x with j | i | ⟨i, t⟩ | ⟨i, t⟩ <;>
      rcases y with j' | i' | ⟨i', t'⟩ | ⟨i', t'⟩ <;>
      exact h⟩
  loopless := ⟨by
    intro x h
    rcases x with j | i | ⟨i, t⟩ | ⟨i, t⟩ <;> exact h⟩

instance instDecidableRelCounterGraphAdj {s k p : ℕ} : DecidableRel (counterGraph s k p).Adj :=
  instDecidableRelCounterAdj

instance instDecidableEqCounterEdgeSet {s k p : ℕ} : DecidableEq (counterGraph s k p).edgeSet :=
  Subtype.instDecidableEq

instance instDecidableRelLineGraphCounterAdj {s k p : ℕ} :
    DecidableRel (lineGraph (counterGraph s k p)).Adj :=
  instDecidableRelLineGraphAdj (counterGraph s k p)

lemma counterGraph_connected {s k p : ℕ} (hs : 0 < s) (hk : 0 < k) :
    (counterGraph s k p).Connected := by
  let w0 : CounterV s k p := mkW ⟨0, hs⟩
  let v0 : CounterV s k p := mkV ⟨0, hk⟩
  have : Nonempty (CounterV s k p) := ⟨w0⟩
  have reach_from_w0 : ∀ x : CounterV s k p, (counterGraph s k p).Reachable w0 x := by
    intro x
    rcases x with j | i | ⟨i, t⟩ | ⟨i, t⟩
    · exact (SimpleGraph.Adj.reachable (show (counterGraph s k p).Adj w0 v0 from trivial)).trans
        (SimpleGraph.Adj.reachable (show (counterGraph s k p).Adj v0 (mkW j) from trivial))
    · exact SimpleGraph.Adj.reachable (show (counterGraph s k p).Adj w0 (mkV i) from trivial)
    · exact (SimpleGraph.Adj.reachable (show (counterGraph s k p).Adj w0 (mkV i) from trivial)).trans
        (SimpleGraph.Adj.reachable (show (counterGraph s k p).Adj (mkV i) (mkA i t) from rfl))
    · exact ((SimpleGraph.Adj.reachable (show (counterGraph s k p).Adj w0 (mkV i) from trivial)).trans
        (SimpleGraph.Adj.reachable (show (counterGraph s k p).Adj (mkV i) (mkA i t) from rfl))).trans
        (SimpleGraph.Adj.reachable (show (counterGraph s k p).Adj (mkA i t) (mkB i t) from ⟨rfl, rfl⟩))
  refine ⟨fun u v => (reach_from_w0 u).symm.trans (reach_from_w0 v)⟩

/-- Index type for the `k * (s + 2p)` edges of `F(s, k, p)`. -/
abbrev CounterE (s k p : ℕ) : Type :=
  (Fin s × Fin k) ⊕ (Fin k × Fin p) ⊕ (Fin k × Fin p)

def eWV {s k p : ℕ} (j : Fin s) (i : Fin k) : (counterGraph s k p).edgeSet :=
  ⟨s(mkW j, mkV i), trivial⟩

def eVA {s k p : ℕ} (i : Fin k) (t : Fin p) : (counterGraph s k p).edgeSet :=
  ⟨s(mkV i, mkA i t), rfl⟩

def eAB {s k p : ℕ} (i : Fin k) (t : Fin p) : (counterGraph s k p).edgeSet :=
  ⟨s(mkA i t, mkB i t), ⟨rfl, rfl⟩⟩

def edgeMap {s k p : ℕ} : CounterE s k p → (counterGraph s k p).edgeSet
  | Sum.inl (j, i) => eWV j i
  | Sum.inr (Sum.inl (i, t)) => eVA i t
  | Sum.inr (Sum.inr (i, t)) => eAB i t

lemma edgeMap_bijective (s k p : ℕ) : Function.Bijective (@edgeMap s k p) := by
  constructor
  · intro x y h
    have hv : (edgeMap x : Sym2 (CounterV s k p)) = (edgeMap y : Sym2 (CounterV s k p)) :=
      congrArg Subtype.val h
    rcases x with ⟨j, i⟩ | ⟨i, t⟩ | ⟨i, t⟩ <;>
      rcases y with ⟨j', i'⟩ | ⟨i', t'⟩ | ⟨i', t'⟩ <;>
      simp [edgeMap, eWV, eVA, eAB, mkW, mkV, mkA, mkB] at hv ⊢
    · exact hv
    · exact hv
    · exact hv
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ x y =>
      rcases x with j | i | ⟨i, t⟩ | ⟨i, t⟩ <;>
        rcases y with j' | i' | ⟨i', t'⟩ | ⟨i', t'⟩ <;>
        try exact False.elim he
      · exact ⟨Sum.inl (j, i'), Subtype.ext rfl⟩
      · exact ⟨Sum.inl (j', i), Subtype.ext Sym2.eq_swap⟩
      · cases he
        exact ⟨Sum.inr (Sum.inl (i, t')), Subtype.ext rfl⟩
      · cases he
        exact ⟨Sum.inr (Sum.inl (i, t)), Subtype.ext Sym2.eq_swap⟩
      · rcases he with ⟨rfl, rfl⟩
        exact ⟨Sum.inr (Sum.inr (i, t)), Subtype.ext rfl⟩
      · rcases he with ⟨rfl, rfl⟩
        exact ⟨Sum.inr (Sum.inr (i', t')), Subtype.ext Sym2.eq_swap⟩

noncomputable def edgeEquiv (s k p : ℕ) : CounterE s k p ≃ (counterGraph s k p).edgeSet :=
  Equiv.ofBijective edgeMap (edgeMap_bijective s k p)

lemma counterGraph_edgeFinset_card (s k p : ℕ) :
    (counterGraph s k p).edgeFinset.card = k * (s + 2 * p) := by
  have h1 : (counterGraph s k p).edgeFinset.card = Fintype.card (counterGraph s k p).edgeSet := by
    rw [SimpleGraph.edgeFinset, Set.toFinset_card]
  rw [h1, ← Fintype.card_congr (edgeEquiv s k p)]
  simp only [CounterE, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-! ### Adjacency and neighborhoods in `L(F(s, k, p))` -/

lemma eWV_inj {s k p : ℕ} {j₁ j₂ : Fin s} {i₁ i₂ : Fin k}
    (h : eWV (p := p) j₁ i₁ = eWV j₂ i₂) : j₁ = j₂ ∧ i₁ = i₂ := by
  have hv := congrArg Subtype.val h
  simp [eWV, mkW, mkV] at hv
  exact hv

lemma eVA_inj {s k p : ℕ} {i₁ i₂ : Fin k} {t₁ t₂ : Fin p}
    (h : eVA (s := s) i₁ t₁ = eVA i₂ t₂) : i₁ = i₂ ∧ t₁ = t₂ := by
  have hv := congrArg Subtype.val h
  simp [eVA, mkV, mkA] at hv
  exact hv

lemma eWV_ne_eVA {s k p : ℕ} (j : Fin s) (i₁ i₂ : Fin k) (t : Fin p) :
    eWV j i₁ ≠ eVA i₂ t := by
  intro h
  have hv := congrArg Subtype.val h
  simp [eWV, eVA, mkW, mkV, mkA] at hv

lemma eWV_ne_eAB {s k p : ℕ} (j : Fin s) (i₁ i₂ : Fin k) (t : Fin p) :
    eWV j i₁ ≠ eAB i₂ t := by
  intro h
  have hv := congrArg Subtype.val h
  simp [eWV, eAB, mkW, mkV, mkA, mkB] at hv

lemma eVA_ne_eAB {s k p : ℕ} (i₁ i₂ : Fin k) (t₁ t₂ : Fin p) :
    eVA (s := s) i₁ t₁ ≠ eAB i₂ t₂ := by
  intro h
  have hv := congrArg Subtype.val h
  simp [eVA, eAB, mkV, mkA, mkB] at hv

lemma neighborFinset_eWV {s k p : ℕ} (j : Fin s) (i : Fin k) :
    (lineGraph (counterGraph s k p)).neighborFinset (eWV j i) =
      ((Finset.univ.erase i).image (fun i' => eWV j i') ∪
        (Finset.univ.erase j).image (fun j' => eWV j' i)) ∪
        Finset.univ.image (fun t => eVA i t) := by
  ext e
  rcases (edgeMap_bijective s k p).2 e with ⟨x, rfl⟩
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_image,
    Finset.mem_erase, Finset.mem_univ, and_true, true_and]
  rcases x with ⟨j', i'⟩ | ⟨i', t'⟩ | ⟨i', t'⟩
  · -- e = eWV j' i'
    simp only [edgeMap, lineGraph]
    constructor
    · rintro ⟨hne, v, hv1, hv2⟩
      simp only [eWV, mkW, mkV, Sym2.mem_iff] at hv1 hv2
      rcases hv1 with rfl | rfl <;> rcases hv2 with h | h
      · cases h
        left; left
        refine ⟨i', ?_, rfl⟩
        intro hi; subst hi; exact hne rfl
      · cases h
      · cases h
      · cases h
        left; right
        refine ⟨j', ?_, rfl⟩
        intro hj; subst hj; exact hne rfl
    · rintro ((⟨i'', hi', h⟩ | ⟨j'', hj', h⟩) | ⟨t, h⟩)
      · rcases eWV_inj h with ⟨rfl, rfl⟩
        refine ⟨fun heq => hi' (eWV_inj heq).2.symm, mkW j, by simp [eWV, mkW], by simp [eWV, mkW]⟩
      · rcases eWV_inj h with ⟨rfl, rfl⟩
        refine ⟨fun heq => hj' (eWV_inj heq).1.symm, mkV i, by simp [eWV, mkV], by simp [eWV, mkV]⟩
      · exact absurd h.symm (eWV_ne_eVA j' i' i t)
  · -- e = eVA i' t'
    simp only [edgeMap, lineGraph]
    constructor
    · rintro ⟨_, v, hv1, hv2⟩
      simp only [eWV, eVA, mkW, mkV, mkA, Sym2.mem_iff] at hv1 hv2
      rcases hv1 with rfl | rfl <;> rcases hv2 with h | h <;> try cases h
      right
      exact ⟨t', rfl⟩
    · rintro ((⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨t, h⟩)
      · exact absurd h (eWV_ne_eVA j _ i' t')
      · exact absurd h (eWV_ne_eVA _ i i' t')
      · rcases eVA_inj h with ⟨rfl, rfl⟩
        refine ⟨eWV_ne_eVA j i i t, mkV i, by simp [eWV, mkV], by simp [eVA, mkV]⟩
  · -- e = eAB i' t'
    simp only [edgeMap, lineGraph]
    constructor
    · rintro ⟨_, v, hv1, hv2⟩
      simp only [eWV, eAB, mkW, mkV, mkA, mkB, Sym2.mem_iff] at hv1 hv2
      rcases hv1 with rfl | rfl <;> rcases hv2 with h | h <;> cases h
    · rintro ((⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨t, h⟩)
      · exact absurd h (eWV_ne_eAB j _ i' t')
      · exact absurd h (eWV_ne_eAB _ i i' t')
      · exact absurd h (eVA_ne_eAB i i' t t')

lemma neighborFinset_eVA {s k p : ℕ} (i : Fin k) (t : Fin p) :
    (lineGraph (counterGraph s k p)).neighborFinset (eVA i t) =
      (Finset.univ.image (fun j => eWV j i) ∪
        (Finset.univ.erase t).image (fun t' => eVA i t')) ∪
        {eAB i t} := by
  ext e
  rcases (edgeMap_bijective s k p).2 e with ⟨x, rfl⟩
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_image,
    Finset.mem_erase, Finset.mem_univ, Finset.mem_singleton, and_true, true_and]
  rcases x with ⟨j', i'⟩ | ⟨i', t'⟩ | ⟨i', t'⟩
  · -- e = eWV j' i'
    simp only [edgeMap, lineGraph]
    constructor
    · rintro ⟨_, v, hv1, hv2⟩
      simp only [eVA, eWV, mkW, mkV, mkA, Sym2.mem_iff] at hv1 hv2
      rcases hv1 with rfl | rfl <;> rcases hv2 with h | h <;> try cases h
      left; left
      exact ⟨j', rfl⟩
    · rintro ((⟨j, h⟩ | ⟨_, _, h⟩) | h)
      · rcases eWV_inj h with ⟨rfl, rfl⟩
        refine ⟨(eWV_ne_eVA j i i t).symm, mkV i, by simp [eVA, mkV], by simp [eWV, mkV]⟩
      · exact absurd h.symm (eWV_ne_eVA j' i' i _)
      · exact absurd h (eWV_ne_eAB j' i' i t)
  · -- e = eVA i' t'
    simp only [edgeMap, lineGraph]
    constructor
    · rintro ⟨hne, v, hv1, hv2⟩
      simp only [eVA, mkV, mkA, Sym2.mem_iff] at hv1 hv2
      rcases hv1 with rfl | rfl <;> rcases hv2 with h | h <;> try cases h
      · left; right
        refine ⟨t', ?_, rfl⟩
        intro ht; subst ht; exact hne rfl
      · exact absurd rfl hne
    · rintro ((⟨j, h⟩ | ⟨t'', ht', h⟩) | h)
      · exact absurd h (eWV_ne_eVA j i i' t')
      · rcases eVA_inj h with ⟨rfl, rfl⟩
        refine ⟨fun heq => ht' (eVA_inj heq).2.symm, mkV i, by simp [eVA, mkV], by simp [eVA, mkV]⟩
      · exact absurd h (eVA_ne_eAB i' i t' t)
  · -- e = eAB i' t'
    simp only [edgeMap, lineGraph]
    constructor
    · rintro ⟨_, v, hv1, hv2⟩
      simp only [eVA, eAB, mkV, mkA, mkB, Sym2.mem_iff] at hv1 hv2
      rcases hv1 with rfl | rfl <;> rcases hv2 with h | h <;> try cases h
      right; rfl
    · rintro ((⟨j, h⟩ | ⟨_, _, h⟩) | h)
      · exact absurd h (eWV_ne_eAB j i i' t')
      · exact absurd h (eVA_ne_eAB i i' _ t')
      · have hv := congrArg Subtype.val h
        simp [eAB, mkA, mkB] at hv
        rcases hv with ⟨rfl, rfl⟩
        refine ⟨eVA_ne_eAB i' i' t' t', mkA i' t', by simp [eVA, mkA], by simp [eAB, mkA]⟩

lemma neighborFinset_eAB {s k p : ℕ} (i : Fin k) (t : Fin p) :
    (lineGraph (counterGraph s k p)).neighborFinset (eAB i t) = {eVA i t} := by
  ext e
  rcases (edgeMap_bijective s k p).2 e with ⟨x, rfl⟩
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
  rcases x with ⟨j', i'⟩ | ⟨i', t'⟩ | ⟨i', t'⟩
  · simp only [edgeMap, lineGraph]
    constructor
    · rintro ⟨_, v, hv1, hv2⟩
      simp only [eAB, eWV, mkW, mkV, mkA, mkB, Sym2.mem_iff] at hv1 hv2
      rcases hv1 with rfl | rfl <;> rcases hv2 with h | h <;> cases h
    · intro h; exact absurd h (eWV_ne_eVA j' i' i t)
  · simp only [edgeMap, lineGraph]
    constructor
    · rintro ⟨_, v, hv1, hv2⟩
      simp only [eAB, eVA, mkV, mkA, mkB, Sym2.mem_iff] at hv1 hv2
      rcases hv1 with rfl | rfl <;> rcases hv2 with h | h <;> try cases h
      rfl
    · intro h
      rcases eVA_inj h with ⟨rfl, rfl⟩
      exact ⟨(eVA_ne_eAB i' i' t' t').symm, mkA i' t', by simp [eAB, mkA], by simp [eVA, mkA]⟩
  · simp only [edgeMap, lineGraph]
    constructor
    · rintro ⟨hne, v, hv1, hv2⟩
      simp only [eAB, mkA, mkB, Sym2.mem_iff] at hv1 hv2
      rcases hv1 with rfl | rfl <;> rcases hv2 with h | h <;> try cases h
      · exact absurd rfl hne
      · exact absurd rfl hne
    · intro h; exact absurd h.symm (eVA_ne_eAB i i' t t')

lemma disj_eWV_12 {s k p : ℕ} (j : Fin s) (i : Fin k) :
    Disjoint ((Finset.univ.erase i).image (fun i' => eWV (p := p) j i'))
      ((Finset.univ.erase j).image (fun j' => eWV (p := p) j' i)) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  rcases Finset.mem_image.mp he1 with ⟨i', hi', rfl⟩
  rcases Finset.mem_image.mp he2 with ⟨j', hj', h⟩
  rcases eWV_inj h with ⟨rfl, rfl⟩
  exact (Finset.mem_erase.mp hi').1 rfl

lemma disj_eWV_12_3 {s k p : ℕ} (j : Fin s) (i : Fin k) :
    Disjoint ((Finset.univ.erase i).image (fun i' => eWV (p := p) j i') ∪
        (Finset.univ.erase j).image (fun j' => eWV (p := p) j' i))
      (Finset.univ.image (fun t => eVA (s := s) i t)) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  rcases Finset.mem_image.mp he2 with ⟨t, _, rfl⟩
  rcases Finset.mem_union.mp he1 with h1 | h2
  · rcases Finset.mem_image.mp h1 with ⟨i', _, h⟩
    exact eWV_ne_eVA j i' i t h
  · rcases Finset.mem_image.mp h2 with ⟨j', _, h⟩
    exact eWV_ne_eVA j' i i t h

lemma disj_eVA_12 {s k p : ℕ} (i : Fin k) (t : Fin p) :
    Disjoint (Finset.univ.image (fun j => eWV (p := p) j i))
      ((Finset.univ.erase t).image (fun t' => eVA (s := s) i t')) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  rcases Finset.mem_image.mp he1 with ⟨j, _, rfl⟩
  rcases Finset.mem_image.mp he2 with ⟨t', _, h⟩
  exact eWV_ne_eVA j i i t' h.symm

lemma disj_eVA_12_3 {s k p : ℕ} (i : Fin k) (t : Fin p) :
    Disjoint (Finset.univ.image (fun j => eWV (p := p) j i) ∪
        (Finset.univ.erase t).image (fun t' => eVA (s := s) i t'))
      {eAB (s := s) i t} := by
  rw [Finset.disjoint_singleton_right]
  intro h
  rcases Finset.mem_union.mp h with h1 | h2
  · rcases Finset.mem_image.mp h1 with ⟨j, _, he⟩
    exact eWV_ne_eAB j i i t he
  · rcases Finset.mem_image.mp h2 with ⟨t', _, he⟩
    exact eVA_ne_eAB i i t' t he

lemma degree_eWV {s k p : ℕ} (j : Fin s) (i : Fin k) :
    (lineGraph (counterGraph s k p)).degree (eWV j i) = (k - 1) + (s - 1) + p := by
  rw [SimpleGraph.degree, neighborFinset_eWV,
    Finset.card_union_of_disjoint (disj_eWV_12_3 j i),
    Finset.card_union_of_disjoint (disj_eWV_12 j i),
    Finset.card_image_of_injective _ (fun _ _ h => (eWV_inj h).2),
    Finset.card_image_of_injective _ (fun _ _ h => (eWV_inj h).1),
    Finset.card_image_of_injective _ (fun _ _ h => (eVA_inj h).2),
    Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_erase_of_mem (Finset.mem_univ j)]
  simp

lemma degree_eVA {s k p : ℕ} (hp : 0 < p) (i : Fin k) (t : Fin p) :
    (lineGraph (counterGraph s k p)).degree (eVA i t) = s + p := by
  rw [SimpleGraph.degree, neighborFinset_eVA,
    Finset.card_union_of_disjoint (disj_eVA_12_3 i t),
    Finset.card_union_of_disjoint (disj_eVA_12 i t),
    Finset.card_image_of_injective _ (fun _ _ h => (eWV_inj h).1),
    Finset.card_image_of_injective _ (fun _ _ h => (eVA_inj h).2),
    Finset.card_erase_of_mem (Finset.mem_univ t),
    Finset.card_singleton]
  simp only [Finset.card_univ, Fintype.card_fin]
  omega

lemma degree_eAB {s k p : ℕ} (i : Fin k) (t : Fin p) :
    (lineGraph (counterGraph s k p)).degree (eAB i t) = 1 := by
  rw [SimpleGraph.degree, neighborFinset_eAB, Finset.card_singleton]

/-- Exact closed-form formula for `2 * R(L(F(s, k, p)))` when `s, k, p > 0`. -/
lemma two_mul_randicIndex_counterGraph {s k p : ℕ} (hs : 0 < s) (hk : 0 < k) (hp : 0 < p) :
    2 * randicIndex (lineGraph (counterGraph s k p)) =
      let D₁ : ℝ := ((k - 1 : ℕ) + (s - 1 : ℕ) + p : ℕ)
      let D₂ : ℝ := (s + p : ℕ)
      (s : ℝ) * (k : ℝ) * (((k - 1 : ℕ) : ℝ) / Real.sqrt (D₁ * D₁) +
          ((s - 1 : ℕ) : ℝ) / Real.sqrt (D₁ * D₁) +
          (p : ℝ) / Real.sqrt (D₁ * D₂)) +
      (k : ℝ) * (p : ℝ) * ((s : ℝ) / Real.sqrt (D₂ * D₁) +
          ((p - 1 : ℕ) : ℝ) / Real.sqrt (D₂ * D₂) +
          1 / Real.sqrt (D₂ * 1)) +
      (k : ℝ) * (p : ℝ) * (1 / Real.sqrt (1 * D₂)) := by
  have _ := hs
  have _ := hk
  rw [two_mul_randicIndex]
  let X := lineGraph (counterGraph s k p)
  let g : (counterGraph s k p).edgeSet → (counterGraph s k p).edgeSet → ℝ :=
    fun u v => (1 : ℝ) / Real.sqrt ((X.degree u : ℝ) * (X.degree v : ℝ))
  change ∑ u : (counterGraph s k p).edgeSet, ∑ v ∈ X.neighborFinset u, g u v = _
  rw [← Fintype.sum_equiv (edgeEquiv s k p)
    (fun x => ∑ v ∈ X.neighborFinset (edgeMap x), g (edgeMap x) v)
    (fun u => ∑ v ∈ X.neighborFinset u, g u v)
    (fun _ => rfl)]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  -- Evaluate each of the 3 blocks
  have h1 : ∑ x : Fin s × Fin k, ∑ v ∈ X.neighborFinset (edgeMap (Sum.inl x)),
      g (edgeMap (Sum.inl x)) v =
      (s : ℝ) * (k : ℝ) *
        (((k - 1 : ℕ) : ℝ) / Real.sqrt ((((k - 1) + (s - 1) + p : ℕ) : ℝ) *
            (((k - 1) + (s - 1) + p : ℕ) : ℝ)) +
         ((s - 1 : ℕ) : ℝ) / Real.sqrt ((((k - 1) + (s - 1) + p : ℕ) : ℝ) *
            (((k - 1) + (s - 1) + p : ℕ) : ℝ)) +
         (p : ℝ) / Real.sqrt ((((k - 1) + (s - 1) + p : ℕ) : ℝ) * ((s + p : ℕ) : ℝ))) := by
    have hinner : ∀ x : Fin s × Fin k,
        ∑ v ∈ X.neighborFinset (edgeMap (Sum.inl x)), g (edgeMap (Sum.inl x)) v =
          (((k - 1 : ℕ) : ℝ) / Real.sqrt ((((k - 1) + (s - 1) + p : ℕ) : ℝ) *
              (((k - 1) + (s - 1) + p : ℕ) : ℝ)) +
           ((s - 1 : ℕ) : ℝ) / Real.sqrt ((((k - 1) + (s - 1) + p : ℕ) : ℝ) *
              (((k - 1) + (s - 1) + p : ℕ) : ℝ)) +
           (p : ℝ) / Real.sqrt ((((k - 1) + (s - 1) + p : ℕ) : ℝ) * ((s + p : ℕ) : ℝ))) := by
      rintro ⟨j, i⟩
      change ∑ v ∈ (lineGraph (counterGraph s k p)).neighborFinset (eWV j i), g (eWV j i) v = _
      rw [neighborFinset_eWV,
        Finset.sum_union (disj_eWV_12_3 j i),
        Finset.sum_union (disj_eWV_12 j i),
        Finset.sum_image (fun _ _ _ _ h => (eWV_inj h).2),
        Finset.sum_image (fun _ _ _ _ h => (eWV_inj h).1),
        Finset.sum_image (fun _ _ _ _ h => (eVA_inj h).2)]
      simp only [g, X, degree_eWV, degree_eVA hp, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    rw [Finset.sum_congr rfl fun x _ => hinner x]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  have h2 : ∑ x : Fin k × Fin p, ∑ v ∈ X.neighborFinset (edgeMap (Sum.inr (Sum.inl x))),
      g (edgeMap (Sum.inr (Sum.inl x))) v =
      (k : ℝ) * (p : ℝ) *
        ((s : ℝ) / Real.sqrt (((s + p : ℕ) : ℝ) * (((k - 1) + (s - 1) + p : ℕ) : ℝ)) +
         ((p - 1 : ℕ) : ℝ) / Real.sqrt (((s + p : ℕ) : ℝ) * ((s + p : ℕ) : ℝ)) +
         1 / Real.sqrt (((s + p : ℕ) : ℝ) * 1)) := by
    have hinner : ∀ x : Fin k × Fin p,
        ∑ v ∈ X.neighborFinset (edgeMap (Sum.inr (Sum.inl x))), g (edgeMap (Sum.inr (Sum.inl x))) v =
          ((s : ℝ) / Real.sqrt (((s + p : ℕ) : ℝ) * (((k - 1) + (s - 1) + p : ℕ) : ℝ)) +
           ((p - 1 : ℕ) : ℝ) / Real.sqrt (((s + p : ℕ) : ℝ) * ((s + p : ℕ) : ℝ)) +
           1 / Real.sqrt (((s + p : ℕ) : ℝ) * 1)) := by
      rintro ⟨i, t⟩
      change ∑ v ∈ (lineGraph (counterGraph s k p)).neighborFinset (eVA i t), g (eVA i t) v = _
      rw [neighborFinset_eVA,
        Finset.sum_union (disj_eVA_12_3 i t),
        Finset.sum_union (disj_eVA_12 i t),
        Finset.sum_image (fun _ _ _ _ h => (eWV_inj h).1),
        Finset.sum_image (fun _ _ _ _ h => (eVA_inj h).2),
        Finset.sum_singleton]
      simp only [g, X, degree_eWV, degree_eVA hp, degree_eAB, Nat.cast_one, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    rw [Finset.sum_congr rfl fun x _ => hinner x]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  have h3 : ∑ x : Fin k × Fin p, ∑ v ∈ X.neighborFinset (edgeMap (Sum.inr (Sum.inr x))),
      g (edgeMap (Sum.inr (Sum.inr x))) v =
      (k : ℝ) * (p : ℝ) * (1 / Real.sqrt (1 * ((s + p : ℕ) : ℝ))) := by
    have hinner : ∀ x : Fin k × Fin p,
        ∑ v ∈ X.neighborFinset (edgeMap (Sum.inr (Sum.inr x))), g (edgeMap (Sum.inr (Sum.inr x))) v =
          1 / Real.sqrt (1 * ((s + p : ℕ) : ℝ)) := by
      rintro ⟨i, t⟩
      change ∑ v ∈ (lineGraph (counterGraph s k p)).neighborFinset (eAB i t), g (eAB i t) v = _
      rw [neighborFinset_eAB, Finset.sum_singleton]
      simp only [g, X, degree_eAB, degree_eVA hp, Nat.cast_one]
    rw [Finset.sum_congr rfl fun x _ => hinner x]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  rw [h1, h2, h3]
  ring

end LineGraphRandicProof

theorem result :
    ¬ (∀ (V : Type) [Fintype V] [DecidableEq V] (F : SimpleGraph V) [DecidableRel F.Adj],
        F.Connected → 2 ≤ F.edgeFinset.card →
        (F.edgeFinset.card : ℝ) / 4 < LineGraphRandic.randicIndex (LineGraphRandic.lineGraph F)) := by
  intro hall
  let F := LineGraphRandicProof.counterGraph 400 998402 1200
  have hconn : F.Connected :=
    LineGraphRandicProof.counterGraph_connected (by norm_num) (by norm_num)
  have hcard : F.edgeFinset.card = 998402 * (400 + 2 * 1200) :=
    LineGraphRandicProof.counterGraph_edgeFinset_card 400 998402 1200
  have hge2 : 2 ≤ F.edgeFinset.card := by omega
  have hlt := hall (LineGraphRandicProof.CounterV 400 998402 1200) F hconn hge2
  have h2R := LineGraphRandicProof.two_mul_randicIndex_counterGraph
    (s := 400) (k := 998402) (p := 1200) (by norm_num) (by norm_num) (by norm_num)
  have hsq1 : Real.sqrt (1000000000000 : ℝ) = 1000000 := by
    have : (1000000000000 : ℝ) = 1000000 ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  have hsq12 : Real.sqrt (1600000000 : ℝ) = 40000 := by
    have : (1600000000 : ℝ) = 40000 ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  have hsq2 : Real.sqrt (2560000 : ℝ) = 1600 := by
    have : (2560000 : ℝ) = 1600 ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  have hsq2o : Real.sqrt (1600 : ℝ) = 40 := by
    have : (1600 : ℝ) = 40 ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  change 2 * LineGraphRandic.randicIndex (LineGraphRandic.lineGraph F) = _ at h2R
  norm_num only at h2R
  rw [hsq1, hsq12, hsq2, hsq2o] at h2R
  rw [hcard] at hlt
  norm_num at h2R hlt
  linarith

#print axioms result
