import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Finset.Card
import Mathlib.Order.Lattice.Nat

set_option autoImplicit false

open SimpleGraph

/-- Residual vertices not in the closed neighborhood `N_G[S]`. -/
def k12Residual {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset V :=
  Finset.univ.filter (fun u => u ∉ S ∧ ∀ s ∈ S, ¬ G.Adj s u)

/-- `S` is a `K_{1,2}`-isolating set of `G` if `G - N_G[S]` has maximum degree at most 1:
every vertex `u ∉ N_G[S]` has at most one neighbor outside `N_G[S]`. -/
def IsK12IsolatingSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u : V, (u ∉ S ∧ ∀ s ∈ S, ¬ G.Adj s u) →
    ∀ x y : V, (x ∉ S ∧ ∀ s ∈ S, ¬ G.Adj s x) →
      (y ∉ S ∧ ∀ s ∈ S, ¬ G.Adj s y) →
      G.Adj u x → G.Adj u y → x = y

instance instDecidableIsK12IsolatingSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    Decidable (IsK12IsolatingSet G S) := by
  unfold IsK12IsolatingSet
  infer_instance

lemma isK12IsolatingSet_iff_residual {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    IsK12IsolatingSet G S ↔
      ∀ u ∈ k12Residual G S, ∀ x ∈ k12Residual G S, ∀ y ∈ k12Residual G S,
        G.Adj u x → G.Adj u y → x = y := by
  constructor
  · intro h u hu x hx y hy hux huy
    simp only [k12Residual, Finset.mem_filter, Finset.mem_univ, true_and] at hu hx hy
    exact h u hu x y hx hy hux huy
  · intro h u hu x y hx hy hux huy
    exact h u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩)
      x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)
      y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩) hux huy

lemma isK12IsolatingSet_univ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    IsK12IsolatingSet G Finset.univ := by
  intro u hu
  exact (hu.1 (Finset.mem_univ u)).elim

/-- The `K_{1,2}`-isolation number `ι₁(G)`: minimum cardinality of a `K_{1,2}`-isolating set. -/
noncomputable def k12IsolationNumber {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : ℕ :=
  sInf {n : ℕ | ∃ S : Finset V, S.card = n ∧ IsK12IsolatingSet G S}

lemma k12IsolationNumber_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    {n : ℕ | ∃ S : Finset V, S.card = n ∧ IsK12IsolatingSet G S}.Nonempty :=
  ⟨Fintype.card V, Finset.univ, Finset.card_univ, isK12IsolatingSet_univ G⟩

lemma k12IsolationNumber_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} (hS : IsK12IsolatingSet G S) :
    k12IsolationNumber G ≤ S.card :=
  Nat.sInf_le ⟨S, rfl, hS⟩

lemma exists_k12IsolatingSet_card_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    ∃ S : Finset V, S.card = k12IsolationNumber G ∧ IsK12IsolatingSet G S :=
  Nat.sInf_mem (k12IsolationNumber_nonempty G)

lemma le_k12IsolationNumber {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ}
    (h : ∀ S : Finset V, IsK12IsolatingSet G S → k ≤ S.card) :
    k ≤ k12IsolationNumber G := by
  obtain ⟨S, hcard, hS⟩ := exists_k12IsolatingSet_card_eq G
  rw [← hcard]
  exact h S hS

lemma isK12IsolatingSet_iso {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (S : Finset V) :
    IsK12IsolatingSet G S ↔ IsK12IsolatingSet H (S.map e.toEquiv.toEmbedding) := by
  constructor
  · intro hS u hu x y hx hy hux huy
    have hnot : ∀ z : W, (z ∉ S.map e.toEquiv.toEmbedding ∧
        ∀ s ∈ S.map e.toEquiv.toEmbedding, ¬ H.Adj s z) →
        (e.symm z ∉ S ∧ ∀ s ∈ S, ¬ G.Adj s (e.symm z)) := by
      intro z ⟨hz1, hz2⟩
      refine ⟨?_, ?_⟩
      · intro hmem
        apply hz1
        rw [Finset.mem_map]
        exact ⟨e.symm z, hmem, e.apply_symm_apply z⟩
      · intro s hs hadj
        apply hz2 (e s)
        · rw [Finset.mem_map]
          exact ⟨s, hs, rfl⟩
        · have := (e.map_rel_iff).2 hadj
          simpa using this
    have heq : e.symm x = e.symm y :=
      hS (e.symm u) (hnot u hu) (e.symm x) (e.symm y) (hnot x hx) (hnot y hy)
        ((e.symm.map_rel_iff).2 hux) ((e.symm.map_rel_iff).2 huy)
    exact e.symm.injective heq
  · intro hS u hu x y hx hy hux huy
    have hnot : ∀ z : V, (z ∉ S ∧ ∀ s ∈ S, ¬ G.Adj s z) →
        (e z ∉ S.map e.toEquiv.toEmbedding ∧
          ∀ s ∈ S.map e.toEquiv.toEmbedding, ¬ H.Adj s (e z)) := by
      intro z ⟨hz1, hz2⟩
      refine ⟨?_, ?_⟩
      · intro hmem
        rw [Finset.mem_map] at hmem
        obtain ⟨a, ha, hae⟩ := hmem
        exact hz1 (e.injective hae ▸ ha)
      · intro s hs hadj
        rw [Finset.mem_map] at hs
        obtain ⟨a, ha, rfl⟩ := hs
        exact hz2 a ha ((e.map_rel_iff).1 hadj)
    have heq : e x = e y :=
      hS (e u) (hnot u hu) (e x) (e y) (hnot x hx) (hnot y hy)
        ((e.map_rel_iff).2 hux) ((e.map_rel_iff).2 huy)
    exact e.injective heq

lemma k12IsolationNumber_iso {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    k12IsolationNumber G = k12IsolationNumber H := by
  apply le_antisymm
  · obtain ⟨T, hcard, hT⟩ := exists_k12IsolatingSet_card_eq H
    have hS : IsK12IsolatingSet G (T.map e.symm.toEquiv.toEmbedding) :=
      (isK12IsolatingSet_iso e.symm T).1 hT
    have hle := k12IsolationNumber_le hS
    simpa [hcard] using hle
  · obtain ⟨S, hcard, hS⟩ := exists_k12IsolatingSet_card_eq G
    have hT : IsK12IsolatingSet H (S.map e.toEquiv.toEmbedding) :=
      (isK12IsolatingSet_iso e S).1 hS
    have hle := k12IsolationNumber_le hT
    simpa [hcard] using hle

/-- Deleting a vertex decreases `ι₁` by at most 1: `ι₁(G) ≤ ι₁(G - v) + 1`. -/
lemma k12IsolationNumber_le_delete_add_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) :
    k12IsolationNumber G ≤ k12IsolationNumber (G.induce {x : V | x ≠ v}) + 1 := by
  obtain ⟨S', hcard, hS'⟩ := exists_k12IsolatingSet_card_eq (G.induce {x : V | x ≠ v})
  let S : Finset V := insert v (S'.map ⟨Subtype.val, Subtype.val_injective⟩)
  have hS : IsK12IsolatingSet G S := by
    intro u hu x y hx hy hux huy
    have hv : ∀ z : V, (z ∉ S ∧ ∀ s ∈ S, ¬ G.Adj s z) → z ≠ v := by
      intro z hz hzv
      exact hz.1 (hzv ▸ Finset.mem_insert_self v _)
    have hnot : ∀ z : V, (hz : z ∉ S ∧ ∀ s ∈ S, ¬ G.Adj s z) →
        (⟨z, hv z hz⟩ : {a : V | a ≠ v}) ∉ S' ∧
          ∀ s ∈ S', ¬ (G.induce {a : V | a ≠ v}).Adj s ⟨z, hv z hz⟩ := by
      intro z hz
      refine ⟨?_, ?_⟩
      · intro hmem
        apply hz.1
        apply Finset.mem_insert_of_mem
        rw [Finset.mem_map]
        exact ⟨⟨z, hv z hz⟩, hmem, rfl⟩
      · intro s hs hadj
        apply hz.2 s.1
        · apply Finset.mem_insert_of_mem
          rw [Finset.mem_map]
          exact ⟨s, hs, rfl⟩
        · exact hadj
    have heq := hS' ⟨u, hv u hu⟩ (hnot u hu) ⟨x, hv x hx⟩ ⟨y, hv y hy⟩
      (hnot x hx) (hnot y hy) hux huy
    exact congrArg Subtype.val heq
  have hle := k12IsolationNumber_le hS
  have hcardS : S.card ≤ S'.card + 1 := by
    calc S.card ≤ (S'.map ⟨Subtype.val, Subtype.val_injective⟩).card + 1 :=
          Finset.card_insert_le _ _
      _ = S'.card + 1 := by simp
  omega

/-- For a connected cubic graph `G`, `ι₁(G) ≥ 1` (since `G` has a vertex of degree 3 ≥ 2). -/
lemma k12IsolationNumber_pos_of_cubic {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcubic : G.IsRegularOfDegree 3) :
    1 ≤ k12IsolationNumber G := by
  apply le_k12IsolationNumber
  intro S hS
  by_contra hlt
  have hcard0 : S.card = 0 := by omega
  have hSe : S = ∅ := Finset.card_eq_zero.mp hcard0
  subst hSe
  obtain ⟨u⟩ := hconn.nonempty
  have hdeg : (G.neighborFinset u).card = 3 := hcubic u
  have hgt : 1 < (G.neighborFinset u).card := by omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hgt
  rw [SimpleGraph.mem_neighborFinset] at hx hy
  have hres : ∀ z : V, z ∉ (∅ : Finset V) ∧ ∀ s ∈ (∅ : Finset V), ¬ G.Adj s z := by
    intro z; simp
  exact hxy (hS u (hres u) x y (hres x) (hres y) hx hy)

/-! ## Concrete Boundary Check: The 3-Cube `Q₃` on `Fin 8` -/

/-- The 3-cube `Q₃` on `Fin 8`, with vertices adjacent iff their 3-bit representations
differ in exactly one bit (`(i ^^^ j) ∈ {1, 2, 4}`). -/
def Q3 : SimpleGraph (Fin 8) where
  Adj i j := (i.val ^^^ j.val) = 1 ∨ (i.val ^^^ j.val) = 2 ∨ (i.val ^^^ j.val) = 4
  symm := ⟨fun i j h => by simpa [Nat.xor_comm] using h⟩
  loopless := ⟨fun i h => by simp at h⟩

instance : DecidableRel Q3.Adj := fun i j => by
  unfold Q3
  dsimp
  infer_instance

lemma Q3_connected : Q3.Connected := by
  refine SimpleGraph.Connected.mk ?_
  intro u v
  have h0 : ∀ x : Fin 8, Q3.Reachable 0 x := by
    intro x
    fin_cases x
    · exact Reachable.refl 0
    · exact Adj.reachable (by decide : Q3.Adj 0 1)
    · exact Adj.reachable (by decide : Q3.Adj 0 2)
    · exact (Adj.reachable (by decide : Q3.Adj 0 1)).trans
        (Adj.reachable (by decide : Q3.Adj 1 3))
    · exact Adj.reachable (by decide : Q3.Adj 0 4)
    · exact (Adj.reachable (by decide : Q3.Adj 0 1)).trans
        (Adj.reachable (by decide : Q3.Adj 1 5))
    · exact (Adj.reachable (by decide : Q3.Adj 0 2)).trans
        (Adj.reachable (by decide : Q3.Adj 2 6))
    · exact ((Adj.reachable (by decide : Q3.Adj 0 1)).trans
        (Adj.reachable (by decide : Q3.Adj 1 3))).trans
        (Adj.reachable (by decide : Q3.Adj 3 7))
  exact (h0 u).symm.trans (h0 v)

lemma Q3_cliqueFree_three : Q3.CliqueFree 3 := by
  intro s hs
  obtain ⟨hscl, hcard⟩ := hs
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
  have h1 : Q3.Adj a b := hscl (by simp) (by simp) hab
  have h2 : Q3.Adj a c := hscl (by simp) (by simp) hac
  have h3 : Q3.Adj b c := hscl (by simp) (by simp) hbc
  have hbad : ∀ x y z : Fin 8, Q3.Adj x y → Q3.Adj x z → ¬ Q3.Adj y z := by decide
  exact hbad a b c h1 h2 h3

lemma Q3_cubic : Q3.IsRegularOfDegree 3 := by
  intro v
  fin_cases v <;> decide

lemma Q3_no_singleton_isolating :
    ∀ u : Fin 8, ¬ IsK12IsolatingSet Q3 {u} := by
  decide

lemma Q3_pair_isolating : IsK12IsolatingSet Q3 {0, 7} := by
  decide

lemma Q3_k12IsolationNumber : k12IsolationNumber Q3 = 2 := by
  apply le_antisymm
  · have h := k12IsolationNumber_le Q3_pair_isolating
    simpa using h
  · apply le_k12IsolationNumber
    intro S hS
    by_contra hlt
    have hle : S.card ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
    · have hpos := k12IsolationNumber_pos_of_cubic Q3_connected Q3_cubic
      have hle0 := k12IsolationNumber_le hS
      omega
    · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp h1
      exact Q3_no_singleton_isolating u hS

/-- Antipodal vertex in `Q₃`. -/
def Q3Antipode (a : Fin 8) : Fin 8 := ⟨7 - a.val, by omega⟩

lemma Q3Antipode_ne (a : Fin 8) : Q3Antipode a ≠ a := by
  fin_cases a <;> decide

lemma Q3_antipode_isolating_raw (a : Fin 8) :
    ∀ u x y : Fin 8,
      u ≠ a → u ≠ Q3Antipode a → ¬ Q3.Adj (Q3Antipode a) u →
      x ≠ a → x ≠ Q3Antipode a → ¬ Q3.Adj (Q3Antipode a) x →
      y ≠ a → y ≠ Q3Antipode a → ¬ Q3.Adj (Q3Antipode a) y →
      Q3.Adj u x → Q3.Adj u y → x = y := by
  have h : ∀ a u x y : Fin 8,
      (u ≠ a ∧ u ≠ Q3Antipode a ∧ ¬ Q3.Adj (Q3Antipode a) u ∧
       x ≠ a ∧ x ≠ Q3Antipode a ∧ ¬ Q3.Adj (Q3Antipode a) x ∧
       y ≠ a ∧ y ≠ Q3Antipode a ∧ ¬ Q3.Adj (Q3Antipode a) y ∧
       Q3.Adj u x ∧ Q3.Adj u y) → x = y := by decide
  intro u x y h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  exact h a u x y ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

lemma Q3_delete_k12IsolationNumber (v : Fin 8) :
    k12IsolationNumber (Q3.induce {x : Fin 8 | x ≠ v}) = 1 := by
  apply le_antisymm
  · let w : {x : Fin 8 | x ≠ v} := ⟨Q3Antipode v, Q3Antipode_ne v⟩
    have hw : IsK12IsolatingSet (Q3.induce {x : Fin 8 | x ≠ v}) {w} := by
      intro u hu x y hx hy hux huy
      apply Subtype.ext
      exact Q3_antipode_isolating_raw v u.1 x.1 y.1 u.2
        (fun heq => hu.1 (Finset.mem_singleton.mpr (Subtype.ext (show u.1 = w.1 from heq))))
        (fun hadj => hu.2 w (by simp) hadj)
        x.2
        (fun heq => hx.1 (Finset.mem_singleton.mpr (Subtype.ext (show x.1 = w.1 from heq))))
        (fun hadj => hx.2 w (by simp) hadj)
        y.2
        (fun heq => hy.1 (Finset.mem_singleton.mpr (Subtype.ext (show y.1 = w.1 from heq))))
        (fun hadj => hy.2 w (by simp) hadj)
        hux huy
    simpa using k12IsolationNumber_le hw
  · have hup := k12IsolationNumber_le_delete_add_one Q3 v
    have hq := Q3_k12IsolationNumber
    omega

