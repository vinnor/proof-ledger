import Conjectures.Spec
import Conjectures.TotalDomination
import Conjectures.MaxCut
import Conjectures.EndportDistinctCore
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
# Section 6 (Finish): Distinct Exterior Neighbors (`prop:endport-distinct`)

Completes the formalization of Proposition `prop:endport-distinct` from `paper.tex`:
1. Subcase 2.2 (`endportDistinct_case2_2`): `t` white, both `t-a, t-b ∈ E(J)`.
2. Subcase 2.3 (`endportDistinct_case2_3`): `t` white, exactly one of `t-a, t-b ∈ E(J)`.
3. Case 2 (`endportDistinct_case2`): `t` white.
4. Case 3 (`endportDistinct_case3`): `t` black and central in a low triple of `crossingGraph H c`.
5. Full Proposition (`endport_distinct`).
-/

/-! ## 1. General Helpers -/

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

private lemma bool_ne_not_self (a : Bool) : a ≠ (!a) := by
  cases a <;> decide

private lemma bool_not_self_ne (a : Bool) : (!a) ≠ a := by
  cases a <;> decide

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
    (ha1 : M.Adj w r₁) (ha2 : M.Adj w r₂) (ha3 : M.Adj w r₃)
    (hr1 : r₁ ∈ U) (hr2 : r₂ ∈ U) (hr3 : r₃ ∈ U) :
    3 ≤ (M.neighborFinset w ∩ U).card := by
  have hsub : ({r₁, r₂, r₃} : Finset W) ⊆ M.neighborFinset w ∩ U := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
    rcases hs with rfl | rfl | rfl
    · exact ⟨ha1, hr1⟩
    · exact ⟨ha2, hr2⟩
    · exact ⟨ha3, hr3⟩
  have hcard3 : ({r₁, r₂, r₃} : Finset W).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair h23]
    simp [h12, h13]
  calc 3 = ({r₁, r₂, r₃} : Finset W).card := hcard3.symm
    _ ≤ _ := Finset.card_le_card hsub

/-- If `M.degree x = 2` and `M.Adj x y`, there exists `z ≠ y` with `M.neighborFinset x = {y, z}`. -/
private lemma exists_other_neighbor_deg_two {W : Type*} [Fintype W] [DecidableEq W]
    {M : SimpleGraph W} [DecidableRel M.Adj] {x y : W}
    (hdeg : M.degree x = 2) (hxy : M.Adj x y) :
    ∃ z : W, z ≠ y ∧ M.Adj x z ∧ M.neighborFinset x = {y, z} := by
  have hcard : ((M.neighborFinset x).erase y).card = 1 := by
    rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr hxy),
      SimpleGraph.card_neighborFinset_eq_degree, hdeg]
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard
  have hzmem : z ∈ (M.neighborFinset x).erase y := by rw [hz]; exact Finset.mem_singleton_self z
  rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hzmem
  refine ⟨z, hzmem.1, hzmem.2, ?_⟩
  ext w
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_cases hwy : w = y
  · subst hwy; simp [SimpleGraph.mem_neighborFinset, hxy]
  · have hmem : w ∈ (M.neighborFinset x).erase y ↔ w ∈ ({z} : Finset W) := by rw [hz]
    rw [Finset.mem_erase, Finset.mem_singleton] at hmem
    rw [or_iff_right hwy]
    exact ⟨fun hw => hmem.mp ⟨hwy, hw⟩, fun hw => (hmem.mpr hw).2⟩

/-- If `M.degree x = 3` and `y₁ ≠ y₂` are adjacent to `x`, there exists a third neighbor `y₃`
with `M.neighborFinset x = {y₁, y₂, y₃}`. -/
private lemma exists_third_neighbor_deg_three {W : Type*} [Fintype W] [DecidableEq W]
    {M : SimpleGraph W} [DecidableRel M.Adj] {x y₁ y₂ : W}
    (hdeg : M.degree x = 3) (h12 : y₁ ≠ y₂) (h1 : M.Adj x y₁) (h2 : M.Adj x y₂) :
    ∃ y₃ : W, y₃ ≠ y₁ ∧ y₃ ≠ y₂ ∧ M.Adj x y₃ ∧ M.neighborFinset x = {y₁, y₂, y₃} := by
  have hcard : (((M.neighborFinset x).erase y₁).erase y₂).card = 1 := by
    rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem,
      SimpleGraph.card_neighborFinset_eq_degree, hdeg]
    · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr h1
    · exact Finset.mem_erase.mpr ⟨h12.symm, (SimpleGraph.mem_neighborFinset _ _ _).mpr h2⟩
  obtain ⟨y₃, hy₃⟩ := Finset.card_eq_one.mp hcard
  have hmem : y₃ ∈ ((M.neighborFinset x).erase y₁).erase y₂ := by
    rw [hy₃]; exact Finset.mem_singleton_self y₃
  rw [Finset.mem_erase, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hmem
  refine ⟨y₃, hmem.2.1, hmem.1, hmem.2.2, ?_⟩
  ext w
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_cases hw1 : w = y₁
  · subst hw1; simp [SimpleGraph.mem_neighborFinset, h1]
  · by_cases hw2 : w = y₂
    · subst hw2; simp [SimpleGraph.mem_neighborFinset, h2]
    · have h := Finset.ext_iff.mp hy₃ w
      rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_singleton] at h
      rw [or_iff_right hw1, or_iff_right hw2]
      exact ⟨fun hw => h.mp ⟨hw2, hw1, hw⟩, fun hw => (h.mpr hw).2.2⟩

/-- If `M.degree x = 0`, then `¬ M.Adj x y`. -/
private lemma not_adj_of_deg_zero {W : Type*} [Fintype W] [DecidableEq W]
    {M : SimpleGraph W} [DecidableRel M.Adj] {x y : W}
    (h0 : M.degree x = 0) : ¬ M.Adj x y := by
  intro hadj
  have hpos : 1 ≤ M.degree x := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨y, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj⟩
  omega

/-- Lift the `hOnePole` theorem from `Fin n` to an arbitrary `[Fintype W] [DecidableEq W]` graph. -/
private lemma onePole_bound
    (hOnePole : ∀ (n : ℕ) (A : SimpleGraph (Fin n)) [DecidableRel A.Adj],
      A.Connected → A.CliqueFree 3 → ∀ r : Fin n, A.degree r = 2 →
      (∀ x : Fin n, x ≠ r → A.degree x = 3) → k12IsolationNumber A ≤ n / 4)
    {W : Type*} [Fintype W] [DecidableEq W]
    (A : SimpleGraph W) [DecidableRel A.Adj]
    (hconn : A.Connected) (htf : A.CliqueFree 3) (r : W)
    (hr : A.degree r = 2) (hother : ∀ x : W, x ≠ r → A.degree x = 3) :
    k12IsolationNumber A ≤ Fintype.card W / 4 := by
  let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let A' : SimpleGraph (Fin (Fintype.card W)) :=
    { Adj := fun i j => A.Adj (e.symm i) (e.symm j)
      symm := ⟨fun _ _ h => A.symm.symm _ _ h⟩
      loopless := ⟨fun i h => A.loopless.irrefl _ h⟩ }
  let _ : DecidableRel A'.Adj := fun i j => inferInstanceAs (Decidable (A.Adj (e.symm i) (e.symm j)))
  let iso : A ≃g A' :=
    { toEquiv := e
      map_rel_iff' := fun {a b} => by
        dsimp [A']
        rw [e.symm_apply_apply, e.symm_apply_apply] }
  have hconn' : A'.Connected := by
    have : Nonempty (Fin (Fintype.card W)) := ⟨e hconn.nonempty.some⟩
    refine ⟨fun i j => ?_⟩
    obtain ⟨w⟩ := hconn.preconnected (e.symm i) (e.symm j)
    simpa [iso] using (w.map iso.toHom).reachable
  have htf' : A'.CliqueFree 3 := by
    intro s hs
    obtain ⟨hscl, hcard⟩ := hs
    let s₀ : Finset W := s.map e.symm.toEmbedding
    have hcl₀ : A.IsNClique 3 s₀ := by
      refine ⟨?_, by rw [Finset.card_map, hcard]⟩
      intro x hx y hy hxy
      simp only [s₀, Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image, Finset.mem_coe] at hx hy
      obtain ⟨i, hi, rfl⟩ := hx
      obtain ⟨j, hj, rfl⟩ := hy
      exact hscl hi hj (fun h => hxy (congrArg e.symm h))
    exact htf s₀ hcl₀
  have hr' : A'.degree (e r) = 2 := by
    have hdeg := iso.degree_eq r
    dsimp [iso] at hdeg
    omega
  have hother' : ∀ i : Fin (Fintype.card W), i ≠ e r → A'.degree i = 3 := by
    intro i hi
    have hdeg : A.degree (e.symm i) = A'.degree i := iso.symm.degree_eq i
    have hne : e.symm i ≠ r := fun h => hi (by rw [← h, e.apply_symm_apply])
    rw [← hdeg]
    exact hother (e.symm i) hne
  have hbound := hOnePole (Fintype.card W) A' hconn' htf' (e r) hr' hother'
  rw [k12IsolationNumber_iso iso]
  exact hbound

/-- Closure lemma for low components: if `S` contains `x₀` (of degree 2) and is closed under
taking degree-2 neighbors in `M`, then the entire low component of `x₀` is contained in `S`. -/
private lemma lowCompVerts_subset_of_closed {W : Type*} [Fintype W] [DecidableEq W]
    {M : SimpleGraph W} [DecidableRel M.Adj]
    {S : Finset W} {x₀ : W} (hx₀_deg : M.degree x₀ = 2) (hx₀_S : x₀ ∈ S)
    (hclosed : ∀ a ∈ S, ∀ b : W, M.Adj a b → M.degree b = 2 → b ∈ S) :
    lowCompVerts M ((lowSubgraph M).connectedComponentMk ⟨x₀, hx₀_deg⟩) ⊆ S := by
  intro v hv
  obtain ⟨hv_deg, hv_c⟩ := (mem_lowCompVerts M _ v).mp hv
  have hreach : (lowSubgraph M).Reachable ⟨x₀, hx₀_deg⟩ ⟨v, hv_deg⟩ :=
    SimpleGraph.ConnectedComponent.exact hv_c.symm
  obtain ⟨w⟩ := hreach
  suffices h : ∀ {a b : {x : W | M.degree x = 2}} (q : (lowSubgraph M).Walk a b),
      a.1 ∈ S → b.1 ∈ S from h w hx₀_S
  intro a b q
  induction q with
  | nil => exact id
  | @cons a' b' _ hadj _ ih =>
    intro haS
    exact ih (hclosed a'.1 haS b'.1 hadj b'.2)

/-- Localized version of `lowCompVerts_card_le_two_of_no_low_triple`: if a single low component `C`
contains no center of a low triple, then `(lowCompVerts M C).card ≤ 2`. -/
private lemma lowCompVerts_card_le_two_of_no_triple_in {W : Type*} [Fintype W] [DecidableEq W]
    {M : SimpleGraph W} [DecidableRel M.Adj]
    {C : (lowSubgraph M).ConnectedComponent}
    (hno : ∀ v ∈ lowCompVerts M C,
      ∀ u w : W, M.Adj v u → M.Adj v w → M.degree u = 2 → M.degree w = 2 → u = w) :
    (lowCompVerts M C).card ≤ 2 := by
  obtain ⟨v₀, hv₀⟩ := lowCompVerts_nonempty M C
  obtain ⟨h0_deg, h0_c⟩ := (mem_lowCompVerts M C v₀).mp hv₀
  by_cases hnbr : ∃ v₁ ∈ lowCompVerts M C, M.Adj v₀ v₁
  · obtain ⟨v₁, hv₁, hadj01⟩ := hnbr
    have hsub : lowCompVerts M C ⊆ {v₀, v₁} := by
      rw [← h0_c]
      apply lowCompVerts_subset_of_closed h0_deg (by simp)
      intro a ha b hab hb_deg
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
      rcases ha with ha0 | ha1
      · subst ha0
        exact Or.inr (hno a hv₀ b v₁ hab hadj01 hb_deg (lowCompVerts_degree_eq_two hv₁))
      · subst ha1
        exact Or.inl (hno a hv₁ b v₀ hab (M.symm.symm _ _ hadj01) hb_deg h0_deg)
    calc (lowCompVerts M C).card ≤ ({v₀, v₁} : Finset W).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  · push Not at hnbr
    have hsub : lowCompVerts M C ⊆ {v₀} := by
      rw [← h0_c]
      apply lowCompVerts_subset_of_closed h0_deg (by simp)
      intro a ha b hab hb_deg
      rw [Finset.mem_singleton] at ha
      subst ha
      exfalso
      have hb_mem : b ∈ lowCompVerts M C := by
        rw [mem_lowCompVerts]
        refine ⟨hb_deg, ?_⟩
        rw [← h0_c]
        exact (SimpleGraph.ConnectedComponent.eq.mpr
          (SimpleGraph.Adj.reachable (show (lowSubgraph M).Adj ⟨a, h0_deg⟩ ⟨b, hb_deg⟩ from hab))).symm
      exact hnbr b hb_mem hab
    calc (lowCompVerts M C).card ≤ ({v₀} : Finset W).card := Finset.card_le_card hsub
      _ ≤ 2 := by simp

/-- Swap `(P, a)` and `(Q, b)` in an `EndportDistinctCtx`. -/
def EndportDistinctCtx.swapPQ {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V}
    (ctx : EndportDistinctCtx G v) : EndportDistinctCtx G v where
  base := ctx.base
  c := ctx.c
  hmax := ctx.hmax
  P := ctx.Q
  u := ctx.u
  Q := ctx.P
  a := ctx.b
  b := ctx.a
  c_mate := ctx.c_mate
  t := ctx.t
  hPQ := ctx.hPQ.symm
  hP_deg := ctx.hQ_deg
  hu_deg := ctx.hu_deg
  hQ_deg := ctx.hP_deg
  hP_cdeg := ctx.hQ_cdeg
  hu_cdeg := ctx.hu_cdeg
  hQ_cdeg := ctx.hP_cdeg
  hPu := (crossingGraph ctx.H ctx.c).symm.symm _ _ ctx.huQ
  huQ := (crossingGraph ctx.H ctx.c).symm.symm _ _ ctx.hPu
  haP := ctx.hbQ
  ha_ne_u := ctx.hb_ne_u
  hbQ := ctx.haP
  hb_ne_u := ctx.ha_ne_u
  hab := ctx.hab.symm
  huc := ctx.huc
  ht_deg := ctx.ht_deg
  htP := ctx.htQ
  htQ := ctx.htP

/-- Auxiliary graph `L` for Subcase 2.2: take an induced subgraph on `R` and add a new vertex
`none` adjacent to two specified vertices `zaR, zbR : R`. -/
private def addPairVertex {R : Type*} (M : SimpleGraph R) (zaR zbR : R) :
    SimpleGraph (Option R) where
  Adj x y := match x, y with
    | none, none => False
    | none, some r => r = zaR ∨ r = zbR
    | some r, none => r = zaR ∨ r = zbR
    | some r₁, some r₂ => M.Adj r₁ r₂
  symm := ⟨fun x y h => by
    cases x <;> cases y
    · exact h
    · exact h
    · exact h
    · exact M.symm.symm _ _ h⟩
  loopless := ⟨fun x h => by
    cases x with
    | none => exact h
    | some r => exact M.loopless.irrefl _ h⟩

private instance instDecidableRelAddPairVertex {R : Type*} [DecidableEq R]
    (M : SimpleGraph R) [DecidableRel M.Adj] (zaR zbR : R) :
    DecidableRel (addPairVertex M zaR zbR).Adj := fun x y => by
  cases x <;> cases y <;> dsimp [addPairVertex] <;> infer_instance

section Case2_2

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {v : V}

/-! ## 2. Subcase 2.2 (`endportDistinct_case2_2`) -/

/-- Helper for Subcase 2.2: `z_a` and `z_b` (the other `J`-neighbors of `aK, bK`) are distinct. -/
private lemma case2_2_za_ne_zb (ctx : EndportDistinctCtx G v)
    (hta : ctx.J.Adj ctx.tK ctx.aK) (htb : ctx.J.Adj ctx.tK ctx.bK)
    {za zb : ctx.KVert} (hza_ne : za ≠ ctx.tK) (hza_adj : ctx.J.Adj ctx.aK za)
    (hzb_ne : zb ≠ ctx.tK) (hzb_adj : ctx.J.Adj ctx.bK zb) :
    za ≠ zb := by
  intro heq
  subst heq
  obtain ⟨_, _, hdK, hcol, hmaxK, _, _, _, hminJ⟩ := endportDistinct_frozen_core ctx
  have hdeg_p := ctx.hJ_deg_ports
  have hza_col : ctx.cK za ≠ ctx.c ctx.u := fun h => hza_adj.2 (hcol.1.trans h.symm)
  have hza_a : za ≠ ctx.aK := fun h => hza_col (h ▸ hcol.1)
  have hza_b : za ≠ ctx.bK := fun h => hza_col (h ▸ hcol.2.1)
  have hza_c : za ≠ ctx.c_mateK := fun h => hza_col (h ▸ hcol.2.2.1)
  have hza_degH : ctx.H.degree za.1 = 3 := by
    rcases ctx.base.hdegH_two_or_three za.1 with h2 | h3
    · rcases (ctx.hports_eq za.1).mp h2 with hP | hQ | ht
      · exact (za.2 (by simp [hP])).elim
      · exact (za.2 (by simp [hQ])).elim
      · exact (hza_ne (Subtype.ext ht)).elim
    · exact h3
  have hza_degK : ctx.K.degree za = 3 := by
    have h := ctx.hK_deg za
    simp only [hza_a, hza_b, hza_c, or_self, ↓reduceIte, Nat.sub_zero] at h
    omega
  have hnc_a : (noncrossingGraph ctx.K ctx.cK).degree ctx.aK = 0 := by
    have hsum : ctx.J.degree ctx.aK + (noncrossingGraph ctx.K ctx.cK).degree ctx.aK =
        ctx.K.degree ctx.aK := degree_crossing_add_noncrossing ctx.K ctx.cK ctx.aK
    omega
  have hnc_b : (noncrossingGraph ctx.K ctx.cK).degree ctx.bK = 0 := by
    have hsum : ctx.J.degree ctx.bK + (noncrossingGraph ctx.K ctx.cK).degree ctx.bK =
        ctx.K.degree ctx.bK := degree_crossing_add_noncrossing ctx.K ctx.cK ctx.bK
    omega
  have hnc_t : (noncrossingGraph ctx.K ctx.cK).degree ctx.tK = 0 := by
    have hsum : ctx.J.degree ctx.tK + (noncrossingGraph ctx.K ctx.cK).degree ctx.tK =
        ctx.K.degree ctx.tK := degree_crossing_add_noncrossing ctx.K ctx.cK ctx.tK
    omega
  let U4 : Finset ctx.KVert := {ctx.aK, ctx.tK, ctx.bK, za}
  have ha_U4 : ctx.aK ∈ U4 := by simp [U4]
  have ht_U4 : ctx.tK ∈ U4 := by simp [U4]
  have hb_U4 : ctx.bK ∈ U4 := by simp [U4]
  have hz_U4 : za ∈ U4 := by simp [U4]
  have hF4_eq : edgeCountIn ctx.J U4 = 4 := by
    have h2e := two_mul_edgeCountIn ctx.J U4
    rw [Finset.sum_insert (by simp [hdK.2.2.2.1, hdK.1, hza_a.symm]),
      Finset.sum_insert (by simp [hdK.2.2.2.2.1.symm, hza_ne.symm]),
      Finset.sum_pair hza_b.symm] at h2e
    have hca : (ctx.J.neighborFinset ctx.aK ∩ U4).card = 2 := by
      have hge := card_inter_ge_two hza_ne.symm (ctx.J.symm.symm _ _ hta) hza_adj ht_U4 hz_U4
      have hle : (ctx.J.neighborFinset ctx.aK ∩ U4).card ≤ 2 := by
        calc (ctx.J.neighborFinset ctx.aK ∩ U4).card
            ≤ (ctx.J.neighborFinset ctx.aK).card := Finset.card_le_card Finset.inter_subset_left
          _ = ctx.J.degree ctx.aK := SimpleGraph.card_neighborFinset_eq_degree _ _
          _ = 2 := hdeg_p.2.1
      omega
    have hct : (ctx.J.neighborFinset ctx.tK ∩ U4).card = 2 := by
      have hge := card_inter_ge_two hdK.1 hta htb ha_U4 hb_U4
      have hle : (ctx.J.neighborFinset ctx.tK ∩ U4).card ≤ 2 := by
        calc (ctx.J.neighborFinset ctx.tK ∩ U4).card
            ≤ (ctx.J.neighborFinset ctx.tK).card := Finset.card_le_card Finset.inter_subset_left
          _ = ctx.J.degree ctx.tK := SimpleGraph.card_neighborFinset_eq_degree _ _
          _ = 2 := hdeg_p.2.2.2.2.2.2.2
      omega
    have hcb : (ctx.J.neighborFinset ctx.bK ∩ U4).card = 2 := by
      have hge := card_inter_ge_two hza_ne.symm (ctx.J.symm.symm _ _ htb) hzb_adj ht_U4 hz_U4
      have hle : (ctx.J.neighborFinset ctx.bK ∩ U4).card ≤ 2 := by
        calc (ctx.J.neighborFinset ctx.bK ∩ U4).card
            ≤ (ctx.J.neighborFinset ctx.bK).card := Finset.card_le_card Finset.inter_subset_left
          _ = ctx.J.degree ctx.bK := SimpleGraph.card_neighborFinset_eq_degree _ _
          _ = 2 := hdeg_p.2.2.2.1
      omega
    have hcz : (ctx.J.neighborFinset za ∩ U4).card = 2 := by
      have heq_set : ctx.J.neighborFinset za ∩ U4 = {ctx.aK, ctx.bK} := by
        ext w
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, U4, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hw, rfl | rfl | rfl | rfl⟩
          · exact Or.inl rfl
          · exact (hw.2 (bool_eq_of_ne_ne hza_col (fun h => hta.2 (h.trans hcol.1.symm)))).elim
          · exact Or.inr rfl
          · exact (ctx.J.loopless.irrefl _ hw).elim
        · rintro (rfl | rfl)
          · exact ⟨ctx.J.symm.symm _ _ hza_adj, Or.inl rfl⟩
          · exact ⟨ctx.J.symm.symm _ _ hzb_adj, Or.inr (Or.inr (Or.inl rfl))⟩
      rw [heq_set, Finset.card_pair hdK.1]
    change 2 * edgeCountIn ctx.J U4 = (ctx.J.neighborFinset ctx.aK ∩ U4).card +
      ((ctx.J.neighborFinset ctx.tK ∩ U4).card +
        ((ctx.J.neighborFinset ctx.bK ∩ U4).card + (ctx.J.neighborFinset za ∩ U4).card)) at h2e
    omega
  have hN4 : edgeCountIn (noncrossingGraph ctx.K ctx.cK) U4 = 0 := by
    apply edgeCountIn_eq_zero_of_indep
    intro w₁ hw₁ w₂ hw₂ hnc
    simp only [U4, Finset.mem_insert, Finset.mem_singleton] at hw₁ hw₂
    rcases hw₁ with rfl | rfl | rfl | rfl
    · exact not_adj_of_deg_zero hnc_a hnc
    · exact not_adj_of_deg_zero hnc_t hnc
    · exact not_adj_of_deg_zero hnc_b hnc
    · rcases hw₂ with rfl | rfl | rfl | rfl
      · exact not_adj_of_deg_zero hnc_a ((noncrossingGraph ctx.K ctx.cK).symm.symm _ _ hnc)
      · exact not_adj_of_deg_zero hnc_t ((noncrossingGraph ctx.K ctx.cK).symm.symm _ _ hnc)
      · exact not_adj_of_deg_zero hnc_b ((noncrossingGraph ctx.K ctx.cK).symm.symm _ _ hnc)
      · exact (noncrossingGraph ctx.K ctx.cK).loopless.irrefl _ hnc
  have hsl_a : switchSlack ctx.K ctx.cK ctx.aK = 2 := by
    unfold switchSlack; change (ctx.J.degree ctx.aK : ℤ) - _ = 2; omega
  have hsl_b : switchSlack ctx.K ctx.cK ctx.bK = 2 := by
    unfold switchSlack; change (ctx.J.degree ctx.bK : ℤ) - _ = 2; omega
  have hsl_t : switchSlack ctx.K ctx.cK ctx.tK = 2 := by
    unfold switchSlack; change (ctx.J.degree ctx.tK : ℤ) - _ = 2; omega
  have hsl_sum : ∑ w ∈ U4, switchSlack ctx.K ctx.cK w = 6 + switchSlack ctx.K ctx.cK za := by
    have h1 : ∑ w ∈ U4, switchSlack ctx.K ctx.cK w =
        switchSlack ctx.K ctx.cK ctx.aK +
        (switchSlack ctx.K ctx.cK ctx.tK +
          (switchSlack ctx.K ctx.cK ctx.bK + switchSlack ctx.K ctx.cK za)) := by
      dsimp only [U4]
      rw [Finset.sum_insert (by simp [hdK.2.2.2.1, hdK.1, hza_a.symm]),
        Finset.sum_insert (by simp [hdK.2.2.2.2.1.symm, hza_ne.symm]),
        Finset.sum_pair hza_b.symm]
    rw [h1, hsl_a, hsl_b, hsl_t]; ring
  have hza_ge2 := hminJ za
  have hza_le3 := ctx.hJ_deg_le_three za
  have hza_sum : ctx.J.degree za + (noncrossingGraph ctx.K ctx.cK).degree za = ctx.K.degree za :=
    degree_crossing_add_noncrossing ctx.K ctx.cK za
  by_cases hza2 : ctx.J.degree za = 2
  · have hsl_z : switchSlack ctx.K ctx.cK za = 1 := by
      unfold switchSlack; change (ctx.J.degree za : ℤ) - _ = 1; omega
    have hloss := isMaxCut_switchLoss_nonneg hmaxK U4
    rw [hsl_sum, hsl_z, hF4_eq, hN4] at hloss
    omega
  · have hza3 : ctx.J.degree za = 3 := by omega
    have hsl_z : switchSlack ctx.K ctx.cK za = 3 := by
      unfold switchSlack; change (ctx.J.degree za : ℤ) - _ = 3; omega
    let cK' := switchCut ctx.cK U4
    have hloss1 : (cutSize ctx.K ctx.cK : ℤ) - (cutSize ctx.K cK' : ℤ) = 1 := by
      rw [switchCut_cutSize_loss, hsl_sum, hsl_z, hF4_eq, hN4]
      norm_num
    -- Extend `cK'` to `H` with `P, Q` black (`c u`) and `u` white (`!(c u)`).
    let cH' := ctx.extendCut cK' (ctx.c ctx.u) (!(ctx.c ctx.u)) (ctx.c ctx.u)
    have hPu_ne : ctx.P ≠ ctx.u := (crossingGraph ctx.H ctx.c).ne_of_adj ctx.hPu
    have huQ_ne : ctx.u ≠ ctx.Q := (crossingGraph ctx.H ctx.c).ne_of_adj ctx.huQ
    have hrest : (fun x : ctx.KVert => cH' x.1) = cK' := by
      funext x; dsimp [cH', EndportDistinctCtx.extendCut]; rw [dif_pos x.2]
    have hcH'_P : cH' ctx.P = ctx.c ctx.u := by
      dsimp [cH', EndportDistinctCtx.extendCut]; rw [dif_neg (by simp)]; simp
    have hcH'_u : cH' ctx.u = !(ctx.c ctx.u) := by
      dsimp [cH', EndportDistinctCtx.extendCut]; rw [dif_neg (by simp)]; simp [hPu_ne.symm]
    have hcH'_Q : cH' ctx.Q = ctx.c ctx.u := by
      dsimp [cH', EndportDistinctCtx.extendCut]; rw [dif_neg (by simp)]
      simp [ctx.hPQ.symm, huQ_ne.symm]
    have hcH'_a : cH' ctx.a = !(ctx.c ctx.u) := by
      have h1 : cH' ctx.a = cK' ctx.aK := by
        dsimp [cH', EndportDistinctCtx.extendCut]; rw [dif_pos ctx.hdistinct.1]; rfl
      rw [h1]; dsimp [cK', switchCut]
      rw [if_pos ha_U4]; exact congrArg Bool.not hcol.1
    have hcH'_b : cH' ctx.b = !(ctx.c ctx.u) := by
      have h1 : cH' ctx.b = cK' ctx.bK := by
        dsimp [cH', EndportDistinctCtx.extendCut]; rw [dif_pos ctx.hdistinct.2.1]; rfl
      rw [h1]; dsimp [cK', switchCut]
      rw [if_pos hb_U4]; exact congrArg Bool.not hcol.2.1
    have hcH'_c : cH' ctx.c_mate = ctx.c ctx.u := by
      have h1 : cH' ctx.c_mate = cK' ctx.c_mateK := by
        dsimp [cH', EndportDistinctCtx.extendCut]; rw [dif_pos ctx.hdistinct.2.2.1]; rfl
      have hnot_c : ctx.c_mateK ∉ U4 := by
        simp [U4, hdK.2.1.symm, hdK.2.2.2.2.2, hdK.2.2.1.symm, hza_c.symm]
      rw [h1]; dsimp [cK', switchCut]
      rw [if_neg hnot_c]; exact hcol.2.2.1
    have hcH'_t : cH' ctx.t = ctx.c ctx.u := by
      have h1 : cH' ctx.t = cK' ctx.tK := by
        dsimp [cH', EndportDistinctCtx.extendCut]; rw [dif_pos ctx.hdistinct.2.2.2.1]; rfl
      rw [h1]; dsimp [cK', switchCut]
      rw [if_pos ht_U4]
      exact bool_not_eq_of_ne (fun h => hta.2 (h.trans hcol.1.symm))
    have hcH'_z : cH' za.1 = ctx.c ctx.u := by
      have h1 : cH' za.1 = cK' za := by
        dsimp [cH', EndportDistinctCtx.extendCut]; rw [dif_pos za.2]
      rw [h1]; dsimp [cK', switchCut]
      rw [if_pos hz_U4]
      exact bool_not_eq_of_ne hza_col
    have hcut_orig : cutSize ctx.H ctx.c = cutSize ctx.K ctx.cK + 4 := by
      have h := ctx.cutSize_H_eq_add_five ctx.c
      have h1 : ctx.c ctx.P ≠ ctx.c ctx.u := hcol.2.2.2.2
      have h2 : ctx.c ctx.u ≠ ctx.c ctx.Q := by rw [← hcol.2.2.2.1]; exact h1.symm
      have h3 : ctx.c ctx.P ≠ ctx.c ctx.a := by rw [hcol.1]; exact h1
      have h4 : ctx.c ctx.Q ≠ ctx.c ctx.b := by rw [hcol.2.1, ← hcol.2.2.2.1]; exact h1
      have h5 : ¬ (ctx.c ctx.u ≠ ctx.c ctx.c_mate) := not_not.mpr hcol.2.2.1.symm
      rw [if_pos h1, if_pos h2, if_pos h3, if_pos h4, if_neg h5] at h
      change cutSize ctx.H ctx.c = cutSize ctx.K ctx.cK + 1 + 1 + 1 + 1 + 0 at h
      omega
    have hcut_new : cutSize ctx.H cH' = cutSize ctx.K cK' + 5 := by
      have h := ctx.cutSize_H_eq_add_five cH'
      rw [hrest, hcH'_P, hcH'_u, hcH'_Q, hcH'_a, hcH'_b, hcH'_c] at h
      rw [if_pos (bool_ne_not_self (ctx.c ctx.u)), if_pos (bool_not_self_ne (ctx.c ctx.u))] at h
      change cutSize ctx.H cH' = cutSize ctx.K cK' + 1 + 1 + 1 + 1 + 1 at h
      omega
    have hmaxH' : IsMaxCut ctx.H cH' := by
      have heq_cut : cutSize ctx.H cH' = cutSize ctx.H ctx.c := by omega
      intro c''; rw [heq_cut]; exact ctx.hmax c''
    -- In `cH'`, `u, a, b` all have crossing degree 3!
    have hne_col : (!(ctx.c ctx.u)) ≠ ctx.c ctx.u := bool_not_self_ne (ctx.c ctx.u)
    have hu_cdeg3 : (crossingGraph ctx.H cH').degree ctx.u = 3 := by
      have hcP : ctx.c_mate ≠ ctx.P := fun h => ctx.hdistinct.2.2.1 (by simp [h])
      have hcQ : ctx.c_mate ≠ ctx.Q := fun h => ctx.hdistinct.2.2.1 (by simp [h])
      have h3 : 3 ≤ (crossingGraph ctx.H cH').degree ctx.u := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hsub : ({ctx.P, ctx.Q, ctx.c_mate} : Finset _) ⊆
            (crossingGraph ctx.H cH').neighborFinset ctx.u := by
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rw [SimpleGraph.mem_neighborFinset]
          rcases hw with rfl | rfl | rfl
          · exact ⟨ctx.H.symm.symm _ _ ctx.hPu.1, by rw [hcH'_u, hcH'_P]; exact hne_col⟩
          · exact ⟨ctx.huQ.1, by rw [hcH'_u, hcH'_Q]; exact hne_col⟩
          · exact ⟨ctx.huc.1, by rw [hcH'_u, hcH'_c]; exact hne_col⟩
        have hcard3 : ({ctx.P, ctx.Q, ctx.c_mate} : Finset _).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hcQ.symm]; simp [ctx.hPQ, hcP.symm]
        exact hcard3 ▸ Finset.card_le_card hsub
      have hle := degree_crossing_add_noncrossing ctx.H cH' ctx.u
      have hu3 : ctx.H.degree ctx.u = 3 := ctx.hu_deg
      omega
    have ha_cdeg3 : (crossingGraph ctx.H cH').degree ctx.a = 3 := by
      have hPz : ctx.P ≠ za.1 := fun h => za.2 (by simp [h])
      have htz : ctx.t ≠ za.1 := fun h => hza_ne (Subtype.ext h.symm)
      have h3 : 3 ≤ (crossingGraph ctx.H cH').degree ctx.a := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hsub : ({ctx.P, ctx.t, za.1} : Finset _) ⊆
            (crossingGraph ctx.H cH').neighborFinset ctx.a := by
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rw [SimpleGraph.mem_neighborFinset]
          rcases hw with rfl | rfl | rfl
          · exact ⟨ctx.H.symm.symm _ _ ctx.haP.1, by rw [hcH'_a, hcH'_P]; exact hne_col⟩
          · exact ⟨ctx.H.symm.symm _ _ hta.1, by rw [hcH'_a, hcH'_t]; exact hne_col⟩
          · exact ⟨hza_adj.1, by rw [hcH'_a, hcH'_z]; exact hne_col⟩
        have hcard3 : ({ctx.P, ctx.t, za.1} : Finset _).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair htz]; simp [ctx.htP.symm, hPz]
        exact hcard3 ▸ Finset.card_le_card hsub
      have hle := degree_crossing_add_noncrossing ctx.H cH' ctx.a
      have ha3 : ctx.H.degree ctx.a = 3 := ctx.ha_deg_high.1
      omega
    have hb_cdeg3 : (crossingGraph ctx.H cH').degree ctx.b = 3 := by
      have hQz : ctx.Q ≠ za.1 := fun h => za.2 (by simp [h])
      have htz : ctx.t ≠ za.1 := fun h => hza_ne (Subtype.ext h.symm)
      have h3 : 3 ≤ (crossingGraph ctx.H cH').degree ctx.b := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hsub : ({ctx.Q, ctx.t, za.1} : Finset _) ⊆
            (crossingGraph ctx.H cH').neighborFinset ctx.b := by
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rw [SimpleGraph.mem_neighborFinset]
          rcases hw with rfl | rfl | rfl
          · exact ⟨ctx.H.symm.symm _ _ ctx.hbQ.1, by rw [hcH'_b, hcH'_Q]; exact hne_col⟩
          · exact ⟨ctx.H.symm.symm _ _ htb.1, by rw [hcH'_b, hcH'_t]; exact hne_col⟩
          · exact ⟨hzb_adj.1, by rw [hcH'_b, hcH'_z]; exact hne_col⟩
        have hcard3 : ({ctx.Q, ctx.t, za.1} : Finset _).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair htz]; simp [ctx.htQ.symm, hQz]
        exact hcard3 ▸ Finset.card_le_card hsub
      have hle := degree_crossing_add_noncrossing ctx.H cH' ctx.b
      have hb3 : ctx.H.degree ctx.b = 3 := ctx.hb_deg_high.1
      omega
    have hAdj_t_iff : ∀ w, ctx.H.Adj ctx.t w ↔ w = ctx.a ∨ w = ctx.b := by
      have hNt : ctx.H.neighborFinset ctx.t = {ctx.a, ctx.b} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rw [SimpleGraph.mem_neighborFinset]
          rcases hw with rfl | rfl
          · exact hta.1
          · exact htb.1
        · rw [Finset.card_pair ctx.hab, SimpleGraph.card_neighborFinset_eq_degree, ctx.ht_deg]
      intro w; rw [← SimpleGraph.mem_neighborFinset, hNt]; simp
    obtain ⟨p', u', q', hpq', hp'2, _, hq'2, _, hu'c2, _, hp'u', hu'q'⟩ := ctx.base.huni cH' hmaxH'
    change (crossingGraph ctx.H cH').degree u' = 2 at hu'c2
    have hcontra_pair : ∀ {p₁ q₁},
        (crossingGraph ctx.H cH').Adj p₁ u' → (crossingGraph ctx.H cH').Adj u' q₁ →
        (p₁ = ctx.P ∧ q₁ = ctx.Q) ∨ (p₁ = ctx.P ∧ q₁ = ctx.t) ∨ (p₁ = ctx.Q ∧ q₁ = ctx.t) →
        False := by
      rintro p₁ q₁ hp₁ hq₁ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rcases (ctx.hAdj_P_iff u').mp hp₁.1 with rfl | rfl
        · omega
        · rcases (ctx.hAdj_Q_iff ctx.a).mp (ctx.H.symm.symm _ _ hq₁.1) with h | h
          · exact ctx.ha_ne_u h
          · exact ctx.hab h
      · rcases (ctx.hAdj_P_iff u').mp hp₁.1 with rfl | rfl
        · rcases (hAdj_t_iff ctx.u).mp (ctx.H.symm.symm _ _ hq₁.1) with h | h
          · exact ctx.ha_ne_u h.symm
          · exact ctx.hb_ne_u h.symm
        · omega
      · rcases (ctx.hAdj_Q_iff u').mp hp₁.1 with rfl | rfl
        · rcases (hAdj_t_iff ctx.u).mp (ctx.H.symm.symm _ _ hq₁.1) with h | h
          · exact ctx.ha_ne_u h.symm
          · exact ctx.hb_ne_u h.symm
        · omega
    rcases (ctx.hports_eq p').mp hp'2 with rfl | rfl | rfl <;>
      rcases (ctx.hports_eq q').mp hq'2 with rfl | rfl | rfl
    · exact hpq' rfl
    · exact hcontra_pair hp'u' hu'q' (Or.inl ⟨rfl, rfl⟩)
    · exact hcontra_pair hp'u' hu'q' (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact hcontra_pair ((crossingGraph ctx.H cH').symm.symm _ _ hu'q')
        ((crossingGraph ctx.H cH').symm.symm _ _ hp'u') (Or.inl ⟨rfl, rfl⟩)
    · exact hpq' rfl
    · exact hcontra_pair hp'u' hu'q' (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · exact hcontra_pair ((crossingGraph ctx.H cH').symm.symm _ _ hu'q')
        ((crossingGraph ctx.H cH').symm.symm _ _ hp'u') (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact hcontra_pair ((crossingGraph ctx.H cH').symm.symm _ _ hu'q')
        ((crossingGraph ctx.H cH').symm.symm _ _ hp'u') (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · exact hpq' rfl

/-- Helper for `addPairVertex`: when `zaR ≠ zbR` and `L = addPairVertex M zaR zbR` has no low
triple inside `R`, and either at most one of `zaR, zbR` is low OR all `M`-neighbors of `zaR, zbR`
are high, the low component of `none` has size `≤ 3`. -/
private lemma addPairVertex_lowComp_none_le_three {R : Type*} [Fintype R] [DecidableEq R]
    (M : SimpleGraph R) [DecidableRel M.Adj] {zaR zbR : R} (hne : zaR ≠ zbR)
    (colR : R → Bool) (bcol : Bool)
    (hbip : ∀ r₁ r₂, M.Adj r₁ r₂ → colR r₁ ≠ colR r₂)
    (hza_col : colR zaR ≠ bcol) (hzb_col : colR zbR ≠ bcol)
    (hno_triple : ∀ r₁ r₂ r₃ : R, r₁ ≠ r₃ → M.Adj r₁ r₂ → M.Adj r₂ r₃ →
      (addPairVertex M zaR zbR).degree (some r₁) = 2 →
      (addPairVertex M zaR zbR).degree (some r₂) = 2 →
      (addPairVertex M zaR zbR).degree (some r₃) = 2 → False)
    (hlow_cond : ¬ ((addPairVertex M zaR zbR).degree (some zaR) = 2 ∧
                    (addPairVertex M zaR zbR).degree (some zbR) = 2) ∨
      ((∀ d : R, M.Adj zaR d → (addPairVertex M zaR zbR).degree (some d) ≠ 2) ∧
       (∀ d : R, M.Adj zbR d → (addPairVertex M zaR zbR).degree (some d) ≠ 2))) :
    let L := addPairVertex M zaR zbR
    ∀ (hdeg_none : L.degree none = 2),
      (lowCompVerts L ((lowSubgraph L).connectedComponentMk ⟨none, hdeg_none⟩)).card ≤ 3 := by
  intro L hdeg_none
  have hN_none : L.neighborFinset none = {some zaR, some zbR} := by
    ext x; rw [SimpleGraph.mem_neighborFinset]
    cases x with
    | none => simp [L, addPairVertex]
    | some r => simp [L, addPairVertex]
  have hbipL : ∀ x y : Option R, L.Adj x y →
      (match x with | none => bcol | some r => colR r) ≠
      (match y with | none => bcol | some r => colR r) := by
    intro x y hxy
    cases x with
    | none =>
      cases y with
      | none => exact hxy.elim
      | some r => rcases hxy with rfl | rfl <;> [exact hza_col.symm; exact hzb_col.symm]
    | some r₁ =>
      cases y with
      | none => rcases hxy with rfl | rfl <;> [exact hza_col; exact hzb_col]
      | some r₂ => exact hbip r₁ r₂ hxy
  -- Helper when one of `zaR, zbR` is low and the other is high.
  have hone_low : ∀ {z₁ z₂ : R}, (L.neighborFinset none = {some z₁, some z₂}) →
      colR z₁ ≠ bcol → L.degree (some z₁) = 2 → L.degree (some z₂) ≠ 2 →
      L.Adj (some z₁) none →
      (lowCompVerts L ((lowSubgraph L).connectedComponentMk ⟨none, hdeg_none⟩)).card ≤ 3 := by
    intro z₁ z₂ hN1 hz1_col hz1_deg hz2_high hz1_none
    obtain ⟨d, hd_ne, hd_adj, hNz1⟩ := exists_other_neighbor_deg_two hz1_deg hz1_none
    cases d with
    | none => exact (hd_ne rfl).elim
    | some dR =>
      by_cases hd2 : L.degree (some dR) = 2
      · have hsub : lowCompVerts L ((lowSubgraph L).connectedComponentMk ⟨none, hdeg_none⟩) ⊆
            {none, some z₁, some dR} := by
          apply lowCompVerts_subset_of_closed hdeg_none (by simp)
          intro x hx y hxy hy_deg
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl | rfl
          · have hmem : y ∈ L.neighborFinset none := (SimpleGraph.mem_neighborFinset _ _ _).mpr hxy
            rw [hN1] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with rfl | rfl
            · exact Or.inr (Or.inl rfl)
            · exact (hz2_high hy_deg).elim
          · have hmem : y ∈ L.neighborFinset (some z₁) := (SimpleGraph.mem_neighborFinset _ _ _).mpr hxy
            rw [hNz1] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inr rfl)
          · cases y with
            | none =>
              exfalso
              have hc1 := hbipL (some z₁) (some dR) hd_adj
              have hc2 := hbipL (some dR) none hxy
              exact hc2 (bool_eq_of_ne_right hc1.symm hz1_col)
            | some yR =>
              by_cases hyz : yR = z₁
              · subst hyz; exact Or.inr (Or.inl rfl)
              · exact (hno_triple z₁ dR yR (Ne.symm hyz) hd_adj hxy hz1_deg hd2 hy_deg).elim
        calc (lowCompVerts L _).card ≤ ({none, some z₁, some dR} : Finset _).card :=
              Finset.card_le_card hsub
          _ ≤ ({some z₁, some dR} : Finset _).card + 1 := Finset.card_insert_le _ _
          _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1
      · have hsub : lowCompVerts L ((lowSubgraph L).connectedComponentMk ⟨none, hdeg_none⟩) ⊆
            {none, some z₁} := by
          apply lowCompVerts_subset_of_closed hdeg_none (by simp)
          intro x hx y hxy hy_deg
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · have hmem : y ∈ L.neighborFinset none := (SimpleGraph.mem_neighborFinset _ _ _).mpr hxy
            rw [hN1] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with rfl | rfl
            · exact Or.inr rfl
            · exact (hz2_high hy_deg).elim
          · have hmem : y ∈ L.neighborFinset (some z₁) := (SimpleGraph.mem_neighborFinset _ _ _).mpr hxy
            rw [hNz1] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with rfl | rfl
            · exact Or.inl rfl
            · exact (hd2 hy_deg).elim
        calc (lowCompVerts L _).card ≤ ({none, some z₁} : Finset _).card := Finset.card_le_card hsub
          _ ≤ 2 := Finset.card_le_two
          _ ≤ 3 := by omega
  rcases hlow_cond with hnot_both | ⟨hda_high, hdb_high⟩
  · by_cases hza2 : L.degree (some zaR) = 2
    · exact hone_low hN_none hza_col hza2 (fun h => hnot_both ⟨hza2, h⟩) (Or.inl rfl)
    · by_cases hzb2 : L.degree (some zbR) = 2
      · have hN_swap : L.neighborFinset none = {some zbR, some zaR} := by
          rw [hN_none]; exact Finset.pair_comm _ _
        exact hone_low hN_swap hzb_col hzb2 hza2 (Or.inr rfl)
      · have hsub : lowCompVerts L ((lowSubgraph L).connectedComponentMk ⟨none, hdeg_none⟩) ⊆
            {none} := by
          apply lowCompVerts_subset_of_closed hdeg_none (by simp)
          intro x hx y hxy hy_deg
          rw [Finset.mem_singleton] at hx; subst hx
          have hmem : y ∈ L.neighborFinset none := (SimpleGraph.mem_neighborFinset _ _ _).mpr hxy
          rw [hN_none] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl
          · exact (hza2 hy_deg).elim
          · exact (hzb2 hy_deg).elim
        calc (lowCompVerts L _).card ≤ ({none} : Finset _).card := Finset.card_le_card hsub
          _ ≤ 3 := by simp
  · have hsub : lowCompVerts L ((lowSubgraph L).connectedComponentMk ⟨none, hdeg_none⟩) ⊆
        {none, some zaR, some zbR} := by
      apply lowCompVerts_subset_of_closed hdeg_none (by simp)
      intro x hx y hxy hy_deg
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl
      · have hmem : y ∈ L.neighborFinset none := (SimpleGraph.mem_neighborFinset _ _ _).mpr hxy
        rw [hN_none] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · cases y with
        | none => exact Or.inl rfl
        | some yR => exact (hda_high yR hxy hy_deg).elim
      · cases y with
        | none => exact Or.inl rfl
        | some yR => exact (hdb_high yR hxy hy_deg).elim
    calc (lowCompVerts L _).card ≤ ({none, some zaR, some zbR} : Finset _).card :=
          Finset.card_le_card hsub
      _ ≤ ({some zaR, some zbR} : Finset _).card + 1 := Finset.card_insert_le _ _
      _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1

/-- Vertex type of `J - {a, b, t}` in Subcase 2.2. -/
private abbrev Case22RVert (ctx : EndportDistinctCtx G v) :=
  {x : ctx.KVert // x ∉ ({ctx.aK, ctx.bK, ctx.tK} : Finset ctx.KVert)}

/-- Induced subgraph `J[R]` on `R = V(K) \ {a, b, t}` in Subcase 2.2. -/
private def case22JR (ctx : EndportDistinctCtx G v) : SimpleGraph (Case22RVert ctx) where
  Adj x y := ctx.J.Adj x.1 y.1
  symm := ⟨fun _ _ h => ctx.J.symm.symm _ _ h⟩
  loopless := ⟨fun x h => ctx.J.loopless.irrefl x.1 h⟩

private instance instDecidableRelCase22JR (ctx : EndportDistinctCtx G v) :
    DecidableRel (case22JR ctx).Adj :=
  fun x y => inferInstanceAs (Decidable (ctx.J.Adj x.1 y.1))

/-- Given a minimum total dominating set `D` of `L = addPairVertex (case22JR ctx) zaR zbR` with
`D.card ≤ 2 * ctx.m - 1`, derive `False` via the 3 cases on the smaller color half of `D`. -/
private lemma endportDistinct_case2_2_from_tds (ctx : EndportDistinctCtx G v)
    (ht_white : ctx.c ctx.t ≠ ctx.c ctx.u)
    (hta : ctx.J.Adj ctx.tK ctx.aK)
    {za zb : ctx.KVert} (hza_adj : ctx.J.Adj ctx.aK za) (hzb_adj : ctx.J.Adj ctx.bK zb)
    (hza_not_abt : za ∉ ({ctx.aK, ctx.bK, ctx.tK} : Finset ctx.KVert))
    (hzb_not_abt : zb ∉ ({ctx.aK, ctx.bK, ctx.tK} : Finset ctx.KVert))
    (D : Finset (Option (Case22RVert ctx)))
    (hDcard : D.card ≤ 2 * ctx.m - 1)
    (hDtds : IsTotalDominatingSet
      (addPairVertex (case22JR ctx) ⟨za, hza_not_abt⟩ ⟨zb, hzb_not_abt⟩) D) :
    False := by
  obtain ⟨_, hm_ge2, _, hcol, _, _, _, _, _⟩ := endportDistinct_frozen_core ctx
  have hza_col : ctx.cK za ≠ ctx.c ctx.u := fun h => hza_adj.2 (hcol.1.trans h.symm)
  have hzb_col : ctx.cK zb ≠ ctx.c ctx.u := fun h => hzb_adj.2 (hcol.2.1.trans h.symm)
  let zaR : Case22RVert ctx := ⟨za, hza_not_abt⟩
  let zbR : Case22RVert ctx := ⟨zb, hzb_not_abt⟩
  let colL : Option (Case22RVert ctx) → Bool := fun x => match x with
    | none => ctx.c ctx.u
    | some r => ctx.cK r.1
  have hbipL : ∀ x y, (addPairVertex (case22JR ctx) zaR zbR).Adj x y → colL x ≠ colL y := by
    intro x y hxy
    cases x with
    | none =>
      cases y with
      | none => exact hxy.elim
      | some r => rcases hxy with rfl | rfl <;> [exact hza_col.symm; exact hzb_col.symm]
    | some r₁ =>
      cases y with
      | none => rcases hxy with rfl | rfl <;> [exact hza_col; exact hzb_col]
      | some r₂ => exact hxy.2
  let D_B := D.filter (fun w => colL w = ctx.c ctx.u)
  let D_W := D.filter (fun w => colL w ≠ ctx.c ctx.u)
  have hsplit : D_B.card + D_W.card = D.card := by
    have hdisj : Disjoint D_B D_W := by
      rw [Finset.disjoint_left]
      intro w h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext w
    simp only [D_B, D_W, Finset.mem_union, Finset.mem_filter]
    by_cases h : colL w = ctx.c ctx.u <;> simp [h]
  by_cases hDB_le : D_B.card ≤ ctx.m - 1
  · by_cases hnone_in : none ∈ D_B
    · let D_R : Finset (Case22RVert ctx) := Finset.univ.filter (fun r => some r ∈ D_B)
      have hDR_card : D_R.card + 1 ≤ D_B.card := by
        have hsub : insert (none : Option (Case22RVert ctx)) (D_R.map ⟨some, Option.some_injective _⟩) ⊆ D_B := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk] at hx
          rcases hx with rfl | ⟨r, hr, rfl⟩
          · exact hnone_in
          · exact (Finset.mem_filter.mp hr).2
        have hnot : (none : Option (Case22RVert ctx)) ∉ D_R.map ⟨some, Option.some_injective _⟩ := by simp
        calc D_R.card + 1
            = (D_R.map ⟨some, Option.some_injective _⟩).card + 1 := by simp
          _ = (insert (none : Option (Case22RVert ctx)) (D_R.map ⟨some, Option.some_injective _⟩)).card :=
              (Finset.card_insert_of_notMem hnot).symm
          _ ≤ D_B.card := Finset.card_le_card hsub
      let embH : Case22RVert ctx ↪ {y : V | y ≠ v} :=
        ⟨fun r => r.1.1, fun _ _ h => Subtype.ext (Subtype.ext h)⟩
      let SH : Finset {y : V | y ≠ v} := insert ctx.a (insert ctx.b (D_R.map embH))
      have hSH_card : SH.card ≤ ctx.m := by
        calc SH.card ≤ (insert ctx.b (D_R.map embH)).card + 1 := Finset.card_insert_le _ _
          _ ≤ (D_R.map embH).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
          _ = D_R.card + 2 := by simp
          _ ≤ ctx.m := by omega
      have hSH_iso : IsK12IsolatingSet ctx.H SH := by
        have hblack : ∀ x : {y : V | y ≠ v}, (x ∉ SH ∧ ∀ s ∈ SH, ¬ ctx.H.Adj s x) →
            ctx.c x = ctx.c ctx.u := by
          intro x ⟨hxnot, hno⟩
          have hxP : x ≠ ctx.P := fun h => hno ctx.a (Finset.mem_insert_self _ _)
            (h ▸ ctx.H.symm.symm _ _ ctx.haP.1)
          have hxQ : x ≠ ctx.Q := fun h => hno ctx.b
            (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
            (h ▸ ctx.H.symm.symm _ _ ctx.hbQ.1)
          have hxt : x ≠ ctx.t := fun h => hno ctx.a (Finset.mem_insert_self _ _)
            (h ▸ ctx.H.symm.symm _ _ hta.1)
          have hxa : x ≠ ctx.a := fun h => hxnot (h ▸ Finset.mem_insert_self _ _)
          have hxb : x ≠ ctx.b := fun h => hxnot (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          by_cases hxu : x = ctx.u
          · rw [hxu]
          · by_contra hcol_x
            let xK : ctx.KVert := ⟨x, by simp [hxP, hxu, hxQ]⟩
            have hxK_a : xK ≠ ctx.aK := fun h => hxa (congrArg Subtype.val h)
            have hxK_b : xK ≠ ctx.bK := fun h => hxb (congrArg Subtype.val h)
            have hxK_t : xK ≠ ctx.tK := fun h => hxt (congrArg Subtype.val h)
            let xR : Case22RVert ctx := ⟨xK, by simp [hxK_a, hxK_b, hxK_t]⟩
            obtain ⟨s, hsD, hsx⟩ := hDtds (some xR)
            cases s with
            | none =>
              rcases hsx with h1 | h2
              · have hx_za : x = za.1 := congrArg (fun r : Case22RVert ctx => r.1.1) h1
                exact hno ctx.a (Finset.mem_insert_self _ _) (hx_za ▸ hza_adj.1)
              · have hx_zb : x = zb.1 := congrArg (fun r : Case22RVert ctx => r.1.1) h2
                exact hno ctx.b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
                  (hx_zb ▸ hzb_adj.1)
            | some sR =>
              have hs_col : colL (some sR) = ctx.c ctx.u :=
                bool_eq_of_ne_right (hbipL (some sR) (some xR) hsx) hcol_x
              have hs_DR : sR ∈ D_R :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨hsD, hs_col⟩⟩
              exact hno (embH sR) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_map.mpr ⟨sR, hs_DR, rfl⟩))) hsx.1
        intro x hx y z hy hz hxy hxz
        exact maxCut_noncrossing_matching ctx.base.hsubcubicH ctx.hmax
          ⟨hxy, (hblack x hx).trans (hblack y hy).symm⟩
          ⟨hxz, (hblack x hx).trans (hblack z hz).symm⟩
      have hle := k12IsolationNumber_le hSH_iso
      have hnot_crit : k12IsolationNumber G ≤ k12IsolationNumber ctx.H := ctx.base.hnot_crit
      dsimp [EndportDistinctCtx.m] at hSH_card hm_ge2
      omega
    · let D_R : Finset (Case22RVert ctx) := Finset.univ.filter (fun r => some r ∈ D_B)
      have hDR_card : D_R.card ≤ D_B.card := by
        have hsub : D_R.map ⟨some, Option.some_injective _⟩ ⊆ D_B := by
          intro x hx
          simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx
          obtain ⟨r, hr, rfl⟩ := hx; exact (Finset.mem_filter.mp hr).2
        calc D_R.card = (D_R.map ⟨some, Option.some_injective _⟩).card := by simp
          _ ≤ D_B.card := Finset.card_le_card hsub
      let embG : Case22RVert ctx ↪ V :=
        ⟨fun r => r.1.1.1, fun _ _ h => Subtype.ext (Subtype.ext (Subtype.ext h))⟩
      let SG : Finset V := insert v (D_R.map embG)
      have hSG_card : SG.card ≤ ctx.m := by
        calc SG.card ≤ (D_R.map embG).card + 1 := Finset.card_insert_le _ _
          _ = D_R.card + 1 := by simp
          _ ≤ ctx.m := by omega
      have hSG_iso : IsK12IsolatingSet G SG := by
        have hblack : ∀ x : V, (x ∉ SG ∧ ∀ s ∈ SG, ¬ G.Adj s x) →
            ∃ hx : x ≠ v, ctx.c ⟨x, hx⟩ = ctx.c ctx.u := by
          intro x ⟨hxnot, hno⟩
          have hxv : x ≠ v := fun h => hxnot (h ▸ Finset.mem_insert_self _ _)
          refine ⟨hxv, ?_⟩
          let xH : {y : V | y ≠ v} := ⟨x, hxv⟩
          have hxP : xH ≠ ctx.P := fun h => by
            have heq : ctx.P.1 = x := (congrArg Subtype.val h).symm
            exact hno v (Finset.mem_insert_self _ _) (heq ▸ (ctx.base.hdegH_two_iff ctx.P).mp ctx.hP_deg)
          have hxQ : xH ≠ ctx.Q := fun h => by
            have heq : ctx.Q.1 = x := (congrArg Subtype.val h).symm
            exact hno v (Finset.mem_insert_self _ _) (heq ▸ (ctx.base.hdegH_two_iff ctx.Q).mp ctx.hQ_deg)
          have hxt : xH ≠ ctx.t := fun h => by
            have heq : ctx.t.1 = x := (congrArg Subtype.val h).symm
            exact hno v (Finset.mem_insert_self _ _) (heq ▸ (ctx.base.hdegH_two_iff ctx.t).mp ctx.ht_deg)
          by_cases hxu : xH = ctx.u
          · change ctx.c xH = ctx.c ctx.u; rw [hxu]
          · by_cases hxa : xH = ctx.a
            · change ctx.c xH = ctx.c ctx.u; rw [hxa]; exact hcol.1
            · by_cases hxb : xH = ctx.b
              · change ctx.c xH = ctx.c ctx.u; rw [hxb]; exact hcol.2.1
              · by_contra hcol_x
                let xK : ctx.KVert := ⟨xH, by simp [hxP, hxu, hxQ]⟩
                have hxK_a : xK ≠ ctx.aK := fun h => hxa (congrArg Subtype.val h)
                have hxK_b : xK ≠ ctx.bK := fun h => hxb (congrArg Subtype.val h)
                have hxK_t : xK ≠ ctx.tK := fun h => hxt (congrArg Subtype.val h)
                let xR : Case22RVert ctx := ⟨xK, by simp [hxK_a, hxK_b, hxK_t]⟩
                obtain ⟨s, hsD, hsx⟩ := hDtds (some xR)
                cases s with
                | none => exact hnone_in (Finset.mem_filter.mpr ⟨hsD, rfl⟩)
                | some sR =>
                  have hs_col : colL (some sR) = ctx.c ctx.u :=
                    bool_eq_of_ne_right (hbipL (some sR) (some xR) hsx) hcol_x
                  have hs_DR : sR ∈ D_R :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨hsD, hs_col⟩⟩
                  exact hno (embG sR) (Finset.mem_insert_of_mem
                    (Finset.mem_map.mpr ⟨sR, hs_DR, rfl⟩)) hsx.1
        intro x hx y z hy hz hxy hxz
        obtain ⟨hxv, hcx⟩ := hblack x hx
        obtain ⟨hyv, hcy⟩ := hblack y hy
        obtain ⟨hzv, hcz⟩ := hblack z hz
        exact congrArg Subtype.val (maxCut_noncrossing_matching ctx.base.hsubcubicH ctx.hmax
          ⟨(show ctx.H.Adj ⟨x, hxv⟩ ⟨y, hyv⟩ from hxy), hcx.trans hcy.symm⟩
          ⟨(show ctx.H.Adj ⟨x, hxv⟩ ⟨z, hzv⟩ from hxz), hcx.trans hcz.symm⟩)
      have hle := k12IsolationNumber_le hSG_iso
      dsimp [EndportDistinctCtx.m] at hSG_card hm_ge2
      omega
  · have hDW_le : D_W.card ≤ ctx.m - 1 := by omega
    let D_R : Finset (Case22RVert ctx) := Finset.univ.filter (fun r => some r ∈ D_W)
    have hDR_card : D_R.card ≤ D_W.card := by
      have hsub : D_R.map ⟨some, Option.some_injective _⟩ ⊆ D_W := by
        intro x hx
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx
        obtain ⟨r, hr, rfl⟩ := hx; exact (Finset.mem_filter.mp hr).2
      calc D_R.card = (D_R.map ⟨some, Option.some_injective _⟩).card := by simp
        _ ≤ D_W.card := Finset.card_le_card hsub
    let embH : Case22RVert ctx ↪ {y : V | y ≠ v} :=
      ⟨fun r => r.1.1, fun _ _ h => Subtype.ext (Subtype.ext h)⟩
    obtain ⟨s₀, hs₀D, hs₀_adj⟩ := hDtds none
    have hza_or_zb : zaR ∈ D_R ∨ zbR ∈ D_R := by
      cases s₀ with
      | none => exact hs₀_adj.elim
      | some r₀ =>
        rcases hs₀_adj with rfl | rfl
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨hs₀D, hza_col⟩⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨hs₀D, hzb_col⟩⟩)
    have hwhite_contra : ∀ (p_add : {y : V | y ≠ v}),
        ctx.H.Adj p_add ctx.u →
        (ctx.H.Adj p_add ctx.a ∨ zaR ∈ D_R) →
        (ctx.H.Adj p_add ctx.b ∨ zbR ∈ D_R) → False := by
      intro p_add hpu ha_cov hb_cov
      let SH : Finset {y : V | y ≠ v} := insert p_add (D_R.map embH)
      have hSH_card : SH.card ≤ ctx.m := by
        calc SH.card ≤ (D_R.map embH).card + 1 := Finset.card_insert_le _ _
          _ = D_R.card + 1 := by simp
          _ ≤ ctx.m := by omega
      have hSH_iso : IsK12IsolatingSet ctx.H SH := by
        have hwhite : ∀ x : {y : V | y ≠ v}, (x ∉ SH ∧ ∀ s ∈ SH, ¬ ctx.H.Adj s x) →
            ctx.c x ≠ ctx.c ctx.u := by
          intro x ⟨_, hno⟩
          have hxu : x ≠ ctx.u := fun h => hno p_add (Finset.mem_insert_self _ _) (h ▸ hpu)
          have hxa : x ≠ ctx.a := by
            rintro rfl
            rcases ha_cov with h1 | h2
            · exact hno p_add (Finset.mem_insert_self _ _) h1
            · exact hno (embH zaR) (Finset.mem_insert_of_mem
                (Finset.mem_map.mpr ⟨zaR, h2, rfl⟩)) (ctx.H.symm.symm _ _ hza_adj.1)
          have hxb : x ≠ ctx.b := by
            rintro rfl
            rcases hb_cov with h1 | h2
            · exact hno p_add (Finset.mem_insert_self _ _) h1
            · exact hno (embH zbR) (Finset.mem_insert_of_mem
                (Finset.mem_map.mpr ⟨zbR, h2, rfl⟩)) (ctx.H.symm.symm _ _ hzb_adj.1)
          by_cases hxP : x = ctx.P
          · rw [hxP]; exact hcol.2.2.2.2
          · by_cases hxQ : x = ctx.Q
            · rw [hxQ, ← hcol.2.2.2.1]; exact hcol.2.2.2.2
            · by_cases hxt : x = ctx.t
              · rw [hxt]; exact ht_white
              · intro hcol_x
                let xK : ctx.KVert := ⟨x, by simp [hxP, hxu, hxQ]⟩
                have hxK_a : xK ≠ ctx.aK := fun h => hxa (congrArg Subtype.val h)
                have hxK_b : xK ≠ ctx.bK := fun h => hxb (congrArg Subtype.val h)
                have hxK_t : xK ≠ ctx.tK := fun h => hxt (congrArg Subtype.val h)
                let xR : Case22RVert ctx := ⟨xK, by simp [hxK_a, hxK_b, hxK_t]⟩
                obtain ⟨s, hsD, hsx⟩ := hDtds (some xR)
                cases s with
                | none => exact hbipL none (some xR) hsx hcol_x.symm
                | some sR =>
                  have hs_col : colL (some sR) ≠ ctx.c ctx.u := fun h =>
                    (hbipL (some sR) (some xR) hsx) (h.trans hcol_x.symm)
                  have hs_DR : sR ∈ D_R :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨hsD, hs_col⟩⟩
                  exact hno (embH sR) (Finset.mem_insert_of_mem
                    (Finset.mem_map.mpr ⟨sR, hs_DR, rfl⟩)) hsx.1
        intro x hx y z hy hz hxy hxz
        exact maxCut_noncrossing_matching ctx.base.hsubcubicH ctx.hmax
          ⟨hxy, bool_eq_of_ne_ne (hwhite x hx) (hwhite y hy)⟩
          ⟨hxz, bool_eq_of_ne_ne (hwhite x hx) (hwhite z hz)⟩
      have hle := k12IsolationNumber_le hSH_iso
      have hnot_crit : k12IsolationNumber G ≤ k12IsolationNumber ctx.H := ctx.base.hnot_crit
      dsimp [EndportDistinctCtx.m] at hSH_card hm_ge2
      omega
    rcases hza_or_zb with hza_in | hzb_in
    · exact hwhite_contra ctx.Q (ctx.H.symm.symm _ _ ctx.huQ.1) (Or.inr hza_in) (Or.inl ctx.hbQ.1)
    · exact hwhite_contra ctx.P ctx.hPu.1 (Or.inl ctx.haP.1) (Or.inr hzb_in)

/-- Core of Subcase 2.2: assuming `z_a ≠ z_b` and that EITHER at most one of `z_a, z_b` has
`J`-degree 2, OR both `z_a, z_b` have `J`-degree 2 and their other `J`-neighbors `d_a, d_b` both
have `J`-degree 3, construct `L = addPairVertex (case22JR ctx) zaR zbR` of order `4m - 2`,
apply `hy_bound`, and derive `False`. -/
private lemma endportDistinct_case2_2_core (ctx : EndportDistinctCtx G v) (hHY : HYHypothesis)
    (ht_white : ctx.c ctx.t ≠ ctx.c ctx.u)
    (hta : ctx.J.Adj ctx.tK ctx.aK) (htb : ctx.J.Adj ctx.tK ctx.bK)
    {za zb : ctx.KVert} (hza_ne_t : za ≠ ctx.tK) (hza_adj : ctx.J.Adj ctx.aK za)
    (hzb_ne_t : zb ≠ ctx.tK) (hzb_adj : ctx.J.Adj ctx.bK zb) (hza_ne_zb : za ≠ zb)
    (hlow_cond : ¬ (ctx.J.degree za = 2 ∧ ctx.J.degree zb = 2) ∨
      ((∀ d : ctx.KVert, ctx.J.Adj za d → d ≠ ctx.aK → ctx.J.degree d = 3) ∧
       (∀ d : ctx.KVert, ctx.J.Adj zb d → d ≠ ctx.bK → ctx.J.degree d = 3))) :
    False := by
  obtain ⟨hcardK, hm_ge2, hdK, hcol, _, _, _, hconnJ, hminJ⟩ := endportDistinct_frozen_core ctx
  have hdeg_p := ctx.hJ_deg_ports
  have hza_col : ctx.cK za ≠ ctx.c ctx.u := fun h => hza_adj.2 (hcol.1.trans h.symm)
  have hzb_col : ctx.cK zb ≠ ctx.c ctx.u := fun h => hzb_adj.2 (hcol.2.1.trans h.symm)
  have hza_a : za ≠ ctx.aK := fun h => hza_col (h ▸ hcol.1)
  have hza_b : za ≠ ctx.bK := fun h => hza_col (h ▸ hcol.2.1)
  have hzb_a : zb ≠ ctx.aK := fun h => hzb_col (h ▸ hcol.1)
  have hzb_b : zb ≠ ctx.bK := fun h => hzb_col (h ▸ hcol.2.1)
  have hza_not_abt : za ∉ ({ctx.aK, ctx.bK, ctx.tK} : Finset ctx.KVert) := by
    simp [hza_a, hza_b, hza_ne_t]
  have hzb_not_abt : zb ∉ ({ctx.aK, ctx.bK, ctx.tK} : Finset ctx.KVert) := by
    simp [hzb_a, hzb_b, hzb_ne_t]
  have hc_not_abt : ctx.c_mateK ∉ ({ctx.aK, ctx.bK, ctx.tK} : Finset ctx.KVert) := by
    simp [hdK.2.1.symm, hdK.2.2.1.symm, hdK.2.2.2.2.2]
  have hNa : ctx.J.neighborFinset ctx.aK = {ctx.tK, za} := by
    symm; apply Finset.eq_of_subset_of_card_le
    · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [SimpleGraph.mem_neighborFinset]
      rcases hw with rfl | rfl
      · exact ctx.J.symm.symm _ _ hta
      · exact hza_adj
    · rw [Finset.card_pair hza_ne_t.symm, SimpleGraph.card_neighborFinset_eq_degree, hdeg_p.2.1]
  have hNb : ctx.J.neighborFinset ctx.bK = {ctx.tK, zb} := by
    symm; apply Finset.eq_of_subset_of_card_le
    · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [SimpleGraph.mem_neighborFinset]
      rcases hw with rfl | rfl
      · exact ctx.J.symm.symm _ _ htb
      · exact hzb_adj
    · rw [Finset.card_pair hzb_ne_t.symm, SimpleGraph.card_neighborFinset_eq_degree, hdeg_p.2.2.2.1]
  have hNt : ctx.J.neighborFinset ctx.tK = {ctx.aK, ctx.bK} := by
    symm; apply Finset.eq_of_subset_of_card_le
    · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [SimpleGraph.mem_neighborFinset]
      rcases hw with rfl | rfl
      · exact hta
      · exact htb
    · rw [Finset.card_pair hdK.1, SimpleGraph.card_neighborFinset_eq_degree, hdeg_p.2.2.2.2.2.2.2]
  let zaR : Case22RVert ctx := ⟨za, hza_not_abt⟩
  let zbR : Case22RVert ctx := ⟨zb, hzb_not_abt⟩
  let cR : Case22RVert ctx := ⟨ctx.c_mateK, hc_not_abt⟩
  have hzaR_ne_zbR : zaR ≠ zbR := fun h => hza_ne_zb (congrArg Subtype.val h)
  let L : SimpleGraph (Option (Case22RVert ctx)) := addPairVertex (case22JR ctx) zaR zbR
  have hcardL : Fintype.card (Option (Case22RVert ctx)) = 4 * ctx.m - 2 := by
    have hcardR : Fintype.card (Case22RVert ctx) = 4 * ctx.m - 3 := by
      have h3 : ({ctx.aK, ctx.bK, ctx.tK} : Finset ctx.KVert).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hdK.2.2.2.2.1]
        simp [hdK.1, hdK.2.2.2.1]
      have h1 : Fintype.card (Case22RVert ctx) =
          (Finset.univ \ ({ctx.aK, ctx.bK, ctx.tK} : Finset _)).card := by
        rw [Fintype.card_subtype]; congr 1; ext x; simp
      rw [h1, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcardK, h3]
    rw [Fintype.card_option, hcardR]; omega
  have hN_none : L.neighborFinset none = {some zaR, some zbR} := by
    ext x; rw [SimpleGraph.mem_neighborFinset]
    cases x with
    | none => simp [L, addPairVertex]
    | some r => simp [L, addPairVertex]
  have hdeg_none : L.degree none = 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hN_none, Finset.card_pair]
    exact fun h => hzaR_ne_zbR (Option.some.inj h)
  have hdeg_some : ∀ r : Case22RVert ctx, L.degree (some r) = ctx.J.degree r.1 := by
    intro r
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij
      (fun x _ => match x with
        | none => if r = zaR then ctx.aK else ctx.bK
        | some r' => r'.1) ?_ ?_ ?_
    · intro x hx
      rw [SimpleGraph.mem_neighborFinset] at hx ⊢
      cases x with
      | none =>
        rcases hx with rfl | rfl
        · simp only [↓reduceIte]; exact ctx.J.symm.symm _ _ hza_adj
        · simp only [hzaR_ne_zbR.symm, ↓reduceIte]; exact ctx.J.symm.symm _ _ hzb_adj
      | some r' => exact hx
    · intro x₁ _ x₂ _ heq
      cases x₁ with
      | none =>
        cases x₂ with
        | none => rfl
        | some r₂ =>
          exfalso
          by_cases hr : r = zaR
          · rw [if_pos hr] at heq; exact r₂.2 (by simp [← heq])
          · rw [if_neg hr] at heq; exact r₂.2 (by simp [← heq])
      | some r₁ =>
        cases x₂ with
        | none =>
          exfalso
          by_cases hr : r = zaR
          · rw [if_pos hr] at heq; exact r₁.2 (by simp [heq])
          · rw [if_neg hr] at heq; exact r₁.2 (by simp [heq])
        | some r₂ => exact congrArg some (Subtype.ext heq)
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      by_cases hw_abt : w ∉ ({ctx.aK, ctx.bK, ctx.tK} : Finset ctx.KVert)
      · refine ⟨some ⟨w, hw_abt⟩, ?_, rfl⟩
        rw [SimpleGraph.mem_neighborFinset]; exact hw
      · push Not at hw_abt
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw_abt
        rcases hw_abt with rfl | rfl | rfl
        · have hr_mem : r.1 ∈ ctx.J.neighborFinset ctx.aK :=
            (SimpleGraph.mem_neighborFinset _ _ _).mpr (ctx.J.symm.symm _ _ hw)
          rw [hNa] at hr_mem; simp only [Finset.mem_insert, Finset.mem_singleton] at hr_mem
          rcases hr_mem with h1 | h2
          · exact (r.2 (by simp [h1])).elim
          · have hr_eq : r = zaR := Subtype.ext h2
            refine ⟨none, ?_, by simp [hr_eq]⟩
            rw [SimpleGraph.mem_neighborFinset]; exact Or.inl hr_eq
        · have hr_mem : r.1 ∈ ctx.J.neighborFinset ctx.bK :=
            (SimpleGraph.mem_neighborFinset _ _ _).mpr (ctx.J.symm.symm _ _ hw)
          rw [hNb] at hr_mem; simp only [Finset.mem_insert, Finset.mem_singleton] at hr_mem
          rcases hr_mem with h1 | h2
          · exact (r.2 (by simp [h1])).elim
          · have hr_eq : r = zbR := Subtype.ext h2
            refine ⟨none, ?_, by simp [hr_eq, hzaR_ne_zbR.symm]⟩
            rw [SimpleGraph.mem_neighborFinset]; exact Or.inr hr_eq
        · have hr_mem : r.1 ∈ ctx.J.neighborFinset ctx.tK :=
            (SimpleGraph.mem_neighborFinset _ _ _).mpr (ctx.J.symm.symm _ _ hw)
          rw [hNt] at hr_mem; simp only [Finset.mem_insert, Finset.mem_singleton] at hr_mem
          rcases hr_mem with h1 | h2
          · exact (r.2 (by simp [h1])).elim
          · exact (r.2 (by simp [h2])).elim
  have hminL : ∀ x : Option (Case22RVert ctx), 2 ≤ L.degree x := by
    intro x; cases x with
    | none => omega
    | some r => rw [hdeg_some]; exact hminJ r.1
  have hconnL : L.Connected := by
    have : Nonempty (Option (Case22RVert ctx)) := ⟨none⟩
    let f : ctx.KVert → Option (Case22RVert ctx) := fun x =>
      if hx : x ∉ ({ctx.aK, ctx.bK, ctx.tK} : Finset ctx.KVert) then some ⟨x, hx⟩ else none
    have hstep : ∀ x y : ctx.KVert, ctx.J.Adj x y → L.Reachable (f x) (f y) := by
      intro x y hxy
      by_cases hx : x ∉ ({ctx.aK, ctx.bK, ctx.tK} : Finset ctx.KVert) <;>
        by_cases hy : y ∉ ({ctx.aK, ctx.bK, ctx.tK} : Finset ctx.KVert)
      · simp only [f, hx, hy]; exact SimpleGraph.Adj.reachable hxy
      · simp only [f, hx, hy, ↓reduceDIte]
        push Not at hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · have hmem : x ∈ ctx.J.neighborFinset ctx.aK :=
            (SimpleGraph.mem_neighborFinset _ _ _).mpr (ctx.J.symm.symm _ _ hxy)
          rw [hNa] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h1 | h2
          · exact (hx (by simp [h1])).elim
          · exact SimpleGraph.Adj.reachable (show L.Adj (some ⟨x, hx⟩) none from Or.inl (Subtype.ext h2))
        · have hmem : x ∈ ctx.J.neighborFinset ctx.bK :=
            (SimpleGraph.mem_neighborFinset _ _ _).mpr (ctx.J.symm.symm _ _ hxy)
          rw [hNb] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h1 | h2
          · exact (hx (by simp [h1])).elim
          · exact SimpleGraph.Adj.reachable (show L.Adj (some ⟨x, hx⟩) none from Or.inr (Subtype.ext h2))
        · have hmem : x ∈ ctx.J.neighborFinset ctx.tK :=
            (SimpleGraph.mem_neighborFinset _ _ _).mpr (ctx.J.symm.symm _ _ hxy)
          rw [hNt] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h1 | h2
          · exact (hx (by simp [h1])).elim
          · exact (hx (by simp [h2])).elim
      · simp only [f, hx, hy, ↓reduceDIte]
        push Not at hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · have hmem : y ∈ ctx.J.neighborFinset ctx.aK :=
            (SimpleGraph.mem_neighborFinset _ _ _).mpr hxy
          rw [hNa] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h1 | h2
          · exact (hy (by simp [h1])).elim
          · exact SimpleGraph.Adj.reachable (show L.Adj none (some ⟨y, hy⟩) from Or.inl (Subtype.ext h2))
        · have hmem : y ∈ ctx.J.neighborFinset ctx.bK :=
            (SimpleGraph.mem_neighborFinset _ _ _).mpr hxy
          rw [hNb] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h1 | h2
          · exact (hy (by simp [h1])).elim
          · exact SimpleGraph.Adj.reachable (show L.Adj none (some ⟨y, hy⟩) from Or.inr (Subtype.ext h2))
        · have hmem : y ∈ ctx.J.neighborFinset ctx.tK :=
            (SimpleGraph.mem_neighborFinset _ _ _).mpr hxy
          rw [hNt] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h1 | h2
          · exact (hy (by simp [h1])).elim
          · exact (hy (by simp [h2])).elim
      · simp only [f, hx, hy, ↓reduceDIte]; exact SimpleGraph.Reachable.refl none
    have hwalk : ∀ {s t : ctx.KVert}, ctx.J.Walk s t → L.Reachable (f s) (f t) := by
      intro s t p
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | cons h _ ih => exact (hstep _ _ h).trans ih
    refine ⟨fun x y => ?_⟩
    have hex : ∀ z : Option (Case22RVert ctx), ∃ k : ctx.KVert, f k = z := by
      intro z; cases z with
      | none => exact ⟨ctx.aK, by dsimp [f]; rw [dif_neg (by simp)]⟩
      | some r => exact ⟨r.1, by dsimp [f]; rw [dif_pos r.2]⟩
    obtain ⟨kx, hkx⟩ := hex x; obtain ⟨ky, hky⟩ := hex y
    obtain ⟨p⟩ := hconnJ.preconnected kx ky
    rw [← hkx, ← hky]; exact hwalk p
  have hno_triple_R : ∀ r₁ r₂ r₃ : Case22RVert ctx, r₁ ≠ r₃ →
      (case22JR ctx).Adj r₁ r₂ → (case22JR ctx).Adj r₂ r₃ →
      L.degree (some r₁) = 2 → L.degree (some r₂) = 2 → L.degree (some r₃) = 2 → False := by
    intro r₁ r₂ r₃ h13 h12 h23 hd1 hd2 hd3
    rw [hdeg_some] at hd1 hd2 hd3
    have hord : ∀ r : Case22RVert ctx, ctx.H.degree r.1.1 = 3 ∧
        (crossingGraph ctx.H ctx.c).degree r.1.1 = ctx.J.degree r.1 := by
      intro r
      have hr_a : r.1 ≠ ctx.aK := fun h => r.2 (by simp [h])
      have hr_b : r.1 ≠ ctx.bK := fun h => r.2 (by simp [h])
      have hr_t : r.1 ≠ ctx.tK := fun h => r.2 (by simp [h])
      have h3 : ctx.H.degree r.1.1 = 3 := by
        rcases ctx.base.hdegH_two_or_three r.1.1 with h2 | h3
        · rcases (ctx.hports_eq r.1.1).mp h2 with hP | hQ | ht
          · exact (r.1.2 (by simp [hP])).elim
          · exact (r.1.2 (by simp [hQ])).elim
          · exact (hr_t (Subtype.ext ht)).elim
        · exact h3
      have hc : (crossingGraph ctx.H ctx.c).degree r.1.1 = ctx.J.degree r.1 := by
        have h := ctx.hJ_deg r.1; simp only [hr_a, hr_b, or_self, ↓reduceIte, Nat.sub_zero] at h
        omega
      exact ⟨h3, hc⟩
    have ho1 := hord r₁; have ho2 := hord r₂; have ho3 := hord r₃
    have htr := maxCut_noleaf_triple_type ctx.base.htfH ctx.base.hdegH_two_or_three
      ctx.base.hports_indep ctx.base.hnoleaf ctx.hmax
      (fun h => h13 (Subtype.ext (Subtype.ext h))) h12 h23
      (ho1.2.trans hd1) (ho2.2.trans hd2) (ho3.2.trans hd3)
    rcases htr with ⟨_, h2, _⟩ | ⟨h1, _, _⟩
    · change ctx.H.degree r₂.1.1 = 2 at h2; omega
    · change ctx.H.degree r₁.1.1 = 2 at h1; omega
  have hhighL : ∃ w : Option (Case22RVert ctx), 3 ≤ L.degree w := by
    have hdcR : L.degree (some cR) = 2 := by rw [hdeg_some]; exact hdeg_p.2.2.2.2.2.1
    obtain ⟨w₁, hw₁⟩ := Finset.card_pos.mp
      (by rw [SimpleGraph.card_neighborFinset_eq_degree, hdcR]; omega : 0 < (L.neighborFinset (some cR)).card)
    rw [SimpleGraph.mem_neighborFinset] at hw₁
    obtain ⟨w₂, hw₁₂, hw₂, _⟩ := exists_other_neighbor_deg_two hdcR hw₁
    cases w₁ with
    | none =>
      rcases hw₁ with h1 | h2
      · exact (hza_col (by rw [show ctx.cK za = ctx.cK cR.1 from congrArg (fun r : Case22RVert ctx => ctx.cK r.1) h1.symm]; exact hcol.2.2.1)).elim
      · exact (hzb_col (by rw [show ctx.cK zb = ctx.cK cR.1 from congrArg (fun r : Case22RVert ctx => ctx.cK r.1) h2.symm]; exact hcol.2.2.1)).elim
    | some r₁ =>
      cases w₂ with
      | none =>
        rcases hw₂ with h1 | h2
        · exact (hza_col (by rw [show ctx.cK za = ctx.cK cR.1 from congrArg (fun r : Case22RVert ctx => ctx.cK r.1) h1.symm]; exact hcol.2.2.1)).elim
        · exact (hzb_col (by rw [show ctx.cK zb = ctx.cK cR.1 from congrArg (fun r : Case22RVert ctx => ctx.cK r.1) h2.symm]; exact hcol.2.2.1)).elim
      | some r₂ =>
        by_contra hno
        push Not at hno
        have hd1 : L.degree (some r₁) = 2 := by have := hminL (some r₁); have := hno (some r₁); omega
        have hd2 : L.degree (some r₂) = 2 := by have := hminL (some r₂); have := hno (some r₂); omega
        exact hno_triple_R r₁ cR r₂ (fun h => hw₁₂ (congrArg some h.symm))
          (ctx.J.symm.symm _ _ hw₁) hw₂ hd1 hdcR hd2
  let C_star : (lowSubgraph L).ConnectedComponent :=
    (lowSubgraph L).connectedComponentMk ⟨none, hdeg_none⟩
  have hC_star_le3 : (lowCompVerts L C_star).card ≤ 3 := by
    apply addPairVertex_lowComp_none_le_three (case22JR ctx) hzaR_ne_zbR (fun r => ctx.cK r.1) (ctx.c ctx.u)
      (fun _ _ h => h.2) hza_col hzb_col hno_triple_R _ hdeg_none
    rcases hlow_cond with hnot_both | ⟨hda_high, hdb_high⟩
    · left; rw [hdeg_some, hdeg_some]; exact hnot_both
    · right
      refine ⟨fun d had hd2 => ?_, fun d hbd hd2 => ?_⟩
      · have hda : d.1 ≠ ctx.aK := fun h => d.2 (by simp [h])
        have h3 := hda_high d.1 had hda
        rw [hdeg_some] at hd2; omega
      · have hdb : d.1 ≠ ctx.bK := fun h => d.2 (by simp [h])
        have h3 := hdb_high d.1 hbd hdb
        rw [hdeg_some] at hd2; omega
  have hother_le2 : ∀ C : (lowSubgraph L).ConnectedComponent, C ≠ C_star →
      (lowCompVerts L C).card ≤ 2 := by
    intro C hCne
    apply lowCompVerts_card_le_two_of_no_triple_in
    intro x hx y z hxy hxz hdy hdz
    have hx_deg : L.degree x = 2 := lowCompVerts_degree_eq_two hx
    have hnone_not_in : none ∉ lowCompVerts L C := by
      intro hmem; exact hCne ((mem_lowCompVerts L C none).mp hmem).2.symm
    have hmem_of_adj : ∀ w : Option (Case22RVert ctx), L.Adj x w → L.degree w = 2 → w ∈ lowCompVerts L C := by
      intro w hxw hw_deg
      obtain ⟨_, hxc⟩ := (mem_lowCompVerts L C x).mp hx
      rw [mem_lowCompVerts]
      refine ⟨hw_deg, ?_⟩
      rw [← hxc]
      exact (SimpleGraph.ConnectedComponent.eq.mpr
        (SimpleGraph.Adj.reachable (show (lowSubgraph L).Adj ⟨x, hx_deg⟩ ⟨w, hw_deg⟩ from hxw))).symm
    have hy_in := hmem_of_adj y hxy hdy
    have hz_in := hmem_of_adj z hxz hdz
    cases x with
    | none => exact (hnone_not_in hx).elim
    | some rx =>
      cases y with
      | none => exact (hnone_not_in hy_in).elim
      | some ry =>
        cases z with
        | none => exact (hnone_not_in hz_in).elim
        | some rz =>
          by_contra hne
          exact hno_triple_R ry rx rz (fun h => hne (congrArg some h))
            (ctx.J.symm.symm _ _ hxy) hxz hdy hx_deg hdz
  have hatMostOne : ∀ C₁ C₂ : (lowSubgraph L).ConnectedComponent,
      4 ≤ (lowCompVerts L C₁).card → 4 ≤ (lowCompVerts L C₂).card → C₁ = C₂ := by
    intro C₁ _ h1 _
    by_cases hC : C₁ = C_star
    · subst hC; omega
    · have := hother_le2 C₁ hC; omega
  have hcharge_le1 : hyChargedCount L ≤ 1 := by
    classical
    rw [hyChargedCount_eq_card_filter]
    have hsub : (componentFinset (lowSubgraph L)).filter (IsChargedLowComp L) ⊆ {C_star} := by
      intro C hC
      rw [Finset.mem_filter] at hC
      rw [Finset.mem_singleton]
      by_contra hne
      have h2 := hother_le2 C hne
      have hpos := lowCompVerts_card_pos L C
      have hc := hC.2
      unfold IsChargedLowComp at hc
      omega
    calc ((componentFinset (lowSubgraph L)).filter (IsChargedLowComp L)).card
        ≤ ({C_star} : Finset _).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton _
  have hbound := hy_bound L hHY hconnL hminL hhighL hatMostOne
  rw [hcardL] at hbound
  have hgt_le : totalDominationNumber L ≤ 2 * ctx.m - 1 := by omega
  obtain ⟨D, hDcard, hDtds⟩ := exists_totalDominationNumber_card_eq
    (hasNoIsolated_of_two_le_degree hminL)
  exact endportDistinct_case2_2_from_tds ctx ht_white hta hza_adj hzb_adj
    hza_not_abt hzb_not_abt D (hDcard.le.trans hgt_le) hDtds

/-- Helper for Subcase 2.2: if `z_a` and `z_b` are both low in `J`, switching `C_6 ∪ {z_a}` in `H`
shows that `z_a - z_b` is a noncrossing edge in `H`, and any low `J`-neighbor `d ≠ aK` of `z_a`
must equal `c_mateK`. -/
private lemma case2_2_switch_C6_za (ctx : EndportDistinctCtx G v)
    (ht_white : ctx.c ctx.t ≠ ctx.c ctx.u)
    (hta : ctx.J.Adj ctx.tK ctx.aK) (htb : ctx.J.Adj ctx.tK ctx.bK)
    {za zb : ctx.KVert} (hza_ne_t : za ≠ ctx.tK) (hza_adj : ctx.J.Adj ctx.aK za)
    (hzb_ne_t : zb ≠ ctx.tK) (hzb_adj : ctx.J.Adj ctx.bK zb) (hza_ne_zb : za ≠ zb)
    (hza_deg2 : ctx.J.degree za = 2) (hzb_deg2 : ctx.J.degree zb = 2) :
    (noncrossingGraph ctx.H ctx.c).Adj za.1 zb.1 ∧
    (∀ d : ctx.KVert, ctx.J.Adj za d → d ≠ ctx.aK → ctx.J.degree d = 2 → d = ctx.c_mateK) := by
  obtain ⟨_, _, _, hcol, _, _, _, _, _⟩ := endportDistinct_frozen_core ctx
  have hza_col : ctx.cK za ≠ ctx.c ctx.u := fun h => hza_adj.2 (hcol.1.trans h.symm)
  have hzb_col : ctx.cK zb ≠ ctx.c ctx.u := fun h => hzb_adj.2 (hcol.2.1.trans h.symm)
  have hza_a : za ≠ ctx.aK := fun h => hza_col (h ▸ hcol.1)
  have hza_b : za ≠ ctx.bK := fun h => hza_col (h ▸ hcol.2.1)
  have hzb_a : zb ≠ ctx.aK := fun h => hzb_col (h ▸ hcol.1)
  have hzb_b : zb ≠ ctx.bK := fun h => hzb_col (h ▸ hcol.2.1)
  have hPu_ne : ctx.P ≠ ctx.u := (crossingGraph ctx.H ctx.c).ne_of_adj ctx.hPu
  have huQ_ne : ctx.u ≠ ctx.Q := (crossingGraph ctx.H ctx.c).ne_of_adj ctx.huQ
  have hd := ctx.hdistinct
  have haP : ctx.a ≠ ctx.P := fun h => hd.1 (by simp [h])
  have haQ : ctx.a ≠ ctx.Q := fun h => hd.1 (by simp [h])
  have hbP : ctx.b ≠ ctx.P := fun h => hd.2.1 (by simp [h])
  have hbQ : ctx.b ≠ ctx.Q := fun h => hd.2.1 (by simp [h])
  have htu : ctx.t ≠ ctx.u := fun h => hd.2.2.2.1 (by simp [h])
  have hzaP : za.1 ≠ ctx.P := fun h => za.2 (by simp [h])
  have hzau : za.1 ≠ ctx.u := fun h => za.2 (by simp [h])
  have hzaQ : za.1 ≠ ctx.Q := fun h => za.2 (by simp [h])
  have hza_a1 : za.1 ≠ ctx.a := fun h => hza_a (Subtype.ext h)
  have hza_b1 : za.1 ≠ ctx.b := fun h => hza_b (Subtype.ext h)
  have hza_t1 : za.1 ≠ ctx.t := fun h => hza_ne_t (Subtype.ext h)
  have hza_degH : ctx.H.degree za.1 = 3 := by
    rcases ctx.base.hdegH_two_or_three za.1 with h2 | h3
    · rcases (ctx.hports_eq za.1).mp h2 with h | h | h
      · exact (hzaP h).elim
      · exact (hzaQ h).elim
      · exact (hza_t1 h).elim
    · exact h3
  have hza_cdegH : (crossingGraph ctx.H ctx.c).degree za.1 = 2 := by
    have h := ctx.hJ_deg za; simp only [hza_a, hza_b, or_self, ↓reduceIte, Nat.sub_zero] at h; omega
  have hza_ncdegH : (noncrossingGraph ctx.H ctx.c).degree za.1 = 1 := by
    have := degree_crossing_add_noncrossing ctx.H ctx.c za.1; omega
  let U7 : Finset {w : V | w ≠ v} := {ctx.P, ctx.u, ctx.Q, ctx.b, ctx.t, ctx.a, za.1}
  have hP_c2 : (crossingGraph ctx.H ctx.c).degree ctx.P = 2 := ctx.hP_cdeg
  have hQ_c2 : (crossingGraph ctx.H ctx.c).degree ctx.Q = 2 := ctx.hQ_cdeg
  have hu_c2 : (crossingGraph ctx.H ctx.c).degree ctx.u = 2 := ctx.hu_cdeg
  have hu_d3 : ctx.H.degree ctx.u = 3 := ctx.hu_deg
  have hP0 : (noncrossingGraph ctx.H ctx.c).degree ctx.P = 0 :=
    (ctx.base.hport_cdeg ctx.hmax ctx.hP_deg).2
  have hQ0 : (noncrossingGraph ctx.H ctx.c).degree ctx.Q = 0 :=
    (ctx.base.hport_cdeg ctx.hmax ctx.hQ_deg).2
  have ht0 : (noncrossingGraph ctx.H ctx.c).degree ctx.t = 0 :=
    (ctx.base.hport_cdeg ctx.hmax ctx.ht_deg).2
  have ht_c2 : (crossingGraph ctx.H ctx.c).degree ctx.t = 2 :=
    (ctx.base.hport_cdeg ctx.hmax ctx.ht_deg).1
  have ha0 := ctx.ha_deg_high.2.2
  have hb0 := ctx.hb_deg_high.2.2
  have hsl7 : ∑ w ∈ U7, switchSlack ctx.H ctx.c w = 14 := by
    have hsl_P : switchSlack ctx.H ctx.c ctx.P = 2 := by unfold switchSlack; omega
    have hsl_u : switchSlack ctx.H ctx.c ctx.u = 1 := by
      have := degree_crossing_add_noncrossing ctx.H ctx.c ctx.u; unfold switchSlack; omega
    have hsl_Q : switchSlack ctx.H ctx.c ctx.Q = 2 := by unfold switchSlack; omega
    have hsl_b : switchSlack ctx.H ctx.c ctx.b = 3 := by
      have := ctx.hb_deg_high; unfold switchSlack; omega
    have hsl_t : switchSlack ctx.H ctx.c ctx.t = 2 := by unfold switchSlack; omega
    have hsl_a : switchSlack ctx.H ctx.c ctx.a = 3 := by
      have := ctx.ha_deg_high; unfold switchSlack; omega
    have hsl_za : switchSlack ctx.H ctx.c za.1 = 1 := by unfold switchSlack; omega
    dsimp only [U7]
    rw [Finset.sum_insert (by simp [hPu_ne, ctx.hPQ, hbP.symm, ctx.htP.symm, haP.symm, hzaP.symm]),
      Finset.sum_insert (by simp [huQ_ne, ctx.hb_ne_u.symm, htu.symm, ctx.ha_ne_u.symm, hzau.symm]),
      Finset.sum_insert (by simp [hbQ.symm, ctx.htQ.symm, haQ.symm, hzaQ.symm]),
      Finset.sum_insert (by simp [hd.2.2.2.2.2.2.2.1, ctx.hab.symm, hza_b1.symm]),
      Finset.sum_insert (by simp [hd.2.2.2.2.2.2.1.symm, hza_t1.symm]),
      Finset.sum_pair hza_a1.symm,
      hsl_P, hsl_u, hsl_Q, hsl_b, hsl_t, hsl_a, hsl_za]
    norm_num
  have hta_H : (crossingGraph ctx.H ctx.c).Adj ctx.t ctx.a := hta
  have htb_H : (crossingGraph ctx.H ctx.c).Adj ctx.t ctx.b := htb
  have hza_H : (crossingGraph ctx.H ctx.c).Adj ctx.a za.1 := hza_adj
  have hF7 : 7 ≤ edgeCountIn (crossingGraph ctx.H ctx.c) U7 := by
    have h2e := two_mul_edgeCountIn (crossingGraph ctx.H ctx.c) U7
    have hP_in : ctx.P ∈ U7 := by simp [U7]
    have hu_in : ctx.u ∈ U7 := by simp [U7]
    have hQ_in : ctx.Q ∈ U7 := by simp [U7]
    have hb_in : ctx.b ∈ U7 := by simp [U7]
    have ht_in : ctx.t ∈ U7 := by simp [U7]
    have ha_in : ctx.a ∈ U7 := by simp [U7]
    have hz_in : za.1 ∈ U7 := by simp [U7]
    have hPu_H : (crossingGraph ctx.H ctx.c).Adj ctx.P ctx.u := ctx.hPu
    have huQ_H : (crossingGraph ctx.H ctx.c).Adj ctx.u ctx.Q := ctx.huQ
    have haP_H : (crossingGraph ctx.H ctx.c).Adj ctx.P ctx.a := ctx.haP
    have hbQ_H : (crossingGraph ctx.H ctx.c).Adj ctx.Q ctx.b := ctx.hbQ
    have h1 := card_inter_ge_two (U := U7) ctx.ha_ne_u.symm hPu_H haP_H hu_in ha_in
    have h2 := card_inter_ge_two (U := U7) ctx.hPQ
      ((crossingGraph ctx.H ctx.c).symm.symm _ _ hPu_H) huQ_H hP_in hQ_in
    have h3 := card_inter_ge_two (U := U7) ctx.hb_ne_u.symm
      ((crossingGraph ctx.H ctx.c).symm.symm _ _ huQ_H) hbQ_H hu_in hb_in
    have h4 := card_inter_ge_two (U := U7) ctx.htQ.symm
      ((crossingGraph ctx.H ctx.c).symm.symm _ _ hbQ_H)
      ((crossingGraph ctx.H ctx.c).symm.symm _ _ htb_H) hQ_in ht_in
    have h5 := card_inter_ge_two (U := U7) ctx.hab hta_H htb_H ha_in hb_in
    have h6 := card_inter_ge_three (U := U7) ctx.htP.symm hzaP.symm hza_t1.symm
      ((crossingGraph ctx.H ctx.c).symm.symm _ _ ctx.haP)
      ((crossingGraph ctx.H ctx.c).symm.symm _ _ hta_H) hza_H hP_in ht_in hz_in
    have h7 := card_inter_ge_one (U := U7)
      ((crossingGraph ctx.H ctx.c).symm.symm _ _ hza_H) ha_in
    rw [show U7 = {ctx.P, ctx.u, ctx.Q, ctx.b, ctx.t, ctx.a, za.1} from rfl,
      Finset.sum_insert (by simp [hPu_ne, ctx.hPQ, hbP.symm, ctx.htP.symm, haP.symm, hzaP.symm]),
      Finset.sum_insert (by simp [huQ_ne, ctx.hb_ne_u.symm, htu.symm, ctx.ha_ne_u.symm, hzau.symm]),
      Finset.sum_insert (by simp [hbQ.symm, ctx.htQ.symm, haQ.symm, hzaQ.symm]),
      Finset.sum_insert (by simp [hd.2.2.2.2.2.2.2.1, ctx.hab.symm, hza_b1.symm]),
      Finset.sum_insert (by simp [hd.2.2.2.2.2.2.1.symm, hza_t1.symm]),
      Finset.sum_pair hza_a1.symm] at h2e
    change 2 * edgeCountIn (crossingGraph ctx.H ctx.c) U7 =
      ((crossingGraph ctx.H ctx.c).neighborFinset ctx.P ∩ U7).card +
      (((crossingGraph ctx.H ctx.c).neighborFinset ctx.u ∩ U7).card +
      (((crossingGraph ctx.H ctx.c).neighborFinset ctx.Q ∩ U7).card +
      (((crossingGraph ctx.H ctx.c).neighborFinset ctx.b ∩ U7).card +
      (((crossingGraph ctx.H ctx.c).neighborFinset ctx.t ∩ U7).card +
      (((crossingGraph ctx.H ctx.c).neighborFinset ctx.a ∩ U7).card +
      ((crossingGraph ctx.H ctx.c).neighborFinset za.1 ∩ U7).card))))) at h2e
    omega
  have hN7 : edgeCountIn (noncrossingGraph ctx.H ctx.c) U7 = 0 := by
    apply edgeCountIn_eq_zero_of_indep
    intro w₁ hw₁ w₂ hw₂ hnc
    simp only [U7, Finset.mem_insert, Finset.mem_singleton] at hw₁ hw₂
    rcases hw₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact not_adj_of_deg_zero hP0 hnc
    · rcases hw₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact not_adj_of_deg_zero hP0 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
      · exact (noncrossingGraph ctx.H ctx.c).loopless.irrefl _ hnc
      · exact not_adj_of_deg_zero hQ0 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
      · exact not_adj_of_deg_zero hb0 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
      · exact not_adj_of_deg_zero ht0 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
      · exact not_adj_of_deg_zero ha0 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
      · exact hza_col hnc.2.symm
    · exact not_adj_of_deg_zero hQ0 hnc
    · exact not_adj_of_deg_zero hb0 hnc
    · exact not_adj_of_deg_zero ht0 hnc
    · exact not_adj_of_deg_zero ha0 hnc
    · rcases hw₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact not_adj_of_deg_zero hP0 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
      · exact hza_col hnc.2
      · exact not_adj_of_deg_zero hQ0 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
      · exact not_adj_of_deg_zero hb0 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
      · exact not_adj_of_deg_zero ht0 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
      · exact not_adj_of_deg_zero ha0 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
      · exact (noncrossingGraph ctx.H ctx.c).loopless.irrefl _ hnc
  have hloss_nn : 0 ≤ (∑ w ∈ U7, switchSlack ctx.H ctx.c w) -
      2 * (edgeCountIn (crossingGraph ctx.H ctx.c) U7 : ℤ) +
      2 * (edgeCountIn (noncrossingGraph ctx.H ctx.c) U7 : ℤ) :=
    isMaxCut_switchLoss_nonneg ctx.hmax U7
  have hloss0 : (∑ w ∈ U7, switchSlack ctx.H ctx.c w) -
      2 * (edgeCountIn (crossingGraph ctx.H ctx.c) U7 : ℤ) +
      2 * (edgeCountIn (noncrossingGraph ctx.H ctx.c) U7 : ℤ) = 0 := by
    rw [hsl7, hN7] at hloss_nn ⊢; omega
  let c' := switchCut ctx.c U7
  have hmax' : IsMaxCut ctx.H c' := isMaxCut_switchCut_of_loss_eq_zero ctx.hmax hloss0
  have hmate_in_U7 : ∀ (w v_in : {s : V | s ≠ v}), w ∉ U7 → v_in ∈ U7 →
      ctx.H.degree w = 3 → (crossingGraph ctx.H ctx.c).degree w = 2 →
      (crossingGraph ctx.H ctx.c).Adj w v_in →
      ∃ m ∈ U7, (noncrossingGraph ctx.H ctx.c).Adj w m := by
    intro w v_in hw_not hv_in hw3 hwc2 hcr
    have hw_nc1 : (noncrossingGraph ctx.H ctx.c).degree w = 1 := by
      have := degree_crossing_add_noncrossing ctx.H ctx.c w; omega
    obtain ⟨m, hm⟩ := Finset.card_pos.mp
      (by rw [SimpleGraph.card_neighborFinset_eq_degree, hw_nc1]; omega :
        0 < ((noncrossingGraph ctx.H ctx.c).neighborFinset w).card)
    rw [SimpleGraph.mem_neighborFinset] at hm
    refine ⟨m, ?_, hm⟩
    by_contra hm_not
    have hnc1 : (noncrossingGraph ctx.H c').Adj w v_in := by
      refine ⟨hcr.1, ?_⟩
      simp only [c', switchCut, hw_not, hv_in, ↓reduceIte]
      exact (bool_not_eq_of_ne hcr.2.symm).symm
    have hnc2 : (noncrossingGraph ctx.H c').Adj w m := by
      refine ⟨hm.1, ?_⟩
      simp only [c', switchCut, hw_not, hm_not, ↓reduceIte]
      exact hm.2
    have hne : v_in ≠ m := fun h => hm_not (h ▸ hv_in)
    have hnc_ge2 : 2 ≤ (noncrossingGraph ctx.H c').degree w := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hsub : ({v_in, m} : Finset _) ⊆ (noncrossingGraph ctx.H c').neighborFinset w := by
        intro s hs
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rw [SimpleGraph.mem_neighborFinset]
        rcases hs with rfl | rfl
        · exact hnc1
        · exact hnc2
      exact Finset.card_pair hne ▸ Finset.card_le_card hsub
    have hsum' := degree_crossing_add_noncrossing ctx.H c' w
    have hge2 : 2 ≤ (crossingGraph ctx.H c').degree w := ctx.base.hnoleaf c' hmax' w
    omega
  constructor
  · have hzb_not_U7 : zb.1 ∉ U7 := by
      simp only [U7, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => zb.2 (by simp [h]), fun h => zb.2 (by simp [h]),
        fun h => zb.2 (by simp [h]), fun h => hzb_b (Subtype.ext h),
        fun h => hzb_ne_t (Subtype.ext h), fun h => hzb_a (Subtype.ext h),
        fun h => hza_ne_zb (Subtype.ext h.symm)⟩
    have hzb3 : ctx.H.degree zb.1 = 3 := by
      rcases ctx.base.hdegH_two_or_three zb.1 with h2 | h3
      · rcases (ctx.hports_eq zb.1).mp h2 with h | h | h
        · exact (zb.2 (by simp [h])).elim
        · exact (zb.2 (by simp [h])).elim
        · exact (hzb_ne_t (Subtype.ext h)).elim
      · exact h3
    have hzb_c2 : (crossingGraph ctx.H ctx.c).degree zb.1 = 2 := by
      have h := ctx.hJ_deg zb; simp only [hzb_a, hzb_b, or_self, ↓reduceIte, Nat.sub_zero] at h; omega
    obtain ⟨m, hmU7, hzm⟩ := hmate_in_U7 zb.1 ctx.b hzb_not_U7 (by simp [U7]) hzb3 hzb_c2
      ((crossingGraph ctx.H ctx.c).symm.symm _ _ hzb_adj)
    simp only [U7, Finset.mem_insert, Finset.mem_singleton] at hmU7
    rcases hmU7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (not_adj_of_deg_zero hP0 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hzm)).elim
    · exact (hzb_col hzm.2).elim
    · exact (not_adj_of_deg_zero hQ0 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hzm)).elim
    · exact (not_adj_of_deg_zero hb0 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hzm)).elim
    · exact (not_adj_of_deg_zero ht0 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hzm)).elim
    · exact (not_adj_of_deg_zero ha0 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hzm)).elim
    · exact (noncrossingGraph ctx.H ctx.c).symm.symm _ _ hzm
  · intro d hzad hda hd2
    have hd_col : ctx.cK d = ctx.c ctx.u := bool_eq_of_ne_right (ctx.J.symm.symm _ _ hzad).2 hza_col
    have hd_t : d ≠ ctx.tK := fun h => ht_white (by subst h; exact hd_col)
    have hd_b : d ≠ ctx.bK := by
      rintro rfl
      have hmem : za ∈ ctx.J.neighborFinset ctx.bK :=
        (SimpleGraph.mem_neighborFinset _ _ _).mpr (ctx.J.symm.symm _ _ hzad)
      have hNb : ctx.J.neighborFinset ctx.bK = {ctx.tK, zb} := by
        symm; apply Finset.eq_of_subset_of_card_le
        · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rw [SimpleGraph.mem_neighborFinset]
          rcases hw with rfl | rfl
          · exact ctx.J.symm.symm _ _ htb
          · exact hzb_adj
        · rw [Finset.card_pair hzb_ne_t.symm, SimpleGraph.card_neighborFinset_eq_degree,
            ctx.hJ_deg_ports.2.2.2.1]
      rw [hNb] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h1 | h2
      · exact hza_ne_t h1
      · exact hza_ne_zb h2
    have hd_za1 : d.1 ≠ za.1 := fun h => hza_col (by have hdza : d = za := Subtype.ext h; subst hdza; exact hd_col)
    have hd_not_U7 : d.1 ∉ U7 := by
      simp only [U7, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => d.2 (by simp [h]), fun h => d.2 (by simp [h]),
        fun h => d.2 (by simp [h]), fun h => hd_b (Subtype.ext h),
        fun h => hd_t (Subtype.ext h), fun h => hda (Subtype.ext h), hd_za1⟩
    have hd3 : ctx.H.degree d.1 = 3 := by
      rcases ctx.base.hdegH_two_or_three d.1 with h2 | h3
      · rcases (ctx.hports_eq d.1).mp h2 with h | h | h
        · exact (d.2 (by simp [h])).elim
        · exact (d.2 (by simp [h])).elim
        · exact (hd_t (Subtype.ext h)).elim
      · exact h3
    have hd_c2 : (crossingGraph ctx.H ctx.c).degree d.1 = 2 := by
      have h := ctx.hJ_deg d; simp only [hda, hd_b, or_self, ↓reduceIte, Nat.sub_zero] at h; omega
    obtain ⟨m, hmU7, hdm⟩ := hmate_in_U7 d.1 za.1 hd_not_U7 (by simp [U7]) hd3 hd_c2
      ((crossingGraph ctx.H ctx.c).symm.symm _ _ hzad)
    simp only [U7, Finset.mem_insert, Finset.mem_singleton] at hmU7
    rcases hmU7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (not_adj_of_deg_zero hP0 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hdm)).elim
    · have heq : d.1 = ctx.c_mate :=
        maxCut_noncrossing_matching ctx.base.hsubcubicH ctx.hmax
          ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hdm) ctx.huc
      exact Subtype.ext heq
    · exact (not_adj_of_deg_zero hQ0 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hdm)).elim
    · exact (not_adj_of_deg_zero hb0 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hdm)).elim
    · exact (not_adj_of_deg_zero ht0 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hdm)).elim
    · exact (not_adj_of_deg_zero ha0 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hdm)).elim
    · exact (hza_col (hdm.2.symm.trans hd_col)).elim

/-- Helper for Subcase 2.2: when both `z_a, z_b` are low, `z_a - z_b` is noncrossing in `H`, and
`z_a - c_mate` is crossing in `H`, switching `{c_mate, z_a}` in `H` yields a new
`EndportDistinctCtx` where `z'_b = z_b` is high, reducing to `endportDistinct_case2_2_core`. -/
private lemma case2_2_switch_c_za_contra (ctx : EndportDistinctCtx G v) (hHY : HYHypothesis)
    (ht_white : ctx.c ctx.t ≠ ctx.c ctx.u)
    (hta : ctx.J.Adj ctx.tK ctx.aK) (htb : ctx.J.Adj ctx.tK ctx.bK)
    {za zb : ctx.KVert} (hza_ne_t : za ≠ ctx.tK) (hza_adj : ctx.J.Adj ctx.aK za)
    (hzb_ne_t : zb ≠ ctx.tK) (hzb_adj : ctx.J.Adj ctx.bK zb) (hza_ne_zb : za ≠ zb)
    (hza_deg2 : ctx.J.degree za = 2) (hzb_deg2 : ctx.J.degree zb = 2)
    (hnc_zazb : (noncrossingGraph ctx.H ctx.c).Adj za.1 zb.1)
    (hza_c : ctx.J.Adj za ctx.c_mateK) :
    False := by
  have _ := ht_white
  obtain ⟨_, _, _, hcol, _, _, _, _, _⟩ := endportDistinct_frozen_core ctx
  have hd := ctx.hdistinct
  have hza_col : ctx.cK za ≠ ctx.c ctx.u := fun h => hza_adj.2 (hcol.1.trans h.symm)
  have hzb_col : ctx.cK zb ≠ ctx.c ctx.u := fun h => hzb_adj.2 (hcol.2.1.trans h.symm)
  have hza_a : za ≠ ctx.aK := fun h => hza_col (h ▸ hcol.1)
  have hza_b : za ≠ ctx.bK := fun h => hza_col (h ▸ hcol.2.1)
  have hzb_a : zb ≠ ctx.aK := fun h => hzb_col (h ▸ hcol.1)
  have hzb_b : zb ≠ ctx.bK := fun h => hzb_col (h ▸ hcol.2.1)
  have hza_c_ne : za.1 ≠ ctx.c_mate := fun h => hza_col (by rw [show ctx.cK za = ctx.c za.1 from rfl, h]; exact hcol.2.2.1)
  have hza_degH : ctx.H.degree za.1 = 3 := by
    rcases ctx.base.hdegH_two_or_three za.1 with h2 | h3
    · rcases (ctx.hports_eq za.1).mp h2 with h | h | h
      · exact (za.2 (by simp [h])).elim
      · exact (za.2 (by simp [h])).elim
      · exact (hza_ne_t (Subtype.ext h)).elim
    · exact h3
  have hza_c2 : (crossingGraph ctx.H ctx.c).degree za.1 = 2 := by
    have h := ctx.hJ_deg za; simp only [hza_a, hza_b, or_self, ↓reduceIte, Nat.sub_zero] at h; omega
  have hza_nc1 : (noncrossingGraph ctx.H ctx.c).degree za.1 = 1 := by
    have := degree_crossing_add_noncrossing ctx.H ctx.c za.1; omega
  have hza_c_H : (crossingGraph ctx.H ctx.c).Adj ctx.c_mate za.1 :=
    (crossingGraph ctx.H ctx.c).symm.symm _ _ hza_c
  let U2 : Finset {w : V | w ≠ v} := {ctx.c_mate, za.1}
  have hloss0 : (∑ w ∈ U2, switchSlack ctx.H ctx.c w) -
      2 * (edgeCountIn (crossingGraph ctx.H ctx.c) U2 : ℤ) +
      2 * (edgeCountIn (noncrossingGraph ctx.H ctx.c) U2 : ℤ) = 0 := by
    dsimp only [U2]
    rw [Finset.sum_pair hza_c_ne.symm,
      edgeCountIn_pair (crossingGraph ctx.H ctx.c) hza_c_ne.symm,
      edgeCountIn_pair (noncrossingGraph ctx.H ctx.c) hza_c_ne.symm,
      if_pos hza_c_H]
    have hnotnc : ¬ (noncrossingGraph ctx.H ctx.c).Adj ctx.c_mate za.1 :=
      fun h => hza_col (h.2.symm.trans hcol.2.2.1)
    rw [if_neg hnotnc]
    have hsl_c : switchSlack ctx.H ctx.c ctx.c_mate = 1 := by
      have := ctx.hc_mate_deg; unfold switchSlack; omega
    have hsl_z : switchSlack ctx.H ctx.c za.1 = 1 := by unfold switchSlack; omega
    omega
  let c' := switchCut ctx.c U2
  have hmax' : IsMaxCut ctx.H c' := isMaxCut_switchCut_of_loss_eq_zero ctx.hmax hloss0
  have hPc : ctx.P ≠ ctx.c_mate := fun h => hd.2.2.1 (by simp [h.symm])
  have huc : ctx.u ≠ ctx.c_mate := fun h => hd.2.2.1 (by simp [h.symm])
  have hQc : ctx.Q ≠ ctx.c_mate := fun h => hd.2.2.1 (by simp [h.symm])
  have hPza : ctx.P ≠ za.1 := fun h => za.2 (by simp [h.symm])
  have huza : ctx.u ≠ za.1 := fun h => za.2 (by simp [h.symm])
  have hQza : ctx.Q ≠ za.1 := fun h => za.2 (by simp [h.symm])
  have haza : ctx.a ≠ za.1 := fun h => hza_a (Subtype.ext h.symm)
  have hbza : ctx.b ≠ za.1 := fun h => hza_b (Subtype.ext h.symm)
  have htza : ctx.t ≠ za.1 := fun h => hza_ne_t (Subtype.ext h.symm)
  have hzbc : zb.1 ≠ ctx.c_mate := fun h => hzb_col (by rw [show ctx.cK zb = ctx.c zb.1 from rfl, h]; exact hcol.2.2.1)
  have hzbza : zb.1 ≠ za.1 := fun h => hza_ne_zb (Subtype.ext h.symm)
  have hP_not : ctx.P ∉ U2 := by simp [U2, hPc, hPza]
  have hu_not : ctx.u ∉ U2 := by simp [U2, huc, huza]
  have hQ_not : ctx.Q ∉ U2 := by simp [U2, hQc, hQza]
  have ha_not : ctx.a ∉ U2 := by simp [U2, hd.2.2.2.2.1, haza]
  have hb_not : ctx.b ∉ U2 := by simp [U2, hd.2.2.2.2.2.1, hbza]
  have ht_not : ctx.t ∉ U2 := by simp [U2, hd.2.2.2.2.2.2.2.2.symm, htza]
  have hzb_not : zb.1 ∉ U2 := by simp [U2, hzbc, hzbza]
  have hnc'_a_za : (noncrossingGraph ctx.H c').Adj ctx.a za.1 := by
    refine ⟨hza_adj.1, ?_⟩
    simp only [c', switchCut, ha_not, U2, Finset.mem_insert, Finset.mem_singleton, or_true, ↓reduceIte]
    exact (bool_not_eq_of_ne hza_adj.2.symm).symm
  have ha_cdeg2' : (crossingGraph ctx.H c').degree ctx.a = 2 := by
    have hnc_ge1 : 1 ≤ (noncrossingGraph ctx.H c').degree ctx.a := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨za.1, (SimpleGraph.mem_neighborFinset _ _ _).mpr hnc'_a_za⟩
    have hge2 : 2 ≤ (crossingGraph ctx.H c').degree ctx.a := ctx.base.hnoleaf c' hmax' ctx.a
    have hsum := degree_crossing_add_noncrossing ctx.H c' ctx.a
    have ha3 := ctx.ha_deg_high.1
    omega
  let ctx' : EndportDistinctCtx G v :=
    { base := ctx.base
      c := c'
      hmax := hmax'
      P := ctx.P
      u := ctx.a
      Q := ctx.t
      a := ctx.u
      b := ctx.b
      c_mate := za.1
      t := ctx.Q
      hPQ := ctx.htP.symm
      hP_deg := ctx.hP_deg
      hu_deg := ctx.ha_deg_high.1
      hQ_deg := ctx.ht_deg
      hP_cdeg := (ctx.base.hport_cdeg hmax' ctx.hP_deg).1
      hu_cdeg := ha_cdeg2'
      hQ_cdeg := (ctx.base.hport_cdeg hmax' ctx.ht_deg).1
      hPu := ⟨ctx.haP.1, by simp only [c', switchCut, hP_not, ha_not, ↓reduceIte]; exact ctx.haP.2⟩
      huQ := ⟨ctx.H.symm.symm _ _ hta.1, by simp only [c', switchCut, ha_not, ht_not, ↓reduceIte]; exact hta.2.symm⟩
      haP := ⟨ctx.hPu.1, by simp only [c', switchCut, hP_not, hu_not, ↓reduceIte]; exact ctx.hPu.2⟩
      ha_ne_u := ctx.ha_ne_u.symm
      hbQ := ⟨htb.1, by simp only [c', switchCut, ht_not, hb_not, ↓reduceIte]; exact htb.2⟩
      hb_ne_u := ctx.hab.symm
      hab := ctx.hb_ne_u.symm
      huc := hnc'_a_za
      ht_deg := ctx.hQ_deg
      htP := ctx.hPQ.symm
      htQ := ctx.htQ.symm }
  have ht_white' : ctx'.c ctx'.t ≠ ctx'.c ctx'.u := by
    change c' ctx.Q ≠ c' ctx.a
    simp only [c', switchCut, hQ_not, ha_not, ↓reduceIte]
    rw [← hcol.2.2.2.1, hcol.1]; exact hcol.2.2.2.2
  have hta' : ctx'.J.Adj ctx'.tK ctx'.aK :=
    ⟨ctx.H.symm.symm _ _ ctx.huQ.1, by
      change c' ctx.Q ≠ c' ctx.u
      simp only [c', switchCut, hQ_not, hu_not, ↓reduceIte]; exact ctx.huQ.2.symm⟩
  have htb' : ctx'.J.Adj ctx'.tK ctx'.bK :=
    ⟨ctx.hbQ.1, by
      change c' ctx.Q ≠ c' ctx.b
      simp only [c', switchCut, hQ_not, hb_not, ↓reduceIte]; exact ctx.hbQ.2⟩
  obtain ⟨za', hza'_ne, hza'_adj, _⟩ := exists_other_neighbor_deg_two ctx'.hJ_deg_ports.2.1
    (ctx'.J.symm.symm _ _ hta')
  have hzbP : zb.1 ≠ ctx.P := fun h => zb.2 (by simp [h])
  have hzbu : zb.1 ≠ ctx.u := fun h => zb.2 (by simp [h])
  have hzbQ : zb.1 ≠ ctx.Q := fun h => zb.2 (by simp [h])
  have hzba : zb.1 ≠ ctx.a := fun h => hzb_a (Subtype.ext h)
  have hzbt : zb.1 ≠ ctx.t := fun h => hzb_ne_t (Subtype.ext h)
  have hzb_in_K' : zb.1 ∉ ({ctx.P, ctx.a, ctx.t} : Finset _) := by simp [hzbP, hzba, hzbt]
  let zb' : ctx'.KVert := ⟨zb.1, hzb_in_K'⟩
  have hzb'_ne : zb' ≠ ctx'.tK := fun h => hzbQ (congrArg Subtype.val h)
  have hzb'_adj : ctx'.J.Adj ctx'.bK zb' :=
    ⟨hzb_adj.1, by
      change c' ctx.b ≠ c' zb.1
      simp only [c', switchCut, hb_not, hzb_not, ↓reduceIte]; exact hzb_adj.2⟩
  have hza'_ne_zb' : za' ≠ zb' := case2_2_za_ne_zb ctx' hta' htb' hza'_ne hza'_adj hzb'_ne hzb'_adj
  obtain ⟨db, hdb_ne, hdb_adj, _⟩ := exists_other_neighbor_deg_two hzb_deg2
    (ctx.J.symm.symm _ _ hzb_adj)
  have hdb_ne_c : db ≠ ctx.c_mateK := by
    rintro rfl
    have h1 : ctx.H.Adj ctx.c_mate za.1 := ctx.H.symm.symm _ _ hza_c.1
    have h2 : ctx.H.Adj za.1 zb.1 := hnc_zazb.1
    have h3 : ctx.H.Adj ctx.c_mate zb.1 := ctx.H.symm.symm _ _ hdb_adj.1
    exact not_adj_of_cliqueFree_three ctx.base.htfH h1 h2 h3
  have hdb_col : ctx.cK db = ctx.c ctx.u := bool_eq_of_ne_right (ctx.J.symm.symm _ _ hdb_adj).2 hzb_col
  have hdb_c1 : db.1 ≠ ctx.c_mate := fun h => hdb_ne_c (Subtype.ext h)
  have hdb_za1 : db.1 ≠ za.1 := fun h => hza_col (by rw [show ctx.cK za = ctx.c za.1 from rfl, ← h]; exact hdb_col)
  have hdb_not_U2 : db.1 ∉ U2 := by simp [U2, hdb_c1, hdb_za1]
  have hzb'_cdeg3 : (crossingGraph ctx.H c').degree zb.1 = 3 := by
    have hdb_ne_b : db.1 ≠ ctx.b := fun h => hdb_ne (Subtype.ext h)
    have h3 : 3 ≤ (crossingGraph ctx.H c').degree zb.1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hsub : ({ctx.b, db.1, za.1} : Finset _) ⊆
          (crossingGraph ctx.H c').neighborFinset zb.1 := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rw [SimpleGraph.mem_neighborFinset]
        rcases hw with rfl | rfl | rfl
        · exact ⟨ctx.H.symm.symm _ _ hzb_adj.1, by
            simp only [c', switchCut, hzb_not, hb_not, ↓reduceIte]; exact hzb_adj.2.symm⟩
        · exact ⟨hdb_adj.1, by
            simp only [c', switchCut, hzb_not, hdb_not_U2, ↓reduceIte]; exact hdb_adj.2⟩
        · exact ⟨ctx.H.symm.symm _ _ hnc_zazb.1, by
            simp only [c', switchCut, hzb_not, U2, Finset.mem_insert, Finset.mem_singleton,
              or_true, ↓reduceIte]
            exact (bool_not_ne_of_eq hnc_zazb.2).symm⟩
      have hcard3 : ({ctx.b, db.1, za.1} : Finset _).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hdb_za1]; simp [hdb_ne_b.symm, hbza]
      exact hcard3 ▸ Finset.card_le_card hsub
    have hzb3 : ctx.H.degree zb.1 = 3 := by
      rcases ctx.base.hdegH_two_or_three zb.1 with h2 | h3'
      · rcases (ctx.hports_eq zb.1).mp h2 with h | h | h
        · exact (hzbP h).elim
        · exact (hzbQ h).elim
        · exact (hzbt h).elim
      · exact h3'
    have hsum := degree_crossing_add_noncrossing ctx.H c' zb.1
    omega
  have hzb'_Jdeg3 : ctx'.J.degree zb' = 3 := by
    have h := ctx'.hJ_deg zb'
    have hne_a' : zb' ≠ ctx'.aK := fun h => hzbu (congrArg Subtype.val h)
    have hne_b' : zb' ≠ ctx'.bK := fun h => hzb_b (Subtype.ext (congrArg Subtype.val h : zb.1 = ctx.b))
    simp only [hne_a', hne_b', or_self, ↓reduceIte, Nat.sub_zero] at h
    change ctx'.J.degree zb' = (crossingGraph ctx.H c').degree zb.1 at h
    omega
  exact endportDistinct_case2_2_core ctx' hHY ht_white' hta' htb' hza'_ne hza'_adj hzb'_ne hzb'_adj
    hza'_ne_zb' (Or.inl fun ⟨_, h⟩ => by omega)

/-- **Item 1: Subcase 2.2** (`endportDistinct_case2_2`):
If `t` is white (`c t ≠ c u`) and both `t-a, t-b` lie in `J`, derive `False`. -/
theorem endportDistinct_case2_2 (ctx : EndportDistinctCtx G v) (hHY : HYHypothesis)
    (ht_white : ctx.c ctx.t ≠ ctx.c ctx.u)
    (hta : ctx.J.Adj ctx.tK ctx.aK) (htb : ctx.J.Adj ctx.tK ctx.bK) :
    False := by
  obtain ⟨za, hza_ne, hza_adj, _⟩ := exists_other_neighbor_deg_two ctx.hJ_deg_ports.2.1
    (ctx.J.symm.symm _ _ hta)
  obtain ⟨zb, hzb_ne, hzb_adj, _⟩ := exists_other_neighbor_deg_two ctx.hJ_deg_ports.2.2.2.1
    (ctx.J.symm.symm _ _ htb)
  have hza_ne_zb := case2_2_za_ne_zb ctx hta htb hza_ne hza_adj hzb_ne hzb_adj
  by_cases hboth : ctx.J.degree za = 2 ∧ ctx.J.degree zb = 2
  · obtain ⟨hnc_zazb, hda_eq_c⟩ := case2_2_switch_C6_za ctx ht_white hta htb
      hza_ne hza_adj hzb_ne hzb_adj hza_ne_zb hboth.1 hboth.2
    let sctx := ctx.swapPQ
    have hmem_s : ∀ x : ctx.KVert, x.1 ∉ ({sctx.P, sctx.u, sctx.Q} : Finset _) := by
      intro x; simp only [sctx, EndportDistinctCtx.swapPQ, Finset.mem_insert, Finset.mem_singleton]
      intro h; exact x.2 (by simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
    let liftS : ctx.KVert → sctx.KVert := fun x => ⟨x.1, hmem_s x⟩
    have hdeg_s : ∀ x : ctx.KVert, sctx.J.degree (liftS x) = ctx.J.degree x := by
      intro x
      rw [sctx.hJ_deg (liftS x), ctx.hJ_deg x]
      have h1 : (liftS x = sctx.aK ∨ liftS x = sctx.bK) ↔ (x = ctx.aK ∨ x = ctx.bK) := by
        constructor
        · rintro (h | h)
          · exact Or.inr (Subtype.ext (congrArg Subtype.val h : x.1 = ctx.b))
          · exact Or.inl (Subtype.ext (congrArg Subtype.val h : x.1 = ctx.a))
        · rintro (h | h)
          · exact Or.inr (Subtype.ext (congrArg Subtype.val h : x.1 = ctx.a))
          · exact Or.inl (Subtype.ext (congrArg Subtype.val h : x.1 = ctx.b))
      by_cases h : x = ctx.aK ∨ x = ctx.bK
      · rw [if_pos (h1.mpr h), if_pos h]; rfl
      · rw [if_neg (fun hh => h (h1.mp hh)), if_neg h]; rfl
    have hzb_ne_s : liftS zb ≠ sctx.tK := fun h => hzb_ne (Subtype.ext (congrArg Subtype.val h : zb.1 = ctx.t))
    have hza_ne_s : liftS za ≠ sctx.tK := fun h => hza_ne (Subtype.ext (congrArg Subtype.val h : za.1 = ctx.t))
    have hzb_ne_za_s : liftS zb ≠ liftS za := fun h => hza_ne_zb (Subtype.ext (congrArg (fun k : sctx.KVert => k.1) h).symm)
    have hdb_eq_c : ∀ d : ctx.KVert, ctx.J.Adj zb d → d ≠ ctx.bK → ctx.J.degree d = 2 →
        d = ctx.c_mateK := by
      intro d hzd hdb hd2
      have hres := (case2_2_switch_C6_za sctx ht_white htb hta
        (za := liftS zb) (zb := liftS za) hzb_ne_s hzb_adj hza_ne_s hza_adj hzb_ne_za_s
        (by rw [hdeg_s]; exact hboth.2) (by rw [hdeg_s]; exact hboth.1)).2
        (liftS d) hzd (fun h => hdb (Subtype.ext (congrArg Subtype.val h : d.1 = ctx.b)))
        (by rw [hdeg_s]; exact hd2)
      exact Subtype.ext (congrArg Subtype.val hres : d.1 = ctx.c_mate)
    by_cases hda_low : ∃ d : ctx.KVert, ctx.J.Adj za d ∧ d ≠ ctx.aK ∧ ctx.J.degree d = 2
    · obtain ⟨d, hzd, hda, hd2⟩ := hda_low
      have heq := hda_eq_c d hzd hda hd2
      subst heq
      exact case2_2_switch_c_za_contra ctx hHY ht_white hta htb hza_ne hza_adj hzb_ne hzb_adj
        hza_ne_zb hboth.1 hboth.2 hnc_zazb hzd
    · by_cases hdb_low : ∃ d : ctx.KVert, ctx.J.Adj zb d ∧ d ≠ ctx.bK ∧ ctx.J.degree d = 2
      · obtain ⟨d, hzd, hdb, hd2⟩ := hdb_low
        have heq := hdb_eq_c d hzd hdb hd2
        subst heq
        exact case2_2_switch_c_za_contra sctx hHY ht_white htb hta
          (za := liftS zb) (zb := liftS za) hzb_ne_s hzb_adj hza_ne_s hza_adj hzb_ne_za_s
          (by rw [hdeg_s]; exact hboth.2) (by rw [hdeg_s]; exact hboth.1)
          ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc_zazb) hzd
      · push Not at hda_low hdb_low
        refine endportDistinct_case2_2_core ctx hHY ht_white hta htb hza_ne hza_adj
          hzb_ne hzb_adj hza_ne_zb (Or.inr ⟨?_, ?_⟩)
        · intro d hzd hda
          have hge := ctx.hJ_deg_ge_two d; have hle := ctx.hJ_deg_le_three d
          have hne2 := hda_low d hzd hda; omega
        · intro d hzd hdb
          have hge := ctx.hJ_deg_ge_two d; have hle := ctx.hJ_deg_le_three d
          have hne2 := hdb_low d hzd hdb; omega
  · exact endportDistinct_case2_2_core ctx hHY ht_white hta htb hza_ne hza_adj
      hzb_ne hzb_adj hza_ne_zb (Or.inl hboth)

end Case2_2

/-! ## 3. Subcase 2.3 (`endportDistinct_case2_3`) -/

/-- Induced subgraph of `M` on the complement `{w // w ∉ X}` of a finset `X`. -/
private def induceCompl {W : Type*} [DecidableEq W] (M : SimpleGraph W) (X : Finset W) :
    SimpleGraph {w : W // w ∉ X} where
  Adj x y := M.Adj x.1 y.1
  symm := ⟨fun _ _ h => M.symm.symm _ _ h⟩
  loopless := ⟨fun x h => M.loopless.irrefl x.1 h⟩

private instance instDecidableRelInduceCompl {W : Type*} [DecidableEq W]
    (M : SimpleGraph W) [DecidableRel M.Adj] (X : Finset W) :
    DecidableRel (induceCompl M X).Adj :=
  fun x y => inferInstanceAs (Decidable (M.Adj x.1 y.1))

section Case2_3

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {v : V}

/-- Subcase 2.3.1: `w' ≠ tK` and `x_z ≠ c_mateK`. Switching
`U8 = {P, u, Q, b, z, a, x_z, w'}` in `H` at zero loss creates a noncrossing edge `t - a`,
contradicting `(noncrossingGraph H c').degree t = 0`. -/
private lemma case2_3_case1 (ctx : EndportDistinctCtx G v)
    (ht_white : ctx.c ctx.t ≠ ctx.c ctx.u)
    (hta : ctx.J.Adj ctx.tK ctx.aK)
    {z x_z w' : ctx.KVert}
    (hz_ne_t : z ≠ ctx.tK) (hz_adj_a : ctx.J.Adj ctx.aK z) (hz_adj_b : ctx.J.Adj z ctx.bK)
    (hz_deg3 : ctx.J.degree z = 3)
    (hxz_ne_a : x_z ≠ ctx.aK) (hxz_ne_b : x_z ≠ ctx.bK)
    (hw'_ne_a : w' ≠ ctx.aK) (hw'_ne_b : w' ≠ ctx.bK)
    (hw'_ne_z : w' ≠ z)
    (hz_xz : ctx.J.Adj z x_z) (hxz_w' : ctx.J.Adj x_z w')
    (hxz_deg2 : ctx.J.degree x_z = 2) (hw'_deg2 : ctx.J.degree w' = 2)
    (hw'_ne_t : w' ≠ ctx.tK) (hxz_ne_c : x_z ≠ ctx.c_mateK) :
    False := by
  obtain ⟨_, _, _, hcol, _, _, _, _, _⟩ := endportDistinct_frozen_core ctx
  have hd := ctx.hdistinct
  have hz_col : ctx.cK z ≠ ctx.c ctx.u := fun h => hz_adj_a.2 (hcol.1.trans h.symm)
  have hxz_col : ctx.cK x_z = ctx.c ctx.u := bool_eq_of_ne_right (ctx.J.symm.symm _ _ hz_xz).2 hz_col
  have hw'_col : ctx.cK w' ≠ ctx.c ctx.u := fun h => hxz_w'.2 (hxz_col.trans h.symm)
  have hz_a : z ≠ ctx.aK := fun h => hz_col (h ▸ hcol.1)
  have hz_b : z ≠ ctx.bK := fun h => hz_col (h ▸ hcol.2.1)
  have hxz_t : x_z ≠ ctx.tK := fun h => ht_white (by subst h; exact hxz_col)
  have hxz_z : x_z ≠ z := (ctx.J.ne_of_adj hz_xz).symm
  have hw'_xz : w' ≠ x_z := (ctx.J.ne_of_adj hxz_w').symm
  have hw'_c : w' ≠ ctx.c_mateK := fun h => hw'_col (h ▸ hcol.2.2.1)
  -- Distinctness of all 8 vertices in `H`.
  have hPu_ne : ctx.P ≠ ctx.u := (crossingGraph ctx.H ctx.c).ne_of_adj ctx.hPu
  have huQ_ne : ctx.u ≠ ctx.Q := (crossingGraph ctx.H ctx.c).ne_of_adj ctx.huQ
  have haP : ctx.a ≠ ctx.P := fun h => hd.1 (by simp [h])
  have haQ : ctx.a ≠ ctx.Q := fun h => hd.1 (by simp [h])
  have hbP : ctx.b ≠ ctx.P := fun h => hd.2.1 (by simp [h])
  have hbQ : ctx.b ≠ ctx.Q := fun h => hd.2.1 (by simp [h])
  have hzP : z.1 ≠ ctx.P := fun h => z.2 (by simp [h])
  have hzu : z.1 ≠ ctx.u := fun h => z.2 (by simp [h])
  have hzQ : z.1 ≠ ctx.Q := fun h => z.2 (by simp [h])
  have hza1 : z.1 ≠ ctx.a := fun h => hz_a (Subtype.ext h)
  have hzb1 : z.1 ≠ ctx.b := fun h => hz_b (Subtype.ext h)
  have hzt1 : z.1 ≠ ctx.t := fun h => hz_ne_t (Subtype.ext h)
  have hxzP : x_z.1 ≠ ctx.P := fun h => x_z.2 (by simp [h])
  have hxzu : x_z.1 ≠ ctx.u := fun h => x_z.2 (by simp [h])
  have hxzQ : x_z.1 ≠ ctx.Q := fun h => x_z.2 (by simp [h])
  have hxza1 : x_z.1 ≠ ctx.a := fun h => hxz_ne_a (Subtype.ext h)
  have hxzb1 : x_z.1 ≠ ctx.b := fun h => hxz_ne_b (Subtype.ext h)
  have hxz_z1 : x_z.1 ≠ z.1 := fun h => hxz_z (Subtype.ext h)
  have hxzt1 : x_z.1 ≠ ctx.t := fun h => hxz_t (Subtype.ext h)
  have hxzc1 : x_z.1 ≠ ctx.c_mate := fun h => hxz_ne_c (Subtype.ext h)
  have hwP : w'.1 ≠ ctx.P := fun h => w'.2 (by simp [h])
  have hwu : w'.1 ≠ ctx.u := fun h => w'.2 (by simp [h])
  have hwQ : w'.1 ≠ ctx.Q := fun h => w'.2 (by simp [h])
  have hwa1 : w'.1 ≠ ctx.a := fun h => hw'_ne_a (Subtype.ext h)
  have hwb1 : w'.1 ≠ ctx.b := fun h => hw'_ne_b (Subtype.ext h)
  have hwz1 : w'.1 ≠ z.1 := fun h => hw'_ne_z (Subtype.ext h)
  have hwxz1 : w'.1 ≠ x_z.1 := fun h => hw'_xz (Subtype.ext h)
  have hwt1 : w'.1 ≠ ctx.t := fun h => hw'_ne_t (Subtype.ext h)
  have hwc1 : w'.1 ≠ ctx.c_mate := fun h => hw'_c (Subtype.ext h)
  -- Degrees and noncrossing degrees in `H`.
  have hord : ∀ k : ctx.KVert, k ≠ ctx.aK → k ≠ ctx.bK → k ≠ ctx.tK →
      ctx.H.degree k.1 = 3 ∧ (crossingGraph ctx.H ctx.c).degree k.1 = ctx.J.degree k := by
    intro k hka hkb hkt
    have h3 : ctx.H.degree k.1 = 3 := by
      rcases ctx.base.hdegH_two_or_three k.1 with h2 | h3
      · rcases (ctx.hports_eq k.1).mp h2 with h | h | h
        · exact (k.2 (by simp [h])).elim
        · exact (k.2 (by simp [h])).elim
        · exact (hkt (Subtype.ext h)).elim
      · exact h3
    have hc : (crossingGraph ctx.H ctx.c).degree k.1 = ctx.J.degree k := by
      have h := ctx.hJ_deg k; simp only [hka, hkb, or_self, ↓reduceIte, Nat.sub_zero] at h; omega
    exact ⟨h3, hc⟩
  have hz_ord := hord z hz_a hz_b hz_ne_t
  have hxz_ord := hord x_z hxz_ne_a hxz_ne_b hxz_t
  have hw'_ord := hord w' hw'_ne_a hw'_ne_b hw'_ne_t
  have hP0 : (noncrossingGraph ctx.H ctx.c).degree ctx.P = 0 :=
    (ctx.base.hport_cdeg ctx.hmax ctx.hP_deg).2
  have hQ0 : (noncrossingGraph ctx.H ctx.c).degree ctx.Q = 0 :=
    (ctx.base.hport_cdeg ctx.hmax ctx.hQ_deg).2
  have ha0 := ctx.ha_deg_high.2.2
  have hb0 := ctx.hb_deg_high.2.2
  have hz0 : (noncrossingGraph ctx.H ctx.c).degree z.1 = 0 := by
    have := degree_crossing_add_noncrossing ctx.H ctx.c z.1; omega
  have hxz_nc1 : (noncrossingGraph ctx.H ctx.c).degree x_z.1 = 1 := by
    have := degree_crossing_add_noncrossing ctx.H ctx.c x_z.1; omega
  have hw'_nc1 : (noncrossingGraph ctx.H ctx.c).degree w'.1 = 1 := by
    have := degree_crossing_add_noncrossing ctx.H ctx.c w'.1; omega
  have hP_c2 : (crossingGraph ctx.H ctx.c).degree ctx.P = 2 := ctx.hP_cdeg
  have hQ_c2 : (crossingGraph ctx.H ctx.c).degree ctx.Q = 2 := ctx.hQ_cdeg
  have hu_c2 : (crossingGraph ctx.H ctx.c).degree ctx.u = 2 := ctx.hu_cdeg
  have hu_d3 : ctx.H.degree ctx.u = 3 := ctx.hu_deg
  let U8 : Finset {s : V | s ≠ v} := {ctx.P, ctx.u, ctx.Q, ctx.b, z.1, ctx.a, x_z.1, w'.1}
  have hsl8 : ∑ s ∈ U8, switchSlack ctx.H ctx.c s = 16 := by
    have hsl_P : switchSlack ctx.H ctx.c ctx.P = 2 := by unfold switchSlack; omega
    have hsl_u : switchSlack ctx.H ctx.c ctx.u = 1 := by
      have := degree_crossing_add_noncrossing ctx.H ctx.c ctx.u; unfold switchSlack; omega
    have hsl_Q : switchSlack ctx.H ctx.c ctx.Q = 2 := by unfold switchSlack; omega
    have hsl_b : switchSlack ctx.H ctx.c ctx.b = 3 := by
      have := ctx.hb_deg_high; unfold switchSlack; omega
    have hsl_z : switchSlack ctx.H ctx.c z.1 = 3 := by unfold switchSlack; omega
    have hsl_a : switchSlack ctx.H ctx.c ctx.a = 3 := by
      have := ctx.ha_deg_high; unfold switchSlack; omega
    have hsl_xz : switchSlack ctx.H ctx.c x_z.1 = 1 := by unfold switchSlack; omega
    have hsl_w' : switchSlack ctx.H ctx.c w'.1 = 1 := by unfold switchSlack; omega
    dsimp only [U8]
    rw [Finset.sum_insert (by simp [hPu_ne, ctx.hPQ, hbP.symm, hzP.symm, haP.symm, hxzP.symm, hwP.symm]),
      Finset.sum_insert (by simp [huQ_ne, ctx.hb_ne_u.symm, hzu.symm, ctx.ha_ne_u.symm, hxzu.symm, hwu.symm]),
      Finset.sum_insert (by simp [hbQ.symm, hzQ.symm, haQ.symm, hxzQ.symm, hwQ.symm]),
      Finset.sum_insert (by simp [hzb1.symm, ctx.hab.symm, hxzb1.symm, hwb1.symm]),
      Finset.sum_insert (by simp [hza1, hxz_z1.symm, hwz1.symm]),
      Finset.sum_insert (by simp [hxza1.symm, hwa1.symm]),
      Finset.sum_pair hwxz1.symm,
      hsl_P, hsl_u, hsl_Q, hsl_b, hsl_z, hsl_a, hsl_xz, hsl_w']
    norm_num
  have hF8 : 8 ≤ edgeCountIn (crossingGraph ctx.H ctx.c) U8 := by
    have h2e := two_mul_edgeCountIn (crossingGraph ctx.H ctx.c) U8
    have hP_in : ctx.P ∈ U8 := by simp [U8]
    have hu_in : ctx.u ∈ U8 := by simp [U8]
    have hQ_in : ctx.Q ∈ U8 := by simp [U8]
    have hb_in : ctx.b ∈ U8 := by simp [U8]
    have hz_in : z.1 ∈ U8 := by simp [U8]
    have ha_in : ctx.a ∈ U8 := by simp [U8]
    have hxz_in : x_z.1 ∈ U8 := by simp [U8]
    have hw_in : w'.1 ∈ U8 := by simp [U8]
    have hPu_H : (crossingGraph ctx.H ctx.c).Adj ctx.P ctx.u := ctx.hPu
    have huQ_H : (crossingGraph ctx.H ctx.c).Adj ctx.u ctx.Q := ctx.huQ
    have haP_H : (crossingGraph ctx.H ctx.c).Adj ctx.P ctx.a := ctx.haP
    have hbQ_H : (crossingGraph ctx.H ctx.c).Adj ctx.Q ctx.b := ctx.hbQ
    have hza_H : (crossingGraph ctx.H ctx.c).Adj ctx.a z.1 := hz_adj_a
    have hzb_H : (crossingGraph ctx.H ctx.c).Adj z.1 ctx.b := hz_adj_b
    have hzxz_H : (crossingGraph ctx.H ctx.c).Adj z.1 x_z.1 := hz_xz
    have hxzw_H : (crossingGraph ctx.H ctx.c).Adj x_z.1 w'.1 := hxz_w'
    have h1 := card_inter_ge_two (U := U8) ctx.ha_ne_u.symm hPu_H haP_H hu_in ha_in
    have h2 := card_inter_ge_two (U := U8) ctx.hPQ
      ((crossingGraph ctx.H ctx.c).symm.symm _ _ hPu_H) huQ_H hP_in hQ_in
    have h3 := card_inter_ge_two (U := U8) ctx.hb_ne_u.symm
      ((crossingGraph ctx.H ctx.c).symm.symm _ _ huQ_H) hbQ_H hu_in hb_in
    have h4 := card_inter_ge_two (U := U8) hzQ.symm
      ((crossingGraph ctx.H ctx.c).symm.symm _ _ hbQ_H)
      ((crossingGraph ctx.H ctx.c).symm.symm _ _ hzb_H) hQ_in hz_in
    have h5 := card_inter_ge_three (U := U8) ctx.hab hxza1.symm hxzb1.symm
      ((crossingGraph ctx.H ctx.c).symm.symm _ _ hza_H) hzb_H hzxz_H ha_in hb_in hxz_in
    have h6 := card_inter_ge_two (U := U8) hzP.symm
      ((crossingGraph ctx.H ctx.c).symm.symm _ _ haP_H) hza_H hP_in hz_in
    have h7 := card_inter_ge_two (U := U8) hwz1.symm
      ((crossingGraph ctx.H ctx.c).symm.symm _ _ hzxz_H) hxzw_H hz_in hw_in
    have h8 := card_inter_ge_one (U := U8)
      ((crossingGraph ctx.H ctx.c).symm.symm _ _ hxzw_H) hxz_in
    change 2 * edgeCountIn (crossingGraph ctx.H ctx.c) U8 =
      ∑ s ∈ ({ctx.P, ctx.u, ctx.Q, ctx.b, z.1, ctx.a, x_z.1, w'.1} : Finset _),
        ((crossingGraph ctx.H ctx.c).neighborFinset s ∩ U8).card at h2e
    rw [Finset.sum_insert (by simp [hPu_ne, ctx.hPQ, hbP.symm, hzP.symm, haP.symm, hxzP.symm, hwP.symm]),
      Finset.sum_insert (by simp [huQ_ne, ctx.hb_ne_u.symm, hzu.symm, ctx.ha_ne_u.symm, hxzu.symm, hwu.symm]),
      Finset.sum_insert (by simp [hbQ.symm, hzQ.symm, haQ.symm, hxzQ.symm, hwQ.symm]),
      Finset.sum_insert (by simp [hzb1.symm, ctx.hab.symm, hxzb1.symm, hwb1.symm]),
      Finset.sum_insert (by simp [hza1, hxz_z1.symm, hwz1.symm]),
      Finset.sum_insert (by simp [hxza1.symm, hwa1.symm]),
      Finset.sum_pair hwxz1.symm] at h2e
    omega
  have hN8 : edgeCountIn (noncrossingGraph ctx.H ctx.c) U8 = 0 := by
    apply edgeCountIn_eq_zero_of_indep
    intro s₁ hs₁ s₂ hs₂ hnc
    simp only [U8, Finset.mem_insert, Finset.mem_singleton] at hs₁ hs₂
    rcases hs₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact not_adj_of_deg_zero hP0 hnc
    · rcases hs₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact not_adj_of_deg_zero hP0 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
      · exact (noncrossingGraph ctx.H ctx.c).loopless.irrefl _ hnc
      · exact not_adj_of_deg_zero hQ0 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
      · exact not_adj_of_deg_zero hb0 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
      · exact not_adj_of_deg_zero hz0 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
      · exact not_adj_of_deg_zero ha0 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
      · exact hxzc1 (maxCut_noncrossing_matching ctx.base.hsubcubicH ctx.hmax hnc ctx.huc)
      · exact hwc1 (maxCut_noncrossing_matching ctx.base.hsubcubicH ctx.hmax hnc ctx.huc)
    · exact not_adj_of_deg_zero hQ0 hnc
    · exact not_adj_of_deg_zero hb0 hnc
    · exact not_adj_of_deg_zero hz0 hnc
    · exact not_adj_of_deg_zero ha0 hnc
    · rcases hs₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact not_adj_of_deg_zero hP0 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
      · exact hxzc1 (maxCut_noncrossing_matching ctx.base.hsubcubicH ctx.hmax
          ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc) ctx.huc)
      · exact not_adj_of_deg_zero hQ0 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
      · exact not_adj_of_deg_zero hb0 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
      · exact not_adj_of_deg_zero hz0 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
      · exact not_adj_of_deg_zero ha0 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
      · exact (noncrossingGraph ctx.H ctx.c).loopless.irrefl _ hnc
      · exact hw'_col (hnc.2.symm.trans hxz_col)
    · rcases hs₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact not_adj_of_deg_zero hP0 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
      · exact hwc1 (maxCut_noncrossing_matching ctx.base.hsubcubicH ctx.hmax
          ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc) ctx.huc)
      · exact not_adj_of_deg_zero hQ0 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
      · exact not_adj_of_deg_zero hb0 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
      · exact not_adj_of_deg_zero hz0 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
      · exact not_adj_of_deg_zero ha0 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
      · exact hw'_col (hnc.2.trans hxz_col)
      · exact (noncrossingGraph ctx.H ctx.c).loopless.irrefl _ hnc
  have hloss_nn : 0 ≤ (∑ s ∈ U8, switchSlack ctx.H ctx.c s) -
      2 * (edgeCountIn (crossingGraph ctx.H ctx.c) U8 : ℤ) +
      2 * (edgeCountIn (noncrossingGraph ctx.H ctx.c) U8 : ℤ) :=
    isMaxCut_switchLoss_nonneg ctx.hmax U8
  have hloss0 : (∑ s ∈ U8, switchSlack ctx.H ctx.c s) -
      2 * (edgeCountIn (crossingGraph ctx.H ctx.c) U8 : ℤ) +
      2 * (edgeCountIn (noncrossingGraph ctx.H ctx.c) U8 : ℤ) = 0 := by
    rw [hsl8, hN8] at hloss_nn ⊢; omega
  let c' := switchCut ctx.c U8
  have hmax' : IsMaxCut ctx.H c' := isMaxCut_switchCut_of_loss_eq_zero ctx.hmax hloss0
  have ht_not_U8 : ctx.t ∉ U8 := by
    have htu : ctx.t ≠ ctx.u := fun h => hd.2.2.2.1 (by simp [h])
    simp only [U8, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨ctx.htP, htu, ctx.htQ, hd.2.2.2.2.2.2.2.1.symm, hzt1.symm,
      hd.2.2.2.2.2.2.1.symm, hxzt1.symm, hwt1.symm⟩
  have ha_in_U8 : ctx.a ∈ U8 := by simp [U8]
  have hnc'_ta : (noncrossingGraph ctx.H c').Adj ctx.t ctx.a := by
    refine ⟨hta.1, ?_⟩
    simp only [c', switchCut, ht_not_U8, ha_in_U8, ↓reduceIte]
    exact (bool_not_eq_of_ne hta.2.symm).symm
  exact not_adj_of_deg_zero (ctx.base.hport_cdeg hmax' ctx.ht_deg).2 hnc'_ta

/-- Subcase 2.3.2: `w' ≠ tK` and `x_z = c_mateK`. Switching `U2 = {c_mate, w'}` in `H` at zero
loss makes both `u` and `a` have crossing degree 3, while every common `H`-neighbor of two distinct
ports `{P, Q, t}` lies in `{u, a}`, contradicting `huni`. -/
private lemma case2_3_case2 (ctx : EndportDistinctCtx G v)
    (ht_white : ctx.c ctx.t ≠ ctx.c ctx.u)
    (hta : ctx.J.Adj ctx.tK ctx.aK) (htb_not : ¬ ctx.J.Adj ctx.tK ctx.bK)
    {z w' : ctx.KVert}
    (hz_ne_t : z ≠ ctx.tK) (hz_adj_a : ctx.J.Adj ctx.aK z)
    (hw'_ne_a : w' ≠ ctx.aK) (hw'_ne_b : w' ≠ ctx.bK) (hw'_ne_z : w' ≠ z)
    (hc_w' : ctx.J.Adj ctx.c_mateK w') (hw'_deg2 : ctx.J.degree w' = 2)
    (hw'_ne_t : w' ≠ ctx.tK) :
    False := by
  obtain ⟨_, _, hdK, hcol, _, _, _, _, _⟩ := endportDistinct_frozen_core ctx
  have hd := ctx.hdistinct
  have hw'_col : ctx.cK w' ≠ ctx.c ctx.u := fun h => hc_w'.2 (hcol.2.2.1.trans h.symm)
  have hw'_c : w' ≠ ctx.c_mateK := (ctx.J.ne_of_adj hc_w').symm
  have hw'_c1 : w'.1 ≠ ctx.c_mate := fun h => hw'_c (Subtype.ext h)
  have hw'_degH : ctx.H.degree w'.1 = 3 := by
    rcases ctx.base.hdegH_two_or_three w'.1 with h2 | h3
    · rcases (ctx.hports_eq w'.1).mp h2 with h | h | h
      · exact (w'.2 (by simp [h])).elim
      · exact (w'.2 (by simp [h])).elim
      · exact (hw'_ne_t (Subtype.ext h)).elim
    · exact h3
  have hw'_cdegH : (crossingGraph ctx.H ctx.c).degree w'.1 = 2 := by
    have h := ctx.hJ_deg w'; simp only [hw'_ne_a, hw'_ne_b, or_self, ↓reduceIte, Nat.sub_zero] at h; omega
  have hw'_nc1 : (noncrossingGraph ctx.H ctx.c).degree w'.1 = 1 := by
    have := degree_crossing_add_noncrossing ctx.H ctx.c w'.1; omega
  let U2 : Finset {s : V | s ≠ v} := {ctx.c_mate, w'.1}
  have hloss0 : (∑ s ∈ U2, switchSlack ctx.H ctx.c s) -
      2 * (edgeCountIn (crossingGraph ctx.H ctx.c) U2 : ℤ) +
      2 * (edgeCountIn (noncrossingGraph ctx.H ctx.c) U2 : ℤ) = 0 := by
    dsimp only [U2]
    rw [Finset.sum_pair hw'_c1.symm,
      edgeCountIn_pair (crossingGraph ctx.H ctx.c) hw'_c1.symm,
      edgeCountIn_pair (noncrossingGraph ctx.H ctx.c) hw'_c1.symm,
      if_pos (show (crossingGraph ctx.H ctx.c).Adj ctx.c_mate w'.1 from hc_w')]
    have hnotnc : ¬ (noncrossingGraph ctx.H ctx.c).Adj ctx.c_mate w'.1 :=
      fun h => hw'_col (h.2.symm.trans hcol.2.2.1)
    rw [if_neg hnotnc]
    have hsl_c : switchSlack ctx.H ctx.c ctx.c_mate = 1 := by
      have := ctx.hc_mate_deg; unfold switchSlack; omega
    have hsl_w : switchSlack ctx.H ctx.c w'.1 = 1 := by unfold switchSlack; omega
    omega
  let c' := switchCut ctx.c U2
  have hmax' : IsMaxCut ctx.H c' := isMaxCut_switchCut_of_loss_eq_zero ctx.hmax hloss0
  have hP_not : ctx.P ∉ U2 := by
    have h1 : ctx.P ≠ ctx.c_mate := fun h => hd.2.2.1 (by simp [h.symm])
    have h2 : ctx.P ≠ w'.1 := fun h => w'.2 (by simp [h.symm])
    simp [U2, h1, h2]
  have hu_not : ctx.u ∉ U2 := by
    have h1 : ctx.u ≠ ctx.c_mate := fun h => hd.2.2.1 (by simp [h.symm])
    have h2 : ctx.u ≠ w'.1 := fun h => w'.2 (by simp [h.symm])
    simp [U2, h1, h2]
  have hQ_not : ctx.Q ∉ U2 := by
    have h1 : ctx.Q ≠ ctx.c_mate := fun h => hd.2.2.1 (by simp [h.symm])
    have h2 : ctx.Q ≠ w'.1 := fun h => w'.2 (by simp [h.symm])
    simp [U2, h1, h2]
  have ha_not : ctx.a ∉ U2 := by
    have h2 : ctx.a ≠ w'.1 := fun h => hw'_ne_a (Subtype.ext h.symm)
    simp [U2, hd.2.2.2.2.1, h2]
  have ht_not : ctx.t ∉ U2 := by
    have h2 : ctx.t ≠ w'.1 := fun h => hw'_ne_t (Subtype.ext h.symm)
    simp [U2, hd.2.2.2.2.2.2.2.2.symm, h2]
  have hz_not : z.1 ∉ U2 := by
    have hz_col : ctx.cK z ≠ ctx.c ctx.u := fun h => hz_adj_a.2 (hcol.1.trans h.symm)
    have h1 : z.1 ≠ ctx.c_mate := fun h => hz_col (by rw [show ctx.cK z = ctx.c z.1 from rfl, h]; exact hcol.2.2.1)
    have h2 : z.1 ≠ w'.1 := fun h => hw'_ne_z (Subtype.ext h.symm)
    simp [U2, h1, h2]
  have hc_in : ctx.c_mate ∈ U2 := by simp [U2]
  have hu_cdeg3 : (crossingGraph ctx.H c').degree ctx.u = 3 := by
    have h3 : 3 ≤ (crossingGraph ctx.H c').degree ctx.u := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hsub : ({ctx.P, ctx.Q, ctx.c_mate} : Finset _) ⊆
          (crossingGraph ctx.H c').neighborFinset ctx.u := by
        intro s hs
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rw [SimpleGraph.mem_neighborFinset]
        rcases hs with rfl | rfl | rfl
        · exact ⟨ctx.H.symm.symm _ _ ctx.hPu.1, by
            simp only [c', switchCut, hu_not, hP_not, ↓reduceIte]; exact ctx.hPu.2.symm⟩
        · exact ⟨ctx.huQ.1, by
            simp only [c', switchCut, hu_not, hQ_not, ↓reduceIte]; exact ctx.huQ.2⟩
        · exact ⟨ctx.huc.1, by
            simp only [c', switchCut, hu_not, hc_in, ↓reduceIte]; exact (bool_not_ne_of_eq ctx.huc.2.symm).symm⟩
      have hPc : ctx.P ≠ ctx.c_mate := fun h => hd.2.2.1 (by simp [h.symm])
      have hQc : ctx.Q ≠ ctx.c_mate := fun h => hd.2.2.1 (by simp [h.symm])
      have hcard3 : ({ctx.P, ctx.Q, ctx.c_mate} : Finset _).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hQc]; simp [ctx.hPQ, hPc]
      exact hcard3 ▸ Finset.card_le_card hsub
    have hsum := degree_crossing_add_noncrossing ctx.H c' ctx.u
    have hu3 : ctx.H.degree ctx.u = 3 := ctx.hu_deg
    omega
  have ha_cdeg3 : (crossingGraph ctx.H c').degree ctx.a = 3 := by
    have h3 : 3 ≤ (crossingGraph ctx.H c').degree ctx.a := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hsub : ({ctx.P, ctx.t, z.1} : Finset _) ⊆
          (crossingGraph ctx.H c').neighborFinset ctx.a := by
        intro s hs
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rw [SimpleGraph.mem_neighborFinset]
        rcases hs with rfl | rfl | rfl
        · exact ⟨ctx.H.symm.symm _ _ ctx.haP.1, by
            simp only [c', switchCut, ha_not, hP_not, ↓reduceIte]; exact ctx.haP.2.symm⟩
        · exact ⟨ctx.H.symm.symm _ _ hta.1, by
            simp only [c', switchCut, ha_not, ht_not, ↓reduceIte]; exact hta.2.symm⟩
        · exact ⟨hz_adj_a.1, by
            simp only [c', switchCut, ha_not, hz_not, ↓reduceIte]; exact hz_adj_a.2⟩
      have hPz : ctx.P ≠ z.1 := fun h => z.2 (by simp [h.symm])
      have htz : ctx.t ≠ z.1 := fun h => hz_ne_t (Subtype.ext h.symm)
      have hcard3 : ({ctx.P, ctx.t, z.1} : Finset _).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair htz]; simp [ctx.htP.symm, hPz]
      exact hcard3 ▸ Finset.card_le_card hsub
    have hsum := degree_crossing_add_noncrossing ctx.H c' ctx.a
    have ha3 : ctx.H.degree ctx.a = 3 := ctx.ha_deg_high.1
    omega
  -- Now `huni c' hmax'` gives a common neighbor `u'` of two distinct ports with `c'`-cdeg 2.
  obtain ⟨p', u', q', hpq', hp'2, _, hq'2, _, hu'c2, _, hp'u', hu'q'⟩ := ctx.base.huni c' hmax'
  change (crossingGraph ctx.H c').degree u' = 2 at hu'c2
  have hnot_Ht_u : ¬ ctx.H.Adj ctx.t ctx.u := by
    intro h
    rcases (ctx.hAdj_u_iff ctx.t).mp (ctx.H.symm.symm _ _ h) with h1 | h2 | h3
    · exact ctx.htP h1
    · exact ctx.htQ h2
    · exact hd.2.2.2.2.2.2.2.2 h3.symm
  have hnot_Ht_b : ¬ ctx.H.Adj ctx.t ctx.b := by
    intro h
    exact htb_not ⟨h, by rw [show ctx.cK ctx.tK = ctx.c ctx.t from rfl,
      show ctx.cK ctx.bK = ctx.c ctx.b from rfl, hcol.2.1]; exact ht_white⟩
  have hcontra_pair : ∀ {p₁ q₁},
      ctx.H.Adj p₁ u' → ctx.H.Adj u' q₁ →
      (p₁ = ctx.P ∧ q₁ = ctx.Q) ∨ (p₁ = ctx.P ∧ q₁ = ctx.t) ∨ (p₁ = ctx.Q ∧ q₁ = ctx.t) →
      False := by
    rintro p₁ q₁ hp₁ hq₁ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rcases (ctx.hAdj_P_iff u').mp hp₁ with rfl | rfl
      · omega
      · rcases (ctx.hAdj_Q_iff ctx.a).mp (ctx.H.symm.symm _ _ hq₁) with h | h
        · exact ctx.ha_ne_u h
        · exact ctx.hab h
    · rcases (ctx.hAdj_P_iff u').mp hp₁ with rfl | rfl
      · exact hnot_Ht_u (ctx.H.symm.symm _ _ hq₁)
      · omega
    · rcases (ctx.hAdj_Q_iff u').mp hp₁ with rfl | rfl
      · exact hnot_Ht_u (ctx.H.symm.symm _ _ hq₁)
      · exact hnot_Ht_b (ctx.H.symm.symm _ _ hq₁)
  rcases (ctx.hports_eq p').mp hp'2 with rfl | rfl | rfl <;>
    rcases (ctx.hports_eq q').mp hq'2 with rfl | rfl | rfl
  · exact hpq' rfl
  · exact hcontra_pair hp'u'.1 hu'q'.1 (Or.inl ⟨rfl, rfl⟩)
  · exact hcontra_pair hp'u'.1 hu'q'.1 (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · exact hcontra_pair (ctx.H.symm.symm _ _ hu'q'.1) (ctx.H.symm.symm _ _ hp'u'.1) (Or.inl ⟨rfl, rfl⟩)
  · exact hpq' rfl
  · exact hcontra_pair hp'u'.1 hu'q'.1 (Or.inr (Or.inr ⟨rfl, rfl⟩))
  · exact hcontra_pair (ctx.H.symm.symm _ _ hu'q'.1) (ctx.H.symm.symm _ _ hp'u'.1) (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · exact hcontra_pair (ctx.H.symm.symm _ _ hu'q'.1) (ctx.H.symm.symm _ _ hp'u'.1) (Or.inr (Or.inr ⟨rfl, rfl⟩))
  · exact hpq' rfl

/-- Subcase 2.3.4: `w' = tK` and `x_z = c_mateK`. Deleting the 8-vertex block
`X = {P, u, Q, c_mate, t, a, z, b}` from `H` leaves a connected triangle-free 1-pole graph `H'`
of order `4m - 5` with unique degree-2 vertex `z_b`; applying `hOnePole` gives an isolating set of
size `≤ m - 2`, which together with `{a, b}` isolates `H` in size `≤ m`. -/
private lemma case2_3_case4 (ctx : EndportDistinctCtx G v)
    (hOnePole : ∀ (n : ℕ) (A : SimpleGraph (Fin n)) [DecidableRel A.Adj],
      A.Connected → A.CliqueFree 3 → ∀ r : Fin n, A.degree r = 2 →
      (∀ x : Fin n, x ≠ r → A.degree x = 3) → k12IsolationNumber A ≤ n / 4)
    (hta : ctx.J.Adj ctx.tK ctx.aK)
    {z : ctx.KVert}
    (hz_ne_t : z ≠ ctx.tK) (hz_adj_a : ctx.J.Adj ctx.aK z) (hz_adj_b : ctx.J.Adj z ctx.bK)
    (hz_c : ctx.J.Adj z ctx.c_mateK) (hc_t : ctx.J.Adj ctx.c_mateK ctx.tK) :
    False := by
  obtain ⟨_, hm_ge2, _, hcol, _, _, _, _, _⟩ := endportDistinct_frozen_core ctx
  have hd := ctx.hdistinct
  have hz_col : ctx.cK z ≠ ctx.c ctx.u := fun h => hz_adj_a.2 (hcol.1.trans h.symm)
  have hz_a : z ≠ ctx.aK := fun h => hz_col (h ▸ hcol.1)
  have hz_b : z ≠ ctx.bK := fun h => hz_col (h ▸ hcol.2.1)
  have hz_c_ne : z ≠ ctx.c_mateK := fun h => hz_col (h ▸ hcol.2.2.1)
  have hPu_ne : ctx.P ≠ ctx.u := (crossingGraph ctx.H ctx.c).ne_of_adj ctx.hPu
  have huQ_ne : ctx.u ≠ ctx.Q := (crossingGraph ctx.H ctx.c).ne_of_adj ctx.huQ
  have haP : ctx.a ≠ ctx.P := fun h => hd.1 (by simp [h])
  have haQ : ctx.a ≠ ctx.Q := fun h => hd.1 (by simp [h])
  have hbP : ctx.b ≠ ctx.P := fun h => hd.2.1 (by simp [h])
  have hbQ : ctx.b ≠ ctx.Q := fun h => hd.2.1 (by simp [h])
  have hcP : ctx.c_mate ≠ ctx.P := fun h => hd.2.2.1 (by simp [h])
  have hcu : ctx.c_mate ≠ ctx.u := fun h => hd.2.2.1 (by simp [h])
  have hcQ : ctx.c_mate ≠ ctx.Q := fun h => hd.2.2.1 (by simp [h])
  have htu : ctx.t ≠ ctx.u := fun h => hd.2.2.2.1 (by simp [h])
  have hzP : z.1 ≠ ctx.P := fun h => z.2 (by simp [h])
  have hzu : z.1 ≠ ctx.u := fun h => z.2 (by simp [h])
  have hzQ : z.1 ≠ ctx.Q := fun h => z.2 (by simp [h])
  have hza1 : z.1 ≠ ctx.a := fun h => hz_a (Subtype.ext h)
  have hzb1 : z.1 ≠ ctx.b := fun h => hz_b (Subtype.ext h)
  have hzc1 : z.1 ≠ ctx.c_mate := fun h => hz_c_ne (Subtype.ext h)
  have hzt1 : z.1 ≠ ctx.t := fun h => hz_ne_t (Subtype.ext h)
  -- Exact `H`-neighborhoods of `t, a, c_mate, z.1`, and third neighbor `zbH` of `b`.
  have hNt : ctx.H.neighborFinset ctx.t = {ctx.a, ctx.c_mate} := by
    symm; apply Finset.eq_of_subset_of_card_le
    · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [SimpleGraph.mem_neighborFinset]
      rcases hw with rfl | rfl
      · exact hta.1
      · exact ctx.H.symm.symm _ _ hc_t.1
    · rw [Finset.card_pair hd.2.2.2.2.1, SimpleGraph.card_neighborFinset_eq_degree, ctx.ht_deg]
  have hNa : ctx.H.neighborFinset ctx.a = {ctx.P, ctx.t, z.1} := by
    symm; apply Finset.eq_of_subset_of_card_le
    · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [SimpleGraph.mem_neighborFinset]
      rcases hw with rfl | rfl | rfl
      · exact ctx.H.symm.symm _ _ ctx.haP.1
      · exact ctx.H.symm.symm _ _ hta.1
      · exact hz_adj_a.1
    · rw [Finset.card_insert_of_notMem, Finset.card_pair hzt1.symm,
        SimpleGraph.card_neighborFinset_eq_degree, ctx.ha_deg_high.1]
      simp [ctx.htP.symm, hzP.symm]
  have hNc : ctx.H.neighborFinset ctx.c_mate = {ctx.u, ctx.t, z.1} := by
    symm; apply Finset.eq_of_subset_of_card_le
    · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [SimpleGraph.mem_neighborFinset]
      rcases hw with rfl | rfl | rfl
      · exact ctx.H.symm.symm _ _ ctx.huc.1
      · exact hc_t.1
      · exact ctx.H.symm.symm _ _ hz_c.1
    · rw [Finset.card_insert_of_notMem, Finset.card_pair hzt1.symm,
        SimpleGraph.card_neighborFinset_eq_degree, ctx.hc_mate_deg.1]
      simp [htu.symm, hzu.symm]
  have hz_degH : ctx.H.degree z.1 = 3 := by
    rcases ctx.base.hdegH_two_or_three z.1 with h2 | h3
    · rcases (ctx.hports_eq z.1).mp h2 with h | h | h
      · exact (hzP h).elim
      · exact (hzQ h).elim
      · exact (hzt1 h).elim
    · exact h3
  have hNz : ctx.H.neighborFinset z.1 = {ctx.a, ctx.b, ctx.c_mate} := by
    symm; apply Finset.eq_of_subset_of_card_le
    · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [SimpleGraph.mem_neighborFinset]
      rcases hw with rfl | rfl | rfl
      · exact ctx.H.symm.symm _ _ hz_adj_a.1
      · exact hz_adj_b.1
      · exact hz_c.1
    · rw [Finset.card_insert_of_notMem, Finset.card_pair hd.2.2.2.2.2.1,
        SimpleGraph.card_neighborFinset_eq_degree, hz_degH]
      simp [ctx.hab, hd.2.2.2.2.1]
  obtain ⟨zbH, hzb_Q, hzb_z, hzb_adj_b, hNb⟩ := exists_third_neighbor_deg_three ctx.hb_deg_high.1
    hzQ.symm (ctx.H.symm.symm _ _ ctx.hbQ.1) (ctx.H.symm.symm _ _ hz_adj_b.1)
  let X : Finset {s : V | s ≠ v} := {ctx.P, ctx.u, ctx.Q, ctx.c_mate, ctx.t, ctx.a, z.1, ctx.b}
  have hX_card : X.card = 8 := by
    dsimp only [X]
    rw [Finset.card_insert_of_notMem (by simp [hPu_ne, ctx.hPQ, hcP.symm, ctx.htP.symm, haP.symm, hzP.symm, hbP.symm]),
      Finset.card_insert_of_notMem (by simp [huQ_ne, hcu.symm, htu.symm, ctx.ha_ne_u.symm, hzu.symm, ctx.hb_ne_u.symm]),
      Finset.card_insert_of_notMem (by simp [hcQ.symm, ctx.htQ.symm, haQ.symm, hzQ.symm, hbQ.symm]),
      Finset.card_insert_of_notMem (by simp [hd.2.2.2.2.2.2.2.2, hd.2.2.2.2.1.symm, hzc1.symm, hd.2.2.2.2.2.1.symm]),
      Finset.card_insert_of_notMem (by simp [hd.2.2.2.2.2.2.1.symm, hzt1.symm, hd.2.2.2.2.2.2.2.1.symm]),
      Finset.card_insert_of_notMem (by simp [hza1.symm, ctx.hab]),
      Finset.card_pair hzb1]
  have hzb_not_X : zbH ∉ X := by
    simp only [X, Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_, hzb_Q, ?_, ?_, ?_, hzb_z, (ctx.H.ne_of_adj hzb_adj_b).symm⟩
    · rintro rfl; rcases (ctx.hAdj_P_iff ctx.b).mp (ctx.H.symm.symm _ _ hzb_adj_b) with h | h
      · exact ctx.hb_ne_u h
      · exact ctx.hab h.symm
    · rintro rfl; rcases (ctx.hAdj_u_iff ctx.b).mp (ctx.H.symm.symm _ _ hzb_adj_b) with h | h | h
      · exact hbP h
      · exact hbQ h
      · exact hd.2.2.2.2.2.1 h
    · rintro rfl
      have hm' : ctx.b ∈ ctx.H.neighborFinset ctx.c_mate :=
        (SimpleGraph.mem_neighborFinset _ _ _).mpr (ctx.H.symm.symm _ _ hzb_adj_b)
      rw [hNc] at hm'; simp only [Finset.mem_insert, Finset.mem_singleton] at hm'
      rcases hm' with h | h | h
      · exact ctx.hb_ne_u h
      · exact hd.2.2.2.2.2.2.2.1 h
      · exact hzb1 h.symm
    · rintro rfl
      have hm' : ctx.b ∈ ctx.H.neighborFinset ctx.t :=
        (SimpleGraph.mem_neighborFinset _ _ _).mpr (ctx.H.symm.symm _ _ hzb_adj_b)
      rw [hNt] at hm'; simp only [Finset.mem_insert, Finset.mem_singleton] at hm'
      rcases hm' with h | h
      · exact ctx.hab h.symm
      · exact hd.2.2.2.2.2.1 h
    · rintro rfl
      have hm' : ctx.b ∈ ctx.H.neighborFinset ctx.a :=
        (SimpleGraph.mem_neighborFinset _ _ _).mpr (ctx.H.symm.symm _ _ hzb_adj_b)
      rw [hNa] at hm'; simp only [Finset.mem_insert, Finset.mem_singleton] at hm'
      rcases hm' with h | h | h
      · exact hbP h
      · exact hd.2.2.2.2.2.2.2.1 h
      · exact hzb1 h.symm
  -- Unique bridge between `X` and `V(H) \ X` is `b - zbH`.
  have hbridge : ∀ x y : {s : V | s ≠ v}, x ∈ X → y ∉ X → ctx.H.Adj x y →
      x = ctx.b ∧ y = zbH := by
    intro x y hx hy hxy
    have hmem : y ∈ ctx.H.neighborFinset x := (SimpleGraph.mem_neighborFinset _ _ _).mpr hxy
    simp only [X, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso; rcases (ctx.hAdj_P_iff y).mp hxy with rfl | rfl <;> exact hy (by simp [X])
    · exfalso; rcases (ctx.hAdj_u_iff y).mp hxy with rfl | rfl | rfl <;> exact hy (by simp [X])
    · exfalso; rcases (ctx.hAdj_Q_iff y).mp hxy with rfl | rfl <;> exact hy (by simp [X])
    · exfalso; rw [hNc] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl <;> exact hy (by simp [X])
    · exfalso; rw [hNt] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl <;> exact hy (by simp [X])
    · exfalso; rw [hNa] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl <;> exact hy (by simp [X])
    · exfalso; rw [hNz] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl <;> exact hy (by simp [X])
    · refine ⟨rfl, ?_⟩
      rw [hNb] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact (hy (by simp [X])).elim
      · exact (hy (by simp [X])).elim
      · rfl
  let H' := induceCompl ctx.H X
  let zb' : {s : {w : V | w ≠ v} // s ∉ X} := ⟨zbH, hzb_not_X⟩
  have hcardH' : Fintype.card {s : {w : V | w ≠ v} // s ∉ X} = 4 * ctx.m - 5 := by
    have hcardH : Fintype.card {w : V | w ≠ v} = 4 * ctx.m + 3 := by
      have hV : Fintype.card V = 4 * (ctx.m + 1) := by
        have ht := ctx.base.htight
        dsimp [EndportDistinctCtx.m] at hm_ge2 ⊢; omega
      have hH := Fintype.card_subtype_compl (fun w : V => w = v)
      have hcard_eq : Fintype.card {w : V | w ≠ v} = Fintype.card {w : V // ¬ w = v} := rfl
      have hv1 : Fintype.card {w : V // w = v} = 1 := Fintype.card_unique
      rw [hcard_eq, hH, hv1, hV]; omega
    have h1 : Fintype.card {s : {w : V | w ≠ v} // s ∉ X} =
        (Finset.univ \ X).card := by
      rw [Fintype.card_subtype]; congr 1; ext s; simp
    rw [h1, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcardH, hX_card]; omega
  have hconnH' : H'.Connected := by
    have : Nonempty {s : {w : V | w ≠ v} // s ∉ X} := ⟨zb'⟩
    let g : {w : V | w ≠ v} → {s : {w : V | w ≠ v} // s ∉ X} := fun s =>
      if hs : s ∉ X then ⟨s, hs⟩ else zb'
    have hstep : ∀ x y : {w : V | w ≠ v}, ctx.H.Adj x y → H'.Reachable (g x) (g y) := by
      intro x y hxy
      by_cases hx : x ∉ X <;> by_cases hy : y ∉ X
      · dsimp only [g]; rw [dif_pos hx, dif_pos hy]; exact SimpleGraph.Adj.reachable hxy
      · dsimp only [g]; rw [dif_pos hx, dif_neg hy]
        push Not at hy
        have hbr := (hbridge y x hy hx (ctx.H.symm.symm _ _ hxy)).2
        have : (⟨x, hx⟩ : {s // s ∉ X}) = zb' := Subtype.ext hbr
        rw [this]
      · dsimp only [g]; rw [dif_neg hx, dif_pos hy]
        push Not at hx
        have hbr := (hbridge x y hx hy hxy).2
        have : (⟨y, hy⟩ : {s // s ∉ X}) = zb' := Subtype.ext hbr
        rw [this]
      · dsimp only [g]; rw [dif_neg hx, dif_neg hy]
    have hwalk : ∀ {x y : {w : V | w ≠ v}}, ctx.H.Walk x y → H'.Reachable (g x) (g y) := by
      intro x y p
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | cons h _ ih => exact (hstep _ _ h).trans ih
    refine ⟨fun x y => ?_⟩
    obtain ⟨p⟩ := ctx.base.hconnH.preconnected x.1 y.1
    have hgx : g x.1 = x := by dsimp [g]; rw [dif_pos x.2]
    have hgy : g y.1 = y := by dsimp [g]; rw [dif_pos y.2]
    rw [← hgx, ← hgy]; exact hwalk p
  have htfH' : H'.CliqueFree 3 := by
    intro s hs
    have himg : ctx.H.IsNClique 3 (s.map ⟨Subtype.val, Subtype.val_injective⟩) := by
      refine ⟨?_, by simp [hs.card_eq]⟩
      intro a ha b hb hab
      simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Function.Embedding.coeFn_mk] at ha hb
      obtain ⟨x, hx, rfl⟩ := ha; obtain ⟨y, hy, rfl⟩ := hb
      exact hs.1 hx hy (fun h => hab (congrArg Subtype.val h))
    exact ctx.base.htfH _ himg
  have hdeg_out_H : ∀ r : {s : {w : V | w ≠ v} // s ∉ X}, ctx.H.degree r.1 = 3 := by
    intro r
    rcases ctx.base.hdegH_two_or_three r.1 with h2 | h3
    · rcases (ctx.hports_eq r.1).mp h2 with h | h | h
      · exact (r.2 (by simp [X, h])).elim
      · exact (r.2 (by simp [X, h])).elim
      · exact (r.2 (by simp [X, h])).elim
    · exact h3
  have hdeg_zb' : H'.degree zb' = 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hbij : (H'.neighborFinset zb').card = ((ctx.H.neighborFinset zbH).erase ctx.b).card := by
      refine Finset.card_bij (fun r _ => r.1) ?_ ?_ ?_
      · intro r hr
        rw [SimpleGraph.mem_neighborFinset] at hr
        rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset]
        exact ⟨fun h => r.2 (by simp [X, h]), hr⟩
      · intro r₁ _ r₂ _ heq; exact Subtype.ext heq
      · intro w hw
        rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw
        have hw_not_X : w ∉ X := by
          intro hwX
          exact hw.1 (hbridge w zbH hwX hzb_not_X (ctx.H.symm.symm _ _ hw.2)).1
        exact ⟨⟨w, hw_not_X⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hw.2, rfl⟩
    rw [hbij, Finset.card_erase_of_mem
        ((SimpleGraph.mem_neighborFinset _ _ _).mpr (ctx.H.symm.symm _ _ hzb_adj_b)),
      SimpleGraph.card_neighborFinset_eq_degree, hdeg_out_H zb']
  have hdeg_other' : ∀ r : {s : {w : V | w ≠ v} // s ∉ X}, r ≠ zb' → H'.degree r = 3 := by
    intro r hr
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hbij : (H'.neighborFinset r).card = (ctx.H.neighborFinset r.1).card := by
      refine Finset.card_bij (fun s _ => s.1) ?_ ?_ ?_
      · intro s hs; rw [SimpleGraph.mem_neighborFinset] at hs ⊢; exact hs
      · intro s₁ _ s₂ _ heq; exact Subtype.ext heq
      · intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        have hw_not_X : w ∉ X := by
          intro hwX
          exact hr (Subtype.ext (hbridge w r.1 hwX r.2 (ctx.H.symm.symm _ _ hw)).2)
        exact ⟨⟨w, hw_not_X⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hw, rfl⟩
    rw [hbij, SimpleGraph.card_neighborFinset_eq_degree, hdeg_out_H r]
  have hbound' := onePole_bound hOnePole H' hconnH' htfH' zb' hdeg_zb' hdeg_other'
  rw [hcardH'] at hbound'
  obtain ⟨S', hS'card, hS'iso⟩ := exists_k12IsolatingSet_card_eq H'
  let emb : {s : {w : V | w ≠ v} // s ∉ X} ↪ {w : V | w ≠ v} := ⟨Subtype.val, Subtype.val_injective⟩
  let SH : Finset {w : V | w ≠ v} := insert ctx.a (insert ctx.b (S'.map emb))
  have hSH_card : SH.card ≤ ctx.m := by
    have hdiv : (4 * ctx.m - 5) / 4 = ctx.m - 2 := by omega
    calc SH.card ≤ (insert ctx.b (S'.map emb)).card + 1 := Finset.card_insert_le _ _
      _ ≤ (S'.map emb).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ = S'.card + 2 := by simp
      _ ≤ ctx.m := by omega
  have hSH_iso : IsK12IsolatingSet ctx.H SH := by
    have hX_uncov : ∀ s : {w : V | w ≠ v}, (s ∉ SH ∧ ∀ t ∈ SH, ¬ ctx.H.Adj t s) →
        s ∈ X → s = ctx.u ∨ s = ctx.c_mate := by
      intro s ⟨hsnot, hno⟩ hsX
      simp only [X, Finset.mem_insert, Finset.mem_singleton] at hsX
      rcases hsX with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hno ctx.a (Finset.mem_insert_self _ _) (ctx.H.symm.symm _ _ ctx.haP.1)).elim
      · exact Or.inl rfl
      · exact (hno ctx.b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          (ctx.H.symm.symm _ _ ctx.hbQ.1)).elim
      · exact Or.inr rfl
      · exact (hno ctx.a (Finset.mem_insert_self _ _) (ctx.H.symm.symm _ _ hta.1)).elim
      · exact (hsnot (Finset.mem_insert_self _ _)).elim
      · exact (hno ctx.a (Finset.mem_insert_self _ _) hz_adj_a.1).elim
      · exact (hsnot (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))).elim
    intro x hx y w hy hw hxy hxw
    by_cases hxX : x ∈ X
    · rcases hX_uncov x hx hxX with rfl | rfl
      · have hy_c : y = ctx.c_mate := by
          rcases (ctx.hAdj_u_iff y).mp hxy with rfl | rfl | rfl
          · exact (hy.2 ctx.a (Finset.mem_insert_self _ _) (ctx.H.symm.symm _ _ ctx.haP.1)).elim
          · exact (hy.2 ctx.b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
              (ctx.H.symm.symm _ _ ctx.hbQ.1)).elim
          · rfl
        have hw_c : w = ctx.c_mate := by
          rcases (ctx.hAdj_u_iff w).mp hxw with rfl | rfl | rfl
          · exact (hw.2 ctx.a (Finset.mem_insert_self _ _) (ctx.H.symm.symm _ _ ctx.haP.1)).elim
          · exact (hw.2 ctx.b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
              (ctx.H.symm.symm _ _ ctx.hbQ.1)).elim
          · rfl
        exact hy_c.trans hw_c.symm
      · have hy_u : y = ctx.u := by
          have hm : y ∈ ctx.H.neighborFinset ctx.c_mate := (SimpleGraph.mem_neighborFinset _ _ _).mpr hxy
          rw [hNc] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl
          · rfl
          · exact (hy.2 ctx.a (Finset.mem_insert_self _ _) (ctx.H.symm.symm _ _ hta.1)).elim
          · exact (hy.2 ctx.a (Finset.mem_insert_self _ _) hz_adj_a.1).elim
        have hw_u : w = ctx.u := by
          have hm : w ∈ ctx.H.neighborFinset ctx.c_mate := (SimpleGraph.mem_neighborFinset _ _ _).mpr hxw
          rw [hNc] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl
          · rfl
          · exact (hw.2 ctx.a (Finset.mem_insert_self _ _) (ctx.H.symm.symm _ _ hta.1)).elim
          · exact (hw.2 ctx.a (Finset.mem_insert_self _ _) hz_adj_a.1).elim
        exact hy_u.trans hw_u.symm
    · have hyX : y ∉ X := by
        intro hy_in
        rcases hX_uncov y hy hy_in with rfl | rfl
        · exact hd.2.2.1 (by
            have hm := (hbridge ctx.u x (by simp [X]) hxX (ctx.H.symm.symm _ _ hxy)).1
            exact (ctx.hb_ne_u hm.symm).elim)
        · exact hd.2.2.2.2.2.1 (hbridge ctx.c_mate x (by simp [X]) hxX (ctx.H.symm.symm _ _ hxy)).1.symm
      have hwX : w ∉ X := by
        intro hw_in
        rcases hX_uncov w hw hw_in with rfl | rfl
        · exact (ctx.hb_ne_u (hbridge ctx.u x (by simp [X]) hxX (ctx.H.symm.symm _ _ hxw)).1.symm).elim
        · exact hd.2.2.2.2.2.1 (hbridge ctx.c_mate x (by simp [X]) hxX (ctx.H.symm.symm _ _ hxw)).1.symm
      have hunc' : ∀ r : {s : {w : V | w ≠ v} // s ∉ X},
          (r.1 ∉ SH ∧ ∀ t ∈ SH, ¬ ctx.H.Adj t r.1) →
          (r ∉ S' ∧ ∀ t ∈ S', ¬ H'.Adj t r) := by
        intro r ⟨hrnot, hrno⟩
        refine ⟨fun hrS => hrnot (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_map.mpr ⟨r, hrS, rfl⟩))),
          fun t htS htr => hrno (emb t) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_map.mpr ⟨t, htS, rfl⟩))) htr⟩
      exact congrArg Subtype.val (hS'iso ⟨x, hxX⟩ (hunc' ⟨x, hxX⟩ hx)
        ⟨y, hyX⟩ ⟨w, hwX⟩ (hunc' ⟨y, hyX⟩ hy) (hunc' ⟨w, hwX⟩ hw) hxy hxw)
  have hle := k12IsolationNumber_le hSH_iso
  have hnot_crit : k12IsolationNumber G ≤ k12IsolationNumber ctx.H := ctx.base.hnot_crit
  dsimp [EndportDistinctCtx.m] at hSH_card hm_ge2
  omega

/-- Oriented Subcase 2.3: `t` white, `tK - aK ∈ E(J)`, `tK - bK ∉ E(J)` -> `False`. -/
private lemma endportDistinct_case2_3_left (ctx : EndportDistinctCtx G v) (hHY : HYHypothesis)
    (hOnePole : ∀ (n : ℕ) (A : SimpleGraph (Fin n)) [DecidableRel A.Adj],
      A.Connected → A.CliqueFree 3 → ∀ r : Fin n, A.degree r = 2 →
      (∀ x : Fin n, x ≠ r → A.degree x = 3) → k12IsolationNumber A ≤ n / 4)
    (ht_white : ctx.c ctx.t ≠ ctx.c ctx.u)
    (hta : ctx.J.Adj ctx.tK ctx.aK) (htb_not : ¬ ctx.J.Adj ctx.tK ctx.bK) :
    False := by
  obtain ⟨_, _, hdK, hcol, _, _, _, _, hminJ⟩ := endportDistinct_frozen_core ctx
  have hdeg_p := ctx.hJ_deg_ports
  obtain ⟨z, hz_ne_t, hz_adj_a, hNa⟩ := exists_other_neighbor_deg_two hdeg_p.2.1
    (ctx.J.symm.symm _ _ hta)
  obtain ⟨y, hy_ne_a, hy_adj_t, hNt⟩ := exists_other_neighbor_deg_two hdeg_p.2.2.2.2.2.2.2 hta
  have hz_col : ctx.cK z ≠ ctx.c ctx.u := fun h => hz_adj_a.2 (hcol.1.trans h.symm)
  have hz_a : z ≠ ctx.aK := fun h => hz_col (h ▸ hcol.1)
  have hz_b : z ≠ ctx.bK := fun h => hz_col (h ▸ hcol.2.1)
  have hz_c : z ≠ ctx.c_mateK := fun h => hz_col (h ▸ hcol.2.2.1)
  -- Claim A: Every low triple of `J` uses `aK` or `bK`.
  have htriple_ab : ∀ x₁ x₂ x₃ : ctx.KVert, x₁ ≠ x₃ →
      ctx.J.Adj x₁ x₂ → ctx.J.Adj x₂ x₃ →
      ctx.J.degree x₁ = 2 → ctx.J.degree x₂ = 2 → ctx.J.degree x₃ = 2 →
      (x₁ = ctx.aK ∨ x₂ = ctx.aK ∨ x₃ = ctx.aK) ∨ (x₁ = ctx.bK ∨ x₂ = ctx.bK ∨ x₃ = ctx.bK) := by
    intro x₁ x₂ x₃ h13 h12 h23 hd1 hd2 hd3
    by_contra hno
    push Not at hno
    obtain ⟨⟨h1a, h2a, h3a⟩, ⟨h1b, h2b, h3b⟩⟩ := hno
    have hcd : ∀ k : ctx.KVert, k ≠ ctx.aK → k ≠ ctx.bK → ctx.J.degree k = 2 →
        (crossingGraph ctx.H ctx.c).degree k.1 = 2 := by
      intro k hka hkb hdk
      have h := ctx.hJ_deg k; simp only [hka, hkb, or_self, ↓reduceIte, Nat.sub_zero] at h; omega
    have htr := maxCut_noleaf_triple_type ctx.base.htfH ctx.base.hdegH_two_or_three
      ctx.base.hports_indep ctx.base.hnoleaf ctx.hmax
      (fun h => h13 (Subtype.ext h)) h12 h23
      (hcd x₁ h1a h1b hd1) (hcd x₂ h2a h2b hd2) (hcd x₃ h3a h3b hd3)
    have hport_eq_t : ∀ k : ctx.KVert, ctx.H.degree k.1 = 2 → k = ctx.tK := by
      intro k hk2
      rcases (ctx.hports_eq k.1).mp hk2 with h | h | h
      · exact (k.2 (by simp [h])).elim
      · exact (k.2 (by simp [h])).elim
      · exact Subtype.ext h
    rcases htr with ⟨_, h2, _⟩ | ⟨h1, _, h3⟩
    · have hx2 : x₂ = ctx.tK := hport_eq_t x₂ h2
      subst hx2
      have hm1 : x₁ ∈ ctx.J.neighborFinset ctx.tK :=
        (SimpleGraph.mem_neighborFinset _ _ _).mpr (ctx.J.symm.symm _ _ h12)
      have hm3 : x₃ ∈ ctx.J.neighborFinset ctx.tK :=
        (SimpleGraph.mem_neighborFinset _ _ _).mpr h23
      rw [hNt] at hm1 hm3
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm3
      rcases hm1 with rfl | rfl
      · exact h1a rfl
      · rcases hm3 with rfl | rfl
        · exact h3a rfl
        · exact h13 rfl
    · exact h13 ((hport_eq_t x₁ h1).trans (hport_eq_t x₃ h3).symm)
  -- Claim B: Every low triple of `J` avoiding `aK` uses `bK` and `c_mateK`.
  have htriple_no_a : ∀ x₁ x₂ x₃ : ctx.KVert, x₁ ≠ x₃ →
      ctx.J.Adj x₁ x₂ → ctx.J.Adj x₂ x₃ →
      ctx.J.degree x₁ = 2 → ctx.J.degree x₂ = 2 → ctx.J.degree x₃ = 2 →
      x₁ ≠ ctx.aK → x₂ ≠ ctx.aK → x₃ ≠ ctx.aK →
      (x₁ = ctx.bK ∨ x₂ = ctx.bK ∨ x₃ = ctx.bK) ∧
      (x₁ = ctx.c_mateK ∨ x₂ = ctx.c_mateK ∨ x₃ = ctx.c_mateK) := by
    intro x₁ x₂ x₃ h13 h12 h23 hd1 hd2 hd3 h1a h2a h3a
    have hb_in : x₁ = ctx.bK ∨ x₂ = ctx.bK ∨ x₃ = ctx.bK := by
      rcases htriple_ab x₁ x₂ x₃ h13 h12 h23 hd1 hd2 hd3 with ha | hb
      · rcases ha with h | h | h <;> [exact (h1a h).elim; exact (h2a h).elim; exact (h3a h).elim]
      · exact hb
    refine ⟨hb_in, ?_⟩
    rcases endportDistinct_small_triple ctx h13 h12 h23 hd1 hd2 hd3 with hc | ht
    · exact hc
    · exfalso
      -- `{bK, tK} ⊆ {x₁, x₂, x₃}` forces `J.Adj tK bK` since `J` is bipartite and `cK bK ≠ cK tK`.
      have h13_col : ctx.cK x₁ = ctx.cK x₃ := bool_eq_of_ne_ne h12.2 (ctx.J.symm.symm _ _ h23).2
      have hbt_col : ctx.cK ctx.tK ≠ ctx.cK ctx.bK := by
        rw [show ctx.cK ctx.bK = ctx.c ctx.b from rfl, hcol.2.1]; exact ht_white
      rcases hb_in with rfl | rfl | rfl <;> rcases ht with h | h | h
      · exact hbt_col (congrArg ctx.cK h.symm)
      · exact htb_not (h ▸ (ctx.J.symm.symm _ _ h12))
      · exact hbt_col (h ▸ h13_col.symm)
      · exact htb_not (h ▸ h12)
      · exact hbt_col (congrArg ctx.cK h.symm)
      · exact htb_not (h ▸ (ctx.J.symm.symm _ _ h23))
      · exact hbt_col (h ▸ h13_col)
      · exact htb_not (h ▸ h23)
      · exact hbt_col (congrArg ctx.cK h.symm)
  -- Claim C: `J.Adj tK c_mateK ∨ J.Adj z c_mateK` via `endportDistinct_ident_lift` on `(aK, c_mateK)`.
  have hadj_tc_or_zc : ctx.J.Adj ctx.tK ctx.c_mateK ∨ ctx.J.Adj z ctx.c_mateK := by
    by_contra hno
    push Not at hno
    obtain ⟨hntc, hnzc⟩ := hno
    let Jac := identGraph ctx.J ctx.aK ctx.c_mateK
    let qac : {w : ctx.KVert // w ≠ ctx.c_mateK} := ⟨ctx.aK, hdK.2.1⟩
    have hnot_ac : ¬ ctx.J.Adj ctx.aK ctx.c_mateK :=
      fun h => h.2 (hcol.1.trans hcol.2.2.1.symm)
    have hdisj_ac : Disjoint (ctx.J.neighborFinset ctx.aK) (ctx.J.neighborFinset ctx.c_mateK) := by
      rw [hNa, Finset.disjoint_left]
      intro w hw1 hw2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw1
      rw [SimpleGraph.mem_neighborFinset] at hw2
      rcases hw1 with rfl | rfl
      · exact hntc (ctx.J.symm.symm _ _ hw2)
      · exact hnzc (ctx.J.symm.symm _ _ hw2)
    have hdeg_qac : Jac.degree qac = 4 := by
      rw [identGraph_degree_merged ctx.J hdK.2.1 hnot_ac,
        Finset.card_union_of_disjoint hdisj_ac,
        SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree,
        hdeg_p.2.1, hdeg_p.2.2.2.2.2.1]
    have hdeg_other : ∀ w : {s : ctx.KVert // s ≠ ctx.c_mateK}, w.1 ≠ ctx.aK →
        Jac.degree w = ctx.J.degree w.1 := by
      intro w hwa
      rw [identGraph_degree_other ctx.J hdK.2.1 w hwa]
      have hnb : ¬ (ctx.J.Adj w.1 ctx.aK ∧ ctx.J.Adj w.1 ctx.c_mateK) := fun ⟨h1, h2⟩ =>
        Finset.disjoint_left.mp hdisj_ac
          ((SimpleGraph.mem_neighborFinset _ _ _).mpr (ctx.J.symm.symm _ _ h1))
          ((SimpleGraph.mem_neighborFinset _ _ _).mpr (ctx.J.symm.symm _ _ h2))
      rw [if_neg hnb, Nat.sub_zero]
    have hmin_ac : ∀ w : {s : ctx.KVert // s ≠ ctx.c_mateK}, 2 ≤ Jac.degree w := by
      intro w
      by_cases hwa : w.1 = ctx.aK
      · have : w = qac := Subtype.ext hwa; rw [this, hdeg_qac]; omega
      · rw [hdeg_other w hwa]; exact hminJ w.1
    apply endportDistinct_ident_lift ctx hHY (Or.inl rfl) (Or.inr (Or.inr rfl)) hdK.2.1 hmin_ac
    intro m hdm p q hmp hmq hdp hdq
    change Jac.degree m = 2 at hdm
    change Jac.degree p = 2 at hdp
    change Jac.degree q = 2 at hdq
    have hma : m.1 ≠ ctx.aK := fun h => by have : m = qac := Subtype.ext h; rw [this, hdeg_qac] at hdm; omega
    have hpa : p.1 ≠ ctx.aK := fun h => by have : p = qac := Subtype.ext h; rw [this, hdeg_qac] at hdp; omega
    have hqa : q.1 ≠ ctx.aK := fun h => by have : q = qac := Subtype.ext h; rw [this, hdeg_qac] at hdq; omega
    have hmpJ : ctx.J.Adj m.1 p.1 := by
      obtain ⟨_, hadj⟩ := hmp; rw [if_neg hma, if_neg hpa] at hadj; exact hadj
    have hmqJ : ctx.J.Adj m.1 q.1 := by
      obtain ⟨_, hadj⟩ := hmq; rw [if_neg hma, if_neg hqa] at hadj; exact hadj
    by_contra hpq
    have hc_in := (htriple_no_a p.1 m.1 q.1 (fun h => hpq (Subtype.ext h))
      (ctx.J.symm.symm _ _ hmpJ) hmqJ
      (by rw [← hdeg_other p hpa]; exact hdp)
      (by rw [← hdeg_other m hma]; exact hdm)
      (by rw [← hdeg_other q hqa]; exact hdq) hpa hma hqa).2
    rcases hc_in with h | h | h
    · exact p.2 h
    · exact m.2 h
    · exact q.2 h
  -- Claim D1: `J.Adj z bK` via `endportDistinct_ident_lift` on `(aK, bK)`.
  have hz_adj_b : ctx.J.Adj z ctx.bK := by
    by_contra hnzb
    let Jab := identGraph ctx.J ctx.aK ctx.bK
    let qab : {w : ctx.KVert // w ≠ ctx.bK} := ⟨ctx.aK, hdK.1⟩
    have hnot_ab : ¬ ctx.J.Adj ctx.aK ctx.bK :=
      fun h => h.2 (hcol.1.trans hcol.2.1.symm)
    have hdisj_ab : Disjoint (ctx.J.neighborFinset ctx.aK) (ctx.J.neighborFinset ctx.bK) := by
      rw [hNa, Finset.disjoint_left]
      intro w hw1 hw2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw1
      rw [SimpleGraph.mem_neighborFinset] at hw2
      rcases hw1 with rfl | rfl
      · exact htb_not (ctx.J.symm.symm _ _ hw2)
      · exact hnzb (ctx.J.symm.symm _ _ hw2)
    have hdeg_qab : Jab.degree qab = 4 := by
      rw [identGraph_degree_merged ctx.J hdK.1 hnot_ab,
        Finset.card_union_of_disjoint hdisj_ab,
        SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree,
        hdeg_p.2.1, hdeg_p.2.2.2.1]
    have hdeg_other : ∀ w : {s : ctx.KVert // s ≠ ctx.bK}, w.1 ≠ ctx.aK →
        Jab.degree w = ctx.J.degree w.1 := by
      intro w hwa
      rw [identGraph_degree_other ctx.J hdK.1 w hwa]
      have hnb : ¬ (ctx.J.Adj w.1 ctx.aK ∧ ctx.J.Adj w.1 ctx.bK) := fun ⟨h1, h2⟩ =>
        Finset.disjoint_left.mp hdisj_ab
          ((SimpleGraph.mem_neighborFinset _ _ _).mpr (ctx.J.symm.symm _ _ h1))
          ((SimpleGraph.mem_neighborFinset _ _ _).mpr (ctx.J.symm.symm _ _ h2))
      rw [if_neg hnb, Nat.sub_zero]
    have hmin_ab : ∀ w : {s : ctx.KVert // s ≠ ctx.bK}, 2 ≤ Jab.degree w := by
      intro w
      by_cases hwa : w.1 = ctx.aK
      · have : w = qab := Subtype.ext hwa; rw [this, hdeg_qab]; omega
      · rw [hdeg_other w hwa]; exact hminJ w.1
    apply endportDistinct_ident_lift ctx hHY (Or.inl rfl) (Or.inr (Or.inl rfl)) hdK.1 hmin_ab
    intro m hdm p q hmp hmq hdp hdq
    change Jab.degree m = 2 at hdm
    change Jab.degree p = 2 at hdp
    change Jab.degree q = 2 at hdq
    have hma : m.1 ≠ ctx.aK := fun h => by have : m = qab := Subtype.ext h; rw [this, hdeg_qab] at hdm; omega
    have hpa : p.1 ≠ ctx.aK := fun h => by have : p = qab := Subtype.ext h; rw [this, hdeg_qab] at hdp; omega
    have hqa : q.1 ≠ ctx.aK := fun h => by have : q = qab := Subtype.ext h; rw [this, hdeg_qab] at hdq; omega
    have hmpJ : ctx.J.Adj m.1 p.1 := by
      obtain ⟨_, hadj⟩ := hmp; rw [if_neg hma, if_neg hpa] at hadj; exact hadj
    have hmqJ : ctx.J.Adj m.1 q.1 := by
      obtain ⟨_, hadj⟩ := hmq; rw [if_neg hma, if_neg hqa] at hadj; exact hadj
    by_contra hpq
    rcases htriple_ab p.1 m.1 q.1 (fun h => hpq (Subtype.ext h))
      (ctx.J.symm.symm _ _ hmpJ) hmqJ
      (by rw [← hdeg_other p hpa]; exact hdp)
      (by rw [← hdeg_other m hma]; exact hdm)
      (by rw [← hdeg_other q hqa]; exact hdq) with ha | hb
    · rcases ha with h | h | h <;> [exact hpa h; exact hma h; exact hqa h]
    · rcases hb with h | h | h <;> [exact p.2 h; exact m.2 h; exact q.2 h]
  -- Claim D2: `J.degree z = 3`.
  have hz_deg3 : ctx.J.degree z = 3 := by
    have hge := hminJ z; have hle := ctx.hJ_deg_le_three z
    by_contra hne3
    have hz2 : ctx.J.degree z = 2 := by omega
    rcases endportDistinct_small_triple ctx hdK.1 hz_adj_a hz_adj_b hdeg_p.2.1 hz2 hdeg_p.2.2.2.1 with
      (h | h | h) | (h | h | h)
    · exact hdK.2.1 h
    · exact hz_c h
    · exact hdK.2.2.1 h
    · exact hdK.2.2.2.1 h
    · exact hz_ne_t h
    · exact hdK.2.2.2.2.1 h
  -- Claim E: `J** = identGraph ctx.J ctx.aK ctx.bK` yields a low triple `z - x_z - w'` in `J`.
  let Jss := identGraph ctx.J ctx.aK ctx.bK
  let qss : {w : ctx.KVert // w ≠ ctx.bK} := ⟨ctx.aK, hdK.1⟩
  let zss : {w : ctx.KVert // w ≠ ctx.bK} := ⟨z, hz_b⟩
  have hnot_ab : ¬ ctx.J.Adj ctx.aK ctx.bK := fun h => h.2 (hcol.1.trans hcol.2.1.symm)
  have hdeg_qss : Jss.degree qss = 3 := by
    rw [identGraph_degree_merged ctx.J hdK.1 hnot_ab]
    have hunion : ctx.J.neighborFinset ctx.aK ∪ ctx.J.neighborFinset ctx.bK =
        insert ctx.tK (ctx.J.neighborFinset ctx.bK) := by
      rw [hNa]; ext w
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ((rfl | rfl) | hb)
        · exact Or.inl rfl
        · exact Or.inr ((SimpleGraph.mem_neighborFinset _ _ _).mpr (ctx.J.symm.symm _ _ hz_adj_b))
        · exact Or.inr hb
      · rintro (rfl | hb)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr hb
    rw [hunion, Finset.card_insert_of_notMem
        (by rw [SimpleGraph.mem_neighborFinset]; exact fun h => htb_not (ctx.J.symm.symm _ _ h)),
      SimpleGraph.card_neighborFinset_eq_degree, hdeg_p.2.2.2.1]
  have hdeg_zss : Jss.degree zss = 2 := by
    rw [identGraph_degree_other ctx.J hdK.1 zss hz_a,
      if_pos ⟨ctx.J.symm.symm _ _ hz_adj_a, hz_adj_b⟩, hz_deg3]
  have hdeg_other_ss : ∀ w : {s : ctx.KVert // s ≠ ctx.bK}, w.1 ≠ ctx.aK → w.1 ≠ z →
      Jss.degree w = ctx.J.degree w.1 := by
    intro w hwa hwz
    rw [identGraph_degree_other ctx.J hdK.1 w hwa]
    have hnb : ¬ (ctx.J.Adj w.1 ctx.aK ∧ ctx.J.Adj w.1 ctx.bK) := by
      rintro ⟨h1, h2⟩
      have hm : w.1 ∈ ctx.J.neighborFinset ctx.aK :=
        (SimpleGraph.mem_neighborFinset _ _ _).mpr (ctx.J.symm.symm _ _ h1)
      rw [hNa] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h
      · exact htb_not (h ▸ h2)
      · exact hwz h
    rw [if_neg hnb, Nat.sub_zero]
  have hmin_ss : ∀ w : {s : ctx.KVert // s ≠ ctx.bK}, 2 ≤ Jss.degree w := by
    intro w
    by_cases hwa : w.1 = ctx.aK
    · have : w = qss := Subtype.ext hwa; rw [this, hdeg_qss]; omega
    · by_cases hwz : w.1 = z
      · have : w = zss := Subtype.ext hwz; rw [this, hdeg_zss]
      · rw [hdeg_other_ss w hwa hwz]; exact hminJ w.1
  have hex_triple : ∃ m p q : {s : ctx.KVert // s ≠ ctx.bK},
      Jss.degree m = 2 ∧ Jss.Adj m p ∧ Jss.Adj m q ∧
      Jss.degree p = 2 ∧ Jss.degree q = 2 ∧ p ≠ q := by
    by_contra hno
    push Not at hno
    exact endportDistinct_ident_lift ctx hHY (Or.inl rfl) (Or.inr (Or.inl rfl)) hdK.1 hmin_ss (fun m hdm p q hmp hmq hdp hdq => hno m p q hdm hmp hmq hdp hdq)
  obtain ⟨m, p, q, hdm, hmp, hmq, hdp, hdq, hpq⟩ := hex_triple
  have hma : m.1 ≠ ctx.aK := fun h => by have : m = qss := Subtype.ext h; rw [this, hdeg_qss] at hdm; omega
  have hpa : p.1 ≠ ctx.aK := fun h => by have : p = qss := Subtype.ext h; rw [this, hdeg_qss] at hdp; omega
  have hqa : q.1 ≠ ctx.aK := fun h => by have : q = qss := Subtype.ext h; rw [this, hdeg_qss] at hdq; omega
  have hmz : m ≠ zss := by
    rintro rfl
    have hqz : Jss.Adj zss qss := by
      refine ⟨fun h => hz_a (congrArg Subtype.val h), ?_⟩
      change (if z = ctx.aK then _ else if ctx.aK = ctx.aK then _ else _)
      rw [if_neg hz_a, if_pos rfl]
      exact Or.inl (ctx.J.symm.symm _ _ hz_adj_a)
    obtain ⟨o, _, _, hNzss⟩ := exists_other_neighbor_deg_two hdeg_zss hqz
    have hpm : p ∈ Jss.neighborFinset zss := (SimpleGraph.mem_neighborFinset _ _ _).mpr hmp
    have hqm : q ∈ Jss.neighborFinset zss := (SimpleGraph.mem_neighborFinset _ _ _).mpr hmq
    rw [hNzss] at hpm hqm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpm hqm
    rcases hpm with rfl | rfl
    · exact hpa rfl
    · rcases hqm with rfl | rfl
      · exact hqa rfl
      · exact hpq rfl
  have hmz1 : m.1 ≠ z := fun h => hmz (Subtype.ext h)
  have hmpJ : ctx.J.Adj m.1 p.1 := by
    obtain ⟨_, hadj⟩ := hmp; rw [if_neg hma, if_neg hpa] at hadj; exact hadj
  have hmqJ : ctx.J.Adj m.1 q.1 := by
    obtain ⟨_, hadj⟩ := hmq; rw [if_neg hma, if_neg hqa] at hadj; exact hadj
  have hp_or_q_z : p = zss ∨ q = zss := by
    by_contra hno
    push Not at hno
    have hpz : p.1 ≠ z := fun h => hno.1 (Subtype.ext h)
    have hqz : q.1 ≠ z := fun h => hno.2 (Subtype.ext h)
    rcases htriple_ab p.1 m.1 q.1 (fun h => hpq (Subtype.ext h))
      (ctx.J.symm.symm _ _ hmpJ) hmqJ
      (by rw [← hdeg_other_ss p hpa hpz]; exact hdp)
      (by rw [← hdeg_other_ss m hma hmz1]; exact hdm)
      (by rw [← hdeg_other_ss q hqa hqz]; exact hdq) with ha | hb
    · rcases ha with h | h | h <;> [exact hpa h; exact hma h; exact hqa h]
    · rcases hb with h | h | h <;> [exact p.2 h; exact m.2 h; exact q.2 h]
  have hex_xzw : ∃ x_z w' : ctx.KVert,
      x_z ≠ ctx.aK ∧ x_z ≠ ctx.bK ∧ w' ≠ ctx.aK ∧ w' ≠ ctx.bK ∧ w' ≠ z ∧
      ctx.J.Adj z x_z ∧ ctx.J.Adj x_z w' ∧ ctx.J.degree x_z = 2 ∧ ctx.J.degree w' = 2 := by
    rcases hp_or_q_z with rfl | rfl
    · refine ⟨m.1, q.1, hma, m.2, hqa, q.2, fun h => hpq (Subtype.ext h.symm),
        ctx.J.symm.symm _ _ hmpJ, hmqJ, ?_, ?_⟩
      · rw [← hdeg_other_ss m hma hmz1]; exact hdm
      · rw [← hdeg_other_ss q hqa (fun h => hpq (Subtype.ext h.symm))]; exact hdq
    · refine ⟨m.1, p.1, hma, m.2, hpa, p.2, fun h => hpq (Subtype.ext h),
        ctx.J.symm.symm _ _ hmqJ, hmpJ, ?_, ?_⟩
      · rw [← hdeg_other_ss m hma hmz1]; exact hdm
      · rw [← hdeg_other_ss p hpa (fun h => hpq (Subtype.ext h))]; exact hdp
  obtain ⟨x_z, w', hxz_a, hxz_b, hw'_a, hw'_b, hw'_z, hz_xz, hxz_w', hxz_2, hw'_2⟩ := hex_xzw
  -- Dispatch the 4 cases on `(w' = ctx.tK)` and `(x_z = ctx.c_mateK)`.
  by_cases hwt : w' = ctx.tK
  · subst hwt
    by_cases hxzc : x_z = ctx.c_mateK
    · subst hxzc
      exact case2_3_case4 ctx hOnePole hta hz_ne_t hz_adj_a hz_adj_b hz_xz hxz_w'
    · -- Case 2.3.3: `w' = tK ∧ x_z ≠ c_mateK`.
      have hNt' : ctx.J.neighborFinset ctx.tK = {ctx.aK, x_z} := by
        symm; apply Finset.eq_of_subset_of_card_le
        · intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          rw [SimpleGraph.mem_neighborFinset]
          rcases hs with rfl | rfl
          · exact hta
          · exact ctx.J.symm.symm _ _ hxz_w'
        · rw [Finset.card_pair hxz_a.symm, SimpleGraph.card_neighborFinset_eq_degree,
            hdeg_p.2.2.2.2.2.2.2]
      have hNz' : ctx.J.neighborFinset z = {ctx.aK, ctx.bK, x_z} := by
        symm; apply Finset.eq_of_subset_of_card_le
        · intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          rw [SimpleGraph.mem_neighborFinset]
          rcases hs with rfl | rfl | rfl
          · exact ctx.J.symm.symm _ _ hz_adj_a
          · exact hz_adj_b
          · exact hz_xz
        · rw [Finset.card_insert_of_notMem, Finset.card_pair hxz_b.symm,
            SimpleGraph.card_neighborFinset_eq_degree, hz_deg3]
          simp [hdK.1, hxz_a.symm]
      rcases hadj_tc_or_zc with htc | hzc
      · have hm : ctx.c_mateK ∈ ctx.J.neighborFinset ctx.tK :=
          (SimpleGraph.mem_neighborFinset _ _ _).mpr htc
        rw [hNt'] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h
        · exact hdK.2.1 h.symm
        · exact hxzc h.symm
      · have hm : ctx.c_mateK ∈ ctx.J.neighborFinset z :=
          (SimpleGraph.mem_neighborFinset _ _ _).mpr hzc
        rw [hNz'] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact hdK.2.1 h.symm
        · exact hdK.2.2.1 h.symm
        · exact hxzc h.symm
  · by_cases hxzc : x_z = ctx.c_mateK
    · subst hxzc
      exact case2_3_case2 ctx ht_white hta htb_not hz_ne_t hz_adj_a
        hw'_a hw'_b hw'_z hxz_w' hw'_2 hwt
    · exact case2_3_case1 ctx ht_white hta hz_ne_t hz_adj_a hz_adj_b hz_deg3
        hxz_a hxz_b hw'_a hw'_b hw'_z hz_xz hxz_w' hxz_2 hw'_2 hwt hxzc

/-- **Item 2: Subcase 2.3** (`endportDistinct_case2_3`):
If `t` is white (`c t ≠ c u`) and exactly one of `t-a, t-b` lies in `J`, derive `False`. -/
theorem endportDistinct_case2_3 (ctx : EndportDistinctCtx G v) (hHY : HYHypothesis)
    (hOnePole : ∀ (n : ℕ) (A : SimpleGraph (Fin n)) [DecidableRel A.Adj],
      A.Connected → A.CliqueFree 3 → ∀ r : Fin n, A.degree r = 2 →
      (∀ x : Fin n, x ≠ r → A.degree x = 3) → k12IsolationNumber A ≤ n / 4)
    (ht_white : ctx.c ctx.t ≠ ctx.c ctx.u)
    (hxor : (ctx.J.Adj ctx.tK ctx.aK ∧ ¬ ctx.J.Adj ctx.tK ctx.bK) ∨
            (ctx.J.Adj ctx.tK ctx.bK ∧ ¬ ctx.J.Adj ctx.tK ctx.aK)) :
    False := by
  rcases hxor with ⟨hta, hntb⟩ | ⟨htb, hnta⟩
  · exact endportDistinct_case2_3_left ctx hHY hOnePole ht_white hta hntb
  · exact endportDistinct_case2_3_left ctx.swapPQ hHY hOnePole ht_white htb hnta

end Case2_3

/-! ## 4. Case 2 (`endportDistinct_case2`) -/

section Case2_All

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {v : V}

/-- **Item 3: Case 2** (`endportDistinct_case2`):
Whenever the third port `t` is white (`c t ≠ c u`), derive `False` by combining
Subcases 2.0, 2.1, 2.2, and 2.3. -/
theorem endportDistinct_case2 (ctx : EndportDistinctCtx G v) (hHY : HYHypothesis)
    (hOnePole : ∀ (n : ℕ) (A : SimpleGraph (Fin n)) [DecidableRel A.Adj],
      A.Connected → A.CliqueFree 3 → ∀ r : Fin n, A.degree r = 2 →
      (∀ x : Fin n, x ≠ r → A.degree x = 3) → k12IsolationNumber A ≤ n / 4)
    (ht_white : ctx.c ctx.t ≠ ctx.c ctx.u) :
    False := by
  by_cases htri : ∃ x y z : ctx.KVert, x ≠ z ∧
      ctx.J.Adj x y ∧ ctx.J.Adj y z ∧
      ctx.J.degree x = 2 ∧ ctx.J.degree y = 2 ∧ ctx.J.degree z = 2 ∧
      (x = ctx.tK ∨ y = ctx.tK ∨ z = ctx.tK)
  · by_cases hta : ctx.J.Adj ctx.tK ctx.aK
    · by_cases htb : ctx.J.Adj ctx.tK ctx.bK
      · exact endportDistinct_case2_2 ctx hHY ht_white hta htb
      · exact endportDistinct_case2_3 ctx hHY hOnePole ht_white (Or.inl ⟨hta, htb⟩)
    · by_cases htb : ctx.J.Adj ctx.tK ctx.bK
      · exact endportDistinct_case2_3 ctx hHY hOnePole ht_white (Or.inr ⟨htb, hta⟩)
      · exact endportDistinct_case2_1 ctx hHY ht_white htri hta htb
  · apply endportDistinct_case2_0 ctx hHY ht_white
    intro x y z hxz hxy hyz hdx hdy hdz
    refine ⟨fun h => htri ⟨x, y, z, hxz, hxy, hyz, hdx, hdy, hdz, Or.inl h⟩,
      fun h => htri ⟨x, y, z, hxz, hxy, hyz, hdx, hdy, hdz, Or.inr (Or.inl h)⟩,
      fun h => htri ⟨x, y, z, hxz, hxy, hyz, hdx, hdy, hdz, Or.inr (Or.inr h)⟩⟩

end Case2_All

/-! ## 5. Case 3 (`endportDistinct_case3`) -/

section Case3

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {v : V}

/-- **Item 4: Case 3** (`endportDistinct_case3`):
If `t` is black (`c t = c u`) and central in a low triple `x - t - y` of `crossingGraph H c`,
switching `{x, t, y}` at zero loss yields a new `EndportDistinctCtx` in which `t` is white,
reducing directly to `endportDistinct_case2`. -/
theorem endportDistinct_case3 (ctx : EndportDistinctCtx G v) (hHY : HYHypothesis)
    (hOnePole : ∀ (n : ℕ) (A : SimpleGraph (Fin n)) [DecidableRel A.Adj],
      A.Connected → A.CliqueFree 3 → ∀ r : Fin n, A.degree r = 2 →
      (∀ x : Fin n, x ≠ r → A.degree x = 3) → k12IsolationNumber A ≤ n / 4)
    (ht_black : ctx.c ctx.t = ctx.c ctx.u)
    {x y : {w : V | w ≠ v}} (hxy : x ≠ y)
    (hxt : (crossingGraph ctx.H ctx.c).Adj x ctx.t)
    (hty : (crossingGraph ctx.H ctx.c).Adj ctx.t y)
    (hdx : (crossingGraph ctx.H ctx.c).degree x = 2)
    (hdy : (crossingGraph ctx.H ctx.c).degree y = 2) :
    False := by
  obtain ⟨_, _, _, hcol, _, _, _, _, _⟩ := endportDistinct_frozen_core ctx
  have hd := ctx.hdistinct
  have hx_col : ctx.c x ≠ ctx.c ctx.u := fun h => hxt.2 (h.trans ht_black.symm)
  have hy_col : ctx.c y ≠ ctx.c ctx.u := fun h => hty.2 (ht_black.trans h.symm)
  have hxt_ne : x ≠ ctx.t := (crossingGraph ctx.H ctx.c).ne_of_adj hxt
  have hyt_ne : y ≠ ctx.t := ((crossingGraph ctx.H ctx.c).ne_of_adj hty).symm
  have hxP : x ≠ ctx.P := fun h => ctx.base.hports_indep ctx.P ctx.t ctx.hP_deg ctx.ht_deg (h ▸ hxt.1)
  have hxQ : x ≠ ctx.Q := fun h => ctx.base.hports_indep ctx.Q ctx.t ctx.hQ_deg ctx.ht_deg (h ▸ hxt.1)
  have hyP : y ≠ ctx.P := fun h => ctx.base.hports_indep ctx.P ctx.t ctx.hP_deg ctx.ht_deg
    (h ▸ ctx.H.symm.symm _ _ hty.1)
  have hyQ : y ≠ ctx.Q := fun h => ctx.base.hports_indep ctx.Q ctx.t ctx.hQ_deg ctx.ht_deg
    (h ▸ ctx.H.symm.symm _ _ hty.1)
  have hxu : x ≠ ctx.u := fun h => hx_col (congrArg ctx.c h)
  have hyu : y ≠ ctx.u := fun h => hy_col (congrArg ctx.c h)
  have hxa : x ≠ ctx.a := fun h => hx_col (by rw [h]; exact hcol.1)
  have hya : y ≠ ctx.a := fun h => hy_col (by rw [h]; exact hcol.1)
  have hxb : x ≠ ctx.b := fun h => hx_col (by rw [h]; exact hcol.2.1)
  have hyb : y ≠ ctx.b := fun h => hy_col (by rw [h]; exact hcol.2.1)
  have hxc : x ≠ ctx.c_mate := fun h => hx_col (by rw [h]; exact hcol.2.2.1)
  have hyc : y ≠ ctx.c_mate := fun h => hy_col (by rw [h]; exact hcol.2.2.1)
  have hx_deg3 : ctx.H.degree x = 3 := by
    rcases ctx.base.hdegH_two_or_three x with h2 | h3
    · rcases (ctx.hports_eq x).mp h2 with h | h | h
      · exact (hxP h).elim
      · exact (hxQ h).elim
      · exact (hxt_ne h).elim
    · exact h3
  have hy_deg3 : ctx.H.degree y = 3 := by
    rcases ctx.base.hdegH_two_or_three y with h2 | h3
    · rcases (ctx.hports_eq y).mp h2 with h | h | h
      · exact (hyP h).elim
      · exact (hyQ h).elim
      · exact (hyt_ne h).elim
    · exact h3
  have hnot_xy : ¬ ctx.H.Adj x y := fun h =>
    not_adj_of_cliqueFree_three ctx.base.htfH hxt.1 hty.1 h
  have ht_c2 : (crossingGraph ctx.H ctx.c).degree ctx.t = 2 :=
    (ctx.base.hport_cdeg ctx.hmax ctx.ht_deg).1
  have ht0 : (noncrossingGraph ctx.H ctx.c).degree ctx.t = 0 :=
    (ctx.base.hport_cdeg ctx.hmax ctx.ht_deg).2
  have hx_nc1 : (noncrossingGraph ctx.H ctx.c).degree x = 1 := by
    have := degree_crossing_add_noncrossing ctx.H ctx.c x; omega
  have hy_nc1 : (noncrossingGraph ctx.H ctx.c).degree y = 1 := by
    have := degree_crossing_add_noncrossing ctx.H ctx.c y; omega
  let U3 : Finset {w : V | w ≠ v} := {x, ctx.t, y}
  have hsl3 : ∑ w ∈ U3, switchSlack ctx.H ctx.c w = 4 := by
    have hsl_x : switchSlack ctx.H ctx.c x = 1 := by unfold switchSlack; omega
    have hsl_t : switchSlack ctx.H ctx.c ctx.t = 2 := by unfold switchSlack; omega
    have hsl_y : switchSlack ctx.H ctx.c y = 1 := by unfold switchSlack; omega
    dsimp only [U3]
    rw [Finset.sum_insert (by simp [hxt_ne, hxy]), Finset.sum_pair hyt_ne.symm,
      hsl_x, hsl_t, hsl_y]
    norm_num
  have hF3 : 2 ≤ edgeCountIn (crossingGraph ctx.H ctx.c) U3 := by
    have h2e := two_mul_edgeCountIn (crossingGraph ctx.H ctx.c) U3
    have hx_in : x ∈ U3 := by simp [U3]
    have ht_in : ctx.t ∈ U3 := by simp [U3]
    have hy_in : y ∈ U3 := by simp [U3]
    have h1 := card_inter_ge_one (U := U3) hxt ht_in
    have h2 := card_inter_ge_two (U := U3) hxy
      ((crossingGraph ctx.H ctx.c).symm.symm _ _ hxt) hty hx_in hy_in
    have h3 := card_inter_ge_one (U := U3)
      ((crossingGraph ctx.H ctx.c).symm.symm _ _ hty) ht_in
    change 2 * edgeCountIn (crossingGraph ctx.H ctx.c) U3 =
      ∑ w ∈ ({x, ctx.t, y} : Finset _), ((crossingGraph ctx.H ctx.c).neighborFinset w ∩ U3).card at h2e
    rw [Finset.sum_insert (by simp [hxt_ne, hxy]), Finset.sum_pair hyt_ne.symm] at h2e
    omega
  have hN3 : edgeCountIn (noncrossingGraph ctx.H ctx.c) U3 = 0 := by
    apply edgeCountIn_eq_zero_of_indep
    intro w₁ hw₁ w₂ hw₂ hnc
    simp only [U3, Finset.mem_insert, Finset.mem_singleton] at hw₁ hw₂
    rcases hw₁ with rfl | rfl | rfl
    · rcases hw₂ with rfl | rfl | rfl
      · exact (noncrossingGraph ctx.H ctx.c).loopless.irrefl _ hnc
      · exact not_adj_of_deg_zero ht0 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
      · exact hnot_xy hnc.1
    · exact not_adj_of_deg_zero ht0 hnc
    · rcases hw₂ with rfl | rfl | rfl
      · exact hnot_xy (ctx.H.symm.symm _ _ hnc.1)
      · exact not_adj_of_deg_zero ht0 ((noncrossingGraph ctx.H ctx.c).symm.symm _ _ hnc)
      · exact (noncrossingGraph ctx.H ctx.c).loopless.irrefl _ hnc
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
  have htu : ctx.t ≠ ctx.u := fun h => hd.2.2.2.1 (by simp [h])
  have hP_not : ctx.P ∉ U3 := by simp [U3, hxP.symm, ctx.htP.symm, hyP.symm]
  have hu_not : ctx.u ∉ U3 := by simp [U3, hxu.symm, htu.symm, hyu.symm]
  have hQ_not : ctx.Q ∉ U3 := by simp [U3, hxQ.symm, ctx.htQ.symm, hyQ.symm]
  have ha_not : ctx.a ∉ U3 := by simp [U3, hxa.symm, hd.2.2.2.2.2.2.1, hya.symm]
  have hb_not : ctx.b ∉ U3 := by simp [U3, hxb.symm, hd.2.2.2.2.2.2.2.1, hyb.symm]
  have hc_not : ctx.c_mate ∉ U3 := by simp [U3, hxc.symm, hd.2.2.2.2.2.2.2.2, hyc.symm]
  have hnc'_uc : (noncrossingGraph ctx.H c').Adj ctx.u ctx.c_mate :=
    ⟨ctx.huc.1, by simp only [c', switchCut, hu_not, hc_not, ↓reduceIte]; exact ctx.huc.2⟩
  have hu_cdeg2' : (crossingGraph ctx.H c').degree ctx.u = 2 := by
    have hnc_ge1 : 1 ≤ (noncrossingGraph ctx.H c').degree ctx.u := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨ctx.c_mate, (SimpleGraph.mem_neighborFinset _ _ _).mpr hnc'_uc⟩
    have hge2 : 2 ≤ (crossingGraph ctx.H c').degree ctx.u := ctx.base.hnoleaf c' hmax' ctx.u
    have hsum := degree_crossing_add_noncrossing ctx.H c' ctx.u
    have hu3 : ctx.H.degree ctx.u = 3 := ctx.hu_deg
    omega
  let ctx' : EndportDistinctCtx G v :=
    { base := ctx.base
      c := c'
      hmax := hmax'
      P := ctx.P
      u := ctx.u
      Q := ctx.Q
      a := ctx.a
      b := ctx.b
      c_mate := ctx.c_mate
      t := ctx.t
      hPQ := ctx.hPQ
      hP_deg := ctx.hP_deg
      hu_deg := ctx.hu_deg
      hQ_deg := ctx.hQ_deg
      hP_cdeg := (ctx.base.hport_cdeg hmax' ctx.hP_deg).1
      hu_cdeg := hu_cdeg2'
      hQ_cdeg := (ctx.base.hport_cdeg hmax' ctx.hQ_deg).1
      hPu := ⟨ctx.hPu.1, by simp only [c', switchCut, hP_not, hu_not, ↓reduceIte]; exact ctx.hPu.2⟩
      huQ := ⟨ctx.huQ.1, by simp only [c', switchCut, hu_not, hQ_not, ↓reduceIte]; exact ctx.huQ.2⟩
      haP := ⟨ctx.haP.1, by simp only [c', switchCut, hP_not, ha_not, ↓reduceIte]; exact ctx.haP.2⟩
      ha_ne_u := ctx.ha_ne_u
      hbQ := ⟨ctx.hbQ.1, by simp only [c', switchCut, hQ_not, hb_not, ↓reduceIte]; exact ctx.hbQ.2⟩
      hb_ne_u := ctx.hb_ne_u
      hab := ctx.hab
      huc := hnc'_uc
      ht_deg := ctx.ht_deg
      htP := ctx.htP
      htQ := ctx.htQ }
  have ht_white' : ctx'.c ctx'.t ≠ ctx'.c ctx'.u := by
    change c' ctx.t ≠ c' ctx.u
    have ht_in : ctx.t ∈ U3 := by simp [U3]
    simp only [c', switchCut, ht_in, hu_not, ↓reduceIte, ht_black]
    exact bool_not_self_ne (ctx.c ctx.u)
  exact endportDistinct_case2 ctx' hHY hOnePole ht_white'

end Case3

/-! ## 6. Full Proposition (`endport_distinct`) -/

/-- **Proposition `prop:endport-distinct`** (`endport_distinct`):
Under the tight cubic triangle-free non-critical setup with an endport-distinct max cut of `H = G - v`,
`ι_{1,2}(H) ≤ ι_{1,2}(G) - 1`. -/
theorem endport_distinct
    (hHY : HYHypothesis)
    (hOnePole : ∀ (n : ℕ) (A : SimpleGraph (Fin n)) [DecidableRel A.Adj],
      A.Connected → A.CliqueFree 3 → ∀ r : Fin n, A.degree r = 2 →
      (∀ x : Fin n, x ≠ r → A.degree x = 3) → k12IsolationNumber A ≤ n / 4)
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconnG : G.Connected) (htfG : G.CliqueFree 3) (hcubicG : G.IsRegularOfDegree 3)
    (htight : 4 * k12IsolationNumber G = Fintype.card V)
    (v : V)
    (hconnH : (G.induce {x : V | x ≠ v}).Connected)
    (hnoleaf : ∀ c' : {x : V | x ≠ v} → Bool,
      IsMaxCut (G.induce {x : V | x ≠ v}) c' →
      ∀ x, 2 ≤ (crossingGraph (G.induce {x : V | x ≠ v}) c').degree x)
    (huni : ∀ c' : {x : V | x ≠ v} → Bool,
      IsMaxCut (G.induce {x : V | x ≠ v}) c' →
      ∃ p u q, p ≠ q ∧ (G.induce {x : V | x ≠ v}).degree p = 2 ∧
        (G.induce {x : V | x ≠ v}).degree u = 3 ∧
        (G.induce {x : V | x ≠ v}).degree q = 2 ∧
        (crossingGraph (G.induce {x : V | x ≠ v}) c').degree p = 2 ∧
        (crossingGraph (G.induce {x : V | x ≠ v}) c').degree u = 2 ∧
        (crossingGraph (G.induce {x : V | x ≠ v}) c').degree q = 2 ∧
        (crossingGraph (G.induce {x : V | x ≠ v}) c').Adj p u ∧
        (crossingGraph (G.induce {x : V | x ≠ v}) c').Adj u q)
    (c : {x : V | x ≠ v} → Bool)
    (hmax : IsMaxCut (G.induce {x : V | x ≠ v}) c)
    (P u Q a b : {x : V | x ≠ v})
    (hPQ : P ≠ Q)
    (hP : (G.induce {x : V | x ≠ v}).degree P = 2)
    (hu : (G.induce {x : V | x ≠ v}).degree u = 3)
    (hQ : (G.induce {x : V | x ≠ v}).degree Q = 2)
    (hdP : (crossingGraph (G.induce {x : V | x ≠ v}) c).degree P = 2)
    (hdu : (crossingGraph (G.induce {x : V | x ≠ v}) c).degree u = 2)
    (hdQ : (crossingGraph (G.induce {x : V | x ≠ v}) c).degree Q = 2)
    (hPu : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj P u)
    (huQ : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj u Q)
    (ha_ne_u : a ≠ u) (hb_ne_u : b ≠ u) (hab : a ≠ b)
    (hPa : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj P a)
    (hQb : (crossingGraph (G.induce {x : V | x ≠ v}) c).Adj Q b) :
    k12IsolationNumber (G.induce {x : V | x ≠ v}) ≤ k12IsolationNumber G - 1 := by
  by_contra hlt
  have hpos_card : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hconnG.nonempty
  have hnot_crit : k12IsolationNumber G ≤ k12IsolationNumber (G.induce {x : V | x ≠ v}) := by omega
  let base : EndportDistinctBase G v :=
    { hconnG := hconnG
      htfG := htfG
      hcubicG := hcubicG
      htight := htight
      hconnH := hconnH
      hnoleaf := hnoleaf
      huni := huni
      hnot_crit := hnot_crit }
  -- Extract the unique noncrossing neighbor `c_mate` of `u` in `H`.
  have hu_nc1 : (noncrossingGraph (G.induce {x : V | x ≠ v}) c).degree u = 1 := by
    have := degree_crossing_add_noncrossing (G.induce {x : V | x ≠ v}) c u; omega
  obtain ⟨c_mate, huc_mem⟩ := Finset.card_pos.mp
    (by rw [SimpleGraph.card_neighborFinset_eq_degree, hu_nc1]; omega :
      0 < ((noncrossingGraph (G.induce {x : V | x ≠ v}) c).neighborFinset u).card)
  rw [SimpleGraph.mem_neighborFinset] at huc_mem
  -- Extract the third `G`-neighbor `t` of `v` besides `P.1` and `Q.1`.
  have hvP : G.Adj v P.1 := (base.hdegH_two_iff P).mp hP
  have hvQ : G.Adj v Q.1 := (base.hdegH_two_iff Q).mp hQ
  obtain ⟨tG, htP_G, htQ_G, hvt_G, _⟩ := exists_third_neighbor_deg_three (hcubicG v)
    (fun h => hPQ (Subtype.ext h)) hvP hvQ
  have ht_ne_v : tG ≠ v := (G.ne_of_adj hvt_G).symm
  let t : {x : V | x ≠ v} := ⟨tG, ht_ne_v⟩
  have ht_deg : (G.induce {x : V | x ≠ v}).degree t = 2 := (base.hdegH_two_iff t).mpr hvt_G
  have htP : t ≠ P := fun h => htP_G (congrArg Subtype.val h)
  have htQ : t ≠ Q := fun h => htQ_G (congrArg Subtype.val h)
  let ctx : EndportDistinctCtx G v :=
    { base := base
      c := c
      hmax := hmax
      P := P
      u := u
      Q := Q
      a := a
      b := b
      c_mate := c_mate
      t := t
      hPQ := hPQ
      hP_deg := hP
      hu_deg := hu
      hQ_deg := hQ
      hP_cdeg := hdP
      hu_cdeg := hdu
      hQ_cdeg := hdQ
      hPu := hPu
      huQ := huQ
      haP := hPa
      ha_ne_u := ha_ne_u
      hbQ := hQb
      hb_ne_u := hb_ne_u
      hab := hab
      huc := huc_mem
      ht_deg := ht_deg
      htP := htP
      htQ := htQ }
  by_cases ht_col : ctx.c ctx.t = ctx.c ctx.u
  · by_cases ht_mid : ∃ x y : {w : V | w ≠ v}, x ≠ y ∧
        (crossingGraph ctx.H ctx.c).Adj x ctx.t ∧
        (crossingGraph ctx.H ctx.c).Adj ctx.t y ∧
        (crossingGraph ctx.H ctx.c).degree x = 2 ∧
        (crossingGraph ctx.H ctx.c).degree y = 2
    · obtain ⟨x, y, hxy, hxt, hty, hdx, hdy⟩ := ht_mid
      exact endportDistinct_case3 ctx hHY hOnePole ht_col hxy hxt hty hdx hdy
    · apply endportDistinct_case1 ctx hHY ht_col
      intro x y hxy hxt hty hdx hdy
      exact ht_mid ⟨x, y, hxy, hxt, hty, hdx, hdy⟩
  · exact endportDistinct_case2 ctx hHY hOnePole ht_col
